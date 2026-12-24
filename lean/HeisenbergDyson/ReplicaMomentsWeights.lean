-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusLimit
public import HeisenbergDyson.Collar

@[expose] public section

/-!
# The exchange weights after the exchange term of the collar identity is taken out

For small `t` the exponent `-β H - t c ∑_x ∑_u (collar weight) S_x · S_(x+u)` is again a sum of
`S_x · S_y` with nonnegative weights.
-/

noncomputable section
open scoped Classical BigOperators NNReal
open Filter Topology HeisenbergFerromagnet HeisenbergDyson.LeeYang

namespace HeisenbergDyson

open HeisenbergDyson.Main (torusWeight_self torusHamiltonian_eq)

variable {d : ℕ}

/-- The number of positions of a cube of side `m` that contain a bond `u`. -/
def positions (m : ℕ) (u : Fin d → ℤ) : ℝ := ∏ a : Fin d, ((m - (u a).natAbs : ℕ) : ℝ)

lemma positions_nonneg (m : ℕ) (u : Fin d → ℤ) : 0 ≤ positions m u :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma positions_le (m : ℕ) (u : Fin d → ℤ) : positions m u ≤ (m : ℝ) ^ d := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun a : Fin d => ((m - (u a).natAbs : ℕ) : ℝ))
    (g := fun _ => (m : ℝ)) (fun _ _ => Nat.cast_nonneg _) fun _ _ => by exact_mod_cast Nat.sub_le _ _
  simpa [positions] using h

private lemma factor_pos {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r * (m : ℝ) ^ d < 1) (u : Fin d → ℤ) :
    0 < 1 - r * positions m u := by
  linarith [mul_le_mul_of_nonneg_left (positions_le m u) hr0]

/-- The coupling `J u (1 - r (number of positions))`. -/
private def softer (C : FiniteRangeCoupling d) (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r * (m : ℝ) ^ d < 1) : FiniteRangeCoupling d where
  hd := C.hd
  S_twice := C.S_twice
  hS_pos := C.hS_pos
  support := C.support
  J u := C.J u * (1 - r * positions m u)
  hJ_nonneg u := mul_nonneg (C.hJ_nonneg u) (factor_pos hr0 hr u).le
  hJ_zero := by rw [C.hJ_zero, zero_mul]
  hJ_symm u := by simp only [C.hJ_symm, positions, Pi.neg_apply, Int.natAbs_neg]
  hJ_support u := by rw [C.hJ_support, mul_pos_iff_of_pos_right (factor_pos hr0 hr u)]
  hJ_gen := C.hJ_gen

private lemma softer_hamiltonian (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) (m : ℕ) {t c r : ℝ}
    (hr0 : 0 ≤ r) (hr : r * (m : ℝ) ^ d < 1) (hrt : r = 2 * (t * c) / β) (L : ℕ) [NeZero L] :
    (-(β : ℂ) • torusHamiltonian (softer C m hr0 hr) L : Observable (TorusSite d L) C.S_twice) =
      -(β : ℂ) • torusHamiltonian C L - ((t * c : ℝ) : ℂ) • ∑ x : TorusSite d L, ∑ u ∈ C.support,
        (collarWeight C m u : ℂ) • spinDot C.S_twice x (x + fun j => (u j : ZMod L)) := by
  have h1 : t * c = β * r / 2 := by rw [hrt]; field_simp
  change -(β : ℂ) • (-(1 / 2 : ℂ) • ∑ x : TorusSite d L, ∑ u ∈ C.support,
    ((C.J u * (1 - r * positions m u) : ℝ) : ℂ) •
      spinDot C.S_twice x (x + fun j => (u j : ZMod L))) = _
  rw [torusHamiltonian, smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_smul, smul_smul, smul_smul, ← sub_smul, h1]
  congr 1
  have h2 : collarWeight C m u = C.J u * positions m u := rfl
  rw [h2]
  push_cast
  ring

/-- **The exchange weights.** -/
theorem exists_weights (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    ∃ t₁ > 0, ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∃ w : TorusSite d L → TorusSite d L → ℝ≥0, (∀ x, w x x = 0) ∧
        ∑ x, ∑ y, ((w x y : ℝ) : ℂ) • spinDot C.S_twice x y =
          -(β : ℂ) • torusHamiltonian C L - ((t * c : ℝ) : ℂ) • ∑ x : TorusSite d L, ∑ u ∈ C.support,
            (collarWeight C m u : ℂ) • spinDot C.S_twice x (x + fun j => (u j : ZMod L)) := by
  set M : ℝ := (m : ℝ) ^ d with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨β / (4 * (c * M + 1)), by positivity, fun t ht ht1 => ?_⟩
  have hr0 : 0 ≤ 2 * (t * c) / β := by positivity
  have hr : 2 * (t * c) / β * M < 1 := by
    rw [le_div_iff₀ (by positivity)] at ht1
    rw [div_mul_eq_mul_div, div_lt_one hβ]
    nlinarith [mul_nonneg (mul_nonneg ht.le hc) hM0]
  filter_upwards [eventually_gt_atTop C.range] with L hL _
  refine ⟨Main.torusWeight (softer C m hr0 hr) β L, fun x => ?_, ?_⟩
  · exact torusWeight_self (softer C m hr0 hr) hL x
  · rw [← softer_hamiltonian C hβ m hr0 hr rfl L]
    exact (torusHamiltonian_eq (softer C m hr0 hr) hβ L).symm

end HeisenbergDyson
