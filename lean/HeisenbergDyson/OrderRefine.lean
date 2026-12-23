-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Tilt
public import HeisenbergDyson.SlotTrace
public import HeisenbergDyson.OrderRefineTorus

@[expose] public section

/-!
# From the whole torus to cells of a fixed size
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Torus (Cells)

namespace HeisenbergDyson

/-- The error after one more step. -/
private lemma error_step {D l l' : ℝ} (hD : 0 ≤ D) (hl' : 0 < l') (h : l' ≤ 19 / 20 * l) :
    19 * D / l + D / l ≤ 19 * D / l' := by
  have hl : 0 < l := by linarith
  rw [← add_div, div_le_div_iff₀ hl hl']
  nlinarith

/-- **From the whole torus to cells of a fixed size** (9.18): the mean squares of the averages over the
cells are at most the mean square of the average over the torus, up to a small error. -/
theorem refine {k : ℕ} (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ, β₀ ≤ β →
    ∀ ε : ℝ, 0 < ε → ∃ R₁ R₂ : ℕ, 2 ≤ R₁ ∧ R₁ ≤ R₂ ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∃ (R : ℕ) (cells : Cells (k + 1) L R), R₁ ≤ R ∧ R ≤ R₂ ∧ ∀ i : Fin 3,
        ∑ c, gibbsExpectation (torusHamiltonian C L) β 0
            ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
              ((cells.sites c).card * (L : ℝ) ^ (k + 1)) ≤
          gibbsExpectation (torusHamiltonian C L) β 0 (totalSpin C.S_twice i ^ 2) /
            ((L : ℝ) ^ (k + 1)) ^ 2 + ε := by
  obtain ⟨β₀, hβ₀, htilt⟩ := Torus.tilt hk C
  refine ⟨β₀, hβ₀, fun β hβ ε hε => ?_⟩
  obtain ⟨K, κ, R₀, hK, hκ, -, htilt⟩ := htilt β hβ
  let D : ℝ := 2 * C.S_twice / κ * (2 ^ (k + 1) + K)
  have hD : 0 ≤ D := by positivity
  let R₁ : ℕ := 2 ^ 20 + R₀ + ⌈Real.exp (19 * D / ε)⌉₊
  have hR₁ : 2 ^ 20 ≤ R₁ := by simp only [R₁]; omega
  have hR₀ : R₀ ≤ R₁ := by simp only [R₁]; omega
  have hexp : Real.exp (19 * D / ε) ≤ R₁ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ _)
  refine ⟨R₁, R₁ ^ 2, by omega, Nat.le_self_pow two_ne_zero _, ?_⟩
  filter_upwards [eventually_ge_atTop R₁] with L hL _
  obtain ⟨P₀, h1, h2⟩ := Cells.exists_whole (k + 1) L
  obtain ⟨R, hR1, hR2, -, P, hP⟩ := Refine.exists_good hR₁ (Good := fun R => R ≤ L ∧
    ∃ P : Cells (k + 1) L R, ∀ i, Refine.cellSquare C β P i ≤
      Refine.cellSquare C β P₀ i + 19 * D / Real.log R) (fun R r hR hr hr1 hr2 hlog hG => by
        obtain ⟨hRL, P, hP⟩ := hG
        obtain ⟨Q, up, hup⟩ := P.exists_sub hr1 hr2
        refine ⟨by omega, Q, fun i => ?_⟩
        have h3 := Refine.torus_step C hk (β := β) (K := K) hκ (by omega) hr P Q hup i
          fun f hf hf0 s hs => htilt R (hR₀.trans hR) L hRL P f hf hf0 i s hs
        have h4 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
        have h5 : 0 < Real.log r :=
          Real.log_pos ((Real.one_lt_rpow h4 (by norm_num : (0 : ℝ) < 9 / 10)).trans_le hr)
        have h6 := error_step hD h5 hlog
        linarith [hP i]) L hL
    ⟨le_rfl, P₀, fun i => le_add_of_nonneg_right
      (div_nonneg (by positivity) (Real.log_natCast_nonneg _))⟩
  refine ⟨R, P, hR1, hR2, fun i => (hP i).trans ?_⟩
  rw [Refine.cellSquare_whole C h1 h2 i]
  refine add_le_add_right ?_ _
  have h7 : 19 * D / ε ≤ Real.log R := by
    have h8 : Real.exp (19 * D / ε) ≤ R := hexp.trans (by exact_mod_cast hR1)
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h8)).2 h8
  have h9 : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  rw [div_le_iff₀ h9]
  rw [div_le_iff₀ hε] at h7
  linarith

end HeisenbergDyson
