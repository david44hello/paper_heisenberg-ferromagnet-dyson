-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TwoScaleFlow
public import OAI.MathematicalPhysics.Heisenberg.RoutedDissipation

@[expose] public section

/-!
# The sharp pairing bound on one regular slice

On a slice that is regular around `x` at radius `R`, a subprobability on the free slots of the ball
of radius `R` pairs with a test function at the price of the Dirichlet form times
`s ^ 2 ‖μ‖₂ ^ 2 + s ^ (2 - d)`, for every radius `s` with `s ^ 2 ≤ R`; here `d = k + 1 ≥ 3`.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.RoutedFlow OAI.Heisenberg.Flow
  OAI.Heisenberg.LatticeRegular OAI.Heisenberg.SpatialFrame OAI.Heisenberg.SlotMaximum

namespace HeisenbergDyson.Pairing
open HeisenbergDyson.Nash HeisenbergDyson.TwoScale

variable {k : ℕ}

/-- The decay of the flows beyond the radius of regularity. -/
def weak (k h : ℕ) : ℝ := (1 + (h : ℝ)) ^ ((1 : ℝ) / 100 - k)

lemma weak_nonneg (k h : ℕ) : 0 ≤ weak k h := by unfold weak; positivity

lemma shell_weak (hk : 2 ≤ k) {s h : ℕ} (hs : 1 ≤ s) (hsh : s ^ 2 ≤ h) :
    2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * weak k h ^ 2 ≤
      Ashell k * ((s : ℝ) ^ (k - 1))⁻¹ * (((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ)) := by
  have hh : (0 : ℝ) < 1 + h := by positivity
  have hh1 : (1 : ℝ) ≤ 1 + h := by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hA := Ashell_pos k
  have h1 : (2 * (h : ℝ) + 1) ^ k ≤ 2 ^ k * (1 + h) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2 : (1 + (h : ℝ)) ^ k * weak k h ^ 2 =
      (1 + (h : ℝ)) ^ (-((k : ℝ) - 1) / 2) * (1 + (h : ℝ)) ^ ((1 : ℝ) / 50 - (k + 1) / 2) := by
    rw [weak, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_add hh, ← Real.rpow_add hh]
    congr 1
    push_cast
    ring
  have h3 : (1 + (h : ℝ)) ^ (-((k : ℝ) - 1) / 2) ≤ ((s : ℝ) ^ (k - 1))⁻¹ := by
    have hsq : ((s : ℝ) ^ 2) ≤ 1 + h := by
      have : ((s ^ 2 : ℕ) : ℝ) ≤ h := by exact_mod_cast hsh
      push_cast at this
      linarith
    have h4 : ((s : ℝ) ^ 2) ^ (((k : ℝ) - 1) / 2) = (s : ℝ) ^ (k - 1) := by
      rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [neg_div, Real.rpow_neg hh.le, ← h4]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hsq (by linarith))
  have h5 : (1 + (h : ℝ)) ^ ((1 : ℝ) / 50 - (k + 1) / 2) ≤
      ((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) := by
    have he : ((h + 1 : ℕ) : ℝ) = 1 + h := by push_cast; ring
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
  calc 2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * weak k h ^ 2
      ≤ 2 * ((k : ℝ) + 1) * (2 ^ k * (1 + h) ^ k) * weak k h ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Ashell k * ((1 + (h : ℝ)) ^ k * weak k h ^ 2) := by unfold Ashell; ring
    _ ≤ Ashell k * (((s : ℝ) ^ (k - 1))⁻¹ * ((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ)) := by
        rw [h2]
        apply mul_le_mul_of_nonneg_left _ hA.le
        exact mul_le_mul h3 h5 (by positivity) (by positivity)
    _ = _ := by ring

lemma weak_sum (hk : 2 ≤ k) :
    ∃ A ≥ 0, ∀ (y : ZSite k) (X : Finset (ZSite k)) (s R : ℕ), 1 ≤ s → s ^ 2 ≤ R →
      ∑ x ∈ X, (if nd x y ≤ R then 0 else weak k (nd x y)) ^ 2 ≤ A * ((s : ℝ) ^ (k - 1))⁻¹ := by
  have hsum : Summable fun h : ℕ => ((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hA := Ashell_pos k
  set S := ∑' h : ℕ, ((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun h => by positivity
  refine ⟨Ashell k * S, by positivity, ?_⟩
  intro y X s R hs hsR
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ X, nd x y < R + 1 + n := by
    refine ⟨X.sup (fun x => nd x y), fun x hx => ?_⟩
    have h : nd x y ≤ X.sup (fun x => nd x y) := Finset.le_sup (f := fun x => nd x y) hx
    omega
  have h0 : ∑ x ∈ X, (if nd x y ≤ R then 0 else weak k (nd x y)) ^ 2 =
      ∑ x ∈ X.filter (fun x => nd x y ∈ Finset.Ico (R + 1) (R + 1 + n)), weak k (nd x y) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have := hn x hx
    simp only [Finset.mem_Ico]
    split_ifs <;> first | rfl | omega | simp
  rw [h0]
  refine (sum_by_distance y X (fun h => weak k h ^ 2) (fun h => by positivity) _).trans ?_
  have h1 : ∀ h ∈ Finset.Ico (R + 1) (R + 1 + n),
      2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * weak k h ^ 2 ≤
        Ashell k * ((s : ℝ) ^ (k - 1))⁻¹ * (((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ)) := by
    intro h hh
    exact shell_weak hk hs (hsR.trans (by have := (Finset.mem_Ico.mp hh).1; omega))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ h ∈ Finset.Ico (R + 1) (R + 1 + n), ((h + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) ≤ S :=
    hsum.sum_le_tsum _ fun h _ => by positivity
  calc _ ≤ Ashell k * ((s : ℝ) ^ (k - 1))⁻¹ * S :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

lemma energy_nonneg (Z : Set (ZSite k)) (g : ZSite k →₀ ℝ) : 0 ≤ energy Z g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The pairing bound for sites. -/
theorem site_pairing (hk : 2 ≤ k) :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (Z : Set (ZSite k)) (_ : Z.Finite) (x : ZSite k) (R s : ℕ),
      R₀ ≤ R → 1 ≤ s → s ^ 2 ≤ R → Regular Z x R M (1 / (100 * (k + 1 : ℝ))) →
      ∀ (Y : Finset (ZSite k)) (μ : ZSite k → ℝ), (∀ y, 0 ≤ μ y) → ∑ y ∈ Y, μ y ≤ 1 →
      (∀ y ∈ Y, y ∈ Ball (R : ℤ) x ∧ y ∉ Z) → ∀ g : ZSite k →₀ ℝ,
      (∑ y ∈ Y, μ y * g y) ^ 2 ≤
        K * energy Z g * ((s : ℝ) ^ 2 * ∑ y ∈ Y, μ y ^ 2 + ((s : ℝ) ^ (k - 1))⁻¹) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hprod : (k + 1 : ℝ) * (1 / (100 * (k + 1 : ℝ))) = 1 / 100 := by field_simp
  have hν1 : 1 / (100 * (k + 1 : ℝ)) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M, B, hB, R₀, hflow⟩ := two_scale_flow (k := k) (by omega) (1 / (100 * (k + 1 : ℝ)))
    (by positivity) hν1 (by rw [hprod]; linarith)
  obtain ⟨A, hA, hweak⟩ := weak_sum (k := k) hk
  have hAs := Ashell_pos k
  set C := 4 * Ashell k ^ 2 + Ashell k + A with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨M, B ^ 2 * 3 ^ (k + 1) * 3 * C, by positivity, R₀, ?_⟩
  intro Z hZ x R s hR hs hsR hreg Y μ hμ hmass hY g
  choose! F hF hFw hFs using fun y (hy : y ∈ Y) =>
    hflow Z hZ x y R hR hreg (hY y hy).1 (hY y hy).2
  set E := (net Z).edges g with hE
  set N2 := ∑ y ∈ Y, μ y ^ 2 with hN2
  set σ : ℝ := ((s : ℝ) ^ (k - 1))⁻¹ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hN20 : 0 ≤ N2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  let a : ZSite k → ZSite k → ℝ := fun x y => if nd x y ≤ s then ker k (nd x y) else 0
  let b : ZSite k → ZSite k → ℝ := fun x y => if nd x y ≤ s then 0 else ker k (nd x y)
  let c : ZSite k → ZSite k → ℝ := fun x y => if nd x y ≤ R then 0 else weak k (nd x y)
  let φ : ZSite k → ℝ := fun x =>
    (∑ y ∈ Y, μ y * a x y) + (∑ y ∈ Y, μ y * b x y) + ∑ y ∈ Y, μ y * c x y
  have ha (x y) : 0 ≤ a x y := by dsimp only [a]; split_ifs; exacts [ker_nonneg _ _, le_rfl]
  have hb (x y) : 0 ≤ b x y := by dsimp only [b]; split_ifs; exacts [le_rfl, ker_nonneg _ _]
  have hc (x y) : 0 ≤ c x y := by dsimp only [c]; split_ifs; exacts [le_rfl, weak_nonneg _ _]
  have hab (x y) : a x y + b x y = ker k (nd x y) := by
    dsimp only [a, b]; split_ifs <;> simp
  have hφ (x) : 0 ≤ φ x := add_nonneg (add_nonneg
    (Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (ha x y))
    (Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (hb x y)))
    (Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (hc x y))
  have hbound : ∀ y ∈ Y, ∀ t, |F y t| ≤ B * (a t.fst y + b t.fst y + c t.fst y) := by
    intro y hy t
    by_cases ht : nd t.fst y ≤ R
    · refine (hFs y hy t (by rw [dist_eq_nd]; exact_mod_cast ht)).trans ?_
      rw [hab]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hc _ _)) hB
    · refine (hFw y hy t).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB
      have h1 : c t.fst y = weak k (nd t.fst y) := by dsimp only [c]; rw [if_neg ht]
      rw [h1, weak, dist_eq_nd, hprod]
      exact le_add_of_nonneg_left (add_nonneg (ha _ _) (hb _ _))
  have h1 : ∑ y ∈ Y, μ y * g y = ∑ e ∈ E, (net Z).gradient g e * ∑ y ∈ Y, μ y * F y e := by
    have : ∀ y ∈ Y, μ y * g y = ∑ e ∈ E, μ y * (F y e * (net Z).gradient g e) := by
      intro y hy
      rw [← Finset.mul_sum]
      have := hF y hy g
      unfold Network.pairing at this
      rw [this]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have h2 : ∀ e ∈ E, |∑ y ∈ Y, μ y * F y e| ≤ B * φ e.fst := by
    intro e _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [φ]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    rw [abs_mul, abs_of_nonneg (hμ y), ← mul_add, ← mul_add]
    calc μ y * |F y e| ≤ μ y * (B * (a e.fst y + b e.fst y + c e.fst y)) :=
          mul_le_mul_of_nonneg_left (hbound y hy e) (hμ y)
      _ = _ := by ring
  have h3 : (∑ y ∈ Y, μ y * g y) ^ 2 ≤ energy Z g * (B ^ 2 * ∑ e ∈ E, φ e.fst ^ 2) := by
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun e _ => sq_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2 e he) 2
  set X := E.image (fun e => e.fst) with hX
  have h4 : ∑ e ∈ E, φ e.fst ^ 2 ≤ 3 ^ (k + 1) * ∑ x ∈ X, φ x ^ 2 :=
    sum_darts_le Z E (fun x => φ x ^ 2) (fun x => sq_nonneg _)
  have hnear : ∑ x ∈ X, (∑ y ∈ Y, μ y * a x y) ^ 2 ≤
      (2 * Ashell k * s) * (2 * Ashell k * s) * N2 := by
    apply schur X Y μ a ha (by positivity)
    · intro x _
      have := near_sum x Y hs
      simpa only [a, nd_comm x] using this
    · intro y _
      exact near_sum y X hs
  have hsum0 : 0 ≤ ∑ y ∈ Y, μ y := Finset.sum_nonneg fun y _ => hμ y
  have hsum1 : (∑ y ∈ Y, μ y) ^ 2 ≤ 1 := pow_le_one₀ hsum0 hmass
  have hfar : ∑ x ∈ X, (∑ y ∈ Y, μ y * b x y) ^ 2 ≤ Ashell k * σ := by
    refine (far_schur X Y μ hμ b (T := Ashell k * σ) ?_).trans
      (mul_le_of_le_one_right (by positivity) hsum1)
    intro y _
    have := far_sum hk y X hs
    convert this using 2 with x
    dsimp only [b]
    split_ifs <;> simp
  have hout : ∑ x ∈ X, (∑ y ∈ Y, μ y * c x y) ^ 2 ≤ A * σ := by
    refine (far_schur X Y μ hμ c (T := A * σ) ?_).trans
      (mul_le_of_le_one_right (by positivity) hsum1)
    intro y _
    exact hweak y X s R hs hsR
  have h5 : ∑ x ∈ X, φ x ^ 2 ≤ 3 * ((2 * Ashell k * s) * (2 * Ashell k * s) * N2 +
      Ashell k * σ + A * σ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hnear hfar) hout) (by norm_num : (0 : ℝ) ≤ 3))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [φ]
    nlinarith [sq_nonneg ((∑ y ∈ Y, μ y * a x y) - ∑ y ∈ Y, μ y * b x y),
      sq_nonneg ((∑ y ∈ Y, μ y * a x y) - ∑ y ∈ Y, μ y * c x y),
      sq_nonneg ((∑ y ∈ Y, μ y * b x y) - ∑ y ∈ Y, μ y * c x y)]
  have hen := energy_nonneg Z g
  have h6 : (2 * Ashell k * s) * (2 * Ashell k * s) * N2 + Ashell k * σ + A * σ ≤
      C * ((s : ℝ) ^ 2 * N2 + σ) := by
    have e1 : 0 ≤ (s : ℝ) ^ 2 * N2 := by positivity
    have e2 : 0 ≤ (Ashell k + A) * ((s : ℝ) ^ 2 * N2) := by positivity
    have e3 : 0 ≤ 4 * Ashell k ^ 2 * σ := by positivity
    rw [hC]
    nlinarith
  calc _ ≤ energy Z g * (B ^ 2 * (3 ^ (k + 1) * (3 * (C * ((s : ℝ) ^ 2 * N2 + σ))))) := by
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hen)
        exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left
          (h5.trans (mul_le_mul_of_nonneg_left h6 (by norm_num))) (by positivity))) (sq_nonneg _)
    _ = _ := by ring

lemma sum_slots {B : Type*} [Fintype B] (Λ : Finset (ZSite k)) (f : ZSite k → B → ℝ) :
    ∑ j : Slots (B := B) Λ, f j.1.val j.2 = ∑ z ∈ Λ, ∑ a, f z a := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort Λ (fun z => ∑ a, f z a)

/-- **The pairing bound with slots.** The quiet energy of the slice is that of the sweeps. -/
theorem slot_pairing (hk : 2 ≤ k) :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (B : Type) [Fintype B] [Nonempty B]
      (Λ F : Finset (ZSite k)) (H : Set (Slots (B := B) Λ)) (x : ZSite k)
      (μ : Slots (B := B) Λ → ℝ) (v : EuclideanSpace ℝ (Slots (B := B) Λ)) (R s : ℕ)
      (a b : ℕ → Slots (B := B) Λ) (n : ℕ) (e : Fin n ≃ Edges Step Λ),
      (∀ i : Fin n, a i = (e i).val.1) → (∀ i : Fin n, b i = (e i).val.2) →
      F ⊆ Λ → (∀ z ∈ F, ∀ w, Step z w → w ∈ Λ) →
      (∀ j, j.1.val ∉ F → v.ofLp j = 0) →
      (∀ j, 0 ≤ μ j) → ∑ j, μ j ≤ 1 → (∀ j, μ j ≠ 0 → j ∈ H) → (∀ j, 0 ≤ v.ofLp j) →
      R₀ ≤ R → 1 ≤ s → s ^ 2 ≤ R →
      Regular (blocked Λ H) x R M (1 / (100 * (k + 1 : ℝ))) →
      (∑ j, (if dist j.1.val x ≤ R then μ j else 0) * v.ofLp j) ^ 2 ≤
        K * OAI.Heisenberg.Exposure.quietEnergy H a b n v *
          ((s : ℝ) ^ 2 * (Fintype.card B * ∑ j, μ j ^ 2) + ((s : ℝ) ^ (k - 1))⁻¹) := by
  obtain ⟨M, K, hK, R₀, hsite⟩ := site_pairing (k := k) hk
  refine ⟨M, K, hK, R₀, ?_⟩
  intro B _ _ Λ F H x μ v R s a b n e ha hb hF hframe hvF hμ hmass hμH hv hR hs hsR hreg
  let μ' : Slots (B := B) Λ → ℝ := fun j => if dist j.1.val x ≤ R then μ j else 0
  have hμ'0 (j) : 0 ≤ μ' j := by dsimp only [μ']; split_ifs; exacts [hμ j, le_rfl]
  have hμ'le (j) : μ' j ≤ μ j := by dsimp only [μ']; split_ifs; exacts [le_rfl, hμ j]
  let m : ZSite k → ℝ := fun z => ∑ c, extend Λ μ' z c
  have hext0 := extend_nonneg Λ μ' hμ'0
  have hvext0 := extend_nonneg Λ v.ofLp hv
  have hm0 (z) : 0 ≤ m z := Finset.sum_nonneg fun c _ => hext0 z c
  have hvext : ∀ z, z ∉ F → ∀ c ∈ available Λ H z, extend Λ v.ofLp z c = 0 := by
    intro z hz c _
    exact extend_supported Λ F v.ofLp hvF z hz c
  let g := test (available Λ H) (extend Λ v.ofLp) F hvext
  have hg0 (z) : 0 ≤ g z := SlotMaximum.nonneg _ _ fun c _ => hvext0 z c
  set Z := blocked Λ H with hZdef
  have hZ : Z.Finite := blocked_finite Λ H
  let Y := Λ.filter fun z => z ∈ Ball (R : ℤ) x ∧ z ∉ Z
  have hzero : ∀ z ∈ Λ, z ∉ Y → ∀ c, extend Λ μ' z c = 0 := by
    intro z hz hzY c
    rw [show z = ((⟨z, hz⟩ : Λ) : ZSite k) from rfl, extend_apply]
    by_contra hne
    apply hzY
    have hdist : dist z x ≤ R := by
      by_contra hd
      exact hne (by dsimp only [μ']; rw [if_neg hd])
    have hne' : μ (⟨z, hz⟩, c) ≠ 0 := by
      intro h0
      apply hne
      dsimp only [μ']
      rw [h0, ite_self]
    refine Finset.mem_filter.mpr ⟨hz, ?_, hole_not_blocked Λ H _ (hμH _ hne')⟩
    apply (dist_le_iff_mem_ball ..).mp
    rwa [dist_comm]
  have hY : ∀ y ∈ Y, y ∈ Ball (R : ℤ) x ∧ y ∉ Z := fun y hy => (Finset.mem_filter.mp hy).2
  have hYsub : Y ⊆ Λ := Finset.filter_subset _ _
  have hm1 : ∑ y ∈ Y, m y ≤ 1 := by
    calc ∑ y ∈ Y, m y ≤ ∑ y ∈ Λ, m y :=
          Finset.sum_le_sum_of_subset_of_nonneg hYsub fun y _ _ => hm0 y
      _ = ∑ j : Slots (B := B) Λ, μ' j := by
          rw [← sum_slots Λ (extend Λ μ')]
          exact Finset.sum_congr rfl fun j _ => extend_apply Λ μ' j.1 j.2
      _ ≤ 1 := (Finset.sum_le_sum fun j _ => hμ'le j).trans hmass
  have hm2 : ∑ y ∈ Y, m y ^ 2 ≤ Fintype.card B * ∑ j, μ j ^ 2 := by
    calc ∑ y ∈ Y, m y ^ 2 ≤ ∑ y ∈ Λ, m y ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hYsub fun y _ _ => sq_nonneg _
      _ ≤ ∑ y ∈ Λ, (Fintype.card B : ℝ) * ∑ c, extend Λ μ' y c ^ 2 :=
          Finset.sum_le_sum fun y _ => sq_sum_le_card_mul_sum_sq
      _ = Fintype.card B * ∑ j : Slots (B := B) Λ, μ' j ^ 2 := by
          rw [← Finset.mul_sum, ← sum_slots Λ (fun z c => extend Λ μ' z c ^ 2)]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [extend_apply Λ μ' j.1 j.2]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hμ'0 j) (hμ'le j) 2
  have hpair : ∑ j, μ' j * v.ofLp j ≤ ∑ y ∈ Y, m y * g y := by
    calc ∑ j, μ' j * v.ofLp j = ∑ z ∈ Λ, ∑ c, extend Λ μ' z c * extend Λ v.ofLp z c := by
          rw [← sum_slots Λ (fun z c => extend Λ μ' z c * extend Λ v.ofLp z c)]
          exact Finset.sum_congr rfl fun j _ => by
            rw [extend_apply Λ μ' j.1 j.2, extend_apply Λ v.ofLp j.1 j.2]
      _ = ∑ z ∈ Y, ∑ c, extend Λ μ' z c * extend Λ v.ofLp z c := by
          symm
          apply Finset.sum_subset hYsub
          intro z hz hzY
          exact Finset.sum_eq_zero fun c _ => by rw [hzero z hz hzY c, zero_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro z hz
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro c _
          by_cases h0 : extend Λ μ' z c = 0
          · rw [h0, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (hext0 z c)
            apply dominates
            have hzΛ := hYsub hz
            rw [show z = ((⟨z, hzΛ⟩ : Λ) : ZSite k) from rfl, extend_apply] at h0
            apply (available_apply Λ H ⟨z, hzΛ⟩ c).mpr
            apply hμH
            intro h1
            apply h0
            dsimp only [μ']
            rw [h1, ite_self]
  have hpair0 : 0 ≤ ∑ j, μ' j * v.ofLp j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hμ'0 j) (hv j)
  have henergy : energy Z g ≤ OAI.Heisenberg.Exposure.quietEnergy H a b n v := by
    rw [← frame_eq_sweep Step Λ H v a b n e ha hb]
    refine le_trans ?_ (finite_frame_energy (latticeGraph Zᶜ) (lattice_neighbor_finite Zᶜ) Step
      (fun _ _ h => h.1) Λ F hF (fun z hz w h => hframe z hz w h.1) (available Λ H)
      (extend Λ v.ofLp) hvext)
    apply Finset.sum_le_sum
    intro t _
    exact edge_energy _ _ (available_unblocked Λ H _ t.adj.2.1)
      (available_unblocked Λ H _ t.adj.2.2) _ _
  have hmain := hsite Z hZ x R s hR hs hsR hreg Y m hm0 hm1 hY g
  have hσ : (0 : ℝ) ≤ ((s : ℝ) ^ (k - 1))⁻¹ := by positivity
  have hsq : 0 ≤ ∑ y ∈ Y, m y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  calc (∑ j, μ' j * v.ofLp j) ^ 2 ≤ (∑ y ∈ Y, m y * g y) ^ 2 :=
        pow_le_pow_left₀ hpair0 hpair 2
    _ ≤ _ := hmain
    _ ≤ _ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left henergy hK
        · exact add_le_add (mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)) le_rfl
        · positivity
        · exact mul_nonneg hK ((energy_nonneg Z g).trans henergy)

end HeisenbergDyson.Pairing
