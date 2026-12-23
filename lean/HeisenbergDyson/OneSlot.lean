-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ScalarTree
public import HeisenbergDyson.SideDual
public import HeisenbergDyson.FieldIdentity
public import HeisenbergFerromagnet.Capacity.DampedCapacity

@[expose] public section

/-!
# The return probability in one picture

The capacity comparison: the first return probability of the hole walk over one period differs from
`1 - c` by the scalar term and by the dual terms of both directions of time.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open HeisenbergFerromagnet

namespace HeisenbergDyson

variable {V : Type} [Fintype V]

namespace Env
variable (E : Env V)

lemma T_row_zero {P : ℕ} (hP : 1 ≤ P) {x : V} (hx : x ∉ E.H P ∩ E.I) (y : V) : E.T 0 P x y = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hP
  rw [E.T_succ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [E.K_support (by rwa [zero_add]), zero_mul]

lemma T_col_zero {P : ℕ} (hP : 1 ≤ P) {y : V} (hy : y ∉ E.H 0 ∩ E.I) (x : V) : E.T 0 P x y = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hP
  rw [E.T_add, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  have h1 : E.T 0 1 v y = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, E.T_succ, E.T_zero, Matrix.mul_one]
    exact E.K_support_right hy
  rw [h1, mul_zero]

lemma rev_period_T {P : ℕ} (hE : E.Periodic P) : (E.rev (2 * P)).T 0 P = (E.T 0 P)ᵀ := by
  rw [E.rev_T (by omega), show 2 * P - 0 - P = P + 0 by omega, hE.T _ _ (by omega)]

lemma rev_period_loss {P : ℕ} (hE : E.Periodic P) (y : V → ℝ) :
    (E.rev (2 * P)).loss P y = E.loss P y := by
  unfold loss back
  rw [E.rev_period_T hE, Matrix.transpose_transpose]
  congr 1
  change y ⬝ᵥ (E.T 0 P *ᵥ y) = y ⬝ᵥ ((E.T 0 P)ᵀ *ᵥ y)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

lemma loss_eq_damped (P : ℕ) (y : V → ℝ) : E.loss P y = dampedEnergy (E.T 0 P) 1 y := by
  unfold loss back dampedEnergy sqn
  rw [one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm ((E.T 0 P)ᵀ *ᵥ y) y]
  congr 1
  exact Finset.sum_congr rfl fun x _ => sq (y x)

end Env

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The pairing of the residual with a vector, by the deviation over the period. -/
lemma residual_pairing (S : Set V) (U : Matrix V V ℝ) {z c : ℝ} {i : V} (h hs Φ w dv : V → ℝ)
    (hhs : ∀ x ∈ S, hs x = h x) (hw : ∀ x, x ∉ S → w x = 0)
    (hstop : ∀ x, z * Φ x = h x - c * if x = i then 1 else 0)
    (hdv : ∀ x ∈ S, dv x = (U *ᵥ hs) x - Φ x) :
    dotProduct ((z • U).mulVec hs - hs + fun x => if x = i then c else 0) w =
      z * ∑ x, dv x * w x := by
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [hdv x hx, Pi.add_apply, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      hhs x hx]
    have := hstop x
    split_ifs at this ⊢ <;> linear_combination (w x) * this
  · rw [hw x hx, mul_zero, mul_zero, mul_zero]

/-- **The capacity comparison in one picture.** `Φ` is the profile of the picture, `Φ'` that of the
reversed picture; `h` is the common trial function. -/
theorem one_picture (E : Env V) {P : ℕ} (hP : 1 ≤ P) (hE : E.Periodic P) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z < 1) {i : V} (hi : i ∈ E.H 0 ∩ E.I) (h : V → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hhi : h i = 1) (c : ℝ) (Φ Φ' : ℕ → V → ℝ) (hstart : ∀ x, Φ 0 x = h x)
    (hstart' : ∀ x, Φ' 0 x = h x) (hstop : ∀ x, z * Φ P x = h x - c * if x = i then 1 else 0)
    (hstop' : ∀ x, z * Φ' P x = h x - c * if x = i then 1 else 0) {X err τ : ℝ} (hX : 0 ≤ X)
    (herr : 0 ≤ err) (hτ : 0 ≤ τ)
    (hb : ∀ y : V → ℝ, (∀ x, |y x| ≤ 1) → (∀ x, x ∉ E.H 0 ∩ E.I → y x = 0) →
      |∑ x, E.dev Φ 0 P x * y x| ≤ X * Real.sqrt (2 * E.loss P y + τ) + err)
    (hb' : ∀ y : V → ℝ, (∀ x, |y x| ≤ 1) → (∀ x, x ∉ E.H 0 ∩ E.I → y x = 0) →
      |∑ x, (E.rev (2 * P)).dev Φ' 0 P x * y x| ≤ X * Real.sqrt (2 * E.loss P y + τ) + err) :
    |Field.returnValue (E.T 0 P) z i - (1 - c)| ≤
      z * (|∑ x, E.dev Φ 0 P x * h x| + 10 * X ^ 2 + 2 * τ + 4 * err) := by
  set S : Set V := E.H 0 ∩ E.I with hS
  set U := E.T 0 P with hU
  have hUs := E.T_sub 0 P
  have hHP : E.H P = E.H 0 := by have := hE.H 0 (Nat.zero_le _); rwa [add_zero] at this
  have hrow : ∀ x, x ∉ S → ∀ y, U x y = 0 := fun x hx y => E.T_row_zero hP (by rwa [hHP]) y
  have hcol : ∀ y, y ∉ S → ∀ x, U x y = 0 := fun y hy x => E.T_col_zero hP hy x
  obtain ⟨-, -, f, hfi, hf0, hf1, hfeq⟩ := Field.returnValue_hitting U
    ⟨hUs.nonneg, hUs.row, hUs.col⟩ S (fun x y hxy => hxy.elim (fun hx => hrow x hx y)
      fun hy => hcol y hy x) hz hz1 hi
  set hs : V → ℝ := fun x => if x ∈ S then h x else 0 with hhs
  have hhs1 : ∀ x ∈ S, hs x = h x := fun x hx => if_pos hx
  have hzz : z ^ 2 ≤ z := by nlinarith
  -- the deviations on the holes
  have hdv : ∀ x ∈ S, E.dev Φ 0 P x = (U *ᵥ hs) x - Φ P x := by
    intro x hx
    have h1 : E.cut 0 (Φ 0) = hs := by
      funext v; simp only [Env.cut, hhs, hstart, hS]
    have h2 : E.cut (0 + P) (Φ (0 + P)) x = Φ P x := by
      unfold Env.cut; rw [zero_add, hHP, if_pos hx]
    unfold Env.dev
    rw [Pi.sub_apply, h1, h2]
  have hrevH : ∀ l ≤ P, (E.rev (2 * P)).H l = E.H (P - l) := by
    intro l hl
    change E.H (2 * P - l) = _
    rw [show 2 * P - l = P + (P - l) by omega, hE.H _ (by omega)]
  have hdv' : ∀ x ∈ S, (E.rev (2 * P)).dev Φ' 0 P x = (Uᵀ *ᵥ hs) x - Φ' P x := by
    intro x hx
    have h1 : (E.rev (2 * P)).cut 0 (Φ' 0) = hs := by
      funext v
      unfold Env.cut
      rw [hrevH 0 (Nat.zero_le _), Nat.sub_zero, hHP]
      simp only [hhs, hstart', hS]
      rfl
    have h2 : (E.rev (2 * P)).cut (0 + P) (Φ' (0 + P)) x = Φ' P x := by
      unfold Env.cut
      rw [zero_add, hrevH P le_rfl, Nat.sub_self]
      exact if_pos hx
    unfold Env.dev
    rw [Pi.sub_apply, h1, h2, E.rev_period_T hE]
  -- the bound for one direction
  have key : ∀ (dv : V → ℝ), (∀ y : V → ℝ, (∀ x, |y x| ≤ 1) → (∀ x, x ∉ S → y x = 0) →
      |∑ x, dv x * y x| ≤ X * Real.sqrt (2 * E.loss P y + τ) + err) →
      ∀ w : V → ℝ, (∀ x, x ∉ S → w x = 0) → (∀ x, |w x| ≤ 2) →
        |z * ∑ x, dv x * w x| ≤ 2 * z * X * Real.sqrt (dampedEnergy U z w) +
          z * (X ^ 2 + τ + 2 * err) := by
    intro dv hbd w hw0 hw2
    have hE2 := (t03_nonreversible_capacity_contraction_and_pointwise_comparison).1 V U z w
      ⟨hUs.nonneg, hUs.col, hUs.row⟩ hz hz1.le
    have h1 := hbd (fun x => w x / 2) (fun x => by
      rw [abs_div, abs_two]; linarith [hw2 x]) fun x hx => by rw [hw0 x hx, zero_div]
    have h2 : E.loss P (fun x => w x / 2) = dampedEnergy U 1 w / 4 := by
      rw [E.loss_eq_damped, ← hU]
      unfold dampedEnergy
      have h3 : (fun x => w x / 2) = (2⁻¹ : ℝ) • w := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]; ring
      rw [h3, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h4 : ∑ x, dv x * w x = 2 * ∑ x, dv x * (w x / 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have h5 : Real.sqrt (2 * E.loss P (fun x => w x / 2) + τ) ≤
        Real.sqrt (dampedEnergy U z w) + Real.sqrt τ := by
      refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_add_le hE2.1 hτ)
      rw [h2]; linarith [hE2.2]
    have h6 : 2 * (X * Real.sqrt τ) ≤ X ^ 2 + τ := by
      have := Real.sq_sqrt hτ
      nlinarith [sq_nonneg (X - Real.sqrt τ)]
    have h7 : |∑ x, dv x * w x| ≤ 2 * X * Real.sqrt (dampedEnergy U z w) +
        (X ^ 2 + τ + 2 * err) := by
      rw [h4, abs_mul, abs_two]
      have h8 := h1.trans (add_le_add (mul_le_mul_of_nonneg_left h5 hX) le_rfl)
      linarith
    rw [abs_mul, abs_of_nonneg hz]
    calc _ ≤ z * (2 * X * Real.sqrt (dampedEnergy U z w) + (X ^ 2 + τ + 2 * err)) :=
          mul_le_mul_of_nonneg_left h7 hz
      _ = _ := by ring
  have hD₀ : ∀ x, x ∈ Finset.univ.filter (fun x => x ∉ S) ↔ x ∉ S := fun x => by simp
  have hcrit := (t03_nonreversible_capacity_contraction_and_pointwise_comparison).2.2.1 V i
    (Finset.univ.filter fun x => x ∉ S) U z (Field.returnValue U z i) c (2 * z * X)
    (z * (X ^ 2 + τ + 2 * err)) f hs (fun h1 => (hD₀ i).1 h1 hi) ⟨hUs.nonneg, hUs.col, hUs.row⟩ hz
    hz1.le (fun x hx y => ⟨hrow x ((hD₀ x).1 hx) y, hcol x ((hD₀ x).1 hx) y⟩) hfi
    (by simp only [hhs]; rw [if_pos hi, hhi])
    (fun x hx => ⟨hf0 x ((hD₀ x).1 hx), if_neg ((hD₀ x).1 hx)⟩)
    (fun x => ⟨(hf1 x).1, (hf1 x).2, by
      simp only [hhs]; split_ifs; exacts [(hh x).1, le_rfl], by
      simp only [hhs]; split_ifs; exacts [(hh x).2, zero_le_one]⟩)
    hfeq (by positivity) (by positivity)
  have hfin := hcrit.2.2 fun w hw0 hw2 => by
    have hw0' : ∀ x, x ∉ S → w x = 0 := fun x hx => hw0 x ((hD₀ x).2 hx)
    constructor
    · rw [residual_pairing S U h hs (Φ P) w (E.dev Φ 0 P) hhs1 hw0' hstop hdv]
      exact key _ hb w hw0' hw2
    · rw [residual_pairing S Uᵀ h hs (Φ' P) w ((E.rev (2 * P)).dev Φ' 0 P) hhs1 hw0' hstop' hdv']
      exact key _ hb' w hw0' hw2
  have hscal : dotProduct hs ((z • U).mulVec hs - hs + fun x => if x = i then c else 0) =
      z * ∑ x, E.dev Φ 0 P x * h x := by
    rw [dotProduct_comm, residual_pairing S U h hs (Φ P) hs (E.dev Φ 0 P)
      hhs1 (fun x hx => if_neg hx) hstop hdv]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hhs]
    split_ifs with hx
    · rfl
    · have h1 : E.dev Φ 0 P x = 0 := by
        have h2 : (E.T 0 P *ᵥ E.cut 0 (Φ 0)) x = 0 :=
          Finset.sum_eq_zero fun y _ => mul_eq_zero_of_left (hrow x hx y) _
        have h3 : E.cut (0 + P) (Φ (0 + P)) x = 0 := by
          unfold Env.cut; rw [zero_add, hHP]; exact if_neg hx
        unfold Env.dev
        rw [Pi.sub_apply, h2, h3, sub_zero]
      rw [h1, zero_mul, zero_mul]
  rw [hscal, abs_mul, abs_of_nonneg hz] at hfin
  refine hfin.trans ?_
  have h1 : 2 * (2 * z * X) ^ 2 ≤ z * (8 * X ^ 2) := by
    calc _ = z ^ 2 * (8 * X ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hzz (by positivity)
  linarith

end HeisenbergDyson
