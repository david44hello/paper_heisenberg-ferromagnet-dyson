-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ## 1. Lemma 6.1: Energy Contraction Transfer & Weighted Flow Pairing -/

private lemma abs_dotProduct_mulVec_le_of_doublySubstochastic
    {α : Type*} [Fintype α] {U : Matrix α α ℝ} (hU : IsDoublySubstochastic U) (y : α → ℝ) :
    |dotProduct y (U.mulVec y)| ≤ dotProduct y y := by
  have h1 : |dotProduct y (U.mulVec y)| ≤ ∑ x : α, ∑ z : α, U x z * |y x * y z| := by
    simp only [dotProduct, Matrix.mulVec]
    calc |∑ x : α, y x * ∑ z : α, U x z * y z|
        = |∑ x : α, ∑ z : α, U x z * (y x * y z)| := by
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ x : α, |∑ z : α, U x z * (y x * y z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : α, ∑ z : α, |U x z * (y x * y z)| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : α, ∑ z : α, U x z * |y x * y z| := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (hU.1 x z)]
  have h2 : ∑ x : α, ∑ z : α, U x z * |y x * y z| ≤
      (1 / 2 : ℝ) * ∑ x : α, ∑ z : α, U x z * ((y x) ^ 2 + (y z) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have ham : |y x * y z| ≤ ((y x) ^ 2 + (y z) ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|y x| - |y z|), sq_abs (y x), sq_abs (y z)]
    have := mul_le_mul_of_nonneg_left ham (hU.1 x z)
    linarith
  have h3 : ∑ x : α, ∑ z : α, U x z * ((y x) ^ 2 + (y z) ^ 2) ≤ 2 * dotProduct y y := by
    have hsplit : ∑ x : α, ∑ z : α, U x z * ((y x) ^ 2 + (y z) ^ 2) =
        (∑ x : α, (∑ z : α, U x z) * (y x) ^ 2) +
        (∑ z : α, (∑ x : α, U x z) * (y z) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
    rw [hsplit]
    have hrow : ∑ x : α, (∑ z : α, U x z) * (y x) ^ 2 ≤ dotProduct y y := by
      calc ∑ x : α, (∑ z : α, U x z) * (y x) ^ 2
          ≤ ∑ x : α, 1 * (y x) ^ 2 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hU.2.2 x) (sq_nonneg _)
        _ = dotProduct y y := by simp [dotProduct, sq]
    have hcol : ∑ z : α, (∑ x : α, U x z) * (y z) ^ 2 ≤ dotProduct y y := by
      calc ∑ z : α, (∑ x : α, U x z) * (y z) ^ 2
          ≤ ∑ z : α, 1 * (y z) ^ 2 :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hU.2.1 z) (sq_nonneg _)
        _ = dotProduct y y := by simp [dotProduct, sq]
    linarith
  linarith

private lemma dampedEnergy_contraction_transfer
    {α : Type*} [Fintype α] (U : Matrix α α ℝ) (z : ℝ) (y : α → ℝ)
    (hU : IsDoublySubstochastic U) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ dampedEnergy U z y ∧ dampedEnergy U 1 y ≤ 2 * dampedEnergy U z y := by
  have hnorm : |dotProduct y (U.mulVec y)| ≤ dotProduct y y :=
    abs_dotProduct_mulVec_le_of_doublySubstochastic hU y
  have hde : ∀ w : ℝ, dampedEnergy U w y = dotProduct y y - w * dotProduct y (U.mulVec y) := fun w => by
    simp only [dampedEnergy, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hde z, hde 1, one_mul]
  have hyy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun x _ => mul_self_nonneg (y x)
  have h1 : dotProduct y (U.mulVec y) ≤ dotProduct y y := (abs_le.mp hnorm).2
  have h2 : -(dotProduct y y) ≤ dotProduct y (U.mulVec y) := (abs_le.mp hnorm).1
  constructor
  · nlinarith
  · have hcoef : |1 - 2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod : -(dotProduct y y) ≤ (1 - 2 * z) * dotProduct y (U.mulVec y) := by
      have habs : |(1 - 2 * z) * dotProduct y (U.mulVec y)| ≤ dotProduct y y := by
        rw [abs_mul]
        calc |1 - 2 * z| * |dotProduct y (U.mulVec y)|
            ≤ 1 * dotProduct y y :=
              mul_le_mul hcoef hnorm (abs_nonneg _) zero_le_one
          _ = dotProduct y y := one_mul _
      exact (abs_le.mp habs).1
    linarith

private lemma weighted_flow_pairing
    {V E : Type*} [Fintype E] (src dst : E → V) (c F : E → ℝ) (Y : V → ℝ) (c_min : ℝ)
    (hcmin : 0 < c_min) (hc : ∀ e, c_min ≤ c e) :
    |∑ e : E, F e * (Y (src e) - Y (dst e))| ≤
      Real.sqrt (c_min⁻¹ * (∑ e : E, (F e) ^ 2) *
        (∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2)) := by
  have hcs : (∑ e : E, F e * (Y (src e) - Y (dst e))) ^ 2 ≤
      (∑ e : E, (F e) ^ 2) * (∑ e : E, (Y (src e) - Y (dst e)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F (fun e => Y (src e) - Y (dst e))
  have hdir : ∑ e : E, (Y (src e) - Y (dst e)) ^ 2 ≤
      c_min⁻¹ * ∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 : 1 ≤ c_min⁻¹ * c e := by
      have := mul_le_mul_of_nonneg_left (hc e) (inv_nonneg.mpr hcmin.le)
      rwa [inv_mul_cancel₀ hcmin.ne'] at this
    calc (Y (src e) - Y (dst e)) ^ 2 = 1 * (Y (src e) - Y (dst e)) ^ 2 := (one_mul _).symm
      _ ≤ (c_min⁻¹ * c e) * (Y (src e) - Y (dst e)) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = c_min⁻¹ * (c e * (Y (src e) - Y (dst e)) ^ 2) := by ring
  have hsq : (∑ e : E, F e * (Y (src e) - Y (dst e))) ^ 2 ≤
      c_min⁻¹ * (∑ e : E, (F e) ^ 2) * (∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2) := by
    calc (∑ e : E, F e * (Y (src e) - Y (dst e))) ^ 2
        ≤ (∑ e : E, (F e) ^ 2) * (∑ e : E, (Y (src e) - Y (dst e)) ^ 2) := hcs
      _ ≤ (∑ e : E, (F e) ^ 2) * (c_min⁻¹ * ∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2) :=
          mul_le_mul_of_nonneg_left hdir (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = c_min⁻¹ * (∑ e : E, (F e) ^ 2) * (∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2) := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-! ## 2. Lemma 4.4: Damped Nonreversible Capacity Comparison -/

private lemma damped_nonreversible_capacity_comparison
    {α : Type*} [Fintype α] [DecidableEq α] (i : α) (D₀ : Finset α)
    (U : Matrix α α ℝ) (z q_z c_z X_z ε_z : ℝ) (f_z h_star : α → ℝ)
    (_hi : i ∉ D₀) (hU : IsDoublySubstochastic U) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (_hUD : ∀ x ∈ D₀, ∀ y, U x y = 0 ∧ U y x = 0)
    (hf_i : f_z i = 1) (hh_i : h_star i = 1)
    (hD_zero : ∀ x ∈ D₀, f_z x = 0 ∧ h_star x = 0)
    (hbd : ∀ x, 0 ≤ f_z x ∧ f_z x ≤ 1 ∧ 0 ≤ h_star x ∧ h_star x ≤ 1)
    (hhit : ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec f_z = (fun x => if x = i then 1 - q_z else 0))
    (hX : 0 ≤ X_z) (hε : 0 ≤ ε_z) :
    let y : α → ℝ := f_z - h_star
    let μ_plus : α → ℝ := (z • U).mulVec h_star - h_star + fun x => if x = i then c_z else 0
    let μ_minus : α → ℝ := (z • Uᵀ).mulVec h_star - h_star + fun x => if x = i then c_z else 0
    dampedEnergy U z y = dotProduct y μ_minus ∧
    q_z - (1 - c_z) = dotProduct h_star μ_plus + dotProduct y μ_plus ∧
    ((∀ w : α → ℝ, (∀ x ∈ D₀, w x = 0) → (∀ x, |w x| ≤ 2) →
        |dotProduct μ_plus w| ≤ X_z * Real.sqrt (dampedEnergy U z w) + ε_z ∧
        |dotProduct μ_minus w| ≤ X_z * Real.sqrt (dampedEnergy U z w) + ε_z) →
      |q_z - (1 - c_z)| ≤ |dotProduct h_star μ_plus| + 2 * X_z ^ 2 + 2 * ε_z) := by
  intro y μ_plus μ_minus
  have htranspose_dot : ∀ u v : α → ℝ,
      dotProduct u (((1 : Matrix α α ℝ) - z • U).mulVec v) =
        dotProduct (((1 : Matrix α α ℝ) - z • Uᵀ).mulVec u) v := fun u v => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_transpose]
  have he_symm : dampedEnergy U z y = dotProduct y (((1 : Matrix α α ℝ) - z • Uᵀ).mulVec y) := by
    unfold dampedEnergy
    convert (htranspose_dot y y).trans (dotProduct_comm _ _)
  have hy_i : y i = 0 := by simp [y, hf_i, hh_i]
  have hAstar_y : ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec y =
      (fun x => if x = i then 1 - q_z - c_z else 0) + μ_minus := by
    have h1 : ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec y =
        ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec f_z - ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec h_star := by
      simp only [y, Matrix.mulVec_sub]
    rw [h1, hhit]
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, μ_minus]
    split_ifs <;> ring
  have heq1 : dampedEnergy U z y = dotProduct y μ_minus := by
    rw [he_symm, hAstar_y, dotProduct_add]
    have h0 : dotProduct y (fun x => if x = i then 1 - q_z - c_z else 0) = 0 := by
      simp [dotProduct, hy_i]
    rw [h0, zero_add]
  have heq2 : q_z - (1 - c_z) = dotProduct h_star μ_plus + dotProduct y μ_plus := by
    have h1q : 1 - q_z = dotProduct (((1 : Matrix α α ℝ) - z • Uᵀ).mulVec f_z) h_star := by
      rw [hhit]; simp [dotProduct, hh_i]
    have h2 : dotProduct (((1 : Matrix α α ℝ) - z • Uᵀ).mulVec f_z) h_star =
        dotProduct f_z (((1 : Matrix α α ℝ) - z • U).mulVec h_star) :=
      (htranspose_dot f_z h_star).symm
    have h3 : ((1 : Matrix α α ℝ) - z • U).mulVec h_star =
        (fun x => if x = i then c_z else 0) - μ_plus := by
      funext x
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, μ_plus]
      ring
    have h4 : dotProduct f_z ((fun x => if x = i then c_z else 0) - μ_plus) =
        c_z - dotProduct f_z μ_plus := by
      rw [dotProduct_sub]
      simp [dotProduct, hf_i]
    have hf_split : f_z = h_star + y := by funext x; simp [y]
    rw [h2, h3, h4, hf_split, add_dotProduct] at h1q
    linarith
  refine ⟨heq1, heq2, fun hdual => ?_⟩
  have hy_D : ∀ x ∈ D₀, y x = 0 := fun x hx => by
    simp [y, (hD_zero x hx).1, (hD_zero x hx).2]
  have hy_bd : ∀ x, |y x| ≤ 2 := fun x => by
    have hb := hbd x
    simp only [y, Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hplus, hminus⟩ := hdual y hy_D hy_bd
  have he_nonneg : 0 ≤ dampedEnergy U z y := (dampedEnergy_contraction_transfer U z y hU hz0 hz1).1
  set s : ℝ := Real.sqrt (dampedEnergy U z y)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = dampedEnergy U z y := Real.sq_sqrt he_nonneg
  have hquad : s ^ 2 ≤ X_z * s + ε_z := by
    rw [hs2, heq1, dotProduct_comm]
    exact (le_abs_self _).trans hminus
  have hs_le : s ≤ X_z + Real.sqrt ε_z := by
    have h1 : (s - X_z / 2) ^ 2 ≤ (X_z / 2 + Real.sqrt ε_z) ^ 2 := by
      have hre : (Real.sqrt ε_z) ^ 2 = ε_z := Real.sq_sqrt hε
      nlinarith [mul_nonneg hX (Real.sqrt_nonneg ε_z)]
    have h2 : s - X_z / 2 ≤ X_z / 2 + Real.sqrt ε_z := by
      have hpos : 0 ≤ X_z / 2 + Real.sqrt ε_z := by positivity
      nlinarith [sq_nonneg ((s - X_z / 2) - (X_z / 2 + Real.sqrt ε_z))]
    linarith
  have hy_plus : |dotProduct y μ_plus| ≤ 2 * X_z ^ 2 + 2 * ε_z := by
    rw [dotProduct_comm]
    have h1 : |dotProduct μ_plus y| ≤ X_z * (X_z + Real.sqrt ε_z) + ε_z :=
      hplus.trans (by nlinarith)
    have h2 : X_z * Real.sqrt ε_z ≤ X_z ^ 2 + ε_z := by
      nlinarith [sq_nonneg (X_z - Real.sqrt ε_z), Real.sq_sqrt hε]
    nlinarith
  rw [heq2]
  calc |dotProduct h_star μ_plus + dotProduct y μ_plus|
      ≤ |dotProduct h_star μ_plus| + |dotProduct y μ_plus| := abs_add_le _ _
    _ ≤ |dotProduct h_star μ_plus| + (2 * X_z ^ 2 + 2 * ε_z) := by linarith
    _ = |dotProduct h_star μ_plus| + 2 * X_z ^ 2 + 2 * ε_z := by ring

/-! ## 3. Lemma 4.3: Discrete Two-Source Duhamel Identity (Strict `j < k`) -/

private def prodMatAux {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (K : Fin n → Matrix α α ℝ) (l r : ℕ) : Matrix α α ℝ :=
  ((List.finRange n).filter (fun j => l ≤ j.1 ∧ j.1 < r)).reverse.foldl
    (fun acc j => acc * K j) 1

private lemma foldl_mul_left {M : Type*} [Monoid M] {β : Type*} (f : β → M) (a : M)
    (L : List β) :
    L.foldl (fun acc x => acc * f x) a = a * L.foldl (fun acc x => acc * f x) 1 := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f x), ih (f x), mul_assoc]

private lemma prodMatAux_self {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (K : Fin n → Matrix α α ℝ) (l : ℕ) : prodMatAux K l l = 1 := by
  unfold prodMatAux
  have hemp : (List.finRange n).filter (fun j => decide (l ≤ j.1 ∧ j.1 < l)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j _
    simp
  rw [hemp]
  rfl

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hmem => by
    have : b ∈ ([] : List α) := (hmem b).mpr (by simp)
    simp at this
  | a :: as, [], _, _, hmem => by
    have : a ∈ ([] : List α) := (hmem a).mp (by simp)
    simp at this
  | a :: as, b :: bs, h1, h2, hmem => by
    rw [List.pairwise_cons] at h1 h2
    have ha_in : a ∈ b :: bs := (hmem a).mp (by simp)
    have hb_in : b ∈ a :: as := (hmem b).mpr (by simp)
    have hab : a = b := by
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_as
        · rfl
        · exact absurd (lt_trans (h1.1 b hb_as) (h2.1 a ha_bs)) (lt_irrefl a)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt h1.2 h2.2 fun x => ?_
    have hax : x ∈ a :: as ↔ x ∈ a :: bs := hmem x
    simp only [List.mem_cons] at hax
    constructor
    · intro hx
      have hne : x ≠ a := ne_of_gt (h1.1 x hx)
      exact (hax.mp (Or.inr hx)).resolve_left hne
    · intro hx
      have hne : x ≠ a := ne_of_gt (h2.1 x hx)
      exact (hax.mpr (Or.inr hx)).resolve_left hne

private lemma filter_finRange_succ {n : ℕ} {l r : ℕ} (hlr : l ≤ r) (hr : r < n) :
    (List.finRange n).filter (fun j : Fin n => decide (l ≤ j.1 ∧ j.1 < r + 1)) =
      (List.finRange n).filter (fun j : Fin n => decide (l ≤ j.1 ∧ j.1 < r)) ++ [⟨r, hr⟩] := by
  have hnodup1 : ((List.finRange n).filter (fun j : Fin n => decide (l ≤ j.1 ∧ j.1 < r + 1))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  have hnodup2 : (((List.finRange n).filter (fun j : Fin n => decide (l ≤ j.1 ∧ j.1 < r))) ++ [(⟨r, hr⟩ : Fin n)]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_singleton] at ha hb
    subst hb
    exact ha.2
  refine list_eq_of_pairwise_lt hnodup1 hnodup2 fun a => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_append, List.mem_singleton, Fin.ext_iff]
  omega

private lemma filter_finRange_cons {n : ℕ} {l r : ℕ} (hlr : l < r) (hl : l < n) :
    (List.finRange n).filter (fun j : Fin n => decide (l ≤ j.1 ∧ j.1 < r)) =
      ⟨l, hl⟩ :: (List.finRange n).filter (fun j : Fin n => decide (l + 1 ≤ j.1 ∧ j.1 < r)) := by
  have hnodup1 : ((List.finRange n).filter (fun j : Fin n => decide (l ≤ j.1 ∧ j.1 < r))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  have hnodup2 : (⟨l, hl⟩ :: (List.finRange n).filter (fun j : Fin n => decide (l + 1 ≤ j.1 ∧ j.1 < r))).Pairwise (· < ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, (List.pairwise_lt_finRange n).filter _⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hb
    exact hb.1
  refine list_eq_of_pairwise_lt hnodup1 hnodup2 fun a => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_cons, Fin.ext_iff]
  omega

private lemma prodMatAux_succ_right {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (K : Fin n → Matrix α α ℝ) {l r : ℕ} (hlr : l ≤ r) (hr : r < n) :
    prodMatAux K l (r + 1) = K ⟨r, hr⟩ * prodMatAux K l r := by
  unfold prodMatAux
  rw [filter_finRange_succ hlr hr, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.foldl_cons, one_mul, foldl_mul_left]

private lemma prodMatAux_succ_left {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (K : Fin n → Matrix α α ℝ) {l r : ℕ} (hlr : l < r) (hl : l < n) :
    prodMatAux K l r = prodMatAux K (l + 1) r * K ⟨l, hl⟩ := by
  unfold prodMatAux
  rw [filter_finRange_cons hlr hl, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma discrete_duhamel_identity {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (K : Fin n → Matrix α α ℝ) (a b : Fin (n + 1) → (α → ℝ)) (z : ℝ) :
    let prodMat : ∀ (l r : ℕ), l ≤ r → r ≤ n → Matrix α α ℝ := fun l r _ _ =>
      ((List.finRange n).filter (fun j => l ≤ j.1 ∧ j.1 < r)).reverse.foldl
        (fun acc j => acc * K j) 1
    let p (j : Fin n) : α → ℝ := (K j).mulVec (a j.castSucc) - a j.succ
    let q (j : Fin n) : α → ℝ := (K j)ᵀ.mulVec (b j.succ) - b j.castSucc
    z * dotProduct ((prodMat 0 n (Nat.zero_le n) le_rfl).mulVec (a 0) - a ⟨n, Nat.lt_succ_self n⟩)
          (b ⟨n, Nat.lt_succ_self n⟩) =
      z * ((∑ j : Fin n, dotProduct (p j) (b j.succ)) +
           ∑ j : Fin n, ∑ k : Fin n,
             if hjk : j.1 < k.1 then
               dotProduct ((prodMat (j.1 + 1) k.1 hjk (le_of_lt k.2)).mulVec (p j)) (q k)
             else 0) := by
  intro prodMat p q
  congr 1
  -- Forward telescoping: `(prodMatAux K 0 m) *ᵥ a 0 - a m = ∑_{j < m} (prodMatAux K (j+1) m) *ᵥ p j`
  have hfwd : ∀ (m : ℕ) (hm : m ≤ n),
      (prodMatAux K 0 m).mulVec (a 0) - a ⟨m, Nat.lt_succ_of_le hm⟩ =
        ∑ j : Fin n, if j.1 < m then (prodMatAux K (j.1 + 1) m).mulVec (p j) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [prodMatAux_self]
    | succ m ih =>
      intro hm
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have hih := ih (le_of_lt hm_lt)
      have hstep : (prodMatAux K 0 (m + 1)).mulVec (a 0) - a ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          (K ⟨m, hm_lt⟩).mulVec ((prodMatAux K 0 m).mulVec (a 0) - a ⟨m, Nat.lt_succ_of_le (le_of_lt hm_lt)⟩) +
          p ⟨m, hm_lt⟩ := by
        rw [prodMatAux_succ_right K (Nat.zero_le m) hm_lt, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        simp only [p, Fin.castSucc_mk, Fin.succ_mk]
        funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hstep, hih, Matrix.mulVec_sum]
      have hsplit : ∑ j : Fin n, (if j.1 < m + 1 then (prodMatAux K (j.1 + 1) (m + 1)).mulVec (p j) else 0) =
          (∑ j : Fin n, if j.1 < m then (prodMatAux K (j.1 + 1) (m + 1)).mulVec (p j) else 0) +
          (prodMatAux K (m + 1) (m + 1)).mulVec (p ⟨m, hm_lt⟩) := by
        have h1 : ∀ j : Fin n,
            (if j.1 < m + 1 then (prodMatAux K (j.1 + 1) (m + 1)).mulVec (p j) else 0) =
            (if j.1 < m then (prodMatAux K (j.1 + 1) (m + 1)).mulVec (p j) else 0) +
            (if j = ⟨m, hm_lt⟩ then (prodMatAux K (m + 1) (m + 1)).mulVec (p ⟨m, hm_lt⟩) else 0) := by
          intro j
          by_cases hlt : j.1 < m
          · have hlt' : j.1 < m + 1 := Nat.lt_succ_of_lt hlt
            have hne : j ≠ ⟨m, hm_lt⟩ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            simp [hlt, hlt', hne]
          · by_cases heq : j = ⟨m, hm_lt⟩
            · subst heq; simp
            · have hnot : ¬ j.1 < m + 1 := by
                have hne : j.1 ≠ m := fun h => heq (Fin.ext h)
                omega
              simp [hlt, heq, hnot]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit, prodMatAux_self, Matrix.one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : j.1 < m
      · simp only [hlt, ↓reduceIte]
        rw [prodMatAux_succ_right K (Nat.succ_le_of_lt hlt) hm_lt, ← Matrix.mulVec_mulVec]
      · simp [hlt, Matrix.mulVec_zero]
  -- Reverse telescoping: `(prodMatAux K l n)ᵀ *ᵥ b n = b l + ∑_{k ≥ l} (prodMatAux K l k)ᵀ *ᵥ q k`
  have hrev : ∀ (m : ℕ) (hm : m ≤ n),
      let l := n - m
      (prodMatAux K l n)ᵀ.mulVec (b ⟨n, Nat.lt_succ_self n⟩) =
        b ⟨l, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ +
        ∑ k : Fin n, if l ≤ k.1 then (prodMatAux K l k.1)ᵀ.mulVec (q k) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, prodMatAux_self, Matrix.transpose_one, Matrix.one_mulVec]
      have h0 : ∑ k : Fin n, (if n ≤ k.1 then (prodMatAux K n k.1)ᵀ.mulVec (q k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have : ¬ n ≤ k.1 := not_le.mpr k.2
          simp [this]
      rw [h0, add_zero]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ n := le_of_lt (Nat.lt_of_succ_le hm)
      have hl_lt : n - (m + 1) < n := by omega
      have hl_succ : n - (m + 1) + 1 = n - m := by omega
      have hih := ih hm_le
      dsimp only at hih ⊢
      rw [prodMatAux_succ_left K hl_lt hl_lt, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hl_succ,
        hih, Matrix.mulVec_add, Matrix.mulVec_sum]
      have hstep : (K ⟨n - (m + 1), hl_lt⟩)ᵀ.mulVec (b ⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩) =
          b ⟨n - (m + 1), Nat.lt_succ_of_le (Nat.sub_le n (m + 1))⟩ + q ⟨n - (m + 1), hl_lt⟩ := by
        have hidx : (⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ : Fin (n + 1)) =
            (⟨n - (m + 1), hl_lt⟩ : Fin n).succ := by ext; exact hl_succ.symm
        rw [hidx]
        simp only [q, Fin.castSucc_mk]
        funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hstep, add_assoc]
      congr 1
      have hsplit : ∑ k : Fin n,
          (if n - (m + 1) ≤ k.1 then (prodMatAux K (n - (m + 1)) k.1)ᵀ.mulVec (q k) else 0) =
          q ⟨n - (m + 1), hl_lt⟩ +
          ∑ k : Fin n,
            if n - m ≤ k.1 then (prodMatAux K (n - (m + 1)) k.1)ᵀ.mulVec (q k) else 0 := by
        have h1 : ∀ k : Fin n,
            (if n - (m + 1) ≤ k.1 then (prodMatAux K (n - (m + 1)) k.1)ᵀ.mulVec (q k) else 0) =
            (if k = ⟨n - (m + 1), hl_lt⟩ then q ⟨n - (m + 1), hl_lt⟩ else 0) +
            (if n - m ≤ k.1 then (prodMatAux K (n - (m + 1)) k.1)ᵀ.mulVec (q k) else 0) := by
          intro k
          by_cases heq : k = ⟨n - (m + 1), hl_lt⟩
          · subst heq
            have hnot : ¬ n - m ≤ n - (m + 1) := by omega
            simp [prodMatAux_self, hnot]
          · by_cases hle : n - m ≤ k.1
            · have hle' : n - (m + 1) ≤ k.1 := by omega
              simp [heq, hle, hle']
            · have hnot : ¬ n - (m + 1) ≤ k.1 := by
                have hne : k.1 ≠ n - (m + 1) := fun h => heq (Fin.ext h)
                omega
              simp [heq, hle, hnot]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hle : n - m ≤ k.1
      · simp only [hle, ↓reduceIte]
        have hlt_k : n - (m + 1) < k.1 := by omega
        rw [prodMatAux_succ_left K hlt_k hl_lt, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hl_succ]
      · simp [hle, Matrix.mulVec_zero]
  have hfwd_n := hfwd n le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hfwd_n
  change dotProduct ((prodMatAux K 0 n).mulVec (a 0) - a ⟨n, Nat.lt_succ_self n⟩)
      (b ⟨n, Nat.lt_succ_self n⟩) = _
  rw [hfwd_n, sum_dotProduct]
  have hterm : ∀ j : Fin n,
      dotProduct ((prodMatAux K (j.1 + 1) n).mulVec (p j)) (b ⟨n, Nat.lt_succ_self n⟩) =
        dotProduct (p j) (b j.succ) +
        ∑ k : Fin n,
          if hjk : j.1 < k.1 then
            dotProduct ((prodMatAux K (j.1 + 1) k.1).mulVec (p j)) (q k)
          else 0 := fun j => by
    have htrans : dotProduct ((prodMatAux K (j.1 + 1) n).mulVec (p j)) (b ⟨n, Nat.lt_succ_self n⟩) =
        dotProduct (p j) ((prodMatAux K (j.1 + 1) n)ᵀ.mulVec (b ⟨n, Nat.lt_succ_self n⟩)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [htrans]
    have hrev_j := hrev (n - (j.1 + 1)) (Nat.sub_le n _)
    dsimp only at hrev_j
    have hsub_eq : n - (n - (j.1 + 1)) = j.1 + 1 := Nat.sub_sub_self (Nat.succ_le_of_lt j.2)
    simp only [hsub_eq] at hrev_j
    rw [hrev_j, dotProduct_add, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j.1 < k.1
    · have hle : j.1 + 1 ≤ k.1 := Nat.succ_le_of_lt hjk
      simp only [hle, hjk, ↓reduceIte, ↓reduceDIte]
      rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    · have hnot : ¬ j.1 + 1 ≤ k.1 := by omega
      simp [hjk, hnot]
  simp_rw [hterm, Finset.sum_add_distrib]
  rfl

/-! ## 4. Prop 3.1 Coset Nash Aggregation, Exponents, 1-Lipschitz Transfer & Theorem 6.4 -/

private lemma coset_nash_holder_aggregation {d : ℕ} {𝒞 : Type*} [Fintype 𝒞] (hd : 3 ≤ d)
    (N2 N1 Dg : 𝒞 → ℝ) (Dtot c_bas C' : ℝ)
    (hcbas : 0 < c_bas) (hC' : 0 < C')
    (hnn : ∀ γ, 0 ≤ N2 γ ∧ 0 ≤ N1 γ ∧ 0 ≤ Dg γ)
    (hnash : ∀ γ, (N2 γ) ^ (2 + 4 / (d : ℝ)) ≤ C' * Dg γ * (N1 γ) ^ (4 / (d : ℝ)))
    (hDtot : c_bas * ∑ γ, Dg γ ≤ Dtot) :
    (Real.sqrt (∑ γ, (N2 γ) ^ 2)) ^ (2 + 4 / (d : ℝ)) ≤
      (C' * ((Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ))) / c_bas) * Dtot *
        (∑ γ, N1 γ) ^ (4 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set p : ℝ := 1 + 2 / (d : ℝ)
  have hp_ge1 : 1 ≤ p := by
    have h2d : 0 < 2 / (d : ℝ) := by positivity
    dsimp only [p]; linarith
  have h2p : 2 + 4 / (d : ℝ) = 2 * p := by simp only [p]; ring
  have hS_nn : 0 ≤ ∑ γ, (N2 γ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlhs : (Real.sqrt (∑ γ, (N2 γ) ^ 2)) ^ (2 + 4 / (d : ℝ)) =
      (∑ γ, (N2 γ) ^ 2) ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS_nn, h2p]
    congr 1; ring
  rw [hlhs]
  by_cases hcard0 : Fintype.card 𝒞 = 0
  · have hemp : IsEmpty 𝒞 := Fintype.card_eq_zero_iff.mp hcard0
    have hsum0 : ∑ γ : 𝒞, (N2 γ) ^ 2 = 0 := by simp
    rw [hsum0, Real.zero_rpow (by linarith)]
    have hDtot_nn : 0 ≤ Dtot := by
      have : 0 ≤ c_bas * ∑ γ : 𝒞, Dg γ := by simp
      linarith
    have hN1_nn : 0 ≤ ∑ γ : 𝒞, N1 γ := by simp
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hC'.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hcbas.le) hDtot_nn)
      (Real.rpow_nonneg hN1_nn _)
  · have hcard_pos : (0 : ℝ) < (Fintype.card 𝒞 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
    -- Apply convexity of `t ↦ t ^ p` on `[0, ∞)` to uniform weights `1 / |𝒞|`
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) := convexOn_rpow hp_ge1
    have hjensen := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : 𝒞 => ((Fintype.card 𝒞 : ℝ))⁻¹)
      (p := fun γ : 𝒞 => (N2 γ) ^ 2)
      (fun _ _ => inv_nonneg.mpr hcard_pos.le)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hcard_pos.ne'])
      (fun γ _ => sq_nonneg (N2 γ))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hS_nn] at hjensen
    have hstep1 : (∑ γ : 𝒞, (N2 γ) ^ 2) ^ p ≤
        (Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ)) * ∑ γ : 𝒞, (N2 γ) ^ (2 + 4 / (d : ℝ)) := by
      have hterm : ∀ γ : 𝒞, ((N2 γ) ^ 2) ^ p = (N2 γ) ^ (2 + 4 / (d : ℝ)) := fun γ => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn γ).1, Nat.cast_ofNat, h2p]
      simp_rw [hterm] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_pos_of_pos hcard_pos p).le
      have hcancel : (Fintype.card 𝒞 : ℝ) ^ p * ((Fintype.card 𝒞 : ℝ)⁻¹ ^ p * (∑ γ, (N2 γ) ^ 2) ^ p) =
          (∑ γ, (N2 γ) ^ 2) ^ p := by
        rw [← mul_assoc, ← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
          mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow, one_mul]
      have hpow_c : (Fintype.card 𝒞 : ℝ) ^ p * (Fintype.card 𝒞 : ℝ)⁻¹ =
          (Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ)) := by
        calc (Fintype.card 𝒞 : ℝ) ^ p * (Fintype.card 𝒞 : ℝ)⁻¹
            = (Fintype.card 𝒞 : ℝ) ^ p * (Fintype.card 𝒞 : ℝ) ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one]
          _ = (Fintype.card 𝒞 : ℝ) ^ (p + (-1 : ℝ)) := (Real.rpow_add hcard_pos _ _).symm
          _ = (Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ)) := by simp only [p]; congr 1; ring
      rw [hcancel, ← mul_assoc, hpow_c] at hmul
      exact hmul
    have hstep2 : ∑ γ : 𝒞, (N2 γ) ^ (2 + 4 / (d : ℝ)) ≤
        C' * (Dtot / c_bas) * (∑ γ : 𝒞, N1 γ) ^ (4 / (d : ℝ)) := by
      have hN1_le : ∀ γ : 𝒞, (N1 γ) ^ (4 / (d : ℝ)) ≤ (∑ γ', N1 γ') ^ (4 / (d : ℝ)) := fun γ =>
        Real.rpow_le_rpow (hnn γ).2.1
          (Finset.single_le_sum (fun γ' _ => (hnn γ').2.1) (Finset.mem_univ γ)) (by positivity)
      calc ∑ γ : 𝒞, (N2 γ) ^ (2 + 4 / (d : ℝ))
          ≤ ∑ γ : 𝒞, C' * Dg γ * (N1 γ) ^ (4 / (d : ℝ)) :=
            Finset.sum_le_sum fun γ _ => hnash γ
        _ ≤ ∑ γ : 𝒞, C' * Dg γ * (∑ γ', N1 γ') ^ (4 / (d : ℝ)) :=
            Finset.sum_le_sum fun γ _ =>
              mul_le_mul_of_nonneg_left (hN1_le γ) (mul_nonneg hC'.le (hnn γ).2.2)
        _ = C' * (∑ γ : 𝒞, Dg γ) * (∑ γ', N1 γ') ^ (4 / (d : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ C' * (Dtot / c_bas) * (∑ γ', N1 γ') ^ (4 / (d : ℝ)) := by
            have hD : ∑ γ : 𝒞, Dg γ ≤ Dtot / c_bas := (le_div_iff₀ hcbas).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hC'.le)
              (Real.rpow_nonneg (Finset.sum_nonneg fun γ _ => (hnn γ).2.1) _)
    calc (∑ γ : 𝒞, (N2 γ) ^ 2) ^ p
        ≤ (Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ)) * ∑ γ : 𝒞, (N2 γ) ^ (2 + 4 / (d : ℝ)) := hstep1
      _ ≤ (Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ)) * (C' * (Dtot / c_bas) * (∑ γ, N1 γ) ^ (4 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hcard_pos.le _)
      _ = (C' * (Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ)) / c_bas) * Dtot * (∑ γ, N1 γ) ^ (4 / (d : ℝ)) := by
          ring

private lemma all_dim_exponents (d : ℕ) (hd : 3 ≤ d) :
    2 + (164 / 75 : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 ≤ -0.44 ∧
    (d : ℝ) / 2 < 4 * (d : ℝ) / 5 ∧
    sigmaExp d < (d : ℝ) - ((d : ℝ) + 2) / 2 ∧
    (1 / 100 : ℝ) < 2 * ((d : ℝ) - 1 - 1 / 100) - (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨?_, by linarith, ?_, by linarith⟩
  · nlinarith [sq_nonneg ((d : ℝ) - 3)]
  · unfold sigmaExp
    have h1 : 1 / (800 * (d : ℝ)) ≤ 1 / 2400 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

private lemma one_lipschitz_return_transfer (r v : ℝ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    |r / (1 + r) - v| ≤ |r - v / (1 + v)| + 2 * v ^ 2 := by
  set c := v / (1 + v)
  have hc_nn : 0 ≤ c := div_nonneg hv (by linarith)
  have h1 : |r / (1 + r) - c / (1 + c)| ≤ |r - c| := by
    have hdiff : r / (1 + r) - c / (1 + c) = (r - c) / ((1 + r) * (1 + c)) := by
      field_simp [show (1 + r) ≠ 0 by linarith, show (1 + c) ≠ 0 by linarith]
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos (by linarith : 0 < 1 + r) (by linarith : 0 < 1 + c))]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  have h2 : |c / (1 + c) - v| ≤ 2 * v ^ 2 := by
    have hsimp : c / (1 + c) = v / (1 + 2 * v) := by
      simp only [c]
      field_simp [show (1 + v) ≠ 0 by linarith, show (1 + 2 * v) ≠ 0 by linarith]
      ring
    have hdiff : v / (1 + 2 * v) - v = -(2 * v ^ 2) / (1 + 2 * v) := by
      field_simp [show (1 + 2 * v) ≠ 0 by linarith]
      ring
    rw [hsimp, hdiff, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by linarith)]
    exact div_le_self (by positivity) (by linarith)
  calc |r / (1 + r) - v|
      = |(r / (1 + r) - c / (1 + c)) + (c / (1 + c) - v)| := by ring_nf
    _ ≤ |r / (1 + r) - c / (1 + c)| + |c / (1 + c) - v| := abs_add_le _ _
    _ ≤ |r - c| + 2 * v ^ 2 := by linarith

private lemma theorem_6_4_pointwise_comparison {d : ℕ} (C : FiniteRangeCoupling d)
    (I : DampedCapacityInputs d C) :
    ∃ β₁ C_err : ℝ, I.β₀ ≤ β₁ ∧ 0 < C_err ∧
      ∀ β ≥ β₁, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
        z ∈ Set.Icc (0 : ℝ) 1 →
        (∀ j : Fin d, (x j).natAbs +
          Nat.ceil (50 * I.κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) + C.range < N) →
        |I.rVal β N x z - I.vVal β z / (1 + I.vVal β z)| ≤
          C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
        |I.dVal β N x z - I.vVal β z| ≤
          C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
  obtain ⟨C_v, hCv, hv_bd⟩ := I.hv_bounds
  obtain ⟨C_g, hCg, hgood_bd⟩ := I.hgood_prob
  obtain ⟨C_s, hCs, hscal_bd⟩ := I.hscalar_est
  obtain ⟨C_d, C_e, hCd, hCe, hdual_bd⟩ := I.hdual_est
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := C.hd; omega : 0 < d)
  have hsig_eq : deltaExp d / 8 = sigmaExp d := by
    unfold deltaExp sigmaExp; ring
  -- Choose `β₁ ≥ max I.β₀ 1` large enough that `C_v * β₁ ^ (-d/2) ≤ 1`
  set β₁ : ℝ := max I.β₀ (max 1 (C_v + 1))
  have hβ₁_ge : I.β₀ ≤ β₁ := le_max_left _ _
  have hβ₁_ge1 : 1 ≤ β₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ₁_Cv : C_v ≤ β₁ := by
    have : C_v + 1 ≤ β₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  set C₁ : ℝ := C_s + 2 * C_d + 2 * C_e + C_g
  set C_err : ℝ := C₁ + 2 * C_v ^ 2
  refine ⟨β₁, C_err, hβ₁_ge, by positivity, fun β hβ N x z hz hdeep => ?_⟩
  have hβ0 : I.β₀ ≤ β := hβ₁_ge.trans hβ
  have hβ1 : 1 ≤ β := hβ₁_ge1.trans hβ
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hv_nn, hv_le⟩ := hv_bd β hβ0 z hz
  have hCv_small : C_v * β ^ (-(d : ℝ) / 2) ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
      linarith
    have hpow : β ^ (-(d : ℝ) / 2) ≤ β ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    rw [Real.rpow_neg_one] at hpow
    calc C_v * β ^ (-(d : ℝ) / 2) ≤ C_v * β⁻¹ := mul_le_mul_of_nonneg_left hpow hCv.le
      _ ≤ β * β⁻¹ := mul_le_mul_of_nonneg_right (hβ₁_Cv.trans hβ) (inv_nonneg.mpr hβ_pos.le)
      _ = 1 := mul_inv_cancel₀ hβ_pos.ne'
  have hv_le_z : I.vVal β z ≤ z := by
    calc I.vVal β z ≤ C_v * z * β ^ (-(d : ℝ) / 2) := hv_le
      _ = z * (C_v * β ^ (-(d : ℝ) / 2)) := by ring
      _ ≤ z * 1 := mul_le_mul_of_nonneg_left hCv_small hz.1
      _ = z := mul_one z
  set c_star : ℝ := I.vVal β z / (1 + I.vVal β z)
  have hc_nn : 0 ≤ c_star := div_nonneg hv_nn (by linarith)
  have hc_le_z : c_star ≤ z := (div_le_self hv_nn (by linarith)).trans hv_le_z
  set μ := I.ν β N x z
  set G := I.goodSet β N x
  have hG_meas : MeasurableSet G := I.hgood_meas β N x
  have hq_int : Integrable (fun a => I.qVal β N x z a - c_star) μ := by
    refine Integrable.of_bound ((I.hq_meas β N x z).sub measurable_const).aestronglyMeasurable z ?_
    filter_upwards with a
    obtain ⟨hq0, hqz⟩ := I.hq_bounds β N x z a hz.1 hz.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsplit : |I.rVal β N x z - c_star| ≤
      (∫ a in G, |I.qVal β N x z a - c_star| ∂μ) +
      (∫ a in Gᶜ, |I.qVal β N x z a - c_star| ∂μ) := by
    have hdiff : I.rVal β N x z - c_star = ∫ a, (I.qVal β N x z a - c_star) ∂μ := by
      rw [I.hr_eq, integral_sub (Integrable.of_bound (I.hq_meas β N x z).aestronglyMeasurable z
        (Filter.Eventually.of_forall fun a => by
          obtain ⟨hq0, hqz⟩ := I.hq_bounds β N x z a hz.1 hz.2
          rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hqz)) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    rw [hdiff]
    calc |∫ a, (I.qVal β N x z a - c_star) ∂μ|
        ≤ ∫ a, |I.qVal β N x z a - c_star| ∂μ := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (μ := μ)
              (fun a => I.qVal β N x z a - c_star)
      _ = (∫ a in G, |I.qVal β N x z a - c_star| ∂μ) +
          (∫ a in Gᶜ, |I.qVal β N x z a - c_star| ∂μ) :=
          (integral_add_compl hG_meas hq_int.abs).symm
  obtain ⟨hscal_int, hscal_le⟩ := hscal_bd β hβ0 N x z hz hdeep
  obtain ⟨hX_int, heps_int, hX_le, heps_le⟩ := hdual_bd β hβ0 N x z hz hdeep
  have hpow_le : β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) ≤
      β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    refine Real.rpow_le_rpow_of_exponent_le hβ1 ?_
    have hdp : 0 < deltaExp d := by unfold deltaExp; positivity
    rw [← hsig_eq]; linarith
  have hz2_le : z ^ 2 ≤ z := by nlinarith [hz.1, hz.2]
  have hgood_int : ∫ a in G, |I.qVal β N x z a - c_star| ∂μ ≤
      (C_s + 2 * C_d + 2 * C_e) * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    have hadd1 : IntegrableOn (fun a => |I.scalarPair β N x z a| + 2 * (I.XBound β N x z a) ^ 2) G μ :=
      hscal_int.integrableOn.add (hX_int.integrableOn.const_mul 2)
    have hadd2 : IntegrableOn (fun a => 2 * I.epsBound β N x z a) G μ :=
      heps_int.integrableOn.const_mul 2
    have hmono : ∫ a in G, |I.qVal β N x z a - c_star| ∂μ ≤
        ∫ a in G, ((|I.scalarPair β N x z a| + 2 * (I.XBound β N x z a) ^ 2) +
          2 * I.epsBound β N x z a) ∂μ :=
      setIntegral_mono_on hq_int.abs.integrableOn (hadd1.add hadd2) hG_meas
        (fun a ha => I.hcap_good β hβ0 N x z hz hdeep a ha)
    rw [integral_add hadd1 hadd2,
      integral_add hscal_int.integrableOn (hX_int.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    rw [hsig_eq] at hscal_le
    have hX_le' : ∫ a in G, (I.XBound β N x z a) ^ 2 ∂μ ≤
        C_d * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) :=
      hX_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz2_le hCd.le) hpow_le
        (Real.rpow_nonneg hβ_pos.le _) (mul_nonneg hCd.le hz.1))
    have heps_le' : ∫ a in G, I.epsBound β N x z a ∂μ ≤
        C_e * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) :=
      heps_le.trans (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hCe.le hz.1))
    linarith
  have hbad_int : ∫ a in Gᶜ, |I.qVal β N x z a - c_star| ∂μ ≤
      C_g * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    have hmono : ∫ a in Gᶜ, |I.qVal β N x z a - c_star| ∂μ ≤ ∫ _ in Gᶜ, z ∂μ := by
      refine setIntegral_mono_on hq_int.abs.integrableOn (integrable_const z).integrableOn
        hG_meas.compl fun a _ => ?_
      obtain ⟨hq0, hqz⟩ := I.hq_bounds β N x z a hz.1 hz.2
      rw [abs_le]; constructor <;> linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hgp := hgood_bd β hβ0 N x z hz hdeep
    rw [hsig_eq] at hgp
    have hmul := mul_le_mul_of_nonneg_right hgp hz.1
    linarith
  have hr_est : |I.rVal β N x z - c_star| ≤
      C₁ * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    simp only [C₁]
    linarith
  have hr_nn : 0 ≤ I.rVal β N x z := by
    rw [I.hr_eq]
    exact integral_nonneg fun a => (I.hq_bounds β N x z a hz.1 hz.2).1
  have hv2_est : 2 * (I.vVal β z) ^ 2 ≤
      (2 * C_v ^ 2) * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    have hexp := (all_dim_exponents d C.hd).2.2.1
    have hpow_d : β ^ (-(d : ℝ)) ≤ β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hsq : (I.vVal β z) ^ 2 ≤ C_v ^ 2 * z ^ 2 * β ^ (-(d : ℝ)) := by
      calc (I.vVal β z) ^ 2 ≤ (C_v * z * β ^ (-(d : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ hv_nn hv_le 2
        _ = C_v ^ 2 * z ^ 2 * (β ^ (-(d : ℝ) / 2)) ^ 2 := by ring
        _ = C_v ^ 2 * z ^ 2 * β ^ (-(d : ℝ)) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; congr 1; ring
    calc 2 * (I.vVal β z) ^ 2 ≤ 2 * (C_v ^ 2 * z ^ 2 * β ^ (-(d : ℝ))) := by linarith
      _ ≤ 2 * (C_v ^ 2 * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hz2_le (sq_nonneg C_v)) hpow_d
            (Real.rpow_nonneg hβ_pos.le _) (mul_nonneg (sq_nonneg C_v) hz.1)
      _ = (2 * C_v ^ 2) * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by ring
  have hd_est : |I.dVal β N x z - I.vVal β z| ≤
      C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    rw [I.hd_eq]
    have hlip := one_lipschitz_return_transfer (I.rVal β N x z) (I.vVal β z) hr_nn hv_nn
    simp only [C_err]
    linarith
  have hr_est' : |I.rVal β N x z - c_star| ≤
      C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    have hnn : 0 ≤ (2 * C_v ^ 2) * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) :=
      mul_nonneg (mul_nonneg (by positivity) hz.1) (Real.rpow_nonneg hβ_pos.le _)
    simp only [C_err]
    linarith
  exact ⟨hr_est', hd_est⟩

theorem t03_nonreversible_capacity_contraction_and_pointwise_comparison :
    (∀ (α : Type) [Fintype α] (U : Matrix α α ℝ) (z : ℝ) (y : α → ℝ),
      IsDoublySubstochastic U → 0 ≤ z → z ≤ 1 →
      0 ≤ dampedEnergy U z y ∧ dampedEnergy U 1 y ≤ 2 * dampedEnergy U z y) ∧
    (∀ (V E : Type) [Fintype E] (src dst : E → V) (c F : E → ℝ) (Y : V → ℝ) (c_min : ℝ),
      0 < c_min → (∀ e, c_min ≤ c e) →
      |∑ e : E, F e * (Y (src e) - Y (dst e))| ≤
        Real.sqrt (c_min⁻¹ * (∑ e : E, (F e) ^ 2) *
          (∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2))) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (i : α) (D₀ : Finset α)
      (U : Matrix α α ℝ) (z q_z c_z X_z ε_z : ℝ) (f_z h_star : α → ℝ),
      i ∉ D₀ → IsDoublySubstochastic U → 0 ≤ z → z ≤ 1 →
      (∀ x ∈ D₀, ∀ y, U x y = 0 ∧ U y x = 0) →
      f_z i = 1 → h_star i = 1 →
      (∀ x ∈ D₀, f_z x = 0 ∧ h_star x = 0) →
      (∀ x, 0 ≤ f_z x ∧ f_z x ≤ 1 ∧ 0 ≤ h_star x ∧ h_star x ≤ 1) →
      ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec f_z = (fun x => if x = i then 1 - q_z else 0) →
      0 ≤ X_z → 0 ≤ ε_z →
      let y : α → ℝ := f_z - h_star
      let μ_plus : α → ℝ := (z • U).mulVec h_star - h_star + fun x => if x = i then c_z else 0
      let μ_minus : α → ℝ := (z • Uᵀ).mulVec h_star - h_star + fun x => if x = i then c_z else 0
      dampedEnergy U z y = dotProduct y μ_minus ∧
      q_z - (1 - c_z) = dotProduct h_star μ_plus + dotProduct y μ_plus ∧
      ((∀ w : α → ℝ, (∀ x ∈ D₀, w x = 0) → (∀ x, |w x| ≤ 2) →
          |dotProduct μ_plus w| ≤ X_z * Real.sqrt (dampedEnergy U z w) + ε_z ∧
          |dotProduct μ_minus w| ≤ X_z * Real.sqrt (dampedEnergy U z w) + ε_z) →
        |q_z - (1 - c_z)| ≤ |dotProduct h_star μ_plus| + 2 * X_z ^ 2 + 2 * ε_z)) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ)
      (K : Fin n → Matrix α α ℝ) (a b : Fin (n + 1) → (α → ℝ)) (z : ℝ),
      a 0 = b ⟨n, Nat.lt_succ_self n⟩ →
      let prodMat : ∀ (l r : ℕ), l ≤ r → r ≤ n → Matrix α α ℝ := fun l r _ _ =>
        ((List.finRange n).filter (fun j => l ≤ j.1 ∧ j.1 < r)).reverse.foldl
          (fun acc j => acc * K j) 1
      let p (j : Fin n) : α → ℝ :=
        (K j).mulVec (a j.castSucc) - a j.succ
      let q (j : Fin n) : α → ℝ :=
        (K j)ᵀ.mulVec (b j.succ) - b j.castSucc
      z * dotProduct ((prodMat 0 n (Nat.zero_le n) le_rfl).mulVec (a 0) - a ⟨n, Nat.lt_succ_self n⟩)
            (b ⟨n, Nat.lt_succ_self n⟩) =
        z * ((∑ j : Fin n, dotProduct (p j) (b j.succ)) +
             ∑ j : Fin n, ∑ k : Fin n,
               if hjk : j.1 < k.1 then
                 dotProduct ((prodMat (j.1 + 1) k.1 hjk (le_of_lt k.2)).mulVec (p j)) (q k)
               else 0)) ∧
    (∀ (d : ℕ) (𝒞 : Type) [Fintype 𝒞] (_hd : 3 ≤ d)
      (N2 N1 Dg : 𝒞 → ℝ) (Dtot c_bas C' : ℝ),
      0 < c_bas → 0 < C' →
      (∀ γ, 0 ≤ N2 γ ∧ 0 ≤ N1 γ ∧ 0 ≤ Dg γ) →
      (∀ γ, (N2 γ) ^ (2 + 4 / (d : ℝ)) ≤ C' * Dg γ * (N1 γ) ^ (4 / (d : ℝ))) →
      c_bas * ∑ γ, Dg γ ≤ Dtot →
      (Real.sqrt (∑ γ, (N2 γ) ^ 2)) ^ (2 + 4 / (d : ℝ)) ≤
        (C' * ((Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ))) / c_bas) * Dtot *
          (∑ γ, N1 γ) ^ (4 / (d : ℝ))) ∧
    (∀ (d : ℕ), 3 ≤ d →
      2 + (164 / 75 : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 ≤ -0.44 ∧
      (d : ℝ) / 2 < 4 * (d : ℝ) / 5 ∧
      sigmaExp d < (d : ℝ) - ((d : ℝ) + 2) / 2 ∧
      (1 / 100 : ℝ) < 2 * ((d : ℝ) - 1 - 1 / 100) - (d : ℝ)) ∧
    (∀ r v : ℝ, 0 ≤ r → 0 ≤ v →
      |r / (1 + r) - v| ≤ |r - v / (1 + v)| + 2 * v ^ 2) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (I : DampedCapacityInputs d C),
      ∃ β₁ C_err : ℝ, I.β₀ ≤ β₁ ∧ 0 < C_err ∧
        ∀ β ≥ β₁, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
          z ∈ Set.Icc (0 : ℝ) 1 →
          (∀ j : Fin d, (x j).natAbs +
            Nat.ceil (50 * I.κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) + C.range < N) →
          |I.rVal β N x z - I.vVal β z / (1 + I.vVal β z)| ≤
            C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
          |I.dVal β N x z - I.vVal β z| ≤
            C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) :=
  ⟨fun _ _ U z y hU hz0 hz1 => dampedEnergy_contraction_transfer U z y hU hz0 hz1,
   fun _ _ _ src dst c F Y c_min hcmin hc => weighted_flow_pairing src dst c F Y c_min hcmin hc,
   fun _ _ _ i D₀ U z q_z c_z X_z ε_z f_z h_star hi hU hz0 hz1 hUD hfi hhi hD hbd hhit hX hε =>
     damped_nonreversible_capacity_comparison i D₀ U z q_z c_z X_z ε_z f_z h_star hi hU hz0 hz1
       hUD hfi hhi hD hbd hhit hX hε,
   fun _ _ _ n K a b z _ => discrete_duhamel_identity n K a b z,
   fun _ _ _ hd N2 N1 Dg Dtot c_bas C' hcbas hC' hnn hnash hDtot =>
     coset_nash_holder_aggregation hd N2 N1 Dg Dtot c_bas C' hcbas hC' hnn hnash hDtot,
   all_dim_exponents,
   one_lipschitz_return_transfer,
   fun _ C I => theorem_6_4_pointwise_comparison C I⟩

end HeisenbergFerromagnet
