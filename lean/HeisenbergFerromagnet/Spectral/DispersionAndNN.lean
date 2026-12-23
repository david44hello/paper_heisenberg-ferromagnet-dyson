-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ## Elementary Cosine Taylor Inequalities -/

/-- Exact 6th-order alternating Taylor sandwich for `cos θ`:
`0 ≤ (1 - cos θ) - (θ^2 / 2 - θ^4 / 24) ≤ θ^6 / 720` for all `θ : ℝ`. -/
lemma one_sub_cos_taylor_bounds (θ : ℝ) :
    0 ≤ (1 - Real.cos θ) - (θ ^ 2 / 2 - θ ^ 4 / 24) ∧
    (1 - Real.cos θ) - (θ ^ 2 / 2 - θ ^ 4 / 24) ≤ θ ^ 6 / 720 := by
  suffices h : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24) ∧
      (1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24) ≤ t ^ 6 / 720 by
    by_cases hθ : 0 ≤ θ
    · exact h θ hθ
    · have hneg := h (-θ) (by linarith)
      simpa [Real.cos_neg, even_two.neg_pow, (by decide : Even 4).neg_pow,
        (by decide : Even 6).neg_pow] using hneg
  intro t ht
  -- Step-by-step nonnegativity on `[0, ∞)` by derivative monotonicity
  have hnonneg : ∀ (f f' : ℝ → ℝ),
      (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 → (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := by
    intro f f' hf hf0 hpos x hx
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hf y).deriv]; exact hpos y (Set.mem_Ici.mp (interior_subset hy)))
    simpa [hf0] using hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := hnonneg
    (fun x => x - Real.sin x) (fun x => 1 - Real.cos x)
    (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
    (by simp) (fun x _ => by linarith [Real.cos_le_one x])
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := hnonneg
    (fun x => Real.cos x - (1 - x ^ 2 / 2)) (fun x => x - Real.sin x)
    (fun x => by
      have hd := (Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
      convert hd using 1; norm_num; ring)
    (by simp) h1
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := hnonneg
    (fun x => Real.sin x - (x - x ^ 3 / 6)) (fun x => Real.cos x - (1 - x ^ 2 / 2))
    (fun x => by
      have hd : HasDerivAt (fun y : ℝ => Real.sin y - (y - y ^ 3 / 6))
          (Real.cos x - (1 - (3 : ℕ) * x ^ (3 - 1) / 6)) x :=
        (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
      exact hd.congr_deriv (by norm_num; ring))
    (by simp) h2
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := hnonneg
    (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
    (fun x => Real.sin x - (x - x ^ 3 / 6))
    (fun x => by
      have hd : HasDerivAt (fun y : ℝ => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
          ((0 - (2 : ℕ) * x ^ (2 - 1) / 2 + (4 : ℕ) * x ^ (4 - 1) / 24) - -Real.sin x) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      exact hd.congr_deriv (by norm_num; ring))
    (by simp) h3
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := hnonneg
    (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
    (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
    (fun x => by
      have hd : HasDerivAt (fun y : ℝ => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
          ((1 - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120) - Real.cos x) x :=
        (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
      exact hd.congr_deriv (by norm_num; ring))
    (by simp) h4
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := hnonneg
    (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
    (fun x => by
      have hd : HasDerivAt (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
          (-Real.sin x - (0 - (2 : ℕ) * x ^ (2 - 1) / 2 + (4 : ℕ) * x ^ (4 - 1) / 24 -
            (6 : ℕ) * x ^ (6 - 1) / 720)) x :=
        (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
      exact hd.congr_deriv (by norm_num; ring))
    (by simp) h5
  constructor
  · linarith [h4 t ht]
  · linarith [h6 t ht]

/-! ## General Finite-Range Coupling Spectral Properties -/

lemma FiniteRangeCoupling.spin_pos {d : ℕ} (C : FiniteRangeCoupling d) : 0 < C.spin := by
  unfold FiniteRangeCoupling.spin
  have : (0 : ℝ) < (C.S_twice : ℝ) := Nat.cast_pos.mpr C.hS_pos
  linarith

lemma FiniteRangeCoupling.stiffnessMatrix_quadForm {d : ℕ} (C : FiniteRangeCoupling d)
    (u : Fin d → ℝ) :
    dotProduct u (C.stiffnessMatrix.mulVec u) =
      (C.spin / 2) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, u j * (v j : ℝ)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, FiniteRangeCoupling.stiffnessMatrix, Matrix.of_apply]
  have h1 : ∀ a : Fin d, u a * ∑ b : Fin d,
      ((C.spin / 2) * ∑ v ∈ C.support, C.J v * (v a : ℝ) * (v b : ℝ)) * u b =
      (C.spin / 2) * ∑ v ∈ C.support, C.J v * ((u a * (v a : ℝ)) * ∑ b : Fin d, u b * (v b : ℝ)) := by
    intro a
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ b : Fin d, u a * ((C.spin / 2 * ∑ v ∈ C.support, C.J v * ↑(v a) * ↑(v b)) * u b)
        = ∑ b : Fin d, ∑ v ∈ C.support,
            (C.spin / 2) * (C.J v * ((u a * ↑(v a)) * (u b * ↑(v b)))) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v ∈ C.support, ∑ b : Fin d,
            (C.spin / 2) * (C.J v * ((u a * ↑(v a)) * (u b * ↑(v b)))) := Finset.sum_comm
      _ = ∑ v ∈ C.support, (C.spin / 2) * (C.J v * ((u a * ↑(v a)) * ∑ b : Fin d, u b * ↑(v b))) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

lemma FiniteRangeCoupling.stiffnessMatrix_posDef {d : ℕ} (C : FiniteRangeCoupling d) :
    C.stiffnessMatrix.PosDef := by
  have hsymm : C.stiffnessMatrix.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, FiniteRangeCoupling.stiffnessMatrix,
      Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun u hu => ?_⟩
  simp only [star_trivial]
  rw [C.stiffnessMatrix_quadForm]
  have hspin : 0 < C.spin / 2 := by linarith [C.spin_pos]
  have hsum_nonneg : 0 ≤ ∑ v ∈ C.support, C.J v * (∑ j : Fin d, u j * (v j : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun v hv => mul_nonneg (C.hJ_nonneg v) (sq_nonneg _)
  refine mul_pos hspin (lt_of_le_of_ne hsum_nonneg ?_)
  intro hzero
  have hall : ∀ v ∈ C.support, ∑ j : Fin d, u j * (v j : ℝ) = 0 := fun v hv => by
    have hterm : C.J v * (∑ j : Fin d, u j * (v j : ℝ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (C.hJ_nonneg w) (sq_nonneg _))).mp
        hzero.symm v hv
    have hJv : 0 < C.J v := (C.hJ_support v).mp hv
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hJv.ne')
  -- The orthogonal lattice `{v | ∑ j, u j * v j = 0}` is an `AddSubgroup` containing `C.support`
  let S_orth : AddSubgroup (Fin d → ℤ) :=
    { carrier := {v : Fin d → ℤ | ∑ j : Fin d, u j * (v j : ℝ) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ∑ j : Fin d, u j * (a j : ℝ) = 0 at ha
        change ∑ j : Fin d, u j * (b j : ℝ) = 0 at hb
        change ∑ j : Fin d, u j * ((a j + b j : ℤ) : ℝ) = 0
        simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
        linarith
      neg_mem' := fun {a} ha => by
        change ∑ j : Fin d, u j * (a j : ℝ) = 0 at ha
        change ∑ j : Fin d, u j * ((-a j : ℤ) : ℝ) = 0
        simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
        linarith }
  have htop : (⊤ : AddSubgroup (Fin d → ℤ)) ≤ S_orth := by
    rw [← C.hJ_gen, AddSubgroup.closure_le]
    intro v hv
    exact hall v hv
  apply hu
  funext a
  have hmem : signedBasisVec d a true ∈ S_orth := htop trivial
  change ∑ j : Fin d, u j * ((signedBasisVec d a true j : ℤ) : ℝ) = 0 at hmem
  simpa [signedBasisVec] using hmem

lemma FiniteRangeCoupling.support_nonempty {d : ℕ} (C : FiniteRangeCoupling d) :
    C.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have htop := C.hJ_gen
  rw [h, Finset.coe_empty, AddSubgroup.closure_empty] at htop
  have hd0 : 0 < d := by have := C.hd; omega
  have h0 : (signedBasisVec d ⟨0, hd0⟩ true : Fin d → ℤ) ∈ (⊥ : AddSubgroup (Fin d → ℤ)) := by
    rw [htop]; trivial
  rw [AddSubgroup.mem_bot] at h0
  have h00 := congr_fun h0 ⟨0, hd0⟩
  simp [signedBasisVec] at h00

lemma FiniteRangeCoupling.stiffnessMatrix_det_pos {d : ℕ} (C : FiniteRangeCoupling d) :
    0 < C.stiffnessMatrix.det :=
  C.stiffnessMatrix_posDef.det_pos

lemma FiniteRangeCoupling.kappa_pos {d : ℕ} (C : FiniteRangeCoupling d) : 0 < C.kappa := by
  unfold FiniteRangeCoupling.kappa
  have hdet := C.stiffnessMatrix_det_pos
  have h1 : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < Real.sqrt C.stiffnessMatrix.det := Real.sqrt_pos.mpr hdet
  exact inv_pos.mpr (mul_pos h1 h2)

lemma FiniteRangeCoupling.quarticConst_pos {d : ℕ} (C : FiniteRangeCoupling d) :
    0 < C.quarticConst := by
  unfold FiniteRangeCoupling.quarticConst
  have hspin : 0 < C.spin / 32 := by linarith [C.spin_pos]
  obtain ⟨v₀, hv₀⟩ := C.support_nonempty
  have hv₀_ne : FiniteRangeCoupling.vecReal v₀ ≠ 0 := by
    intro h0
    have hvz : v₀ = 0 := by
      funext j
      have := congr_fun h0 j
      simpa [FiniteRangeCoupling.vecReal] using this
    rw [hvz] at hv₀
    have := (C.hJ_support 0).mp hv₀
    linarith [C.hJ_zero]
  have hinv_pd : C.stiffnessMatrix⁻¹.PosDef := C.stiffnessMatrix_posDef.inv
  have hquad_pos : 0 < dotProduct (FiniteRangeCoupling.vecReal v₀)
      (C.stiffnessMatrix⁻¹.mulVec (FiniteRangeCoupling.vecReal v₀)) := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hinv_pd).2 hv₀_ne
    simpa [star_trivial] using h
  have hterm_pos : 0 < C.J v₀ *
      (dotProduct (FiniteRangeCoupling.vecReal v₀)
        (C.stiffnessMatrix⁻¹.mulVec (FiniteRangeCoupling.vecReal v₀))) ^ 2 :=
    mul_pos ((C.hJ_support v₀).mp hv₀) (sq_pos_of_pos hquad_pos)
  have hsum_pos : 0 < ∑ v ∈ C.support, C.J v *
      (dotProduct (FiniteRangeCoupling.vecReal v)
        (C.stiffnessMatrix⁻¹.mulVec (FiniteRangeCoupling.vecReal v))) ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun v => C.J v * (dotProduct (FiniteRangeCoupling.vecReal v)
        (C.stiffnessMatrix⁻¹.mulVec (FiniteRangeCoupling.vecReal v))) ^ 2)
      (fun v _ => mul_nonneg (C.hJ_nonneg v) (sq_nonneg _)) hv₀)
  exact mul_pos hspin hsum_pos

lemma FiniteRangeCoupling.dispersion_nonneg {d : ℕ} (C : FiniteRangeCoupling d)
    (k : Fin d → ℝ) : 0 ≤ C.dispersion k := by
  unfold FiniteRangeCoupling.dispersion
  refine mul_nonneg C.spin_pos.le (Finset.sum_nonneg fun v _ => ?_)
  exact mul_nonneg (C.hJ_nonneg v) (by linarith [Real.cos_le_one (∑ j : Fin d, k j * (v j : ℝ))])

lemma FiniteRangeCoupling.dispersion_eq_zero_iff {d : ℕ} (C : FiniteRangeCoupling d)
    {k : Fin d → ℝ} (hk : k ∈ brillouinZone d) : C.dispersion k = 0 ↔ k = 0 := by
  constructor
  · intro h0
    unfold FiniteRangeCoupling.dispersion at h0
    have hsum0 : ∑ v ∈ C.support, C.J v * (1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) = 0 :=
      (mul_eq_zero.mp h0).resolve_left C.spin_pos.ne'
    have hall : ∀ v ∈ C.support, ∃ m : ℤ, ∑ j : Fin d, k j * (v j : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      intro v hv
      have ht : C.J v * (1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
          mul_nonneg (C.hJ_nonneg w) (by linarith [Real.cos_le_one (∑ j, k j * (w j : ℝ))]))).mp
          hsum0 v hv
      have hcos1 : Real.cos (∑ j : Fin d, k j * (v j : ℝ)) = 1 := by
        have := (mul_eq_zero.mp ht).resolve_left ((C.hJ_support v).mp hv).ne'
        linarith
      have hsin0 : Real.sin ((∑ j : Fin d, k j * (v j : ℝ)) / 2) = 0 := by
        have hdouble := Real.cos_two_mul' ((∑ j : Fin d, k j * (v j : ℝ)) / 2)
        have hsq := Real.sin_sq_add_cos_sq ((∑ j : Fin d, k j * (v j : ℝ)) / 2)
        have h2 : 2 * ((∑ j : Fin d, k j * (v j : ℝ)) / 2) = ∑ j : Fin d, k j * (v j : ℝ) := by ring
        rw [h2, hcos1] at hdouble
        exact sq_eq_zero_iff.mp (by linarith)
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
      exact ⟨m, by linarith⟩
    let S_per : AddSubgroup (Fin d → ℤ) :=
      { carrier := {v : Fin d → ℤ | ∃ m : ℤ, ∑ j : Fin d, k j * (v j : ℝ) = (m : ℝ) * (2 * Real.pi)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {a b} ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
          rw [hma, hmb]; ring⟩
        neg_mem' := fun {a} ⟨ma, hma⟩ => ⟨-ma, by
          simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
          rw [hma]; ring⟩ }
    have htop : (⊤ : AddSubgroup (Fin d → ℤ)) ≤ S_per := by
      rw [← C.hJ_gen, AddSubgroup.closure_le]
      intro v hv
      exact hall v hv
    funext a
    obtain ⟨m, hm⟩ := htop (show signedBasisVec d a true ∈ (⊤ : AddSubgroup (Fin d → ℤ)) from trivial)
    have hka : k a = (m : ℝ) * (2 * Real.pi) := by simpa [signedBasisVec] using hm
    have hmem : k a ∈ Set.Icc (-Real.pi) Real.pi := hk a (Set.mem_univ a)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm_le : (m : ℝ) ≤ 1 / 2 := by nlinarith [hmem.2]
    have hm_ge : -(1 / 2 : ℝ) ≤ (m : ℝ) := by nlinarith [hmem.1]
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        linarith
    simp [hka, hm0]
  · intro hk0
    subst hk0
    simp [FiniteRangeCoupling.dispersion]

lemma FiniteRangeCoupling.dispersion_quartic_taylor {d : ℕ} (C : FiniteRangeCoupling d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : Fin d → ℝ,
      |C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k)| ≤
        C₀ * (∑ j : Fin d, (k j) ^ 2) ^ 3 := by
  let M : ℝ := (C.spin / 720) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 3
  refine ⟨M + 1, by
    have hM : 0 ≤ M := mul_nonneg (by linarith [C.spin_pos])
      (Finset.sum_nonneg fun v _ => mul_nonneg (C.hJ_nonneg v) (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) 3))
    linarith, fun k => ?_⟩
  have hdiff : C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k) =
      C.spin * ∑ v ∈ C.support, C.J v *
        ((1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) -
          ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2 - (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24)) := by
    rw [FiniteRangeCoupling.dispersion, C.stiffnessMatrix_quadForm, FiniteRangeCoupling.quarticForm]
    have h1 : C.spin / 2 * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 2 =
        C.spin * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : C.spin / 24 * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 =
        C.spin * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1, h2, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hdiff]
  have hnonneg : 0 ≤ C.spin * ∑ v ∈ C.support, C.J v *
      ((1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) -
        ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2 - (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24)) :=
    mul_nonneg C.spin_pos.le (Finset.sum_nonneg fun v _ =>
      mul_nonneg (C.hJ_nonneg v) (one_sub_cos_taylor_bounds _).1)
  rw [abs_of_nonneg hnonneg]
  have hcs : ∀ v : Fin d → ℤ, (∑ j : Fin d, k j * (v j : ℝ)) ^ 6 ≤
      (∑ j : Fin d, (k j) ^ 2) ^ 3 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 3 := fun v => by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) k (fun j => (v j : ℝ))
    calc (∑ j : Fin d, k j * (v j : ℝ)) ^ 6
        = ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2) ^ 3 := by ring
      _ ≤ ((∑ j : Fin d, (k j) ^ 2) * (∑ j : Fin d, ((v j : ℝ)) ^ 2)) ^ 3 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 3
      _ = (∑ j : Fin d, (k j) ^ 2) ^ 3 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 3 := mul_pow _ _ 3
  have hle : C.spin * ∑ v ∈ C.support, C.J v *
      ((1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) -
        ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2 - (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24)) ≤
      M * (∑ j : Fin d, (k j) ^ 2) ^ 3 := by
    calc C.spin * ∑ v ∈ C.support, C.J v *
          ((1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) -
            ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2 - (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24))
        ≤ C.spin * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, k j * (v j : ℝ)) ^ 6 / 720) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (one_sub_cos_taylor_bounds _).2 (C.hJ_nonneg v)) C.spin_pos.le
      _ ≤ C.spin * ∑ v ∈ C.support, C.J v *
            ((∑ j : Fin d, (k j) ^ 2) ^ 3 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 3 / 720) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hcs v) (by norm_num))
              (C.hJ_nonneg v)) C.spin_pos.le
      _ = M * (∑ j : Fin d, (k j) ^ 2) ^ 3 := by
          simp only [M, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
  have hk_nn : 0 ≤ (∑ j : Fin d, (k j) ^ 2) ^ 3 :=
    pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) 3
  nlinarith

lemma FiniteRangeCoupling.dispersion_coercive {d : ℕ} (C : FiniteRangeCoupling d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k ∈ brillouinZone d,
      c₁ * ∑ j : Fin d, (k j) ^ 2 ≤ C.dispersion k := by
  -- Step 1: Uniform lower bound `λ_min > 0` for `kᵀ D k ≥ λ_min * ∑ (k j)^2` via unit sphere compactness
  let S : Set (Fin d → ℝ) := {u : Fin d → ℝ | ∑ j : Fin d, (u j) ^ 2 = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (by fun_prop) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hsq : (u j) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i : Fin d => (u i) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
      linarith [show ∑ i : Fin d, (u i) ^ 2 = 1 from hu]
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (u j), abs_nonneg (u j)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hd0 : 0 < d := by have := C.hd; omega
  have hS_ne : S.Nonempty := ⟨fun j => if j = ⟨0, hd0⟩ then 1 else 0, by
    simp [S]⟩
  have hquad_cont : Continuous (fun u : Fin d → ℝ => dotProduct u (C.stiffnessMatrix.mulVec u)) := by
    simp_rw [C.stiffnessMatrix_quadForm]; fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_compact.exists_isMinOn hS_ne hquad_cont.continuousOn
  set lam : ℝ := dotProduct u₀ (C.stiffnessMatrix.mulVec u₀)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have : ∑ j : Fin d, (u₀ j) ^ 2 = 0 := by simp [h0]
    linarith [show ∑ j : Fin d, (u₀ j) ^ 2 = 1 from hu₀_mem]
  have hlam_pos : 0 < lam := by
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp C.stiffnessMatrix_posDef).2 hu₀_ne
    simpa [lam, star_trivial] using this
  have hquad_lower : ∀ k : Fin d → ℝ, lam * ∑ j : Fin d, (k j) ^ 2 ≤
      dotProduct k (C.stiffnessMatrix.mulVec k) := fun k => by
    by_cases hk0 : ∑ j : Fin d, (k j) ^ 2 = 0
    · have hk : k = 0 := by
        funext j
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hk0 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp this
      subst hk
      simp [Matrix.mulVec_zero]
    · have hk_pos : 0 < ∑ j : Fin d, (k j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hk0)
      set r : ℝ := Real.sqrt (∑ j : Fin d, (k j) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
      have hr2 : r ^ 2 = ∑ j : Fin d, (k j) ^ 2 := Real.sq_sqrt hk_pos.le
      let u : Fin d → ℝ := fun j => k j / r
      have hu_mem : u ∈ S := by
        change ∑ j : Fin d, (k j / r) ^ 2 = 1
        simp_rw [div_pow, ← Finset.sum_div, hr2]
        exact div_self hk_pos.ne'
      have hle : lam ≤ dotProduct u (C.stiffnessMatrix.mulVec u) := hu₀_min hu_mem
      have hscale : dotProduct u (C.stiffnessMatrix.mulVec u) =
          dotProduct k (C.stiffnessMatrix.mulVec k) / (∑ j : Fin d, (k j) ^ 2) := by
        simp only [C.stiffnessMatrix_quadForm, u]
        have hsum_u : ∀ v ∈ C.support, (∑ j : Fin d, k j / r * (v j : ℝ)) ^ 2 =
            (∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / (∑ j : Fin d, (k j) ^ 2) := fun v _ => by
          have : ∑ j : Fin d, k j / r * (v j : ℝ) = (∑ j : Fin d, k j * (v j : ℝ)) / r := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, div_pow, Real.sq_sqrt hk_pos.le]
        rw [Finset.sum_congr rfl fun v hv => by rw [hsum_u v hv, ← mul_div_assoc],
          ← Finset.sum_div, ← mul_div_assoc]
      rw [hscale, le_div_iff₀ hk_pos] at hle
      exact hle
  -- Step 2: Quartic upper bound `Q(k) ≤ C_Q (∑ (k j)^2)^2`
  let C_Q : ℝ := (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2 + 1
  have hCQ_pos : 0 < C_Q := by
    have : 0 ≤ (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2 :=
      mul_nonneg (by linarith [C.spin_pos]) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (C.hJ_nonneg v) (sq_nonneg _))
    dsimp only [C_Q]
    linarith
  have hQ_le : ∀ k : Fin d → ℝ, C.quarticForm k ≤ C_Q * (∑ j : Fin d, (k j) ^ 2) ^ 2 := fun k => by
    unfold FiniteRangeCoupling.quarticForm
    have hcs : ∀ v : Fin d → ℤ, (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 ≤
        (∑ j : Fin d, (k j) ^ 2) ^ 2 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2 := fun v => by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) k (fun j => (v j : ℝ))
      calc (∑ j : Fin d, k j * (v j : ℝ)) ^ 4
          = ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ j : Fin d, (k j) ^ 2) * (∑ j : Fin d, ((v j : ℝ)) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = (∑ j : Fin d, (k j) ^ 2) ^ 2 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2 := mul_pow _ _ 2
    have h1 : (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 ≤
        ((C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) *
          (∑ j : Fin d, (k j) ^ 2) ^ 2 := by
      calc (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 4
          ≤ (C.spin / 24) * ∑ v ∈ C.support, C.J v *
              ((∑ j : Fin d, (k j) ^ 2) ^ 2 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hcs v) (C.hJ_nonneg v)) (by linarith [C.spin_pos])
        _ = ((C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) *
              (∑ j : Fin d, (k j) ^ 2) ^ 2 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => by ring
    dsimp only [C_Q]
    nlinarith [sq_nonneg (∑ j : Fin d, (k j) ^ 2)]
  -- Step 3: Near `0` (`∑ (k j)^2 ≤ r0`) we have `ε(k) ≥ (lam / 2) ∑ (k j)^2`; outside use compactness
  set r0 : ℝ := lam / (2 * C_Q)
  have hr0_pos : 0 < r0 := by positivity
  have hnear : ∀ k : Fin d → ℝ, ∑ j : Fin d, (k j) ^ 2 ≤ r0 →
      (lam / 2) * ∑ j : Fin d, (k j) ^ 2 ≤ C.dispersion k := fun k hkr => by
    have hdisp_ge : dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k ≤ C.dispersion k := by
      have hdiff : C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k) =
          C.spin * ∑ v ∈ C.support, C.J v *
            ((1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))) -
              ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2 - (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24)) := by
        rw [FiniteRangeCoupling.dispersion, C.stiffnessMatrix_quadForm, FiniteRangeCoupling.quarticForm]
        have h1 : C.spin / 2 * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 2 =
            C.spin * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, k j * (v j : ℝ)) ^ 2 / 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have h2 : C.spin / 24 * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 4 =
            C.spin * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, k j * (v j : ℝ)) ^ 4 / 24) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      have hnn : 0 ≤ C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k) := by
        rw [hdiff]
        exact mul_nonneg C.spin_pos.le (Finset.sum_nonneg fun v _ =>
          mul_nonneg (C.hJ_nonneg v) (one_sub_cos_taylor_bounds _).1)
      linarith
    have hql := hquad_lower k
    have hqu := hQ_le k
    have hkn : 0 ≤ ∑ j : Fin d, (k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hQr : C_Q * (∑ j : Fin d, (k j) ^ 2) ^ 2 ≤ (lam / 2) * ∑ j : Fin d, (k j) ^ 2 := by
      have : C_Q * ∑ j : Fin d, (k j) ^ 2 ≤ lam / 2 := by
        have := mul_le_mul_of_nonneg_left hkr hCQ_pos.le
        have hsimp : C_Q * r0 = lam / 2 := by simp only [r0]; field_simp [hCQ_pos.ne']
        linarith
      nlinarith
    linarith
  let K : Set (Fin d → ℝ) := brillouinZone d ∩ {k : Fin d → ℝ | r0 ≤ ∑ j : Fin d, (k j) ^ 2}
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop))
  by_cases hK_ne : K.Nonempty
  · have hdisp_cont : Continuous C.dispersion := by
      unfold FiniteRangeCoupling.dispersion; fun_prop
    obtain ⟨k_min, hk_min_mem, hk_min⟩ := hK_compact.exists_isMinOn hK_ne hdisp_cont.continuousOn
    have hk_min_ne : k_min ≠ 0 := by
      intro h0
      have : ∑ j : Fin d, (k_min j) ^ 2 = 0 := by simp [h0]
      linarith [show r0 ≤ ∑ j : Fin d, (k_min j) ^ 2 from hk_min_mem.2]
    have hmin_pos : 0 < C.dispersion k_min :=
      lt_of_le_of_ne (C.dispersion_nonneg k_min) (Ne.symm fun h => hk_min_ne ((C.dispersion_eq_zero_iff hk_min_mem.1).mp h))
    have hmax_bz : ∀ k ∈ brillouinZone d, ∑ j : Fin d, (k j) ^ 2 ≤ (d : ℝ) * Real.pi ^ 2 := fun k hk => by
      calc ∑ j : Fin d, (k j) ^ 2
          ≤ ∑ _ : Fin d, Real.pi ^ 2 := Finset.sum_le_sum fun j _ => by
            have h1 := hk j (Set.mem_univ j)
            have habs : |k j| ≤ Real.pi := abs_le.mpr h1
            nlinarith [sq_abs (k j), abs_nonneg (k j), Real.pi_pos]
        _ = (d : ℝ) * Real.pi ^ 2 := by simp
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := C.hd; omega : 0 < d)
    set c₁ : ℝ := min (lam / 2) (C.dispersion k_min / ((d : ℝ) * Real.pi ^ 2))
    refine ⟨c₁, lt_min (by positivity) (by positivity), fun k hk => ?_⟩
    by_cases hkr : ∑ j : Fin d, (k j) ^ 2 ≤ r0
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        (hnear k hkr)
    · have hkK : k ∈ K := ⟨hk, le_of_not_ge hkr⟩
      have hge : C.dispersion k_min ≤ C.dispersion k := hk_min hkK
      have hmul : C.dispersion k_min / ((d : ℝ) * Real.pi ^ 2) * ∑ j : Fin d, (k j) ^ 2 ≤
          C.dispersion k_min := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (hmax_bz k hk) hmin_pos.le
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hmul).trans hge
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨lam / 2, by positivity, fun k hk => hnear k ?_⟩
    by_contra hlt
    have hkK : k ∈ K := ⟨hk, le_of_lt (not_le.mp hlt)⟩
    rw [hK_ne] at hkK
    exact hkK

/-! ## Exact 3D Nearest-Neighbor Specialization -/

private lemma nn3DSupport_eq :
    nn3DSupport =
      {signedBasisVec 3 0 true, signedBasisVec 3 0 false,
       signedBasisVec 3 1 true, signedBasisVec 3 1 false,
       signedBasisVec 3 2 true, signedBasisVec 3 2 false} := by
  decide

lemma nn3D_dyson_constants (S_twice : ℕ) (hS : 0 < S_twice) :
    let C := nn3D S_twice hS
    C.e₀ = -3 * C.spin ^ 2 ∧
    C.stiffnessMatrix = C.spin • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    C.stiffnessMatrix.det = C.spin ^ 3 ∧
    C.kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))⁻¹ ∧
    C.quarticConst = 3 / (16 * C.spin) ∧
    C.kappa * C.quarticConst =
      3 / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) := by
  set C := nn3D S_twice hS
  have hS_pos : 0 < C.spin := C.spin_pos
  have hw : C.wSite = 6 := by
    unfold FiniteRangeCoupling.wSite
    have hclean : ∑ v ∈ C.support, C.J v = ∑ _ ∈ nn3DSupport, (1 : ℝ) :=
      Finset.sum_congr rfl fun v hv => by simp [C, nn3D, hv]
    rw [hclean, Finset.sum_const, show nn3DSupport.card = 6 by decide]
    norm_num
  have he0 : C.e₀ = -3 * C.spin ^ 2 := by
    unfold FiniteRangeCoupling.e₀; rw [hw]; ring
  have hD : C.stiffnessMatrix = C.spin • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    simp only [FiniteRangeCoupling.stiffnessMatrix, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hclean : ∑ v ∈ C.support, C.J v * (v a : ℝ) * (v b : ℝ) =
        ∑ v ∈ nn3DSupport, (v a : ℝ) * (v b : ℝ) :=
      Finset.sum_congr rfl fun v hv => by simp [C, nn3D, hv]
    rw [hclean, nn3DSupport_eq]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    fin_cases a <;> fin_cases b <;> simp [signedBasisVec] <;> ring
  have hdet : C.stiffnessMatrix.det = C.spin ^ 3 := by
    rw [hD, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hkappa : C.kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))⁻¹ := by
    unfold FiniteRangeCoupling.kappa
    rw [hdet]
    congr 1
    have h4 : (4 * Real.pi) ^ ((3 : ℝ) / 2) = 8 * Real.pi ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) Real.pi_pos.le]
      have h4_32 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4_32]
    have hS3 : Real.sqrt (C.spin ^ 3) = C.spin ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      norm_num
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl, h4, hS3, mul_assoc]
  have hDinv : C.stiffnessMatrix⁻¹ = C.spin⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hD]
    have hmul : (C.spin • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (C.spin⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
    exact Matrix.inv_eq_right_inv hmul
  have hgamma : C.quarticConst = 3 / (16 * C.spin) := by
    unfold FiniteRangeCoupling.quarticConst
    rw [hDinv]
    have hterm : ∀ v ∈ C.support,
        C.J v * (dotProduct (FiniteRangeCoupling.vecReal v)
          ((C.spin⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec (FiniteRangeCoupling.vecReal v))) ^ 2 =
        (C.spin⁻¹) ^ 2 := fun v hv => by
      have hv' : v ∈ nn3DSupport := hv
      have hJv : C.J v = 1 := by simp [C, nn3D, hv']
      have hdot : dotProduct (FiniteRangeCoupling.vecReal v)
          ((C.spin⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec (FiniteRangeCoupling.vecReal v)) =
          C.spin⁻¹ * ∑ j : Fin 3, ((v j : ℝ)) ^ 2 := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          FiniteRangeCoupling.vecReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hv_norm : ∑ j : Fin 3, ((v j : ℝ)) ^ 2 = 1 := by
        rw [nn3DSupport_eq] at hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [signedBasisVec]
      rw [hJv, hdot, hv_norm, mul_one, one_mul]
    have hcard : C.support.card = 6 := by change nn3DSupport.card = 6; decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hS_pos.ne']
    ring
  have hprod : C.kappa * C.quarticConst =
      3 / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) := by
    rw [hkappa, hgamma]
    have hpow : C.spin ^ (3 / 2 : ℝ) * C.spin = C.spin ^ (5 / 2 : ℝ) := by
      calc C.spin ^ (3 / 2 : ℝ) * C.spin
          = C.spin ^ (3 / 2 : ℝ) * C.spin ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = C.spin ^ ((3 / 2 : ℝ) + 1) := (Real.rpow_add hS_pos _ _).symm
        _ = C.spin ^ (5 / 2 : ℝ) := by norm_num
    rw [inv_mul_eq_div, div_div]
    congr 1
    calc 16 * C.spin * (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))
        = 128 * Real.pi ^ (3 / 2 : ℝ) * (C.spin ^ (3 / 2 : ℝ) * C.spin) := by ring
      _ = 128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ) := by rw [hpow]
  exact ⟨he0, hD, hdet, hkappa, hgamma, hprod⟩

theorem t01_dispersion_stiffness_and_3d_dyson_constants :
    (∀ (d : ℕ) (C : FiniteRangeCoupling d),
      C.stiffnessMatrix.PosDef ∧
      0 < C.stiffnessMatrix.det ∧
      0 < C.kappa ∧
      0 < C.quarticConst ∧
      (∀ k : Fin d → ℝ, 0 ≤ C.dispersion k) ∧
      (∀ k ∈ brillouinZone d, C.dispersion k = 0 ↔ k = 0) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k ∈ brillouinZone d,
        c₁ * ∑ j : Fin d, (k j) ^ 2 ≤ C.dispersion k) ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : Fin d → ℝ,
        |C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k)| ≤
          C₀ * (∑ j : Fin d, (k j) ^ 2) ^ 3)) ∧
    (∀ (S_twice : ℕ) (hS : 0 < S_twice),
      let C := nn3D S_twice hS
      C.e₀ = -3 * C.spin ^ 2 ∧
      C.stiffnessMatrix = C.spin • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      C.stiffnessMatrix.det = C.spin ^ 3 ∧
      C.kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))⁻¹ ∧
      C.quarticConst = 3 / (16 * C.spin) ∧
      C.kappa * C.quarticConst =
        3 / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ))) :=
  ⟨fun _ C => ⟨C.stiffnessMatrix_posDef, C.stiffnessMatrix_det_pos, C.kappa_pos,
    C.quarticConst_pos, C.dispersion_nonneg, fun _ hk => C.dispersion_eq_zero_iff hk,
    C.dispersion_coercive, C.dispersion_quartic_taylor⟩,
   nn3D_dyson_constants⟩

end HeisenbergFerromagnet
