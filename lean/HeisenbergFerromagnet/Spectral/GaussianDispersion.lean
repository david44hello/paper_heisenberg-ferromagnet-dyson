-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
import HeisenbergFerromagnet.Spectral.DispersionAndNN
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-!
# Gaussian Dispersion Expansion, Ideal-Magnon Tonelli Series, and Goldstone Polylogs (`t04`)

Unconditional proof of Lemma 7.3 (heat-kernel expansion `p_t^{site}(0)`), the Tonelli
representation and magnetic-field antiderivative of `n_{S,J}^{sw}` and `f_{S,J}^{sw}`,
uniform two-term polylogarithm expansions (7.16)–(7.17), and the 3D/4D Goldstone
polylogarithm identities.
-/

/-! ## 1. Elementary Real Inequalities and 1D Gaussian Moments -/

private lemma exp_sub_one_sub_abs_le {u : ℝ} (hu : |u| ≤ 2) :
    |Real.exp u - (1 + u)| ≤ 8 * u ^ 2 := by
  have h1 : Real.exp u ≥ 1 + u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg (by linarith)]
  -- Prove `exp u - (1 + u) ≤ 8 u^2` via `exp u - (1 + u) ≤ (e^2 / 2) u^2` on `[-2, 2]`
  have hupper : ∀ x : ℝ, |x| ≤ 2 → Real.exp x - (1 + x) ≤ (Real.exp 2 / 2) * x ^ 2 := by
    intro x hx
    have hx_le : x ≤ 2 := (abs_le.mp hx).2
    have hnonneg : ∀ (f f' : ℝ → ℝ),
        (∀ y, HasDerivAt f (f' y) y) → f 0 = 0 →
        (∀ y ∈ Set.Icc (-2 : ℝ) 0, f' y ≤ 0) →
        (∀ y ∈ Set.Icc (0 : ℝ) 2, 0 ≤ f' y) →
        ∀ y ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ f y := by
      intro f f' hf hf0 hneg hpos y hy
      by_cases hy0 : 0 ≤ y
      · have hmono : MonotoneOn f (Set.Icc 0 2) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
            (fun z _ => (hf z).continuousAt.continuousWithinAt)
            (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
            (fun z hz => by rw [(hf z).deriv]; exact hpos z (interior_subset hz))
        simpa [hf0] using hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy.2⟩ hy0
      · have hy' : y ≤ 0 := le_of_not_ge hy0
        have hanti : AntitoneOn f (Set.Icc (-2) 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc (-2) 0)
            (fun z _ => (hf z).continuousAt.continuousWithinAt)
            (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
            (fun z hz => by rw [(hf z).deriv]; exact hneg z (interior_subset hz))
        simpa [hf0] using hanti ⟨hy.1, hy'⟩ ⟨by norm_num, le_rfl⟩ hy'
    have h1_deriv : ∀ y ∈ Set.Icc (-2 : ℝ) 2,
        Real.exp y ≤ Real.exp 2 := fun y hy => Real.exp_le_exp.mpr hy.2
    -- `g'(y) = e^2 * y - (e^y - 1)` has `g''(y) = e^2 - e^y ≥ 0` on `[-2, 2]` and `g'(0) = 0`
    have hg1 : ∀ y ∈ Set.Icc (-2 : ℝ) 0, Real.exp 2 * y - (Real.exp y - 1) ≤ 0 := by
      intro y hy
      have hmono : MonotoneOn (fun z : ℝ => Real.exp 2 * z - (Real.exp z - 1)) (Set.Icc (-2) 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (-2) 0)
          (by fun_prop)
          (fun z _ => (((hasDerivAt_id z).const_mul (Real.exp 2)).sub
            ((Real.hasDerivAt_exp z).sub (hasDerivAt_const z 1))).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            have hd : HasDerivAt (fun w : ℝ => Real.exp 2 * w - (Real.exp w - 1))
                (Real.exp 2 - Real.exp z) z := by
              have := ((hasDerivAt_id z).const_mul (Real.exp 2)).sub
                ((Real.hasDerivAt_exp z).sub (hasDerivAt_const z 1))
              exact this.congr_deriv (by ring)
            rw [hd.deriv]
            have hz2 : z ≤ 2 := le_trans (interior_subset hz).2 (by norm_num)
            linarith [Real.exp_le_exp.mpr hz2])
      have := hmono hy ⟨by norm_num, le_rfl⟩ hy.2
      simpa using this
    have hg2 : ∀ y ∈ Set.Icc (0 : ℝ) 2, 0 ≤ Real.exp 2 * y - (Real.exp y - 1) := by
      intro y hy
      have hmono : MonotoneOn (fun z : ℝ => Real.exp 2 * z - (Real.exp z - 1)) (Set.Icc 0 2) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
          (by fun_prop)
          (fun z _ => (((hasDerivAt_id z).const_mul (Real.exp 2)).sub
            ((Real.hasDerivAt_exp z).sub (hasDerivAt_const z 1))).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            have hd : HasDerivAt (fun w : ℝ => Real.exp 2 * w - (Real.exp w - 1))
                (Real.exp 2 - Real.exp z) z := by
              have := ((hasDerivAt_id z).const_mul (Real.exp 2)).sub
                ((Real.hasDerivAt_exp z).sub (hasDerivAt_const z 1))
              exact this.congr_deriv (by ring)
            rw [hd.deriv]
            linarith [Real.exp_le_exp.mpr (interior_subset hz).2])
      have := hmono ⟨le_rfl, by norm_num⟩ hy hy.1
      simpa using this
    have hmain := hnonneg
      (fun y => (Real.exp 2 / 2) * y ^ 2 - (Real.exp y - (1 + y)))
      (fun y => Real.exp 2 * y - (Real.exp y - 1))
      (fun y => by
        have hd := ((hasDerivAt_pow 2 y).const_mul (Real.exp 2 / 2)).sub
          ((Real.hasDerivAt_exp y).sub ((hasDerivAt_const y 1).add (hasDerivAt_id y)))
        exact hd.congr_deriv (by norm_num; ring))
      (by simp) hg1 hg2 x (abs_le.mp hx)
    linarith
  have he2 : Real.exp 2 ≤ 16 := by
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have h0 := hupper u hu
  nlinarith [sq_nonneg u]

private lemma exp_neg_mul_rpow_le_const_mul_rpow {c α M : ℝ} (hc : 0 < c) (hα : 0 < α) (_hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → Real.exp (-c * t ^ α) ≤ K * t ^ (-M) := by
  let m : ℕ := Nat.ceil (M / α) + 1
  have hm_ge : M ≤ (m : ℝ) * α := by
    have h1 : M / α ≤ (Nat.ceil (M / α) : ℝ) := Nat.le_ceil _
    have h2 : M / α ≤ (m : ℝ) := by
      have : (Nat.ceil (M / α) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    exact (div_le_iff₀ hα).mp h2
  let K : ℝ := (Nat.factorial m : ℝ) / c ^ m
  refine ⟨K, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  set x : ℝ := c * t ^ α
  have hx : 0 ≤ x := mul_nonneg hc.le (Real.rpow_nonneg ht0.le _)
  have hfact : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx m
  have hxm_pos : 0 < x ^ m := pow_pos (mul_pos hc (Real.rpow_pos_of_pos ht0 _)) m
  have hexp_le : Real.exp (-x) ≤ (Nat.factorial m : ℝ) / x ^ m := by
    rw [Real.exp_neg, le_div_iff₀ hxm_pos, inv_mul_le_iff₀ (Real.exp_pos x)]
    have := mul_le_mul_of_nonneg_right hfact (Nat.cast_nonneg (Nat.factorial m))
    have hfn : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [div_mul_cancel₀ _ hfn] at this
    linarith
  have hpow : x ^ m = c ^ m * t ^ ((m : ℝ) * α) := by
    simp only [x, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, mul_comm]
  have htm : t ^ M ≤ t ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le ht hm_ge
  have htM_pos : 0 < t ^ M := Real.rpow_pos_of_pos ht0 M
  calc Real.exp (-c * t ^ α)
      = Real.exp (-x) := by simp [x]
    _ ≤ (Nat.factorial m : ℝ) / (c ^ m * t ^ ((m : ℝ) * α)) := by rwa [hpow] at hexp_le
    _ = K * (t ^ ((m : ℝ) * α))⁻¹ := by simp only [K]; rw [div_mul_eq_div_div, div_eq_mul_inv]
    _ ≤ K * (t ^ M)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ htM_pos htm) (by positivity)
    _ = K * t ^ (-M) := by rw [Real.rpow_neg ht0.le]

private lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-a * x ^ 2)) := by
  have hdom0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) := integrable_exp_neg_mul_sq ha
  have hdom2k : Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-a * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := ((2 * k : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.rpow_natCast]
  have hdom := hdom0.add hdom2k
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hpow_le : |x| ^ k ≤ 1 + x ^ (2 * k) := by
    have hsq : x ^ (2 * k) = (|x| ^ k) ^ 2 := by
      rw [← abs_pow, sq_abs, ← pow_mul, mul_comm]
    rw [hsq]
    by_cases h1 : |x| ^ k ≤ 1
    · linarith [sq_nonneg (|x| ^ k)]
    · nlinarith
  change |x| ^ k * Real.exp (-a * x ^ 2) ≤ Real.exp (-a * x ^ 2) + x ^ (2 * k) * Real.exp (-a * x ^ 2)
  rw [show Real.exp (-a * x ^ 2) + x ^ (2 * k) * Real.exp (-a * x ^ 2) =
    (1 + x ^ (2 * k)) * Real.exp (-a * x ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le

private lemma integral_exp_neg_half_sq :
    ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian (1 / 2)]
  congr 1
  ring

private lemma integral_odd_pow_exp_neg_half_sq (k : ℕ) (hk : Odd k) :
    ∫ x : ℝ, x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 0 := by
  have hneg : ∫ x : ℝ, (-x) ^ k * Real.exp (-(1 / 2 : ℝ) * (-x) ^ 2) =
      ∫ x : ℝ, x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    have h := integral_map_equiv (MeasurableEquiv.neg ℝ)
      (fun x : ℝ => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (μ := volume)
    have hmap : Measure.map (⇑(MeasurableEquiv.neg ℝ)) (volume : Measure ℝ) = volume :=
      Measure.map_neg_eq_self volume
    rw [hmap] at h
    exact h.symm
  have hodd : ∀ x : ℝ, (-x) ^ k * Real.exp (-(1 / 2 : ℝ) * (-x) ^ 2) =
      -(x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := fun x => by
    rw [hk.neg_pow, neg_sq]; ring
  simp_rw [hodd, integral_neg] at hneg
  linarith

private lemma tendsto_pow_mul_exp_neg_half_sq_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (nhds 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  refine squeeze_zero_norm' (a := fun x : ℝ => x ^ k * Real.exp (-x)) ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith) _)
  nlinarith

private lemma integral_pow_two_exp_neg_half_sq :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  have hint2 := integrable_pow_mul_exp_neg_half_sq 2 (1 / 2) (by norm_num)
  have hint0 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    simpa using integrable_pow_mul_exp_neg_half_sq 0 (1 / 2) (by norm_num)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -y * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
      ((x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * y ^ 2) (-x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
      exact this.congr_deriv (by norm_num; ring)
    have h2 := ((hasDerivAt_id x).neg).mul h1.exp
    exact h2.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have htop : Tendsto (fun y : ℝ => -y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atTop (nhds 0) := by
    have := (tendsto_pow_mul_exp_neg_half_sq_atTop 1).neg
    simpa [pow_one, neg_mul] using this
  have hbot : Tendsto (fun y : ℝ => -y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atBot (nhds 0) := by
    have := (tendsto_pow_mul_exp_neg_half_sq_atTop 1).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, pow_one, neg_sq] using this
  have hint_sub : Integrable (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    (hint2.sub hint0).congr (Filter.Eventually.of_forall fun x => by simp [sub_mul])
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_sub hbot htop
  rw [sub_self] at hzero
  have hsplit : ∫ x : ℝ, (x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      (∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) -
      (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    simpa [sub_mul, one_mul] using integral_sub hint2 hint0
  rw [hsplit, integral_exp_neg_half_sq] at hzero
  linarith

private lemma integral_pow_four_exp_neg_half_sq :
    ∫ x : ℝ, x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 3 * Real.sqrt (2 * Real.pi) := by
  have hint4 := integrable_pow_mul_exp_neg_half_sq 4 (1 / 2) (by norm_num)
  have hint2 := integrable_pow_mul_exp_neg_half_sq 2 (1 / 2) (by norm_num)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -y ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
      ((x ^ 4 - 3 * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * y ^ 2) (-x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
      exact this.congr_deriv (by norm_num; ring)
    have h2 := ((hasDerivAt_pow 3 x).neg).mul h1.exp
    exact h2.congr_deriv (by simp only [Pi.neg_apply]; norm_num; ring)
  have htop : Tendsto (fun y : ℝ => -y ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atTop (nhds 0) := by
    have := (tendsto_pow_mul_exp_neg_half_sq_atTop 3).neg
    simpa [neg_mul] using this
  have hbot : Tendsto (fun y : ℝ => -y ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atBot (nhds 0) := by
    have := (tendsto_pow_mul_exp_neg_half_sq_atTop 3).comp tendsto_neg_atBot_atTop
    have heq : (fun y : ℝ => -y ^ 3 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) =
        (fun y : ℝ => (-y) ^ 3 * Real.exp (-(1 / 2 : ℝ) * (-y) ^ 2)) := by
      funext y; rw [neg_sq]; ring
    rw [heq]
    exact this
  have hint_sub : Integrable (fun x : ℝ => (x ^ 4 - 3 * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    have h3 : Integrable (fun x : ℝ => 3 * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) :=
      hint2.const_mul 3
    have hsub := hint4.sub h3
    refine hsub.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_sub hbot htop
  rw [sub_self] at hzero
  have hsplit : ∫ x : ℝ, (x ^ 4 - 3 * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      (∫ x : ℝ, x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) -
      3 * (∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    have h3 : Integrable (fun x : ℝ => 3 * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) :=
      hint2.const_mul 3
    have hsub := integral_sub hint4 h3
    rw [integral_const_mul] at hsub
    simpa [sub_mul, mul_assoc] using hsub
  rw [hsplit, integral_pow_two_exp_neg_half_sq] at hzero
  linarith

/-! ## 2. `d`-Dimensional Gaussian Moments and Linear Change of Variables -/

private lemma integral_image_mulVec_eq' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hdet : M.det ≠ 0) (s : Set (Fin d → ℝ)) (hs : MeasurableSet s)
    (g : (Fin d → ℝ) → ℝ) :
    ∫ k in (fun y => M.mulVec y) '' s, g k = |M.det| * ∫ y in s, g (M.mulVec y) := by
  have hdet_eq : LinearMap.det (Matrix.mulVecLin M) = M.det := LinearMap.det_toLin' M
  have hdet_lin : LinearMap.det (Matrix.mulVecLin M) ≠ 0 := hdet_eq.symm ▸ hdet
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (Matrix.mulVecLin M).equivOfDetNeZero hdet_lin
  let ec : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) := e.toContinuousLinearEquiv
  let em : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := ec.toHomeomorph.toMeasurableEquiv
  have hem_apply : ∀ y, em y = M.mulVec y := fun _ => rfl
  have hmap : Measure.map em volume = ENNReal.ofReal |M.det|⁻¹ • volume := by
    ext t ht
    rw [Measure.map_apply em.measurable ht, Measure.smul_apply, smul_eq_mul]
    change volume (ec ⁻¹' t) = ENNReal.ofReal |M.det|⁻¹ * volume t
    rw [Measure.addHaar_preimage_continuousLinearEquiv]
    have hdet_symm : LinearMap.det (ec.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = M.det⁻¹ := by
      change LinearMap.det (e.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = M.det⁻¹
      rw [LinearEquiv.det_coe_symm]
      congr 1
    rw [hdet_symm, abs_inv]
  have hs_img : MeasurableSet (em '' s) := em.measurableSet_image.mpr hs
  have hint_lhs : ∫ y in s, g (M.mulVec y) = ∫ y, ((em '' s).indicator g) (em y) := by
    rw [← integral_indicator hs]
    congr 1; funext y
    by_cases hy : y ∈ s
    · have hym : em y ∈ em '' s := ⟨y, hy, rfl⟩
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hym, hem_apply]
    · have hym : em y ∉ em '' s := by
        rintro ⟨z, hz, heq⟩
        exact hy (em.injective heq ▸ hz)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hym]
  have hchg := integral_map_equiv em ((em '' s).indicator g) (μ := volume)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_indicator hs_img] at hchg
  rw [hint_lhs, ← hchg]
  have hdet_abs : |M.det| ≠ 0 := abs_ne_zero.mpr hdet
  change ∫ k in em '' s, g k = |M.det| * (|M.det|⁻¹ * ∫ k in em '' s, g k)
  rw [← mul_assoc, mul_inv_cancel₀ hdet_abs, one_mul]

private lemma integrable_prod_exp_neg_half_sq {d : ℕ} (p : Fin d → ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun y : Fin d → ℝ => (∏ j : Fin d, (y j) ^ (p j)) *
      Real.exp (-a * ∑ j : Fin d, (y j) ^ 2)) := by
  have heq : (fun y : Fin d → ℝ => (∏ j : Fin d, (y j) ^ (p j)) *
        Real.exp (-a * ∑ j : Fin d, (y j) ^ 2)) =
      fun y => ∏ j : Fin d, ((y j) ^ (p j) * Real.exp (-a * (y j) ^ 2)) := by
    funext y
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  rw [heq]
  exact Integrable.fintype_prod fun j => integrable_pow_mul_exp_neg_half_sq (p j) a ha

private lemma integral_exp_neg_half_sq_pi (d : ℕ) :
    ∫ y : Fin d → ℝ, Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
      (Real.sqrt (2 * Real.pi)) ^ d := by
  have heq : (fun y : Fin d → ℝ => Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) =
      fun y => ∏ j : Fin d, Real.exp (-(1 / 2 : ℝ) * (y j) ^ 2) := by
    funext y; rw [← Real.exp_sum, Finset.mul_sum]
  rw [heq, volume_pi, integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(1 / 2 : ℝ) * x ^ 2))]
  simp_rw [integral_exp_neg_half_sq]
  simp

private lemma integral_linear_pow_four_gaussian {d : ℕ} (w : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, (∑ j : Fin d, y j * w j) ^ 4 *
        Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
      3 * (∑ j : Fin d, (w j) ^ 2) ^ 2 * (Real.sqrt (2 * Real.pi)) ^ d := by
  -- Expand `(∑ j, y j * w j)^4` over `a, b, c, e : Fin d`
  have hexpand : ∀ y : Fin d → ℝ,
      (∑ j : Fin d, y j * w j) ^ 4 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (w a * w b * w c * w e) *
          ((y a * y b * y c * y e) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
    intro y
    have h4 : (∑ j : Fin d, y j * w j) ^ 4 =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (w a * w b * w c * w e) * (y a * y b * y c * y e) := by
      calc (∑ j : Fin d, y j * w j) ^ 4
          = (∑ a : Fin d, y a * w a) * ((∑ b : Fin d, y b * w b) *
              ((∑ c : Fin d, y c * w c) * (∑ e : Fin d, y e * w e))) := by ring
        _ = ∑ a : Fin d, (y a * w a) * ((∑ b : Fin d, y b * w b) *
              ((∑ c : Fin d, y c * w c) * (∑ e : Fin d, y e * w e))) := by rw [Finset.sum_mul]
        _ = ∑ a : Fin d, ∑ b : Fin d, (y a * w a) * ((y b * w b) *
              ((∑ c : Fin d, y c * w c) * (∑ e : Fin d, y e * w e))) := by
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (y a * w a) * ((y b * w b) *
              ((y c * w c) * (∑ e : Fin d, y e * w e))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              (w a * w b * w c * w e) * (y a * y b * y c * y e) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => by ring
    rw [h4]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  let deg (a b c e : Fin d) (j : Fin d) : ℕ :=
    (if j = a then 1 else 0) + (if j = b then 1 else 0) +
    (if j = c then 1 else 0) + (if j = e then 1 else 0)
  have hprod_eq : ∀ (a b c e : Fin d) (y : Fin d → ℝ),
      y a * y b * y c * y e = ∏ j : Fin d, (y j) ^ (deg a b c e j) := fun a b c e y => by
    simp only [deg, pow_add, Finset.prod_mul_distrib]
    have hsingle : ∀ x : Fin d, (∏ j : Fin d, (y j) ^ (if j = x then 1 else 0)) = y x := fun x => by
      rw [Finset.prod_eq_single x]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hsingle a, hsingle b, hsingle c, hsingle e]
  have hint_term : ∀ a b c e : Fin d,
      Integrable (fun y : Fin d → ℝ =>
        (y a * y b * y c * y e) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
    intro a b c e
    simp_rw [hprod_eq a b c e]
    exact integrable_prod_exp_neg_half_sq (deg a b c e) (1 / 2) (by norm_num)
  have hmom : ∀ a b c e : Fin d,
      ∫ y : Fin d → ℝ, (y a * y b * y c * y e) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
        (if a = b ∧ b = c ∧ c = e then (3 : ℝ)
         else if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1
         else 0) * (Real.sqrt (2 * Real.pi)) ^ d := by
    intro a b c e
    simp_rw [hprod_eq a b c e]
    have hfac : (fun y : Fin d → ℝ =>
        (∏ j : Fin d, (y j) ^ (deg a b c e j)) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) =
        fun y => ∏ j : Fin d, ((y j) ^ (deg a b c e j) * Real.exp (-(1 / 2 : ℝ) * (y j) ^ 2)) := by
      funext y; rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
    rw [hfac, volume_pi, integral_fintype_prod_eq_prod
      (f := fun j x => x ^ (deg a b c e j) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))]
    let s := Real.sqrt (2 * Real.pi)
    have h1d : ∀ k : ℕ, k ≤ 4 →
        (∫ x : ℝ, x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
          (match k with | 0 => 1 | 2 => 1 | 4 => 3 | _ => 0) * s := by
      intro k hk
      interval_cases k
      · simpa [s] using integral_exp_neg_half_sq
      · simpa using integral_odd_pow_exp_neg_half_sq 1 (by decide)
      · simpa [s] using integral_pow_two_exp_neg_half_sq
      · simpa using integral_odd_pow_exp_neg_half_sq 3 (by decide)
      · simpa [s] using integral_pow_four_exp_neg_half_sq
    have hdeg_le : ∀ j, deg a b c e j ≤ 4 := fun j => by
      dsimp only [deg]; split_ifs <;> omega
    have hprod_val : (∏ j : Fin d, ∫ x : ℝ, x ^ (deg a b c e j) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
        (∏ j : Fin d, (match deg a b c e j with | 0 => (1 : ℝ) | 2 => 1 | 4 => 3 | _ => 0)) *
          s ^ d := by
      trans (∏ j : Fin d, ((match deg a b c e j with | 0 => (1 : ℝ) | 2 => 1 | 4 => 3 | _ => 0) * s))
      · exact Finset.prod_congr rfl fun j _ => h1d (deg a b c e j) (hdeg_le j)
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_val]
    congr 1
    by_cases h4 : a = b ∧ b = c ∧ c = e
    · rcases h4 with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.prod_eq_single a]
      · simp [deg]
      · intro j _ hj; simp [deg, hj]
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp only [h4, ↓reduceIte]
      by_cases hp : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c)
      · simp only [hp, ↓reduceIte]
        refine Finset.prod_eq_one fun j _ => ?_
        have hdeg_even : deg a b c e j = 0 ∨ deg a b c e j = 2 := by
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hne : a ≠ c := fun h => h4 ⟨rfl, h, rfl⟩
            by_cases hja : j = a
            · subst hja; right; simp [deg, hne]
            · by_cases hjc : j = c
              · subst hjc; right; simp [deg, Ne.symm hne]
              · left; simp [deg, hja, hjc]
          · have hne : a ≠ b := fun h => h4 ⟨h, h.symm, h⟩
            by_cases hja : j = a
            · subst hja; right; simp [deg, hne]
            · by_cases hjb : j = b
              · subst hjb; right; simp [deg, Ne.symm hne]
              · left; simp [deg, hja, hjb]
          · have hne : a ≠ b := fun h => h4 ⟨h, rfl, h.symm⟩
            by_cases hja : j = a
            · subst hja; right; simp [deg, hne]
            · by_cases hjb : j = b
              · subst hjb; right; simp [deg, Ne.symm hne]
              · left; simp [deg, hja, hjb]
        rcases hdeg_even with h0 | h2
        · simp [h0]
        · simp [h2]
      · simp only [hp, ↓reduceIte]
        -- At least one of `a, b, c, e` has odd multiplicity (`1` or `3`)
        have hex_odd : ∃ j : Fin d, deg a b c e j = 1 ∨ deg a b c e j = 3 := by
          by_cases hab : a = b
          · subst hab
            have hce : c ≠ e := fun h => hp (Or.inl ⟨rfl, h⟩)
            by_cases hac : a = c
            · subst hac; exact ⟨a, Or.inr (by simp [deg, hce])⟩
            · exact ⟨c, Or.inl (by simp [deg, Ne.symm hac, hce])⟩
          · by_cases hac : a = c
            · subst hac
              have hbe : b ≠ e := fun h => hp (Or.inr (Or.inl ⟨rfl, h⟩))
              by_cases hae : a = e
              · subst hae; exact ⟨b, Or.inl (by simp [deg, Ne.symm hab])⟩
              · exact ⟨e, Or.inl (by simp [deg, Ne.symm hae, Ne.symm hbe])⟩
            · by_cases hae : a = e
              · subst hae
                have hbc : b ≠ c := fun h => hp (Or.inr (Or.inr ⟨rfl, h⟩))
                exact ⟨b, Or.inl (by simp [deg, Ne.symm hab, hbc])⟩
              · exact ⟨a, Or.inl (by simp [deg, hab, hac, hae])⟩
        obtain ⟨j₀, hj₀⟩ := hex_odd
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rcases hj₀ with h1 | h3
        · simp [h1]
        · simp [h3]
  -- Integrate the finite sum term by term
  simp_rw [hexpand]
  have hint_c : ∀ a b c e : Fin d,
      Integrable (fun y : Fin d → ℝ => (w a * w b * w c * w e) *
        ((y a * y b * y c * y e) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) :=
    fun a b c e => (hint_term a b c e).const_mul _
  rw [integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun e _ => hint_c a b c e]
  simp_rw [integral_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun e _ => hint_c _ b c e,
    integral_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun e _ => hint_c _ _ c e,
    integral_finsetSum _ fun e _ => hint_c _ _ _ e,
    integral_const_mul, hmom]
  -- Evaluate the finite sum of pairings
  have hcomb : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (w a * w b * w c * w e) *
        (if a = b ∧ b = c ∧ c = e then (3 : ℝ)
         else if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1
         else 0) = 3 * (∑ j : Fin d, (w j) ^ 2) ^ 2 := by
    -- Split indicator: `ind = [a=b ∧ c=e] + [a=c ∧ b=e] + [a=e ∧ b=c]`!
    have hind : ∀ a b c e : Fin d,
        (if a = b ∧ b = c ∧ c = e then (3 : ℝ)
         else if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1
         else 0) =
        (if a = b ∧ c = e then (1 : ℝ) else 0) +
        (if a = c ∧ b = e then (1 : ℝ) else 0) +
        (if a = e ∧ b = c then (1 : ℝ) else 0) := fun a b c e => by
      by_cases h1 : a = b
      · subst h1
        by_cases h2 : c = e
        · subst h2
          by_cases h3 : a = c
          · subst h3; simp; norm_num
          · simp [h3]
        · by_cases h3 : a = c
          · subst h3; simp [h2]
          · by_cases h4 : a = e
            · subst h4; simp [h2, h3]
            · simp [h2, h3, h4]
      · by_cases h2 : a = c
        · subst h2
          by_cases h3 : b = e
          · subst h3; simp [h1, Ne.symm h1]
          · simp [h1, h3]
        · by_cases h3 : a = e
          · subst h3
            by_cases h4 : b = c
            · subst h4; simp [h1, Ne.symm h1]
            · simp [h1, h2, h4]
          · simp [h1, h2, h3]
    simp_rw [hind, mul_add, Finset.sum_add_distrib]
    have hP1 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        w a * w b * w c * w e * (if a = b ∧ c = e then (1 : ℝ) else 0) =
        (∑ j : Fin d, (w j) ^ 2) ^ 2 := by
      trans ∑ a : Fin d, ∑ c : Fin d, (w a) ^ 2 * (w c) ^ 2
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp; ring
          · intro e _ he; simp [Ne.symm he]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
          simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have hP2 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        w a * w b * w c * w e * (if a = c ∧ b = e then (1 : ℝ) else 0) =
        (∑ j : Fin d, (w j) ^ 2) ^ 2 := by
      trans ∑ a : Fin d, ∑ b : Fin d, (w a) ^ 2 * (w b) ^ 2
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp; ring
          · intro e _ he; simp [Ne.symm he]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro c _ hc
          refine Finset.sum_eq_zero fun e _ => ?_
          simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have hP3 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        w a * w b * w c * w e * (if a = e ∧ b = c then (1 : ℝ) else 0) =
        (∑ j : Fin d, (w j) ^ 2) ^ 2 := by
      trans ∑ a : Fin d, ∑ b : Fin d, (w a) ^ 2 * (w b) ^ 2
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp; ring
          · intro e _ he; simp [Ne.symm he]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro c _ hc
          refine Finset.sum_eq_zero fun e _ => ?_
          simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    rw [hP1, hP2, hP3]; ring
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [hcomb]

private lemma integrable_sum_sq_pow_mul_exp {d : ℕ} (hd : 0 < d) (m : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun y : Fin d → ℝ => (∑ j : Fin d, (y j) ^ 2) ^ m *
      Real.exp (-a * ∑ j : Fin d, (y j) ^ 2)) := by
  have hle : ∀ y : Fin d → ℝ,
      (∑ j : Fin d, (y j) ^ 2) ^ m * Real.exp (-a * ∑ j : Fin d, (y j) ^ 2) ≤
      ((d : ℝ) ^ m) * ∑ j : Fin d, ((y j) ^ (2 * m) * Real.exp (-a * ∑ i : Fin d, (y i) ^ 2)) := by
    intro y
    have hmax : ∃ j₀ : Fin d, ∀ j : Fin d, (y j) ^ 2 ≤ (y j₀) ^ 2 := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => (y j) ^ 2)
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      exact ⟨j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
    obtain ⟨j₀, hj₀⟩ := hmax
    have hsum_le : ∑ j : Fin d, (y j) ^ 2 ≤ (d : ℝ) * (y j₀) ^ 2 := by
      calc ∑ j : Fin d, (y j) ^ 2
          ≤ ∑ _j : Fin d, (y j₀) ^ 2 := Finset.sum_le_sum fun j _ => hj₀ j
        _ = (d : ℝ) * (y j₀) ^ 2 := by simp
    have hpow_le : (∑ j : Fin d, (y j) ^ 2) ^ m ≤ (d : ℝ) ^ m * (y j₀) ^ (2 * m) := by
      calc (∑ j : Fin d, (y j) ^ 2) ^ m
          ≤ ((d : ℝ) * (y j₀) ^ 2) ^ m :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_le m
        _ = (d : ℝ) ^ m * ((y j₀) ^ 2) ^ m := mul_pow _ _ m
        _ = (d : ℝ) ^ m * (y j₀) ^ (2 * m) := by rw [← pow_mul]
    have hsingle : (y j₀) ^ (2 * m) ≤ ∑ j : Fin d, (y j) ^ (2 * m) :=
      Finset.single_le_sum (f := fun j : Fin d => (y j) ^ (2 * m))
        (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ j₀)
    have htot : (∑ j : Fin d, (y j) ^ 2) ^ m ≤ (d : ℝ) ^ m * ∑ j : Fin d, (y j) ^ (2 * m) :=
      hpow_le.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right htot (Real.exp_pos _).le
  have hint_dom : Integrable (fun y : Fin d → ℝ =>
      ((d : ℝ) ^ m) * ∑ j : Fin d, ((y j) ^ (2 * m) * Real.exp (-a * ∑ i : Fin d, (y i) ^ 2))) := by
    refine (integrable_finsetSum _ fun j _ => ?_).const_mul _
    have hp := integrable_prod_exp_neg_half_sq (fun i : Fin d => if i = j then 2 * m else 0) a ha
    refine hp.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine hint_dom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
    (Real.exp_pos _).le)]
  exact hle y

/-! ## 3. Part 1: Heat-Kernel Origin Asymptotics (Lemma 7.3 / eq. (7.15)) -/

private lemma heatKernelOrigin_bounds_basic {d : ℕ} (C : FiniteRangeCoupling d) (t : ℝ) (ht : 0 ≤ t) :
    0 < C.heatKernelOrigin t ∧ C.heatKernelOrigin t ≤ 1 := by
  have hbz_meas : MeasurableSet (brillouinZone d) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbz_vol : volume (brillouinZone d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    simp only [brillouinZone, volume_pi, Measure.pi_pi, Real.volume_Icc]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    simp_rw [h2pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hbz_vol_real : (volume (brillouinZone d)).toReal = (2 * Real.pi) ^ d := by
    rw [hbz_vol, ENNReal.toReal_ofReal (by positivity)]
  have hbz_compact : IsCompact (brillouinZone d) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fun k : Fin d → ℝ => Real.exp (-t * C.dispersion k)) := by
    have : Continuous C.dispersion := by unfold FiniteRangeCoupling.dispersion; fun_prop
    fun_prop
  have hint : IntegrableOn (fun k : Fin d → ℝ => Real.exp (-t * C.dispersion k)) (brillouinZone d) :=
    hcont.continuousOn.integrableOn_compact hbz_compact
  constructor
  · unfold FiniteRangeCoupling.heatKernelOrigin
    refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
    have hmin_pos : 0 < Real.exp (-t * (C.spin * ∑ v ∈ C.support, 2 * C.J v)) := Real.exp_pos _
    have hlow : ∀ k ∈ brillouinZone d,
        Real.exp (-t * (C.spin * ∑ v ∈ C.support, 2 * C.J v)) ≤ Real.exp (-t * C.dispersion k) := by
      intro k _
      refine Real.exp_le_exp.mpr ?_
      have hdisp_le : C.dispersion k ≤ C.spin * ∑ v ∈ C.support, 2 * C.J v := by
        unfold FiniteRangeCoupling.dispersion
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) C.spin_pos.le
        have hcos : -1 ≤ Real.cos (∑ j : Fin d, k j * (v j : ℝ)) := Real.neg_one_le_cos _
        nlinarith [C.hJ_nonneg v]
      nlinarith
    have hlt := setIntegral_mono_on (integrableOn_const (by rw [hbz_vol]; exact ENNReal.ofReal_ne_top))
      hint hbz_meas hlow
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hbz_vol_real] at hlt
    exact lt_of_lt_of_le (mul_pos (by positivity) hmin_pos) hlt
  · unfold FiniteRangeCoupling.heatKernelOrigin
    have hle := setIntegral_mono_on hint
      (integrableOn_const (by rw [hbz_vol]; exact ENNReal.ofReal_ne_top)) hbz_meas
      (fun k _ => Real.exp_le_one_iff.mpr (by nlinarith [C.dispersion_nonneg k]))
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hbz_vol_real] at hle
    calc (2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)
        ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by positivity) _)
      _ = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]

private lemma stiffnessMatrix_gaussian_diag {d : ℕ} (C : FiniteRangeCoupling d) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      |A.det| = (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt C.stiffnessMatrix.det)⁻¹ ∧
      A.det ≠ 0 ∧
      (∀ y : Fin d → ℝ,
        dotProduct (A.mulVec y) (C.stiffnessMatrix.mulVec (A.mulVec y)) =
          (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) ∧
      ∫ y : Fin d → ℝ, C.quarticForm (A.mulVec y) *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
        C.quarticConst * (Real.sqrt (2 * Real.pi)) ^ d := by
  have hd0 : 0 < d := by have := C.hd; omega
  let D : Matrix (Fin d) (Fin d) ℝ := C.stiffnessMatrix
  have hD : D.PosDef := C.stiffnessMatrix_posDef
  have hH : D.IsHermitian := hD.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hH.eigenvalues
  have hU_mul_T : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUT_mul : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_det : |U.det| = 1 := by
    have hsq : U.det ^ 2 = 1 := by
      calc U.det ^ 2 = U.det * Uᵀ.det := by rw [Matrix.det_transpose, sq]
        _ = (U * Uᵀ).det := (Matrix.det_mul U Uᵀ).symm
        _ = 1 := by rw [hU_mul_T, Matrix.det_one]
    exact sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq) |>.elim id fun h => by
      linarith [abs_nonneg U.det]
  have hspec : D = U * Matrix.diagonal lam * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hlam_pos : ∀ j : Fin d, 0 < lam j := fun j => by
    have heq := hH.eigenvalues_eq j
    have hne : (⇑(hH.eigenvectorBasis j) : Fin d → ℝ) ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 j
      have : ‖hH.eigenvectorBasis j‖ = 0 := by
        rw [EuclideanSpace.norm_eq]
        simp [h0]
      linarith
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hne
    simpa [lam, heq, star_trivial] using hpos
  have hD_det : D.det = ∏ j : Fin d, lam j := by
    calc D.det = (U * Matrix.diagonal lam * Uᵀ).det := by rw [hspec]
      _ = U.det * (Matrix.diagonal lam).det * Uᵀ.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (U.det * Uᵀ.det) * (Matrix.diagonal lam).det := by ring
      _ = (U * Uᵀ).det * ∏ j : Fin d, lam j := by rw [← Matrix.det_mul, Matrix.det_diagonal]
      _ = ∏ j : Fin d, lam j := by rw [hU_mul_T, Matrix.det_one, one_mul]
  have hD_inv : D⁻¹ = U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ := by
    have hprod : D * (U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ) = 1 := by
      calc D * (U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun j => (lam j)⁻¹)) * Uᵀ := by
            rw [hUT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij; simp [(hlam_pos i).ne']
            · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hU_mul_T]
    have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr (C.stiffnessMatrix_det_pos.ne')
    calc D⁻¹ = D⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = D⁻¹ * (D * (U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ)) := by rw [hprod]
      _ = (D⁻¹ * D) * (U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  -- Define `A = U * diag((√(2 λ_j))⁻¹)`
  let A : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹)
  have hA_det_abs : |A.det| = (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt D.det)⁻¹ := by
    have hdetA : A.det = U.det * ∏ j : Fin d, (Real.sqrt (2 * lam j))⁻¹ := by
      simp only [A, Matrix.det_mul, Matrix.det_diagonal]
    rw [hdetA, abs_mul, hU_det, one_mul,
      abs_of_pos (Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hlam_pos j])))]
    rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun j _ => by linarith [hlam_pos j]),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hD_det,
      Real.sqrt_mul (by positivity), mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have hpos : 0 < (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt D.det)⁻¹ :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (inv_pos.mpr (Real.sqrt_pos.mpr C.stiffnessMatrix_det_pos))
    rw [h0, abs_zero] at hA_det_abs
    linarith
  have hATDA : Aᵀ * D * A = (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hAT : Aᵀ = Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) * Uᵀ := by
      simp [A, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Aᵀ * D * A
        = Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) := by
          rw [hAT, hspec]; simp only [A, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) *
            Matrix.diagonal lam *
            Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) := by
          rw [hUT_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun j => (1 / 2 : ℝ)) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext j
          have h2l : 0 < 2 * lam j := by linarith [hlam_pos j]
          have hsq : Real.sqrt (2 * lam j) * Real.sqrt (2 * lam j) = 2 * lam j :=
            Real.mul_self_sqrt h2l.le
          have hne : Real.sqrt (2 * lam j) ≠ 0 := (Real.sqrt_pos.mpr h2l).ne'
          field_simp [hne, (hlam_pos j).ne']
          linarith [hsq]
      _ = (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
  have hAAT : A * Aᵀ = (1 / 2 : ℝ) • D⁻¹ := by
    have hAT : Aᵀ = Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) * Uᵀ := by
      simp [A, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc A * Aᵀ
        = U * (Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹) *
            Matrix.diagonal (fun j => (Real.sqrt (2 * lam j))⁻¹)) * Uᵀ := by
          rw [hAT]; simp only [A, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => (1 / 2 : ℝ) * (lam j)⁻¹) * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext j
          have h2l : 0 < 2 * lam j := by linarith [hlam_pos j]
          rw [← mul_inv, Real.mul_self_sqrt h2l.le, mul_inv]
          ring
      _ = (1 / 2 : ℝ) • (U * Matrix.diagonal (fun j => (lam j)⁻¹) * Uᵀ) := by
          have hdiag : Matrix.diagonal (fun j => (1 / 2 : ℝ) * (lam j)⁻¹) =
              (1 / 2 : ℝ) • Matrix.diagonal (fun j => (lam j)⁻¹) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 / 2 : ℝ) • D⁻¹ := by rw [← hD_inv]
  have hquad_A : ∀ y : Fin d → ℝ,
      dotProduct (A.mulVec y) (D.mulVec (A.mulVec y)) = (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2 := by
    intro y
    calc dotProduct (A.mulVec y) (D.mulVec (A.mulVec y))
        = dotProduct (Matrix.vecMul y Aᵀ) ((D * A).mulVec y) := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct y (Aᵀ.mulVec ((D * A).mulVec y)) := (Matrix.dotProduct_mulVec y Aᵀ ((D * A).mulVec y)).symm
      _ = dotProduct y ((Aᵀ * D * A).mulVec y) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct y (((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec y) := by rw [hATDA]
      _ = (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2 := by
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
            dotProduct, sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Define `Q_y` and prove its exact Gaussian integral equals `C.quarticConst * (√(2π))^d`
  let Q_y (y : Fin d → ℝ) : ℝ := C.quarticForm (A.mulVec y)
  have hQ_y_nonneg : ∀ y, 0 ≤ Q_y y := fun y =>
    mul_nonneg (by linarith [C.spin_pos])
      (Finset.sum_nonneg fun v _ => mul_nonneg (C.hJ_nonneg v) (by positivity))
  have hQ_y_int : ∫ y : Fin d → ℝ, Q_y y * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
      C.quarticConst * (Real.sqrt (2 * Real.pi)) ^ d := by
    have hterm_eq : ∀ y : Fin d → ℝ,
        Q_y y * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
        (C.spin / 24) * ∑ v ∈ C.support, C.J v *
          ((∑ j : Fin d, y j * (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v) j)) ^ 4 *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
      intro y
      simp only [Q_y, FiniteRangeCoupling.quarticForm]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      have hdot : ∑ j : Fin d, A.mulVec y j * (v j : ℝ) =
          ∑ j : Fin d, y j * (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v) j) := by
        change dotProduct (A.mulVec y) (FiniteRangeCoupling.vecReal v) =
          dotProduct y (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v))
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hdot]; ring
    simp_rw [hterm_eq]
    rw [integral_const_mul, integral_finsetSum]
    · simp_rw [integral_const_mul, integral_linear_pow_four_gaussian]
      have hnorm : ∀ v : Fin d → ℤ,
          ∑ j : Fin d, (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v) j) ^ 2 =
            (1 / 2 : ℝ) * dotProduct (FiniteRangeCoupling.vecReal v)
              (D⁻¹.mulVec (FiniteRangeCoupling.vecReal v)) := fun v => by
        calc ∑ j : Fin d, (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v) j) ^ 2
            = dotProduct (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v))
                (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v)) := by simp [dotProduct, sq]
          _ = dotProduct (Matrix.vecMul (FiniteRangeCoupling.vecReal v) A)
                (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v)) := by
              rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
          _ = dotProduct (FiniteRangeCoupling.vecReal v)
                (A.mulVec (Aᵀ.mulVec (FiniteRangeCoupling.vecReal v))) :=
              (Matrix.dotProduct_mulVec (FiniteRangeCoupling.vecReal v) A _).symm
          _ = dotProduct (FiniteRangeCoupling.vecReal v)
                ((A * Aᵀ).mulVec (FiniteRangeCoupling.vecReal v)) := by
              rw [Matrix.mulVec_mulVec]
          _ = (1 / 2 : ℝ) * dotProduct (FiniteRangeCoupling.vecReal v)
                (D⁻¹.mulVec (FiniteRangeCoupling.vecReal v)) := by
              rw [hAAT, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp_rw [hnorm]
      unfold FiniteRangeCoupling.quarticConst
      rw [Finset.mul_sum, mul_comm _ ((Real.sqrt (2 * Real.pi)) ^ d), ← mul_assoc,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    · intro v _
      let hw := FiniteRangeCoupling.vecReal v
      let u := Aᵀ.mulVec hw
      have hcs : ∀ y : Fin d → ℝ,
          |(∑ j : Fin d, y j * u j) ^ 4 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)| ≤
          (∑ j : Fin d, (u j) ^ 2) ^ 2 *
            ((∑ j : Fin d, (y j) ^ 2) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := fun y => by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) y u
        have h4 : (∑ j : Fin d, y j * u j) ^ 4 ≤
            (∑ j : Fin d, (y j) ^ 2) ^ 2 * (∑ j : Fin d, (u j) ^ 2) ^ 2 := by
          calc (∑ j : Fin d, y j * u j) ^ 4
              = ((∑ j : Fin d, y j * u j) ^ 2) ^ 2 := by ring
            _ ≤ ((∑ j : Fin d, (y j) ^ 2) * (∑ j : Fin d, (u j) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (sq_nonneg _) hsq 2
            _ = (∑ j : Fin d, (y j) ^ 2) ^ 2 * (∑ j : Fin d, (u j) ^ 2) ^ 2 := mul_pow _ _ 2
        have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)).le
        linarith only [hmul]
      refine ((integrable_sum_sq_pow_mul_exp hd0 2 (1 / 2) (by norm_num)).const_mul
        ((∑ j : Fin d, (u j) ^ 2) ^ 2)).const_mul (C.J v)
        |>.mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
      exact mul_le_mul_of_nonneg_left (hcs y) (C.hJ_nonneg v)
  exact ⟨A, hA_det_abs, hA_det_ne, hquad_A, hQ_y_int⟩

private lemma heatKernelOrigin_inner_err {d : ℕ} (C : FiniteRangeCoupling d)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (C_tay M_A M_Q M_R c₀ t : ℝ)
    (hC_tay_pos : 0 < C_tay) (hM_Q_pos : 0 < M_Q) (hM_R_pos : 0 < M_R) (_hc₀_pos : 0 < c₀)
    (ht : 1 ≤ t)
    (hC_tay : ∀ k : Fin d → ℝ,
      |C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k)| ≤
        C_tay * (∑ j : Fin d, (k j) ^ 2) ^ 3)
    (hquad_A : ∀ y : Fin d → ℝ,
      dotProduct (A.mulVec y) (C.stiffnessMatrix.mulVec (A.mulVec y)) =
        (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)
    (hAy_norm : ∀ y : Fin d → ℝ, ∑ i : Fin d, (A.mulVec y i) ^ 2 ≤ M_A * ∑ j : Fin d, (y j) ^ 2)
    (hQ_y_upper : ∀ y : Fin d → ℝ, C.quarticForm (A.mulVec y) ≤ M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2)
    (hM_R_ge : C_tay * M_A ^ 3 ≤ M_R)
    (hc₀_Q : M_Q * (d : ℝ) ^ 2 * c₀ ^ 4 ≤ 1)
    (hc₀_R : M_R * (d : ℝ) ^ 3 * c₀ ^ 6 ≤ 1) :
    let M_t : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt t)⁻¹ • A
    let rad : ℝ := c₀ * t ^ (1 / 10 : ℝ)
    let B_t : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Icc (-rad) rad
    let Q_y (y : Fin d → ℝ) : ℝ := C.quarticForm (A.mulVec y)
    let I_in : ℝ := ∫ y : Fin d → ℝ,
      (16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
        16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
        M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)
    |(∫ y in B_t, Real.exp (-t * C.dispersion (M_t.mulVec y))) -
      (∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))| ≤
      I_in * t ^ (-2 : ℝ) := by
  intro M_t rad B_t Q_y I_in
  have hd0 : 0 < d := by have := C.hd; omega
  have ht0 : 0 < t := by linarith
  have hB_meas : MeasurableSet B_t := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB_compact : IsCompact B_t := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont_exp : Continuous (fun k : Fin d → ℝ => Real.exp (-t * C.dispersion k)) := by
    have : Continuous C.dispersion := by unfold FiniteRangeCoupling.dispersion; fun_prop
    fun_prop
  have hQ_y_nonneg : ∀ y, 0 ≤ Q_y y := fun y =>
    mul_nonneg (by linarith [C.spin_pos])
      (Finset.sum_nonneg fun v _ => mul_nonneg (C.hJ_nonneg v) (by positivity))
  have hint_lhs : IntegrableOn (fun y => Real.exp (-t * C.dispersion (M_t.mulVec y))) B_t := by
    have hc : Continuous (fun y : Fin d → ℝ => Real.exp (-t * C.dispersion (M_t.mulVec y))) :=
      hcont_exp.comp (Matrix.mulVecLin M_t).continuous_of_finiteDimensional
    exact hc.continuousOn.integrableOn_compact hB_compact
  have hint_rhs : IntegrableOn (fun y => (1 + t⁻¹ * Q_y y) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) B_t := by
    have hc : Continuous (fun y : Fin d → ℝ => (1 + t⁻¹ * Q_y y) *
        Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
      have hQc : Continuous Q_y := by
        unfold Q_y FiniteRangeCoupling.quarticForm
        have hMc := (Matrix.mulVecLin A).continuous_of_finiteDimensional
        fun_prop
      fun_prop
    exact hc.continuousOn.integrableOn_compact hB_compact
  rw [← integral_sub hint_lhs hint_rhs]
  have hI_in_int : Integrable (fun y : Fin d → ℝ =>
      (16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
        16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
        M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
    have h4 := (integrable_sum_sq_pow_mul_exp hd0 4 (1 / 2) (by norm_num)).const_mul (16 * M_Q ^ 2)
    have h6 := (integrable_sum_sq_pow_mul_exp hd0 6 (1 / 2) (by norm_num)).const_mul (16 * M_R ^ 2)
    have h3 := (integrable_sum_sq_pow_mul_exp hd0 3 (1 / 2) (by norm_num)).const_mul M_R
    exact ((h4.add h6).add h3).congr (Filter.Eventually.of_forall fun y => by
      dsimp only [Pi.add_apply]; ring)
  have hdom_int := hI_in_int.const_mul (t⁻¹ ^ 2)
  have hpt_err : ∀ y ∈ B_t,
      ‖Real.exp (-t * C.dispersion (M_t.mulVec y)) -
        (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)‖ ≤
      t⁻¹ ^ 2 * ((16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
        16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
        M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
    intro y hy
    rw [Real.norm_eq_abs]
    let k := M_t.mulVec y
    have hk_sm : k = (Real.sqrt t)⁻¹ • A.mulVec y := by simp [k, M_t, Matrix.smul_mulVec]
    have hquad_k : t * dotProduct k (C.stiffnessMatrix.mulVec k) = (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2 := by
      rw [hk_sm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hquad_A y]
      have : t * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * ((1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) =
          (t * ((Real.sqrt t)⁻¹) ^ 2) * ((1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) := by ring
      rw [this, inv_pow, Real.sq_sqrt ht0.le, mul_inv_cancel₀ ht0.ne', one_mul]
    have hQ_k : t * C.quarticForm k = t⁻¹ * Q_y y := by
      simp only [Q_y, FiniteRangeCoupling.quarticForm, hk_sm, Pi.smul_apply, smul_eq_mul]
      have hsum : ∀ v : Fin d → ℤ, (∑ j : Fin d, (Real.sqrt t)⁻¹ * A.mulVec y j * (v j : ℝ)) ^ 4 =
          t⁻¹ ^ 2 * (∑ j : Fin d, A.mulVec y j * (v j : ℝ)) ^ 4 := fun v => by
        have : ∑ j : Fin d, (Real.sqrt t)⁻¹ * A.mulVec y j * (v j : ℝ) =
            (Real.sqrt t)⁻¹ * ∑ j : Fin d, A.mulVec y j * (v j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, mul_pow, inv_pow]
        congr 1
        have : (Real.sqrt t) ^ 4 = t ^ 2 := by
          calc (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
            _ = t ^ 2 := by rw [Real.sq_sqrt ht0.le]
        rw [this, inv_pow]
      simp_rw [hsum]
      have hpull : t * (C.spin / 24 * ∑ v ∈ C.support, C.J v *
          (t⁻¹ ^ 2 * (∑ j : Fin d, A.mulVec y j * (v j : ℝ)) ^ 4)) =
          (t * t⁻¹ ^ 2) * (C.spin / 24 * ∑ v ∈ C.support, C.J v *
            (∑ j : Fin d, A.mulVec y j * (v j : ℝ)) ^ 4) := by
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hpull]
      have : t * t⁻¹ ^ 2 = t⁻¹ := by field_simp [ht0.ne']
      rw [this]
    let R6 : ℝ := t * (C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k))
    have hR6_abs : |R6| ≤ t⁻¹ ^ 2 * (M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) := by
      rw [abs_mul, abs_of_pos ht0]
      have htk := hC_tay k
      have hksq : ∑ j : Fin d, (k j) ^ 2 ≤ t⁻¹ * M_A * ∑ j : Fin d, (y j) ^ 2 := by
        have heq : ∑ j : Fin d, (k j) ^ 2 = t⁻¹ * ∑ j : Fin d, (A.mulVec y j) ^ 2 := by
          simp only [hk_sm, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht0.le,
            ← Finset.mul_sum]
        rw [heq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAy_norm y) (inv_nonneg.mpr ht0.le)
      have hk3 : (∑ j : Fin d, (k j) ^ 2) ^ 3 ≤ t⁻¹ ^ 3 * M_A ^ 3 * (∑ j : Fin d, (y j) ^ 2) ^ 3 := by
        calc (∑ j : Fin d, (k j) ^ 2) ^ 3
            ≤ (t⁻¹ * M_A * ∑ j : Fin d, (y j) ^ 2) ^ 3 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hksq 3
          _ = t⁻¹ ^ 3 * M_A ^ 3 * (∑ j : Fin d, (y j) ^ 2) ^ 3 := by ring
      have h1 : t * |C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k)| ≤
          t * (C_tay * (t⁻¹ ^ 3 * M_A ^ 3 * (∑ j : Fin d, (y j) ^ 2) ^ 3)) :=
        mul_le_mul_of_nonneg_left (htk.trans (mul_le_mul_of_nonneg_left hk3 hC_tay_pos.le)) ht0.le
      have h2 : t * (C_tay * (t⁻¹ ^ 3 * M_A ^ 3 * (∑ j : Fin d, (y j) ^ 2) ^ 3)) =
          t⁻¹ ^ 2 * (C_tay * M_A ^ 3 * (∑ j : Fin d, (y j) ^ 2) ^ 3) := by
        field_simp [ht0.ne']
      have h4 : t⁻¹ ^ 2 * (C_tay * M_A ^ 3 * (∑ j : Fin d, (y j) ^ 2) ^ 3) ≤
          t⁻¹ ^ 2 * (M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_R_ge
          (pow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (y j)) 3)) (sq_nonneg _)
      linarith only [h1, h2, h4]
    let u : ℝ := t⁻¹ * Q_y y - R6
    have hy_sq : ∑ j : Fin d, (y j) ^ 2 ≤ (d : ℝ) * rad ^ 2 := by
      calc ∑ j : Fin d, (y j) ^ 2
          ≤ ∑ _j : Fin d, rad ^ 2 := Finset.sum_le_sum fun j _ => by
            have hj := hy j (Set.mem_univ j)
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y j)) (abs_le.mpr hj) 2
        _ = (d : ℝ) * rad ^ 2 := by simp
    have hQ_le1 : t⁻¹ * Q_y y ≤ 1 := by
      have hpow : t⁻¹ * (t ^ (1 / 10 : ℝ)) ^ 4 = t ^ (-(3 / 5 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast (t ^ (1 / 10 : ℝ)),
          ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 1; norm_num
      have hle1 : t ^ (-(3 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
      calc t⁻¹ * Q_y y ≤ t⁻¹ * (M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (hQ_y_upper y) (inv_nonneg.mpr ht0.le)
        _ ≤ t⁻¹ * (M_Q * ((d : ℝ) * rad ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy_sq 2) hM_Q_pos.le)
              (inv_nonneg.mpr ht0.le)
        _ = (M_Q * (d : ℝ) ^ 2 * c₀ ^ 4) * (t⁻¹ * (t ^ (1 / 10 : ℝ)) ^ 4) := by
            simp only [rad]; ring
        _ = (M_Q * (d : ℝ) ^ 2 * c₀ ^ 4) * t ^ (-(3 / 5 : ℝ)) := by rw [hpow]
        _ ≤ 1 * 1 := mul_le_mul hc₀_Q hle1 (Real.rpow_nonneg ht0.le _) zero_le_one
        _ = 1 := mul_one 1
    have hR6_le1 : |R6| ≤ 1 := by
      have hpow : t⁻¹ ^ 2 * (t ^ (1 / 10 : ℝ)) ^ 6 = t ^ (-(7 / 5 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast (t ^ (-1 : ℝ)), ← Real.rpow_mul ht0.le,
          ← Real.rpow_natCast (t ^ (1 / 10 : ℝ)), ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 1; norm_num
      have hle1 : t ^ (-(7 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
      calc |R6| ≤ t⁻¹ ^ 2 * (M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) := hR6_abs
        _ ≤ t⁻¹ ^ 2 * (M_R * ((d : ℝ) * rad ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy_sq 3) hM_R_pos.le)
              (sq_nonneg _)
        _ = (M_R * (d : ℝ) ^ 3 * c₀ ^ 6) * (t⁻¹ ^ 2 * (t ^ (1 / 10 : ℝ)) ^ 6) := by
            simp only [rad]; ring
        _ = (M_R * (d : ℝ) ^ 3 * c₀ ^ 6) * t ^ (-(7 / 5 : ℝ)) := by rw [hpow]
        _ ≤ 1 * 1 := mul_le_mul hc₀_R hle1 (Real.rpow_nonneg ht0.le _) zero_le_one
        _ = 1 := mul_one 1
    have hu_abs : |u| ≤ 2 := by
      have h1 : |t⁻¹ * Q_y y| = t⁻¹ * Q_y y :=
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) (hQ_y_nonneg y))
      calc |u| ≤ |t⁻¹ * Q_y y| + |R6| := abs_sub _ _
        _ ≤ 1 + 1 := by linarith only [h1, hQ_le1, hR6_le1]
        _ = 2 := by norm_num
    have hexp_fac : Real.exp (-t * C.dispersion k) =
        Real.exp u * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      simp only [u, R6]
      linarith only [hquad_k, hQ_k]
    rw [hexp_fac, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff_u : |Real.exp u - (1 + t⁻¹ * Q_y y)| ≤ 8 * u ^ 2 + |R6| := by
      have htri : |Real.exp u - (1 + t⁻¹ * Q_y y)| ≤ |Real.exp u - (1 + u)| + |R6| := by
        have : Real.exp u - (1 + t⁻¹ * Q_y y) = (Real.exp u - (1 + u)) - R6 := by
          simp only [u]; ring
        rw [this]
        exact abs_sub _ _
      linarith only [htri, exp_sub_one_sub_abs_le hu_abs]
    have hu2 : u ^ 2 ≤ 2 * (t⁻¹ * Q_y y) ^ 2 + 2 * R6 ^ 2 := by
      have hsq : 0 ≤ (t⁻¹ * Q_y y + R6) ^ 2 := sq_nonneg _
      have hid : 2 * (t⁻¹ * Q_y y) ^ 2 + 2 * R6 ^ 2 - u ^ 2 = (t⁻¹ * Q_y y + R6) ^ 2 := by
        simp only [u]; ring
      linarith only [hsq, hid]
    have hQ2 : (t⁻¹ * Q_y y) ^ 2 ≤ t⁻¹ ^ 2 * (M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc (Q_y y) ^ 2 ≤ (M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (hQ_y_nonneg y) (hQ_y_upper y) 2
        _ = M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 := by ring
    have hR2 : R6 ^ 2 ≤ t⁻¹ ^ 2 * (M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6) := by
      have htinv_le1 : t⁻¹ ^ 2 ≤ 1 := by
        have h1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
        simpa using pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) h1 2
      calc R6 ^ 2 = |R6| ^ 2 := (sq_abs R6).symm
        _ ≤ (t⁻¹ ^ 2 * (M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hR6_abs 2
        _ = t⁻¹ ^ 2 * (t⁻¹ ^ 2 * (M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6)) := by ring
        _ ≤ 1 * (t⁻¹ ^ 2 * (M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6)) :=
            mul_le_mul_of_nonneg_right htinv_le1 (by positivity)
        _ = t⁻¹ ^ 2 * (M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6) := by ring
    have hcomb : |Real.exp u - (1 + t⁻¹ * Q_y y)| ≤
        t⁻¹ ^ 2 * (16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
          16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
          M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) := by
      linarith only [hdiff_u, hu2, hQ2, hR2, hR6_abs]
    calc |Real.exp u - (1 + t⁻¹ * Q_y y)| * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)
        ≤ (t⁻¹ ^ 2 * (16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
            16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
            M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3)) *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = _ := by ring
  have hnorm_int := norm_integral_le_of_norm_le (g := fun y : Fin d → ℝ =>
      t⁻¹ ^ 2 * ((16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
        16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
        M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)))
    hdom_int.integrableOn ((ae_restrict_iff' hB_meas).mpr (Filter.Eventually.of_forall hpt_err))
  have hle_univ : ∫ y in B_t,
      t⁻¹ ^ 2 * ((16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
        16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
        M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) ≤
      t⁻¹ ^ 2 * I_in := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact setIntegral_le_integral hI_in_int
      (Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (Real.exp_pos _).le)
  rw [Real.norm_eq_abs] at hnorm_int
  have htinv2 : t⁻¹ ^ 2 = t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  calc |∫ y in B_t, (Real.exp (-t * C.dispersion (M_t.mulVec y)) -
          (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))|
      ≤ t⁻¹ ^ 2 * I_in := hnorm_int.trans hle_univ
    _ = I_in * t ^ (-2 : ℝ) := by rw [htinv2, mul_comm]

private lemma heatKernelOrigin_asymptotics {d : ℕ} (C : FiniteRangeCoupling d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 1 ≤ t →
      |C.heatKernelOrigin t -
        C.kappa * t ^ (-(d : ℝ) / 2) * (1 + C.quarticConst * t⁻¹)| ≤
        C₁ * t ^ (-(d : ℝ) / 2 - 2) := by
  have hd0 : 0 < d := by have := C.hd; omega
  let D : Matrix (Fin d) (Fin d) ℝ := C.stiffnessMatrix
  obtain ⟨A, hA_det_abs, hA_det_ne, hquad_A, hQ_y_int⟩ := stiffnessMatrix_gaussian_diag C
  let Q_y (y : Fin d → ℝ) : ℝ := C.quarticForm (A.mulVec y)
  have hQ_y_nonneg : ∀ y, 0 ≤ Q_y y := fun y =>
    mul_nonneg (by linarith [C.spin_pos])
      (Finset.sum_nonneg fun v _ => mul_nonneg (C.hJ_nonneg v) (by positivity))
  -- Step 2: Obtain Taylor and coercivity constants from `t01`
  obtain ⟨C_tay, hC_tay_pos, hC_tay⟩ := C.dispersion_quartic_taylor
  obtain ⟨c_coer, hc_coer_pos, hc_coer⟩ := C.dispersion_coercive
  -- Norm bounds on `A` and `D`
  let M_A : ℝ := (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) + 1
  have hM_A_pos : 0 < M_A := by positivity
  have hAy_norm : ∀ y : Fin d → ℝ, ∑ i : Fin d, (A.mulVec y i) ^ 2 ≤ M_A * ∑ j : Fin d, (y j) ^ 2 := by
    intro y
    calc ∑ i : Fin d, (A.mulVec y i) ^ 2
        = ∑ i : Fin d, (∑ j : Fin d, A i j * y j) ^ 2 := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin d, (∑ j : Fin d, (A i j) ^ 2) * (∑ j : Fin d, (y j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) y
      _ = (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * ∑ j : Fin d, (y j) ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ M_A * ∑ j : Fin d, (y j) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let M_D : ℝ := (C.spin / 2) * (∑ v ∈ C.support, C.J v * ∑ j : Fin d, ((v j : ℝ)) ^ 2) + 1
  have hM_D_pos : 0 < M_D := by
    have hnn : 0 ≤ (C.spin / 2) * (∑ v ∈ C.support, C.J v * ∑ j : Fin d, ((v j : ℝ)) ^ 2) :=
      mul_nonneg (by linarith [C.spin_pos]) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (C.hJ_nonneg v) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    dsimp only [M_D]; linarith
  have hD_upper : ∀ k : Fin d → ℝ,
      dotProduct k (D.mulVec k) ≤ M_D * ∑ j : Fin d, (k j) ^ 2 := fun k => by
    rw [show D = C.stiffnessMatrix from rfl, C.stiffnessMatrix_quadForm]
    have h1 : (C.spin / 2) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 2 ≤
        (C.spin / 2) * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, (k j) ^ 2) * ∑ j : Fin d, ((v j : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k (fun j => (v j : ℝ))) (C.hJ_nonneg v))
        (by linarith [C.spin_pos])
    have h2 : (C.spin / 2) * ∑ v ∈ C.support, C.J v * ((∑ j : Fin d, (k j) ^ 2) * ∑ j : Fin d, ((v j : ℝ)) ^ 2) =
        ((C.spin / 2) * ∑ v ∈ C.support, C.J v * ∑ j : Fin d, ((v j : ℝ)) ^ 2) * ∑ j : Fin d, (k j) ^ 2 := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h3 : ((C.spin / 2) * ∑ v ∈ C.support, C.J v * ∑ j : Fin d, ((v j : ℝ)) ^ 2) * ∑ j : Fin d, (k j) ^ 2 ≤
        M_D * ∑ j : Fin d, (k j) ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [M_D]; linarith) (Finset.sum_nonneg fun j _ => sq_nonneg (k j))
    linarith only [h1, h2, h3]
  let M_Q : ℝ := (C.spin / 24) * (∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) * M_A ^ 2 + 1
  have hM_Q_pos : 0 < M_Q := by
    have hnn : 0 ≤ (C.spin / 24) * (∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) * M_A ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith [C.spin_pos]) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (C.hJ_nonneg v) (sq_nonneg _))) (sq_nonneg _)
    dsimp only [M_Q]; linarith
  have hQ_y_upper : ∀ y : Fin d → ℝ, Q_y y ≤ M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2 := fun y => by
    simp only [Q_y, FiniteRangeCoupling.quarticForm]
    have h1 : (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, A.mulVec y j * (v j : ℝ)) ^ 4 ≤
        (C.spin / 24) * ∑ v ∈ C.support, C.J v *
          ((∑ j : Fin d, (A.mulVec y j) ^ 2) ^ 2 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
        (C.hJ_nonneg v)) (by linarith [C.spin_pos])
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A.mulVec y) (fun j => (v j : ℝ))
      calc (∑ j : Fin d, A.mulVec y j * (v j : ℝ)) ^ 4
          = ((∑ j : Fin d, A.mulVec y j * (v j : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ j : Fin d, (A.mulVec y j) ^ 2) * (∑ j : Fin d, ((v j : ℝ)) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = _ := mul_pow _ _ 2
    have h2 : (∑ j : Fin d, (A.mulVec y j) ^ 2) ^ 2 ≤ M_A ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 2 := by
      calc (∑ j : Fin d, (A.mulVec y j) ^ 2) ^ 2
          ≤ (M_A * ∑ j : Fin d, (y j) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hAy_norm y) 2
        _ = M_A ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 2 := mul_pow _ _ 2
    have h3 : (C.spin / 24) * ∑ v ∈ C.support, C.J v *
          ((∑ j : Fin d, (A.mulVec y j) ^ 2) ^ 2 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) ≤
        ((C.spin / 24) * (∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) * M_A ^ 2) *
          (∑ j : Fin d, (y j) ^ 2) ^ 2 := by
      have hrw : (C.spin / 24) * ∑ v ∈ C.support, C.J v *
            ((∑ j : Fin d, (A.mulVec y j) ^ 2) ^ 2 * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) =
          ((C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) *
            (∑ j : Fin d, (A.mulVec y j) ^ 2) ^ 2 := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hrw]
      have hc_nn : 0 ≤ (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2 :=
        mul_nonneg (by linarith [C.spin_pos]) (Finset.sum_nonneg fun v _ =>
          mul_nonneg (C.hJ_nonneg v) (sq_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left h2 hc_nn
      linarith only [hmul]
    have hy4 : 0 ≤ (∑ j : Fin d, (y j) ^ 2) ^ 2 := sq_nonneg _
    have h4 : ((C.spin / 24) * (∑ v ∈ C.support, C.J v * (∑ j : Fin d, ((v j : ℝ)) ^ 2) ^ 2) * M_A ^ 2) *
          (∑ j : Fin d, (y j) ^ 2) ^ 2 ≤ M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [M_Q]; linarith) hy4
    linarith only [h1, h3, h4]
  -- Step 3: Pick inner radius scale `c₀ > 0`
  have hd_pos : (0 : ℝ) < (d : ℝ) := by have := C.hd; positivity
  let M_R : ℝ := C_tay * M_A ^ 3 + 1
  have hM_R_pos : 0 < M_R := by positivity
  let c₀ : ℝ := min 1 (min (Real.pi / Real.sqrt (M_A * (d : ℝ)))
    (min ((M_Q * (d : ℝ) ^ 2) ^ (-(1 / 4 : ℝ))) ((M_R * (d : ℝ) ^ 3) ^ (-(1 / 6 : ℝ)))))
  have hc₀_pos : 0 < c₀ := by
    refine lt_min zero_lt_one (lt_min (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
  have hc₀_le_pi : c₀ * Real.sqrt (M_A * (d : ℝ)) ≤ Real.pi := by
    have h1 : c₀ ≤ Real.pi / Real.sqrt (M_A * (d : ℝ)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp h1
  have hc₀_Q : M_Q * (d : ℝ) ^ 2 * c₀ ^ 4 ≤ 1 := by
    have h1 : c₀ ≤ (M_Q * (d : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 : c₀ ^ 4 ≤ ((M_Q * (d : ℝ) ^ 2) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hc₀_pos.le h1 4
    have h3 : ((M_Q * (d : ℝ) ^ 2) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = (M_Q * (d : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h3] at h2
    have hpos : 0 < M_Q * (d : ℝ) ^ 2 := by positivity
    calc M_Q * (d : ℝ) ^ 2 * c₀ ^ 4
        ≤ M_Q * (d : ℝ) ^ 2 * (M_Q * (d : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hc₀_R : M_R * (d : ℝ) ^ 3 * c₀ ^ 6 ≤ 1 := by
    have h1 : c₀ ≤ (M_R * (d : ℝ) ^ 3) ^ (-(1 / 6 : ℝ)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : c₀ ^ 6 ≤ ((M_R * (d : ℝ) ^ 3) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) :=
      pow_le_pow_left₀ hc₀_pos.le h1 6
    have h3 : ((M_R * (d : ℝ) ^ 3) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) = (M_R * (d : ℝ) ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show -(1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h3] at h2
    have hpos : 0 < M_R * (d : ℝ) ^ 3 := by positivity
    calc M_R * (d : ℝ) ^ 3 * c₀ ^ 6
        ≤ M_R * (d : ℝ) ^ 3 * (M_R * (d : ℝ) ^ 3)⁻¹ := mul_le_mul_of_nonneg_left h2 hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  -- Step 4: Exponential decay bounds for outer BZ integral and Gaussian tail
  obtain ⟨K_out, hK_out_pos, hK_out⟩ :=
    exp_neg_mul_rpow_le_const_mul_rpow (c := c_coer * c₀ ^ 2 / (2 * M_D)) (α := 1 / 5)
      (M := (d : ℝ) / 2 + 2) (by positivity) (by norm_num) (by positivity)
  obtain ⟨K_tail, hK_tail_pos, hK_tail⟩ :=
    exp_neg_mul_rpow_le_const_mul_rpow (c := c₀ ^ 2 / 4) (α := 1 / 5)
      (M := 2) (by positivity) (by norm_num) (by norm_num)
  -- Fixed integrable constants over `ℝ^d`
  let I_in : ℝ := ∫ y : Fin d → ℝ,
    (16 * M_Q ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 4 +
      16 * M_R ^ 2 * (∑ j : Fin d, (y j) ^ 2) ^ 6 +
      M_R * (∑ j : Fin d, (y j) ^ 2) ^ 3) *
    Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)
  let I_tail : ℝ := ∫ y : Fin d → ℝ,
    (1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) *
    Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin d, (y j) ^ 2)
  have hI_in_nn : 0 ≤ I_in := integral_nonneg fun y =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun y =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hpref_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ)) * |A.det| :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (abs_pos.mpr hA_det_ne)
  let C₁ : ℝ := K_out + (2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * (I_in + K_tail * I_tail) + 1
  refine ⟨C₁, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  -- Define `M_t = t^{-1/2} A` and `B_t = [-c₀ t^{1/10}, c₀ t^{1/10}]^d`
  let M_t : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt t)⁻¹ • A
  let rad : ℝ := c₀ * t ^ (1 / 10 : ℝ)
  have hrad_pos : 0 < rad := mul_pos hc₀_pos (Real.rpow_pos_of_pos ht0 _)
  let B_t : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Icc (-rad) rad
  let K_t : Set (Fin d → ℝ) := (fun y => M_t.mulVec y) '' B_t
  have hMt_det : M_t.det = (Real.sqrt t)⁻¹ ^ d * A.det := by
    simp [M_t]
  have hMt_det_abs : |M_t.det| = t ^ (-(d : ℝ) / 2) * |A.det| := by
    rw [hMt_det, abs_mul, abs_pow, abs_inv, abs_of_pos (Real.sqrt_pos.mpr ht0)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht0.le]
    congr 1; ring
  have hMt_det_ne : M_t.det ≠ 0 := by
    intro h0
    have hpos : 0 < t ^ (-(d : ℝ) / 2) * |A.det| :=
      mul_pos (Real.rpow_pos_of_pos ht0 _) (abs_pos.mpr hA_det_ne)
    rw [h0, abs_zero] at hMt_det_abs; linarith
  have hB_meas : MeasurableSet B_t := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB_compact : IsCompact B_t := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_compact : IsCompact K_t := hB_compact.image (Matrix.mulVecLin M_t).continuous_of_finiteDimensional
  have hK_meas : MeasurableSet K_t := hK_compact.measurableSet
  -- Inclusion `K_t ⊆ brillouinZone d`
  have hK_sub : K_t ⊆ brillouinZone d := by
    rintro k ⟨y, hy, rfl⟩ j _
    have hy_sq : ∑ i : Fin d, (y i) ^ 2 ≤ (d : ℝ) * rad ^ 2 := by
      calc ∑ i : Fin d, (y i) ^ 2
          ≤ ∑ _i : Fin d, rad ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi := hy i (Set.mem_univ i)
            have habs : |y i| ≤ rad := abs_le.mpr hi
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y i)) habs 2
        _ = (d : ℝ) * rad ^ 2 := by simp
    have hAy_sq : (A.mulVec y j) ^ 2 ≤ M_A * (d : ℝ) * rad ^ 2 := by
      have h1 : (A.mulVec y j) ^ 2 ≤ ∑ i : Fin d, (A.mulVec y i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (A.mulVec y i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      calc (A.mulVec y j) ^ 2 ≤ ∑ i : Fin d, (A.mulVec y i) ^ 2 := h1
        _ ≤ M_A * ∑ i : Fin d, (y i) ^ 2 := hAy_norm y
        _ ≤ M_A * ((d : ℝ) * rad ^ 2) := mul_le_mul_of_nonneg_left hy_sq hM_A_pos.le
        _ = M_A * (d : ℝ) * rad ^ 2 := by ring
    have hMt_j : (M_t.mulVec y j) ^ 2 ≤ t⁻¹ * M_A * (d : ℝ) * rad ^ 2 := by
      have heq : M_t.mulVec y j = (Real.sqrt t)⁻¹ * A.mulVec y j := by
        simp [M_t, Matrix.smul_mulVec]
      rw [heq, mul_pow, inv_pow, Real.sq_sqrt ht0.le]
      calc t⁻¹ * (A.mulVec y j) ^ 2 ≤ t⁻¹ * (M_A * (d : ℝ) * rad ^ 2) :=
            mul_le_mul_of_nonneg_left hAy_sq (inv_nonneg.mpr ht0.le)
        _ = t⁻¹ * M_A * (d : ℝ) * rad ^ 2 := by ring
    have hrad_t : t⁻¹ * rad ^ 2 ≤ c₀ ^ 2 := by
      have hpow : t⁻¹ * (t ^ (1 / 10 : ℝ)) ^ 2 = t ^ (-(4 / 5 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast (t ^ (1 / 10 : ℝ)),
          ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 1; norm_num
      have hle1 : t ^ (-(4 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
      calc t⁻¹ * rad ^ 2 = c₀ ^ 2 * (t⁻¹ * (t ^ (1 / 10 : ℝ)) ^ 2) := by simp only [rad]; ring
        _ = c₀ ^ 2 * t ^ (-(4 / 5 : ℝ)) := by rw [hpow]
        _ ≤ c₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
        _ = c₀ ^ 2 := mul_one _
    have hsq_le : (M_t.mulVec y j) ^ 2 ≤ Real.pi ^ 2 := by
      have h1 : t⁻¹ * M_A * (d : ℝ) * rad ^ 2 = M_A * (d : ℝ) * (t⁻¹ * rad ^ 2) := by ring
      have h2 : M_A * (d : ℝ) * c₀ ^ 2 = (c₀ * Real.sqrt (M_A * (d : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      calc (M_t.mulVec y j) ^ 2 ≤ M_A * (d : ℝ) * (t⁻¹ * rad ^ 2) := by linarith
        _ ≤ M_A * (d : ℝ) * c₀ ^ 2 := mul_le_mul_of_nonneg_left hrad_t (by positivity)
        _ = (c₀ * Real.sqrt (M_A * (d : ℝ))) ^ 2 := h2
        _ ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by positivity) hc₀_le_pi 2
    have habs : |M_t.mulVec y j| ≤ Real.pi := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq Real.pi_pos.le)
    exact abs_le.mp habs
  -- Split `∫_{BZ} = ∫_{K_t} + ∫_{BZ \ K_t}`
  have hbz_meas : MeasurableSet (brillouinZone d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbz_compact : IsCompact (brillouinZone d) := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont_exp : Continuous (fun k : Fin d → ℝ => Real.exp (-t * C.dispersion k)) := by
    have : Continuous C.dispersion := by unfold FiniteRangeCoupling.dispersion; fun_prop
    fun_prop
  have hint_bz : IntegrableOn (fun k => Real.exp (-t * C.dispersion k)) (brillouinZone d) :=
    hcont_exp.continuousOn.integrableOn_compact hbz_compact
  have hsplit_bz : ∫ k in brillouinZone d, Real.exp (-t * C.dispersion k) =
      (∫ k in K_t, Real.exp (-t * C.dispersion k)) +
      (∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k)) := by
    have hunion : K_t ∪ (brillouinZone d \ K_t) = brillouinZone d := Set.union_sdiff_cancel hK_sub
    have hdisj : Disjoint K_t (brillouinZone d \ K_t) := disjoint_sdiff_self_right
    conv_lhs => rw [← hunion]
    rw [setIntegral_union hdisj (hbz_meas.diff hK_meas)
      (hint_bz.mono_set hK_sub) (hint_bz.mono_set Set.sdiff_subset)]
  -- Bound outer integral `∫_{BZ \ K_t} e^{-t ε(k)}`
  have houter_bound : (2 * Real.pi) ^ (-(d : ℝ)) *
      ∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k) ≤
      K_out * t ^ (-(d : ℝ) / 2 - 2) := by
    have hpt : ∀ k ∈ brillouinZone d \ K_t,
        Real.exp (-t * C.dispersion k) ≤
          Real.exp (-(c_coer * c₀ ^ 2 / (2 * M_D)) * t ^ (1 / 5 : ℝ)) := by
      intro k ⟨hk_bz, hk_not⟩
      refine Real.exp_le_exp.mpr ?_
      -- Let `y = M_t⁻¹ k`; since `k ∉ K_t`, `y ∉ B_t`, so `∃ j, |y j| > rad`
      let y : Fin d → ℝ := M_t⁻¹.mulVec k
      have huMt : IsUnit M_t.det := isUnit_iff_ne_zero.mpr hMt_det_ne
      have hMty : M_t.mulVec y = k := by
        simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huMt]
      have hy_not : y ∉ B_t := fun hy => hk_not ⟨y, hy, hMty⟩
      have hex_j : ∃ j : Fin d, rad < |y j| := by
        by_contra hall
        push Not at hall
        exact hy_not fun j _ => abs_le.mp (hall j)
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hy_sq : rad ^ 2 ≤ ∑ j : Fin d, (y j) ^ 2 := by
        calc rad ^ 2 ≤ |y j₀| ^ 2 := pow_le_pow_left₀ hrad_pos.le hj₀.le 2
          _ = (y j₀) ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin d, (y j) ^ 2 :=
              Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
      have hquad_k : t * dotProduct k (D.mulVec k) = (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2 := by
        rw [← hMty]
        have hsm : M_t.mulVec y = (Real.sqrt t)⁻¹ • A.mulVec y := by simp [M_t, Matrix.smul_mulVec]
        rw [hsm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          hquad_A y]
        have : t * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * ((1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) =
            (t * ((Real.sqrt t)⁻¹) ^ 2) * ((1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) := by ring
        rw [this, inv_pow, Real.sq_sqrt ht0.le, mul_inv_cancel₀ ht0.ne', one_mul]
      have hk_sq_ge : (rad ^ 2 / (2 * M_D)) ≤ t * ∑ j : Fin d, (k j) ^ 2 := by
        have hup := hD_upper k
        have h1 : rad ^ 2 / 2 ≤ t * dotProduct k (D.mulVec k) := by linarith only [hy_sq, hquad_k]
        have h2 : t * dotProduct k (D.mulVec k) ≤ M_D * (t * ∑ j : Fin d, (k j) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hup ht0.le
          linarith only [this]
        rw [div_le_iff₀ (by positivity)]
        linarith only [h1, h2]
      have hrad2 : rad ^ 2 = c₀ ^ 2 * t ^ (1 / 5 : ℝ) := by
        simp only [rad, mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        congr 1; norm_num
      have hdisp_ge : c_coer * c₀ ^ 2 / (2 * M_D) * t ^ (1 / 5 : ℝ) ≤ t * C.dispersion k := by
        have hc := hc_coer k hk_bz
        have h1 : c_coer * (t * ∑ j : Fin d, (k j) ^ 2) ≤ t * C.dispersion k := by
          have := mul_le_mul_of_nonneg_left hc ht0.le
          linarith only [this]
        have h2 : c_coer * (rad ^ 2 / (2 * M_D)) ≤ c_coer * (t * ∑ j : Fin d, (k j) ^ 2) :=
          mul_le_mul_of_nonneg_left hk_sq_ge hc_coer_pos.le
        rw [hrad2] at h2
        have heq : c_coer * (c₀ ^ 2 * t ^ (1 / 5 : ℝ) / (2 * M_D)) =
            c_coer * c₀ ^ 2 / (2 * M_D) * t ^ (1 / 5 : ℝ) := by ring
        linarith only [h1, h2, heq]
      linarith only [hdisp_ge]
    have hbz_vol : volume (brillouinZone d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
      simp only [brillouinZone, volume_pi, Measure.pi_pi, Real.volume_Icc]
      have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
      simp_rw [h2pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by positivity)]
    have hfin : volume (brillouinZone d \ K_t) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (by rw [hbz_vol]; exact ENNReal.ofReal_lt_top)).ne
    have hint_le := setIntegral_mono_on (hint_bz.mono_set Set.sdiff_subset)
      (integrableOn_const hfin) (hbz_meas.diff hK_meas) hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hint_le
    have hvol_le : (volume (brillouinZone d \ K_t)).toReal ≤ (2 * Real.pi) ^ d := by
      have hm := measure_mono (μ := volume) (Set.sdiff_subset : brillouinZone d \ K_t ⊆ brillouinZone d)
      have h1 := ENNReal.toReal_mono (by rw [hbz_vol]; exact ENNReal.ofReal_ne_top) hm
      rwa [hbz_vol, ENNReal.toReal_ofReal (by positivity)] at h1
    have hdec := hK_out t ht
    have hneg_exp : -((d : ℝ) / 2 + 2) = -(d : ℝ) / 2 - 2 := by ring
    rw [hneg_exp] at hdec
    calc (2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k)
        ≤ (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ d *
            Real.exp (-(c_coer * c₀ ^ 2 / (2 * M_D)) * t ^ (1 / 5 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          exact hint_le.trans (mul_le_mul_of_nonneg_right hvol_le (Real.exp_pos _).le)
      _ = Real.exp (-(c_coer * c₀ ^ 2 / (2 * M_D)) * t ^ (1 / 5 : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel,
            Real.rpow_zero, one_mul]
      _ ≤ K_out * t ^ (-(d : ℝ) / 2 - 2) := hdec
  -- Step 5: Change of variables on `K_t = M_t '' B_t`
  have hchg_K : ∫ k in K_t, Real.exp (-t * C.dispersion k) =
      t ^ (-(d : ℝ) / 2) * |A.det| * ∫ y in B_t, Real.exp (-t * C.dispersion (M_t.mulVec y)) := by
    rw [integral_image_mulVec_eq' M_t hMt_det_ne B_t hB_meas, hMt_det_abs]
  -- Main term identity
  have hpref_kappa : (2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * (Real.sqrt (2 * Real.pi)) ^ d = C.kappa := by
    rw [hA_det_abs]
    unfold FiniteRangeCoupling.kappa
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h4pi : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) h2pi_pos.le]; congr 1; ring
    have hsq : (Real.sqrt (2 * Real.pi)) ^ d = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]; congr 1; ring
    rw [h4pi, hsq, mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg h2pi_pos.le]
    have hcomb : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 2) =
        (2 * Real.pi) ^ (-((d : ℝ) / 2)) := by
      rw [← Real.rpow_add h2pi_pos]; congr 1; ring
    have h2_pow : (2 : ℝ) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ (-((d : ℝ) / 2)) := by congr 1; ring
    rw [h2_pow]
    calc (2 * Real.pi) ^ (-(d : ℝ)) * ((2 : ℝ) ^ (-((d : ℝ) / 2)) * (Real.sqrt D.det)⁻¹) *
          (2 * Real.pi) ^ ((d : ℝ) / 2)
        = (2 : ℝ) ^ (-((d : ℝ) / 2)) *
            ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 2)) * (Real.sqrt D.det)⁻¹ := by ring
      _ = (2 : ℝ) ^ (-((d : ℝ) / 2)) * (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt D.det)⁻¹ := by
          rw [hcomb]
  have hQ_cont : Continuous Q_y := by
    unfold Q_y FiniteRangeCoupling.quarticForm
    have hMc := (Matrix.mulVecLin A).continuous_of_finiteDimensional
    fun_prop
  have hmain_int : ∫ y : Fin d → ℝ,
      (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
      (Real.sqrt (2 * Real.pi)) ^ d * (1 + C.quarticConst * t⁻¹) := by
    have hint1 : Integrable (fun y : Fin d → ℝ => Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
      simpa using integrable_sum_sq_pow_mul_exp hd0 0 (1 / 2) (by norm_num)
    have hint2 : Integrable (fun y : Fin d → ℝ => Q_y y * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
      refine ((integrable_sum_sq_pow_mul_exp hd0 2 (1 / 2) (by norm_num)).const_mul M_Q).mono'
        (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hQ_y_nonneg y) (Real.exp_pos _).le), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hQ_y_upper y) (Real.exp_pos _).le
    have hsplit : (fun y : Fin d → ℝ => (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) =
        fun y => Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) +
          t⁻¹ * (Q_y y * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := funext fun y => by ring
    rw [hsplit, integral_add hint1 (hint2.const_mul t⁻¹), integral_const_mul,
      integral_exp_neg_half_sq_pi, hQ_y_int]
    ring
  -- Step 6: Inner Taylor error on `B_t`
  have hinner_err : |(∫ y in B_t, Real.exp (-t * C.dispersion (M_t.mulVec y))) -
      (∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))| ≤
      I_in * t ^ (-2 : ℝ) :=
    heatKernelOrigin_inner_err C A C_tay M_A M_Q M_R c₀ t hC_tay_pos hM_Q_pos hM_R_pos hc₀_pos ht
      hC_tay hquad_A hAy_norm hQ_y_upper (by dsimp only [M_R]; linarith) hc₀_Q hc₀_R
  -- Shared integrability of the main integrand and the quarter-rate Gaussian tail majorant
  have hI_tail_int : Integrable (fun y : Fin d → ℝ =>
      (1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) *
        Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
    have h0 := integrable_sum_sq_pow_mul_exp hd0 0 (1 / 4) (by norm_num)
    have h2 := (integrable_sum_sq_pow_mul_exp hd0 2 (1 / 4) (by norm_num)).const_mul M_Q
    exact (h0.add h2).congr (Filter.Eventually.of_forall fun y => by
      dsimp only [Pi.add_apply]; rw [pow_zero, one_mul]; ring)
  have hint_main_all : Integrable (fun y : Fin d → ℝ =>
      (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
    have h0 := integrable_sum_sq_pow_mul_exp hd0 0 (1 / 2) (by norm_num)
    have h2 := (integrable_sum_sq_pow_mul_exp hd0 2 (1 / 2) (by norm_num)).const_mul M_Q
    have hdom : Integrable (fun y : Fin d → ℝ =>
        (1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) :=
      (h0.add h2).congr (Filter.Eventually.of_forall fun y => by
        dsimp only [Pi.add_apply]; rw [pow_zero, one_mul]; ring)
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr ht0.le) (hQ_y_nonneg y)))
      (Real.exp_pos _).le)]
    have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hleQ : t⁻¹ * Q_y y ≤ Q_y y := mul_le_of_le_one_left (hQ_y_nonneg y) htinv
    exact mul_le_mul_of_nonneg_right (by linarith only [hleQ, hQ_y_upper y]) (Real.exp_pos _).le
  -- Step 7: Gaussian tail `∫_{B_tᶜ} (1 + t⁻¹ Q_y) e^{-‖y‖²/2} ≤ K_tail * I_tail * t^{-2}`
  have htail_err : |∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)| ≤
      K_tail * I_tail * t ^ (-2 : ℝ) := by
    have hnn : 0 ≤ ∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) :=
      integral_nonneg fun y => mul_nonneg (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr ht0.le) (hQ_y_nonneg y)))
        (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    have hdom_tail : Integrable (fun y : Fin d → ℝ =>
        Real.exp (-(c₀ ^ 2 / 4) * t ^ (1 / 5 : ℝ)) *
          ((1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) :=
      hI_tail_int.const_mul _
    have hpt_tail : ∀ y ∈ B_tᶜ,
        (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) ≤
        Real.exp (-(c₀ ^ 2 / 4) * t ^ (1 / 5 : ℝ)) *
          ((1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) := by
      intro y hy
      have hex_j : ∃ j : Fin d, rad < |y j| := by
        by_contra hall; push Not at hall
        exact hy fun j _ => abs_le.mp (hall j)
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hy_sq : rad ^ 2 ≤ ∑ j : Fin d, (y j) ^ 2 := by
        calc rad ^ 2 ≤ |y j₀| ^ 2 := pow_le_pow_left₀ hrad_pos.le hj₀.le 2
          _ = (y j₀) ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin d, (y j) ^ 2 :=
              Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
      have hrad2 : rad ^ 2 = c₀ ^ 2 * t ^ (1 / 5 : ℝ) := by
        simp only [rad, mul_pow]; congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) ≤
          Real.exp (-(c₀ ^ 2 / 4) * t ^ (1 / 5 : ℝ)) *
            Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin d, (y j) ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith only [hy_sq, hrad2]
      have hQ_le : 1 + t⁻¹ * Q_y y ≤ 1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2 := by
        have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
        have h1 : t⁻¹ * Q_y y ≤ 1 * Q_y y := mul_le_mul_of_nonneg_right htinv (hQ_y_nonneg y)
        linarith only [h1, hQ_y_upper y]
      have h1 := mul_le_mul hQ_le hexp_le (Real.exp_pos _).le (by positivity)
      linarith only [h1]
    have hle1 := setIntegral_mono_on hint_main_all.integrableOn hdom_tail.integrableOn hB_meas.compl hpt_tail
    have hle2 : ∫ y in B_tᶜ, Real.exp (-(c₀ ^ 2 / 4) * t ^ (1 / 5 : ℝ)) *
        ((1 + M_Q * (∑ j : Fin d, (y j) ^ 2) ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) ≤
        Real.exp (-(c₀ ^ 2 / 4) * t ^ (1 / 5 : ℝ)) * I_tail := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact setIntegral_le_integral hI_tail_int
        (Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (Real.exp_pos _).le)
    have hdec := hK_tail t ht
    calc ∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)
        ≤ Real.exp (-(c₀ ^ 2 / 4) * t ^ (1 / 5 : ℝ)) * I_tail := hle1.trans hle2
      _ ≤ (K_tail * t ^ (-2 : ℝ)) * I_tail := mul_le_mul_of_nonneg_right hdec hI_tail_nn
      _ = K_tail * I_tail * t ^ (-2 : ℝ) := by ring
  -- Step 8: Combine all three pieces!
  have hsplit_main : ∫ y : Fin d → ℝ,
      (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2) =
      (∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) +
      (∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) :=
    (integral_add_compl hB_meas hint_main_all).symm
  have hdiff_eq : C.heatKernelOrigin t -
      C.kappa * t ^ (-(d : ℝ) / 2) * (1 + C.quarticConst * t⁻¹) =
      ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k)) +
      ((2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * t ^ (-(d : ℝ) / 2)) *
        (((∫ y in B_t, Real.exp (-t * C.dispersion (M_t.mulVec y))) -
          (∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) -
         (∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) := by
    unfold FiniteRangeCoupling.heatKernelOrigin
    rw [hsplit_bz, mul_add, hchg_K]
    have hk_rew : C.kappa * t ^ (-(d : ℝ) / 2) * (1 + C.quarticConst * t⁻¹) =
        ((2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * t ^ (-(d : ℝ) / 2)) *
          ((∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)) +
           (∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) := by
      rw [← hsplit_main, hmain_int, ← hpref_kappa]; ring
    rw [hk_rew]; ring
  rw [hdiff_eq]
  have hout_nn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) *
      ∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hpow_comb : t ^ (-(d : ℝ) / 2) * t ^ (-2 : ℝ) = t ^ (-(d : ℝ) / 2 - 2) := by
    rw [← Real.rpow_add ht0]; congr 1
  calc |((2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k)) +
          ((2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * t ^ (-(d : ℝ) / 2)) *
            (((∫ y in B_t, Real.exp (-t * C.dispersion (M_t.mulVec y))) -
              (∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) -
             (∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)))|
      ≤ |(2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d \ K_t, Real.exp (-t * C.dispersion k)| +
        |((2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * t ^ (-(d : ℝ) / 2)) *
          (((∫ y in B_t, Real.exp (-t * C.dispersion (M_t.mulVec y))) -
            (∫ y in B_t, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2))) -
           (∫ y in B_tᶜ, (1 + t⁻¹ * Q_y y) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2)))| :=
        abs_add_le _ _
    _ ≤ K_out * t ^ (-(d : ℝ) / 2 - 2) +
        ((2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * t ^ (-(d : ℝ) / 2)) *
          (I_in * t ^ (-2 : ℝ) + K_tail * I_tail * t ^ (-2 : ℝ)) := by
        rw [abs_of_nonneg hout_nn, abs_mul,
          abs_of_pos (mul_pos hpref_pos (Real.rpow_pos_of_pos ht0 _))]
        refine add_le_add houter_bound (mul_le_mul_of_nonneg_left ?_
          (mul_pos hpref_pos (Real.rpow_pos_of_pos ht0 _)).le)
        exact (abs_sub _ _).trans (add_le_add hinner_err htail_err)
    _ = (K_out + (2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * (I_in + K_tail * I_tail)) *
          t ^ (-(d : ℝ) / 2 - 2) := by
        rw [← hpow_comb]; ring
    _ ≤ C₁ * t ^ (-(d : ℝ) / 2 - 2) := by
        have htpow_pos : 0 ≤ t ^ (-(d : ℝ) / 2 - 2) := Real.rpow_nonneg ht0.le _
        have : K_out + (2 * Real.pi) ^ (-(d : ℝ)) * |A.det| * (I_in + K_tail * I_tail) ≤ C₁ := by
          simp only [C₁]; linarith
        exact mul_le_mul_of_nonneg_right this htpow_pos

/-! ## 4. Part 2: Tonelli Series & Antiderivative for Ideal Magnon Density and Free Energy -/

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ}
    (hF_int : ∀ n : ℕ, Integrable (F n) μ)
    (hF_sum : Summable fun n : ℕ => ∫ a, ‖F n a‖ ∂μ) :
    Integrable (fun a => ∑' n : ℕ, F n a) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (hF_int n).aestronglyMeasurable), ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ a, ‖∑' n : ℕ, F n a‖ₑ ∂μ ≤ ∑' n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ := by
    calc ∫⁻ a, ‖∑' n : ℕ, F n a‖ₑ ∂μ
        ≤ ∫⁻ a, ∑' n : ℕ, ‖F n a‖ₑ ∂μ := lintegral_mono fun a => enorm_tsum_le_tsum_enorm
      _ = ∑' n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ :=
          lintegral_tsum (fun n => (hF_int n).aestronglyMeasurable.enorm)
  have hconv : ∀ n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F n a‖ ∂μ) := fun n =>
    (ofReal_integral_norm_eq_lintegral_enorm (hF_int n)).symm
  refine lt_of_le_of_lt hle ?_
  simp_rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top

private lemma heatKernelOrigin_summable {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := heatKernelOrigin_asymptotics C
  have hM_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → C.heatKernelOrigin t ≤ M * t ^ (-(d : ℝ) / 2) := by
    let M₁ : ℝ := C.kappa * (1 + C.quarticConst) + C₁
    have hM₁_pos : 0 < M₁ := by
      have := C.kappa_pos; have := C.quarticConst_pos; positivity
    refine ⟨max M₁ 1, by positivity, fun t ht => ?_⟩
    by_cases ht1 : 1 ≤ t
    · have h := (abs_le.mp (hC₁ t ht1)).2
      have ht_inv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      have hpow_le : t ^ (-(d : ℝ) / 2 - 2) ≤ t ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have hmain : C.kappa * t ^ (-(d : ℝ) / 2) * (1 + C.quarticConst * t⁻¹) ≤
          C.kappa * (1 + C.quarticConst) * t ^ (-(d : ℝ) / 2) := by
        have h1 : 1 + C.quarticConst * t⁻¹ ≤ 1 + C.quarticConst := by nlinarith [C.quarticConst_pos]
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg C.kappa_pos.le (Real.rpow_nonneg ht.le (-(d : ℝ) / 2)))
        linarith only [h2]
      have h2 : C.heatKernelOrigin t ≤ M₁ * t ^ (-(d : ℝ) / 2) := by
        have h3 := mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le
        dsimp only [M₁]; linarith only [h, hmain, h3]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _))
    · have ht_lt : t < 1 := lt_of_not_ge ht1
      have h1 : 1 ≤ t ^ (-(d : ℝ) / 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht_lt.le
          (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
      have hb := (heatKernelOrigin_bounds_basic C t ht.le).2
      calc C.heatKernelOrigin t ≤ 1 := hb
        _ ≤ 1 * t ^ (-(d : ℝ) / 2) := by linarith
        _ ≤ max M₁ 1 * t ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
  obtain ⟨M, hM_pos, hM⟩ := hM_bound
  have hp : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(d : ℝ) / 2))) := by
    have hgt : 1 < (d : ℝ) / 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr C.hd
      linarith
    have hsum := Real.summable_nat_rpow_inv.mpr hgt
    have hshift := (summable_nat_add_iff 1).mpr hsum
    refine hshift.congr fun n => ?_
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
  refine Summable.of_nonneg_of_le
    (fun n => (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le)
    (fun n => ?_)
    (hp.mul_left (M * β ^ (-(d : ℝ) / 2)))
  have h1 := hM (((n + 1 : ℕ) : ℝ) * β) (by positivity)
  rw [Real.mul_rpow (Nat.cast_nonneg _) hβ.le] at h1
  linarith

private lemma ideal_magnon_tonelli_and_antideriv {d : ℕ} (C : FiniteRangeCoupling d)
    (β h : ℝ) (hβ : 0 < β) (hh : 0 ≤ h) :
    let z := Real.exp (-β * h)
    Integrable (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹)
      (volume.restrict (brillouinZone d)) ∧
    HasSum (fun n : ℕ => z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (C.idealMagnonDensity β h) ∧
    Integrable (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h))))
      (volume.restrict (brillouinZone d)) ∧
    HasSum (fun n : ℕ =>
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) ∧
    Integrable (fun u => C.idealMagnonDensity β u) (volume.restrict (Set.Ioi h)) ∧
    ∫ u in Set.Ioi h, C.idealMagnonDensity β u =
      C.e₀ - C.spin * h - C.idealFreeEnergy β h := by
  intro z
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_le1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hbz_compact : IsCompact (brillouinZone d) := isCompact_univ_pi fun _ => isCompact_Icc
  have hbz_meas : MeasurableSet (brillouinZone d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hp_summable : Summable (fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) :=
    heatKernelOrigin_summable C hβ
  have hdisp_cont : Continuous C.dispersion := by unfold FiniteRangeCoupling.dispersion; fun_prop
  have hdisp_pos_ae : ∀ᵐ k ∂(volume.restrict (brillouinZone d)), 0 < C.dispersion k := by
    have : Nonempty (Fin d) := ⟨⟨0, by have := C.hd; omega⟩⟩
    have h0_null : volume ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ)) = 0 := measure_singleton 0
    have h0_res : (volume.restrict (brillouinZone d)) ({(0 : Fin d → ℝ)} : Set (Fin d → ℝ)) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left h0_null
    have hne : ∀ᵐ k ∂(volume.restrict (brillouinZone d)), k ≠ 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun k hk => ?_) h0_res
      simpa using hk
    filter_upwards [ae_restrict_mem hbz_meas, hne] with k hkbz hk0
    exact lt_of_le_of_ne (C.dispersion_nonneg k) (fun h0 => hk0 ((C.dispersion_eq_zero_iff hkbz).mp h0.symm))
  -- 1 & 2: `n^{sw}` integrability and `HasSum`
  have hterm1 : ∀ n : ℕ,
      z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ k in brillouinZone d, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) := fun n => by
    unfold FiniteRangeCoupling.heatKernelOrigin
    rw [← mul_assoc, mul_comm (z ^ (n + 1)), mul_assoc, ← integral_const_mul]
    congr 2; funext k
    rw [show z ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * β * h)) by
      simp only [z, ← Real.exp_nat_mul]; congr 1; ring]
    rw [← Real.exp_add]; congr 1; ring
  have hnorm1_summable : Summable (fun n : ℕ =>
      ∫ k in brillouinZone d, ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))‖) := by
    have hnorm_eq : ∀ n : ℕ,
        ∫ k in brillouinZone d, ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))‖ =
        (2 * Real.pi) ^ (d : ℝ) * (z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun n => by
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hterm1 n, ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    simp_rw [hnorm_eq]
    refine (Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg hz_pos.le _) (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le)
      (fun n => mul_le_of_le_one_left (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le
        (pow_le_one₀ hz_pos.le hz_le1)) hp_summable).mul_left _
  have hint1_n : ∀ n : ℕ, Integrable (fun k => Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))))
      (volume.restrict (brillouinZone d)) := fun n =>
    (by fun_prop : Continuous fun k => Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))).continuousOn.integrableOn_compact hbz_compact
  have hae1 : (fun k => ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))) =ᵐ[volume.restrict (brillouinZone d)]
      fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹ := by
    filter_upwards [hdisp_pos_ae] with k hdk
    set r : ℝ := Real.exp (-(β * (C.dispersion k + h)))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hpow : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) = r * r ^ n := fun n => by
      simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    simp_rw [hpow]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    have hinv : Real.exp (β * (C.dispersion k + h)) = r⁻¹ := by simp [r, Real.exp_neg]
    rw [hinv]
    have h1r : 1 - r ≠ 0 := by linarith
    field_simp [hr_pos.ne', h1r]
  have hint_nsw : Integrable (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹)
      (volume.restrict (brillouinZone d)) :=
    (integrable_tsum_of_summable_integral_norm hint1_n hnorm1_summable).congr hae1
  have hsum_nsw : HasSum (fun n : ℕ => z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (C.idealMagnonDensity β h) := by
    unfold FiniteRangeCoupling.idealMagnonDensity
    simp_rw [hterm1]
    apply HasSum.mul_left
    have hs := hasSum_integral_of_summable_integral_norm hint1_n hnorm1_summable
    rwa [integral_congr_ae hae1] at hs
  -- 3 & 4: `f^{sw}` integrability and `HasSum`
  have hterm2 : ∀ n : ℕ,
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ k in brillouinZone d,
          Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ) := fun n => by
    unfold FiniteRangeCoupling.heatKernelOrigin
    rw [← mul_assoc, mul_comm (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)), mul_assoc, ← integral_const_mul]
    congr 2; funext k
    rw [show z ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * β * h)) by
      simp only [z, ← Real.exp_nat_mul]; congr 1; ring]
    rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  have hnorm2_summable : Summable (fun n : ℕ =>
      ∫ k in brillouinZone d, ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)‖) := by
    have hnorm_eq : ∀ n : ℕ,
        ∫ k in brillouinZone d, ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)‖ =
        (2 * Real.pi) ^ (d : ℝ) *
          ((z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun n => by
      simp_rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))]
      rw [hterm2 n, ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    simp_rw [hnorm_eq]
    refine (Summable.of_nonneg_of_le
      (fun n => mul_nonneg (div_nonneg (pow_nonneg hz_pos.le _) (Nat.cast_nonneg _))
        (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le)
      (fun n => by
        have h1 : z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr ((pow_le_one₀ hz_pos.le hz_le1).trans (by norm_cast; omega))
        exact mul_le_of_le_one_left (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le h1)
      hp_summable).mul_left _
  have hint2_n : ∀ n : ℕ, Integrable (fun k =>
      Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ))
      (volume.restrict (brillouinZone d)) := fun n =>
    (by fun_prop : Continuous fun k =>
      Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)).continuousOn.integrableOn_compact hbz_compact
  have hae2 : (fun k => ∑' n : ℕ,
      Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)) =ᵐ[volume.restrict (brillouinZone d)]
      fun k => -Real.log (1 - Real.exp (-β * (C.dispersion k + h))) := by
    filter_upwards [hdisp_pos_ae] with k hdk
    set r : ℝ := Real.exp (-β * (C.dispersion k + h))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rw [abs_of_pos hr_pos]; exact hr_lt1)
    have heq : (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) := by
      funext n; push_cast; congr 1
      simp only [r, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq, hlog.tsum_eq]
  have hint_log : Integrable (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h))))
      (volume.restrict (brillouinZone d)) := by
    have hneg : Integrable (fun k => -Real.log (1 - Real.exp (-β * (C.dispersion k + h))))
        (volume.restrict (brillouinZone d)) :=
      (integrable_tsum_of_summable_integral_norm hint2_n hnorm2_summable).congr hae2
    simpa using hneg.neg
  have hsum_fsw : HasSum (fun n : ℕ =>
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) := by
    have hlhs : β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h) =
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ k in brillouinZone d, -Real.log (1 - Real.exp (-β * (C.dispersion k + h))) := by
      unfold FiniteRangeCoupling.idealFreeEnergy
      rw [integral_neg]; field_simp [hβ.ne']; ring
    rw [hlhs]
    simp_rw [hterm2]
    apply HasSum.mul_left
    have hs := hasSum_integral_of_summable_integral_norm hint2_n hnorm2_summable
    rwa [integral_congr_ae hae2] at hs
  -- 5 & 6: Antiderivative `∫ u in Ioi h, n^{sw}(β, u) = e₀ - S h - f^{sw}(β, h)`
  -- Use Tonelli on `Set.Ioi h` for the nonnegative series `n ↦ exp(-(n+1) β u) * p_{(n+1)β}(0)`!
  have hIoi_term : ∀ n : ℕ,
      IntegrableOn (fun u : ℝ => Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
        (Set.Ioi h) ∧
      ∫ u in Set.Ioi h, Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
        β⁻¹ * ((z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
    intro n
    set c : ℝ := ((n + 1 : ℕ) : ℝ) * β
    have hc : 0 < c := by positivity
    have hexp_eq : (fun u : ℝ => Real.exp (-β * u) ^ (n + 1)) = fun u => Real.exp (-c * u) := by
      funext u; rw [← Real.exp_nat_mul]; congr 1; simp only [c]; ring
    have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi h) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) h
    have hval_exp : ∫ u in Set.Ioi h, Real.exp (-c * u) = Real.exp (-c * h) / c := by
      have hderiv : ∀ u ∈ Set.Ici h,
          HasDerivAt (fun x : ℝ => -Real.exp (-c * x) / c) (Real.exp (-c * u)) u := fun u _ => by
        have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) u := by
          simpa using (hasDerivAt_id u).const_mul (-c)
        have h2 := (h1.exp.neg).div_const c
        exact h2.congr_deriv (by field_simp [hc.ne'])
      have htend : Tendsto (fun x : ℝ => -Real.exp (-c * x) / c) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => -c * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        have h2 := ((Real.tendsto_exp_atBot.comp h1).neg).div_const c
        simpa [Function.comp_def] using h2
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp htend
      linarith [show 0 - -Real.exp (-c * h) / c = Real.exp (-c * h) / c by ring]
    have hfun_eq : (fun u : ℝ => Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin c) =
        fun u => Real.exp (-c * u) * C.heatKernelOrigin c := by
      funext u; rw [congr_fun hexp_eq u]
    refine ⟨by rw [hfun_eq]; exact hint_exp.mul_const _, ?_⟩
    rw [integral_mul_const, hexp_eq, hval_exp]
    have hzh : Real.exp (-c * h) = z ^ (n + 1) := by
      simp only [z, c, ← Real.exp_nat_mul]; congr 1; ring
    rw [hzh]
    dsimp only [c]; field_simp [hβ.ne']
  have hnorm_Ioi_summable : Summable (fun n : ℕ =>
      ∫ u in Set.Ioi h, ‖Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)‖) := by
    have heq : ∀ n : ℕ,
        ∫ u in Set.Ioi h, ‖Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)‖ =
        β⁻¹ * ((z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun n => by
      have hrew : (fun u : ℝ => ‖Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)‖) =
          fun u => Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) :=
        funext fun u => Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
          (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le)
      rw [hrew]
      exact (hIoi_term n).2
    simp_rw [heq]
    exact hsum_fsw.summable.mul_left β⁻¹
  have hae_Ioi : (fun u : ℝ => ∑' n : ℕ,
      Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) =ᵐ[volume.restrict (Set.Ioi h)]
      fun u => C.idealMagnonDensity β u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_trans hh (Set.mem_Ioi.mp hu).le
    -- Apply `hsum_nsw` logic at `u`!
    have hterm_u : ∀ n : ℕ,
        Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ k in brillouinZone d, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + u))) := fun n => by
      unfold FiniteRangeCoupling.heatKernelOrigin
      rw [← mul_assoc, mul_comm (Real.exp (-β * u) ^ (n + 1)), mul_assoc, ← integral_const_mul]
      congr 2; funext k
      rw [show Real.exp (-β * u) ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * β * u)) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      rw [← Real.exp_add]; congr 1; ring
    have hzu_le1 : Real.exp (-β * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hnorm_u : Summable (fun n : ℕ =>
        ∫ k in brillouinZone d, ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + u)))‖) := by
      have hne : ∀ n : ℕ,
          ∫ k in brillouinZone d, ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + u)))‖ =
          (2 * Real.pi) ^ (d : ℝ) * (Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun n => by
        simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hterm_u n, ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
      simp_rw [hne]
      refine (Summable.of_nonneg_of_le
        (fun n => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le)
        (fun n => mul_le_of_le_one_left (heatKernelOrigin_bounds_basic C _ (by positivity)).1.le
          (pow_le_one₀ (Real.exp_pos _).le hzu_le1)) hp_summable).mul_left _
    have hs_u : HasSum (fun n : ℕ => Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
        (C.idealMagnonDensity β u) := by
      unfold FiniteRangeCoupling.idealMagnonDensity
      simp_rw [hterm_u]
      apply HasSum.mul_left
      have hs := hasSum_integral_of_summable_integral_norm
        (fun n => (by fun_prop : Continuous fun k =>
          Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + u)))).continuousOn.integrableOn_compact hbz_compact)
        hnorm_u
      have hae_u : (fun k => ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + u)))) =ᵐ[volume.restrict (brillouinZone d)]
          fun k => (Real.exp (β * (C.dispersion k + u)) - 1)⁻¹ := by
        filter_upwards [hdisp_pos_ae] with k hdk
        set r : ℝ := Real.exp (-(β * (C.dispersion k + u)))
        have hr_pos : 0 < r := Real.exp_pos _
        have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        have hpow : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + u))) = r * r ^ n := fun n => by
          simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        simp_rw [hpow]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
        have hinv : Real.exp (β * (C.dispersion k + u)) = r⁻¹ := by simp [r, Real.exp_neg]
        rw [hinv]
        have h1r : 1 - r ≠ 0 := by linarith
        field_simp [hr_pos.ne', h1r]
      rwa [integral_congr_ae hae_u] at hs
    exact hs_u.tsum_eq
  have hint_Ioi : Integrable (fun u => C.idealMagnonDensity β u) (volume.restrict (Set.Ioi h)) :=
    (integrable_tsum_of_summable_integral_norm (fun n => (hIoi_term n).1) hnorm_Ioi_summable).congr hae_Ioi
  have hint_Ioi_val : ∫ u in Set.Ioi h, C.idealMagnonDensity β u =
      C.e₀ - C.spin * h - C.idealFreeEnergy β h := by
    have hs := hasSum_integral_of_summable_integral_norm (fun n => (hIoi_term n).1) hnorm_Ioi_summable
    rw [integral_congr_ae hae_Ioi] at hs
    have hs2 : HasSum (fun n : ℕ =>
        ∫ u in Set.Ioi h, Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
        (C.e₀ - C.spin * h - C.idealFreeEnergy β h) := by
      simp_rw [(hIoi_term _).2]
      have hm := hsum_fsw.mul_left β⁻¹
      have hcancel : β⁻¹ * (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) =
          C.e₀ - C.spin * h - C.idealFreeEnergy β h := by field_simp [hβ.ne']
      rwa [hcancel] at hm
    exact hs.unique hs2
  exact ⟨hint_nsw, hsum_nsw, hint_log, hsum_fsw, hint_Ioi, hint_Ioi_val⟩

/-! ## 5. Part 3: Uniform Two-Term Polylogarithm Expansions (eqs. (7.16)–(7.17)) -/

private lemma summable_polylog_of_one_lt {s z : ℝ} (hs : 1 < s) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) := by
  have hp : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ s)⁻¹) := by
    have hsum := Real.summable_nat_rpow_inv.mpr hs
    exact ((summable_nat_add_iff 1).mpr hsum).congr fun n => by push_cast; rfl
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg hz0 _) (by positivity))
    (fun n => ?_) hp
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz0 hz1)

private lemma ideal_magnon_polylog_expansions {d : ℕ} (C : FiniteRangeCoupling d) :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ β h : ℝ, 1 ≤ β → 0 ≤ h →
      let z := Real.exp (-β * h)
      |C.idealMagnonDensity β h -
        C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
          C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
        C₂ * z * β ^ (-((d : ℝ) + 4) / 2) ∧
      |C.idealFreeEnergy β h -
        (C.e₀ - C.spin * h -
          C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
        C₃ * z * β ^ (-((d : ℝ) + 6) / 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := heatKernelOrigin_asymptotics C
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr C.hd
  have hs_n : Summable (fun n : ℕ => (((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹)) := by
    have hsum := Real.summable_nat_rpow_inv.mpr (show 1 < ((d : ℝ) + 4) / 2 by linarith)
    exact ((summable_nat_add_iff 1).mpr hsum).congr fun n => by push_cast; rfl
  have hs_f : Summable (fun n : ℕ => (((n + 1 : ℝ) ^ (((d : ℝ) + 6) / 2))⁻¹)) := by
    have hsum := Real.summable_nat_rpow_inv.mpr (show 1 < ((d : ℝ) + 6) / 2 by linarith)
    exact ((summable_nat_add_iff 1).mpr hsum).congr fun n => by push_cast; rfl
  let Z_n : ℝ := ∑' n : ℕ, (((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹)
  let Z_f : ℝ := ∑' n : ℕ, (((n + 1 : ℝ) ^ (((d : ℝ) + 6) / 2))⁻¹)
  have hZn_pos : 0 < Z_n := by
    have h0 : (0 : ℝ) < ((((0 : ℕ) : ℝ) + 1) ^ (((d : ℝ) + 4) / 2))⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hs_n.le_tsum 0 (fun _ _ => by positivity))
  have hZf_pos : 0 < Z_f := by
    have h0 : (0 : ℝ) < ((((0 : ℕ) : ℝ) + 1) ^ (((d : ℝ) + 6) / 2))⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hs_f.le_tsum 0 (fun _ _ => by positivity))
  refine ⟨C₁ * Z_n, C₁ * Z_f, mul_pos hC₁_pos hZn_pos, mul_pos hC₁_pos hZf_pos,
    fun β h hβ hh => ?_⟩
  intro z
  have hβ0 : 0 < β := by linarith
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_le1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hton := ideal_magnon_tonelli_and_antideriv C β h hβ0 hh
  -- Termwise decomposition of `p_{(n+1)β}(0)`
  let main_p (n : ℕ) : ℝ :=
    C.kappa * ((((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2)) *
      (1 + C.quarticConst * ((((n + 1 : ℕ) : ℝ) * β)⁻¹))
  have herr_p : ∀ n : ℕ,
      |C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) - main_p n| ≤
      C₁ * (((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹ * β ^ (-((d : ℝ) + 4) / 2)) := fun n => by
    have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * β := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hb := hC₁ (((n + 1 : ℕ) : ℝ) * β) h1
    have hrew : ((((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2 - 2)) =
        ((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹ * β ^ (-((d : ℝ) + 4) / 2) := by
      have hexp : -(d : ℝ) / 2 - 2 = -((d : ℝ) + 4) / 2 := by ring
      rw [hexp, Real.mul_rpow (Nat.cast_nonneg _) hβ0.le,
        show -((d : ℝ) + 4) / 2 = -(((d : ℝ) + 4) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      congr 1
      · push_cast; rfl
    rw [hrew] at hb
    exact hb
  -- Part (a): `n^{sw}` expansion
  have hmain_n_sum : HasSum (fun n : ℕ => z ^ (n + 1) * main_p n)
      (C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
        C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))) := by
    have hp1 := (summable_polylog_of_one_lt (s := (d : ℝ) / 2) (by linarith) hz_pos.le hz_le1).hasSum
    have hp2 := (summable_polylog_of_one_lt (s := ((d : ℝ) + 2) / 2) (by linarith) hz_pos.le hz_le1).hasSum
    have hs1 := (hp1.mul_right (β ^ (-(d : ℝ) / 2))).mul_left C.kappa
    have hs2 := ((hp2.mul_left C.quarticConst).mul_right (β ^ (-((d : ℝ) + 2) / 2))).mul_left C.kappa
    have hadd := hs1.add hs2
    have hrhs : C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2)) +
        C.kappa * (C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2)) =
        C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
          C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2)) := by ring
    rw [← hrhs]
    refine hadd.congr_fun fun n => ?_
    simp only [main_p]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow1 : ((((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2)) =
        ((n + 1 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * β ^ (-(d : ℝ) / 2) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hβ0.le,
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      push_cast; rfl
    have hpow2 : (((n + 1 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * β ^ (-(d : ℝ) / 2)) * ((((n + 1 : ℕ) : ℝ) * β)⁻¹) =
        ((n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2))⁻¹ * β ^ (-((d : ℝ) + 2) / 2) := by
      rw [mul_inv, show (((d : ℝ) + 2) / 2) = (d : ℝ) / 2 + 1 by ring,
        Real.rpow_add hn_pos, Real.rpow_one, mul_inv,
        show -((d : ℝ) + 2) / 2 = -(d : ℝ) / 2 + (-1) by ring,
        Real.rpow_add hβ0, Real.rpow_neg_one]
      push_cast; ring
    rw [hpow1]
    symm
    calc C.kappa * (z ^ (n + 1) / (n + 1 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) +
          C.kappa * (C.quarticConst * (z ^ (n + 1) / (n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2)) *
            β ^ (-((d : ℝ) + 2) / 2))
        = z ^ (n + 1) * (C.kappa * (((n + 1 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * β ^ (-(d : ℝ) / 2)) +
            C.kappa * C.quarticConst * (((n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2))⁻¹ *
              β ^ (-((d : ℝ) + 2) / 2))) := by simp only [div_eq_mul_inv]; ring
      _ = z ^ (n + 1) * (C.kappa * (((n + 1 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * β ^ (-(d : ℝ) / 2)) *
            (1 + C.quarticConst * ((((n + 1 : ℕ) : ℝ) * β)⁻¹))) := by
          rw [← hpow2]; ring
  have hsub_n := hton.2.1.sub hmain_n_sum
  have hbound_n : |C.idealMagnonDensity β h -
      C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
        C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
      C₁ * Z_n * z * β ^ (-((d : ℝ) + 4) / 2) := by
    rw [← hsub_n.tsum_eq]
    have hdom_n : Summable (fun n : ℕ =>
        (C₁ * z * β ^ (-((d : ℝ) + 4) / 2)) * ((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹) :=
      hs_n.mul_left _
    have hpt_n : ∀ n : ℕ, ‖z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) -
        z ^ (n + 1) * main_p n‖ ≤
        (C₁ * z * β ^ (-((d : ℝ) + 4) / 2)) * ((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹ := fun n => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (pow_pos hz_pos _)]
      have hz_pow : z ^ (n + 1) ≤ z := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hz_pos.le (pow_le_one₀ hz_pos.le hz_le1)
      have h1 := mul_le_mul hz_pow (herr_p n) (abs_nonneg _) hz_pos.le
      linarith
    have hsumm_n : Summable (fun n : ℕ =>
        z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) - z ^ (n + 1) * main_p n) :=
      Summable.of_norm_bounded hdom_n hpt_n
    have hle := norm_tsum_le_tsum_norm hsumm_n.norm
    have hle2 := Summable.tsum_le_tsum hpt_n hsumm_n.norm hdom_n
    rw [Real.norm_eq_abs] at hle
    rw [tsum_mul_left] at hle2
    calc |∑' n : ℕ, (z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) -
            z ^ (n + 1) * main_p n)|
        ≤ C₁ * z * β ^ (-((d : ℝ) + 4) / 2) * Z_n := hle.trans hle2
      _ = C₁ * Z_n * z * β ^ (-((d : ℝ) + 4) / 2) := by ring
  -- Part (b): `f^{sw}` expansion
  have hmain_f_sum : HasSum (fun n : ℕ => β⁻¹ * ((z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * main_p n))
      (C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
        C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2))) := by
    have hp1 := (summable_polylog_of_one_lt (s := ((d : ℝ) + 2) / 2) (by linarith) hz_pos.le hz_le1).hasSum
    have hp2 := (summable_polylog_of_one_lt (s := ((d : ℝ) + 4) / 2) (by linarith) hz_pos.le hz_le1).hasSum
    have hs1 := (hp1.mul_right (β ^ (-((d : ℝ) + 2) / 2))).mul_left C.kappa
    have hs2 := ((hp2.mul_left C.quarticConst).mul_right (β ^ (-((d : ℝ) + 4) / 2))).mul_left C.kappa
    have hadd := hs1.add hs2
    have hrhs : C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2)) +
        C.kappa * (C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)) =
        C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
          C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)) := by ring
    rw [← hrhs]
    refine hadd.congr_fun fun n => ?_
    simp only [main_p]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow1 : β⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * ((((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2))) =
        ((n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2))⁻¹ * β ^ (-((d : ℝ) + 2) / 2) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hβ0.le,
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        show (((d : ℝ) + 2) / 2) = (d : ℝ) / 2 + 1 by ring,
        Real.rpow_add hn_pos, Real.rpow_one, mul_inv,
        show -((d : ℝ) + 2) / 2 = -((d : ℝ) / 2) + (-1) by ring,
        Real.rpow_add hβ0, Real.rpow_neg_one]
      push_cast; ring
    have hpow2 : (((n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2))⁻¹ * β ^ (-((d : ℝ) + 2) / 2)) *
          ((((n + 1 : ℕ) : ℝ) * β)⁻¹) =
        ((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹ * β ^ (-((d : ℝ) + 4) / 2) := by
      rw [mul_inv, show (((d : ℝ) + 4) / 2) = ((d : ℝ) + 2) / 2 + 1 by ring,
        Real.rpow_add hn_pos, Real.rpow_one, mul_inv,
        show -((d : ℝ) + 4) / 2 = -((d : ℝ) + 2) / 2 + (-1) by ring,
        Real.rpow_add hβ0, Real.rpow_neg_one]
      push_cast; ring
    symm
    calc C.kappa * (z ^ (n + 1) / (n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)) +
          C.kappa * (C.quarticConst * (z ^ (n + 1) / (n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2)) *
            β ^ (-((d : ℝ) + 4) / 2))
        = C.kappa * z ^ (n + 1) * (((n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2))⁻¹ * β ^ (-((d : ℝ) + 2) / 2)) +
          C.kappa * z ^ (n + 1) * C.quarticConst *
            (((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹ * β ^ (-((d : ℝ) + 4) / 2)) := by
          simp only [div_eq_mul_inv]; ring
      _ = C.kappa * z ^ (n + 1) * (((n + 1 : ℝ) ^ (((d : ℝ) + 2) / 2))⁻¹ * β ^ (-((d : ℝ) + 2) / 2)) *
            (1 + C.quarticConst * ((((n + 1 : ℕ) : ℝ) * β)⁻¹)) := by
          rw [← hpow2]; ring
      _ = β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
            (C.kappa * (((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2) *
              (1 + C.quarticConst * ((((n + 1 : ℕ) : ℝ) * β)⁻¹)))) := by
          rw [← hpow1]; simp only [div_eq_mul_inv]; ring
  have hf_sum : HasSum (fun n : ℕ =>
      β⁻¹ * ((z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)))
      (C.e₀ - C.spin * h - C.idealFreeEnergy β h) := by
    have hm := hton.2.2.2.1.mul_left β⁻¹
    have hcancel : β⁻¹ * (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) =
        C.e₀ - C.spin * h - C.idealFreeEnergy β h := by field_simp [hβ0.ne']
    rwa [hcancel] at hm
  have hsub_f := hf_sum.sub hmain_f_sum
  have hbound_f : |C.idealFreeEnergy β h -
      (C.e₀ - C.spin * h -
        C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
          C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
      C₁ * Z_f * z * β ^ (-((d : ℝ) + 6) / 2) := by
    have hrew : C.idealFreeEnergy β h -
        (C.e₀ - C.spin * h -
          C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2))) =
        -((C.e₀ - C.spin * h - C.idealFreeEnergy β h) -
          C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2))) := by ring
    rw [hrew, abs_neg, ← hsub_f.tsum_eq]
    have hdom_f : Summable (fun n : ℕ =>
        (C₁ * z * β ^ (-((d : ℝ) + 6) / 2)) * ((n + 1 : ℝ) ^ (((d : ℝ) + 6) / 2))⁻¹) :=
      hs_f.mul_left _
    have hpt_f : ∀ n : ℕ, ‖β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
        β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * main_p n)‖ ≤
        (C₁ * z * β ^ (-((d : ℝ) + 6) / 2)) * ((n + 1 : ℝ) ^ (((d : ℝ) + 6) / 2))⁻¹ := fun n => by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfac : β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
          β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * main_p n) =
          (β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) *
            (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) - main_p n) := by ring
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (by positivity)]
      have hz_pow : z ^ (n + 1) ≤ z := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hz_pos.le (pow_le_one₀ hz_pos.le hz_le1)
      have h1 := mul_le_mul_of_nonneg_left (herr_p n) (by positivity : 0 ≤ β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      have h2 : β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤ β⁻¹ * (z / ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz_pow (by positivity)) (by positivity)
      have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hpow_n : (((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹) =
          ((n + 1 : ℝ) ^ (((d : ℝ) + 6) / 2))⁻¹ := by
        rw [show (((d : ℝ) + 6) / 2) = ((d : ℝ) + 4) / 2 + 1 by ring,
          Real.rpow_add hn_pos, Real.rpow_one, mul_inv]
        push_cast; ring
      have hpow_b : β⁻¹ * β ^ (-((d : ℝ) + 4) / 2) = β ^ (-((d : ℝ) + 6) / 2) := by
        rw [show -((d : ℝ) + 6) / 2 = -((d : ℝ) + 4) / 2 + (-1) by ring,
          Real.rpow_add hβ0, Real.rpow_neg_one]; ring
      calc β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * |C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) - main_p n|
          ≤ β⁻¹ * (z / ((n + 1 : ℕ) : ℝ)) *
              (C₁ * (((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹ * β ^ (-((d : ℝ) + 4) / 2))) := h3
        _ = C₁ * z * (β⁻¹ * β ^ (-((d : ℝ) + 4) / 2)) *
              (((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℝ) ^ (((d : ℝ) + 4) / 2))⁻¹) := by
            simp only [div_eq_mul_inv]; ring
        _ = (C₁ * z * β ^ (-((d : ℝ) + 6) / 2)) * ((n + 1 : ℝ) ^ (((d : ℝ) + 6) / 2))⁻¹ := by
            rw [hpow_b, hpow_n]
    have hsumm_f : Summable (fun n : ℕ =>
        β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
        β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * main_p n)) :=
      Summable.of_norm_bounded hdom_f hpt_f
    have hle := norm_tsum_le_tsum_norm hsumm_f.norm
    have hle2 := Summable.tsum_le_tsum hpt_f hsumm_f.norm hdom_f
    rw [Real.norm_eq_abs] at hle
    rw [tsum_mul_left] at hle2
    calc |∑' n : ℕ, (β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
            C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
            β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * main_p n))|
        ≤ C₁ * z * β ^ (-((d : ℝ) + 6) / 2) * Z_f := hle.trans hle2
      _ = C₁ * Z_f * z * β ^ (-((d : ℝ) + 6) / 2) := by ring
  exact ⟨hbound_n, hbound_f⟩

/-! ## 6. Parts 4 & 5: 3D and 4D Goldstone Polylogarithm Asymptotics -/

private lemma polylog_half_exp_neg_asymptotics :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      |polylog (1 / 2) (Real.exp (-u)) - Real.sqrt (Real.pi / u)| ≤ C₄ := by
  refine ⟨3, by norm_num, fun u hu => ?_⟩
  have hu0 : 0 < u := hu.1
  let f : ℝ → ℝ := fun x => x ^ (-(1 / 2 : ℝ)) * Real.exp (-u * x)
  have hf_nn : ∀ x > 0, 0 ≤ f x := fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
  have hf_anti : AntitoneOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1 : y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
    have h2 : Real.exp (-u * y) ≤ Real.exp (-u * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
  -- Evaluate `∫_0^∞ f(x) dx = √(π / u)` via `x = t^2` and `integral_gaussian_Ioi`
  have hint_f_full : IntegrableOn f (Set.Ioi 0) := by
    have h01 : IntegrableOn f (Set.Ioc 0 1) := by
      have hdom : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
        simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
          intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
      refine hdom.mono' (by
        have hm : Measurable f := (measurable_id.pow_const _).mul (by fun_prop)
        exact hm.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun x hx => ?_))
      rw [Real.norm_of_nonneg (hf_nn x hx.1)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
    have h1inf : IntegrableOn f (Set.Ioi 1) := by
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-u * x)) (Set.Ioi 1) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -u) (by linarith) 1
      refine hdom.mono' (by
        have hm : Measurable f := (measurable_id.pow_const _).mul (by fun_prop)
        exact hm.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun x hx => ?_))
      have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_of_nonneg (hf_nn x (by linarith))]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    exact h01.union h1inf
  have hint_f_eq : ∫ y in Set.Ioi (0 : ℝ), f y = Real.sqrt (Real.pi / u) := by
    have hchg := integral_comp_rpow_Ioi_of_pos (g := f) (p := 2) (by norm_num)
    rw [← hchg]
    have hsimp : ∫ x in Set.Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • f (x ^ (2 : ℝ)) =
        2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      simp only [f, smul_eq_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_mul hx0.le,
        show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hx0.ne']
    rw [hsimp, integral_gaussian_Ioi u]
    ring
  -- Split `∫_0^∞ f = ∫_0^1 f + ∫_1^∞ f` and bound `∫_0^1 f ≤ 2`
  have hsplit01 : ∫ y in Set.Ioi (0 : ℝ), f y =
      (∫ y in Set.Ioc (0 : ℝ) 1, f y) + (∫ y in Set.Ioi (1 : ℝ), f y) := by
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_f_full.mono_set (Set.Ioc_subset_Ioi_self))
      (hint_f_full.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have h01_le : ∫ y in Set.Ioc (0 : ℝ) 1, f y ≤ 2 := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
        intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
    have hle := setIntegral_mono_on (hint_f_full.mono_set Set.Ioc_subset_Ioi_self) hdom
      measurableSet_Ioc (fun x hx => mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hx.1])))
    have heval : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
    linarith
  have h01_nn : 0 ≤ ∫ y in Set.Ioc (0 : ℝ) 1, f y :=
    setIntegral_nonneg measurableSet_Ioc fun x hx => hf_nn x hx.1
  -- Integral comparison on `[1, ∞)` against `polylog (1/2) (exp(-u)) = ∑' n, f (n + 1)`
  have hf_term : ∀ n : ℕ, Real.exp (-u) ^ (n + 1) / ((n + 1 : ℝ) ^ (1 / 2 : ℝ)) = f ((n + 1 : ℕ) : ℝ) := fun n => by
    simp only [f, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1),
      ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hf_summable : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℝ)) := by
    have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-u)).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun n => hf_nn _ (by positivity)) (fun n => ?_) (hgeo.mul_left (Real.exp (-u)))
    rw [← hf_term n, pow_succ']
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    have : Real.exp (-u) * Real.exp (-u) ^ n / ((n + 1 : ℝ) ^ (1 / 2 : ℝ)) ≤
        Real.exp (-u) * Real.exp (-u) ^ n :=
      div_le_self (by positivity) h1
    simpa [pow_succ'] using this
  have hpoly_eq : polylog (1 / 2) (Real.exp (-u)) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℝ) := by
    unfold polylog; congr 1; funext n; exact hf_term n
  -- Partial sum bounds: `∑_{k=0}^{N-1} f(k+2) ≤ ∫_1^{N+1} f ≤ ∑_{k=0}^{N-1} f(k+1)`
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f ((k + 2 : ℕ) : ℝ)) ≤ ∫ y in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f y ∧
      ∫ y in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f y ≤ ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      have hNN : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
      have hunion : Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ) ∪
          Set.Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) = Set.Ioc (1 : ℝ) ((N + 2 : ℕ) : ℝ) :=
        Set.Ioc_union_Ioc_eq_Ioc h1N hNN
      have hsplitN : ∫ y in Set.Ioc (1 : ℝ) ((N + 2 : ℕ) : ℝ), f y =
          (∫ y in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f y) +
          (∫ y in Set.Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ), f y) := by
        rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_f_full.mono_set fun x hx => lt_of_lt_of_le zero_lt_one hx.1.le)
          (hint_f_full.mono_set fun x hx => lt_of_lt_of_le (by positivity) hx.1.le)]
      have hvol1 : (volume (Set.Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ))).toReal = 1 := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        push_cast; ring
      have hint_step : IntegrableOn f (Set.Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ)) :=
        hint_f_full.mono_set fun x hx => lt_of_lt_of_le (by positivity) hx.1.le
      have hlow_step : f ((N + 2 : ℕ) : ℝ) ≤ ∫ y in Set.Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ), f y := by
        have h := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          hint_step measurableSet_Ioc (fun y hy => hf_anti (lt_of_lt_of_le (by positivity) hy.1.le)
            (Set.mem_Ioi.mpr (by positivity)) hy.2)
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol1, one_mul] at h
        exact h
      have hhigh_step : ∫ y in Set.Ioc ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ), f y ≤ f ((N + 1 : ℕ) : ℝ) := by
        have h := setIntegral_mono_on hint_step
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc (fun y hy => hf_anti (Set.mem_Ioi.mpr (by positivity))
            (lt_of_lt_of_le (by positivity) hy.1.le) hy.1.le)
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol1, one_mul] at h
        exact h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsplitN]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  -- Pass `N → ∞`
  have htend_int : Tendsto (fun N : ℕ => ∫ y in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f y)
      atTop (nhds (∫ y in Set.Ioi (1 : ℝ), f y)) := by
    have hcont := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) (f := f)
      (b := fun N : ℕ => ((N + 1 : ℕ) : ℝ))
      (hint_f_full.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine hcont.congr fun N => ?_
    exact intervalIntegral.integral_of_le (by exact_mod_cast Nat.succ_pos N)
  have htend_upper : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℝ))
      atTop (nhds (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ))) := hf_summable.hasSum.tendsto_sum_nat
  have hf_shift : Summable (fun k : ℕ => f ((k + 2 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hf_summable
  have htend_lower : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f ((k + 2 : ℕ) : ℝ))
      atTop (nhds ((∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) - f 1)) := by
    have hts := hf_summable.tsum_eq_zero_add
    have heq : ∑' k : ℕ, f ((k + 2 : ℕ) : ℝ) = (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) - f 1 := by
      have h1 : (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) = f 1 + ∑' k : ℕ, f ((k + 2 : ℕ) : ℝ) := by
        have hts' : (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) = f ((0 + 1 : ℕ) : ℝ) + ∑' k : ℕ, f (((k + 1) + 1 : ℕ) : ℝ) :=
          hts
        rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num] at hts'
        exact hts'
      linarith
    rw [← heq]
    exact hf_shift.hasSum.tendsto_sum_nat
  have hcomp_low : (∑' n : ℕ, f ((n + 1 : ℕ) : ℝ)) - f 1 ≤ ∫ y in Set.Ioi (1 : ℝ), f y :=
    le_of_tendsto_of_tendsto htend_lower htend_int (Filter.Eventually.of_forall fun N => (hpart N).1)
  have hcomp_high : ∫ y in Set.Ioi (1 : ℝ), f y ≤ ∑' n : ℕ, f ((n + 1 : ℕ) : ℝ) :=
    le_of_tendsto_of_tendsto htend_int htend_upper (Filter.Eventually.of_forall fun N => (hpart N).2)
  have hf1_le : f 1 ≤ 1 := by
    simp only [f, Real.one_rpow, one_mul, mul_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hf1_nn : 0 ≤ f 1 := hf_nn 1 zero_lt_one
  rw [hpoly_eq, ← hint_f_eq, hsplit01]
  rw [abs_le]
  constructor <;> linarith

private lemma polylog_one_eq_neg_log {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    polylog 1 z = -Real.log (1 - z) := by
  have habs : |z| < 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  unfold polylog
  have heq : (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ (1 : ℝ))) =
      fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1) := by
    funext n; rw [Real.rpow_one]
  rw [heq, hs.tsum_eq]

/-! ## 7. Main Theorem `t04_gaussian_dispersion_and_ideal_magnon_asymptotics` -/

theorem t04_gaussian_dispersion_and_ideal_magnon_asymptotics :
    (∀ (d : ℕ) (C : FiniteRangeCoupling d),
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 1 ≤ t →
        |C.heatKernelOrigin t -
          C.kappa * t ^ (-(d : ℝ) / 2) * (1 + C.quarticConst * t⁻¹)| ≤
          C₁ * t ^ (-(d : ℝ) / 2 - 2)) ∧
      (∀ β h : ℝ, 0 < β → 0 ≤ h →
        let z := Real.exp (-β * h)
        Integrable (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹)
          (volume.restrict (brillouinZone d)) ∧
        HasSum (fun n : ℕ => z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
          (C.idealMagnonDensity β h) ∧
        Integrable (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h))))
          (volume.restrict (brillouinZone d)) ∧
        HasSum (fun n : ℕ =>
            (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
          (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) ∧
        Integrable (fun u => C.idealMagnonDensity β u) (volume.restrict (Set.Ioi h)) ∧
        ∫ u in Set.Ioi h, C.idealMagnonDensity β u =
          C.e₀ - C.spin * h - C.idealFreeEnergy β h) ∧
      (∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ β h : ℝ, 1 ≤ β → 0 ≤ h →
        let z := Real.exp (-β * h)
        |C.idealMagnonDensity β h -
          C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
          C₂ * z * β ^ (-((d : ℝ) + 4) / 2) ∧
        |C.idealFreeEnergy β h -
          (C.e₀ - C.spin * h -
            C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
          C₃ * z * β ^ (-((d : ℝ) + 6) / 2))) ∧
    (∃ C₄ : ℝ, 0 < C₄ ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      |polylog (1 / 2) (Real.exp (-u)) - Real.sqrt (Real.pi / u)| ≤ C₄) ∧
    (∀ z ∈ Set.Ico (0 : ℝ) 1, polylog 1 z = -Real.log (1 - z)) :=
  ⟨fun _ C => ⟨heatKernelOrigin_asymptotics C,
      fun β h hβ hh => ideal_magnon_tonelli_and_antideriv C β h hβ hh,
      ideal_magnon_polylog_expansions C⟩,
   polylog_half_exp_neg_asymptotics,
   fun _ hz => polylog_one_eq_neg_log hz⟩

end HeisenbergFerromagnet
