-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

private lemma nn3D_one_spin : (nn3D 1 (by decide)).spin = 1 / 2 := by
  simp [nn3D, FiniteRangeCoupling.spin]

private lemma nn3D_one_range : (nn3D 1 (by decide)).range = 1 := by
  decide

/-! ## 1. Witness for `DampedCapacityInputs` and `FiniteExposureData` -/

private noncomputable def dampedCapacityWitness :
    DampedCapacityInputs 3 (nn3D 1 (by decide)) where
  Ω := Unit
  instMeas := inferInstance
  β₀ := 2
  hβ₀_pos := by norm_num
  κ_B := 1
  hκ_B_pos := le_rfl
  ν := fun _ _ _ _ => Measure.dirac ()
  hν_prob := fun _ _ _ _ => inferInstance
  goodSet := fun _ _ _ => Set.univ
  hgood_meas := fun _ _ _ => MeasurableSet.univ
  qVal := fun _ _ _ _ _ => 0
  hq_meas := fun _ _ _ _ => measurable_const
  hq_bounds := fun _ _ _ _ _ hz _ => ⟨le_rfl, hz⟩
  rVal := fun _ _ _ _ => 0
  hr_eq := fun _ _ _ _ => by simp
  dVal := fun _ _ _ _ => 0
  hd_eq := fun _ _ _ _ => by simp
  vVal := fun _ _ => 0
  hv_bounds := ⟨1, zero_lt_one, fun β hβ z hz =>
    ⟨le_rfl, mul_nonneg (mul_nonneg zero_le_one hz.1) (Real.rpow_nonneg (by linarith) _)⟩⟩
  scalarPair := fun _ _ _ _ _ => 0
  XBound := fun _ _ _ _ _ => 0
  epsBound := fun _ _ _ _ _ => 0
  hscalar_meas := fun _ _ _ _ => measurable_const
  hX_nonneg := fun _ _ _ _ _ => le_rfl
  hX_meas := fun _ _ _ _ => measurable_const
  heps_nonneg := fun _ _ _ _ _ => le_rfl
  heps_meas := fun _ _ _ _ => measurable_const
  hcap_good := fun _ _ _ _ _ _ _ _ _ => by simp
  hgood_prob := ⟨1, zero_lt_one, fun β hβ _ _ _ _ _ => by
    simp only [Set.compl_univ, measure_empty, ENNReal.toReal_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)⟩
  hscalar_est := ⟨1, zero_lt_one, fun β hβ _ _ z hz _ => by
    refine ⟨by simp, ?_⟩
    simp only [abs_zero, integral_zero]
    exact mul_nonneg (mul_nonneg zero_le_one hz.1) (Real.rpow_nonneg (by linarith) _)⟩
  hdual_est := ⟨1, 1, zero_lt_one, zero_lt_one, fun β hβ _ _ z hz _ => by
    refine ⟨by simp, integrable_const (0 : ℝ), ?_, ?_⟩
    · simp only [sq, mul_zero, integral_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (mul_self_nonneg z)) (Real.rpow_nonneg (by linarith) _)
    · simp only [integral_zero]
      exact mul_nonneg (mul_nonneg zero_le_one hz.1) (Real.rpow_nonneg (by linarith) _)⟩

private noncomputable def finiteExposureWitness :
    FiniteExposureData (Fin 2) 0 Unit where
  z := 1 / 2
  hz_pos := by norm_num
  hz_lt := by norm_num
  A_exp := fun _ => ∅
  hA_no_i := fun _ => Finset.notMem_empty 0
  baseWeight := fun _ => 1
  hweight_nonneg := fun _ => zero_le_one
  U := fun _ => 0
  hU_sub := fun _ => ⟨fun _ _ => le_rfl, fun _ => by simp, fun _ => by simp⟩
  W_up := 1
  W_down := 0
  hW_pos := zero_lt_one
  hW_up_eq := by
    have hsum : ∑ F : Finset {x : Fin 2 // x ≠ 0}, bernoulliPinProb (1 / 2 : ℝ) F = 1 := by
      have hcard : Fintype.card {x : Fin 2 // x ≠ 0} = 1 := by decide
      have heq : (Finset.univ : Finset (Finset {x : Fin 2 // x ≠ 0})) =
          {∅, {⟨1, by decide⟩}} := by decide
      rw [heq, Finset.sum_pair (by decide)]
      simp [bernoulliPinProb, hcard]
    simp [Finset.disjoint_empty_left, Matrix.det_one]
    simpa [one_div] using hsum.symm
  hW_down_eq := by
    simp [Finset.disjoint_empty_left]

/-! ## 2. Witness for `SphericalKMSModel` -/

private lemma integral_exp_Icc_eq_sinhSinc (m : ℝ) (hm : 0 < m) (t : ℂ) :
    (1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1, Complex.exp ((m : ℂ) * t * (y : ℂ)) =
      sinhSinc m t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases ht : t = 0
  · subst ht
    simp only [sinhSinc, ↓reduceIte, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two]
    norm_num
  · have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht
    have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp ((m : ℂ) * t * (x : ℂ)) / ((m : ℂ) * t))
          (Complex.exp ((m : ℂ) * t * (y : ℂ))) y := fun y _ => by
      have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * t * (x : ℂ)) ((m : ℂ) * t) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul ((m : ℂ) * t)
      have h2 := h1.cexp.div_const ((m : ℂ) * t)
      simpa [mul_div_cancel_right₀ _ hmt] using h2
    have hint : IntervalIntegrable
        (fun y : ℝ => Complex.exp ((m : ℂ) * t * (y : ℂ))) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sinhSinc, ht, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg,
      Complex.sinh]
    ring

private lemma real_integral_exp_Icc (m ξ : ℝ) (hm : 0 < m) :
    ∫ x in Set.Icc (-m) m, Real.exp (ξ * x) = 2 * m * (sinhSinc m (ξ : ℂ)).re := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp [sinhSinc]
    ring
  · have hderiv : ∀ x ∈ Set.uIcc (-m) m,
        HasDerivAt (fun y : ℝ => Real.exp (ξ * y) / ξ) (Real.exp (ξ * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => ξ * y) ξ x := by
        simpa using (hasDerivAt_id x).const_mul ξ
      have h2 := h1.exp.div_const ξ
      simpa [mul_div_cancel_right₀ _ hξ] using h2
    have hint : IntervalIntegrable (fun x : ℝ => Real.exp (ξ * x)) volume (-m) m :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    simp only [sinhSinc, hξc, ↓reduceIte]
    have hsinh : Complex.sinh ((m : ℂ) * (ξ : ℂ)) = (Real.sinh (m * ξ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_sinh]
    rw [hsinh, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, Real.sinh_eq]
    field_simp [hξ, hm.ne']

private lemma sinhSinc_real_ge_one (m ξ : ℝ) (hm : 0 < m) :
    1 ≤ (sinhSinc m (ξ : ℂ)).re := by
  have hint := real_integral_exp_Icc m ξ hm
  have hlow : 2 * m ≤ ∫ x in Set.Icc (-m) m, Real.exp (ξ * x) := by
    have havg : ∫ x in Set.Icc (-m) m, Real.exp (ξ * x) =
        ∫ x in Set.Icc (-m) m, (Real.exp (ξ * x) + Real.exp (ξ * (-x))) / 2 := by
      have hneg : ∫ x in Set.Icc (-m) m, Real.exp (ξ * (-x)) =
          ∫ x in Set.Icc (-m) m, Real.exp (ξ * x) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith),
          ← intervalIntegral.integral_of_le (by linarith)]
        simpa using intervalIntegral.integral_comp_neg
          (fun x : ℝ => Real.exp (ξ * x)) (a := -m) (b := m)
      have hint1 : IntegrableOn (fun x : ℝ => Real.exp (ξ * x)) (Set.Icc (-m) m) volume :=
        Continuous.integrableOn_Icc (by fun_prop)
      have hint2 : IntegrableOn (fun x : ℝ => Real.exp (ξ * (-x))) (Set.Icc (-m) m) volume :=
        Continuous.integrableOn_Icc (by fun_prop)
      have hadd := integral_add hint1 hint2
      simp only [integral_div, hadd, hneg]
      ring
    rw [havg]
    have hge1 : ∀ x ∈ Set.Icc (-m) m, (1 : ℝ) ≤ (Real.exp (ξ * x) + Real.exp (ξ * (-x))) / 2 := by
      intro x _
      have h1 := Real.add_one_le_exp (ξ * x)
      have h2 := Real.add_one_le_exp (ξ * (-x))
      linarith
    have hconst : (2 * m : ℝ) = ∫ _ in Set.Icc (-m) m, (1 : ℝ) := by
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ m - -m)]
      ring
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc hge1
  nlinarith

private lemma sinhSinc_properties (m : ℝ) (hm : 0 < m) :
    Differentiable ℂ (sinhSinc m) ∧
    (∀ t, sinhSinc m (-t) = sinhSinc m t) ∧
    (∀ y : ℝ, (sinhSinc m (Complex.I * y)).im = 0) ∧
    (∀ t, sinhSinc m t = 0 → t.re = 0) ∧
    (∀ t, ‖sinhSinc m t‖ ≤ Real.exp (m * |t.re|)) ∧
    (∀ t, HasSum (fun k : ℕ =>
      (t ^ k / (Nat.factorial k : ℂ)) *
        ((m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) : ℝ) : ℂ))
      (sinhSinc m t)) := by
  have heven : ∀ t, sinhSinc m (-t) = sinhSinc m t := fun t => by
    by_cases ht : t = 0
    · simp [ht, sinhSinc]
    · simp [sinhSinc, ht, mul_neg, Complex.sinh_neg, neg_div_neg_eq]
  have himag : ∀ y : ℝ, (sinhSinc m (Complex.I * y)).im = 0 := fun y => by
    by_cases hy : y = 0
    · simp [hy, sinhSinc]
    · have hiy : Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy)
      simp only [sinhSinc, hiy, ↓reduceIte]
      have h1 : (m : ℂ) * (Complex.I * (y : ℂ)) = ((m * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.sinh_mul_I]
      have h2 : Complex.sin ((m * y : ℝ) : ℂ) * Complex.I / (((m * y : ℝ) : ℂ) * Complex.I) =
          ((Real.sin (m * y) / (m * y) : ℝ) : ℂ) := by
        rw [mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_sin, ← Complex.ofReal_div]
      rw [h2, Complex.ofReal_im]
  have hzeros : ∀ t, sinhSinc m t = 0 → t.re = 0 := fun t ht => by
    by_cases ht0 : t = 0
    · simp [ht0]
    · simp only [sinhSinc, ht0, ↓reduceIte] at ht
      have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht0
      have hsinh : Complex.sinh ((m : ℂ) * t) = 0 := (div_eq_zero_iff.mp ht).resolve_right hmt
      rw [Complex.sinh] at hsinh
      have hexp_eq : Complex.exp ((m : ℂ) * t) = Complex.exp (-((m : ℂ) * t)) :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp hsinh).resolve_right (by norm_num : (2 : ℂ) ≠ 0))
      have hnorm := congr_arg norm hexp_eq
      simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hnorm
      have hre_eq : m * t.re = -(m * t.re) := Real.exp_injective hnorm
      nlinarith
  have hbound : ∀ t, ‖sinhSinc m t‖ ≤ Real.exp (m * |t.re|) := fun t => by
    rw [← integral_exp_Icc_eq_sinhSinc m hm t]
    have hnorm : ‖(1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1,
        Complex.exp ((m : ℂ) * t * (y : ℂ))‖ ≤
        (1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, ‖Complex.exp ((m : ℂ) * t * (y : ℂ))‖ := by
      rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by norm_num)
    refine hnorm.trans ?_
    have hpt : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ‖Complex.exp ((m : ℂ) * t * (y : ℂ))‖ ≤ Real.exp (m * |t.re|) := fun y hy => by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : ((m : ℂ) * t * (y : ℂ)).re = m * t.re * y := by simp [Complex.mul_re]
      rw [hre]
      have hy_abs : |y| ≤ 1 := abs_le.mpr hy
      calc m * t.re * y ≤ |m * t.re * y| := le_abs_self _
        _ = m * |t.re| * |y| := by rw [abs_mul, abs_mul, abs_of_pos hm]
        _ ≤ m * |t.re| * 1 := mul_le_mul_of_nonneg_left hy_abs (mul_nonneg hm.le (abs_nonneg _))
        _ = m * |t.re| := mul_one _
    calc (1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, ‖Complex.exp ((m : ℂ) * t * (y : ℂ))‖
        ≤ (1 / 2 : ℝ) * ∫ _ in Set.Icc (-1 : ℝ) 1, Real.exp (m * |t.re|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact setIntegral_mono_on
            (Continuous.integrableOn_Icc (by fun_prop))
            (integrableOn_const (by simp)) measurableSet_Icc hpt
      _ = Real.exp (m * |t.re|) := by
          simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
          ring
  have hseries : ∀ t, HasSum (fun k : ℕ =>
      (t ^ k / (Nat.factorial k : ℂ)) *
        ((m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) : ℝ) : ℂ))
      (sinhSinc m t) := fun t => by
    rw [← integral_exp_Icc_eq_sinhSinc m hm t]
    have hterm : ∀ k : ℕ,
        (t ^ k / (Nat.factorial k : ℂ)) *
          ((m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1,
          (((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ)) := fun k => by
      have hcast : ((∫ y in Set.Icc (-1 : ℝ) 1, y ^ k : ℝ) : ℂ) =
          ∫ y in Set.Icc (-1 : ℝ) 1, ((y : ℂ) ^ k) := by
        simpa [Complex.ofReal_pow] using
          (Complex.ofRealCLM.integral_comp_comm
            (Continuous.integrableOn_Icc (by fun_prop : Continuous fun y : ℝ => y ^ k))).symm
      have hpull : ∫ y in Set.Icc (-1 : ℝ) 1,
          (((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ)) =
          ((m : ℂ) * t) ^ k / (Nat.factorial k : ℂ) *
            ∫ y in Set.Icc (-1 : ℝ) 1, (y : ℂ) ^ k := by
        rw [← MeasureTheory.integral_const_mul]
        congr 1; funext y; rw [mul_pow]; ring
      rw [hpull, ← hcast]
      push_cast
      ring
    simp_rw [hterm]
    apply HasSum.mul_left
    have hsum_int : HasSum
        (fun k : ℕ => ∫ y in Set.Icc (-1 : ℝ) 1,
          (((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ)))
        (∫ y in Set.Icc (-1 : ℝ) 1,
          ∑' k : ℕ, (((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ))) := by
      refine MeasureTheory.hasSum_integral_of_summable_integral_norm ?_ ?_
      · intro k; exact Continuous.integrableOn_Icc (by fun_prop)
      · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
          (fun k => ?_) ((Real.summable_pow_div_factorial (m * ‖t‖)).mul_left 2)
        have hle : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
            ‖((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ)‖ ≤
              (m * ‖t‖) ^ k / (Nat.factorial k : ℝ) := fun y hy => by
          rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hm.le, Complex.norm_natCast]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine pow_le_pow_left₀ (by positivity) ?_ k
          calc m * ‖t‖ * ‖y‖ ≤ m * ‖t‖ * 1 :=
                mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_le.mpr hy)
                  (mul_nonneg hm.le (norm_nonneg t))
            _ = m * ‖t‖ := mul_one _
        calc ∫ y in Set.Icc (-1 : ℝ) 1,
              ‖((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ)‖
            ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, (m * ‖t‖) ^ k / (Nat.factorial k : ℝ) :=
              setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
                (integrableOn_const (by simp)) measurableSet_Icc hle
          _ = 2 * ((m * ‖t‖) ^ k / (Nat.factorial k : ℝ)) := by
              simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
              ring
    have heq_exp : ∀ y : ℝ,
        (∑' k : ℕ, ((m : ℂ) * t * (y : ℂ)) ^ k / (Nat.factorial k : ℂ)) =
          Complex.exp ((m : ℂ) * t * (y : ℂ)) := fun y => by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    simpa only [heq_exp] using hsum_int
  have hdiff : Differentiable ℂ (sinhSinc m) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      have h0 : HasDerivAt (sinhSinc m) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hslope : ∀ w : ℂ, w ≠ 0 →
            ‖w⁻¹ • (sinhSinc m (0 + w) - sinhSinc m 0)‖ ≤
              (m ^ 2 / 2) * Real.exp (m * ‖w‖) * ‖w‖ := fun w hw => by
          rw [zero_add]
          have h1 : sinhSinc m w - sinhSinc m 0 =
              (1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1,
                (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ)) := by
            rw [← integral_exp_Icc_eq_sinhSinc m hm w, ← integral_exp_Icc_eq_sinhSinc m hm 0]
            have hlin : ∫ y in Set.Icc (-1 : ℝ) 1, ((m : ℂ) * w * (y : ℂ)) = 0 := by
              rw [MeasureTheory.integral_const_mul (μ := (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1))]
              have hinty : ∫ y in Set.Icc (-1 : ℝ) 1, (y : ℂ) = 0 := by
                rw [MeasureTheory.integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ)),
                  ← intervalIntegral.integral_of_le (μ := (volume : Measure ℝ)) (by norm_num : (-1 : ℝ) ≤ 1)]
                have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm
                  (Continuous.intervalIntegrable (μ := (volume : Measure ℝ)) continuous_id (-1) 1)
                have hreal : ∫ y in (-1 : ℝ)..1, y = 0 := by norm_num
                simpa [hreal] using hcast
              rw [hinty, mul_zero]
            have hsub1 : ∫ y in Set.Icc (-1 : ℝ) 1,
                (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1) =
                (∫ y in Set.Icc (-1 : ℝ) 1, Complex.exp ((m : ℂ) * w * (y : ℂ))) -
                (∫ _ in Set.Icc (-1 : ℝ) 1, (1 : ℂ)) :=
              integral_sub (Continuous.integrableOn_Icc (by fun_prop))
                (integrableOn_const (by simp))
            have hsub2 : ∫ y in Set.Icc (-1 : ℝ) 1,
                (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ)) =
                (∫ y in Set.Icc (-1 : ℝ) 1, (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1)) -
                (∫ y in Set.Icc (-1 : ℝ) 1, (m : ℂ) * w * (y : ℂ)) :=
              integral_sub (Continuous.integrableOn_Icc (by fun_prop))
                (Continuous.integrableOn_Icc (by fun_prop))
            rw [hsub2, hlin, sub_zero, hsub1]
            simp only [mul_zero, zero_mul, Complex.exp_zero]
            ring
          rw [smul_eq_mul, norm_mul, norm_inv, h1, norm_mul]
          have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
          rw [hhalf]
          have hpt : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
              ‖Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ)‖ ≤
                (m * ‖w‖) ^ 2 * Real.exp (m * ‖w‖) / 2 := fun y hy => by
            set u : ℂ := (m : ℂ) * w * (y : ℂ)
            have hu : ‖u‖ ≤ m * ‖w‖ := by
              simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
              calc m * ‖w‖ * ‖y‖ ≤ m * ‖w‖ * 1 :=
                    mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_le.mpr hy)
                      (mul_nonneg hm.le (norm_nonneg w))
                _ = m * ‖w‖ := mul_one _
            have hexp_sub : Complex.exp u - 1 - u =
                ∑' k : ℕ, u ^ (k + 2) / (Nat.factorial (k + 2) : ℂ) := by
              have hsum : HasSum (fun n : ℕ => u ^ n / (Nat.factorial n : ℂ)) (Complex.exp u) := by
                rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
                exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) u).hasSum
              have hshift := (hasSum_nat_add_iff' 2).mpr hsum
              rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
                Nat.factorial_one] at hshift
              simpa [sub_sub] using hshift.tsum_eq.symm
            rw [hexp_sub]
            have hfac : ∀ k : ℕ, (2 : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := fun k => by
              have hnat : 2 * k.factorial ≤ (k + 2).factorial := by
                rw [Nat.factorial_succ, Nat.factorial_succ]
                have hpos : 0 < k.factorial := Nat.factorial_pos k
                have hge : 2 ≤ (k + 2) * (k + 1) := by nlinarith
                calc 2 * k.factorial ≤ ((k + 2) * (k + 1)) * k.factorial :=
                      Nat.mul_le_mul_right _ hge
                  _ = (k + 2) * ((k + 1) * k.factorial) := by ring
              exact_mod_cast hnat
            have hdom : Summable (fun k : ℕ => (m * ‖w‖) ^ 2 / 2 * ((m * ‖w‖) ^ k / (Nat.factorial k : ℝ))) :=
              (Real.summable_pow_div_factorial (m * ‖w‖)).mul_left _
            have hterm_le : ∀ k : ℕ, ‖u ^ (k + 2) / (Nat.factorial (k + 2) : ℂ)‖ ≤
                (m * ‖w‖) ^ 2 / 2 * ((m * ‖w‖) ^ k / (Nat.factorial k : ℝ)) := fun k => by
              rw [norm_div, norm_pow, Complex.norm_natCast]
              have h1 : ‖u‖ ^ (k + 2) ≤ (m * ‖w‖) ^ (k + 2) :=
                pow_le_pow_left₀ (norm_nonneg u) hu (k + 2)
              have h2 : (m * ‖w‖) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) ≤
                  (m * ‖w‖) ^ (k + 2) / (2 * (Nat.factorial k : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (hfac k)
              calc ‖u‖ ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
                  ≤ (m * ‖w‖) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) :=
                    div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
                _ ≤ (m * ‖w‖) ^ (k + 2) / (2 * (Nat.factorial k : ℝ)) := h2
                _ = (m * ‖w‖) ^ 2 / 2 * ((m * ‖w‖) ^ k / (Nat.factorial k : ℝ)) := by
                    rw [pow_add]; ring
            calc ‖∑' k : ℕ, u ^ (k + 2) / (Nat.factorial (k + 2) : ℂ)‖
                ≤ ∑' k : ℕ, ‖u ^ (k + 2) / (Nat.factorial (k + 2) : ℂ)‖ :=
                  norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom)
              _ ≤ ∑' k : ℕ, (m * ‖w‖) ^ 2 / 2 * ((m * ‖w‖) ^ k / (Nat.factorial k : ℝ)) :=
                  Summable.tsum_le_tsum hterm_le
                    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom) hdom
              _ = (m * ‖w‖) ^ 2 / 2 * Real.exp (m * ‖w‖) := by
                  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
              _ = (m * ‖w‖) ^ 2 * Real.exp (m * ‖w‖) / 2 := by ring
          have hint_le : ‖∫ y in Set.Icc (-1 : ℝ) 1,
              (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ))‖ ≤
              (m * ‖w‖) ^ 2 * Real.exp (m * ‖w‖) := by
            calc ‖∫ y in Set.Icc (-1 : ℝ) 1,
                  (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ))‖
                ≤ ∫ y in Set.Icc (-1 : ℝ) 1,
                  ‖Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ)‖ :=
                  MeasureTheory.norm_integral_le_integral_norm _
              _ ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, (m * ‖w‖) ^ 2 * Real.exp (m * ‖w‖) / 2 :=
                  setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
                    (integrableOn_const (by simp)) measurableSet_Icc hpt
              _ = (m * ‖w‖) ^ 2 * Real.exp (m * ‖w‖) := by
                  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
                  ring
          have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
          calc ‖w‖⁻¹ * ((1 / 2 : ℝ) * ‖∫ y in Set.Icc (-1 : ℝ) 1,
                (Complex.exp ((m : ℂ) * w * (y : ℂ)) - 1 - (m : ℂ) * w * (y : ℂ))‖)
              ≤ ‖w‖⁻¹ * ((1 / 2 : ℝ) * ((m * ‖w‖) ^ 2 * Real.exp (m * ‖w‖))) := by gcongr
            _ = (m ^ 2 / 2) * Real.exp (m * ‖w‖) * ‖w‖ := by field_simp [hwn.ne']
        refine squeeze_zero_norm' (a := fun w : ℂ => (m ^ 2 / 2) * Real.exp (m * ‖w‖) * ‖w‖) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact hslope w (Set.mem_compl_singleton_iff.mp hw)
        · have hlim : Tendsto (fun w : ℂ => (m ^ 2 / 2) * Real.exp (m * ‖w‖) * ‖w‖) (𝓝 0)
              (nhds ((m ^ 2 / 2) * Real.exp (m * ‖(0 : ℂ)‖) * ‖(0 : ℂ)‖)) :=
            Continuous.tendsto (by fun_prop) 0
          simp only [norm_zero, mul_zero] at hlim
          exact hlim.mono_left nhdsWithin_le_nhds
      exact h0.differentiableAt
    · have hopen : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
      have heq : sinhSinc m =ᶠ[𝓝 t] fun w => Complex.sinh ((m : ℂ) * w) / ((m : ℂ) * w) := by
        filter_upwards [hopen.mem_nhds (Set.mem_compl_singleton_iff.mpr ht)] with w hw
        simp [sinhSinc, Set.mem_compl_singleton_iff.mp hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht
      have hmul : HasDerivAt (fun w : ℂ => (m : ℂ) * w) (m : ℂ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℂ)
      have hsinh_d : HasDerivAt (fun w : ℂ => Complex.sinh ((m : ℂ) * w))
          (Complex.cosh ((m : ℂ) * t) * (m : ℂ)) t := by
        have h := ((hmul.cexp).sub (hmul.neg.cexp)).div_const 2
        convert h using 1
        · funext w; simp [Complex.sinh]
        · simp [Complex.cosh]; ring
      exact hsinh_d.differentiableAt.div hmul.differentiableAt hmt
  exact ⟨hdiff, heven, himag, hzeros, hbound, hseries⟩

private noncomputable def sphericalKMSWitness :
    SphericalKMSModel 3 (nn3D 1 (by decide)) :=
  let m : ℝ := 1 / 4
  have hm : 0 < m := by norm_num
  have hprops := sinhSinc_properties m hm
  { β := 1
    hβ_pos := zero_lt_one
    m := m
    hm_pos := hm
    hm_le := by rw [nn3D_one_spin]; norm_num
    State := Unit
    isErgodic := fun _ => True
    magVec := fun _ => ![0, m, 0]
    hmag_le := fun _ => by simp [Fin.sum_univ_three, Real.sqrt_sq hm.le]
    ω_max := ()
    hω_max_erg := trivial
    hω_max_val := rfl
    hharmonic_ext := fun _ _ => by
      have hm' : Real.sqrt (∑ a : Fin 3, ((![0, m, 0] : Fin 3 → ℝ) a) ^ 2) = m := by
        simp [Fin.sum_univ_three, Real.sqrt_sq hm.le]
      refine ⟨fun x => x * m - m ^ 2, ?_, fun _ _ => rfl, fun x _ => by simp [hm']⟩
      exact (analyticOnNhd_id.mul analyticOnNhd_const).sub analyticOnNhd_const
    L_seq := fun n => 2 * (n + 2)
    hL_even := fun n => ⟨n + 2, by ring⟩
    hL_gt := fun n => by rw [nn3D_one_range]; omega
    hL_tendsto := Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    spinDist := fun _ => Measure.dirac m
    hspin_prob := fun _ => inferInstance
    hspin_supp := fun _ => by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      have hmem : m ∈ Set.Icc (0 : ℝ) (nn3D 1 (by decide)).spin := by
        rw [nn3D_one_spin]; constructor <;> norm_num
      simp [hmem]
    hspin_lower := fun r hr => Filter.Eventually.of_forall fun _ => by simp [le_of_lt hr]
    hspin_upper_tail := fun ε hε => ⟨1, 1, zero_lt_one, zero_lt_one, fun _ => by
      rw [Measure.dirac_apply' _ measurableSet_Ioi]
      have hnot : ¬ (m + ε < m) := by linarith
      simp only [Set.mem_Ioi, hnot, Set.indicator_of_notMem, not_false_eq_true,
        ENNReal.toReal_zero]
      exact mul_nonneg zero_le_one (Real.exp_pos _).le⟩
    zeroMoment := fun _ _ k => m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k)
    hzeroMoment_su2 := fun _ _ k => by simp [mul_comm]
    Phi := fun _ => sinhSinc m
    hPhi_entire := fun _ => hprops.1
    hPhi_even := fun _ => hprops.2.1
    hPhi_real_imag := fun _ => hprops.2.2.1
    hPhi_zeros_imag := fun _ => hprops.2.2.2.1
    hPhi_bound := fun _ t => (hprops.2.2.2.2.1 t).trans (by
      apply Real.exp_le_exp.mpr
      rw [nn3D_one_spin]
      have : (0 : ℝ) ≤ |t.re| := abs_nonneg _
      linarith)
    hPhi_series := fun _ t => hprops.2.2.2.2.2 t
    tiltedMGF := fun _ ξ t u =>
      (sinhSinc m (Real.sqrt ((t * u 0) ^ 2 + (t * u 1) ^ 2 + (ξ + t * u 2) ^ 2) : ℂ)).re /
        (sinhSinc m (ξ : ℂ)).re
    htiltedMGF_approx := ⟨1, zero_lt_one, fun n ξ t _ _ => by
      simp only [sub_self, abs_zero, one_mul]
      positivity⟩
    tiltedMoment := fun _ _ u k => (m * u 2) ^ k
    tiltedLaw3 := fun n h =>
      let ξ : ℝ := ((2 * (n + 2) : ℝ) ^ 3) * h
      ENNReal.ofReal ((2 * m * (sinhSinc m (ξ : ℂ)).re)⁻¹) •
        (volume.restrict (Set.Icc (-m) m)).withDensity (fun x => ENNReal.ofReal (Real.exp (ξ * x)))
    htiltedLaw3_prob := fun n h => by
      refine ⟨?_⟩
      set ξ : ℝ := ((2 * (n + 2) : ℝ) ^ 3) * h
      have hge1 := sinhSinc_real_ge_one m ξ hm
      have hpos : 0 < 2 * m * (sinhSinc m (ξ : ℂ)).re := by nlinarith
      simp only [Measure.smul_apply, smul_eq_mul,
        MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (Continuous.integrableOn_Icc (by fun_prop))
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      rw [real_integral_exp_Icc m ξ hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    htiltedLaw3_supp := fun _ _ => by
      have hsub : (Set.Icc (-(nn3D 1 (by decide)).spin) (nn3D 1 (by decide)).spin)ᶜ ⊆
          (Set.Icc (-m) m)ᶜ := by
        intro x hx hxm
        apply hx
        rw [nn3D_one_spin]
        have h1 : -(1 / 4 : ℝ) ≤ x := hxm.1
        have h2 : x ≤ (1 / 4 : ℝ) := hxm.2
        exact ⟨by linarith, by linarith⟩
      refine measure_mono_null hsub ?_
      simp [Measure.smul_apply, MeasureTheory.withDensity_apply _ measurableSet_Icc.compl]
    htiltedLaw3_radon := fun n h _ s hs => by
      set ξ : ℝ := ((2 * (n + 2) : ℝ) ^ 3) * h
      have hge1 := sinhSinc_real_ge_one m ξ hm
      have hpos : 0 < 2 * m * (sinhSinc m (ξ : ℂ)).re := by nlinarith
      have hpos0 : 0 < 2 * m := by linarith
      have hsinh0 : (sinhSinc m (0 : ℂ)).re = 1 := by simp [sinhSinc]
      have hcast_ξ : (1 * ((2 * (n + 2) : ℕ) : ℝ) ^ 3 * h : ℝ) = ξ := by
        push_cast; ring
      rw [hcast_ξ]
      have hlhs : ((ENNReal.ofReal (2 * m * (sinhSinc m (ξ : ℂ)).re)⁻¹ •
          (volume.restrict (Set.Icc (-m) m)).withDensity
            (fun x => ENNReal.ofReal (Real.exp (ξ * x)))) s).toReal =
          (2 * m * (sinhSinc m (ξ : ℂ)).re)⁻¹ *
            ∫ x in s ∩ Set.Icc (-m) m, Real.exp (ξ * x) := by
        simp only [Measure.smul_apply, smul_eq_mul,
          MeasureTheory.withDensity_apply _ hs, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
        congr 1
        rw [Measure.restrict_restrict hs, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.inter_subset_right)
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)
      rw [hlhs]
      simp only [mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
        withDensity_const, one_smul, Complex.ofReal_zero, hsinh0, mul_one]
      rw [Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hpos0.le), smul_eq_mul,
        Measure.restrict_restrict hs]
      have hre_ne : (sinhSinc m (ξ : ℂ)).re ≠ 0 := by linarith
      field_simp [hpos0.ne', hre_ne]
    htiltedLaw3_zero_weak := fun ε hε hεm => by
      have hconst : ∀ n : ℕ,
          ((ENNReal.ofReal (2 * m * (sinhSinc m (((2 * (n + 2) : ℝ) ^ 3 * 0 : ℝ) : ℂ)).re)⁻¹ •
            (volume.restrict (Set.Icc (-m) m)).withDensity
              (fun x => ENNReal.ofReal (Real.exp (((2 * (n + 2) : ℝ) ^ 3 * 0) * x))))
            (Set.Ioi (m - ε / 2))).toReal = ε / (4 * m) := fun _ => by
        simp only [mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, withDensity_const,
          one_smul, Complex.ofReal_zero, sinhSinc, ↓reduceIte, Complex.one_re, mul_one,
          Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi]
        have hinter : Set.Ioi (m - ε / 2) ∩ Set.Icc (-m) m = Set.Ioc (m - ε / 2) m := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨by linarith, h2⟩⟩
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
        ring
      simp_rw [hconst]
      exact tendsto_const_nhds
    tiltedSpinUpper := fun _ _ _ => 0
    htiltedSpinUpper_bound := fun ε hε => ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ => by
      refine ⟨le_rfl, ?_, mul_nonneg zero_le_one (Real.exp_pos _).le⟩
      have hdisj : Set.Ioi (m + ε) ∩ Set.Icc (-m) m = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2; linarith
      simp [Measure.smul_apply, MeasureTheory.withDensity_apply _ measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hdisj]⟩
    tiltedSecondTrans := fun n h =>
      let μ := ENNReal.ofReal (2 * m * (sinhSinc m ((((2 * (n + 2) : ℝ) ^ 3) * h : ℝ) : ℂ)).re)⁻¹ •
        (volume.restrict (Set.Icc (-m) m)).withDensity
          (fun x => ENNReal.ofReal (Real.exp ((((2 * (n + 2) : ℝ) ^ 3) * h) * x)))
      m ^ 2 - ∫ x, x ^ 2 ∂μ
    tiltedSpinSq := fun _ _ => m ^ 2
    htilted_casimir_eq := fun n h _ => by
      refine ⟨?_, rfl⟩
      set ξ : ℝ := ((2 * (n + 2) : ℝ) ^ 3) * h
      set μ := ENNReal.ofReal (2 * m * (sinhSinc m (ξ : ℂ)).re)⁻¹ •
        (volume.restrict (Set.Icc (-m) m)).withDensity (fun x => ENNReal.ofReal (Real.exp (ξ * x)))
      have hge1 := sinhSinc_real_ge_one m ξ hm
      have hpos : 0 < 2 * m * (sinhSinc m (ξ : ℂ)).re := by nlinarith
      have hprob : μ Set.univ = 1 := by
        simp only [μ, Measure.smul_apply, smul_eq_mul,
          MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (Continuous.integrableOn_Icc (by fun_prop))
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        rw [real_integral_exp_Icc m ξ hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
      have : IsProbabilityMeasure μ := ⟨hprob⟩
      have hsupp : μ (Set.Icc (-m) m)ᶜ = 0 := by
        simp [μ, Measure.smul_apply, MeasureTheory.withDensity_apply _ measurableSet_Icc.compl]
      have hle : ∫ x, x ^ 2 ∂μ ≤ ∫ _, m ^ 2 ∂μ := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · have hbd : ∀ᵐ x ∂μ, ‖x ^ 2‖ ≤ m ^ 2 := by
            filter_upwards [ae_iff.mpr hsupp] with x hx
            rw [Real.norm_of_nonneg (sq_nonneg x)]
            have habs : |x| ≤ m := abs_le.mpr hx
            nlinarith [abs_nonneg x, sq_abs x]
          exact Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (m ^ 2) hbd
        · filter_upwards [ae_iff.mpr hsupp] with x hx
          have habs : |x| ≤ m := abs_le.mpr hx
          nlinarith [abs_nonneg x, sq_abs x]
      simp only [integral_const, probReal_univ, one_smul] at hle
      linarith
    htilted_spinSq_le := fun n _ ε _ hε => by
      have hpos : (0 : ℝ) ≤ (nn3D 1 (by decide)).spin / ((2 * (n + 2) : ℕ) : ℝ) ^ 3 := by
        rw [nn3D_one_spin]; positivity
      nlinarith
    htilted_moment_lip := fun _ _ _ _ k _ => by
      simp only [sub_self, abs_zero]
      have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2 : (0 : ℝ) ≤ (nn3D 1 (by decide)).spin ^ (k - 1) := by
        rw [nn3D_one_spin]; positivity
      exact mul_nonneg (mul_nonneg h1 h2) (Real.sqrt_nonneg _) }

/-! ## 3. Witness for `ThermodynamicLeeYangModel 3 (nn3D 1 _)` (Ideal Spin-Wave Model) -/

private lemma nn3D_one_dispersion (k : Fin 3 → ℝ) :
    (nn3D 1 (by decide)).dispersion k =
      (1 - Real.cos (k 0)) + (1 - Real.cos (k 1)) + (1 - Real.cos (k 2)) := by
  have hsup : nn3DSupport =
      {signedBasisVec 3 0 true, signedBasisVec 3 0 false,
       signedBasisVec 3 1 true, signedBasisVec 3 1 false,
       signedBasisVec 3 2 true, signedBasisVec 3 2 false} := by decide
  rw [FiniteRangeCoupling.dispersion, nn3D_one_spin]
  have hclean : ∑ v ∈ (nn3D 1 (by decide)).support,
      (nn3D 1 (by decide)).J v * (1 - Real.cos (∑ j : Fin 3, k j * (v j : ℝ))) =
      ∑ v ∈ nn3DSupport, (1 - Real.cos (∑ j : Fin 3, k j * (v j : ℝ))) :=
    Finset.sum_congr rfl fun v hv => by simp [nn3D, hv]
  rw [hclean, hsup]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.sum_univ_three, signedBasisVec]
  norm_num [Real.cos_neg]
  ring

private lemma one_sub_cos_ge_quad {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have h1 : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have hcos := Real.cos_two_mul' (θ / 2)
    have hsin := Real.sin_sq_add_cos_sq (θ / 2)
    have : 2 * (θ / 2) = θ := by ring
    rw [this] at hcos
    linarith
  rw [h1]
  have hsin_ge : (2 / Real.pi) * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    by_cases h0 : 0 ≤ θ / 2
    · rw [abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hθ.2]))]
      exact Real.mul_le_sin h0 (by linarith [hθ.2])
    · have hlt : θ / 2 < 0 := not_le.mp h0
      rw [abs_of_neg hlt, ← abs_neg (Real.sin (θ / 2)), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1]))]
      exact Real.mul_le_sin (by linarith) (by linarith [hθ.1])
  have hsq : ((2 / Real.pi) * |θ / 2|) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hsin_ge 2
    simpa [sq_abs] using h
  have hsimp : 2 * ((2 / Real.pi) * |θ / 2|) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  linarith

private lemma nn3D_one_heatKernel_factor (t : ℝ) :
    (nn3D 1 (by decide)).heatKernelOrigin t =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in Set.Icc (-Real.pi) Real.pi, Real.exp (-t * (1 - Real.cos θ))) ^ 3 := by
  set I1 : ℝ := ∫ θ in Set.Icc (-Real.pi) Real.pi, Real.exp (-t * (1 - Real.cos θ))
  have hprod : ∫ k in brillouinZone 3, Real.exp (-t * (nn3D 1 (by decide)).dispersion k) =
      I1 ^ 3 := by
    have hfn : (fun k : Fin 3 → ℝ => Real.exp (-t * (nn3D 1 (by decide)).dispersion k)) =
        fun k : Fin 3 → ℝ => ∏ j : Fin 3, Real.exp (-t * (1 - Real.cos (k j))) := by
      funext k
      rw [nn3D_one_dispersion, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hmeas : (volume : Measure (Fin 3 → ℝ)).restrict (brillouinZone 3) =
        Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) := by
      rw [brillouinZone, volume_pi, Measure.restrict_pi_pi]
    rw [hfn, hmeas, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin 3) (θ : ℝ) => Real.exp (-t * (1 - Real.cos θ)))]
    simp [I1, pow_three]
  simp only [FiniteRangeCoupling.heatKernelOrigin, hprod]
  have hpow : (2 * Real.pi) ^ (-((3 : ℕ) : ℝ)) = ((2 * Real.pi)⁻¹) ^ 3 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  rw [hpow, ← mul_pow]

private lemma nn3D_one_heatKernel_bounds {t : ℝ} (ht : 0 < t) :
    0 < (nn3D 1 (by decide)).heatKernelOrigin t ∧
    (nn3D 1 (by decide)).heatKernelOrigin t ≤ 1 ∧
    (nn3D 1 (by decide)).heatKernelOrigin t ≤ t ^ (-(3 / 2 : ℝ)) := by
  rw [nn3D_one_heatKernel_factor]
  set f : ℝ → ℝ := fun θ => Real.exp (-t * (1 - Real.cos θ))
  have hf_int : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hI1_pos : 0 < (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ := by
    refine mul_pos (by positivity) ?_
    have hlow : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, Real.exp (-2 * t) ≤ f θ := fun θ _ => by
      apply Real.exp_le_exp.mpr
      have := Real.neg_one_le_cos θ
      nlinarith
    have hge : 2 * Real.pi * Real.exp (-2 * t) ≤ ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ := by
      calc 2 * Real.pi * Real.exp (-2 * t)
          = ∫ _ in Set.Icc (-Real.pi) Real.pi, Real.exp (-2 * t) := by
            simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
            ring
        _ ≤ ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ :=
            setIntegral_mono_on (integrableOn_const (by simp)) hf_int measurableSet_Icc hlow
    have : 0 < 2 * Real.pi * Real.exp (-2 * t) := by positivity
    linarith
  have hI1_le1 : (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ ≤ 1 := by
    have hup : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ ≤ 1 := fun θ _ => by
      apply Real.exp_le_one_iff.mpr
      have := Real.cos_le_one θ
      nlinarith
    have hle : ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ ≤ 2 * Real.pi := by
      calc ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ
          ≤ ∫ _ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) :=
            setIntegral_mono_on hf_int (integrableOn_const (by simp)) measurableSet_Icc hup
        _ = 2 * Real.pi := by
            simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
            ring
    calc (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hI1_gauss : (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ ≤
      t ^ (-(1 / 2 : ℝ)) := by
    set b : ℝ := 2 * t / Real.pi ^ 2
    have hb : 0 < b := by positivity
    have hle_gauss : ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ ≤
        ∫ θ : ℝ, Real.exp (-b * θ ^ 2) := by
      calc ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ
          ≤ ∫ θ in Set.Icc (-Real.pi) Real.pi, Real.exp (-b * θ ^ 2) := by
            refine setIntegral_mono_on hf_int (Continuous.integrableOn_Icc (by fun_prop))
              measurableSet_Icc fun θ hθ => Real.exp_le_exp.mpr ?_
            have hq := mul_le_mul_of_nonneg_left (one_sub_cos_ge_quad hθ) ht.le
            simp only [b]
            have hrew : t * (2 / Real.pi ^ 2 * θ ^ 2) = 2 * t / Real.pi ^ 2 * θ ^ 2 := by ring
            linarith
        _ ≤ ∫ θ : ℝ, Real.exp (-b * θ ^ 2) :=
            MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
              (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [integral_gaussian] at hle_gauss
    have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / b) ≤ t ^ (-(1 / 2 : ℝ)) := by
      have hrew : Real.sqrt (Real.pi / b) = Real.pi * Real.sqrt (Real.pi / (2 * t)) := by
        have h1 : Real.pi / b = Real.pi ^ 2 * (Real.pi / (2 * t)) := by
          simp only [b]; field_simp [Real.pi_pos.ne', ht.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
      rw [hrew]
      have hsimp : (2 * Real.pi)⁻¹ * (Real.pi * Real.sqrt (Real.pi / (2 * t))) =
          Real.sqrt (Real.pi / (8 * t)) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        calc (2 * Real.pi)⁻¹ * (Real.pi * Real.sqrt (Real.pi / (2 * t)))
            = (1 / 2) * Real.sqrt (Real.pi / (2 * t)) := by field_simp [hpi]
          _ = Real.sqrt (1 / 4) * Real.sqrt (Real.pi / (2 * t)) := by
              congr 1; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (1 / 4 * (Real.pi / (2 * t))) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (Real.pi / (8 * t)) := by congr 1; ring
      rw [hsimp]
      have hpi8 : Real.pi / (8 * t) ≤ t⁻¹ := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have : Real.pi / (8 * t) = (Real.pi / 8) * t⁻¹ := by ring
        rw [this]
        nlinarith [inv_pos.mpr ht]
      calc Real.sqrt (Real.pi / (8 * t)) ≤ Real.sqrt t⁻¹ := Real.sqrt_le_sqrt hpi8
        _ = t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.le, Real.inv_rpow ht.le]
    exact (mul_le_mul_of_nonneg_left hle_gauss (by positivity)).trans hsqrt
  refine ⟨pow_pos hI1_pos 3, ?_, ?_⟩
  · exact pow_le_one₀ hI1_pos.le hI1_le1
  · calc ((2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ) ^ 3
        ≤ (t ^ (-(1 / 2 : ℝ))) ^ 3 := pow_le_pow_left₀ hI1_pos.le hI1_gauss 3
      _ = t ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

private lemma summable_nat_succ_rpow_neg_three_halves :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).mpr h

private lemma nn3D_one_ideal_series (β h : ℝ) (hβ : 0 < β) (hh : 0 ≤ h) :
    let C := nn3D 1 (by decide)
    let z := Real.exp (-β * h)
    HasSum (fun n : ℕ => z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (C.idealMagnonDensity β h) ∧
    HasSum (fun n : ℕ =>
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) := by
  set C := nn3D 1 (by decide)
  set z := Real.exp (-β * h)
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_le1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdisp_nonneg : ∀ k : Fin 3 → ℝ, 0 ≤ C.dispersion k := fun k => by
    rw [nn3D_one_dispersion]
    have h0 := Real.cos_le_one (k 0)
    have h1 := Real.cos_le_one (k 1)
    have h2 := Real.cos_le_one (k 2)
    linarith
  have hbz_meas : MeasurableSet (brillouinZone 3) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbz_compact : IsCompact (brillouinZone 3) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hdisp_pos_ae : ∀ᵐ k ∂(volume.restrict (brillouinZone 3)), 0 < C.dispersion k := by
    have hzero : {k : Fin 3 → ℝ | k ∈ brillouinZone 3 ∧ C.dispersion k = 0} ⊆ {0} := by
      intro k ⟨hk, hdk⟩
      rw [Set.mem_singleton_iff]
      funext j
      rw [nn3D_one_dispersion] at hdk
      have hc0 := Real.cos_le_one (k 0)
      have hc1 := Real.cos_le_one (k 1)
      have hc2 := Real.cos_le_one (k 2)
      have hkj : Real.cos (k j) = 1 := by
        fin_cases j
        · exact le_antisymm hc0 (by change 1 ≤ Real.cos (k 0); linarith)
        · exact le_antisymm hc1 (by change 1 ≤ Real.cos (k 1); linarith)
        · exact le_antisymm hc2 (by change 1 ≤ Real.cos (k 2); linarith)
      have hj_icc : k j ∈ Set.Icc (-Real.pi) Real.pi := hk j (Set.mem_univ j)
      have hquad := one_sub_cos_ge_quad hj_icc
      rw [hkj, sub_self] at hquad
      have hsq0 : (k j) ^ 2 ≤ 0 := by
        have hpi2 : 0 < 2 / Real.pi ^ 2 := by positivity
        nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hnull : volume.restrict (brillouinZone 3) {k | ¬ (0 < C.dispersion k)} = 0 := by
      rw [Measure.restrict_apply' hbz_meas]
      refine measure_mono_null (t := {0}) ?_ (measure_singleton 0)
      intro k ⟨hk_not, hk_bz⟩
      exact hzero ⟨hk_bz, le_antisymm (not_lt.mp hk_not) (hdisp_nonneg k)⟩
    exact ae_iff.mpr hnull
  have hp_summable : Summable (fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
    refine Summable.of_nonneg_of_le
      (fun n => (nn3D_one_heatKernel_bounds (by positivity)).1.le)
      (fun n => ?_) (summable_nat_succ_rpow_neg_three_halves.mul_right (β ^ (-(3 / 2 : ℝ))))
    have hb := (nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)).2.2
    rw [Real.mul_rpow (Nat.cast_nonneg _) hβ.le] at hb
    exact hb
  have h1 : HasSum (fun n : ℕ => z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (C.idealMagnonDensity β h) := by
    have hterm : ∀ n : ℕ,
        z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ k in brillouinZone 3, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) := fun n => by
      simp only [FiniteRangeCoupling.heatKernelOrigin, C]
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl, ← mul_assoc, mul_comm (z ^ (n + 1)), mul_assoc,
        ← MeasureTheory.integral_const_mul]
      congr 2; funext k
      rw [show z ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * β * h)) by
        simp only [z, ← Real.exp_nat_mul]; congr 1; ring]
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hterm]
    simp only [FiniteRangeCoupling.idealMagnonDensity, C]
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl]
    apply HasSum.mul_left
    have hsum_int : HasSum
        (fun n : ℕ => ∫ k in brillouinZone 3,
          Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))))
        (∫ k in brillouinZone 3,
          ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))) := by
      refine MeasureTheory.hasSum_integral_of_summable_integral_norm ?_ ?_
      · intro n
        have hcont : Continuous (fun k : Fin 3 → ℝ =>
            Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))) := by
          have : Continuous C.dispersion := by unfold FiniteRangeCoupling.dispersion; fun_prop
          fun_prop
        exact hcont.continuousOn.integrableOn_compact hbz_compact
      · have hnorm_eq : ∀ n : ℕ,
            ∫ k in brillouinZone 3,
              ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))‖ =
            (2 * Real.pi) ^ (3 : ℝ) * (z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun n => by
          simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [hterm n, ← mul_assoc, ← Real.rpow_add (by positivity)]
          simp
        simp_rw [hnorm_eq]
        refine (Summable.of_nonneg_of_le
          (fun n => mul_nonneg (pow_nonneg hz_pos.le _) (nn3D_one_heatKernel_bounds (by positivity)).1.le)
          (fun n => mul_le_of_le_one_left (nn3D_one_heatKernel_bounds (by positivity)).1.le
            (pow_le_one₀ hz_pos.le hz_le1)) hp_summable).mul_left _
    have hae : (fun k => ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h)))) =ᵐ[volume.restrict (brillouinZone 3)]
        fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹ := by
      filter_upwards [hdisp_pos_ae] with k hdk
      set r : ℝ := Real.exp (-(β * (C.dispersion k + h)))
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hpow : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) = r * r ^ n := fun n => by
        simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      simp_rw [hpow]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
      have hinv : Real.exp (β * (C.dispersion k + h)) = r⁻¹ := by
        simp only [r, Real.exp_neg, inv_inv]
      rw [hinv]
      have hr0 : r ≠ 0 := hr_pos.ne'
      have h1r : 1 - r ≠ 0 := by linarith
      field_simp [hr0, h1r]
    rw [integral_congr_ae hae] at hsum_int
    exact hsum_int
  have h2 : HasSum (fun n : ℕ =>
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) := by
    have hlhs : β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h) =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k in brillouinZone 3, -Real.log (1 - Real.exp (-β * (C.dispersion k + h))) := by
      simp only [FiniteRangeCoupling.idealFreeEnergy, C]
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl, MeasureTheory.integral_neg]
      field_simp [hβ.ne']
      ring
    rw [hlhs]
    have hterm : ∀ n : ℕ,
        (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ k in brillouinZone 3,
              Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ) := fun n => by
      simp only [FiniteRangeCoupling.heatKernelOrigin, C]
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from rfl, ← mul_assoc,
        mul_comm (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)), mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 2; funext k
      rw [show z ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * β * h)) by
        simp only [z, ← Real.exp_nat_mul]; congr 1; ring]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2; ring
    simp_rw [hterm]
    apply HasSum.mul_left
    have hsum_int : HasSum
        (fun n : ℕ => ∫ k in brillouinZone 3,
          Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ))
        (∫ k in brillouinZone 3,
          ∑' n : ℕ,
            Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)) := by
      refine MeasureTheory.hasSum_integral_of_summable_integral_norm ?_ ?_
      · intro n
        have hcont : Continuous (fun k : Fin 3 → ℝ =>
            Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)) := by
          have : Continuous C.dispersion := by unfold FiniteRangeCoupling.dispersion; fun_prop
          fun_prop
        exact hcont.continuousOn.integrableOn_compact hbz_compact
      · have hnorm_eq : ∀ n : ℕ,
            ∫ k in brillouinZone 3,
              ‖Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)‖ =
            (2 * Real.pi) ^ (3 : ℝ) *
              ((z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun n => by
          simp_rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))]
          rw [hterm n, ← mul_assoc, ← Real.rpow_add (by positivity)]
          simp
        simp_rw [hnorm_eq]
        refine (Summable.of_nonneg_of_le
          (fun n => mul_nonneg (div_nonneg (pow_nonneg hz_pos.le _) (Nat.cast_nonneg _))
            (nn3D_one_heatKernel_bounds (by positivity)).1.le)
          (fun n => by
            have h1 : z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
              (div_le_one (by positivity)).mpr ((pow_le_one₀ hz_pos.le hz_le1).trans (by norm_cast; omega))
            exact mul_le_of_le_one_left (nn3D_one_heatKernel_bounds (by positivity)).1.le h1)
          hp_summable).mul_left _
    have hae : (fun k => ∑' n : ℕ,
        Real.exp (-(((n + 1 : ℕ) : ℝ) * β * (C.dispersion k + h))) / ((n + 1 : ℕ) : ℝ)) =ᵐ[volume.restrict (brillouinZone 3)]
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
    rw [integral_congr_ae hae] at hsum_int
    exact hsum_int
  exact ⟨h1, h2⟩

private lemma convexOn_abs_add_exp_div (c : ℝ) (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun u : ℝ => |u| + c⁻¹ * Real.exp (-c * |u|)) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => |x| + c⁻¹ * Real.exp (-c * |x|))
      (if 0 ≤ u then 1 - Real.exp (-c * u) else -(1 - Real.exp (c * u))) u := fun u => by
    by_cases hu : 0 < u
    · have heq : (fun x : ℝ => |x| + c⁻¹ * Real.exp (-c * |x|)) =ᶠ[𝓝 u]
          fun x => x + c⁻¹ * Real.exp (-c * x) := by
        filter_upwards [Ioi_mem_nhds hu] with x hx
        simp [abs_of_pos hx]
      have hd : HasDerivAt (fun x : ℝ => x + c⁻¹ * Real.exp (-c * x)) (1 - Real.exp (-c * u)) u := by
        have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) u := by
          simpa using (hasDerivAt_id u).const_mul (-c)
        have h2 : HasDerivAt (fun x : ℝ => x + c⁻¹ * Real.exp (-c * x))
            (1 + c⁻¹ * (Real.exp (-c * u) * -c)) u :=
          (hasDerivAt_id u).add (h1.exp.const_mul c⁻¹)
        have hval : 1 + c⁻¹ * (Real.exp (-c * u) * -c) = 1 - Real.exp (-c * u) := by
          field_simp [hc.ne']; ring
        rwa [hval] at h2
      simpa [hu.le] using hd.congr_of_eventuallyEq heq
    · by_cases hu0 : u = 0
      · subst hu0
        simp only [le_refl, ↓reduceIte, mul_zero, Real.exp_zero, sub_self]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hbd : ∀ x : ℝ, x ≠ 0 →
            ‖x⁻¹ • ((|0 + x| + c⁻¹ * Real.exp (-c * |0 + x|)) -
              (|(0 : ℝ)| + c⁻¹ * Real.exp (-c * |(0 : ℝ)|)))‖ ≤ c * |x| := fun x hx => by
          rw [zero_add]
          have habs_pos : 0 < |x| := abs_pos.mpr hx
          have h1 : 1 - c * |x| ≤ Real.exp (-c * |x|) := by
            have := Real.add_one_le_exp (-c * |x|); linarith
          have h2 : Real.exp (-c * |x|) ≤ 1 - c * |x| + (c * |x|) ^ 2 := by
            set t := c * |x|
            have ht : 0 ≤ t := by positivity
            have hneg_t : -c * |x| = -t := by simp [t]
            rw [hneg_t]
            have hexp_inv : Real.exp (-t) * (1 + t) ≤ 1 := by
              have := Real.add_one_le_exp t
              calc Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t :=
                    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have h1t : 0 < 1 + t := by linarith
            have hdiv : Real.exp (-t) ≤ 1 / (1 + t) := (le_div_iff₀ h1t).mpr hexp_inv
            have hpoly : 1 / (1 + t) ≤ 1 - t + t ^ 2 := by
              rw [div_le_iff₀ h1t]
              nlinarith [pow_nonneg ht 3]
            exact hdiv.trans hpoly
          simp only [abs_zero, mul_zero, Real.exp_zero, mul_one, zero_add, smul_eq_mul,
            Real.norm_eq_abs, abs_mul, abs_inv]
          have hdiff_nonneg : 0 ≤ |x| + c⁻¹ * Real.exp (-c * |x|) - c⁻¹ := by
            have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
            have hc1 : c⁻¹ * (1 - c * |x|) = c⁻¹ - |x| := by field_simp [hc.ne']
            linarith
          have hdiff_le : |x| + c⁻¹ * Real.exp (-c * |x|) - c⁻¹ ≤ c * |x| ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)
            have hc2 : c⁻¹ * (1 - c * |x| + (c * |x|) ^ 2) = c⁻¹ - |x| + c * |x| ^ 2 := by
              field_simp [hc.ne']
            linarith
          rw [abs_of_nonneg hdiff_nonneg]
          calc |x|⁻¹ * (|x| + c⁻¹ * Real.exp (-c * |x|) - c⁻¹)
              ≤ |x|⁻¹ * (c * |x| ^ 2) := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
            _ = c * |x| := by field_simp [habs_pos.ne']
        refine squeeze_zero_norm' (a := fun x : ℝ => c * |x|) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact hbd x (Set.mem_compl_singleton_iff.mp hx)
        · have hlim : Tendsto (fun x : ℝ => c * |x|) (𝓝 0) (nhds (c * |(0 : ℝ)|)) :=
            Continuous.tendsto (by fun_prop) 0
          simp only [abs_zero, mul_zero] at hlim
          exact hlim.mono_left nhdsWithin_le_nhds
      · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu0
        have heq : (fun x : ℝ => |x| + c⁻¹ * Real.exp (-c * |x|)) =ᶠ[𝓝 u]
            fun x => -x + c⁻¹ * Real.exp (c * x) := by
          filter_upwards [Iio_mem_nhds hneg] with x hx
          simp [abs_of_neg hx, mul_neg]
        have hd : HasDerivAt (fun x : ℝ => -x + c⁻¹ * Real.exp (c * x))
            (-(1 - Real.exp (c * u))) u := by
          have h1 : HasDerivAt (fun x : ℝ => c * x) c u := by
            simpa using (hasDerivAt_id u).const_mul c
          have h2 : HasDerivAt (fun x : ℝ => -x + c⁻¹ * Real.exp (c * x))
              (-1 + c⁻¹ * (Real.exp (c * u) * c)) u :=
            (hasDerivAt_id u).neg.add (h1.exp.const_mul c⁻¹)
          have hval : -1 + c⁻¹ * (Real.exp (c * u) * c) = -(1 - Real.exp (c * u)) := by
            field_simp [hc.ne']; ring
          rwa [hval] at h2
        have hnot : ¬ (0 ≤ u) := not_le.mpr hneg
        simpa [hnot] using hd.congr_of_eventuallyEq heq
  refine Monotone.convexOn_univ_of_deriv (fun u => (hderiv u).differentiableAt) ?_
  intro u v huv
  rw [(hderiv u).deriv, (hderiv v).deriv]
  split_ifs with hu hv hv
  · have : Real.exp (-c * v) ≤ Real.exp (-c * u) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · linarith
  · have h1 : Real.exp (c * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : Real.exp (-c * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · have : Real.exp (c * u) ≤ Real.exp (c * v) := Real.exp_le_exp.mpr (by nlinarith)
    linarith

private lemma sum_nat_succ_rpow_neg_three_halves_le_three :
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hstep : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      2 * ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) - (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) := fun n => by
    set a : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
    set b : ℝ := Real.sqrt ((n + 2 : ℕ) : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb2 : b ^ 2 = ((n + 2 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hdiff : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; push_cast; ring
    have hba : a < b := by nlinarith
    have hpow1 : (((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) = a⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
    have hpow2 : (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) = b⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
    have hpow3 : (((n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) = (b ^ 3)⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
        Real.rpow_mul (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
      norm_cast
    rw [hpow1, hpow2, hpow3]
    have h_id : 2 * (a⁻¹ - b⁻¹) = 2 / (a * b * (a + b)) := by
      have hba_ne : a + b ≠ 0 := by linarith
      have hnum : b - a = 1 / (a + b) := by rw [eq_div_iff hba_ne]; nlinarith
      field_simp [ha.ne', hb.ne', hba_ne]
      nlinarith
    rw [h_id, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      2 * ((((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) - (((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) =
      2 * (1 - (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) := fun N => by
    rw [← Finset.mul_sum]
    congr 1
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  refine summable_nat_succ_rpow_neg_three_halves.tsum_le_of_sum_range_le fun N => ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    have h0 : (((0 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by simp
    rw [h0]
    have hle_sum : ∑ k ∈ Finset.range N, (((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        ∑ k ∈ Finset.range N,
          2 * ((((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) - (((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) :=
      Finset.sum_le_sum fun k _ => hstep k
    rw [htele N] at hle_sum
    have hnonneg : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith

private lemma nn3D_one_idealMagnonDensity_zero_le {β : ℝ} (hβ : 100 ≤ β) :
    (nn3D 1 (by decide)).idealMagnonDensity β 0 ≤ 1 / 2 := by
  have hβ0 : 0 < β := by linarith
  have hser := (nn3D_one_ideal_series β 0 hβ0 le_rfl).1
  simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at hser
  rw [← hser.tsum_eq]
  have hle : ∑' n : ℕ, (nn3D 1 (by decide)).heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) ≤
      β ^ (-(3 / 2 : ℝ)) * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hser.summable
      (summable_nat_succ_rpow_neg_three_halves.mul_left _)
    have hb := (nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)).2.2
    rw [Real.mul_rpow (Nat.cast_nonneg _) hβ0.le] at hb
    linarith
  have hβ_pow : β ^ (-(3 / 2 : ℝ)) ≤ 1 / 100 := by
    have h100 : (100 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hβ (by norm_num)).trans h100
  have h3 := sum_nat_succ_rpow_neg_three_halves_le_three
  nlinarith [Real.rpow_nonneg hβ0.le (-(3 / 2 : ℝ))]

private lemma nn3D_one_hasDerivAt_neg_idealFreeEnergy {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    HasDerivAt (fun u : ℝ => -(nn3D 1 (by decide)).idealFreeEnergy β |u|)
      ((nn3D 1 (by decide)).spin - (nn3D 1 (by decide)).idealMagnonDensity β h) h := by
  set C := nn3D 1 (by decide)
  have hser_h := (nn3D_one_ideal_series β h hβ hh.le).1
  have hsum_dom : Summable (fun n : ℕ => Real.exp (-β * (h / 2)) ^ (n + 1)) := by
    have hr_lt1 : Real.exp (-β * (h / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left _).congr
      fun n => by rw [pow_succ']
  have hderiv_tsum : HasDerivAt
      (fun u : ℝ => ∑' n : ℕ,
        β⁻¹ * (Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (∑' n : ℕ, -(Real.exp (-β * h) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))) h := by
    refine hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℝ) (F := ℝ)
      (g := fun n u => β⁻¹ * (Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (g' := fun n u => -(Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)))
      (t := Set.Ioi (h / 2)) (y₀ := h) (y := h) (u := fun n => Real.exp (-β * (h / 2)) ^ (n + 1))
      hsum_dom isOpen_Ioi isPreconnected_Ioi ?_ ?_ (Set.mem_Ioi.mpr (by linarith)) ?_
      (Set.mem_Ioi.mpr (by linarith))
    · intro n u _
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-β * x)) (-β * Real.exp (-β * u)) u := by
        have := ((hasDerivAt_id u).const_mul (-β)).exp
        simpa [mul_comm] using this
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-β * x) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * Real.exp (-β * u) ^ n * (-β * Real.exp (-β * u))) u :=
        h1.pow (n + 1)
      have h3 := ((h2.div_const ((n + 1 : ℕ) : ℝ)).const_mul β⁻¹).mul_const
        (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      convert h3 using 1
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hβ.ne', hn0]
      rw [pow_succ]; ring
    · intro n u hu
      have hp_le1 := nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hp_le1.1.le)]
      calc Real.exp (-β * u) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
          ≤ Real.exp (-β * u) ^ (n + 1) * 1 :=
            mul_le_mul_of_nonneg_left hp_le1.2.1 (pow_nonneg (Real.exp_pos _).le _)
        _ = Real.exp (-β * u) ^ (n + 1) := mul_one _
        _ ≤ Real.exp (-β * (h / 2)) ^ (n + 1) :=
            pow_le_pow_left₀ (Real.exp_pos _).le
              (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hu])) _
    · exact ((nn3D_one_ideal_series β h hβ hh.le).2.summable.mul_left β⁻¹).congr fun n => by ring
  have hderiv_full : HasDerivAt
      (fun u : ℝ => -C.e₀ + C.spin * u +
        ∑' n : ℕ, β⁻¹ * (Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      (C.spin - C.idealMagnonDensity β h) h := by
    have hlin : HasDerivAt (fun u : ℝ => -C.e₀ + C.spin * u) C.spin h := by
      simpa [mul_one] using ((hasDerivAt_id h).const_mul C.spin).const_add (-C.e₀)
    have htot := hlin.add hderiv_tsum
    rw [tsum_neg, hser_h.tsum_eq] at htot
    change HasDerivAt (fun u : ℝ => -C.e₀ + C.spin * u +
        ∑' n : ℕ, β⁻¹ * (Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) (C.spin - C.idealMagnonDensity β h) h
    convert htot using 1
  refine hderiv_full.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hh] with u hu
  have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
  rw [abs_of_nonneg hu0]
  have hts := (nn3D_one_ideal_series β u hβ hu0).2.tsum_eq
  have hts' : ∑' n : ℕ, β⁻¹ * (Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
      C.e₀ - C.spin * u - C.idealFreeEnergy β u := by
    have hmul : (fun n : ℕ => β⁻¹ * (Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) =
        fun n => β⁻¹ * ((Real.exp (-β * u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := funext fun _ => by ring
    rw [hmul, tsum_mul_left]
    dsimp only [C]
    rw [hts]
    field_simp [hβ.ne']
  rw [hts']; ring

private noncomputable def thermodynamicWitness :
    ThermodynamicLeeYangModel 3 (nn3D 1 (by decide)) where
  β₀ := 100
  hβ₀_pos := by norm_num
  pressure := fun β h => -(nn3D 1 (by decide)).idealFreeEnergy β |h|
  hp_even := fun _ _ h => by simp [abs_neg]
  hp_convex_h := fun β hβ => by
    set C := nn3D 1 (by decide)
    have hβ0 : 0 < β := by linarith
    have hnsw := nn3D_one_idealMagnonDensity_zero_le hβ
    have hp_eq : ∀ u : ℝ, -C.idealFreeEnergy β |u| =
        (-C.e₀ + (C.spin - C.idealMagnonDensity β 0) * |u|) +
        ∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) *
          (|u| + ((((n + 1 : ℕ) : ℝ) * β)⁻¹ *
            Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |u|)))) := fun u => by
      have hser1 := (nn3D_one_ideal_series β 0 hβ0 le_rfl).1
      have hser2 := (nn3D_one_ideal_series β |u| hβ0 (abs_nonneg u)).2
      simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at hser1
      have hterm1 : HasSum (fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) * |u|)
          (C.idealMagnonDensity β 0 * |u|) := hser1.mul_right |u|
      have hterm2 : HasSum
          (fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) *
            ((((n + 1 : ℕ) : ℝ) * β)⁻¹ * Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |u|))))
          (C.e₀ - C.spin * |u| - C.idealFreeEnergy β |u|) := by
        have hdiv := hser2.mul_left β⁻¹
        have hcancel : β⁻¹ * (β * (C.e₀ - C.spin * |u| - C.idealFreeEnergy β |u|)) =
            C.e₀ - C.spin * |u| - C.idealFreeEnergy β |u| := by field_simp [hβ0.ne']
        rw [hcancel] at hdiv
        convert hdiv using 1
        funext n
        have hexp : Real.exp (-β * |u|) ^ (n + 1) =
            Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |u|)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hexp]; dsimp only [C]; field_simp [hβ0.ne']
      have hsum_add := hterm1.add hterm2
      have hts : ∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) *
          (|u| + ((((n + 1 : ℕ) : ℝ) * β)⁻¹ * Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |u|)))) =
          C.idealMagnonDensity β 0 * |u| + (C.e₀ - C.spin * |u| - C.idealFreeEnergy β |u|) := by
        simpa [mul_add] using hsum_add.tsum_eq
      rw [hts]; ring
    have hconv_tsum : ConvexOn ℝ Set.univ (fun u : ℝ =>
        ∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) *
          (|u| + ((((n + 1 : ℕ) : ℝ) * β)⁻¹ *
            Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |u|))))) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have hser_at : ∀ w : ℝ, Summable (fun n : ℕ =>
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) *
            (|w| + ((((n + 1 : ℕ) : ℝ) * β)⁻¹ *
              Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |w|))))) := fun w => by
        have h1 := ((nn3D_one_ideal_series β 0 hβ0 le_rfl).1).summable
        simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at h1
        have h2 := ((nn3D_one_ideal_series β |w| hβ0 (abs_nonneg w)).2).summable.mul_left β⁻¹
        have hadd := (h1.mul_right |w|).add h2
        convert hadd using 1
        funext n
        have hexp : Real.exp (-β * |w|) ^ (n + 1) =
            Real.exp (-((((n + 1 : ℕ) : ℝ) * β) * |w|)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hexp]; field_simp [hβ0.ne']; ring
      simp only [smul_eq_mul]
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((hser_at x).mul_left a)
        ((hser_at y).mul_left b)]
      refine Summable.tsum_le_tsum (fun n => ?_) (hser_at _)
        (((hser_at x).mul_left a).add ((hser_at y).mul_left b))
      have hcn := (convexOn_abs_add_exp_div (((n + 1 : ℕ) : ℝ) * β) (by positivity)).2
        (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hp_pos := (nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)).1.le
      simp only [smul_eq_mul] at hcn
      have hmul := mul_le_mul_of_nonneg_left hcn hp_pos
      dsimp only [C]
      have harg_eq : ∀ w : ℝ, -(((n + 1 : ℕ) : ℝ) * β) * |w| = -(((n + 1 : ℕ) : ℝ) * β * |w|) :=
        fun _ => by ring
      simp only [harg_eq] at hmul
      linarith
    have hconv_abs : ConvexOn ℝ Set.univ
        (fun u : ℝ => -C.e₀ + (C.spin - C.idealMagnonDensity β 0) * |u|) := by
      refine (convexOn_const (-C.e₀) convex_univ).add ?_
      have hc_nn : 0 ≤ C.spin - C.idealMagnonDensity β 0 := by
        dsimp only [C]; rw [nn3D_one_spin]; linarith
      exact (convexOn_univ_norm (E := ℝ)).smul hc_nn
    rw [show (fun u : ℝ => -C.idealFreeEnergy β |u|) = _ from funext hp_eq]
    exact hconv_abs.add hconv_tsum
  hp_convex_beta := by
    set C := nn3D 1 (by decide)
    have hbeta_eq : ∀ β : ℝ, 0 < β →
        β * (-C.idealFreeEnergy β |0|) =
          -β * C.e₀ + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ))⁻¹ *
            C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := fun β hβ => by
      have hser := (nn3D_one_ideal_series β 0 hβ le_rfl).2
      simp only [mul_zero, Real.exp_zero, one_pow, one_div] at hser
      have hts := hser.tsum_eq
      simp only [sub_zero] at hts
      dsimp only [C]
      rw [abs_zero]
      linarith
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : 0 < a * x + b * y := by
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy'
      · nlinarith
    simp only [smul_eq_mul]
    rw [hbeta_eq (a * x + b * y) hxy, hbeta_eq x hx, hbeta_eq y hy]
    have hser_at : ∀ β > 0, Summable (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ))⁻¹ * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := fun β hβ => by
      simpa [mul_zero, Real.exp_zero, one_pow, one_div] using
        (nn3D_one_ideal_series β 0 hβ le_rfl).2.summable
    have hbz_meas : MeasurableSet (brillouinZone 3) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hbz_compact : IsCompact (brillouinZone 3) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hconv_hk : ∀ n : ℕ,
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * (a * x + b * y)) ≤
          a * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * x) +
          b * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * y) := fun n => by
      simp only [FiniteRangeCoupling.heatKernelOrigin, C]
      have hpos_pref : (0 : ℝ) ≤ (2 * Real.pi) ^ (-((3 : ℕ) : ℝ)) := by positivity
      have hdisp_cont : Continuous (nn3D 1 (by decide)).dispersion := by
        unfold FiniteRangeCoupling.dispersion; fun_prop
      have hint : ∀ β : ℝ, IntegrableOn
          (fun k => Real.exp (-(((n + 1 : ℕ) : ℝ) * β) * (nn3D 1 (by decide)).dispersion k))
          (brillouinZone 3) volume := fun β =>
        (by fun_prop : Continuous fun k =>
          Real.exp (-(((n + 1 : ℕ) : ℝ) * β) * (nn3D 1 (by decide)).dispersion k)).continuousOn.integrableOn_compact
          hbz_compact
      have hpt : ∀ k ∈ brillouinZone 3,
          Real.exp (-(((n + 1 : ℕ) : ℝ) * (a * x + b * y)) * (nn3D 1 (by decide)).dispersion k) ≤
            a * Real.exp (-(((n + 1 : ℕ) : ℝ) * x) * (nn3D 1 (by decide)).dispersion k) +
            b * Real.exp (-(((n + 1 : ℕ) : ℝ) * y) * (nn3D 1 (by decide)).dispersion k) := fun k _ => by
        have hexp_conv := convexOn_exp.2
          (Set.mem_univ (-(((n + 1 : ℕ) : ℝ) * x) * (nn3D 1 (by decide)).dispersion k))
          (Set.mem_univ (-(((n + 1 : ℕ) : ℝ) * y) * (nn3D 1 (by decide)).dispersion k))
          ha hb hab
        simp only [smul_eq_mul] at hexp_conv
        have harg : a * (-(((n + 1 : ℕ) : ℝ) * x) * (nn3D 1 (by decide)).dispersion k) +
            b * (-(((n + 1 : ℕ) : ℝ) * y) * (nn3D 1 (by decide)).dispersion k) =
            -(((n + 1 : ℕ) : ℝ) * (a * x + b * y)) * (nn3D 1 (by decide)).dispersion k := by ring
        rw [harg] at hexp_conv
        exact hexp_conv
      have hadd_int : IntegrableOn
          (fun k => a * Real.exp (-(((n + 1 : ℕ) : ℝ) * x) * (nn3D 1 (by decide)).dispersion k) +
            b * Real.exp (-(((n + 1 : ℕ) : ℝ) * y) * (nn3D 1 (by decide)).dispersion k))
          (brillouinZone 3) volume :=
        ((hint x).const_mul a).add ((hint y).const_mul b)
      have hint_mono := setIntegral_mono_on (hint (a * x + b * y)) hadd_int hbz_meas hpt
      rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b),
        integral_const_mul, integral_const_mul] at hint_mono
      have hmul := mul_le_mul_of_nonneg_left hint_mono hpos_pref
      linarith
    have hts_le : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ))⁻¹ *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * (a * x + b * y)) ≤
        a * (∑' n : ℕ, (((n + 1 : ℕ) : ℝ))⁻¹ * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * x)) +
        b * (∑' n : ℕ, (((n + 1 : ℕ) : ℝ))⁻¹ * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * y)) := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add ((hser_at x hx).mul_left a) ((hser_at y hy).mul_left b)]
      refine Summable.tsum_le_tsum (fun n => ?_) (hser_at _ hxy)
        (((hser_at x hx).mul_left a).add ((hser_at y hy).mul_left b))
      have h := mul_le_mul_of_nonneg_left (hconv_hk n) (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
      linarith
    linarith
  hp_high_field := fun β hβ h hh => by
    set C := nn3D 1 (by decide)
    have hβ0 : 0 < β := by linarith
    have hser2 := (nn3D_one_ideal_series β h hβ0 hh).2
    have hser1 := (nn3D_one_ideal_series β 0 hβ0 le_rfl).1
    simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at hser1
    rw [abs_of_nonneg hh]
    have hrew : -C.idealFreeEnergy β h - C.spin * h + C.e₀ =
        β⁻¹ * (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) := by
      field_simp [hβ0.ne']; ring
    rw [hrew, ← hser2.tsum_eq]
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hβ0.le) (tsum_nonneg fun n => ?_)
      exact mul_nonneg (div_nonneg (pow_nonneg (Real.exp_pos _).le _) (Nat.cast_nonneg _))
        (nn3D_one_heatKernel_bounds (by positivity)).1.le
    · have hle_n : ∑' n : ℕ, (Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) ≤
          Real.exp (-β * h) * C.idealMagnonDensity β 0 := by
        rw [← hser1.tsum_eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n => ?_) hser2.summable (hser1.summable.mul_left _)
        have hpow : Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-β * h) := by
          have hz1 : Real.exp (-β * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hz0 : 0 < Real.exp (-β * h) := Real.exp_pos _
          calc Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
              ≤ Real.exp (-β * h) ^ (n + 1) / 1 :=
                div_le_div_of_nonneg_left (pow_nonneg hz0.le _) zero_lt_one (by norm_cast; omega)
            _ = Real.exp (-β * h) * Real.exp (-β * h) ^ n := by rw [div_one, pow_succ']
            _ ≤ Real.exp (-β * h) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ hz0.le hz1) hz0.le
            _ = Real.exp (-β * h) := mul_one _
        exact mul_le_mul_of_nonneg_right hpow
          (nn3D_one_heatKernel_bounds (by positivity)).1.le
      have hnsw := nn3D_one_idealMagnonDensity_zero_le hβ
      have hspin2 : 2 * C.spin = 1 := by dsimp only [C]; rw [nn3D_one_spin]; norm_num
      rw [hspin2]
      have hexp_pos := (Real.exp_pos (-β * h)).le
      have hmul := mul_le_mul_of_nonneg_left hle_n (inv_nonneg.mpr hβ0.le)
      calc β⁻¹ * ∑' n : ℕ, (Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
          ≤ β⁻¹ * (Real.exp (-β * h) * C.idealMagnonDensity β 0) := hmul
        _ ≤ β⁻¹ * (Real.exp (-β * h) * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hexp_pos)
              (inv_nonneg.mpr hβ0.le)
        _ = 1 / β * Real.exp (-β * h) := by ring
  pPlus := fun _ β h => -(nn3D 1 (by decide)).idealFreeEnergy β |h|
  dPlusAvg := fun _ β h => (nn3D 1 (by decide)).idealMagnonDensity β h
  hpPlus_cont := fun _ β hβ => by
    set C := nn3D 1 (by decide)
    have hser0 := ((nn3D_one_ideal_series β 0 hβ le_rfl).1).summable
    simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at hser0
    have hcont_tsum : ContinuousOn
        (fun h : ℝ => ∑' n : ℕ,
          (Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) (Set.Ici 0) := by
      refine continuousOn_tsum (u := fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
        (fun n => by fun_prop) hser0 fun n h hh => ?_
      have hp_nn := (nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)).1.le
      have hz_le1 : Real.exp (-β * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hh])
      have hfac : Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr ((pow_le_one₀ (Real.exp_pos _).le hz_le1).trans (by norm_cast; omega))
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg (Real.exp_pos _).le _) (Nat.cast_nonneg _)) hp_nn)]
      exact mul_le_of_le_one_left hp_nn hfac
    have hcont_rhs : ContinuousOn (fun h : ℝ => -C.e₀ + C.spin * h +
        β⁻¹ * ∑' n : ℕ, (Real.exp (-β * h) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) (Set.Ici 0) :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul hcont_tsum)
    refine hcont_rhs.congr fun h hh => ?_
    have hh' : 0 ≤ h := hh
    rw [abs_of_nonneg hh']
    have hts := (nn3D_one_ideal_series β h hβ hh').2.tsum_eq
    dsimp only [C]
    rw [hts]
    field_simp [hβ.ne']
    ring
  hpPlus_deriv := fun _ β h hβ hh => nn3D_one_hasDerivAt_neg_idealFreeEnergy hβ hh
  hdPlus_cont := fun _ β hβ => by
    set C := nn3D 1 (by decide)
    have hser0 := ((nn3D_one_ideal_series β 0 hβ le_rfl).1).summable
    simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at hser0
    have hcont_tsum : ContinuousOn
        (fun h : ℝ => ∑' n : ℕ,
          Real.exp (-β * h) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) (Set.Ici 0) := by
      refine continuousOn_tsum (u := fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
        (fun n => by fun_prop) hser0 fun n h hh => ?_
      have hp_nn := (nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)).1.le
      have hz_le1 : Real.exp (-β * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hh])
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hp_nn)]
      exact mul_le_of_le_one_left hp_nn (pow_le_one₀ (Real.exp_pos _).le hz_le1)
    refine hcont_tsum.congr fun h hh => ((nn3D_one_ideal_series β h hβ hh).1.tsum_eq).symm
  hpPlus_tendsto := fun _ _ _ _ => tendsto_const_nhds
  hdeep_comp := ⟨1, 1, zero_lt_one, zero_lt_one, fun β hβ => ⟨0, le_rfl, fun _ _ h _ => by
    simp only [sub_self, abs_zero, zero_div, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.exp_pos _).le)
      (Real.rpow_nonneg (by linarith) _)⟩⟩
  gHol := fun β z => (nn3D 1 (by decide)).shiftedSpinWaveSeries β z
  hgHol_diff := fun β hβ z hz => by
    set C := nn3D 1 (by decide)
    rw [Metric.mem_ball, dist_zero_right] at hz
    let r : ℝ := (1 + ‖z‖) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
    have hz_lt_r : ‖z‖ < r := by dsimp only [r]; linarith
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hdom : Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one 1
          (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt1)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left r⁻¹)
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_one]
        have : r⁻¹ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) = ((m + 1 : ℕ) : ℝ) * r ^ m := by
          rw [pow_succ']; field_simp [hr_pos.ne']
        linarith
    have hderiv : HasDerivAt (C.shiftedSpinWaveSeries β)
        (∑' n : ℕ, ((n : ℂ) * z ^ (n - 1)) * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)) z := by
      unfold FiniteRangeCoupling.shiftedSpinWaveSeries
      refine hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℂ) (F := ℂ)
        (g := fun n w => w ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ))
        (g' := fun n w => ((n : ℂ) * w ^ (n - 1)) * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ))
        (t := Metric.ball (0 : ℂ) r) (y₀ := z) (y := z) (u := fun n => (n : ℝ) * r ^ (n - 1))
        hdom Metric.isOpen_ball (convex_ball 0 r).isPreconnected ?_ ?_
        (by rw [Metric.mem_ball, dist_zero_right]; exact hz_lt_r) ?_
        (by rw [Metric.mem_ball, dist_zero_right]; exact hz_lt_r)
      · intro n w _
        exact (hasDerivAt_pow n w).mul_const _
      · intro n w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hb := nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hb.1.le]
        calc (n : ℝ) * ‖w‖ ^ (n - 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
            ≤ (n : ℝ) * ‖w‖ ^ (n - 1) * 1 :=
              mul_le_mul_of_nonneg_left hb.2.1 (by positivity)
          _ = (n : ℝ) * ‖w‖ ^ (n - 1) := mul_one _
          _ ≤ (n : ℝ) * r ^ (n - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (Nat.cast_nonneg _)
      · refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (summable_geometric_of_lt_one (norm_nonneg z) hz)
        have hb := nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.1.le]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) n) hb.2.1
    exact hderiv.differentiableAt.differentiableWithinAt
  hgHol_bound := fun β hβ z hz => by
    set C := nn3D 1 (by decide)
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hslot : (C.slotMult : ℝ) = 1 := by simp [C, nn3D, FiniteRangeCoupling.slotMult]
    rw [hslot]
    have hsum : Summable (fun n : ℕ => ‖z‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg z) hz
    have hterm : ∀ n : ℕ, ‖z ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)‖ ≤ ‖z‖ ^ n := fun n => by
      rw [norm_mul, norm_pow, Complex.norm_real]
      have hb := nn3D_one_heatKernel_bounds (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
      rw [Real.norm_of_nonneg hb.1.le]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) n) hb.2.1
    calc ‖C.shiftedSpinWaveSeries β z‖
        ≤ ∑' n : ℕ, ‖z ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)
      _ ≤ ∑' n : ℕ, ‖z‖ ^ n :=
          Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum) hsum
      _ = 1 / (1 - ‖z‖) := by rw [tsum_geometric_of_lt_one (norm_nonneg z) hz, one_div]
  hgHol_zero := fun β _ => by
    simp only [FiniteRangeCoupling.shiftedSpinWaveSeries]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  hgHol_real := fun β _ z _ _ => by
    set C := nn3D 1 (by decide)
    have hcast : C.shiftedSpinWaveSeries β (z : ℂ) =
        ((∑' n : ℕ, z ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) := by
      simp only [FiniteRangeCoupling.shiftedSpinWaveSeries]
      rw [Complex.ofReal_tsum]
      congr 1; funext n; push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  hgHol_pressure := fun β hβ h hh => by
    set C := nn3D 1 (by decide)
    have hser_h := (nn3D_one_ideal_series β h hβ hh.le).1
    have hg_eq : Real.exp (-β * h) * (C.shiftedSpinWaveSeries β ((Real.exp (-β * h) : ℝ) : ℂ)).re =
        C.idealMagnonDensity β h := by
      have hcast : C.shiftedSpinWaveSeries β ((Real.exp (-β * h) : ℝ) : ℂ) =
          ((∑' n : ℕ, Real.exp (-β * h) ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) := by
        simp only [FiniteRangeCoupling.shiftedSpinWaveSeries]
        rw [Complex.ofReal_tsum]
        congr 1; funext n; push_cast; rfl
      rw [hcast, Complex.ofReal_re, ← tsum_mul_left, ← hser_h.tsum_eq]
      congr 1; funext n; rw [pow_succ']; ring
    rw [hg_eq]
    exact nn3D_one_hasDerivAt_neg_idealFreeEnergy hβ hh

theorem nv_coupling_and_model_witnesses :
    let C := nn3D 1 (Nat.zero_lt_succ 0)
    Nonempty (DampedCapacityInputs 3 C) ∧
    Nonempty (ThermodynamicLeeYangModel 3 C) ∧
    Nonempty (SphericalKMSModel 3 C) ∧
    Nonempty (FiniteExposureData (Fin 2) 0 Unit) ∧
    cornerCounterexample3D.support.card = 6 :=
  ⟨⟨dampedCapacityWitness⟩, ⟨thermodynamicWitness⟩, ⟨sphericalKMSWitness⟩,
   ⟨finiteExposureWitness⟩, by decide⟩

end HeisenbergFerromagnet
