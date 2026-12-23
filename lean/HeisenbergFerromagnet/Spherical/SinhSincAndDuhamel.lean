-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import HeisenbergFerromagnet.Core.Basic

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Elementary Taylor bounds for `Real.exp`, `Real.sinh`, `Real.cosh`, `Complex.exp` -/

lemma real_exp_sub_taylor5 (u : ℝ) :
    |Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)| ≤ |u| ^ 5 * Real.exp |u| := by
  have htsum : HasSum (fun n : ℕ => u ^ n / (Nat.factorial n : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have htail := (hasSum_nat_add_iff' 5).mpr htsum
  have hsum5 : ∑ n ∈ Finset.range 5, u ^ n / (Nat.factorial n : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum5] at htail
  have hnorm_sum : Summable (fun k : ℕ => |u| ^ (k + 5) / (Nat.factorial (k + 5) : ℝ)) :=
    (summable_nat_add_iff 5).mpr (NormedSpace.expSeries_div_hasSum_exp |u|).summable
  have hle_tsum : |Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)| ≤
      ∑' k : ℕ, |u| ^ (k + 5) / (Nat.factorial (k + 5) : ℝ) := by
    rw [← htail.tsum_eq]
    have hnorm := norm_tsum_le_tsum_norm (f := fun k : ℕ => u ^ (k + 5) / (Nat.factorial (k + 5) : ℝ))
      (hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]))
    refine hnorm.trans (le_of_eq ?_)
    exact tsum_congr fun k => by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hterm : ∀ k : ℕ, |u| ^ (k + 5) / (Nat.factorial (k + 5) : ℝ) ≤
      |u| ^ 5 * (|u| ^ k / (Nat.factorial k : ℝ)) := fun k => by
    rw [pow_add, mul_comm (|u| ^ k) (|u| ^ 5), mul_div_assoc]
    gcongr
    omega
  have hdom : Summable (fun k : ℕ => |u| ^ 5 * (|u| ^ k / (Nat.factorial k : ℝ))) :=
    ((NormedSpace.expSeries_div_hasSum_exp |u|).summable).mul_left _
  calc |Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)|
      ≤ ∑' k : ℕ, |u| ^ (k + 5) / (Nat.factorial (k + 5) : ℝ) := hle_tsum
    _ ≤ ∑' k : ℕ, |u| ^ 5 * (|u| ^ k / (Nat.factorial k : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm hdom
    _ = |u| ^ 5 * ∑' k : ℕ, |u| ^ k / (Nat.factorial k : ℝ) := tsum_mul_left
    _ = |u| ^ 5 * Real.exp |u| := by
        rw [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp |u|).tsum_eq]

lemma real_sinh_taylor5 (u : ℝ) :
    |Real.sinh u - (u + u ^ 3 / 6)| ≤ |u| ^ 5 * Real.exp |u| := by
  have h1 := real_exp_sub_taylor5 u
  have h2 := real_exp_sub_taylor5 (-u)
  rw [abs_neg] at h2
  have heq : Real.sinh u - (u + u ^ 3 / 6) =
      ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)) -
       (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6 + (-u) ^ 4 / 24))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub
    (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24))
    (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6 + (-u) ^ 4 / 24))
  linarith

lemma real_cosh_taylor5 (u : ℝ) :
    |Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)| ≤ |u| ^ 5 * Real.exp |u| := by
  have h1 := real_exp_sub_taylor5 u
  have h2 := real_exp_sub_taylor5 (-u)
  rw [abs_neg] at h2
  have heq : Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24) =
      ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)) +
       (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6 + (-u) ^ 4 / 24))) / 2 := by
    rw [Real.cosh_eq]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le
    (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24))
    (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6 + (-u) ^ 4 / 24))
  linarith

lemma complex_exp_sub_taylor3 (z : ℂ) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := by
  have htsum : HasSum (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have htail := (hasSum_nat_add_iff' 3).mpr htsum
  have hsum3 : ∑ n ∈ Finset.range 3, z ^ n / (Nat.factorial n : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at htail
  have hnorm_sum : Summable (fun k : ℕ => ‖z‖ ^ (k + 3) / (Nat.factorial (k + 3) : ℝ)) :=
    (summable_nat_add_iff 3).mpr (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable
  have hle_tsum : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤
      ∑' k : ℕ, ‖z‖ ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) := by
    rw [← htail.tsum_eq]
    have hnorm := norm_tsum_le_tsum_norm (f := fun k : ℕ => z ^ (k + 3) / (Nat.factorial (k + 3) : ℂ))
      (hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [norm_div, norm_pow, Complex.norm_natCast]))
    refine hnorm.trans (le_of_eq ?_)
    exact tsum_congr fun k => by rw [norm_div, norm_pow, Complex.norm_natCast]
  have hterm : ∀ k : ℕ, ‖z‖ ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) ≤
      ‖z‖ ^ 3 * (‖z‖ ^ k / (Nat.factorial k : ℝ)) := fun k => by
    rw [pow_add, mul_comm (‖z‖ ^ k) (‖z‖ ^ 3), mul_div_assoc]
    gcongr
    omega
  have hdom : Summable (fun k : ℕ => ‖z‖ ^ 3 * (‖z‖ ^ k / (Nat.factorial k : ℝ))) :=
    ((NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable).mul_left _
  calc ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
      ≤ ∑' k : ℕ, ‖z‖ ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) := hle_tsum
    _ ≤ ∑' k : ℕ, ‖z‖ ^ 3 * (‖z‖ ^ k / (Nat.factorial k : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm hdom
    _ = ‖z‖ ^ 3 * ∑' k : ℕ, ‖z‖ ^ k / (Nat.factorial k : ℝ) := tsum_mul_left
    _ = ‖z‖ ^ 3 * Real.exp ‖z‖ := by
        rw [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp ‖z‖).tsum_eq]

private lemma real_sinh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rw [Real.sinh_eq]
  intro h
  have hsub : Real.exp x = Real.exp (-x) :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)
  have heq : x = -x := Real.exp_injective hsub
  exact hx (by linarith)

private lemma real_one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

/-! ### Part 2: `sinhSinc m`, integral formula, zeros, simple zeros, and Langevin limits -/

lemma sinhSinc_hasDerivAt_zero {m : ℝ} (hm : 0 < m) :
    HasDerivAt (sinhSinc m) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ t : ℂ, t ≠ 0 →
      ‖t⁻¹ • (sinhSinc m (0 + t) - sinhSinc m 0)‖ ≤ m ^ 2 * ‖t‖ * Real.exp (m * ‖t‖) := by
    intro t ht
    rw [zero_add, smul_eq_mul]
    have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht
    have hdiff : t⁻¹ * (sinhSinc m t - sinhSinc m 0) =
        (Complex.sinh ((m : ℂ) * t) - (m : ℂ) * t) / ((m : ℂ) * t ^ 2) := by
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      simp only [sinhSinc, ht, ↓reduceIte]
      field_simp [ht, hmC]
    rw [hdiff, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have hsinh_bd : ‖Complex.sinh ((m : ℂ) * t) - (m : ℂ) * t‖ ≤
        (m * ‖t‖) ^ 3 * Real.exp (m * ‖t‖) := by
      have heq : Complex.sinh ((m : ℂ) * t) - (m : ℂ) * t =
          ((Complex.exp ((m : ℂ) * t) - (1 + (m : ℂ) * t + ((m : ℂ) * t) ^ 2 / 2)) -
           (Complex.exp (-((m : ℂ) * t)) - (1 + (-((m : ℂ) * t)) + (-((m : ℂ) * t)) ^ 2 / 2))) / 2 := by
        rw [Complex.sinh]; ring
      rw [heq, norm_div, Complex.norm_ofNat]
      have h1 := complex_exp_sub_taylor3 ((m : ℂ) * t)
      have h2 := complex_exp_sub_taylor3 (-((m : ℂ) * t))
      rw [norm_neg] at h2
      have hnorm_mt : ‖(m : ℂ) * t‖ = m * ‖t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
      rw [hnorm_mt] at h1 h2
      have htri := norm_sub_le
        (Complex.exp ((m : ℂ) * t) - (1 + (m : ℂ) * t + ((m : ℂ) * t) ^ 2 / 2))
        (Complex.exp (-((m : ℂ) * t)) - (1 + (-((m : ℂ) * t)) + (-((m : ℂ) * t)) ^ 2 / 2))
      linarith
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    calc ‖Complex.sinh ((m : ℂ) * t) - (m : ℂ) * t‖ / (m * ‖t‖ ^ 2)
        ≤ ((m * ‖t‖) ^ 3 * Real.exp (m * ‖t‖)) / (m * ‖t‖ ^ 2) :=
          div_le_div_of_nonneg_right hsinh_bd (by positivity)
      _ = m ^ 2 * ‖t‖ * Real.exp (m * ‖t‖) := by field_simp [hm.ne', ht_pos.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℂ => m ^ 2 * ‖t‖ * Real.exp (m * ‖t‖)) (𝓝[≠] 0) (nhds 0) := by
    have hcont : Continuous (fun t : ℂ => m ^ 2 * ‖t‖ * Real.exp (m * ‖t‖)) :=
      (continuous_const.mul continuous_norm).mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hbound t ht

lemma sinhSinc_hasDerivAt_ne_zero {m : ℝ} (hm : 0 < m) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (sinhSinc m)
      ((Complex.cosh ((m : ℂ) * t) * ((m : ℂ) * t) - Complex.sinh ((m : ℂ) * t)) /
        ((m : ℂ) * t ^ 2)) t := by
  have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht
  have hd_num : HasDerivAt (fun u : ℂ => Complex.sinh ((m : ℂ) * u))
      (Complex.cosh ((m : ℂ) * t) * (m : ℂ)) t := by
    have h1 := Complex.hasDerivAt_sinh ((m : ℂ) * t)
    have h2 : HasDerivAt (fun u : ℂ => (m : ℂ) * u) (m : ℂ) t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℂ)
    exact h1.comp t h2
  have hd_den : HasDerivAt (fun u : ℂ => (m : ℂ) * u) (m : ℂ) t := by
    simpa using (hasDerivAt_id t).const_mul (m : ℂ)
  have hd_q := hd_num.div hd_den hmt
  have hval : (Complex.cosh ((m : ℂ) * t) * (m : ℂ) * ((m : ℂ) * t) -
        Complex.sinh ((m : ℂ) * t) * (m : ℂ)) / ((m : ℂ) * t) ^ 2 =
      (Complex.cosh ((m : ℂ) * t) * ((m : ℂ) * t) - Complex.sinh ((m : ℂ) * t)) /
        ((m : ℂ) * t ^ 2) := by
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', ht]
  rw [hval] at hd_q
  refine hd_q.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with u hu
  simp [sinhSinc, hu]

lemma sinhSinc_differentiable {m : ℝ} (hm : 0 < m) : Differentiable ℂ (sinhSinc m) := by
  intro t
  by_cases ht : t = 0
  · subst ht; exact (sinhSinc_hasDerivAt_zero hm).differentiableAt
  · exact (sinhSinc_hasDerivAt_ne_zero hm ht).differentiableAt

lemma sinhSinc_eq_integral {m : ℝ} (hm : 0 < m) (t : ℂ) :
    sinhSinc m t = (1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1, Complex.exp ((m : ℂ) * t * (y : ℂ)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  by_cases ht : t = 0
  · subst ht
    simp [sinhSinc]
    norm_num
  · have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht
    let F : ℝ → ℂ := fun y => Complex.exp ((m : ℂ) * t * (y : ℂ)) / ((m : ℂ) * t)
    have hF_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F (Complex.exp ((m : ℂ) * t * (y : ℂ))) y := fun y _ => by
      have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * t * (x : ℂ)) ((m : ℂ) * t) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul ((m : ℂ) * t)
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((m : ℂ) * t * (x : ℂ)))
          (Complex.exp ((m : ℂ) * t * (y : ℂ)) * ((m : ℂ) * t)) y :=
        (Complex.hasDerivAt_exp _).comp y h1
      simpa [F, mul_div_cancel_right₀ _ hmt] using h2.div_const ((m : ℂ) * t)
    have hint : IntervalIntegrable (fun y : ℝ => Complex.exp ((m : ℂ) * t * (y : ℂ))) volume (-1) 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    simp only [F, sinhSinc, ht, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg,
      Complex.sinh]
    field_simp [hmt]

lemma sinhSinc_eq_zero_iff {m : ℝ} (hm : 0 < m) (t : ℂ) :
    sinhSinc m t = 0 ↔ ∃ j : ℤ, j ≠ 0 ∧ t = Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · subst ht
    simp only [sinhSinc, ↓reduceIte, one_ne_zero, false_iff]
    rintro ⟨j, hj, heq⟩
    have h1 : ((Real.pi * (j : ℝ) / m : ℝ) : ℂ) = 0 := by
      have := congr_arg (fun w => -Complex.I * w) heq
      simpa [mul_assoc] using this.symm
    have h2 : Real.pi * (j : ℝ) / m = 0 := Complex.ofReal_eq_zero.mp h1
    have h3 : Real.pi * (j : ℝ) = 0 := (div_eq_zero_iff.mp h2).resolve_right hm.ne'
    have h4 : (j : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_left Real.pi_ne_zero
    exact hj (Int.cast_eq_zero.mp h4)
  · have hmt : (m : ℂ) * t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') ht
    simp only [sinhSinc, ht, ↓reduceIte, div_eq_zero_iff, hmt, or_false]
    constructor
    · intro hsinh
      have hexp : Complex.exp (2 * ((m : ℂ) * t)) = 1 := by
        rw [Complex.sinh] at hsinh
        have hsub : Complex.exp ((m : ℂ) * t) = Complex.exp (-((m : ℂ) * t)) :=
          sub_eq_zero.mp ((div_eq_zero_iff.mp hsinh).resolve_right two_ne_zero)
        calc Complex.exp (2 * ((m : ℂ) * t))
            = Complex.exp ((m : ℂ) * t + (m : ℂ) * t) := by ring_nf
          _ = Complex.exp ((m : ℂ) * t) * Complex.exp ((m : ℂ) * t) := Complex.exp_add _ _
          _ = Complex.exp (-((m : ℂ) * t)) * Complex.exp ((m : ℂ) * t) := by rw [hsub]
          _ = Complex.exp (-((m : ℂ) * t) + (m : ℂ) * t) := (Complex.exp_add _ _).symm
          _ = 1 := by simp
      rcases Complex.exp_eq_one_iff.mp hexp with ⟨j, hj⟩
      have hj0 : j ≠ 0 := by
        intro h0; subst h0; simp at hj
        exact hmt (by simpa [mul_assoc] using hj)
      refine ⟨j, hj0, ?_⟩
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have h2m : 2 * (m : ℂ) * t = 2 * Real.pi * Complex.I * (j : ℂ) := by
        linear_combination hj
      have ht_eq : t = Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ) := by
        push_cast
        have : (m : ℂ) * t = (Real.pi : ℂ) * Complex.I * (j : ℂ) := by
          apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
          linear_combination h2m
        field_simp [hmC]
        linear_combination this
      exact ht_eq
    · rintro ⟨j, _, rfl⟩
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have harg : (m : ℂ) * (Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)) =
          (((j : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp [hmC]
      rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_int_mul_pi,
        Complex.ofReal_zero, zero_mul]

lemma sinhSinc_deriv_at_zero_ne_zero {m : ℝ} (hm : 0 < m) {j : ℤ} (hj : j ≠ 0) :
    deriv (sinhSinc m) (Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)) ≠ 0 := by
  let t₀ : ℂ := Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have ht₀ : t₀ ≠ 0 := by
    intro h0
    have h1 : ((Real.pi * (j : ℝ) / m : ℝ) : ℂ) = 0 := by
      have := congr_arg (fun w => -Complex.I * w) h0
      simpa [t₀, mul_assoc] using this
    have h2 : Real.pi * (j : ℝ) / m = 0 := Complex.ofReal_eq_zero.mp h1
    have h3 : Real.pi * (j : ℝ) = 0 := (div_eq_zero_iff.mp h2).resolve_right hm.ne'
    exact hj (Int.cast_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left Real.pi_ne_zero))
  rw [(sinhSinc_hasDerivAt_ne_zero hm ht₀).deriv]
  have harg : (m : ℂ) * t₀ = (((j : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    dsimp [t₀]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hmC]
  have hsinh : Complex.sinh ((m : ℂ) * t₀) = 0 := by
    rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_int_mul_pi,
      Complex.ofReal_zero, zero_mul]
  have hcosh : Complex.cosh ((m : ℂ) * t₀) ≠ 0 := by
    rw [harg, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
    intro h0
    have h1 : ((-1 : ℝ) ^ j) = 0 := Complex.ofReal_eq_zero.mp h0
    exact (zpow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0)) h1
  rw [hsinh, sub_zero]
  exact div_ne_zero (mul_ne_zero hcosh (mul_ne_zero hmC ht₀)) (mul_ne_zero hmC (pow_ne_zero 2 ht₀))

lemma sinhSinc_re_real {m : ℝ} (ξ : ℝ) :
    (sinhSinc m (ξ : ℂ)).re = if ξ = 0 then 1 else Real.sinh (m * ξ) / (m * ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [sinhSinc]
  · have hC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    simp only [sinhSinc, hC, hξ, ↓reduceIte]
    have h1 : Complex.sinh ((m : ℂ) * (ξ : ℂ)) / ((m : ℂ) * (ξ : ℂ)) =
        ((Real.sinh (m * ξ) / (m * ξ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_div]
    rw [h1, Complex.ofReal_re]

lemma sinhSinc_re_ge_one {m : ℝ} (hm : 0 < m) (ξ : ℝ) :
    1 ≤ (sinhSinc m (ξ : ℂ)).re := by
  rw [sinhSinc_re_real]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, ↓reduceIte]
    have haux : ∀ x : ℝ, 0 < x → x ≤ Real.sinh x := fun x hx => by
      have hmono : MonotoneOn (fun u : ℝ => Real.sinh u - u) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_sinh.sub continuous_id).continuousOn
          ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
          fun u _ => by
            have hd : HasDerivAt (fun v : ℝ => Real.sinh v - v) (Real.cosh u - 1) u :=
              (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
            rw [hd.deriv]
            linarith [real_one_le_cosh u]
      have hge := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hx.le) hx.le
      simp only [Real.sinh_zero, sub_zero] at hge
      linarith
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · have hu : 0 < -(m * ξ) := by nlinarith
      rw [show Real.sinh (m * ξ) / (m * ξ) = Real.sinh (-(m * ξ)) / (-(m * ξ)) by
        rw [Real.sinh_neg]; ring]
      exact (one_le_div hu).mpr (haux (-(m * ξ)) hu)
    · have hu : 0 < m * ξ := mul_pos hm hpos
      exact (one_le_div hu).mpr (haux (m * ξ) hu)

lemma sinhSinc_langevin_derivs {m : ℝ} (hm : 0 < m) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (fun x : ℝ => (sinhSinc m (x : ℂ)).re) ξ / (sinhSinc m (ξ : ℂ)).re = langevinMag m ξ ∧
    deriv (langevinMag m) ξ = langevinSusc m ξ := by
  have hmξ : m * ξ ≠ 0 := mul_ne_zero hm.ne' hξ
  have hsinh_ne : Real.sinh (m * ξ) ≠ 0 := real_sinh_ne_zero hmξ
  constructor
  · have hd_num : HasDerivAt (fun x : ℝ => Real.sinh (m * x)) (Real.cosh (m * ξ) * m) ξ := by
      have h1 := Real.hasDerivAt_sinh (m * ξ)
      have h2 : HasDerivAt (fun x : ℝ => m * x) m ξ := by simpa using (hasDerivAt_id ξ).const_mul m
      exact h1.comp ξ h2
    have hd_den : HasDerivAt (fun x : ℝ => m * x) m ξ := by simpa using (hasDerivAt_id ξ).const_mul m
    have hd_q := hd_num.div hd_den hmξ
    have hd_re : HasDerivAt (fun x : ℝ => (sinhSinc m (x : ℂ)).re)
        ((Real.cosh (m * ξ) * m * (m * ξ) - Real.sinh (m * ξ) * m) / (m * ξ) ^ 2) ξ := by
      refine hd_q.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hξ] with x hx
      simp [sinhSinc_re_real, hx]
    rw [hd_re.deriv, sinhSinc_re_real, langevinMag]
    simp only [hξ, ↓reduceIte]
    field_simp [hm.ne', hξ, hsinh_ne]
  · have hd_c : HasDerivAt (fun x : ℝ => Real.cosh (m * x)) (Real.sinh (m * ξ) * m) ξ := by
      have h1 := Real.hasDerivAt_cosh (m * ξ)
      have h2 : HasDerivAt (fun x : ℝ => m * x) m ξ := by simpa using (hasDerivAt_id ξ).const_mul m
      exact h1.comp ξ h2
    have hd_s : HasDerivAt (fun x : ℝ => Real.sinh (m * x)) (Real.cosh (m * ξ) * m) ξ := by
      have h1 := Real.hasDerivAt_sinh (m * ξ)
      have h2 : HasDerivAt (fun x : ℝ => m * x) m ξ := by simpa using (hasDerivAt_id ξ).const_mul m
      exact h1.comp ξ h2
    have hd_q := (hd_c.div hd_s hsinh_ne).const_mul m
    have hd_inv : HasDerivAt (fun x : ℝ => x⁻¹) (-(ξ ^ 2)⁻¹) ξ := hasDerivAt_inv hξ
    have hd_sub := hd_q.sub hd_inv
    have hd_mag : HasDerivAt (langevinMag m)
        (m * ((Real.sinh (m * ξ) * m * Real.sinh (m * ξ) -
          Real.cosh (m * ξ) * (Real.cosh (m * ξ) * m)) / Real.sinh (m * ξ) ^ 2) - -(ξ ^ 2)⁻¹) ξ := by
      refine hd_sub.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hξ] with x hx
      simp [langevinMag, hx]
    rw [hd_mag.deriv, langevinSusc]
    simp only [hξ, ↓reduceIte]
    have hcs : Real.cosh (m * ξ) ^ 2 - Real.sinh (m * ξ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hnum_id : m * (Real.sinh (m * ξ) * m * Real.sinh (m * ξ) -
        Real.cosh (m * ξ) * (Real.cosh (m * ξ) * m)) = -m ^ 2 := by
      linear_combination -m ^ 2 * hcs
    rw [mul_div_assoc', hnum_id]
    ring

lemma langevinMag_tendsto_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (langevinMag m) (𝓝 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  -- For `|ξ| ≤ min (1 / (2 * m)) (ε / (m^2 * 10 + 1))`, `|langevinMag m ξ| < ε`.
  let δ : ℝ := min (1 / (2 * m)) (ε / (2 * m ^ 2 * Real.exp 1 + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ξ hξ => ?_⟩
  rw [Real.dist_eq, sub_zero] at hξ ⊢
  by_cases h0 : ξ = 0
  · rw [h0, langevinMag]; simp [hε]
  · simp only [langevinMag, h0, ↓reduceIte]
    set u : ℝ := m * ξ
    have hu_ne : u ≠ 0 := mul_ne_zero hm.ne' h0
    have hu_abs : |u| < 1 / 2 := by
      have h1 : |ξ| < 1 / (2 * m) := lt_of_lt_of_le hξ (min_le_left _ _)
      rw [abs_mul, abs_of_pos hm]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp h1
      linarith
    have hu_le1 : |u| ≤ 1 := by linarith
    have hexp_le : Real.exp |u| ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le1
    have hsinh_t := real_sinh_taylor5 u
    have hcosh_t := real_cosh_taylor5 u
    -- Lower bound `|sinh u| ≥ |u|`:
    have hsinh_lb : |u| ≤ |Real.sinh u| := by
      have h1 := sinhSinc_re_ge_one hm ξ
      rw [sinhSinc_re_real] at h1
      simp only [h0, ↓reduceIte] at h1
      have h2 : |Real.sinh u / u| = |Real.sinh u| / |u| := abs_div _ _
      have hpos : 0 < |u| := abs_pos.mpr hu_ne
      have hge1 : 1 ≤ |Real.sinh u| / |u| := by
        rw [← h2]; exact h1.trans (le_abs_self _)
      exact (one_le_div hpos).mp hge1
    -- Bound numerator `|u * cosh u - sinh u|`:
    have hnum_eq : u * Real.cosh u - Real.sinh u =
        u * (Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)) -
        (Real.sinh u - (u + u ^ 3 / 6)) + (u ^ 3 / 3 + u ^ 5 / 24) := by ring
    have hnum_bd : |u * Real.cosh u - Real.sinh u| ≤ 2 * |u| ^ 3 * Real.exp 1 := by
      have h1 : |u * (Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24))| ≤ |u| ^ 6 * Real.exp 1 := by
        rw [abs_mul]
        calc |u| * |Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)|
            ≤ |u| * (|u| ^ 5 * Real.exp |u|) := mul_le_mul_of_nonneg_left hcosh_t (abs_nonneg _)
          _ ≤ |u| * (|u| ^ 5 * Real.exp 1) := by gcongr
          _ = |u| ^ 6 * Real.exp 1 := by ring
      have h2 : |Real.sinh u - (u + u ^ 3 / 6)| ≤ |u| ^ 5 * Real.exp 1 :=
        hsinh_t.trans (by gcongr)
      have h3 : |u ^ 3 / 3 + u ^ 5 / 24| ≤ |u| ^ 3 * (1 / 3 + 1 / 24) := by
        have htri := abs_add_le (u ^ 3 / 3) (u ^ 5 / 24)
        rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 24)] at htri
        have h53 : |u| ^ 5 ≤ |u| ^ 3 := by
          have : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
          nlinarith [pow_nonneg (abs_nonneg u) 3]
        linarith
      have h6_half : |u| ^ 6 ≤ |u| ^ 3 / 8 := by
        have hsq : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg u]
        have h3' : |u| ^ 3 ≤ 1 / 8 := by nlinarith [abs_nonneg u]
        nlinarith [pow_nonneg (abs_nonneg u) 3]
      have h5_q : |u| ^ 5 ≤ |u| ^ 3 / 4 := by
        have hsq : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg u]
        nlinarith [pow_nonneg (abs_nonneg u) 3]
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have htri1 := abs_add_le
        (u * (Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)) - (Real.sinh u - (u + u ^ 3 / 6)))
        (u ^ 3 / 3 + u ^ 5 / 24)
      have htri2 := abs_sub
        (u * (Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)))
        (Real.sinh u - (u + u ^ 3 / 6))
      rw [hnum_eq]
      nlinarith [pow_nonneg (abs_nonneg u) 3, Real.exp_pos 1]
    have hrew : m * (Real.cosh u / Real.sinh u) - ξ⁻¹ =
        (u * Real.cosh u - Real.sinh u) / (ξ * Real.sinh u) := by
      have hs : Real.sinh u ≠ 0 := real_sinh_ne_zero hu_ne
      dsimp only [u]; field_simp [h0, hs]
    rw [hrew, abs_div, abs_mul]
    have hden_lb : |ξ| * |u| ≤ |ξ| * |Real.sinh u| :=
      mul_le_mul_of_nonneg_left hsinh_lb (abs_nonneg _)
    have hden_pos : 0 < |ξ| * |u| := mul_pos (abs_pos.mpr h0) (abs_pos.mpr hu_ne)
    calc |u * Real.cosh u - Real.sinh u| / (|ξ| * |Real.sinh u|)
        ≤ (2 * |u| ^ 3 * Real.exp 1) / (|ξ| * |u|) :=
          div_le_div₀ (by positivity) hnum_bd hden_pos hden_lb
      _ = 2 * m ^ 2 * Real.exp 1 * |ξ| := by
          have hu_eq : |u| = m * |ξ| := by rw [abs_mul, abs_of_pos hm]
          rw [hu_eq]
          have hξ_pos : 0 < |ξ| := abs_pos.mpr h0
          field_simp [hm.ne', hξ_pos.ne']
      _ < ε := by
          have hξ_lt : |ξ| < ε / (2 * m ^ 2 * Real.exp 1 + 1) :=
            lt_of_lt_of_le hξ (min_le_right _ _)
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * m ^ 2 * Real.exp 1 + 1)).mp hξ_lt
          nlinarith [abs_nonneg ξ]

lemma langevinSusc_tendsto_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (langevinSusc m) (𝓝 0) (nhds (m ^ 2 / 3)) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let C_s : ℝ := 20 * m ^ 4 * (Real.exp 1) ^ 2 + 1
  let δ : ℝ := min (1 / (2 * m)) (Real.sqrt (ε / C_s))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ξ hξ => ?_⟩
  rw [Real.dist_eq, sub_zero] at hξ
  rw [Real.dist_eq]
  by_cases h0 : ξ = 0
  · rw [h0, langevinSusc]; simp [hε]
  · simp only [langevinSusc, h0, ↓reduceIte]
    set u : ℝ := m * ξ
    have hu_ne : u ≠ 0 := mul_ne_zero hm.ne' h0
    have hu_abs : |u| < 1 / 2 := by
      have h1 : |ξ| < 1 / (2 * m) := lt_of_lt_of_le hξ (min_le_left _ _)
      rw [abs_mul, abs_of_pos hm]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp h1
      linarith
    have hu_le1 : |u| ≤ 1 := by linarith
    have hexp_le : Real.exp |u| ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le1
    have hsinh_t := real_sinh_taylor5 u
    have hsinh_lb : |u| ≤ |Real.sinh u| := by
      have h1 := sinhSinc_re_ge_one hm ξ
      rw [sinhSinc_re_real] at h1
      simp only [h0, ↓reduceIte] at h1
      have hpos : 0 < |u| := abs_pos.mpr hu_ne
      have hge1 : 1 ≤ |Real.sinh u| / |u| := by
        rw [← abs_div]; exact h1.trans (le_abs_self _)
      exact (one_le_div hpos).mp hge1
    -- Write `ξ⁻² - m² / sinh²(u) - m²/3 = m² * ((3 (sinh² u - u²) - u² sinh² u) / (3 u² sinh² u))`!
    have hs_ne : Real.sinh u ≠ 0 := real_sinh_ne_zero hu_ne
    have hrew : (ξ ^ 2)⁻¹ - m ^ 2 / Real.sinh u ^ 2 - m ^ 2 / 3 =
        m ^ 2 * ((3 * (Real.sinh u ^ 2 - u ^ 2) - u ^ 2 * Real.sinh u ^ 2) /
          (3 * u ^ 2 * Real.sinh u ^ 2)) := by
      have hu_def : u = m * ξ := rfl
      rw [hu_def]
      field_simp [hm.ne', h0, hs_ne]
    -- Set `r := Real.sinh u - (u + u^3/6)`, so `|r| ≤ |u|^5 * exp 1`.
    set r : ℝ := Real.sinh u - (u + u ^ 3 / 6)
    have hr_bd : |r| ≤ |u| ^ 5 * Real.exp 1 := hsinh_t.trans (by gcongr)
    have hsinh_eq : Real.sinh u = u + u ^ 3 / 6 + r := by dsimp [r]; ring
    -- Expand `3 (sinh^2 u - u^2) - u^2 sinh^2 u` in `u` and `r`:
    have hnum_eq : 3 * (Real.sinh u ^ 2 - u ^ 2) - u ^ 2 * Real.sinh u ^ 2 =
        -(1 / 4 : ℝ) * u ^ 6 - (1 / 36 : ℝ) * u ^ 8 +
        r * ((6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5) + r * (3 - u ^ 2)) := by
      rw [hsinh_eq]; ring
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hu_sq : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg u]
    have hu_4 : |u| ^ 4 ≤ 1 / 16 := by nlinarith
    have hu_8_6 : |u| ^ 8 ≤ |u| ^ 6 := by
      calc |u| ^ 8 = |u| ^ 6 * |u| ^ 2 := by ring
        _ ≤ |u| ^ 6 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = |u| ^ 6 := mul_one _
    have hr_u6 : |r * ((6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5) + r * (3 - u ^ 2))| ≤
        20 * |u| ^ 6 * (Real.exp 1) ^ 2 := by
      rw [abs_mul]
      have hfac1 : |6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5| ≤ 10 * |u| := by
        have h1 : 6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5 =
            u * (6 - u ^ 2 - (1 / 3 : ℝ) * u ^ 4) := by ring
        rw [h1, abs_mul]
        have h2 : |6 - u ^ 2 - (1 / 3 : ℝ) * u ^ 4| ≤ 10 := by
          rw [abs_le]
          have hsq : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 / 4 := ⟨sq_nonneg u, by rw [← sq_abs]; exact hu_sq⟩
          have h4 : 0 ≤ u ^ 4 ∧ u ^ 4 ≤ 1 / 16 := ⟨by positivity, by
            rw [show u ^ 4 = |u| ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
            exact hu_4⟩
          constructor <;> linarith
        exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (mul_comm _ _)
      have hfac2 : |r * (3 - u ^ 2)| ≤ 3 * |u| * Real.exp 1 := by
        rw [abs_mul]
        have h3 : |3 - u ^ 2| ≤ 3 := by
          rw [abs_le]
          have hsq : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 / 4 := ⟨sq_nonneg u, by rw [← sq_abs]; exact hu_sq⟩
          constructor <;> linarith
        have hr1 : |r| ≤ |u| * Real.exp 1 := by
          have h51 : |u| ^ 5 ≤ |u| := by
            calc |u| ^ 5 = |u| * |u| ^ 4 := by ring
              _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
              _ = |u| := mul_one _
          exact hr_bd.trans (mul_le_mul_of_nonneg_right h51 (Real.exp_pos 1).le)
        calc |r| * |3 - u ^ 2| ≤ (|u| * Real.exp 1) * 3 := mul_le_mul hr1 h3 (abs_nonneg _) (by positivity)
          _ = 3 * |u| * Real.exp 1 := by ring
      have hfac : |(6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5) + r * (3 - u ^ 2)| ≤
          13 * |u| * Real.exp 1 := by
        have htri := abs_add_le (6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5) (r * (3 - u ^ 2))
        have h10e : 10 * |u| ≤ 10 * |u| * Real.exp 1 := by nlinarith [abs_nonneg u]
        linarith
      calc |r| * |(6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5) + r * (3 - u ^ 2)|
          ≤ (|u| ^ 5 * Real.exp 1) * (13 * |u| * Real.exp 1) :=
            mul_le_mul hr_bd hfac (abs_nonneg _) (by positivity)
        _ = 13 * (|u| ^ 6 * (Real.exp 1) ^ 2) := by ring
        _ ≤ 20 * (|u| ^ 6 * (Real.exp 1) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 20 * |u| ^ 6 * (Real.exp 1) ^ 2 := by ring
    have hnum_bd : |3 * (Real.sinh u ^ 2 - u ^ 2) - u ^ 2 * Real.sinh u ^ 2| ≤
        21 * |u| ^ 6 * (Real.exp 1) ^ 2 := by
      rw [hnum_eq]
      have h1 : |-(1 / 4 : ℝ) * u ^ 6 - (1 / 36 : ℝ) * u ^ 8| ≤ |u| ^ 6 := by
        have htri := abs_sub (-(1 / 4 : ℝ) * u ^ 6) ((1 / 36 : ℝ) * u ^ 8)
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 36)] at htri
        linarith [pow_nonneg (abs_nonneg u) 6, hu_8_6]
      have htri := abs_add_le (-(1 / 4 : ℝ) * u ^ 6 - (1 / 36 : ℝ) * u ^ 8)
        (r * ((6 * u + u ^ 3 - 2 * u ^ 3 - (1 / 3 : ℝ) * u ^ 5) + r * (3 - u ^ 2)))
      have he2 : 1 ≤ (Real.exp 1) ^ 2 := by nlinarith
      have h1e : |u| ^ 6 ≤ |u| ^ 6 * (Real.exp 1) ^ 2 :=
        le_mul_of_one_le_right (by positivity) he2
      linarith
    rw [hrew, abs_mul, abs_div, abs_of_nonneg (sq_nonneg m), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_pow]
    have hden_lb : 3 * |u| ^ 4 ≤ 3 * |u| ^ 2 * |Real.sinh u| ^ 2 := by
      have hsq : |u| ^ 2 ≤ |Real.sinh u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsinh_lb 2
      nlinarith [sq_nonneg |u|]
    have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
    calc m ^ 2 * (|3 * (Real.sinh u ^ 2 - u ^ 2) - u ^ 2 * Real.sinh u ^ 2| /
            (3 * |u| ^ 2 * |Real.sinh u| ^ 2))
        ≤ m ^ 2 * ((21 * |u| ^ 6 * (Real.exp 1) ^ 2) / (3 * |u| ^ 4)) := by
          gcongr
      _ = 7 * m ^ 4 * (Real.exp 1) ^ 2 * |ξ| ^ 2 := by
          have hu_eq : |u| = m * |ξ| := by rw [abs_mul, abs_of_pos hm]
          rw [hu_eq]
          have hξ_pos : 0 < |ξ| := abs_pos.mpr h0
          field_simp [hm.ne', hξ_pos.ne']
          ring
      _ < ε := by
          have hξ_lt : |ξ| < Real.sqrt (ε / C_s) := lt_of_lt_of_le hξ (min_le_right _ _)
          have hsq : |ξ| ^ 2 < ε / C_s := by
            have := pow_lt_pow_left₀ hξ_lt (abs_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by positivity)] at this
          have hmul : |ξ| ^ 2 * C_s < ε := (lt_div_iff₀ (by positivity : 0 < C_s)).mp hsq
          have h7le : 7 * m ^ 4 * (Real.exp 1) ^ 2 ≤ C_s := by
            dsimp only [C_s]
            have hnn : 0 ≤ m ^ 4 * (Real.exp 1) ^ 2 := by positivity
            linarith
          have hprod : 7 * m ^ 4 * (Real.exp 1) ^ 2 * |ξ| ^ 2 ≤ C_s * |ξ| ^ 2 :=
            mul_le_mul_of_nonneg_right h7le (sq_nonneg _)
          linarith

/-- Part 1 of Target 09: complete unconditional bundle for `sinhSinc m` and Langevin functions. -/
lemma t09_part1_sinhSinc_and_langevin (m : ℝ) (hm : 0 < m) :
    Differentiable ℂ (sinhSinc m) ∧
    (∀ t : ℂ, sinhSinc m t =
      (1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1, Complex.exp ((m : ℂ) * t * (y : ℂ))) ∧
    (∀ t : ℂ, sinhSinc m t = 0 ↔
      ∃ j : ℤ, j ≠ 0 ∧ t = Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)) ∧
    (∀ j : ℤ, j ≠ 0 →
      deriv (sinhSinc m) (Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)) ≠ 0) ∧
    (∀ ξ : ℝ, ξ ≠ 0 →
      deriv (fun x : ℝ => (sinhSinc m (x : ℂ)).re) ξ / (sinhSinc m (ξ : ℂ)).re =
        langevinMag m ξ ∧
      deriv (langevinMag m) ξ = langevinSusc m ξ) ∧
    Tendsto (langevinMag m) (𝓝 0) (nhds 0) ∧
    Tendsto (langevinSusc m) (𝓝 0) (nhds (m ^ 2 / 3)) :=
  ⟨sinhSinc_differentiable hm, sinhSinc_eq_integral hm, sinhSinc_eq_zero_iff hm,
   fun _ hj => sinhSinc_deriv_at_zero_ne_zero hm hj, fun _ hξ => sinhSinc_langevin_derivs hm hξ,
   langevinMag_tendsto_zero hm, langevinSusc_tendsto_zero hm⟩

/-! ### Part 3: Operator Duhamel Commutator Bound (eq. (10.7), without `NormOneClass`) -/

/-- Left multiplication by `NormedSpace.exp Z` expands norm by at most `Real.exp ‖Z‖`,
requiring only `[NormedRing A]` (never `NormOneClass`). -/
lemma norm_exp_mul_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (Z W : A) :
    ‖NormedSpace.exp Z * W‖ ≤ Real.exp ‖Z‖ * ‖W‖ := by
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹ • Z ^ n) * W) (NormedSpace.exp Z * W) := by
    have h1 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) Z
    simpa [NormedSpace.expSeries_apply_eq] using h1.mul_right W
  have hterm : ∀ n : ℕ, ‖((Nat.factorial n : ℂ)⁻¹ • Z ^ n) * W‖ ≤
      (‖Z‖ ^ n / (Nat.factorial n : ℝ)) * ‖W‖ := by
    intro n
    cases n with
    | zero =>
      simp
    | succ k =>
      rw [smul_mul_assoc, norm_smul, norm_inv, Complex.norm_natCast]
      have hpow : ‖Z ^ (k + 1) * W‖ ≤ ‖Z‖ ^ (k + 1) * ‖W‖ := by
        calc ‖Z ^ (k + 1) * W‖ ≤ ‖Z ^ (k + 1)‖ * ‖W‖ := norm_mul_le _ _
          _ ≤ ‖Z‖ ^ (k + 1) * ‖W‖ := mul_le_mul_of_nonneg_right (norm_pow_le' Z (Nat.succ_pos k)) (norm_nonneg _)
      calc ((Nat.factorial (k + 1) : ℝ))⁻¹ * ‖Z ^ (k + 1) * W‖
          ≤ ((Nat.factorial (k + 1) : ℝ))⁻¹ * (‖Z‖ ^ (k + 1) * ‖W‖) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (‖Z‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * ‖W‖ := by ring
  have hdom : HasSum (fun n : ℕ => (‖Z‖ ^ n / (Nat.factorial n : ℝ)) * ‖W‖) (Real.exp ‖Z‖ * ‖W‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖Z‖).mul_right ‖W‖
  rw [← hsum.tsum_eq, ← hdom.tsum_eq]
  have hnorm_summable : Summable (fun n : ℕ => ‖((Nat.factorial n : ℂ)⁻¹ • Z ^ n) * W‖) :=
    hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hnorm_summable).trans (hnorm_summable.tsum_le_tsum hterm hdom.summable)

lemma norm_mul_exp_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (W Z : A) :
    ‖W * NormedSpace.exp Z‖ ≤ ‖W‖ * Real.exp ‖Z‖ := by
  have hsum : HasSum (fun n : ℕ => W * ((Nat.factorial n : ℂ)⁻¹ • Z ^ n)) (W * NormedSpace.exp Z) := by
    have h1 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) Z
    simpa [NormedSpace.expSeries_apply_eq] using h1.mul_left W
  have hterm : ∀ n : ℕ, ‖W * ((Nat.factorial n : ℂ)⁻¹ • Z ^ n)‖ ≤
      ‖W‖ * (‖Z‖ ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      rw [mul_smul_comm, norm_smul, norm_inv, Complex.norm_natCast]
      have hpow : ‖W * Z ^ (k + 1)‖ ≤ ‖W‖ * ‖Z‖ ^ (k + 1) := by
        calc ‖W * Z ^ (k + 1)‖ ≤ ‖W‖ * ‖Z ^ (k + 1)‖ := norm_mul_le _ _
          _ ≤ ‖W‖ * ‖Z‖ ^ (k + 1) := mul_le_mul_of_nonneg_left (norm_pow_le' Z (Nat.succ_pos k)) (norm_nonneg _)
      calc ((Nat.factorial (k + 1) : ℝ))⁻¹ * ‖W * Z ^ (k + 1)‖
          ≤ ((Nat.factorial (k + 1) : ℝ))⁻¹ * (‖W‖ * ‖Z‖ ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ‖W‖ * (‖Z‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by ring
  have hdom : HasSum (fun n : ℕ => ‖W‖ * (‖Z‖ ^ n / (Nat.factorial n : ℝ))) (‖W‖ * Real.exp ‖Z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖Z‖).mul_left ‖W‖
  rw [← hsum.tsum_eq, ← hdom.tsum_eq]
  have hnorm_summable : Summable (fun n : ℕ => ‖W * ((Nat.factorial n : ℂ)⁻¹ • Z ^ n)‖) :=
    hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hnorm_summable).trans (hnorm_summable.tsum_le_tsum hterm hdom.summable)

lemma hasDerivAt_exp_smul_left {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (Z : A) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Z)) (Z * NormedSpace.exp (s • Z)) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hdiff : ∀ h : ℝ, h ≠ 0 →
      h⁻¹ • (NormedSpace.exp ((s + h) • Z) - NormedSpace.exp (s • Z)) - Z * NormedSpace.exp (s • Z) =
      h⁻¹ • ((NormedSpace.exp (h • Z) - 1 - h • Z) * NormedSpace.exp (s • Z)) := by
    intro h hh
    have hcomm : Commute (h • Z) (s • Z) := by
      show (h • Z) * (s • Z) = (s • Z) * (h • Z)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm h s]
    have hadd : NormedSpace.exp ((s + h) • Z) = NormedSpace.exp (h • Z) * NormedSpace.exp (s • Z) := by
      rw [add_smul, add_comm]
      exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    rw [hadd]
    have h1 : (NormedSpace.exp (h • Z) - 1 - h • Z) * NormedSpace.exp (s • Z) =
        NormedSpace.exp (h • Z) * NormedSpace.exp (s • Z) - NormedSpace.exp (s • Z) -
          h • (Z * NormedSpace.exp (s • Z)) := by
      rw [sub_mul, sub_mul, one_mul, smul_mul_assoc]
    rw [h1, smul_sub, smul_sub, inv_smul_smul₀ hh, smul_sub]
  have htail_bd : ∀ h : ℝ,
      ‖(NormedSpace.exp (h • Z) - 1 - h • Z) * NormedSpace.exp (s • Z)‖ ≤
        |h| ^ 2 * ‖Z‖ ^ 2 * Real.exp (|h| * ‖Z‖) * ‖NormedSpace.exp (s • Z)‖ := by
    intro h
    have h1 := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (h • Z))
    have hsum2 : ∑ n ∈ Finset.range 2, NormedSpace.expSeries ℂ A n (fun _ => h • Z) = 1 + h • Z := by
      simp [Finset.sum_range_succ, NormedSpace.expSeries_apply_eq, Nat.factorial]
    rw [hsum2, sub_add_eq_sub_sub] at h1
    have h2 : HasSum
        (fun k : ℕ => ((Nat.factorial (k + 2) : ℂ)⁻¹ • (h • Z) ^ (k + 2)) * NormedSpace.exp (s • Z))
        ((NormedSpace.exp (h • Z) - 1 - h • Z) * NormedSpace.exp (s • Z)) := by
      simpa [NormedSpace.expSeries_apply_eq] using h1.mul_right (NormedSpace.exp (s • Z))
    have hterm : ∀ k : ℕ,
        ‖((Nat.factorial (k + 2) : ℂ)⁻¹ • (h • Z) ^ (k + 2)) * NormedSpace.exp (s • Z)‖ ≤
        (|h| ^ 2 * ‖Z‖ ^ 2 * ‖NormedSpace.exp (s • Z)‖) *
          ((|h| * ‖Z‖) ^ k / (Nat.factorial k : ℝ)) := fun k => by
      rw [smul_mul_assoc, norm_smul, norm_inv, Complex.norm_natCast]
      have hpow : ‖(h • Z) ^ (k + 2) * NormedSpace.exp (s • Z)‖ ≤
          (|h| * ‖Z‖) ^ (k + 2) * ‖NormedSpace.exp (s • Z)‖ := by
        calc ‖(h • Z) ^ (k + 2) * NormedSpace.exp (s • Z)‖
            ≤ ‖(h • Z) ^ (k + 2)‖ * ‖NormedSpace.exp (s • Z)‖ := norm_mul_le _ _
          _ ≤ ‖h • Z‖ ^ (k + 2) * ‖NormedSpace.exp (s • Z)‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le' _ (by omega)) (norm_nonneg _)
          _ = (|h| * ‖Z‖) ^ (k + 2) * ‖NormedSpace.exp (s • Z)‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hfact : ((Nat.factorial (k + 2) : ℝ))⁻¹ ≤ ((Nat.factorial k : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      calc ((Nat.factorial (k + 2) : ℝ))⁻¹ * ‖(h • Z) ^ (k + 2) * NormedSpace.exp (s • Z)‖
          ≤ ((Nat.factorial k : ℝ))⁻¹ * ((|h| * ‖Z‖) ^ (k + 2) * ‖NormedSpace.exp (s • Z)‖) :=
            mul_le_mul hfact hpow (norm_nonneg _) (by positivity)
        _ = (|h| ^ 2 * ‖Z‖ ^ 2 * ‖NormedSpace.exp (s • Z)‖) *
              ((|h| * ‖Z‖) ^ k / (Nat.factorial k : ℝ)) := by
            rw [pow_add, mul_pow]; ring
    have hdom : HasSum
        (fun k : ℕ => (|h| ^ 2 * ‖Z‖ ^ 2 * ‖NormedSpace.exp (s • Z)‖) *
          ((|h| * ‖Z‖) ^ k / (Nat.factorial k : ℝ)))
        ((|h| ^ 2 * ‖Z‖ ^ 2 * ‖NormedSpace.exp (s • Z)‖) * Real.exp (|h| * ‖Z‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (|h| * ‖Z‖)).mul_left _
    have hns : Summable
        (fun k : ℕ => ‖((Nat.factorial (k + 2) : ℂ)⁻¹ • (h • Z) ^ (k + 2)) * NormedSpace.exp (s • Z)‖) :=
      hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    rw [← h2.tsum_eq]
    calc ‖∑' k : ℕ, ((Nat.factorial (k + 2) : ℂ)⁻¹ • (h • Z) ^ (k + 2)) * NormedSpace.exp (s • Z)‖
        ≤ ∑' k : ℕ, ‖((Nat.factorial (k + 2) : ℂ)⁻¹ • (h • Z) ^ (k + 2)) * NormedSpace.exp (s • Z)‖ :=
          norm_tsum_le_tsum_norm hns
      _ ≤ ∑' k : ℕ, (|h| ^ 2 * ‖Z‖ ^ 2 * ‖NormedSpace.exp (s • Z)‖) *
            ((|h| * ‖Z‖) ^ k / (Nat.factorial k : ℝ)) := hns.tsum_le_tsum hterm hdom.summable
      _ = (|h| ^ 2 * ‖Z‖ ^ 2 * ‖NormedSpace.exp (s • Z)‖) * Real.exp (|h| * ‖Z‖) := hdom.tsum_eq
      _ = |h| ^ 2 * ‖Z‖ ^ 2 * Real.exp (|h| * ‖Z‖) * ‖NormedSpace.exp (s • Z)‖ := by ring
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun h : ℝ => |h| * ‖Z‖ ^ 2 * Real.exp (|h| * ‖Z‖) * ‖NormedSpace.exp (s • Z)‖)
      (𝓝[≠] 0) (nhds 0) := by
    have hcont : Continuous (fun h : ℝ => |h| * ‖Z‖ ^ 2 * Real.exp (|h| * ‖Z‖) * ‖NormedSpace.exp (s • Z)‖) :=
      (((continuous_abs.mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_abs.mul continuous_const))).mul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.norm_of_nonneg (norm_nonneg _), hdiff h hh, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos : 0 < |h| := abs_pos.mpr hh
  calc |h|⁻¹ * ‖(NormedSpace.exp (h • Z) - 1 - h • Z) * NormedSpace.exp (s • Z)‖
      ≤ |h|⁻¹ * (|h| ^ 2 * ‖Z‖ ^ 2 * Real.exp (|h| * ‖Z‖) * ‖NormedSpace.exp (s • Z)‖) :=
        mul_le_mul_of_nonneg_left (htail_bd h) (by positivity)
    _ = |h| * ‖Z‖ ^ 2 * Real.exp (|h| * ‖Z‖) * ‖NormedSpace.exp (s • Z)‖ := by
        field_simp [hpos.ne']

lemma exp_smul_commute_self {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (Z : A) (s : ℝ) : Z * NormedSpace.exp (s • Z) = NormedSpace.exp (s • Z) * Z := by
  have h1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (s • Z)).mul_left Z
  have h2 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (s • Z)).mul_right Z
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [NormedSpace.expSeries_apply_eq, mul_smul_comm, smul_mul_assoc]
  congr 1
  have hcomm : Commute Z (s • Z) := (Commute.refl Z).smul_right s
  exact hcomm.pow_right n

/-- Part 2 of Target 09: Operator Duhamel commutator bound (eq. (10.7)). -/
lemma t09_part2_duhamel_commutator (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (X Y : A) :
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
      (1 / 2 : ℝ) * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖ := by
  -- Step 1: Bound `‖[exp(s • X), Y]‖ ≤ s * exp(s ‖X‖) * ‖[X, Y]‖` for `0 ≤ s`.
  have hcomm_bd : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • X) * Y - Y * NormedSpace.exp (s • X)‖ ≤
        s * Real.exp (s * ‖X‖) * ‖X * Y - Y * X‖ := by
    intro s hs
    let g : ℝ → A := fun u => NormedSpace.exp (u • X) * Y * NormedSpace.exp ((s - u) • X)
    have hg_deriv : ∀ u : ℝ,
        HasDerivAt g
          (NormedSpace.exp (u • X) * (X * Y - Y * X) * NormedSpace.exp ((s - u) • X)) u := fun u => by
      have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y)
          ((NormedSpace.exp (u • X) * X) * Y) u := by
        rw [← exp_smul_commute_self X u]
        exact (hasDerivAt_exp_smul_left X u).mul_const Y
      have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((s - t) • X))
          (-X * NormedSpace.exp ((s - u) • X)) u := by
        have ha : HasDerivAt (fun t : ℝ => s - t) (-1 : ℝ) u := by
          have := (hasDerivAt_const u s).sub (hasDerivAt_id u)
          rwa [zero_sub] at this
        have hb := HasDerivAt.scomp u (hasDerivAt_exp_smul_left X (s - u)) ha
        simpa only [Function.comp_def, neg_one_smul, neg_mul] using hb
      have hprod := h1.mul h2
      have hval : NormedSpace.exp (u • X) * X * Y * NormedSpace.exp ((s - u) • X) +
          NormedSpace.exp (u • X) * Y * (-X * NormedSpace.exp ((s - u) • X)) =
          NormedSpace.exp (u • X) * (X * Y - Y * X) * NormedSpace.exp ((s - u) • X) := by
        simp only [mul_sub, sub_mul, mul_assoc, mul_neg, neg_mul]
        abel
      have hprod' : HasDerivAt g
          (NormedSpace.exp (u • X) * X * Y * NormedSpace.exp ((s - u) • X) +
            NormedSpace.exp (u • X) * Y * (-X * NormedSpace.exp ((s - u) • X))) u := hprod
      rwa [hval] at hprod'
    have hnorm_g' : ∀ u ∈ Set.Icc (0 : ℝ) s,
        ‖NormedSpace.exp (u • X) * (X * Y - Y * X) * NormedSpace.exp ((s - u) • X)‖ ≤
          Real.exp (s * ‖X‖) * ‖X * Y - Y * X‖ := fun u hu => by
      have h1 := norm_mul_exp_le (NormedSpace.exp (u • X) * (X * Y - Y * X)) ((s - u) • X)
      have h2 := norm_exp_mul_le (u • X) (X * Y - Y * X)
      have hu1 : ‖u • X‖ = u * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
      have hu2 : ‖(s - u) • X‖ = (s - u) * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      rw [hu2] at h1
      rw [hu1] at h2
      calc _ ≤ (Real.exp (u * ‖X‖) * ‖X * Y - Y * X‖) * Real.exp ((s - u) * ‖X‖) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
        _ = (Real.exp (u * ‖X‖) * Real.exp ((s - u) * ‖X‖)) * ‖X * Y - Y * X‖ := by ring
        _ = Real.exp (s * ‖X‖) * ‖X * Y - Y * X‖ := by rw [← Real.exp_add]; congr 2; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun u => NormedSpace.exp (u • X) * (X * Y - Y * X) * NormedSpace.exp ((s - u) • X))
      (s := Set.Icc 0 s) (C := Real.exp (s * ‖X‖) * ‖X * Y - Y * X‖)
      (fun u _ => (hg_deriv u).hasDerivWithinAt) hnorm_g' (convex_Icc 0 s)
      (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
    have hg0 : g 0 = Y * NormedSpace.exp (s • X) := by
      simp [g, NormedSpace.exp_zero]
    have hgs : g s = NormedSpace.exp (s • X) * Y := by
      simp [g, NormedSpace.exp_zero]
    rw [hg0, hgs, sub_zero, Real.norm_of_nonneg hs] at hmvt
    linarith
  -- Step 2: Interpolate `h(s) = exp((1-s)•(X+Y)) * exp(s•X) * exp(s•Y)` on `[0, 1]`.
  let h : ℝ → A := fun s =>
    NormedSpace.exp ((1 - s) • (X + Y)) * NormedSpace.exp (s • X) * NormedSpace.exp (s • Y)
  let h' : ℝ → A := fun s =>
    NormedSpace.exp ((1 - s) • (X + Y)) *
      (NormedSpace.exp (s • X) * Y - Y * NormedSpace.exp (s • X)) *
      NormedSpace.exp (s • Y)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((1 - t) • (X + Y)))
        (-(X + Y) * NormedSpace.exp ((1 - s) • (X + Y))) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) s := by
        have := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        rwa [zero_sub] at this
      have hb := HasDerivAt.scomp s (hasDerivAt_exp_smul_left (X + Y) (1 - s)) ha
      simpa only [Function.comp_def, neg_one_smul, neg_mul] using hb
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) (X * NormedSpace.exp (s • X)) s :=
      hasDerivAt_exp_smul_left X s
    have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) (Y * NormedSpace.exp (s • Y)) s :=
      hasDerivAt_exp_smul_left Y s
    have h12 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((1 - t) • (X + Y)) * NormedSpace.exp (t • X))
        ((-(X + Y) * NormedSpace.exp ((1 - s) • (X + Y))) * NormedSpace.exp (s • X) +
          NormedSpace.exp ((1 - s) • (X + Y)) * (X * NormedSpace.exp (s • X))) s := h1.mul h2
    have h123 : HasDerivAt h
        (((-(X + Y) * NormedSpace.exp ((1 - s) • (X + Y))) * NormedSpace.exp (s • X) +
          NormedSpace.exp ((1 - s) • (X + Y)) * (X * NormedSpace.exp (s • X))) *
          NormedSpace.exp (s • Y) +
        (NormedSpace.exp ((1 - s) • (X + Y)) * NormedSpace.exp (s • X)) *
          (Y * NormedSpace.exp (s • Y))) s := h12.mul h3
    have hval :
        ((-(X + Y) * NormedSpace.exp ((1 - s) • (X + Y))) * NormedSpace.exp (s • X) +
          NormedSpace.exp ((1 - s) • (X + Y)) * (X * NormedSpace.exp (s • X))) *
          NormedSpace.exp (s • Y) +
        (NormedSpace.exp ((1 - s) • (X + Y)) * NormedSpace.exp (s • X)) *
          (Y * NormedSpace.exp (s • Y)) = h' s := by
      have hcomm1 : (X + Y) * NormedSpace.exp ((1 - s) • (X + Y)) =
          NormedSpace.exp ((1 - s) • (X + Y)) * (X + Y) := exp_smul_commute_self (X + Y) (1 - s)
      rw [neg_mul, hcomm1]
      dsimp only [h']
      simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc]
      abel
    rwa [hval] at h123
  have hh'_cont : Continuous h' := by
    have hc : ∀ Z : A, Continuous (fun s : ℝ => NormedSpace.exp (s • Z)) := fun Z =>
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_left Z s).continuousAt
    have hc1 : Continuous (fun s : ℝ => NormedSpace.exp ((1 - s) • (X + Y))) :=
      (hc (X + Y)).comp (continuous_const.sub continuous_id)
    exact (hc1.mul (((hc X).mul continuous_const).sub (continuous_const.mul (hc X)))).mul (hc Y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ => hh_deriv s) (hh'_cont.intervalIntegrable 0 1)
  have hh0 : h 0 = NormedSpace.exp (X + Y) := by simp [h, NormedSpace.exp_zero]
  have hh1 : h 1 = NormedSpace.exp X * NormedSpace.exp Y := by simp [h, NormedSpace.exp_zero]
  rw [hh1, hh0] at hftc
  rw [← hftc]
  have hnorm_h' : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖h' s‖ ≤ s * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖ := fun s hs => by
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have h1 := norm_mul_exp_le
      (NormedSpace.exp ((1 - s) • (X + Y)) * (NormedSpace.exp (s • X) * Y - Y * NormedSpace.exp (s • X)))
      (s • Y)
    have h2 := norm_exp_mul_le ((1 - s) • (X + Y))
      (NormedSpace.exp (s • X) * Y - Y * NormedSpace.exp (s • X))
    have h3 := hcomm_bd s hs0
    have hn1 : ‖(1 - s) • (X + Y)‖ ≤ (1 - s) * (‖X‖ + ‖Y‖) := by
      rw [norm_smul, Real.norm_of_nonneg hs1]
      exact mul_le_mul_of_nonneg_left (norm_add_le X Y) hs1
    have hn2 : ‖s • Y‖ = s * ‖Y‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
    have he1 : Real.exp ‖(1 - s) • (X + Y)‖ ≤ Real.exp ((1 - s) * (‖X‖ + ‖Y‖)) :=
      Real.exp_le_exp.mpr hn1
    rw [hn2] at h1
    calc ‖h' s‖
        ≤ ‖NormedSpace.exp ((1 - s) • (X + Y)) *
            (NormedSpace.exp (s • X) * Y - Y * NormedSpace.exp (s • X))‖ * Real.exp (s * ‖Y‖) := h1
      _ ≤ (Real.exp ‖(1 - s) • (X + Y)‖ *
            ‖NormedSpace.exp (s • X) * Y - Y * NormedSpace.exp (s • X)‖) * Real.exp (s * ‖Y‖) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ (Real.exp ((1 - s) * (‖X‖ + ‖Y‖)) * (s * Real.exp (s * ‖X‖) * ‖X * Y - Y * X‖)) *
            Real.exp (s * ‖Y‖) := by
          gcongr
      _ = s * (Real.exp ((1 - s) * (‖X‖ + ‖Y‖)) * Real.exp (s * ‖X‖) * Real.exp (s * ‖Y‖)) *
            ‖X * Y - Y * X‖ := by ring
      _ = s * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖ := by
          rw [← Real.exp_add, ← Real.exp_add]
          have hexp : (1 - s) * (‖X‖ + ‖Y‖) + s * ‖X‖ + s * ‖Y‖ = ‖X‖ + ‖Y‖ := by ring
          rw [hexp]
  have hint_ub : IntervalIntegrable (fun s : ℝ => s * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) volume 0 1 :=
    ((continuous_id.mul continuous_const).mul continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (0 : ℝ)) (b := 1)
    (by norm_num) (Filter.Eventually.of_forall hnorm_h') hint_ub
  have hval_int : (∫ s in (0 : ℝ)..1, s * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) =
      (1 / 2 : ℝ) * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖ := by
    have hrew : (fun s : ℝ => s * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) =
        fun s : ℝ => (Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) * s ^ 1 := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  exact hle.trans_eq hval_int

/-! ### Part 4: Cauchy integral derivative & Taylor coefficient bounds for entire/holomorphic functions -/

/-- Cauchy first-derivative estimate `‖deriv f c‖ ≤ M / R` for any function differentiable on
`Metric.closedBall c R` bounded by `M` on `Metric.sphere c R`. -/
lemma complex_norm_deriv_le_of_closedBall {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hbd : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  have hci := hf.deriv_eq_smul_circleIntegral hR
  have hnorm_ci : ‖∮ z in C(c, R), (1 / (z - c) ^ 2) • f z‖ ≤ 2 * Real.pi * R * (M / R ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz => ?_
    have hz_eq : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz_eq]
    have hfz := hbd z hz
    calc 1 / R ^ 2 * ‖f z‖ ≤ 1 / R ^ 2 * M := mul_le_mul_of_nonneg_left hfz (by positivity)
      _ = M / R ^ 2 := by ring
  rw [hci, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_ci
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [le_div_iff₀ hR]
  have hmul : 2 * Real.pi * (‖deriv f c‖ * R) ≤ 2 * Real.pi * M := by
    have hrhs : 2 * Real.pi * R * (M / R ^ 2) * R = 2 * Real.pi * M := by field_simp [hR.ne']
    have h1 := mul_le_mul_of_nonneg_right hnorm_ci hR.le
    linarith
  exact le_of_mul_le_mul_left hmul hpi

/-- Cauchy `n`-th Taylor coefficient bound `‖iteratedDeriv n f c‖ / n! ≤ M / R^n` for any function
differentiable on `Metric.closedBall c R` bounded by `M` on `Metric.sphere c R`. -/
lemma complex_norm_iteratedDeriv_div_fact_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M) (n : ℕ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hbd : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ / (Nat.factorial n : ℝ) ≤ M / R ^ n := by
  have hci := hf.circleIntegral_one_div_sub_center_pow_smul hR n
  have hnorm_ci : ‖∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) • f z‖ ≤
      2 * Real.pi * R * (M / R ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz => ?_
    have hz_eq : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz_eq]
    have hfz := hbd z hz
    calc 1 / R ^ (n + 1) * ‖f z‖ ≤ 1 / R ^ (n + 1) * M := mul_le_mul_of_nonneg_left hfz (by positivity)
      _ = M / R ^ (n + 1) := by ring
  rw [hci, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_natCast] at hnorm_ci
  have hpi : 0 < 2 * Real.pi := by positivity
  have hrew_l : 2 * Real.pi / (Nat.factorial n : ℝ) * ‖iteratedDeriv n f c‖ =
      2 * Real.pi * (‖iteratedDeriv n f c‖ / (Nat.factorial n : ℝ)) := by ring
  have hrew_r : 2 * Real.pi * R * (M / R ^ (n + 1)) = 2 * Real.pi * (M / R ^ n) := by
    rw [pow_succ]; field_simp [hR.ne']
  rw [hrew_l, hrew_r] at hnorm_ci
  exact le_of_mul_le_mul_left hnorm_ci hpi

end HeisenbergFerromagnet
