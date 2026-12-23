-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import HeisenbergFerromagnet.Core.Basic
public import HeisenbergFerromagnet.Spherical.CollarAndEquilibrium
public import HeisenbergFerromagnet.Spherical.SinhSincAndDuhamel

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Helper 0: General holomorphic / analytic derivative & uniform-convergence tools -/

lemma differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := by
  have han : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  exact (differentiableOn_univ).mp han.deriv.differentiableOn

lemma tendstoUniformlyOn_deriv_closedBall {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {R : ℝ}
    (hf : ∀ n, Differentiable ℂ (f n)) (hg : Differentiable ℂ g)
    (hunif : TendstoUniformlyOn f g atTop (Metric.closedBall 0 (R + 1))) :
    TendstoUniformlyOn (fun n z => deriv (f n) z) (deriv g) atTop (Metric.closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn z hz
  have hsub : Metric.closedBall z 1 ⊆ Metric.closedBall 0 (R + 1) := by
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right] at hz hw ⊢
    have h1 : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add h1 hz
      _ = R + 1 := by ring
  have hdiff : DifferentiableOn ℂ (fun w => f n w - g w) (Metric.closedBall z 1) :=
    ((hf n).sub hg).differentiableOn
  have hbd : ∀ w ∈ Metric.sphere z 1, ‖f n w - g w‖ ≤ ε / 2 := fun w hw => by
    have hwm : w ∈ Metric.closedBall 0 (R + 1) := hsub (Metric.sphere_subset_closedBall hw)
    have hlt := hn w hwm
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  have hcauchy := complex_norm_deriv_le_of_closedBall (R := 1) (M := ε / 2)
    zero_lt_one (half_pos hε).le hdiff hbd
  rw [div_one] at hcauchy
  have hder : deriv (fun w => f n w - g w) z = deriv (f n) z - deriv g z :=
    deriv_sub ((hf n).differentiableAt) (hg.differentiableAt)
  rw [hder] at hcauchy
  rw [dist_comm, dist_eq_norm]
  linarith

lemma hasDerivAt_re_ofReal_comp {F : ℂ → ℂ} (hF : Differentiable ℂ F) (x : ℝ) :
    HasDerivAt (fun u : ℝ => (F (u : ℂ)).re) (deriv F (x : ℂ)).re x := by
  have h1 : HasDerivAt (fun u : ℝ => F (u : ℂ)) (deriv F (x : ℂ)) x :=
    (hF (x : ℂ)).hasDerivAt.comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1

lemma deriv_re_ofReal_comp {F : ℂ → ℂ} (hF : Differentiable ℂ F) (x : ℝ) :
    deriv (fun u : ℝ => (F (u : ℂ)).re) x = (deriv F (x : ℂ)).re :=
  (hasDerivAt_re_ofReal_comp hF x).deriv

lemma hasDerivAt_re_I_mul_comp {F : ℂ → ℂ} (hF : Differentiable ℂ F) (y : ℝ) :
    HasDerivAt (fun u : ℝ => (F (Complex.I * (u : ℂ))).re)
      (deriv F (Complex.I * (y : ℂ)) * Complex.I).re y := by
  have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I y := by
    have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) y := Complex.ofRealCLM.hasDerivAt
    simpa [mul_one] using h0.const_mul Complex.I
  have h1 : HasDerivAt (fun u : ℝ => F (Complex.I * (u : ℂ)))
      (deriv F (Complex.I * (y : ℂ)) * Complex.I) y :=
    (hF (Complex.I * (y : ℂ))).hasDerivAt.comp y hlin
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1

lemma deriv_re_I_mul_comp {F : ℂ → ℂ} (hF : Differentiable ℂ F) (y : ℝ) :
    deriv (fun u : ℝ => (F (Complex.I * (u : ℂ))).re) y =
      (deriv F (Complex.I * (y : ℂ)) * Complex.I).re :=
  (hasDerivAt_re_I_mul_comp hF y).deriv

lemma deriv_neg_of_even {F : ℂ → ℂ} (hF : Differentiable ℂ F) (heven : ∀ t, F (-t) = F t)
    (z : ℂ) : deriv F (-z) = -deriv F z := by
  have h1 : HasDerivAt (fun t => F (-t)) (deriv F (-z) * (-1)) z :=
    (hF (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun t => F (-t)) (deriv F z) z := by
    have heq : (fun t => F (-t)) = F := funext heven
    rw [heq]
    exact (hF z).hasDerivAt
  have h3 := h1.unique h2
  linear_combination -h3

lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegrable_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have hfa : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, CircleIntegrable (f i) c R :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := circleIntegrable_finset_sum s hfs
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, circleIntegral.integral_add hfa hsum_int, ih hfs, Finset.sum_insert ha]

/-! ### Helper 1: `L_seq n ^ d → ∞` and exponential decay -/

lemma tendsto_L_pow_atTop {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C) :
    Tendsto (fun n => (M.L_seq n : ℝ) ^ d) atTop atTop := by
  have h1 : Tendsto (fun n => (M.L_seq n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp M.hL_tendsto
  have hd_pos : 0 < d := by have := C.hd; omega
  exact (tendsto_pow_atTop hd_pos.ne').comp h1

lemma tendsto_exp_neg_mul_L_pow {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => Real.exp (-c * (M.L_seq n : ℝ) ^ d)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n => c * (M.L_seq n : ℝ) ^ d) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_L_pow_atTop M)
  have h2 : Tendsto (fun n => -(c * (M.L_seq n : ℝ) ^ d)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h1
  have h3 : (fun n => Real.exp (-c * (M.L_seq n : ℝ) ^ d)) =
      fun n => Real.exp (-(c * (M.L_seq n : ℝ) ^ d)) := by
    ext n; ring_nf
  rw [h3]
  exact Real.tendsto_exp_atBot.comp h2

/-! ### Subgoal 1: Ergodic radius equals `M.m` -/

lemma kms_ergodic_radius {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (ω : M.State) (hω : M.isErgodic ω) :
    Real.sqrt (∑ a : Fin 3, (M.magVec ω a) ^ 2) = M.m := by
  rcases M.hharmonic_ext ω hω with ⟨v, hv_an, hv_tail, hv_lb⟩
  exact t08_part4_single_radius C.spin M.m _ v M.hm_pos (Real.sqrt_nonneg _) (M.hmag_le ω)
    M.hm_le hv_an hv_tail hv_lb

/-! ### Subgoal 2: Total-spin concentration and zero-field directional moments -/

lemma kms_spinDist_ae_mem {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C) (n : ℕ) :
    ∀ᵐ x ∂(M.spinDist n), x ∈ Set.Icc (0 : ℝ) C.spin := by
  rw [ae_iff]
  exact M.hspin_supp n

lemma kms_spinDist_integrable_pow {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (n k : ℕ) : Integrable (fun x : ℝ => x ^ k) (M.spinDist n) := by
  refine Integrable.of_bound (continuous_pow k).aestronglyMeasurable (C.spin ^ k) ?_
  filter_upwards [kms_spinDist_ae_mem M n] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 k)]
  exact pow_le_pow_left₀ hx.1 hx.2 k

lemma kms_spinDist_upper_tail_tendsto {d : ℕ} {C : FiniteRangeCoupling d}
    (M : SphericalKMSModel d C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (M.spinDist n (Set.Ioi (M.m + ε))).toReal) atTop (nhds 0) := by
  rcases M.hspin_upper_tail ε hε with ⟨C_ε, c_ε, _, hc_pos, hbd⟩
  have htop : Tendsto (fun n => C_ε * Real.exp (-c_ε * (M.L_seq n : ℝ) ^ d)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_exp_neg_mul_L_pow M hc_pos).const_mul C_ε
  exact squeeze_zero (fun n => ENNReal.toReal_nonneg) hbd htop

lemma kms_spinDist_lower_tail_tendsto {d : ℕ} {C : FiniteRangeCoupling d}
    (M : SphericalKMSModel d C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (M.spinDist n (Set.Iio (M.m - ε))).toReal) atTop (nhds 0) := by
  by_cases hlt : ε < M.m
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    have hm_pos := M.hm_pos
    have hS_nn : 0 ≤ C.spin := le_trans hm_pos.le M.hm_le
    let c : ℝ := M.m ^ 2 - (M.m - ε) ^ 2
    have hc_pos : 0 < c := by dsimp [c]; nlinarith
    let η : ℝ := min 1 (c * δ / (6 * (2 * M.m + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_sq : (M.m + η) ^ 2 - M.m ^ 2 ≤ c * δ / 3 := by
      have h1 : η ≤ c * δ / (6 * (2 * M.m + 1)) := min_le_right _ _
      have h2 : (M.m + η) ^ 2 - M.m ^ 2 = η * (2 * M.m + η) := by ring
      rw [h2]
      have h3 : 2 * M.m + η ≤ 2 * M.m + 1 := by linarith
      calc η * (2 * M.m + η)
          ≤ (c * δ / (6 * (2 * M.m + 1))) * (2 * M.m + 1) :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = c * δ / 6 := by field_simp [show (2 * M.m + 1 : ℝ) ≠ 0 by positivity]
        _ ≤ c * δ / 3 := by linarith [mul_pos hc_pos hδ]
    have hlow := M.hspin_lower (M.m ^ 2 - c * δ / 3) (by linarith [mul_pos hc_pos hδ])
    have hhi := kms_spinDist_upper_tail_tendsto M hη_pos
    have hhi_ev : ∀ᶠ n in atTop,
        C.spin ^ 2 * (M.spinDist n (Set.Ioi (M.m + η))).toReal < c * δ / 3 := by
      have hmul : Tendsto (fun n => C.spin ^ 2 * (M.spinDist n (Set.Ioi (M.m + η))).toReal)
          atTop (nhds 0) := by simpa [mul_zero] using hhi.const_mul (C.spin ^ 2)
      exact (tendsto_order.mp hmul).2 (c * δ / 3) (by positivity)
    rw [Filter.eventually_atTop] at hlow hhi_ev
    rcases hlow with ⟨N₁, hN₁⟩
    rcases hhi_ev with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    set μ := M.spinDist n
    set A_low : Set ℝ := Set.Iio (M.m - ε)
    set A_hi : Set ℝ := Set.Ioi (M.m + η)
    have hA_low_meas : MeasurableSet A_low := measurableSet_Iio
    have hA_hi_meas : MeasurableSet A_hi := measurableSet_Ioi
    have hpt : ∀ᵐ x ∂μ, x ^ 2 ≤
        (M.m + η) ^ 2 - ((M.m + η) ^ 2 - (M.m - ε) ^ 2) * A_low.indicator (fun _ => (1 : ℝ)) x +
          C.spin ^ 2 * A_hi.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [kms_spinDist_ae_mem M n] with x hx
      by_cases h1 : x < M.m - ε
      · have hnot : ¬ (M.m + η < x) := by linarith
        simp only [A_low, A_hi, Set.indicator_of_mem (show x ∈ Set.Iio (M.m - ε) from h1),
          Set.indicator_of_notMem (show x ∉ Set.Ioi (M.m + η) from hnot), mul_one, mul_zero,
          add_zero]
        have : x ^ 2 ≤ (M.m - ε) ^ 2 := by nlinarith [hx.1]
        linarith
      · push Not at h1
        by_cases h2 : M.m + η < x
        · simp only [A_low, A_hi, Set.indicator_of_notMem (show x ∉ Set.Iio (M.m - ε) by
            simp [Set.mem_Iio]; linarith),
            Set.indicator_of_mem (show x ∈ Set.Ioi (M.m + η) from h2), mul_one, mul_zero, sub_zero]
          have hsq : x ^ 2 ≤ C.spin ^ 2 := by nlinarith [hx.1, hx.2]
          nlinarith
        · push Not at h2
          simp only [A_low, A_hi, Set.indicator_of_notMem (show x ∉ Set.Iio (M.m - ε) by
            simp [Set.mem_Iio]; linarith),
            Set.indicator_of_notMem (show x ∉ Set.Ioi (M.m + η) by
            simp [Set.mem_Ioi]; linarith), mul_zero, sub_zero, add_zero]
          nlinarith [hx.1]
    have hint_lhs : Integrable (fun x : ℝ => x ^ 2) μ := kms_spinDist_integrable_pow M n 2
    have hint_ind1 : Integrable (A_low.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hA_low_meas
    have hint_ind2 : Integrable (A_hi.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hA_hi_meas
    have hint_part1 : Integrable (fun x : ℝ =>
        (M.m + η) ^ 2 - ((M.m + η) ^ 2 - (M.m - ε) ^ 2) * A_low.indicator (fun _ => (1 : ℝ)) x) μ :=
      (integrable_const _).sub (hint_ind1.const_mul _)
    have hint_part2 : Integrable (fun x : ℝ =>
        C.spin ^ 2 * A_hi.indicator (fun _ => (1 : ℝ)) x) μ :=
      hint_ind2.const_mul _
    have hint_rhs : Integrable (fun x : ℝ =>
        (M.m + η) ^ 2 - ((M.m + η) ^ 2 - (M.m - ε) ^ 2) * A_low.indicator (fun _ => (1 : ℝ)) x +
          C.spin ^ 2 * A_hi.indicator (fun _ => (1 : ℝ)) x) μ :=
      hint_part1.add hint_part2
    have hint_mono := integral_mono_ae hint_lhs hint_rhs hpt
    have hcalc : ∫ x, ((M.m + η) ^ 2 -
        ((M.m + η) ^ 2 - (M.m - ε) ^ 2) * A_low.indicator (fun _ => (1 : ℝ)) x +
          C.spin ^ 2 * A_hi.indicator (fun _ => (1 : ℝ)) x) ∂μ =
        (M.m + η) ^ 2 - ((M.m + η) ^ 2 - (M.m - ε) ^ 2) * (μ A_low).toReal +
          C.spin ^ 2 * (μ A_hi).toReal := by
      rw [integral_add hint_part1 hint_part2,
        integral_sub (integrable_const _) (hint_ind1.const_mul _),
        integral_const, integral_const_mul, integral_const_mul,
        integral_indicator_const _ hA_low_meas, integral_indicator_const _ hA_hi_meas]
      simp [Measure.real, smul_eq_mul, measure_univ]
    rw [hcalc] at hint_mono
    have hcoeff_ge : c ≤ (M.m + η) ^ 2 - (M.m - ε) ^ 2 := by dsimp [c]; nlinarith
    have hprob_nn : 0 ≤ (μ A_low).toReal := ENNReal.toReal_nonneg
    have hcmul : c * (μ A_low).toReal ≤
        ((M.m + η) ^ 2 - (M.m - ε) ^ 2) * (μ A_low).toReal :=
      mul_le_mul_of_nonneg_right hcoeff_ge hprob_nn
    have hlb := hN₁ n hn1
    have hub := hN₂ n hn2
    have hfinal : c * (μ A_low).toReal < c * δ := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn]
    exact lt_of_mul_lt_mul_left hfinal hc_pos.le
  · push Not at hlt
    have hzero : ∀ n, (M.spinDist n (Set.Iio (M.m - ε))).toReal = 0 := fun n => by
      have hsub : Set.Iio (M.m - ε) ⊆ (Set.Icc (0 : ℝ) C.spin)ᶜ := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
        left
        simp only [Set.mem_Iio] at hx
        linarith
      have hmeas0 : M.spinDist n (Set.Iio (M.m - ε)) = 0 :=
        measure_mono_null hsub (M.hspin_supp n)
      simp [hmeas0]
    simp [hzero]

lemma kms_spinDist_moment_tendsto {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (k : ℕ) :
    Tendsto (fun n => ∫ x, x ^ k ∂(M.spinDist n)) atTop (nhds (M.m ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
  have hcont : ContinuousAt (fun x : ℝ => x ^ k) M.m := (continuous_pow k).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont (δ / 2) (half_pos hδ) with ⟨ε, hε_pos, hε⟩
  have hlow := kms_spinDist_lower_tail_tendsto M (half_pos hε_pos)
  have hhi := kms_spinDist_upper_tail_tendsto M (half_pos hε_pos)
  let B : ℝ := 2 * C.spin ^ k + 1
  have hB_pos : 0 < B := by positivity
  have hlow_ev := (tendsto_order.mp hlow).2 (δ / (4 * B)) (by positivity)
  have hhi_ev := (tendsto_order.mp hhi).2 (δ / (4 * B)) (by positivity)
  rw [Filter.eventually_atTop] at hlow_ev hhi_ev
  rcases hlow_ev with ⟨N₁, hN₁⟩
  rcases hhi_ev with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  set μ := M.spinDist n
  set A_low : Set ℝ := Set.Iio (M.m - ε / 2)
  set A_hi : Set ℝ := Set.Ioi (M.m + ε / 2)
  have hint_pow : Integrable (fun x : ℝ => x ^ k) μ := kms_spinDist_integrable_pow M n k
  have hdiff_eq : (∫ x, x ^ k ∂μ) - M.m ^ k = ∫ x, (x ^ k - M.m ^ k) ∂μ := by
    rw [integral_sub hint_pow (integrable_const _), integral_const]
    simp [Measure.real, measure_univ]
  rw [Real.dist_eq, hdiff_eq]
  have habs : |∫ x, (x ^ k - M.m ^ k) ∂μ| ≤ ∫ x, |x ^ k - M.m ^ k| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ => x ^ k - M.m ^ k)
  have hpt : ∀ᵐ x ∂μ, |x ^ k - M.m ^ k| ≤
      δ / 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x +
        B * A_hi.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [kms_spinDist_ae_mem M n] with x hx
    by_cases h1 : x < M.m - ε / 2
    · have hnot : ¬ (M.m + ε / 2 < x) := by linarith
      simp only [A_low, A_hi, Set.indicator_of_mem (show x ∈ Set.Iio (M.m - ε / 2) from h1),
        Set.indicator_of_notMem (show x ∉ Set.Ioi (M.m + ε / 2) from hnot), mul_one, mul_zero,
        add_zero]
      have h1' : x ^ k ≤ C.spin ^ k := pow_le_pow_left₀ hx.1 hx.2 k
      have h2' : M.m ^ k ≤ C.spin ^ k := pow_le_pow_left₀ M.hm_pos.le M.hm_le k
      have htri : |x ^ k - M.m ^ k| ≤ x ^ k + M.m ^ k := by
        calc |x ^ k - M.m ^ k| ≤ |x ^ k| + |M.m ^ k| := abs_sub _ _
          _ = x ^ k + M.m ^ k := by
            rw [abs_of_nonneg (pow_nonneg hx.1 k), abs_of_nonneg (pow_nonneg M.hm_pos.le k)]
      dsimp [B]; linarith
    · push Not at h1
      by_cases h2 : M.m + ε / 2 < x
      · simp only [A_low, A_hi,
          Set.indicator_of_notMem (show x ∉ Set.Iio (M.m - ε / 2) by simp [Set.mem_Iio]; linarith),
          Set.indicator_of_mem (show x ∈ Set.Ioi (M.m + ε / 2) from h2), mul_one, mul_zero,
          add_zero]
        have h1' : x ^ k ≤ C.spin ^ k := pow_le_pow_left₀ hx.1 hx.2 k
        have h2' : M.m ^ k ≤ C.spin ^ k := pow_le_pow_left₀ M.hm_pos.le M.hm_le k
        have htri : |x ^ k - M.m ^ k| ≤ x ^ k + M.m ^ k := by
          calc |x ^ k - M.m ^ k| ≤ |x ^ k| + |M.m ^ k| := abs_sub _ _
            _ = x ^ k + M.m ^ k := by
              rw [abs_of_nonneg (pow_nonneg hx.1 k), abs_of_nonneg (pow_nonneg M.hm_pos.le k)]
        dsimp [B]; linarith
      · push Not at h2
        have hdist : dist x M.m < ε := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hlt := hε hdist
        rw [Real.dist_eq] at hlt
        have hind1 : 0 ≤ B * A_low.indicator (fun _ => (1 : ℝ)) x :=
          mul_nonneg hB_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        have hind2 : 0 ≤ B * A_hi.indicator (fun _ => (1 : ℝ)) x :=
          mul_nonneg hB_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        linarith
  have hint_ind1 : Integrable (A_low.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hint_ind2 : Integrable (A_hi.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hint_abs : Integrable (fun x : ℝ => |x ^ k - M.m ^ k|) μ :=
    (hint_pow.sub (integrable_const _)).abs
  have hint_part1 : Integrable (fun x : ℝ =>
      δ / 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const _).add (hint_ind1.const_mul _)
  have hint_part2 : Integrable (fun x : ℝ =>
      B * A_hi.indicator (fun _ => (1 : ℝ)) x) μ :=
    hint_ind2.const_mul _
  have hint_rhs : Integrable (fun x : ℝ =>
      δ / 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x +
        B * A_hi.indicator (fun _ => (1 : ℝ)) x) μ :=
    hint_part1.add hint_part2
  have hmono := integral_mono_ae hint_abs hint_rhs hpt
  have hrhs_eval : ∫ x, (δ / 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x +
      B * A_hi.indicator (fun _ => (1 : ℝ)) x) ∂μ =
      δ / 2 + B * (μ A_low).toReal + B * (μ A_hi).toReal := by
    rw [integral_add hint_part1 hint_part2,
      integral_add (integrable_const _) (hint_ind1.const_mul _),
      integral_const, integral_const_mul, integral_const_mul,
      integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ measurableSet_Ioi]
    simp [A_low, A_hi, Measure.real, smul_eq_mul, measure_univ]
  rw [hrhs_eval] at hmono
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  have hb1 : B * (μ A_low).toReal < δ / 4 := by
    calc B * (μ A_low).toReal < B * (δ / (4 * B)) := mul_lt_mul_of_pos_left h1 hB_pos
      _ = δ / 4 := by field_simp [hB_pos.ne']
  have hb2 : B * (μ A_hi).toReal < δ / 4 := by
    calc B * (μ A_hi).toReal < B * (δ / (4 * B)) := mul_lt_mul_of_pos_left h2 hB_pos
      _ = δ / 4 := by field_simp [hB_pos.ne']
  linarith

lemma kms_zeroMoment_tendsto {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (u : Fin 3 → ℝ) (hu : ∑ a : Fin 3, (u a) ^ 2 = 1) (k : ℕ) :
    Tendsto (fun n => M.zeroMoment n u k) atTop
      (nhds (M.m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k))) := by
  let c : ℝ := (1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k
  have h1 := M.hzeroMoment_su2 u hu k
  have h2 : Tendsto (fun n => c * ∫ x, x ^ k ∂(M.spinDist n)) atTop (nhds (c * M.m ^ k)) :=
    (kms_spinDist_moment_tendsto M k).const_mul c
  have h3 := h1.add h2
  have heq : (fun n => (M.zeroMoment n u k - c * ∫ x, x ^ k ∂(M.spinDist n)) +
      c * ∫ x, x ^ k ∂(M.spinDist n)) = fun n => M.zeroMoment n u k := by
    ext n; ring
  rw [heq, zero_add, mul_comm] at h3
  exact h3

/-! ### Subgoal 3: Uniform convergence `M.Phi n → sinhSinc M.m` on compact disks -/

lemma sinhSinc_hasSum_moments {m : ℝ} (hm : 0 < m) (t : ℂ) :
    HasSum (fun k : ℕ =>
      (t ^ k / (Nat.factorial k : ℂ)) *
        ((m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) : ℝ) : ℂ))
      (sinhSinc m t) := by
  by_cases ht : t = 0
  · subst ht
    simp only [sinhSinc, ↓reduceIte]
    have hterm : (fun k : ℕ =>
        ((0 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          ((m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) : ℝ) : ℂ)) =
        fun k : ℕ => if k = 0 then (1 : ℂ) else 0 := by
      ext k
      cases k with
      | zero =>
        rw [t08_part5_interval_moment 0]
        simp
      | succ k => simp
    rw [hterm]
    exact hasSum_ite_eq 0 (1 : ℂ)
  · have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    let w : ℂ := (m : ℂ) * t
    have hw : w ≠ 0 := mul_ne_zero hmC ht
    have hexp1 : HasSum (fun k : ℕ => w ^ k / (Nat.factorial k : ℂ)) (Complex.exp w) := by
      simpa [NormedSpace.exp_eq_tsum_div] using Complex.exp_eq_exp_ℂ ▸
        (NormedSpace.expSeries_div_hasSum_exp w)
    have hexp2 : HasSum (fun k : ℕ => (-w) ^ k / (Nat.factorial k : ℂ)) (Complex.exp (-w)) := by
      simpa [NormedSpace.exp_eq_tsum_div] using Complex.exp_eq_exp_ℂ ▸
        (NormedSpace.expSeries_div_hasSum_exp (-w))
    have hsinh : HasSum (fun k : ℕ =>
        (w ^ k / (Nat.factorial k : ℂ) - (-w) ^ k / (Nat.factorial k : ℂ)) / 2)
        (Complex.sinh w) := by
      rw [Complex.sinh]
      exact (hexp1.sub hexp2).div_const 2
    have hshift : HasSum (fun k : ℕ =>
        (w ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) -
          (-w) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) / 2)
        (Complex.sinh w) := by
      have h0 : (w ^ 0 / (Nat.factorial 0 : ℂ) - (-w) ^ 0 / (Nat.factorial 0 : ℂ)) / 2 = 0 := by
        simp
      have hs := (hasSum_nat_add_iff' 1).mpr hsinh
      simpa [Finset.sum_range_one, h0] using hs
    have hdiv : HasSum (fun k : ℕ =>
        ((w ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) -
          (-w) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) / 2) / w)
        (Complex.sinh w / w) := hshift.div_const w
    have hval : Complex.sinh w / w = sinhSinc m t := by
      simp [sinhSinc, ht, w]
    rw [hval] at hdiv
    refine hdiv.congr_fun fun k => ?_
    rw [t08_part5_interval_moment k]
    by_cases he : Even k
    · simp only [he, ↓reduceIte]
      have hodd : Odd (k + 1) := he.add_one
      have hneg : (-w) ^ (k + 1) = -w ^ (k + 1) := hodd.neg_pow w
      rw [hneg, Nat.factorial_succ]
      push_cast
      dsimp [w]
      have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      field_simp [hmC, ht, hfk, hk1]
      ring
    · simp only [he, ↓reduceIte, mul_zero, Complex.ofReal_zero]
      have hodd : Odd k := Nat.not_even_iff_odd.mp he
      have heven : Even (k + 1) := hodd.add_one
      rw [heven.neg_pow w]
      ring

lemma kms_zeroMoment_cauchy_bound {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (n k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    |(M.zeroMoment n ![0, 0, 1] k) / (Nat.factorial k : ℝ)| ≤
      Real.exp (C.spin * ρ) / ρ ^ k := by
  let a : ℕ → ℝ := fun j => M.zeroMoment n ![0, 0, 1] j
  let c : ℕ → ℂ := fun j => (a j : ℂ) / (Nat.factorial j : ℂ)
  -- Since the series converges at ρ + 1, its terms at ρ + 1 are bounded by some B ≥ 0.
  have hsum_big := M.hPhi_series n ((ρ + 1 : ℝ) : ℂ)
  have htend0 : Tendsto (fun j : ℕ =>
      (((ρ + 1 : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) * (a j : ℂ)) atTop (nhds 0) :=
    hsum_big.summable.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun j : ℕ =>
      ‖(((ρ + 1 : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) * (a j : ℂ)‖) atTop (nhds 0) := by
    simpa using htend0.norm
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, ‖c j‖ * (ρ + 1) ^ j ≤ B := by
    have h1 : ∀ᶠ j in atTop,
        ‖(((ρ + 1 : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) * (a j : ℂ)‖ < 1 :=
      (tendsto_order.mp hnorm0).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at h1
    rcases h1 with ⟨N, hN⟩
    let B' : ℝ := 1 + ∑ j ∈ Finset.range N, ‖c j‖ * (ρ + 1) ^ j
    refine ⟨B', by positivity, fun j => ?_⟩
    have heq_norm : ‖(((ρ + 1 : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) * (a j : ℂ)‖ =
        ‖c j‖ * (ρ + 1) ^ j := by
      have hrew : (((ρ + 1 : ℝ) : ℂ) ^ j / (Nat.factorial j : ℂ)) * (a j : ℂ) =
          c j * ((ρ + 1 : ℝ) : ℂ) ^ j := by dsimp [c]; ring
      rw [hrew, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    by_cases hj : j < N
    · have hle : ‖c j‖ * (ρ + 1) ^ j ≤ ∑ i ∈ Finset.range N, ‖c i‖ * (ρ + 1) ^ i :=
        Finset.single_le_sum (f := fun i => ‖c i‖ * (ρ + 1) ^ i) (fun i _ => by positivity)
          (Finset.mem_range.mpr hj)
      dsimp [B']; linarith
    · push Not at hj
      have hlt := hN j hj
      rw [heq_norm] at hlt
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖c i‖ * (ρ + 1) ^ i :=
        Finset.sum_nonneg fun i _ => by positivity
      dsimp [B']; linarith
  rcases hbdd with ⟨B, hB_nn, hB⟩
  -- For z ∈ sphere 0 ρ, partial sums S_N z approximate M.Phi n z uniformly.
  let q : ℝ := ρ / (ρ + 1)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by linarith)]
    linarith
  have hS_approx : ∀ N : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
      ‖M.Phi n z - ∑ j ∈ Finset.range N, c j * z ^ j‖ ≤ B * q ^ N / (1 - q) := by
    intro N z hz
    have hz_norm : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hsum_z : HasSum (fun j : ℕ => c j * z ^ j) (M.Phi n z) := by
      refine (M.hPhi_series n z).congr_fun fun j => ?_
      dsimp [c, a]; ring
    have htail : HasSum (fun j : ℕ => c (j + N) * z ^ (j + N))
        (M.Phi n z - ∑ j ∈ Finset.range N, c j * z ^ j) := by
      have h1 := (hasSum_nat_add_iff' N).mpr hsum_z
      exact h1
    have hgeom : HasSum (fun j : ℕ => B * q ^ N * q ^ j) (B * q ^ N / (1 - q)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left (B * q ^ N)
    have hterm_le : ∀ j : ℕ, ‖c (j + N) * z ^ (j + N)‖ ≤ B * q ^ N * q ^ j := fun j => by
      rw [norm_mul, norm_pow, hz_norm]
      have h1 := hB (j + N)
      have hρ1_pos : 0 < ρ + 1 := by linarith
      have hrew : ‖c (j + N)‖ * ρ ^ (j + N) =
          (‖c (j + N)‖ * (ρ + 1) ^ (j + N)) * q ^ (j + N) := by
        dsimp [q]
        rw [div_pow]
        field_simp [pow_ne_zero (j + N) hρ1_pos.ne']
      rw [hrew, pow_add q j N, mul_comm (q ^ j) (q ^ N)]
      calc (‖c (j + N)‖ * (ρ + 1) ^ (j + N)) * (q ^ N * q ^ j)
          ≤ B * (q ^ N * q ^ j) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B * q ^ N * q ^ j := by ring
    have hsummable_norm : Summable (fun j : ℕ => ‖c (j + N) * z ^ (j + N)‖) :=
      Summable.of_nonneg_of_le (fun j => norm_nonneg _) hterm_le hgeom.summable
    calc ‖M.Phi n z - ∑ j ∈ Finset.range N, c j * z ^ j‖
        = ‖∑' j : ℕ, c (j + N) * z ^ (j + N)‖ := by rw [htail.tsum_eq]
      _ ≤ ∑' j : ℕ, ‖c (j + N) * z ^ (j + N)‖ := norm_tsum_le_tsum_norm hsummable_norm
      _ ≤ ∑' j : ℕ, B * q ^ N * q ^ j :=
          hsummable_norm.tsum_le_tsum hterm_le hgeom.summable
      _ = B * q ^ N / (1 - q) := hgeom.tsum_eq
  -- Compute ∮ z in C(0, ρ), (1 / z^(k+1)) * S_N z = (2πi) * c k for all N > k.
  have hcirc_SN : ∀ N > k,
      (∮ z in C(0, ρ), (1 / z ^ (k + 1)) * ∑ j ∈ Finset.range N, c j * z ^ j) =
        (2 * Real.pi * Complex.I) * c k := by
    intro N hNk
    have hrew : (fun z : ℂ => (1 / z ^ (k + 1)) * ∑ j ∈ Finset.range N, c j * z ^ j) =
        fun z => ∑ j ∈ Finset.range N, c j * (z ^ j / z ^ (k + 1)) := by
      ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hrew]
    have hint_term : ∀ j ∈ Finset.range N,
        CircleIntegrable (fun z : ℂ => c j * (z ^ j / z ^ (k + 1))) 0 ρ := fun j _ => by
      refine ContinuousOn.circleIntegrable hρ.le ?_
      refine continuousOn_const.mul ((continuousOn_pow j).div (continuousOn_pow (k + 1)) ?_)
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h0
        have : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        rw [h0, norm_zero] at this
        linarith
      exact pow_ne_zero (k + 1) hz0
    rw [circleIntegral_finset_sum (Finset.range N) hint_term]
    have hterm_val : ∀ j ∈ Finset.range N,
        (∮ z in C(0, ρ), c j * (z ^ j / z ^ (k + 1))) =
          if j = k then (2 * Real.pi * Complex.I) * c k else 0 := fun j _ => by
      rw [circleIntegral.integral_const_mul]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have hcongr : Set.EqOn (fun z : ℂ => z ^ j / z ^ (j + 1)) (fun z => (z - 0)⁻¹)
            (Metric.sphere 0 ρ) := fun z hz => by
          have hz0 : z ≠ 0 := by
            intro h0
            have : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [h0, norm_zero] at this; linarith
          dsimp only
          rw [sub_zero, pow_succ]
          field_simp [hz0, pow_ne_zero j hz0]
        rw [circleIntegral.integral_congr hρ.le hcongr,
          circleIntegral.integral_sub_inv_of_mem_ball (by simp [hρ])]
        ring
      · simp only [hjk, ↓reduceIte]
        let m : ℤ := (j : ℤ) - ((k + 1 : ℕ) : ℤ)
        have hm_ne : m ≠ -1 := by dsimp [m]; omega
        have hcongr : Set.EqOn (fun z : ℂ => z ^ j / z ^ (k + 1)) (fun z => (z - 0) ^ m)
            (Metric.sphere 0 ρ) := fun z hz => by
          have hz0 : z ≠ 0 := by
            intro h0
            have : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [h0, norm_zero] at this; linarith
          dsimp only
          rw [sub_zero, show m = (j : ℤ) - ((k + 1 : ℕ) : ℤ) from rfl, zpow_sub₀ hz0,
            zpow_natCast, zpow_natCast]
        rw [circleIntegral.integral_congr hρ.le hcongr,
          circleIntegral.integral_sub_zpow_of_ne hm_ne 0 0 ρ]
        ring
    rw [Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq' (Finset.range N) k]
    simp [Finset.mem_range.mpr hNk]
  -- Show ∮ z in C(0, ρ), (1 / z^(k+1)) * M.Phi n z = (2πi) * c k.
  have hcirc_Phi : (∮ z in C(0, ρ), (1 / z ^ (k + 1)) * M.Phi n z) =
      (2 * Real.pi * Complex.I) * c k := by
    have hnorm_le : ∀ N > k,
        ‖(∮ z in C(0, ρ), (1 / z ^ (k + 1)) * M.Phi n z) - (2 * Real.pi * Complex.I) * c k‖ ≤
          2 * Real.pi * ρ * (B * q ^ N / ((1 - q) * ρ ^ (k + 1))) := fun N hNk => by
      rw [← hcirc_SN N hNk]
      have hint1 : CircleIntegrable (fun z : ℂ => (1 / z ^ (k + 1)) * M.Phi n z) 0 ρ := by
        refine ContinuousOn.circleIntegrable hρ.le ?_
        refine (continuousOn_const.div (continuousOn_pow (k + 1)) ?_).mul
          (M.hPhi_entire n).continuous.continuousOn
        intro z hz
        have hz0 : z ≠ 0 := by
          intro h0
          have : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          rw [h0, norm_zero] at this; linarith
        exact pow_ne_zero (k + 1) hz0
      have hint2 : CircleIntegrable
          (fun z : ℂ => (1 / z ^ (k + 1)) * ∑ j ∈ Finset.range N, c j * z ^ j) 0 ρ := by
        refine ContinuousOn.circleIntegrable hρ.le ?_
        refine (continuousOn_const.div (continuousOn_pow (k + 1)) ?_).mul
          (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pow j))
        intro z hz
        have hz0 : z ≠ 0 := by
          intro h0
          have : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          rw [h0, norm_zero] at this; linarith
        exact pow_ne_zero (k + 1) hz0
      rw [← circleIntegral.integral_sub hint1 hint2]
      have hcongr : (fun z : ℂ => (1 / z ^ (k + 1)) * M.Phi n z -
          (1 / z ^ (k + 1)) * ∑ j ∈ Finset.range N, c j * z ^ j) =
          fun z => (1 / z ^ (k + 1)) * (M.Phi n z - ∑ j ∈ Finset.range N, c j * z ^ j) := by
        ext z; ring
      rw [hcongr]
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz => ?_
      have hz_norm : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [norm_mul, norm_div, norm_one, norm_pow, hz_norm]
      have h1 := hS_approx N z hz
      calc 1 / ρ ^ (k + 1) * ‖M.Phi n z - ∑ j ∈ Finset.range N, c j * z ^ j‖
          ≤ 1 / ρ ^ (k + 1) * (B * q ^ N / (1 - q)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = B * q ^ N / ((1 - q) * ρ ^ (k + 1)) := by
            rw [one_div_mul_eq_div, div_div, mul_comm]
    have htend : Tendsto (fun N : ℕ =>
        2 * Real.pi * ρ * (B * q ^ N / ((1 - q) * ρ ^ (k + 1)))) atTop (nhds 0) := by
      have hq_tend : Tendsto (fun N : ℕ => q ^ N) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
      have hrew : (fun N : ℕ => 2 * Real.pi * ρ * (B * q ^ N / ((1 - q) * ρ ^ (k + 1)))) =
          fun N => (2 * Real.pi * ρ * B / ((1 - q) * ρ ^ (k + 1))) * q ^ N := by
        ext N; ring
      rw [hrew]
      simpa [mul_zero] using hq_tend.const_mul (2 * Real.pi * ρ * B / ((1 - q) * ρ ^ (k + 1)))
    have hnorm0' : ‖(∮ z in C(0, ρ), (1 / z ^ (k + 1)) * M.Phi n z) -
        (2 * Real.pi * Complex.I) * c k‖ ≤ 0 := by
      refine ge_of_tendsto htend ?_
      rw [Filter.eventually_atTop]
      exact ⟨k + 1, fun N hN => hnorm_le N hN⟩
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0')
  -- Apply M.hPhi_bound on sphere 0 ρ!
  have hbd_circ : ‖∮ z in C(0, ρ), (1 / z ^ (k + 1)) * M.Phi n z‖ ≤
      2 * Real.pi * ρ * (Real.exp (C.spin * ρ) / ρ ^ (k + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz => ?_
    have hz_norm : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [norm_mul, norm_div, norm_one, norm_pow, hz_norm]
    have hre : |z.re| ≤ ρ := by
      calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        _ = ρ := hz_norm
    have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
    have hPhi : ‖M.Phi n z‖ ≤ Real.exp (C.spin * ρ) :=
      (M.hPhi_bound n z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hS_nn))
    calc 1 / ρ ^ (k + 1) * ‖M.Phi n z‖
        ≤ 1 / ρ ^ (k + 1) * Real.exp (C.spin * ρ) :=
          mul_le_mul_of_nonneg_left hPhi (by positivity)
      _ = Real.exp (C.spin * ρ) / ρ ^ (k + 1) := by ring
  rw [hcirc_Phi, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hbd_circ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hrew_r : 2 * Real.pi * ρ * (Real.exp (C.spin * ρ) / ρ ^ (k + 1)) =
      2 * Real.pi * (Real.exp (C.spin * ρ) / ρ ^ k) := by
    rw [pow_succ]; field_simp [hρ.ne', pow_ne_zero k hρ.ne']
  rw [hrew_r] at hbd_circ
  have hnorm_c : ‖c k‖ ≤ Real.exp (C.spin * ρ) / ρ ^ k := le_of_mul_le_mul_left hbd_circ hpi
  have hceq : ‖c k‖ = |(M.zeroMoment n ![0, 0, 1] k) / (Nat.factorial k : ℝ)| := by
    dsimp [c, a]
    rw [show (M.zeroMoment n ![0, 0, 1] k : ℂ) / (Nat.factorial k : ℂ) =
      (((M.zeroMoment n ![0, 0, 1] k) / (Nat.factorial k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rwa [hceq] at hnorm_c

lemma kms_Phi_tendstoUniformlyOn {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (R : ℝ) (hR : 0 < R) :
    TendstoUniformlyOn M.Phi (sinhSinc M.m) atTop (Metric.closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let ρ : ℝ := 2 * R + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hR_lt : R / ρ ≤ 1 / 2 := by
    dsimp [ρ]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let E : ℝ := Real.exp (C.spin * ρ)
  have hE_pos : 0 < E := Real.exp_pos _
  let limCoeff : ℕ → ℝ := fun k =>
    M.m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k)
  -- Bound on limit coefficients: |limCoeff k / k!| ≤ E / ρ^k (actually ≤ (M.m)^k / k! ≤ exp(S ρ) / ρ^k)
  have hlim_bd : ∀ k : ℕ, |limCoeff k / (Nat.factorial k : ℝ)| ≤ E / ρ ^ k := fun k => by
    have hint_le : |(1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k| ≤ 1 := by
      rw [t08_part5_interval_moment k]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
      · simp
    have h1 : |limCoeff k| ≤ C.spin ^ k := by
      dsimp [limCoeff]
      rw [abs_mul, abs_of_nonneg (pow_nonneg M.hm_pos.le k)]
      calc M.m ^ k * |(1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k|
          ≤ M.m ^ k * 1 := mul_le_mul_of_nonneg_left hint_le (pow_nonneg M.hm_pos.le k)
        _ = M.m ^ k := mul_one _
        _ ≤ C.spin ^ k := pow_le_pow_left₀ M.hm_pos.le M.hm_le k
    have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
    have h2 : (C.spin * ρ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (C.spin * ρ) :=
      Real.pow_div_factorial_le_exp (C.spin * ρ) (mul_nonneg hS_nn hρ_pos.le) k
    rw [abs_div, Nat.abs_cast]
    calc |limCoeff k| / (Nat.factorial k : ℝ)
        ≤ C.spin ^ k / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = ((C.spin * ρ) ^ k / (Nat.factorial k : ℝ)) / ρ ^ k := by
          rw [mul_pow]; field_simp [pow_ne_zero k hρ_pos.ne']
      _ ≤ E / ρ ^ k := div_le_div_of_nonneg_right h2 (pow_nonneg hρ_pos.le k)
  -- Choose truncation N so tail 4 * E * (1/2)^N < ε / 2
  have hhalf_tend : Tendsto (fun N : ℕ => 4 * E * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (4 * E)
  have hN_ev := (tendsto_order.mp hhalf_tend).2 (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop] at hN_ev
  rcases hN_ev with ⟨N, hN_fn⟩
  have htail_lt : 4 * E * (1 / 2 : ℝ) ^ N < ε / 2 := hN_fn N le_rfl
  -- Finite prefix converges by Subgoal 2!
  have hu3 : ∑ a : Fin 3, ((![0, 0, 1] : Fin 3 → ℝ) a) ^ 2 = 1 := by
    simp [Fin.sum_univ_three]
  have hpref_tend : Tendsto (fun n : ℕ =>
      ∑ k ∈ Finset.range N,
        (R ^ k / (Nat.factorial k : ℝ)) * |M.zeroMoment n ![0, 0, 1] k - limCoeff k|)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range N, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum (Finset.range N) fun k _ => ?_
    have hk := kms_zeroMoment_tendsto M ![0, 0, 1] hu3 k
    have hsub : Tendsto (fun n => |M.zeroMoment n ![0, 0, 1] k - limCoeff k|) atTop (nhds 0) := by
      have h1 := hk.sub_const (limCoeff k)
      rw [sub_self] at h1
      simpa using h1.abs
    simpa [mul_zero] using hsub.const_mul (R ^ k / (Nat.factorial k : ℝ))
  filter_upwards [(tendsto_order.mp hpref_tend).2 (ε / 2) (half_pos hε)] with n hn z hz
  have hz_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hdiff_sum : HasSum (fun k : ℕ =>
      (z ^ k / (Nat.factorial k : ℂ)) *
        ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ))
      (M.Phi n z - sinhSinc M.m z) := by
    have h1 := M.hPhi_series n z
    have h2 := sinhSinc_hasSum_moments M.hm_pos z
    refine (h1.sub h2).congr_fun fun k => ?_
    dsimp [limCoeff]; push_cast; ring
  have hterm_bd : ∀ k : ℕ,
      ‖(z ^ k / (Nat.factorial k : ℂ)) *
        ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ)‖ ≤
        2 * E * (1 / 2 : ℝ) ^ k := fun k => by
    have hrew : (z ^ k / (Nat.factorial k : ℂ)) *
        ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ) =
        z ^ k * (((M.zeroMoment n ![0, 0, 1] k / (Nat.factorial k : ℝ) -
          limCoeff k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hrew, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have htri : |M.zeroMoment n ![0, 0, 1] k / (Nat.factorial k : ℝ) -
        limCoeff k / (Nat.factorial k : ℝ)| ≤ 2 * E / ρ ^ k := by
      have h1 := kms_zeroMoment_cauchy_bound M n k hρ_pos
      have h2 := hlim_bd k
      calc |M.zeroMoment n ![0, 0, 1] k / (Nat.factorial k : ℝ) -
              limCoeff k / (Nat.factorial k : ℝ)|
          ≤ |M.zeroMoment n ![0, 0, 1] k / (Nat.factorial k : ℝ)| +
            |limCoeff k / (Nat.factorial k : ℝ)| := abs_sub _ _
        _ ≤ E / ρ ^ k + E / ρ ^ k := add_le_add h1 h2
        _ = 2 * E / ρ ^ k := by ring
    calc ‖z‖ ^ k * |M.zeroMoment n ![0, 0, 1] k / (Nat.factorial k : ℝ) -
            limCoeff k / (Nat.factorial k : ℝ)|
        ≤ R ^ k * (2 * E / ρ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_le k) htri (abs_nonneg _)
            (pow_nonneg hR.le k)
      _ = 2 * E * (R / ρ) ^ k := by rw [div_pow]; ring
      _ ≤ 2 * E * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_lt k) (by positivity)
  have hgeom : HasSum (fun k : ℕ => 2 * E * (1 / 2 : ℝ) ^ (k + N)) (4 * E * (1 / 2 : ℝ) ^ N) := by
    have hrew : (fun k : ℕ => 2 * E * (1 / 2 : ℝ) ^ (k + N)) =
        fun k => (2 * E * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_add]; ring
    rw [hrew]
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 * E * (1 / 2 : ℝ) ^ N)
    convert h1 using 1
    ring
  have htail_hasSum := (hasSum_nat_add_iff' N).mpr hdiff_sum
  have htail_norm : ‖(M.Phi n z - sinhSinc M.m z) -
      ∑ k ∈ Finset.range N, (z ^ k / (Nat.factorial k : ℂ)) *
        ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ)‖ ≤
      4 * E * (1 / 2 : ℝ) ^ N := by
    have hsumm : Summable (fun k : ℕ =>
        ‖(z ^ (k + N) / (Nat.factorial (k + N) : ℂ)) *
          ((M.zeroMoment n ![0, 0, 1] (k + N) - limCoeff (k + N) : ℝ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hterm_bd (k + N)) hgeom.summable
    calc ‖(M.Phi n z - sinhSinc M.m z) -
            ∑ k ∈ Finset.range N, (z ^ k / (Nat.factorial k : ℂ)) *
              ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ)‖
        = ‖∑' k : ℕ, (z ^ (k + N) / (Nat.factorial (k + N) : ℂ)) *
            ((M.zeroMoment n ![0, 0, 1] (k + N) - limCoeff (k + N) : ℝ) : ℂ)‖ := by
          rw [htail_hasSum.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖(z ^ (k + N) / (Nat.factorial (k + N) : ℂ)) *
            ((M.zeroMoment n ![0, 0, 1] (k + N) - limCoeff (k + N) : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' k : ℕ, 2 * E * (1 / 2 : ℝ) ^ (k + N) :=
          hsumm.tsum_le_tsum (fun k => hterm_bd (k + N)) hgeom.summable
      _ = 4 * E * (1 / 2 : ℝ) ^ N := hgeom.tsum_eq
  have hpref_norm : ‖∑ k ∈ Finset.range N, (z ^ k / (Nat.factorial k : ℂ)) *
        ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ)‖ ≤
      ∑ k ∈ Finset.range N,
        (R ^ k / (Nat.factorial k : ℝ)) * |M.zeroMoment n ![0, 0, 1] k - limCoeff k| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_le k) (Nat.cast_nonneg _))
      (abs_nonneg _)
  rw [dist_comm, dist_eq_norm]
  have htri := norm_le_norm_sub_add (M.Phi n z - sinhSinc M.m z)
    (∑ k ∈ Finset.range N, (z ^ k / (Nat.factorial k : ℂ)) *
      ((M.zeroMoment n ![0, 0, 1] k - limCoeff k : ℝ) : ℂ))
  linarith

/-! ### Subgoal 4: First `K` pairs of simple purely imaginary Lee–Yang zeros -/

lemma sinhSinc_I_mul_im {m : ℝ} (y : ℝ) :
    (sinhSinc m (Complex.I * (y : ℂ))).im = 0 := by
  by_cases hy : y = 0
  · subst hy; simp [sinhSinc]
  · have hIy : Complex.I * (y : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy)
    simp only [sinhSinc, hIy, ↓reduceIte]
    have hmul : (m : ℂ) * (Complex.I * (y : ℂ)) = ((m * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.sinh_mul_I]
    have h1 : Complex.sin ((m * y : ℝ) : ℂ) * Complex.I / (((m * y : ℝ) : ℂ) * Complex.I) =
        ((Real.sin (m * y) / (m * y) : ℝ) : ℂ) := by
      rw [mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_sin, ← Complex.ofReal_div]
    rw [h1, Complex.ofReal_im]

lemma kms_lee_yang_zeros {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ y : Fin K → ℝ,
        (∀ j : Fin K,
          |y j - Real.pi * ((j.1 + 1 : ℕ) : ℝ) / M.m| < ε ∧
          M.Phi n (Complex.I * (y j : ℂ)) = 0 ∧
          M.Phi n (-Complex.I * (y j : ℂ)) = 0 ∧
          deriv (M.Phi n) (Complex.I * (y j : ℂ)) ≠ 0 ∧
          deriv (M.Phi n) (-Complex.I * (y j : ℂ)) ≠ 0) ∧
        (∀ t : ℂ, ‖t‖ ≤ ((K : ℝ) + 1 / 2) * Real.pi / M.m → M.Phi n t = 0 →
          ∃ j : Fin K,
            t = Complex.I * (y j : ℂ) ∨ t = -Complex.I * (y j : ℂ)) := by
  have hm_pos := M.hm_pos
  let yStar : Fin K → ℝ := fun j => Real.pi * ((j.1 + 1 : ℕ) : ℝ) / M.m
  let RK : ℝ := ((K : ℝ) + 1 / 2) * Real.pi / M.m
  have hRK_pos : 0 < RK := by dsimp [RK]; positivity
  let f : ℝ → ℝ := fun y => (sinhSinc M.m (Complex.I * (y : ℂ))).re
  let fn : ℕ → ℝ → ℝ := fun n y => (M.Phi n (Complex.I * (y : ℂ))).re
  have hf_diff : Differentiable ℝ f := fun y =>
    (hasDerivAt_re_I_mul_comp (sinhSinc_differentiable hm_pos) y).differentiableAt
  have hfn_diff : ∀ n, Differentiable ℝ (fn n) := fun n y =>
    (hasDerivAt_re_I_mul_comp (M.hPhi_entire n) y).differentiableAt
  have hf_deriv_cont : Continuous (deriv f) := by
    have heq : deriv f = fun (y : ℝ) => (deriv (sinhSinc M.m) (Complex.I * (y : ℂ)) * Complex.I).re :=
      funext fun y => deriv_re_I_mul_comp (sinhSinc_differentiable hm_pos) y
    rw [heq]
    exact Complex.continuous_re.comp
      (((differentiable_deriv_of_differentiable (sinhSinc_differentiable hm_pos)).continuous.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
  -- At each yStar j, f(yStar j) = 0 and deriv f (yStar j) ≠ 0
  have hf_zero_star : ∀ j : Fin K, f (yStar j) = 0 := fun j => by
    dsimp [f, yStar]
    have h0 : sinhSinc M.m (Complex.I * ((Real.pi * ((j.1 + 1 : ℕ) : ℝ) / M.m : ℝ) : ℂ)) = 0 := by
      rw [sinhSinc_eq_zero_iff hm_pos]
      exact ⟨((j.1 + 1 : ℕ) : ℤ), by positivity, by push_cast; rfl⟩
    rw [h0]; simp
  have hf_deriv_ne : ∀ j : Fin K, deriv f (yStar j) ≠ 0 := fun j => by
    -- Since (sinhSinc m (I * y)).im = 0 for all y, deriv (y ↦ sinhSinc m (I * y)) y is real
    -- and equals deriv (sinhSinc m) (I * y) * I ≠ 0!
    have hder_c : deriv (sinhSinc M.m) (Complex.I * (yStar j : ℂ)) ≠ 0 := by
      have h := sinhSinc_deriv_at_zero_ne_zero hm_pos (j := ((j.1 + 1 : ℕ) : ℤ)) (by positivity)
      simpa [yStar] using h
    have him0 : (deriv (sinhSinc M.m) (Complex.I * (yStar j : ℂ)) * Complex.I).im = 0 := by
      have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I (yStar j) := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := yStar j)).const_mul Complex.I
      have hcomp := ((sinhSinc_differentiable hm_pos) (Complex.I * (yStar j : ℂ))).hasDerivAt.comp
        (yStar j) hlin
      have him_d : HasDerivAt (fun u : ℝ => (sinhSinc M.m (Complex.I * (u : ℂ))).im)
          (deriv (sinhSinc M.m) (Complex.I * (yStar j : ℂ)) * Complex.I).im (yStar j) :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (yStar j) hcomp
      have him_const : (fun u : ℝ => (sinhSinc M.m (Complex.I * (u : ℂ))).im) = fun _ => 0 :=
        funext sinhSinc_I_mul_im
      rw [him_const] at him_d
      exact him_d.unique (hasDerivAt_const (yStar j) 0)
    rw [deriv_re_I_mul_comp (sinhSinc_differentiable hm_pos)]
    intro hre0
    have hprod0 : deriv (sinhSinc M.m) (Complex.I * (yStar j : ℂ)) * Complex.I = 0 :=
      Complex.ext hre0 him0
    exact (mul_ne_zero hder_c Complex.I_ne_zero) hprod0
  -- Choose uniform δ > 0 so that on each I_j = [yStar j - δ, yStar j + δ]:
  -- δ < ε, δ < π / (4 m), and deriv f maintains strict sign with |deriv f y| ≥ (1/2) |deriv f (yStar j)|.
  have hex_δj : ∀ j : Fin K, ∃ δj > 0, ∀ y, |y - yStar j| ≤ δj →
      |deriv f y - deriv f (yStar j)| ≤ |deriv f (yStar j)| / 2 := fun j => by
    have hc := hf_deriv_cont.continuousAt (x := yStar j)
    rw [Metric.continuousAt_iff] at hc
    rcases hc (|deriv f (yStar j)| / 2) (half_pos (abs_pos.mpr (hf_deriv_ne j))) with ⟨r, hr, hball⟩
    refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
    have hlt : dist y (yStar j) < r := by rw [Real.dist_eq]; linarith
    exact (hball hlt).le
  choose δj hδj_pos hδj_bd using hex_δj
  have hK_nonempty : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_min : ℝ := Finset.univ.inf' hK_nonempty δj
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_inf'_iff]; exact fun j _ => hδj_pos j
  let δ : ℝ := min (ε / 2) (min (Real.pi / (4 * M.m)) δ_min)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (by positivity) hδ_min_pos)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le_pi : δ ≤ Real.pi / (4 * M.m) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_j : ∀ j : Fin K, δ ≤ δj j := fun j =>
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ j)))
  let c_deriv : ℝ := (Finset.univ.inf' hK_nonempty fun j => |deriv f (yStar j)|) / 2
  have hc_deriv_pos : 0 < c_deriv := by
    dsimp [c_deriv]
    refine half_pos ?_
    rw [Finset.lt_inf'_iff]
    exact fun j _ => abs_pos.mpr (hf_deriv_ne j)
  have hc_deriv_le : ∀ j : Fin K, c_deriv ≤ |deriv f (yStar j)| / 2 := fun j => by
    dsimp [c_deriv]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (by norm_num)
  -- Each interval [yStar j - δ, yStar j + δ] lies inside (0, RK).
  have hIj_sub : ∀ j : Fin K, ∀ y ∈ Set.Icc (yStar j - δ) (yStar j + δ), y ∈ Set.Icc 0 RK := by
    intro j y hy
    have hj_ge1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
    have hj_leK : ((j.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2
    have hyStar_ge : Real.pi / M.m ≤ yStar j := by
      dsimp [yStar]; rw [div_le_div_iff_of_pos_right hm_pos]; nlinarith [Real.pi_pos]
    have hyStar_le : yStar j ≤ (K : ℝ) * Real.pi / M.m := by
      dsimp [yStar]; rw [div_le_div_iff_of_pos_right hm_pos]; nlinarith [Real.pi_pos]
    constructor
    · have : Real.pi / (4 * M.m) < Real.pi / M.m := by
        rw [div_lt_div_iff₀ (by positivity) hm_pos]; nlinarith [Real.pi_pos]
      linarith [hy.1]
    · have : (K : ℝ) * Real.pi / M.m + Real.pi / (4 * M.m) ≤ RK := by
        dsimp [RK]
        rw [show (K : ℝ) * Real.pi / M.m + Real.pi / (4 * M.m) =
          ((K : ℝ) + 1 / 4) * Real.pi / M.m by ring]
        rw [div_le_div_iff_of_pos_right hm_pos]
        nlinarith [Real.pi_pos]
      linarith [hy.2]
  -- Compact complement S_out = [0, RK] \ ⋃_j (yStar j - δ, yStar j + δ) where f ≠ 0
  let U_open : Set ℝ := ⋃ j : Fin K, Set.Ioo (yStar j - δ) (yStar j + δ)
  have hU_open : IsOpen U_open := isOpen_iUnion fun _ => isOpen_Ioo
  let S_out : Set ℝ := Set.Icc 0 RK \ U_open
  have hS_compact : IsCompact S_out := isCompact_Icc.diff hU_open
  have hS_ne : ∀ y ∈ S_out, f y ≠ 0 := by
    intro y hy hfy0
    have hI0 : sinhSinc M.m (Complex.I * (y : ℂ)) = 0 :=
      Complex.ext hfy0 (sinhSinc_I_mul_im y)
    rw [sinhSinc_eq_zero_iff hm_pos] at hI0
    rcases hI0 with ⟨k, hk_ne, hk_eq⟩
    have hy_eq : y = Real.pi * (k : ℝ) / M.m := by
      have h1 := congr_arg (fun z => (z / Complex.I).re) hk_eq
      simp [Complex.I_ne_zero] at h1
      exact h1
    have hy0 : 0 ≤ y := hy.1.1
    have hyRK : y ≤ RK := hy.1.2
    have hk_pos : 0 < k := by
      by_contra hle
      push Not at hle
      have hk_neg : k ≤ -1 := by omega
      have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
      have : y < 0 := by
        rw [hy_eq]
        exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hm_pos
      linarith
    have hk_leK : k ≤ (K : ℤ) := by
      by_contra hgt
      push Not at hgt
      have hk_ge : ((K : ℤ) + 1 : ℤ) ≤ k := by omega
      have hk_r : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      have : RK < y := by
        rw [hy_eq]; dsimp [RK]
        rw [div_lt_div_iff_of_pos_right hm_pos]
        nlinarith [Real.pi_pos]
      linarith
    have hk_nat_lt : (k - 1).toNat < K := by omega
    let j : Fin K := ⟨(k - 1).toNat, hk_nat_lt⟩
    have hj_eq : y = yStar j := by
      rw [hy_eq]; dsimp [yStar, j]
      have hk_cast : ((k - 1).toNat + 1 : ℕ) = (k : ℤ) := by omega
      congr 2
      exact_mod_cast hk_cast.symm
    have hmemU : y ∈ U_open := by
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      rw [hj_eq]
      exact ⟨by linarith, by linarith⟩
    exact hy.2 hmemU
  -- Extract strictly positive lower bound c_out > 0 of |f| on S_out (0 ∈ S_out so S_out is nonempty)
  have h0_mem_S : (0 : ℝ) ∈ S_out := by
    refine ⟨⟨le_rfl, hRK_pos.le⟩, ?_⟩
    simp only [U_open, Set.mem_iUnion, Set.mem_Ioo, not_exists, not_and]
    intro j hlt
    have hj_ge1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
    have hyStar_ge : Real.pi / M.m ≤ yStar j := by
      dsimp [yStar]; rw [div_le_div_iff_of_pos_right hm_pos]; nlinarith [Real.pi_pos]
    have : Real.pi / (4 * M.m) < Real.pi / M.m := by
      rw [div_lt_div_iff₀ (by positivity) hm_pos]; nlinarith [Real.pi_pos]
    linarith
  have hS_nonempty : S_out.Nonempty := ⟨0, h0_mem_S⟩
  have hcont_abs : ContinuousOn (fun y => |f y|) S_out := hf_diff.continuous.abs.continuousOn
  rcases hS_compact.exists_isMinOn hS_nonempty hcont_abs with ⟨y_min, hy_min_mem, hy_min⟩
  let c_out : ℝ := |f y_min|
  have hc_out_pos : 0 < c_out := abs_pos.mpr (hS_ne y_min hy_min_mem)
  have hc_out_le : ∀ y ∈ S_out, c_out ≤ |f y| := fun y hy => hy_min hy
  -- Notice endpoints yStar j ± δ lie in S_out!
  have hend_mem_S : ∀ j : Fin K, (yStar j - δ) ∈ S_out ∧ (yStar j + δ) ∈ S_out := fun j => by
    have hnotU : ∀ x : ℝ, (∀ i : Fin K, δ ≤ |x - yStar i|) → x ∉ U_open := by
      intro x hx hU
      rcases Set.mem_iUnion.mp hU with ⟨i, hi1, hi2⟩
      have h1 : |x - yStar i| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [hx i]
    have hsep : ∀ i : Fin K, i ≠ j → Real.pi / M.m ≤ |yStar j - yStar i| := fun i hij => by
      dsimp [yStar]
      rw [← sub_div, abs_div, abs_of_pos hm_pos, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
      rw [div_le_div_iff_of_pos_right hm_pos]
      have hne_nat : j.1 ≠ i.1 := fun h => hij (Fin.ext h).symm
      have hge1 : (1 : ℝ) ≤ |((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
          push_cast; rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
          push_cast; rw [abs_of_pos (by linarith)]; linarith
      nlinarith [Real.pi_pos]
    constructor
    · refine ⟨hIj_sub j (yStar j - δ) ⟨le_rfl, by linarith⟩, hnotU _ fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [abs_of_pos hδ_pos]
      · have h1 := hsep i hij
        have htri : |yStar j - yStar i| ≤ |(yStar j - δ) - yStar i| + δ := by
          have : yStar j - yStar i = ((yStar j - δ) - yStar i) + δ := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by rw [abs_of_pos hδ_pos])
        have : 2 * δ ≤ Real.pi / M.m := by
          have : 2 * (Real.pi / (4 * M.m)) ≤ Real.pi / M.m := by
            rw [show 2 * (Real.pi / (4 * M.m)) = Real.pi / (2 * M.m) by ring,
              div_le_div_iff₀ (by positivity) hm_pos]
            nlinarith [Real.pi_pos]
          linarith
        linarith
    · refine ⟨hIj_sub j (yStar j + δ) ⟨by linarith, le_rfl⟩, hnotU _ fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [abs_of_pos hδ_pos]
      · have h1 := hsep i hij
        have htri : |yStar j - yStar i| ≤ |(yStar j + δ) - yStar i| + δ := by
          have : yStar j - yStar i = ((yStar j + δ) - yStar i) + (-δ) := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos hδ_pos])
        have : 2 * δ ≤ Real.pi / M.m := by
          have : 2 * (Real.pi / (4 * M.m)) ≤ Real.pi / M.m := by
            rw [show 2 * (Real.pi / (4 * M.m)) = Real.pi / (2 * M.m) by ring,
              div_le_div_iff₀ (by positivity) hm_pos]
            nlinarith [Real.pi_pos]
          linarith
        linarith
  -- Uniform convergence of M.Phi n and deriv (M.Phi n) on closedBall 0 RK
  have hunif0 : TendstoUniformlyOn M.Phi (sinhSinc M.m) atTop (Metric.closedBall 0 (RK + 1)) :=
    kms_Phi_tendstoUniformlyOn M (RK + 1) (by linarith)
  have hunif1 : TendstoUniformlyOn (fun n z => deriv (M.Phi n) z) (deriv (sinhSinc M.m))
      atTop (Metric.closedBall 0 RK) :=
    tendstoUniformlyOn_deriv_closedBall M.hPhi_entire (sinhSinc_differentiable hm_pos) hunif0
  rw [Metric.tendstoUniformlyOn_iff] at hunif0 hunif1
  have hev0 := hunif0 (c_out / 2) (half_pos hc_out_pos)
  have hev1 := hunif1 (c_deriv / 2) (half_pos hc_deriv_pos)
  rw [Filter.eventually_atTop] at hev0 hev1
  rcases hev0 with ⟨N₁, hN₁⟩
  rcases hev1 with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hfn_close : ∀ y ∈ Set.Icc 0 RK, |fn n y - f y| < c_out / 2 := fun y hy => by
    have hmem : Complex.I * (y : ℂ) ∈ Metric.closedBall (0 : ℂ) (RK + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hy.1]
      linarith [hy.2]
    have hlt := hN₁ n hn1 (Complex.I * (y : ℂ)) hmem
    rw [dist_comm, dist_eq_norm] at hlt
    dsimp [fn, f]
    rw [← Complex.sub_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
  have hdfn_close : ∀ y ∈ Set.Icc 0 RK, |deriv (fn n) y - deriv f y| < c_deriv / 2 := fun y hy => by
    have hmem : Complex.I * (y : ℂ) ∈ Metric.closedBall (0 : ℂ) RK := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hy.1]
      exact hy.2
    have hlt := hN₂ n hn2 (Complex.I * (y : ℂ)) hmem
    rw [dist_comm, dist_eq_norm] at hlt
    rw [deriv_re_I_mul_comp (M.hPhi_entire n), deriv_re_I_mul_comp (sinhSinc_differentiable hm_pos),
      ← Complex.sub_re, ← sub_mul]
    calc |((deriv (M.Phi n) (Complex.I * (y : ℂ)) -
              deriv (sinhSinc M.m) (Complex.I * (y : ℂ))) * Complex.I).re|
        ≤ ‖(deriv (M.Phi n) (Complex.I * (y : ℂ)) -
              deriv (sinhSinc M.m) (Complex.I * (y : ℂ))) * Complex.I‖ := Complex.abs_re_le_norm _
      _ = ‖deriv (M.Phi n) (Complex.I * (y : ℂ)) -
              deriv (sinhSinc M.m) (Complex.I * (y : ℂ))‖ := by rw [norm_mul, Complex.norm_I, mul_one]
      _ < c_deriv / 2 := hlt
  -- On each interval I_j = [yStar j - δ, yStar j + δ], fn n has a unique zero y_j in (yStar j - δ, yStar j + δ)
  -- and deriv (fn n) maintains constant nonzero sign on I_j!
  have hex_root : ∀ j : Fin K, ∃ yj : ℝ,
      |yj - yStar j| < δ ∧
      fn n yj = 0 ∧
      deriv (fn n) yj ≠ 0 ∧
      (∀ y ∈ Set.Icc (yStar j - δ) (yStar j + δ), fn n y = 0 → y = yj) := fun j => by
    have hsign_f : (∀ y ∈ Set.Icc (yStar j - δ) (yStar j + δ), c_deriv ≤ deriv f y) ∨
        (∀ y ∈ Set.Icc (yStar j - δ) (yStar j + δ), deriv f y ≤ -c_deriv) := by
      have hcd := hc_deriv_le j
      rcases lt_or_gt_of_ne (hf_deriv_ne j) with hneg | hpos
      · right
        intro y hy
        have h1 := hδj_bd j y (le_trans (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          (hδ_le_j j))
        rw [abs_of_neg hneg] at h1 hcd
        linarith [(abs_le.mp h1).2]
      · left
        intro y hy
        have h1 := hδj_bd j y (le_trans (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          (hδ_le_j j))
        rw [abs_of_pos hpos] at h1 hcd
        linarith [(abs_le.mp h1).1]
    have hI_le : yStar j - δ ≤ yStar j + δ := by linarith
    rcases hsign_f with hpos_f | hneg_f
    · -- Increasing case: deriv f ≥ c_deriv and deriv (fn n) > c_deriv / 2 > 0 on I_j
      have hpos_fn : ∀ y ∈ Set.Icc (yStar j - δ) (yStar j + δ), 0 < deriv (fn n) y := fun y hy => by
        have h1 := hpos_f y hy
        have h2 := hdfn_close y (hIj_sub j y hy)
        linarith [(abs_lt.mp h2).1]
      have hf_strict : StrictMonoOn f (Set.Icc (yStar j - δ) (yStar j + δ)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hf_diff.continuous.continuousOn fun y hy => by
          have hy' : y ∈ Set.Icc (yStar j - δ) (yStar j + δ) := interior_subset hy
          linarith [hpos_f y hy']
      have hfn_strict : StrictMonoOn (fn n) (Set.Icc (yStar j - δ) (yStar j + δ)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (hfn_diff n).continuous.continuousOn fun y hy =>
          hpos_fn y (interior_subset hy)
      have hf_l : f (yStar j - δ) < 0 := by
        rw [← hf_zero_star j]
        exact hf_strict ⟨le_rfl, hI_le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hf_r : 0 < f (yStar j + δ) := by
        rw [← hf_zero_star j]
        exact hf_strict ⟨by linarith, by linarith⟩ ⟨hI_le, le_rfl⟩ (by linarith)
      have hfn_l : fn n (yStar j - δ) < 0 := by
        have hcout := hc_out_le _ (hend_mem_S j).1
        rw [abs_of_neg hf_l] at hcout
        have hcl := hfn_close _ (hIj_sub j _ ⟨le_rfl, hI_le⟩)
        linarith [(abs_lt.mp hcl).2]
      have hfn_r : 0 < fn n (yStar j + δ) := by
        have hcout := hc_out_le _ (hend_mem_S j).2
        rw [abs_of_pos hf_r] at hcout
        have hcl := hfn_close _ (hIj_sub j _ ⟨hI_le, le_rfl⟩)
        linarith [(abs_lt.mp hcl).1]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (fn n (yStar j - δ)) (fn n (yStar j + δ)) :=
        ⟨hfn_l.le, hfn_r.le⟩
      rcases intermediate_value_Icc hI_le (hfn_diff n).continuous.continuousOn h0_mem with
        ⟨yj, hyj_mem, hyj_zero⟩
      have hyj_ne_l : yj ≠ yStar j - δ := fun h => by rw [h] at hyj_zero; linarith
      have hyj_ne_r : yj ≠ yStar j + δ := fun h => by rw [h] at hyj_zero; linarith
      refine ⟨yj, abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hyj_mem.1 hyj_ne_l.symm],
        by linarith [lt_of_le_of_ne hyj_mem.2 hyj_ne_r]⟩, hyj_zero, (hpos_fn yj hyj_mem).ne', ?_⟩
      intro y hy hfy
      exact hfn_strict.injOn hy hyj_mem (hfy.trans hyj_zero.symm)
    · -- Decreasing case: deriv f ≤ -c_deriv and deriv (fn n) < -c_deriv / 2 < 0 on I_j
      have hneg_fn : ∀ y ∈ Set.Icc (yStar j - δ) (yStar j + δ), deriv (fn n) y < 0 := fun y hy => by
        have h1 := hneg_f y hy
        have h2 := hdfn_close y (hIj_sub j y hy)
        linarith [(abs_lt.mp h2).2]
      have hf_strict : StrictAntiOn f (Set.Icc (yStar j - δ) (yStar j + δ)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) hf_diff.continuous.continuousOn fun y hy => by
          have hy' : y ∈ Set.Icc (yStar j - δ) (yStar j + δ) := interior_subset hy
          linarith [hneg_f y hy']
      have hfn_strict : StrictAntiOn (fn n) (Set.Icc (yStar j - δ) (yStar j + δ)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) (hfn_diff n).continuous.continuousOn fun y hy =>
          hneg_fn y (interior_subset hy)
      have hf_l : 0 < f (yStar j - δ) := by
        rw [← hf_zero_star j]
        exact hf_strict ⟨le_rfl, hI_le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hf_r : f (yStar j + δ) < 0 := by
        rw [← hf_zero_star j]
        exact hf_strict ⟨by linarith, by linarith⟩ ⟨hI_le, le_rfl⟩ (by linarith)
      have hfn_l : 0 < fn n (yStar j - δ) := by
        have hcout := hc_out_le _ (hend_mem_S j).1
        rw [abs_of_pos hf_l] at hcout
        have hcl := hfn_close _ (hIj_sub j _ ⟨le_rfl, hI_le⟩)
        linarith [(abs_lt.mp hcl).1]
      have hfn_r : fn n (yStar j + δ) < 0 := by
        have hcout := hc_out_le _ (hend_mem_S j).2
        rw [abs_of_neg hf_r] at hcout
        have hcl := hfn_close _ (hIj_sub j _ ⟨hI_le, le_rfl⟩)
        linarith [(abs_lt.mp hcl).2]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (fn n (yStar j + δ)) (fn n (yStar j - δ)) :=
        ⟨hfn_r.le, hfn_l.le⟩
      rcases intermediate_value_Icc' hI_le (hfn_diff n).continuous.continuousOn h0_mem with
        ⟨yj, hyj_mem, hyj_zero⟩
      have hyj_ne_l : yj ≠ yStar j - δ := fun h => by rw [h] at hyj_zero; linarith
      have hyj_ne_r : yj ≠ yStar j + δ := fun h => by rw [h] at hyj_zero; linarith
      refine ⟨yj, abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hyj_mem.1 hyj_ne_l.symm],
        by linarith [lt_of_le_of_ne hyj_mem.2 hyj_ne_r]⟩, hyj_zero, (hneg_fn yj hyj_mem).ne, ?_⟩
      intro y hy hfy
      exact hfn_strict.injOn hy hyj_mem (hfy.trans hyj_zero.symm)
  choose y hy_dist hy_zero hy_der hy_uniq using hex_root
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hPhi_pos : M.Phi n (Complex.I * (y j : ℂ)) = 0 :=
      Complex.ext (hy_zero j) (M.hPhi_real_imag n (y j))
    have hPhi_neg : M.Phi n (-Complex.I * (y j : ℂ)) = 0 := by
      have heq : -Complex.I * (y j : ℂ) = -(Complex.I * (y j : ℂ)) := by ring
      rw [heq, M.hPhi_even n, hPhi_pos]
    have hder_pos : deriv (M.Phi n) (Complex.I * (y j : ℂ)) ≠ 0 := by
      intro h0
      have h1 : deriv (fn n) (y j) = 0 := by
        rw [deriv_re_I_mul_comp (M.hPhi_entire n), h0, zero_mul, Complex.zero_re]
      exact hy_der j h1
    have hder_neg : deriv (M.Phi n) (-Complex.I * (y j : ℂ)) ≠ 0 := by
      have heq : -Complex.I * (y j : ℂ) = -(Complex.I * (y j : ℂ)) := by ring
      rw [heq, deriv_neg_of_even (M.hPhi_entire n) (M.hPhi_even n)]
      exact neg_ne_zero.mpr hder_pos
    exact ⟨lt_trans (hy_dist j) hδ_lt_ε, hPhi_pos, hPhi_neg, hder_pos, hder_neg⟩
  · intro t ht_norm ht_zero
    have ht_re : t.re = 0 := M.hPhi_zeros_imag n t ht_zero
    have ht_eq : t = Complex.I * (t.im : ℂ) := by
      apply Complex.ext <;> simp [ht_re]
    have him_le : |t.im| ≤ RK := by
      have h1 : ‖t‖ = |t.im| := by
        conv_lhs => rw [ht_eq]
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith
    let a : ℝ := |t.im|
    have ha_mem : a ∈ Set.Icc 0 RK := ⟨abs_nonneg _, him_le⟩
    have hfa_zero : fn n a = 0 := by
      dsimp [fn, a]
      rcases le_or_gt 0 t.im with hnn | hneg
      · rw [abs_of_nonneg hnn, ← ht_eq, ht_zero, Complex.zero_re]
      · rw [abs_of_neg hneg]
        have h1 : Complex.I * ((-t.im : ℝ) : ℂ) = -t := by
          conv_rhs => rw [ht_eq]
          push_cast; ring
        rw [h1, M.hPhi_even n, ht_zero, Complex.zero_re]
    have ha_not_S : a ∉ S_out := by
      intro haS
      have h1 := hc_out_le a haS
      have h2 := hfn_close a ha_mem
      rw [hfa_zero, zero_sub, abs_neg] at h2
      linarith
    have ha_U : a ∈ U_open := by
      by_contra hnot
      exact ha_not_S ⟨ha_mem, hnot⟩
    rcases Set.mem_iUnion.mp ha_U with ⟨j, hj1, hj2⟩
    have ha_eq : a = y j := hy_uniq j a ⟨hj1.le, hj2.le⟩ hfa_zero
    refine ⟨j, ?_⟩
    rcases le_or_gt 0 t.im with hnn | hneg
    · left
      rw [ht_eq, ← abs_of_nonneg hnn]
      exact congr_arg (fun r : ℝ => Complex.I * (r : ℂ)) ha_eq
    · right
      have him_eq : t.im = -y j := by
        have : -t.im = y j := by dsimp [a] at ha_eq; rwa [abs_of_neg hneg] at ha_eq
        linarith
      rw [ht_eq, him_eq]; push_cast; ring

/-! ### Subgoal 5: Uniform Langevin magnetization & susceptibility on `[-R, R]` -/

lemma sinhSinc_langevin_identities {m : ℝ} (hm : 0 < m) :
    (∀ ξ : ℝ,
      deriv (fun x : ℝ => (sinhSinc m (x : ℂ)).re) ξ / (sinhSinc m (ξ : ℂ)).re =
        langevinMag m ξ) ∧
    (∀ ξ : ℝ,
      deriv (fun y : ℝ =>
        deriv (fun x : ℝ => (sinhSinc m (x : ℂ)).re) y / (sinhSinc m (y : ℂ)).re) ξ =
        langevinSusc m ξ) := by
  have hS_diff := sinhSinc_differentiable hm
  have hS1_diff := differentiable_deriv_of_differentiable hS_diff
  let g : ℝ → ℝ := fun x => (sinhSinc m (x : ℂ)).re
  let g' : ℝ → ℝ := deriv g
  have hg'_eq : g' = fun (x : ℝ) => (deriv (sinhSinc m) (x : ℂ)).re :=
    funext fun x => deriv_re_ofReal_comp hS_diff x
  have hmag : ∀ ξ : ℝ, g' ξ / g ξ = langevinMag m ξ := fun ξ => by
    by_cases hξ : ξ = 0
    · subst hξ
      have hd0 : deriv (sinhSinc m) 0 = 0 := (sinhSinc_hasDerivAt_zero hm).deriv
      rw [hg'_eq]
      dsimp only
      rw [Complex.ofReal_zero, hd0]
      simp [g, sinhSinc, langevinMag]
    · exact (sinhSinc_langevin_derivs hm hξ).1
  refine ⟨hmag, fun ξ => ?_⟩
  have hfun_eq : (fun y : ℝ => g' y / g y) = langevinMag m := funext hmag
  rw [hfun_eq]
  by_cases hξ : ξ = 0
  · subst hξ
    -- Both deriv (g' / g) and langevinSusc m are continuous at 0 and agree on {y ≠ 0}!
    have hg_pos : ∀ x : ℝ, g x ≠ 0 := fun x => by linarith [sinhSinc_re_ge_one hm x]
    have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
      rw [hg'_eq]; exact hasDerivAt_re_ofReal_comp hS_diff x
    have hg'_hasDeriv : ∀ x : ℝ, HasDerivAt g' ((deriv (deriv (sinhSinc m)) (x : ℂ)).re) x := by
      intro x; rw [hg'_eq]; exact hasDerivAt_re_ofReal_comp hS1_diff x
    have hq_hasDeriv : ∀ x : ℝ, HasDerivAt (langevinMag m)
        (((deriv (deriv (sinhSinc m)) (x : ℂ)).re * g x - g' x * g' x) / (g x) ^ 2) x := fun x => by
      rw [← hfun_eq]
      exact (hg'_hasDeriv x).div (hg_hasDeriv x) (hg_pos x)
    let rhs : ℝ → ℝ := fun x =>
      ((deriv (deriv (sinhSinc m)) (x : ℂ)).re * g x - g' x * g' x) / (g x) ^ 2
    have hrhs_cont : Continuous rhs := by
      have hS2_cont : Continuous (fun x : ℝ => (deriv (deriv (sinhSinc m)) (x : ℂ)).re) :=
        Complex.continuous_re.comp
          ((differentiable_deriv_of_differentiable hS1_diff).continuous.comp Complex.continuous_ofReal)
      have hg_cont : Continuous g :=
        Complex.continuous_re.comp (hS_diff.continuous.comp Complex.continuous_ofReal)
      have hg'_cont : Continuous g' := by
        rw [hg'_eq]
        exact Complex.continuous_re.comp (hS1_diff.continuous.comp Complex.continuous_ofReal)
      exact ((hS2_cont.mul hg_cont).sub (hg'_cont.mul hg'_cont)).div (hg_cont.pow 2)
        (fun x => pow_ne_zero 2 (hg_pos x))
    have hagree : ∀ x : ℝ, x ≠ 0 → rhs x = langevinSusc m x := fun x hx => by
      dsimp [rhs]
      rw [← (hq_hasDeriv x).deriv, (sinhSinc_langevin_derivs hm hx).2]
    have ht1 : Tendsto rhs (𝓝[≠] 0) (nhds (rhs 0)) :=
      hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (langevinSusc m) (𝓝[≠] 0) (nhds (m ^ 2 / 3)) :=
      (langevinSusc_tendsto_zero hm).mono_left nhdsWithin_le_nhds
    have ht1' : Tendsto (langevinSusc m) (𝓝[≠] 0) (nhds (rhs 0)) :=
      ht1.congr' (eventually_nhdsWithin_of_forall fun x hx => hagree x hx)
    have hval : rhs 0 = m ^ 2 / 3 := tendsto_nhds_unique ht1' ht2
    rw [(hq_hasDeriv 0).deriv]
    change rhs 0 = langevinSusc m 0
    rw [hval]
    simp [langevinSusc]
  · exact (sinhSinc_langevin_derivs hm hξ).2

lemma kms_langevin_uniform {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (R : ℝ) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun n (ξ : ℝ) =>
        deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) ξ / (M.Phi n (ξ : ℂ)).re)
      (langevinMag M.m) atTop (Set.Icc (-R) R) ∧
    TendstoUniformlyOn
      (fun n (ξ : ℝ) =>
        deriv (fun y : ℝ =>
          deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) y / (M.Phi n (y : ℂ)).re) ξ)
      (langevinSusc M.m) atTop (Set.Icc (-R) R) := by
  have hS_diff := sinhSinc_differentiable M.hm_pos
  have hS1_diff := differentiable_deriv_of_differentiable hS_diff
  have hS2_diff := differentiable_deriv_of_differentiable hS1_diff
  -- Uniform convergence of Φ_n, Φ_n', Φ_n'' on closedBall 0 (R + 1)
  have hunif0 : TendstoUniformlyOn M.Phi (sinhSinc M.m) atTop (Metric.closedBall 0 ((R + 1) + 1 + 1)) :=
    kms_Phi_tendstoUniformlyOn M ((R + 1) + 1 + 1) (by linarith)
  have hunif1 : TendstoUniformlyOn (fun n z => deriv (M.Phi n) z) (deriv (sinhSinc M.m))
      atTop (Metric.closedBall 0 ((R + 1) + 1)) :=
    tendstoUniformlyOn_deriv_closedBall M.hPhi_entire hS_diff hunif0
  have hunif2 : TendstoUniformlyOn (fun n z => deriv (deriv (M.Phi n)) z)
      (deriv (deriv (sinhSinc M.m))) atTop (Metric.closedBall 0 (R + 1)) :=
    tendstoUniformlyOn_deriv_closedBall (fun n => differentiable_deriv_of_differentiable (M.hPhi_entire n))
      hS1_diff hunif1
  -- Restrict to real functions on [-R - 1, R + 1]
  let g : ℝ → ℝ := fun x => (sinhSinc M.m (x : ℂ)).re
  let g1 : ℝ → ℝ := fun x => (deriv (sinhSinc M.m) (x : ℂ)).re
  let g2 : ℝ → ℝ := fun x => (deriv (deriv (sinhSinc M.m)) (x : ℂ)).re
  let gn : ℕ → ℝ → ℝ := fun n x => (M.Phi n (x : ℂ)).re
  let g1n : ℕ → ℝ → ℝ := fun n x => (deriv (M.Phi n) (x : ℂ)).re
  let g2n : ℕ → ℝ → ℝ := fun n x => (deriv (deriv (M.Phi n)) (x : ℂ)).re
  have hIcc_sub : ∀ {r s : ℝ}, r ≤ s → ∀ x ∈ Set.Icc (-r) r, (x : ℂ) ∈ Metric.closedBall (0 : ℂ) s := by
    intro r s hrs x hx
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans hrs
  have h_unif_g : TendstoUniformlyOn gn g atTop (Set.Icc (-(R + 1)) (R + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif0 ⊢
    intro ε hε
    filter_upwards [hunif0 ε hε] with n hn x hx
    have hlt := hn (x : ℂ) (hIcc_sub (by linarith) x hx)
    rw [Real.dist_eq, ← Complex.sub_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (by simpa [dist_eq_norm] using hlt)
  have h_unif_g1 : TendstoUniformlyOn g1n g1 atTop (Set.Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif1 ⊢
    intro ε hε
    filter_upwards [hunif1 ε hε] with n hn x hx
    have hlt := hn (x : ℂ) (hIcc_sub (by linarith) x hx)
    rw [Real.dist_eq, ← Complex.sub_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (by simpa [dist_eq_norm] using hlt)
  have h_unif_g2 : TendstoUniformlyOn g2n g2 atTop (Set.Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif2 ⊢
    intro ε hε
    filter_upwards [hunif2 ε hε] with n hn x hx
    have hlt := hn (x : ℂ) (hIcc_sub (by linarith) x hx)
    rw [Real.dist_eq, ← Complex.sub_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (by simpa [dist_eq_norm] using hlt)
  -- Bounds on compact [-R, R] for g, g1, g2
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (hS_diff.continuous.comp Complex.continuous_ofReal)
  have hg1_cont : Continuous g1 :=
    Complex.continuous_re.comp (hS1_diff.continuous.comp Complex.continuous_ofReal)
  have hg2_cont : Continuous g2 :=
    Complex.continuous_re.comp (hS2_diff.continuous.comp Complex.continuous_ofReal)
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  rcases isCompact_Icc.exists_isMaxOn hne hg_cont.abs.continuousOn with ⟨x0, _, hx0⟩
  rcases isCompact_Icc.exists_isMaxOn hne hg1_cont.abs.continuousOn with ⟨x1, _, hx1⟩
  rcases isCompact_Icc.exists_isMaxOn hne hg2_cont.abs.continuousOn with ⟨x2, _, hx2⟩
  let M0 : ℝ := |g x0| + 1
  let M1 : ℝ := |g1 x1| + 1
  let M2 : ℝ := |g2 x2| + 1
  have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
  have hM1_pos : 0 < M1 := by dsimp [M1]; positivity
  have hM2_pos : 0 < M2 := by dsimp [M2]; positivity
  have hbd0 : ∀ x ∈ Set.Icc (-R) R, |g x| ≤ M0 := fun x hx => by
    have : |g x| ≤ |g x0| := hx0 hx
    dsimp [M0]; linarith
  have hbd1 : ∀ x ∈ Set.Icc (-R) R, |g1 x| ≤ M1 := fun x hx => by
    have : |g1 x| ≤ |g1 x1| := hx1 hx
    dsimp [M1]; linarith
  have hbd2 : ∀ x ∈ Set.Icc (-R) R, |g2 x| ≤ M2 := fun x hx => by
    have : |g2 x| ≤ |g2 x2| := hx2 hx
    dsimp [M2]; linarith
  have hident := sinhSinc_langevin_identities M.hm_pos
  have hmag_eq : ∀ ξ : ℝ, g1 ξ / g ξ = langevinMag M.m ξ := fun ξ => by
    have h1 := hident.1 ξ
    rwa [deriv_re_ofReal_comp hS_diff] at h1
  have hsusc_eq : ∀ ξ : ℝ, (g2 ξ * g ξ - g1 ξ ^ 2) / g ξ ^ 2 = langevinSusc M.m ξ := fun ξ => by
    have h1 := hident.2 ξ
    have hfun : (fun y : ℝ => deriv (fun x : ℝ => (sinhSinc M.m (x : ℂ)).re) y /
        (sinhSinc M.m (y : ℂ)).re) = fun y => g1 y / g y := by
      ext y; rw [deriv_re_ofReal_comp hS_diff]
    rw [hfun] at h1
    have hg_pos : g ξ ≠ 0 := by linarith [sinhSinc_re_ge_one M.hm_pos ξ]
    have hd : HasDerivAt (fun y : ℝ => g1 y / g y)
        ((g2 ξ * g ξ - g1 ξ * g1 ξ) / g ξ ^ 2) ξ :=
      (hasDerivAt_re_ofReal_comp hS1_diff ξ).div (hasDerivAt_re_ofReal_comp hS_diff ξ) hg_pos
    rw [hd.deriv] at h1
    simpa [sq] using h1
  have hgn_deriv : ∀ n x, deriv (fun u : ℝ => (M.Phi n (u : ℂ)).re) x = g1n n x :=
    fun n x => deriv_re_ofReal_comp (M.hPhi_entire n) x
  constructor
  · -- Part 5a: Magnetization
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let η : ℝ := min (1 / 2) (ε / (4 * (M1 + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    rw [Metric.tendstoUniformlyOn_iff] at h_unif_g h_unif_g1
    filter_upwards [h_unif_g η hη_pos, h_unif_g1 η hη_pos] with n hn0 hn1 ξ hξ
    rw [hgn_deriv n ξ, ← hmag_eq ξ, Real.dist_eq]
    have hξ_big : ξ ∈ Set.Icc (-(R + 1)) (R + 1) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hd0 : |gn n ξ - g ξ| < η := by
      simpa [Real.dist_eq, abs_sub_comm] using hn0 ξ hξ_big
    have hd1 : |g1n n ξ - g1 ξ| < η := by
      simpa [Real.dist_eq, abs_sub_comm] using hn1 ξ hξ
    have hg_ge1 : 1 ≤ g ξ := sinhSinc_re_ge_one M.hm_pos ξ
    have hgn_ge : 1 / 2 ≤ gn n ξ := by
      have : η ≤ 1 / 2 := min_le_left _ _
      linarith [(abs_lt.mp hd0).1]
    have hdiff2 : g1 ξ / g ξ - g1n n ξ / gn n ξ =
        (g1 ξ - g1n n ξ) / gn n ξ + g1 ξ * (gn n ξ - g ξ) / (g ξ * gn n ξ) := by
      field_simp [show g ξ ≠ 0 by linarith, show gn n ξ ≠ 0 by linarith]
      ring
    rw [hdiff2]
    have ht1 : |(g1 ξ - g1n n ξ) / gn n ξ| ≤ 2 * η := by
      rw [abs_div, abs_of_pos (by linarith : 0 < gn n ξ), abs_sub_comm]
      rw [div_le_iff₀ (by linarith : 0 < gn n ξ)]
      nlinarith
    have ht2 : |g1 ξ * (gn n ξ - g ξ) / (g ξ * gn n ξ)| ≤ 2 * M1 * η := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < g ξ),
        abs_of_pos (by linarith : 0 < gn n ξ)]
      have hdenom : 1 / 2 ≤ g ξ * gn n ξ := by nlinarith
      rw [div_le_iff₀ (by linarith : 0 < g ξ * gn n ξ)]
      have hnum : |g1 ξ| * |gn n ξ - g ξ| ≤ M1 * η :=
        mul_le_mul (hbd1 ξ hξ) hd0.le (abs_nonneg _) hM1_pos.le
      calc |g1 ξ| * |gn n ξ - g ξ|
          ≤ M1 * η := hnum
        _ = 2 * M1 * η * (1 / 2) := by ring
        _ ≤ 2 * M1 * η * (g ξ * gn n ξ) :=
            mul_le_mul_of_nonneg_left hdenom (by positivity)
    have hle_sum := abs_add_le ((g1 ξ - g1n n ξ) / gn n ξ)
      (g1 ξ * (gn n ξ - g ξ) / (g ξ * gn n ξ))
    have hη_le : η ≤ ε / (4 * (M1 + 1)) := min_le_right _ _
    have hbound : 2 * η + 2 * M1 * η < ε := by
      have h1 : 2 * η + 2 * M1 * η = 2 * (M1 + 1) * η := by ring
      rw [h1]
      calc 2 * (M1 + 1) * η
          ≤ 2 * (M1 + 1) * (ε / (4 * (M1 + 1))) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = ε / 2 := by field_simp [show (M1 + 1 : ℝ) ≠ 0 by positivity]; ring
        _ < ε := half_lt_self hε
    linarith
  · -- Part 5b: Susceptibility
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    -- Choose η > 0 small enough for the quotient bound
    let K_lip : ℝ := 4 * (M0 + M2 + 2 * M1 + 1) + 16 * (M2 * M0 + M1 ^ 2 + 1) * (2 * M0 + 1)
    have hK_pos : 0 < K_lip := by dsimp [K_lip]; positivity
    let η : ℝ := min (1 / 2) (ε / (2 * K_lip))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    rw [Metric.tendstoUniformlyOn_iff] at h_unif_g h_unif_g1 h_unif_g2
    filter_upwards [h_unif_g η hη_pos, h_unif_g1 η hη_pos, h_unif_g2 η hη_pos] with n hn0 hn1 hn2 ξ hξ
    have hξ_big : ξ ∈ Set.Icc (-(R + 1)) (R + 1) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hd0 : |gn n ξ - g ξ| < η := by
      simpa [Real.dist_eq, abs_sub_comm] using hn0 ξ hξ_big
    have hd1 : |g1n n ξ - g1 ξ| < η := by
      simpa [Real.dist_eq, abs_sub_comm] using hn1 ξ hξ
    have hd2 : |g2n n ξ - g2 ξ| < η := by
      simpa [Real.dist_eq, abs_sub_comm] using hn2 ξ hξ
    have hg_ge1 : 1 ≤ g ξ := sinhSinc_re_ge_one M.hm_pos ξ
    have hgn_ge : 1 / 2 ≤ gn n ξ := by
      have : η ≤ 1 / 2 := min_le_left _ _
      linarith [(abs_lt.mp hd0).1]
    -- Evaluate deriv of (g1n n / gn n) at ξ
    have hfun_n : (fun y : ℝ => deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) y /
        (M.Phi n (y : ℂ)).re) = fun y => g1n n y / gn n y := by
      ext y; rw [hgn_deriv n y]
    rw [hfun_n]
    have hdn : HasDerivAt (fun y : ℝ => g1n n y / gn n y)
        ((g2n n ξ * gn n ξ - g1n n ξ * g1n n ξ) / gn n ξ ^ 2) ξ :=
      (hasDerivAt_re_ofReal_comp (differentiable_deriv_of_differentiable (M.hPhi_entire n)) ξ).div
        (hasDerivAt_re_ofReal_comp (M.hPhi_entire n) ξ) (by linarith)
    rw [hdn.deriv, ← hsusc_eq ξ, Real.dist_eq]
    set A := g2 ξ * g ξ - g1 ξ ^ 2
    set An := g2n n ξ * gn n ξ - g1n n ξ ^ 2
    have hA_bd : |A| ≤ M2 * M0 + M1 ^ 2 := by
      dsimp [A]
      calc |g2 ξ * g ξ - g1 ξ ^ 2| ≤ |g2 ξ * g ξ| + |g1 ξ ^ 2| := abs_sub _ _
        _ = |g2 ξ| * |g ξ| + |g1 ξ| ^ 2 := by rw [abs_mul, abs_pow]
        _ ≤ M2 * M0 + M1 ^ 2 := add_le_add
            (mul_le_mul (hbd2 ξ hξ) (hbd0 ξ hξ) (abs_nonneg _) hM2_pos.le)
            (pow_le_pow_left₀ (abs_nonneg _) (hbd1 ξ hξ) 2)
    have hAn_diff : |An - A| ≤ (M0 + M2 + 2 * M1 + 1) * η := by
      dsimp [An, A]
      have hrew : (g2n n ξ * gn n ξ - g1n n ξ ^ 2) - (g2 ξ * g ξ - g1 ξ ^ 2) =
          (g2n n ξ - g2 ξ) * g ξ + (g2 ξ + (g2n n ξ - g2 ξ)) * (gn n ξ - g ξ) -
            (g1n n ξ - g1 ξ) * (2 * g1 ξ + (g1n n ξ - g1 ξ)) := by ring
      rw [hrew]
      have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
      have h1 : |(g2n n ξ - g2 ξ) * g ξ| ≤ M0 * η := by
        rw [abs_mul]; nlinarith [hbd0 ξ hξ, abs_nonneg (g2n n ξ - g2 ξ)]
      have h2 : |(g2 ξ + (g2n n ξ - g2 ξ)) * (gn n ξ - g ξ)| ≤ (M2 + 1 / 2) * η := by
        rw [abs_mul]
        have ha : |g2 ξ + (g2n n ξ - g2 ξ)| ≤ M2 + 1 / 2 := by
          calc |g2 ξ + (g2n n ξ - g2 ξ)| ≤ |g2 ξ| + |g2n n ξ - g2 ξ| := abs_add_le _ _
            _ ≤ M2 + 1 / 2 := by linarith [hbd2 ξ hξ]
        exact mul_le_mul ha hd0.le (abs_nonneg _) (by positivity)
      have h3 : |(g1n n ξ - g1 ξ) * (2 * g1 ξ + (g1n n ξ - g1 ξ))| ≤ (2 * M1 + 1 / 2) * η := by
        rw [abs_mul]
        have ha : |2 * g1 ξ + (g1n n ξ - g1 ξ)| ≤ 2 * M1 + 1 / 2 := by
          calc |2 * g1 ξ + (g1n n ξ - g1 ξ)| ≤ |2 * g1 ξ| + |g1n n ξ - g1 ξ| := abs_add_le _ _
            _ = 2 * |g1 ξ| + |g1n n ξ - g1 ξ| := by rw [abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 2 * M1 + 1 / 2 := by linarith [hbd1 ξ hξ]
        rw [mul_comm]
        exact mul_le_mul ha hd1.le (abs_nonneg _) (by positivity)
      have htri1 := abs_sub ((g2n n ξ - g2 ξ) * g ξ +
        (g2 ξ + (g2n n ξ - g2 ξ)) * (gn n ξ - g ξ))
        ((g1n n ξ - g1 ξ) * (2 * g1 ξ + (g1n n ξ - g1 ξ)))
      have htri2 := abs_add_le ((g2n n ξ - g2 ξ) * g ξ)
        ((g2 ξ + (g2n n ξ - g2 ξ)) * (gn n ξ - g ξ))
      linarith
    have hgn_sq_diff : |gn n ξ ^ 2 - g ξ ^ 2| ≤ (2 * M0 + 1) * η := by
      have hrew : gn n ξ ^ 2 - g ξ ^ 2 = (gn n ξ - g ξ) * (2 * g ξ + (gn n ξ - g ξ)) := by ring
      rw [hrew, abs_mul]
      have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
      have ha : |2 * g ξ + (gn n ξ - g ξ)| ≤ 2 * M0 + 1 := by
        calc |2 * g ξ + (gn n ξ - g ξ)| ≤ 2 * |g ξ| + |gn n ξ - g ξ| := by
              simpa [abs_mul] using abs_add_le (2 * g ξ) (gn n ξ - g ξ)
          _ ≤ 2 * M0 + 1 := by linarith [hbd0 ξ hξ]
      rw [mul_comm]
      exact mul_le_mul ha hd0.le (abs_nonneg _) (by positivity)
    have hq_rew : A / g ξ ^ 2 - (g2n n ξ * gn n ξ - g1n n ξ * g1n n ξ) / gn n ξ ^ 2 =
        (A - An) / gn n ξ ^ 2 + A * (gn n ξ ^ 2 - g ξ ^ 2) / (g ξ ^ 2 * gn n ξ ^ 2) := by
      dsimp [An]
      field_simp [show g ξ ≠ 0 by linarith, show gn n ξ ≠ 0 by linarith]
      ring
    rw [hq_rew]
    have hgn_sq_ge : 1 / 4 ≤ gn n ξ ^ 2 := by nlinarith
    have hg_sq_ge : 1 ≤ g ξ ^ 2 := by nlinarith
    have ht1 : |(A - An) / gn n ξ ^ 2| ≤ 4 * (M0 + M2 + 2 * M1 + 1) * η := by
      rw [abs_div, abs_of_pos (by linarith : 0 < gn n ξ ^ 2), abs_sub_comm,
        div_le_iff₀ (by linarith : 0 < gn n ξ ^ 2)]
      calc |An - A| ≤ (M0 + M2 + 2 * M1 + 1) * η := hAn_diff
        _ = 4 * (M0 + M2 + 2 * M1 + 1) * η * (1 / 4) := by ring
        _ ≤ 4 * (M0 + M2 + 2 * M1 + 1) * η * gn n ξ ^ 2 :=
            mul_le_mul_of_nonneg_left hgn_sq_ge (by positivity)
    have ht2 : |A * (gn n ξ ^ 2 - g ξ ^ 2) / (g ξ ^ 2 * gn n ξ ^ 2)| ≤
        4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) * η := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < g ξ ^ 2 * gn n ξ ^ 2),
        div_le_iff₀ (by positivity : 0 < g ξ ^ 2 * gn n ξ ^ 2)]
      have hdenom : 1 / 4 ≤ g ξ ^ 2 * gn n ξ ^ 2 := by nlinarith
      have hnum : |A| * |gn n ξ ^ 2 - g ξ ^ 2| ≤ (M2 * M0 + M1 ^ 2) * ((2 * M0 + 1) * η) :=
        mul_le_mul hA_bd hgn_sq_diff (abs_nonneg _) (by positivity)
      calc |A| * |gn n ξ ^ 2 - g ξ ^ 2|
          ≤ (M2 * M0 + M1 ^ 2) * ((2 * M0 + 1) * η) := hnum
        _ = 4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) * η * (1 / 4) := by ring
        _ ≤ 4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) * η * (g ξ ^ 2 * gn n ξ ^ 2) :=
            mul_le_mul_of_nonneg_left hdenom (by positivity)
    have htri := abs_add_le ((A - An) / gn n ξ ^ 2)
      (A * (gn n ξ ^ 2 - g ξ ^ 2) / (g ξ ^ 2 * gn n ξ ^ 2))
    have hη_le : η ≤ ε / (2 * K_lip) := min_le_right _ _
    have hfin : 4 * (M0 + M2 + 2 * M1 + 1) * η +
        4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) * η ≤ K_lip * η := by
      have h1 : 4 * (M0 + M2 + 2 * M1 + 1) + 4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) ≤ K_lip := by
        dsimp [K_lip]
        have hpos_m : 0 ≤ (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) := by positivity
        have hpos_2 : 0 ≤ 2 * M0 + 1 := by positivity
        linarith
      have hrew : 4 * (M0 + M2 + 2 * M1 + 1) * η +
          4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1) * η =
          (4 * (M0 + M2 + 2 * M1 + 1) + 4 * (M2 * M0 + M1 ^ 2) * (2 * M0 + 1)) * η := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h1 hη_pos.le
    have hK_lt : K_lip * η < ε := by
      calc K_lip * η ≤ K_lip * (ε / (2 * K_lip)) := mul_le_mul_of_nonneg_left hη_le hK_pos.le
        _ = ε / 2 := by field_simp [hK_pos.ne']
        _ < ε := half_lt_self hε
    linarith

/-! ### Subgoal 6: Uniform tilted directional MGF limit on `[-R, R] × [-R, R]` -/

lemma kms_tiltedMGF_uniform {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (R : ℝ) (u : Fin 3 → ℝ) (hR : 0 < R) (hu : ∑ a : Fin 3, (u a) ^ 2 = 1) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => M.tiltedMGF n p.1 p.2 u)
      (fun p : ℝ × ℝ =>
        (sinhSinc M.m
          (Real.sqrt ((p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2) : ℂ)).re /
          (sinhSinc M.m (p.1 : ℂ)).re)
      atTop (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := by
  let r : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt ((p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2)
  have hu3 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hu
  have hu2_le : |u 2| ≤ 1 := by
    have h1 : u 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hr_le : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, r p ≤ 2 * R := fun p hp => by
    have hp1 : |p.1| ≤ R := abs_le.mpr hp.1
    have hp2 : |p.2| ≤ R := abs_le.mpr hp.2
    have hsq : (p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2 ≤ (2 * R) ^ 2 := by
      have hexp : (p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2 =
          p.2 ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + 2 * p.1 * p.2 * u 2 + p.1 ^ 2 := by ring
      rw [hexp, hu3, mul_one]
      have h1 : p.1 ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hR])
      have h2 : p.2 ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hR])
      have h3 : |p.1 * p.2 * u 2| ≤ R ^ 2 := by
        rw [abs_mul, abs_mul]
        calc |p.1| * |p.2| * |u 2| ≤ R * R * 1 :=
              mul_le_mul (mul_le_mul hp1 hp2 (abs_nonneg _) hR.le) hu2_le (abs_nonneg _) (by positivity)
          _ = R ^ 2 := by ring
      linarith [(abs_le.mp h3).2]
    calc r p ≤ Real.sqrt ((2 * R) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * R := Real.sqrt_sq (by linarith)
  have hS_diff := sinhSinc_differentiable M.hm_pos
  have hcont_re : Continuous (fun x : ℝ => (sinhSinc M.m (x : ℂ)).re) :=
    Complex.continuous_re.comp (hS_diff.continuous.comp Complex.continuous_ofReal)
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := 2 * R)).exists_isMaxOn
      ⟨0, le_rfl, by linarith⟩ hcont_re.abs.continuousOn with ⟨xM, _, hxM⟩
  let M_num : ℝ := |(sinhSinc M.m (xM : ℂ)).re| + 1
  have hM_num_pos : 0 < M_num := by dsimp [M_num]; positivity
  have hnum_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
      |(sinhSinc M.m (r p : ℂ)).re| ≤ M_num := fun p hp => by
    have hr_mem : r p ∈ Set.Icc 0 (2 * R) := ⟨Real.sqrt_nonneg _, hr_le p hp⟩
    have : |(sinhSinc M.m (r p : ℂ)).re| ≤ |(sinhSinc M.m (xM : ℂ)).re| := hxM hr_mem
    dsimp [M_num]; linarith
  rcases M.htiltedMGF_approx with ⟨C_mgf, hC_mgf_pos, happrox⟩
  have hunif := kms_Phi_tendstoUniformlyOn M (2 * R) (by linarith)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  let η : ℝ := min (1 / 2) (ε / (8 * (M_num + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have herr_tend : Tendsto (fun n =>
      C_mgf * R ^ 2 * Real.exp (C.spin * (2 * R)) / ((M.L_seq n : ℝ) ^ d)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n => ((M.L_seq n : ℝ) ^ d)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_L_pow_atTop M)
    have hrew : (fun n => C_mgf * R ^ 2 * Real.exp (C.spin * (2 * R)) / ((M.L_seq n : ℝ) ^ d)) =
        fun n => (C_mgf * R ^ 2 * Real.exp (C.spin * (2 * R))) * ((M.L_seq n : ℝ) ^ d)⁻¹ := by
      ext n; ring
    rw [hrew]
    simpa [mul_zero] using hinv.const_mul (C_mgf * R ^ 2 * Real.exp (C.spin * (2 * R)))
  filter_upwards [hunif η hη_pos, (tendsto_order.mp herr_tend).2 (ε / 2) (half_pos hε)]
    with n hn_phi hn_err p hp
  have hp1 : |p.1| ≤ R := abs_le.mpr hp.1
  have hp2 : |p.2| ≤ R := abs_le.mpr hp.2
  have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
  -- Bound the approximation error from htiltedMGF_approx
  have herr_p : |M.tiltedMGF n p.1 p.2 u - (M.Phi n (r p : ℂ)).re / (M.Phi n (p.1 : ℂ)).re| <
      ε / 2 := by
    have h1 := happrox n p.1 p.2 u hu
    have hprod : |p.1 * p.2| ≤ R ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]
    have hexp : Real.exp (C.spin * (|p.1| + |p.2|)) ≤ Real.exp (C.spin * (2 * R)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hS_nn)
    have hnum_le : C_mgf * |p.1 * p.2| * Real.exp (C.spin * (|p.1| + |p.2|)) ≤
        C_mgf * R ^ 2 * Real.exp (C.spin * (2 * R)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hprod hC_mgf_pos.le) hexp (Real.exp_pos _).le
        (by positivity)
    have h2 : C_mgf * |p.1 * p.2| * Real.exp (C.spin * (|p.1| + |p.2|)) / ((M.L_seq n : ℝ) ^ d) ≤
        C_mgf * R ^ 2 * Real.exp (C.spin * (2 * R)) / ((M.L_seq n : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    dsimp [r]
    linarith
  -- Bound the ratio difference |(Phi n (r p)).re / (Phi n p.1).re - (sinhSinc (r p)).re / (sinhSinc p.1).re|
  have hr_ball : (r p : ℂ) ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real]
    rw [Real.norm_of_nonneg (show 0 ≤ r p from Real.sqrt_nonneg _)]
    exact hr_le p hp
  have hp1_ball : (p.1 : ℂ) ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hd_num : |(M.Phi n (r p : ℂ)).re - (sinhSinc M.m (r p : ℂ)).re| < η := by
    have hlt := hn_phi (r p : ℂ) hr_ball
    rw [dist_comm, dist_eq_norm] at hlt
    rw [← Complex.sub_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
  have hd_den : |(M.Phi n (p.1 : ℂ)).re - (sinhSinc M.m (p.1 : ℂ)).re| < η := by
    have hlt := hn_phi (p.1 : ℂ) hp1_ball
    rw [dist_comm, dist_eq_norm] at hlt
    rw [← Complex.sub_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
  set N0 := (sinhSinc M.m (r p : ℂ)).re
  set Nn := (M.Phi n (r p : ℂ)).re
  set D0 := (sinhSinc M.m (p.1 : ℂ)).re
  set Dn := (M.Phi n (p.1 : ℂ)).re
  have hD0_ge : 1 ≤ D0 := sinhSinc_re_ge_one M.hm_pos p.1
  have hDn_ge : 1 / 2 ≤ Dn := by
    have : η ≤ 1 / 2 := min_le_left _ _
    linarith [(abs_lt.mp hd_den).1]
  have hratio_diff : |Nn / Dn - N0 / D0| < ε / 2 := by
    have hrew : Nn / Dn - N0 / D0 = (Nn - N0) / Dn - N0 * (Dn - D0) / (D0 * Dn) := by
      field_simp [show D0 ≠ 0 by linarith, show Dn ≠ 0 by linarith]
      ring
    rw [hrew]
    have ht1 : |(Nn - N0) / Dn| ≤ 2 * η := by
      rw [abs_div, abs_of_pos (by linarith : 0 < Dn), div_le_iff₀ (by linarith : 0 < Dn)]
      nlinarith
    have ht2 : |N0 * (Dn - D0) / (D0 * Dn)| ≤ 2 * M_num * η := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < D0 * Dn),
        div_le_iff₀ (by positivity : 0 < D0 * Dn)]
      have hdenom : 1 / 2 ≤ D0 * Dn := by nlinarith
      have h1 : |N0| * |Dn - D0| ≤ M_num * η :=
        mul_le_mul (hnum_bd p hp) hd_den.le (abs_nonneg _) hM_num_pos.le
      calc |N0| * |Dn - D0|
          ≤ M_num * η := h1
        _ = 2 * M_num * η * (1 / 2) := by ring
        _ ≤ 2 * M_num * η * (D0 * Dn) := mul_le_mul_of_nonneg_left hdenom (by positivity)
    have htri := abs_sub ((Nn - N0) / Dn) (N0 * (Dn - D0) / (D0 * Dn))
    have hη_le : η ≤ ε / (8 * (M_num + 1)) := min_le_right _ _
    have hlt : 2 * η + 2 * M_num * η < ε / 2 := by
      have h1 : 2 * η + 2 * M_num * η = 2 * (M_num + 1) * η := by ring
      rw [h1]
      calc 2 * (M_num + 1) * η
          ≤ 2 * (M_num + 1) * (ε / (8 * (M_num + 1))) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = ε / 4 := by field_simp [show (M_num + 1 : ℝ) ≠ 0 by positivity]; ring
        _ < ε / 2 := by linarith
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  have htri : |M.tiltedMGF n p.1 p.2 u - N0 / D0| ≤
      |M.tiltedMGF n p.1 p.2 u - Nn / Dn| + |Nn / Dn - N0 / D0| :=
    abs_sub_le _ _ _
  linarith

/-! ### Subgoal 7: Growing-tilt deterministic concentration -/

lemma kms_tiltedLaw3_ae_mem {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (n : ℕ) (h : ℝ) :
    ∀ᵐ x ∂(M.tiltedLaw3 n h), x ∈ Set.Icc (-C.spin) C.spin := by
  rw [ae_iff]
  exact M.htiltedLaw3_supp n h

lemma kms_tiltedLaw3_integrable_cont {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (n : ℕ) (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (M.tiltedLaw3 n h) := by
  have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
  rcases (isCompact_Icc (a := -C.spin) (b := C.spin)).exists_isMaxOn
      ⟨0, by linarith, hS_nn⟩ hf.abs.continuousOn with ⟨xM, _, hxM⟩
  refine Integrable.of_bound hf.aestronglyMeasurable |f xM| ?_
  filter_upwards [kms_tiltedLaw3_ae_mem M n h] with x hx
  exact hxM hx

lemma kms_tiltedSpinUpper_tendsto {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (h_seq : ℕ → ℝ) (h_pos : ∀ n, 0 < h_seq n) (h_zero : Tendsto h_seq atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => M.tiltedSpinUpper n (h_seq n) ε) atTop (nhds 0) := by
  rcases M.htiltedSpinUpper_bound ε hε with ⟨C_ε, c_ε, _, hc_pos, hbd⟩
  have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
  have hev_h : ∀ᶠ n in atTop, C.spin * M.β * h_seq n ≤ c_ε / 2 := by
    have ht : Tendsto (fun n => C.spin * M.β * h_seq n) atTop (nhds 0) := by
      simpa [mul_zero] using h_zero.const_mul (C.spin * M.β)
    filter_upwards [(tendsto_order.mp ht).2 (c_ε / 2) (half_pos hc_pos)] with n hn using hn.le
  have htop : Tendsto (fun n => C_ε * Real.exp (-(c_ε / 2) * (M.L_seq n : ℝ) ^ d))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_exp_neg_mul_L_pow M (half_pos hc_pos)).const_mul C_ε
  refine squeeze_zero' (Eventually.of_forall fun n => (hbd n (h_seq n) (h_pos n).le).1) ?_ htop
  filter_upwards [hev_h] with n hn
  refine (hbd n (h_seq n) (h_pos n).le).2.2.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hL_nn : 0 ≤ (M.L_seq n : ℝ) ^ d := by positivity
  have hrew : C.spin * (M.β * (M.L_seq n : ℝ) ^ d * h_seq n) - c_ε * (M.L_seq n : ℝ) ^ d =
      (C.spin * M.β * h_seq n - c_ε) * (M.L_seq n : ℝ) ^ d := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (by linarith) hL_nn

lemma kms_tiltedLaw3_lower_tail_tendsto {d : ℕ} {C : FiniteRangeCoupling d}
    (M : SphericalKMSModel d C)
    (h_seq : ℕ → ℝ) (h_pos : ∀ n, 0 < h_seq n)
    (h_grow : Tendsto (fun n => M.β * ((M.L_seq n : ℝ) ^ d) * h_seq n) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < M.m) :
    Tendsto (fun n => (M.tiltedLaw3 n (h_seq n) (Set.Iio (M.m - ε))).toReal) atTop (nhds 0) := by
  let ξ : ℕ → ℝ := fun n => M.β * ((M.L_seq n : ℝ) ^ d) * h_seq n
  have hξ_nn : ∀ n, 0 ≤ ξ n := fun n => by
    dsimp [ξ]
    exact mul_nonneg (mul_nonneg M.hβ_pos.le (by positivity)) (h_pos n).le
  have hweak := M.htiltedLaw3_zero_weak ε hε hε_lt
  let c0 : ℝ := ε / (8 * M.m)
  have hc0_pos : 0 < c0 := by dsimp [c0]; have := M.hm_pos; positivity
  have hev_weak : ∀ᶠ n in atTop,
      c0 ≤ (M.tiltedLaw3 n 0 (Set.Ioi (M.m - ε / 2))).toReal := by
    have hlt : c0 < ε / (4 * M.m) := by
      dsimp [c0]; rw [div_lt_div_iff₀ (by have := M.hm_pos; positivity)
        (by have := M.hm_pos; positivity)]; nlinarith [M.hm_pos]
    filter_upwards [(tendsto_order.mp hweak).1 c0 hlt] with n hn using hn.le
  have htop : Tendsto (fun n => c0⁻¹ * Real.exp (-(ε / 2) * ξ n)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n => (ε / 2) * ξ n) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hε) h_grow
    have h2 : Tendsto (fun n => -((ε / 2) * ξ n)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h3 : Tendsto (fun n => Real.exp (-(ε / 2) * ξ n)) atTop (nhds 0) := by
      have hrew : (fun n => Real.exp (-(ε / 2) * ξ n)) = fun n => Real.exp (-((ε / 2) * ξ n)) := by
        ext n; ring_nf
      rw [hrew]
      exact Real.tendsto_exp_atBot.comp h2
    simpa [mul_zero] using h3.const_mul c0⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ htop
  filter_upwards [hev_weak] with n hn
  set μ0 := M.tiltedLaw3 n 0
  set μh := M.tiltedLaw3 n (h_seq n)
  have hint_exp : Integrable (fun x : ℝ => Real.exp (ξ n * x)) μ0 :=
    kms_tiltedLaw3_integrable_cont M n 0 (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  -- Upper bound on numerator: ∫_{Iio (m - ε)} exp(ξ_n x) dμ0 ≤ exp(ξ_n (m - ε))
  have hnum_le : (μh (Set.Iio (M.m - ε))).toReal * (M.Phi n (ξ n : ℂ)).re ≤
      Real.exp (ξ n * (M.m - ε)) := by
    rw [M.htiltedLaw3_radon n (h_seq n) (h_pos n).le _ measurableSet_Iio]
    have h1 : ∫ x in Set.Iio (M.m - ε), Real.exp (ξ n * x) ∂μ0 ≤
        ∫ _ in Set.Iio (M.m - ε), Real.exp (ξ n * (M.m - ε)) ∂μ0 := by
      refine setIntegral_mono_on hint_exp.integrableOn (integrable_const _).integrableOn
        measurableSet_Iio fun x hx => ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) (hξ_nn n))
    refine h1.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hprob_le : (μ0 (Set.Iio (M.m - ε))).toReal ≤ 1 := by
      have hle : μ0 (Set.Iio (M.m - ε)) ≤ μ0 Set.univ := measure_mono (Set.subset_univ _)
      rw [measure_univ] at hle
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    calc μ0.real (Set.Iio (M.m - ε)) * Real.exp (ξ n * (M.m - ε))
        ≤ 1 * Real.exp (ξ n * (M.m - ε)) :=
          mul_le_mul_of_nonneg_right hprob_le (Real.exp_pos _).le
      _ = Real.exp (ξ n * (M.m - ε)) := one_mul _
  -- Lower bound on denominator (M.Phi n (ξ n : ℂ)).re from s = Set.univ
  have hden_ge : c0 * Real.exp (ξ n * (M.m - ε / 2)) ≤ (M.Phi n (ξ n : ℂ)).re := by
    have hrad := M.htiltedLaw3_radon n (h_seq n) (h_pos n).le Set.univ MeasurableSet.univ
    simp only [measure_univ, ENNReal.toReal_one, one_mul, Measure.restrict_univ] at hrad
    rw [hrad]
    have h1 : ∫ x in Set.Ioi (M.m - ε / 2), Real.exp (ξ n * (M.m - ε / 2)) ∂μ0 ≤
        ∫ x in Set.Ioi (M.m - ε / 2), Real.exp (ξ n * x) ∂μ0 := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hint_exp.integrableOn
        measurableSet_Ioi fun x hx => ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) (hξ_nn n))
    have h2 : ∫ x in Set.Ioi (M.m - ε / 2), Real.exp (ξ n * x) ∂μ0 ≤
        ∫ x, Real.exp (ξ n * x) ∂μ0 :=
      setIntegral_le_integral hint_exp (Eventually.of_forall fun x => (Real.exp_pos _).le)
    rw [setIntegral_const, smul_eq_mul] at h1
    have h3 : c0 * Real.exp (ξ n * (M.m - ε / 2)) ≤
        μ0.real (Set.Ioi (M.m - ε / 2)) * Real.exp (ξ n * (M.m - ε / 2)) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    linarith
  have hPhi_pos : 0 < (M.Phi n (ξ n : ℂ)).re := lt_of_lt_of_le (by positivity) hden_ge
  have hmul_le : (μh (Set.Iio (M.m - ε))).toReal * (c0 * Real.exp (ξ n * (M.m - ε / 2))) ≤
      Real.exp (ξ n * (M.m - ε)) :=
    (mul_le_mul_of_nonneg_left hden_ge ENNReal.toReal_nonneg).trans hnum_le
  have hexp_eq : Real.exp (ξ n * (M.m - ε)) =
      Real.exp (-(ε / 2) * ξ n) * Real.exp (ξ n * (M.m - ε / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq] at hmul_le
  have h1 : (μh (Set.Iio (M.m - ε))).toReal * c0 ≤ Real.exp (-(ε / 2) * ξ n) := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (ξ n * (M.m - ε / 2)))
    linarith
  calc (μh (Set.Iio (M.m - ε))).toReal
      = c0⁻¹ * ((μh (Set.Iio (M.m - ε))).toReal * c0) := by field_simp [hc0_pos.ne']
    _ ≤ c0⁻¹ * Real.exp (-(ε / 2) * ξ n) := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma kms_tilted_moment_tendsto {d : ℕ} {C : FiniteRangeCoupling d} (M : SphericalKMSModel d C)
    (h_seq : ℕ → ℝ) (h_pos : ∀ n, 0 < h_seq n)
    (h_zero : Tendsto h_seq atTop (nhds 0))
    (h_grow : Tendsto (fun n => M.β * ((M.L_seq n : ℝ) ^ d) * h_seq n) atTop atTop)
    (u : Fin 3 → ℝ) (hu : ∑ a : Fin 3, (u a) ^ 2 = 1) (k : ℕ) :
    Tendsto (fun n => M.tiltedMoment n (h_seq n) u k) atTop (nhds ((M.m * u 2) ^ k)) := by
  have hS_nn : 0 ≤ C.spin := le_trans M.hm_pos.le M.hm_le
  -- Step 1: ∫ (x - m)^2 d(tiltedLaw3 n (h_seq n)) → 0
  have hvar_tend : Tendsto (fun n => ∫ x, (x - M.m) ^ 2 ∂(M.tiltedLaw3 n (h_seq n)))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := min (M.m / 2) (Real.sqrt (δ / 3))
    have hε_pos : 0 < ε := lt_min (half_pos M.hm_pos) (Real.sqrt_pos.mpr (by positivity))
    have hε_lt : ε < M.m := lt_of_le_of_lt (min_le_left _ _) (half_lt_self M.hm_pos)
    have hε_sq : ε ^ 2 ≤ δ / 3 := by
      have h1 : ε ≤ Real.sqrt (δ / 3) := min_le_right _ _
      calc ε ^ 2 ≤ (Real.sqrt (δ / 3)) ^ 2 := pow_le_pow_left₀ hε_pos.le h1 2
        _ = δ / 3 := Real.sq_sqrt (by positivity)
    let B : ℝ := (2 * C.spin) ^ 2 + 1
    have hB_pos : 0 < B := by positivity
    have hlow := kms_tiltedLaw3_lower_tail_tendsto M h_seq h_pos h_grow hε_pos hε_lt
    have hup : Tendsto (fun n => (M.tiltedLaw3 n (h_seq n) (Set.Ioi (M.m + ε))).toReal)
        atTop (nhds 0) := by
      rcases M.htiltedSpinUpper_bound ε hε_pos with ⟨_, _, _, _, hbd⟩
      exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun n => (hbd n (h_seq n) (h_pos n).le).2.1)
        (kms_tiltedSpinUpper_tendsto M h_seq h_pos h_zero hε_pos)
    have hev1 := (tendsto_order.mp hlow).2 (δ / (3 * B)) (by positivity)
    have hev2 := (tendsto_order.mp hup).2 (δ / (3 * B)) (by positivity)
    rw [Filter.eventually_atTop] at hev1 hev2
    rcases hev1 with ⟨N₁, hN₁⟩
    rcases hev2 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    set μ := M.tiltedLaw3 n (h_seq n)
    set A_low : Set ℝ := Set.Iio (M.m - ε)
    set A_hi : Set ℝ := Set.Ioi (M.m + ε)
    have hpt : ∀ᵐ x ∂μ, (x - M.m) ^ 2 ≤
        ε ^ 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x +
          B * A_hi.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [kms_tiltedLaw3_ae_mem M n (h_seq n)] with x hx
      have hxm_le : |x - M.m| ≤ 2 * C.spin := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, M.hm_pos, M.hm_le]
      have hsq_le : (x - M.m) ^ 2 ≤ (2 * C.spin) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxm_le 2
      by_cases h1 : x < M.m - ε
      · have hnot : ¬ (M.m + ε < x) := by linarith
        simp only [A_low, A_hi, Set.indicator_of_mem (show x ∈ Set.Iio (M.m - ε) from h1),
          Set.indicator_of_notMem (show x ∉ Set.Ioi (M.m + ε) from hnot), mul_one, mul_zero,
          add_zero]
        dsimp [B]; nlinarith
      · push Not at h1
        by_cases h2 : M.m + ε < x
        · simp only [A_low, A_hi,
            Set.indicator_of_notMem (show x ∉ Set.Iio (M.m - ε) by simp [Set.mem_Iio]; linarith),
            Set.indicator_of_mem (show x ∈ Set.Ioi (M.m + ε) from h2), mul_one, mul_zero,
            add_zero]
          dsimp [B]; nlinarith
        · push Not at h2
          have hxm : (x - M.m) ^ 2 ≤ ε ^ 2 := by nlinarith
          have hind1 : 0 ≤ B * A_low.indicator (fun _ => (1 : ℝ)) x :=
            mul_nonneg hB_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          have hind2 : 0 ≤ B * A_hi.indicator (fun _ => (1 : ℝ)) x :=
            mul_nonneg hB_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          linarith
    have hint_lhs : Integrable (fun x : ℝ => (x - M.m) ^ 2) μ :=
      kms_tiltedLaw3_integrable_cont M n (h_seq n) ((continuous_id.sub continuous_const).pow 2)
    have hint_ind1 : Integrable (A_low.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    have hint_ind2 : Integrable (A_hi.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have hint_part1 : Integrable (fun x : ℝ =>
        ε ^ 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x) μ :=
      (integrable_const _).add (hint_ind1.const_mul _)
    have hint_part2 : Integrable (fun x : ℝ =>
        B * A_hi.indicator (fun _ => (1 : ℝ)) x) μ :=
      hint_ind2.const_mul _
    have hint_rhs : Integrable (fun x : ℝ =>
        ε ^ 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x +
          B * A_hi.indicator (fun _ => (1 : ℝ)) x) μ :=
      hint_part1.add hint_part2
    have hmono := integral_mono_ae hint_lhs hint_rhs hpt
    have hrhs_eval : ∫ x, (ε ^ 2 + B * A_low.indicator (fun _ => (1 : ℝ)) x +
        B * A_hi.indicator (fun _ => (1 : ℝ)) x) ∂μ =
        ε ^ 2 + B * (μ A_low).toReal + B * (μ A_hi).toReal := by
      rw [integral_add hint_part1 hint_part2,
        integral_add (integrable_const _) (hint_ind1.const_mul _),
        integral_const, integral_const_mul, integral_const_mul,
        integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ measurableSet_Ioi]
      simp [A_low, A_hi, Measure.real, smul_eq_mul, measure_univ]
    rw [hrhs_eval] at hmono
    have hint_nn : 0 ≤ ∫ x, (x - M.m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    have hb1 : B * (μ A_low).toReal < δ / 3 := by
      calc B * (μ A_low).toReal < B * (δ / (3 * B)) := mul_lt_mul_of_pos_left h1 hB_pos
        _ = δ / 3 := by field_simp [hB_pos.ne']
    have hb2 : B * (μ A_hi).toReal < δ / 3 := by
      calc B * (μ A_hi).toReal < B * (δ / (3 * B)) := mul_lt_mul_of_pos_left h2 hB_pos
        _ = δ / 3 := by field_simp [hB_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
    linarith
  -- Step 2: ∫ x^2 d(tiltedLaw3 n (h_seq n)) → M.m ^ 2
  have hsq_tend : Tendsto (fun n => ∫ x, x ^ 2 ∂(M.tiltedLaw3 n (h_seq n)))
      atTop (nhds (M.m ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    -- |x^2 - m^2| = |x + m| * |x - m| ≤ (2 S) * |x - m| ≤ (2 S) * (η + (x - m)^2 / η) for any η > 0!
    let η : ℝ := δ / (6 * (2 * C.spin + 1))
    have hη_pos : 0 < η := by positivity
    have hcoeff_pos : 0 < (2 * C.spin + 1) / η := by positivity
    have hev := (tendsto_order.mp hvar_tend).2 (δ / (2 * ((2 * C.spin + 1) / η))) (by positivity)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    set μ := M.tiltedLaw3 n (h_seq n)
    have hint_x2 : Integrable (fun x : ℝ => x ^ 2) μ :=
      kms_tiltedLaw3_integrable_cont M n (h_seq n) (continuous_pow 2)
    have hint_var : Integrable (fun x : ℝ => (x - M.m) ^ 2) μ :=
      kms_tiltedLaw3_integrable_cont M n (h_seq n) ((continuous_id.sub continuous_const).pow 2)
    have hdiff_eq : (∫ x, x ^ 2 ∂μ) - M.m ^ 2 = ∫ x, (x ^ 2 - M.m ^ 2) ∂μ := by
      rw [integral_sub hint_x2 (integrable_const _), integral_const]
      simp [Measure.real, measure_univ]
    rw [Real.dist_eq, hdiff_eq]
    have habs : |∫ x, (x ^ 2 - M.m ^ 2) ∂μ| ≤ ∫ x, |x ^ 2 - M.m ^ 2| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ => x ^ 2 - M.m ^ 2)
    have hpt : ∀ᵐ x ∂μ, |x ^ 2 - M.m ^ 2| ≤
        (2 * C.spin + 1) * η + ((2 * C.spin + 1) / η) * (x - M.m) ^ 2 := by
      filter_upwards [kms_tiltedLaw3_ae_mem M n (h_seq n)] with x hx
      have hxm_sum : |x + M.m| ≤ 2 * C.spin + 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, M.hm_pos, M.hm_le]
      have hamgm : |x - M.m| ≤ η + (x - M.m) ^ 2 / η := by
        have hsq : 0 ≤ (|x - M.m| - η) ^ 2 := sq_nonneg _
        have h1 : 2 * η * |x - M.m| ≤ η ^ 2 + (x - M.m) ^ 2 := by
          rw [← sq_abs (x - M.m)]; nlinarith
        have h2 : |x - M.m| ≤ η / 2 + (x - M.m) ^ 2 / (2 * η) := by
          rw [show η / 2 + (x - M.m) ^ 2 / (2 * η) = (η ^ 2 + (x - M.m) ^ 2) / (2 * η) by
            field_simp [hη_pos.ne']]
          exact (le_div_iff₀ (by positivity)).mpr (by linarith)
        have hhalf : (x - M.m) ^ 2 / (2 * η) ≤ (x - M.m) ^ 2 / η :=
          div_le_div_of_nonneg_left (sq_nonneg _) hη_pos (by linarith)
        linarith
      calc |x ^ 2 - M.m ^ 2|
          = |x + M.m| * |x - M.m| := by rw [← abs_mul]; congr 1; ring
        _ ≤ (2 * C.spin + 1) * (η + (x - M.m) ^ 2 / η) :=
            mul_le_mul hxm_sum hamgm (abs_nonneg _) (by positivity)
        _ = (2 * C.spin + 1) * η + ((2 * C.spin + 1) / η) * (x - M.m) ^ 2 := by ring
    have hint_abs2 : Integrable (fun x : ℝ => |x ^ 2 - M.m ^ 2|) μ :=
      (hint_x2.sub (integrable_const _)).abs
    have hint_rhs2 : Integrable (fun x : ℝ =>
        (2 * C.spin + 1) * η + ((2 * C.spin + 1) / η) * (x - M.m) ^ 2) μ :=
      (integrable_const _).add (hint_var.const_mul _)
    have hmono := integral_mono_ae hint_abs2 hint_rhs2 hpt
    have hrhs_eval : ∫ x, ((2 * C.spin + 1) * η + ((2 * C.spin + 1) / η) * (x - M.m) ^ 2) ∂μ =
        (2 * C.spin + 1) * η + ((2 * C.spin + 1) / η) * ∫ x, (x - M.m) ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) (hint_var.const_mul _), integral_const,
        integral_const_mul]
      simp [Measure.real, smul_eq_mul, measure_univ]
    rw [hrhs_eval] at hmono
    have hterm1 : (2 * C.spin + 1) * η = δ / 6 := by
      dsimp [η]; field_simp [show (2 * C.spin + 1 : ℝ) ≠ 0 by positivity]
    have hterm2 : ((2 * C.spin + 1) / η) * ∫ x, (x - M.m) ^ 2 ∂μ < δ / 2 := by
      calc ((2 * C.spin + 1) / η) * ∫ x, (x - M.m) ^ 2 ∂μ
          < ((2 * C.spin + 1) / η) * (δ / (2 * ((2 * C.spin + 1) / η))) :=
            mul_lt_mul_of_pos_left (hN n hn) hcoeff_pos
        _ = δ / 2 := by field_simp [hcoeff_pos.ne']
    linarith
  -- Step 3: M.tiltedSecondTrans n (h_seq n) → 0
  have htrans_tend : Tendsto (fun n => M.tiltedSecondTrans n (h_seq n)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hm_pos := M.hm_pos
    let ε : ℝ := min 1 (δ / (4 * (2 * M.m + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε_sq : (M.m + ε) ^ 2 - M.m ^ 2 ≤ δ / 4 := by
      have h1 : ε ≤ δ / (4 * (2 * M.m + 1)) := min_le_right _ _
      have h2 : ε ≤ 1 := min_le_left _ _
      have h3 : (M.m + ε) ^ 2 - M.m ^ 2 = ε * (2 * M.m + ε) := by ring
      rw [h3]
      calc ε * (2 * M.m + ε)
          ≤ (δ / (4 * (2 * M.m + 1))) * (2 * M.m + 1) :=
            mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        _ = δ / 4 := by field_simp [show (2 * M.m + 1 : ℝ) ≠ 0 by positivity]
    have hup := kms_tiltedSpinUpper_tendsto M h_seq h_pos h_zero hε_pos
    have h1_ev : ∀ᶠ n in atTop,
        M.m ^ 2 - ∫ x, x ^ 2 ∂(M.tiltedLaw3 n (h_seq n)) < δ / 4 := by
      have ht : Tendsto (fun n => M.m ^ 2 - ∫ x, x ^ 2 ∂(M.tiltedLaw3 n (h_seq n)))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun n => M.m ^ 2 - ∫ x, x ^ 2 ∂(M.tiltedLaw3 n (h_seq n)))
            atTop (nhds (M.m ^ 2 - M.m ^ 2)) :=
          (tendsto_const_nhds (x := M.m ^ 2)).sub hsq_tend
        rwa [sub_self] at h0
      exact (tendsto_order.mp ht).2 (δ / 4) (by positivity)
    have h2_ev : ∀ᶠ n in atTop,
        C.spin ^ 2 * M.tiltedSpinUpper n (h_seq n) ε < δ / 4 := by
      have ht : Tendsto (fun n => C.spin ^ 2 * M.tiltedSpinUpper n (h_seq n) ε)
          atTop (nhds 0) := by simpa [mul_zero] using hup.const_mul (C.spin ^ 2)
      exact (tendsto_order.mp ht).2 (δ / 4) (by positivity)
    have h3_ev : ∀ᶠ n in atTop, C.spin / ((M.L_seq n : ℝ) ^ d) < δ / 4 := by
      have ht : Tendsto (fun n => C.spin / ((M.L_seq n : ℝ) ^ d)) atTop (nhds 0) := by
        have hrew : (fun n => C.spin / ((M.L_seq n : ℝ) ^ d)) =
            fun n => C.spin * ((M.L_seq n : ℝ) ^ d)⁻¹ := by ext n; ring
        rw [hrew]
        simpa [mul_zero] using (tendsto_inv_atTop_zero.comp (tendsto_L_pow_atTop M)).const_mul C.spin
      exact (tendsto_order.mp ht).2 (δ / 4) (by positivity)
    rw [Filter.eventually_atTop] at h1_ev h2_ev h3_ev
    rcases h1_ev with ⟨N₁, hN₁⟩
    rcases h2_ev with ⟨N₂, hN₂⟩
    rcases h3_ev with ⟨N₃, hN₃⟩
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hcas := M.htilted_casimir_eq n (h_seq n) (h_pos n).le
    have hsp := M.htilted_spinSq_le n (h_seq n) ε (h_pos n).le hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hcas.1, hcas.2]
    linarith [hN₁ n hn1, hN₂ n hn2, hN₃ n hn3]
  -- Step 4: Conclude from htilted_moment_lip!
  have hrad_tend : Tendsto (fun n =>
      (k : ℝ) * C.spin ^ (k - 1) *
        Real.sqrt (M.tiltedSecondTrans n (h_seq n) +
          ∫ x, (x - M.m) ^ 2 ∂(M.tiltedLaw3 n (h_seq n)))) atTop (nhds 0) := by
    have hsum : Tendsto (fun n => M.tiltedSecondTrans n (h_seq n) +
        ∫ x, (x - M.m) ^ 2 ∂(M.tiltedLaw3 n (h_seq n))) atTop (nhds 0) := by
      simpa [add_zero] using htrans_tend.add hvar_tend
    have hsqrt : Tendsto (fun n => Real.sqrt (M.tiltedSecondTrans n (h_seq n) +
        ∫ x, (x - M.m) ^ 2 ∂(M.tiltedLaw3 n (h_seq n)))) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hsum
    simpa [mul_zero] using hsqrt.const_mul ((k : ℝ) * C.spin ^ (k - 1))
  have habs_tend : Tendsto (fun n => |M.tiltedMoment n (h_seq n) u k - (M.m * u 2) ^ k|)
      atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _)
      (fun n => M.htilted_moment_lip n (h_seq n) u hu k (h_pos n).le) hrad_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_tend

/-! ### Main Target 09 Theorem (Exact Frozen Signature) -/

theorem t09_spherical_law_lee_yang_zeros_and_langevin_crossover :
    (∀ m : ℝ, 0 < m →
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
      Tendsto (langevinSusc m) (𝓝 0) (nhds (m ^ 2 / 3))) ∧
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (X Y : A),
      ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
        (1 / 2 : ℝ) * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : SphericalKMSModel d C),
      (∀ ω, M.isErgodic ω →
        Real.sqrt (∑ a : Fin 3, (M.magVec ω a) ^ 2) = M.m) ∧
      (∀ (u : Fin 3 → ℝ), (∑ a : Fin 3, (u a) ^ 2 = 1) → ∀ k : ℕ,
        Tendsto (fun n => M.zeroMoment n u k) atTop
          (nhds (M.m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k)))) ∧
      (∀ R : ℝ, 0 < R →
        TendstoUniformlyOn M.Phi (sinhSinc M.m) atTop (Metric.closedBall 0 R)) ∧
      (∀ (K : ℕ), 1 ≤ K → ∀ ε > 0,
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∃ y : Fin K → ℝ,
            (∀ j : Fin K,
              |y j - Real.pi * ((j.1 + 1 : ℕ) : ℝ) / M.m| < ε ∧
              M.Phi n (Complex.I * (y j : ℂ)) = 0 ∧
              M.Phi n (-Complex.I * (y j : ℂ)) = 0 ∧
              deriv (M.Phi n) (Complex.I * (y j : ℂ)) ≠ 0 ∧
              deriv (M.Phi n) (-Complex.I * (y j : ℂ)) ≠ 0) ∧
            (∀ t : ℂ, ‖t‖ ≤ ((K : ℝ) + 1 / 2) * Real.pi / M.m → M.Phi n t = 0 →
              ∃ j : Fin K,
                t = Complex.I * (y j : ℂ) ∨ t = -Complex.I * (y j : ℂ))) ∧
      (∀ R : ℝ, 0 < R →
        TendstoUniformlyOn
          (fun n (ξ : ℝ) =>
            deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) ξ / (M.Phi n (ξ : ℂ)).re)
          (langevinMag M.m) atTop (Set.Icc (-R) R) ∧
        TendstoUniformlyOn
          (fun n (ξ : ℝ) =>
            deriv (fun y : ℝ =>
              deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) y / (M.Phi n (y : ℂ)).re) ξ)
          (langevinSusc M.m) atTop (Set.Icc (-R) R)) ∧
      (∀ (R : ℝ) (u : Fin 3 → ℝ), 0 < R → (∑ a : Fin 3, (u a) ^ 2 = 1) →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℝ) => M.tiltedMGF n p.1 p.2 u)
          (fun p : ℝ × ℝ =>
            (sinhSinc M.m
              (Real.sqrt ((p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2) : ℂ)).re /
              (sinhSinc M.m (p.1 : ℂ)).re)
          atTop (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) ∧
      (∀ (h_seq : ℕ → ℝ),
        (∀ n, 0 < h_seq n) →
        Tendsto h_seq atTop (nhds 0) →
        Tendsto (fun n => M.β * ((M.L_seq n : ℝ) ^ d) * h_seq n) atTop atTop →
        ∀ (u : Fin 3 → ℝ), (∑ a : Fin 3, (u a) ^ 2 = 1) → ∀ k : ℕ,
          Tendsto (fun n => M.tiltedMoment n (h_seq n) u k) atTop
            (nhds ((M.m * u 2) ^ k)))) :=
  ⟨fun m hm => t09_part1_sinhSinc_and_langevin m hm,
   fun A _ _ _ X Y => t09_part2_duhamel_commutator A X Y,
   fun _ _ M =>
     ⟨fun ω hω => kms_ergodic_radius M ω hω,
      fun u hu k => kms_zeroMoment_tendsto M u hu k,
      fun R hR => kms_Phi_tendstoUniformlyOn M R hR,
      fun K hK ε hε => kms_lee_yang_zeros M K hK ε hε,
      fun R hR => kms_langevin_uniform M R hR,
      fun R u hR hu => kms_tiltedMGF_uniform M R u hR hu,
      fun h_seq h_pos h_zero h_grow u hu k =>
        kms_tilted_moment_tendsto M h_seq h_pos h_zero h_grow u hu k⟩⟩

end HeisenbergFerromagnet
