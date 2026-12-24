-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The curvature of a holomorphic function on a strip

A holomorphic function on a strip whose real part is largest on the real axis is convex there, and its
second derivative at two real points is comparable.
-/

noncomputable section

namespace HeisenbergDyson.Strip

open Metric Set Filter Topology

/-- The strip `|Im ζ| < a`. -/
def strip (a : ℝ) : Set ℂ := {ζ | |ζ.im| < a}

/-! ### Basic geometry of the strip -/

private lemma isOpen_strip (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private lemma convex_strip (a : ℝ) : Convex ℝ (strip a) := by
  intro z hz w hw t s ht hs hts
  change |((t • z + s • w : ℂ)).im| < a
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have hz' : |z.im| < a := hz
  have hw' : |w.im| < a := hw
  have h1 : |t * z.im + s * w.im| ≤ t * |z.im| + s * |w.im| := by
    calc |t * z.im + s * w.im|
        ≤ |t * z.im| + |s * w.im| := abs_add_le _ _
      _ = |t| * |z.im| + |s| * |w.im| := by rw [abs_mul, abs_mul]
      _ = t * |z.im| + s * |w.im| := by rw [abs_of_nonneg ht, abs_of_nonneg hs]
  have h2 : t * |z.im| + s * |w.im| < (t + s) * a := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_add] at hts
      subst hts
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have htz : t * |z.im| < t * a := mul_lt_mul_of_pos_left hz' htpos
      have hsw : s * |w.im| ≤ s * a := mul_le_mul_of_nonneg_left hw'.le hs
      linarith
  rw [hts, one_mul] at h2
  linarith

private lemma ofReal_mem_strip {a : ℝ} (ha : 0 < a) (x : ℝ) : (x : ℂ) ∈ strip a := by
  change |(x : ℂ).im| < a
  simpa using ha

private lemma conj_mem_strip {a : ℝ} {z : ℂ} (hz : z ∈ strip a) :
    starRingEnd ℂ z ∈ strip a := by
  have hz' : |z.im| < a := hz
  change |(starRingEnd ℂ z).im| < a
  simpa [Complex.conj_im, abs_neg] using hz'

private lemma ball_ofReal_subset_strip {a r : ℝ} (hr : r ≤ a) (x : ℝ) :
    ball (x : ℂ) r ⊆ strip a := by
  intro z hz
  change |z.im| < a
  have h1 : |z.im| = |(z - (x : ℂ)).im| := by simp
  have h2 : |(z - (x : ℂ)).im| ≤ ‖z - (x : ℂ)‖ := Complex.abs_im_le_norm _
  have h3 : ‖z - (x : ℂ)‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  linarith

private lemma closedBall_ofReal_subset_strip {a r : ℝ} (hr : r < a) (x : ℝ) :
    closedBall (x : ℂ) r ⊆ strip a := by
  intro z hz
  change |z.im| < a
  have h1 : |z.im| = |(z - (x : ℂ)).im| := by simp
  have h2 : |(z - (x : ℂ)).im| ≤ ‖z - (x : ℂ)‖ := Complex.abs_im_le_norm _
  have h3 : ‖z - (x : ℂ)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  linarith

/-! ### Step 1: Schwarz reflection symmetry -/

private lemma hasDerivAt_conj_comp_conj {F : ℂ → ℂ} {z L : ℂ}
    (hF : HasDerivAt F L (starRingEnd ℂ z)) :
    HasDerivAt (fun w => starRingEnd ℂ (F (starRingEnd ℂ w))) (starRingEnd ℂ L) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hF ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.conjCLE.continuous
  have h_tendsto : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa using hcont.tendsto (0 : ℂ)
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have h1 := (hcont.tendsto L).comp (hF.comp h_tendsto)
  refine h1.congr (fun t => ?_)
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub,
    Complex.conj_conj, ← map_add]

private lemma conj_symm {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a)) (hreal : ∀ x : ℝ, (F x).im = 0) :
    ∀ z ∈ strip a, F (starRingEnd ℂ z) = starRingEnd ℂ (F z) := by
  let G : ℂ → ℂ := fun z => starRingEnd ℂ (F (starRingEnd ℂ z))
  have hG_diff : DifferentiableOn ℂ G (strip a) := by
    intro z hz
    have hFz : DifferentiableAt ℂ F (starRingEnd ℂ z) :=
      hF.differentiableAt ((isOpen_strip a).mem_nhds (conj_mem_strip hz))
    exact (hasDerivAt_conj_comp_conj hFz.hasDerivAt).differentiableAt.differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G (strip a) := hG_diff.analyticOnNhd (isOpen_strip a)
  have hF_an : AnalyticOnNhd ℂ F (strip a) := hF.analyticOnNhd (isOpen_strip a)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = F z := by
    have hseq : Tendsto (fun n : ℕ => (((((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp h1
      · refine Eventually.of_forall (fun n => ?_)
        change (((((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ) ≠ 0
        exact_mod_cast inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)
    refine hseq.frequently (Eventually.of_forall (fun n => ?_)).frequently
    change starRingEnd ℂ (F (starRingEnd ℂ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) =
      F ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hr := hreal (((n : ℝ) + 1)⁻¹)
    rw [Complex.conj_ofReal]
    apply Complex.ext
    · simp
    · simp only [Complex.conj_im, hr, neg_zero]
  have heq : EqOn G F (strip a) :=
    hG_an.eqOn_of_preconnected_of_frequently_eq hF_an (convex_strip a).isPreconnected
      (ofReal_mem_strip ha 0) hfreq
  intro z hz
  have hGz : starRingEnd ℂ (F (starRingEnd ℂ z)) = F z := heq hz
  calc F (starRingEnd ℂ z)
      = starRingEnd ℂ (starRingEnd ℂ (F (starRingEnd ℂ z))) := (Complex.conj_conj _).symm
    _ = starRingEnd ℂ (F z) := by rw [hGz]

private lemma deriv_conj_symm {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a)) (hreal : ∀ x : ℝ, (F x).im = 0) :
    ∀ z ∈ strip a, deriv F (starRingEnd ℂ z) = starRingEnd ℂ (deriv F z) := by
  have hsym := conj_symm ha hF hreal
  intro z hz
  have hFz : DifferentiableAt ℂ F (starRingEnd ℂ z) :=
    hF.differentiableAt ((isOpen_strip a).mem_nhds (conj_mem_strip hz))
  have hG : HasDerivAt (fun w => starRingEnd ℂ (F (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv F (starRingEnd ℂ z))) z :=
    hasDerivAt_conj_comp_conj hFz.hasDerivAt
  have heq : (fun w => starRingEnd ℂ (F (starRingEnd ℂ w))) =ᶠ[𝓝 z] F := by
    filter_upwards [(isOpen_strip a).mem_nhds hz] with w hw
    rw [hsym w hw, Complex.conj_conj]
  have h1 : deriv F z = starRingEnd ℂ (deriv F (starRingEnd ℂ z)) :=
    (hG.congr_of_eventuallyEq heq.symm).deriv
  calc deriv F (starRingEnd ℂ z)
      = starRingEnd ℂ (starRingEnd ℂ (deriv F (starRingEnd ℂ z))) := (Complex.conj_conj _).symm
    _ = starRingEnd ℂ (deriv F z) := by rw [← h1]

private lemma deriv_im_ofReal {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a)) (hreal : ∀ x : ℝ, (F x).im = 0) (x : ℝ) :
    (deriv F x).im = 0 := by
  have h := deriv_conj_symm ha hF hreal x (ofReal_mem_strip ha x)
  rw [Complex.conj_ofReal] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-! ### Step 0: Borel-Carathéodory and linear growth in smaller strips -/

private lemma borel_caratheodory_ball {g : ℂ → ℂ} {c : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hM : 0 < M)
    (hg_diff : DifferentiableOn ℂ g (ball c R')) (hg0 : g c = 0)
    (hgre : ∀ z ∈ ball c R', (g z).re ≤ M)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    ‖g z‖ * (R - ‖z - c‖) ≤ 2 * M * ‖z - c‖ := by
  let h : ℂ → ℂ := fun w => g w / ((2 * M : ℂ) - g w)
  have hne : ∀ w ∈ ball c R', (2 * M : ℂ) - g w ≠ 0 := by
    intro w hw h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith [hgre w hw]
  have hh_diff : DifferentiableOn ℂ h (ball c R') :=
    hg_diff.div ((differentiableOn_const _).sub hg_diff) hne
  have hh0 : h c = 0 := by simp [h, hg0]
  have hh_le : ∀ w ∈ ball c R', ‖h w‖ ≤ 1 := by
    intro w hw
    have hdpos : 0 < ‖(2 * M : ℂ) - g w‖ := norm_pos_iff.mpr (hne w hw)
    rw [show h w = g w / ((2 * M : ℂ) - g w) from rfl, norm_div, div_le_one hdpos]
    have hsq : ‖g w‖ ^ 2 ≤ ‖(2 * M : ℂ) - g w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
      nlinarith [hgre w hw]
    nlinarith [norm_nonneg (g w), norm_nonneg ((2 * M : ℂ) - g w)]
  have hd_diff : DifferentiableOn ℂ (dslope h c) (ball c R') :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).mpr hh_diff
  have hd_dc : DiffContOnCl ℂ (dslope h c) (ball c R) :=
    ⟨hd_diff.mono (ball_subset_ball hRR'.le),
      (hd_diff.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hRR'))).continuousOn⟩
  have hfront : ∀ w ∈ frontier (ball c R), ‖dslope h c w‖ ≤ R⁻¹ := by
    intro w hw
    have hws : w ∈ sphere c R := frontier_ball_subset_sphere hw
    have hnorm : ‖w - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hws
    have hwne : w ≠ c := by
      intro hwc
      rw [hwc, sub_self, norm_zero] at hnorm
      linarith
    have hwb : w ∈ ball c R' := by
      rw [Metric.mem_ball, dist_eq_norm, hnorm]
      exact hRR'
    rw [dslope_of_ne h hwne, slope_def_module, hh0, sub_zero, norm_smul, norm_inv, hnorm]
    calc R⁻¹ * ‖h w‖ ≤ R⁻¹ * 1 := by gcongr; exact hh_le w hwb
      _ = R⁻¹ := mul_one _
  have hz_cl : z ∈ closure (ball c R) := by
    rw [closure_ball c hR.ne']
    exact hz
  have hdz : ‖dslope h c z‖ ≤ R⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_dc hfront hz_cl
  have hhz : ‖h z‖ ≤ ‖z - c‖ / R := by
    by_cases hzc : z = c
    · subst hzc
      simp [hh0]
    · rw [dslope_of_ne h hzc, slope_def_module, hh0, sub_zero, norm_smul, norm_inv] at hdz
      have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
      rw [le_div_iff₀ hR]
      calc ‖h z‖ * R = (‖z - c‖⁻¹ * ‖h z‖) * (‖z - c‖ * R) := by field_simp [hpos.ne']
        _ ≤ R⁻¹ * (‖z - c‖ * R) := mul_le_mul_of_nonneg_right hdz (mul_nonneg hpos.le hR.le)
        _ = ‖z - c‖ := by field_simp [hR.ne']
  have hzb : z ∈ ball c R' := closedBall_subset_ball hRR' hz
  have hg_eq : ‖g z‖ = ‖h z‖ * ‖(2 * M : ℂ) - g z‖ := by
    have h1 : g z = h z * ((2 * M : ℂ) - g z) := by
      dsimp [h]
      exact (div_mul_cancel₀ _ (hne z hzb)).symm
    conv_lhs => rw [h1]
    exact norm_mul _ _
  have htri : ‖(2 * M : ℂ) - g z‖ ≤ 2 * M + ‖g z‖ := by
    calc ‖(2 * M : ℂ) - g z‖ ≤ ‖(2 * M : ℂ)‖ + ‖g z‖ := norm_sub_le _ _
      _ = 2 * M + ‖g z‖ := by
          rw [show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hmul : ‖g z‖ * R ≤ ‖z - c‖ * (2 * M + ‖g z‖) := by
    calc ‖g z‖ * R = (‖h z‖ * ‖(2 * M : ℂ) - g z‖) * R := by rw [hg_eq]
      _ ≤ (‖z - c‖ / R * (2 * M + ‖g z‖)) * R := by
          gcongr
      _ = ‖z - c‖ * (2 * M + ‖g z‖) := by field_simp
  linarith

private lemma strip_norm_bound {a b K : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b < a)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (strip a))
    (hreal : ∀ x : ℝ, (F x).im = 0) (hnonneg : ∀ x : ℝ, 0 ≤ (F x).re)
    (hK : ∀ x : ℝ, (F x).re ≤ K * (1 + |x|))
    (hmax : ∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ z : ℂ, |z.im| ≤ b → ‖F z‖ ≤ Kb * (1 + |z.re|) := by
  let R : ℝ := (b + a) / 2
  let R' : ℝ := (R + a) / 2
  let K₀ : ℝ := max K 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hbR : b < R := by dsimp [R]; linarith
  have hRR' : R < R' := by dsimp [R, R']; linarith
  have hR'a : R' < a := by dsimp [R, R']; linarith
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hKK₀ : K ≤ K₀ := le_max_left K 1
  refine ⟨(2 * b / (R - b) + 1) * K₀ * (1 + R'), by positivity, ?_⟩
  intro z hz
  let x : ℝ := z.re
  let M : ℝ := K₀ * (1 + |x| + R')
  have hM : 0 < M := by dsimp [M]; positivity
  have hg_diff : DifferentiableOn ℂ (fun w => F w - F x) (ball (x : ℂ) R') :=
    (hF.mono (ball_ofReal_subset_strip hR'a.le x)).sub (differentiableOn_const _)
  have hgre : ∀ w ∈ ball (x : ℂ) R', (F w - F x).re ≤ M := by
    intro w hw
    have hw_strip : |w.im| < a := ball_ofReal_subset_strip hR'a.le x hw
    have hw_re : |w.re| ≤ |x| + R' := by
      have h1 : |w.re - x| ≤ ‖w - (x : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (w - (x : ℂ))
      have h2 : ‖w - (x : ℂ)‖ < R' := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h3 : |w.re| ≤ |w.re - x| + |x| := by
        have := abs_add_le (w.re - x) x
        simpa using this
      linarith
    have hFw : (F w).re ≤ (F w.re).re := by
      have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      simpa [← hw_eq] using hmax w.re w.im hw_strip
    have hFw' : (F w.re).re ≤ M := by
      calc (F w.re).re ≤ K * (1 + |w.re|) := hK w.re
        _ ≤ K₀ * (1 + |w.re|) := by nlinarith [abs_nonneg w.re]
        _ ≤ K₀ * (1 + |x| + R') := by nlinarith [hK₀_pos]
    simp only [Complex.sub_re]
    linarith [hnonneg x]
  have hzc : ‖z - (x : ℂ)‖ = |z.im| := by
    have hsub : z - (x : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [x]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hz_ball : z ∈ closedBall (x : ℂ) R := by
    rw [Metric.mem_closedBall, dist_eq_norm, hzc]
    linarith
  have hbc := borel_caratheodory_ball hR hRR' hM hg_diff (sub_self _) hgre hz_ball
  have hdiff_le : ‖F z - F x‖ ≤ (2 * b / (R - b)) * M := by
    rw [hzc] at hbc
    have h1 : ‖F z - F x‖ * (R - b) ≤ 2 * M * b := by
      calc ‖F z - F x‖ * (R - b)
          ≤ ‖F z - F x‖ * (R - |z.im|) := by nlinarith [norm_nonneg (F z - F x)]
        _ ≤ 2 * M * |z.im| := hbc
        _ ≤ 2 * M * b := by nlinarith
    have hRb : 0 < R - b := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hRb]
    linarith
  have hFx_norm : ‖F x‖ ≤ M := by
    have hFx_eq : F x = ((F x).re : ℂ) := by apply Complex.ext <;> simp [hreal x]
    rw [hFx_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
    calc (F x).re ≤ K * (1 + |x|) := hK x
      _ ≤ K₀ * (1 + |x|) := by nlinarith [abs_nonneg x]
      _ ≤ K₀ * (1 + |x| + R') := by nlinarith [hK₀_pos, hR, hRR']
  have hM_le : M ≤ K₀ * (1 + R') * (1 + |x|) := by
    dsimp [M]
    have h1 : 1 + |x| + R' ≤ (1 + R') * (1 + |x|) := by nlinarith [abs_nonneg x, hR, hRR']
    have h2 : K₀ * (1 + |x| + R') ≤ K₀ * ((1 + R') * (1 + |x|)) :=
      mul_le_mul_of_nonneg_left h1 hK₀_pos.le
    linarith
  calc ‖F z‖ = ‖(F z - F x) + F x‖ := by ring_nf
    _ ≤ ‖F z - F x‖ + ‖F x‖ := norm_add_le _ _
    _ ≤ (2 * b / (R - b)) * M + M := by linarith
    _ = (2 * b / (R - b) + 1) * M := by ring
    _ ≤ (2 * b / (R - b) + 1) * (K₀ * (1 + R') * (1 + |x|)) := by
        have hpos : 0 ≤ 2 * b / (R - b) + 1 := by positivity
        exact mul_le_mul_of_nonneg_left hM_le hpos
    _ = (2 * b / (R - b) + 1) * K₀ * (1 + R') * (1 + |z.re|) := by
        dsimp [x]; ring

/-! ### Step 2: Monotonicity of `Re F(x + iy)` in `y` via Phragmén-Lindelöf -/

private lemma phragmen_lindelof_linear {t δ A : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hA : 0 ≤ A)
    {E : ℂ → ℂ}
    (hE_diff : DifferentiableOn ℂ E {z | -t / 2 - δ < z.im ∧ z.im < δ})
    (hE_growth : ∀ z : ℂ, -t / 2 ≤ z.im → z.im ≤ 0 → ‖E z‖ ≤ Real.exp (A * (1 + |z.re|)))
    (hE_top : ∀ x : ℝ, ‖E (x : ℂ)‖ ≤ 1)
    (hE_bot : ∀ x : ℝ, ‖E ((x : ℂ) + (-t / 2 : ℝ) * Complex.I)‖ ≤ 1)
    {z : ℂ} (hz1 : -t / 2 ≤ z.im) (hz2 : z.im ≤ 0) :
    ‖E z‖ ≤ 1 := by
  by_cases htop : z.im = 0
  · have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [htop]
    rw [hz_eq]
    exact hE_top z.re
  by_cases hbot : z.im = -t / 2
  · have hz_eq : z = (z.re : ℂ) + (-t / 2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [hbot]
    rw [hz_eq]
    exact hE_bot z.re
  have hz1' : -t / 2 < z.im := lt_of_le_of_ne hz1 (Ne.symm hbot)
  have hz2' : z.im < 0 := lt_of_le_of_ne hz2 htop
  have hε_bound : ∀ ε : ℝ, 0 < ε → ‖E z‖ ≤ Real.exp (ε * ((t / 2) ^ 2 + z.re ^ 2 - z.im ^ 2)) := by
    intro ε hε
    let L : ℝ := max (|z.re| + 1) (max 1 (2 * A / ε + 1))
    have hL_z : |z.re| < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hL_1 : 1 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
    have hL_A : 2 * A / ε ≤ L :=
      le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hL_pos : 0 < L := by linarith
    have hL_quad : A * (1 + L) ≤ ε * L ^ 2 := by
      have h1 : 2 * A ≤ ε * L := by
        have := (div_le_iff₀ hε).mp hL_A
        linarith
      nlinarith
    let U : Set ℂ := {w | -L < w.re ∧ w.re < L ∧ -t / 2 < w.im ∧ w.im < 0}
    let K_set : Set ℂ := {w | -L ≤ w.re ∧ w.re ≤ L ∧ -t / 2 ≤ w.im ∧ w.im ≤ 0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter <|
      (isOpen_lt Complex.continuous_re continuous_const).inter <|
      (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hK_closed : IsClosed K_set :=
      (isClosed_le continuous_const Complex.continuous_re).inter <|
      (isClosed_le Complex.continuous_re continuous_const).inter <|
      (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
    have hclU : closure U ⊆ K_set :=
      closure_minimal (fun w ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩) hK_closed
    have hU_bdd : Bornology.IsBounded U := by
      have hcb : Bornology.IsBounded (closedBall (0 : ℂ) (L + t / 2)) := isBounded_closedBall
      refine hcb.subset ?_
      intro w ⟨h1, h2, h3, h4⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      have hnorm : ‖w‖ ≤ |w.re| + |w.im| := by
        calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [← hw_eq]
          _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |w.re| + |w.im| := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hre : |w.re| ≤ L := abs_le.mpr ⟨h1.le, h2.le⟩
      have him : |w.im| ≤ t / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    let H : ℂ → ℂ := fun w => E w * Complex.exp (-(ε : ℂ) * w ^ 2)
    have hK_sub : K_set ⊆ {w | -t / 2 - δ < w.im ∧ w.im < δ} := by
      intro w ⟨_, _, h3, h4⟩
      exact ⟨by linarith, by linarith⟩
    have hH_diff_S : DifferentiableOn ℂ H {w | -t / 2 - δ < w.im ∧ w.im < δ} :=
      hE_diff.mul (((differentiableOn_const _).mul (differentiableOn_id.pow 2)).cexp)
    have hH_dc : DiffContOnCl ℂ H U :=
      ⟨hH_diff_S.mono (fun w hw => hK_sub (hclU (subset_closure hw))),
        (hH_diff_S.mono (hclU.trans hK_sub)).continuousOn⟩
    have hnorm_exp : ∀ w : ℂ, ‖Complex.exp (-(ε : ℂ) * w ^ 2)‖ =
        Real.exp (-ε * (w.re ^ 2 - w.im ^ 2)) := by
      intro w
      rw [Complex.norm_exp]
      congr 1
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hfront : ∀ w ∈ frontier U, ‖H w‖ ≤ Real.exp (ε * (t / 2) ^ 2) := by
      intro w hw
      have hwK : w ∈ K_set := hclU hw.1
      have hw_not_U : w ∉ U := by
        have := hw.2
        rwa [hU_open.interior_eq] at this
      rcases hwK with ⟨h1, h2, h3, h4⟩
      have him_sq : w.im ^ 2 ≤ (t / 2) ^ 2 := by nlinarith
      have hH_eq : ‖H w‖ = ‖E w‖ * Real.exp (-ε * (w.re ^ 2 - w.im ^ 2)) := by
        dsimp [H]
        rw [norm_mul, hnorm_exp]
      rw [hH_eq]
      by_cases hw_im0 : w.im = 0
      · have hw_eq : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw_im0]
        have hEw : ‖E w‖ ≤ 1 := by rw [hw_eq]; exact hE_top w.re
        calc ‖E w‖ * Real.exp (-ε * (w.re ^ 2 - w.im ^ 2))
            ≤ 1 * Real.exp (-ε * (w.re ^ 2 - w.im ^ 2)) := by gcongr
          _ = Real.exp (-ε * (w.re ^ 2 - w.im ^ 2)) := one_mul _
          _ ≤ Real.exp (ε * (t / 2) ^ 2) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w.re])
      by_cases hw_imt : w.im = -t / 2
      · have hw_eq : w = (w.re : ℂ) + (-t / 2 : ℝ) * Complex.I := by
          apply Complex.ext <;> simp [hw_imt]
        have hEw : ‖E w‖ ≤ 1 := by rw [hw_eq]; exact hE_bot w.re
        calc ‖E w‖ * Real.exp (-ε * (w.re ^ 2 - w.im ^ 2))
            ≤ 1 * Real.exp (-ε * (w.re ^ 2 - w.im ^ 2)) := by gcongr
          _ = Real.exp (-ε * (w.re ^ 2 - w.im ^ 2)) := one_mul _
          _ ≤ Real.exp (ε * (t / 2) ^ 2) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w.re])
      have hre_edge : |w.re| = L := by
        by_contra hne
        have hlt1 : -L < w.re := by
          refine lt_of_le_of_ne h1 (fun h => hne ?_)
          rw [← h, abs_neg, abs_of_pos hL_pos]
        have hlt2 : w.re < L := by
          refine lt_of_le_of_ne h2 (fun h => hne ?_)
          rw [h, abs_of_pos hL_pos]
        exact hw_not_U ⟨hlt1, hlt2, lt_of_le_of_ne h3 (Ne.symm hw_imt), lt_of_le_of_ne h4 hw_im0⟩
      have hre_sq : w.re ^ 2 = L ^ 2 := by
        rw [← sq_abs, hre_edge]
      have hEw : ‖E w‖ ≤ Real.exp (A * (1 + L)) := by
        simpa [hre_edge] using hE_growth w h3 h4
      calc ‖E w‖ * Real.exp (-ε * (w.re ^ 2 - w.im ^ 2))
          ≤ Real.exp (A * (1 + L)) * Real.exp (-ε * (L ^ 2 - w.im ^ 2)) := by
              rw [hre_sq]; gcongr
        _ = Real.exp (A * (1 + L) + -ε * (L ^ 2 - w.im ^ 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (ε * (t / 2) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hzU : z ∈ U := by
      have habs := abs_lt.mp hL_z
      exact ⟨habs.1, habs.2, hz1', hz2'⟩
    have hHz : ‖H z‖ ≤ Real.exp (ε * (t / 2) ^ 2) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hH_dc hfront (subset_closure hzU)
    have hHz' : ‖E z‖ * Real.exp (-ε * (z.re ^ 2 - z.im ^ 2)) ≤ Real.exp (ε * (t / 2) ^ 2) := by
      dsimp [H] at hHz
      rw [norm_mul, hnorm_exp] at hHz
      exact hHz
    calc ‖E z‖
        = ‖E z‖ * Real.exp (-ε * (z.re ^ 2 - z.im ^ 2)) *
            Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]
            have : -ε * (z.re ^ 2 - z.im ^ 2) + ε * (z.re ^ 2 - z.im ^ 2) = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
      _ ≤ Real.exp (ε * (t / 2) ^ 2) * Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) := by gcongr
      _ = Real.exp (ε * ((t / 2) ^ 2 + z.re ^ 2 - z.im ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
  let C : ℝ := (t / 2) ^ 2 + z.re ^ 2 - z.im ^ 2
  have hlim : Tendsto (fun n : ℕ => Real.exp (((n : ℝ) + 1)⁻¹ * C)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * C) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.mul_const C
    have h2 : Tendsto (fun n : ℕ => Real.exp (((n : ℝ) + 1)⁻¹ * C)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at h2
  exact ge_of_tendsto hlim (Eventually.of_forall (fun n => hε_bound _ (by positivity)))

private lemma re_antitone_im {a K : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (hreal : ∀ x : ℝ, (F x).im = 0) (hnonneg : ∀ x : ℝ, 0 ≤ (F x).re)
    (hK : ∀ x : ℝ, (F x).re ≤ K * (1 + |x|))
    (hmax : ∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re)
    {x y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hsum : y₁ + y₂ < a) :
    (F ((x : ℂ) + (y₂ : ℂ) * Complex.I)).re ≤ (F ((x : ℂ) + (y₁ : ℂ) * Complex.I)).re := by
  let t : ℝ := y₁ + y₂
  by_cases ht0 : t = 0
  · have hy10 : y₁ = 0 := by linarith
    have hy20 : y₂ = 0 := by linarith
    simp [hy10, hy20]
  have ht : 0 < t := lt_of_le_of_ne (by dsimp [t]; linarith) (Ne.symm ht0)
  have hta : t < a := hsum
  let b : ℝ := (a + t) / 2
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  obtain ⟨Kb, hKb0, hKb⟩ := strip_norm_bound ha hb0 hba hF hreal hnonneg hK hmax
  let δ : ℝ := (a - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let E : ℂ → ℂ := fun z => Complex.exp (F (z + (t : ℂ) * Complex.I) - F z)
  have hE_diff : DifferentiableOn ℂ E {z | -t / 2 - δ < z.im ∧ z.im < δ} := by
    have h1 : DifferentiableOn ℂ (fun z => F (z + (t : ℂ) * Complex.I))
        {z | -t / 2 - δ < z.im ∧ z.im < δ} := by
      refine hF.comp (differentiableOn_id.add (differentiableOn_const _)) ?_
      intro z ⟨h1, h2⟩
      change |(z + (t : ℂ) * Complex.I).im| < a
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact abs_lt.mpr ⟨by dsimp [δ] at h1; linarith, by dsimp [δ] at h2; linarith⟩
    have h2 : DifferentiableOn ℂ F {z | -t / 2 - δ < z.im ∧ z.im < δ} := by
      refine hF.mono ?_
      intro z ⟨h1, h2⟩
      change |z.im| < a
      exact abs_lt.mpr ⟨by dsimp [δ] at h1; linarith, by dsimp [δ] at h2; linarith⟩
    exact (h1.sub h2).cexp
  have hE_growth : ∀ z : ℂ, -t / 2 ≤ z.im → z.im ≤ 0 →
      ‖E z‖ ≤ Real.exp ((2 * Kb) * (1 + |z.re|)) := by
    intro z hz1 hz2
    dsimp [E]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h1 : |z.im| ≤ b := abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have h2 : |(z + (t : ℂ) * Complex.I).im| ≤ b := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have hre_eq : (z + (t : ℂ) * Complex.I).re = z.re := by simp
    have hb1 := hKb z h1
    have hb2 := hKb (z + (t : ℂ) * Complex.I) h2
    rw [hre_eq] at hb2
    calc (F (z + (t : ℂ) * Complex.I) - F z).re
        ≤ ‖F (z + (t : ℂ) * Complex.I) - F z‖ := Complex.re_le_norm _
      _ ≤ ‖F (z + (t : ℂ) * Complex.I)‖ + ‖F z‖ := norm_sub_le _ _
      _ ≤ Kb * (1 + |z.re|) + Kb * (1 + |z.re|) := by linarith
      _ = (2 * Kb) * (1 + |z.re|) := by ring
  have hE_top : ∀ u : ℝ, ‖E (u : ℂ)‖ ≤ 1 := by
    intro u
    dsimp [E]
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re]
    have h := hmax u t (by rw [abs_of_pos ht]; exact hta)
    linarith
  have hsym := conj_symm ha hF hreal
  have hE_bot : ∀ u : ℝ, ‖E ((u : ℂ) + (-t / 2 : ℝ) * Complex.I)‖ ≤ 1 := by
    intro u
    dsimp [E]
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hz_mem : (u : ℂ) + (-t / 2 : ℝ) * Complex.I ∈ strip a := by
      change |((u : ℂ) + (-t / 2 : ℝ) * Complex.I).im| < a
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hconj : ((u : ℂ) + (-t / 2 : ℝ) * Complex.I) + (t : ℂ) * Complex.I =
        starRingEnd ℂ ((u : ℂ) + (-t / 2 : ℝ) * Complex.I) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hconj, hsym _ hz_mem]
    simp
  let z₀ : ℂ := (x : ℂ) + (-y₁ : ℝ) * Complex.I
  have hz₀1 : -t / 2 ≤ z₀.im := by
    simp only [z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    dsimp [t]; linarith
  have hz₀2 : z₀.im ≤ 0 := by
    simp only [z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith
  have hEz₀ : ‖E z₀‖ ≤ 1 :=
    phragmen_lindelof_linear ht hδ (by positivity) hE_diff hE_growth hE_top hE_bot hz₀1 hz₀2
  have hre_le : (F (z₀ + (t : ℂ) * Complex.I)).re ≤ (F z₀).re := by
    dsimp [E] at hEz₀
    rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp] at hEz₀
    simp only [Complex.sub_re] at hEz₀
    linarith
  have hz₀_shift : z₀ + (t : ℂ) * Complex.I = (x : ℂ) + (y₂ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z₀, t]
  have hz₀_conj : z₀ = starRingEnd ℂ ((x : ℂ) + (y₁ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [z₀]
  have hy1_mem : (x : ℂ) + (y₁ : ℂ) * Complex.I ∈ strip a := by
    change |((x : ℂ) + (y₁ : ℂ) * Complex.I).im| < a
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [hz₀_shift, hz₀_conj, hsym _ hy1_mem, Complex.conj_re] at hre_le
  exact hre_le

/-! ### Step 3: `Im F' ≥ 0` on the upper half-strip `0 ≤ Im z < a / 2` -/

private lemma deriv_im_nonneg_of_im_nonneg {a K : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (hreal : ∀ x : ℝ, (F x).im = 0) (hnonneg : ∀ x : ℝ, 0 ≤ (F x).re)
    (hK : ∀ x : ℝ, (F x).re ≤ K * (1 + |x|))
    (hmax : ∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re)
    {z : ℂ} (hz0 : 0 ≤ z.im) (hza : z.im < a / 2) :
    0 ≤ (deriv F z).im := by
  have hz_mem : z ∈ strip a := by
    change |z.im| < a
    rw [abs_of_nonneg hz0]
    linarith
  have hFz : HasDerivAt F (deriv F z) z :=
    (hF.differentiableAt ((isOpen_strip a).mem_nhds hz_mem)).hasDerivAt
  let γ : ℝ → ℂ := fun s => (z.re : ℂ) + (s : ℂ) * Complex.I
  have hγ_eq : γ z.im = z := Complex.re_add_im z
  have hγ : HasDerivAt γ Complex.I z.im := by
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 z.im := by
      have h1 : HasDerivAt (fun s : ℝ => Complex.ofRealCLM s) (Complex.ofRealCLM 1) z.im :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im (hasDerivAt_id z.im)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using h1
    simpa [γ] using (hof.mul_const Complex.I).const_add (z.re : ℂ)
  have hFγ : HasDerivAt (fun s : ℝ => F (γ s)) (Complex.I * deriv F z) z.im := by
    have h1 := hFz.hasFDerivAt.restrictScalars ℝ
    rw [← hγ_eq] at h1
    simpa [Function.comp_def, hγ_eq] using h1.comp_hasDerivAt z.im hγ
  let ψ : ℝ → ℝ := fun s => (F (γ s)).re
  have hψ : HasDerivAt ψ (-(deriv F z).im) z.im := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.im hFγ
    simpa [ψ, Function.comp_def, Complex.mul_re] using h1
  have hslope := hasDerivAt_iff_tendsto_slope.mp hψ
  let d : ℝ := a / 2 - z.im
  have hd : 0 < d := by dsimp [d]; linarith
  let u : ℕ → ℝ := fun n => z.im + d / ((n : ℝ) + 2)
  have hu_tend : Tendsto u atTop (𝓝[≠] z.im) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => d / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using h1.const_mul d
      simpa [u] using h0.const_add z.im
    · refine Eventually.of_forall (fun n => ?_)
      change u n ≠ z.im
      have hpos : 0 < d / ((n : ℝ) + 2) := by positivity
      dsimp [u]
      linarith
  have hlim : Tendsto (fun n => slope ψ z.im (u n)) atTop (𝓝 (-(deriv F z).im)) :=
    hslope.comp hu_tend
  have hnonpos : ∀ n : ℕ, slope ψ z.im (u n) ≤ 0 := by
    intro n
    have hpos : 0 < d / ((n : ℝ) + 2) := by positivity
    have hlt_d : d / ((n : ℝ) + 2) < d := by
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_self hd h2
    have hle : z.im ≤ u n := by dsimp [u]; linarith
    have hsum : z.im + u n < a := by dsimp [u, d] at hlt_d ⊢; linarith
    have hψ_le : ψ (u n) ≤ ψ z.im :=
      re_antitone_im ha hF hreal hnonneg hK hmax hz0 hle hsum
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hle0 : -(deriv F z).im ≤ 0 :=
    le_of_tendsto hlim (Eventually.of_forall hnonpos)
  linarith

private lemma deriv_im_mul_sin_nonneg {a K r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr : r < a / 2)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (strip a))
    (hreal : ∀ x : ℝ, (F x).im = 0) (hnonneg : ∀ x : ℝ, 0 ≤ (F x).re)
    (hK : ∀ x : ℝ, (F x).re ≤ K * (1 + |x|))
    (hmax : ∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re)
    (c₀ θ : ℝ) :
    0 ≤ (deriv F ((c₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im * Real.sin θ := by
  let z : ℂ := (c₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hzim : z.im = r * Real.sin θ := by
    simp [z, Complex.mul_im, Complex.exp_im]
  have hz_mem : z ∈ strip a := by
    change |z.im| < a
    rw [hzim, abs_mul, abs_of_pos hr0]
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    nlinarith
  by_cases hsin : 0 ≤ Real.sin θ
  · have hz0 : 0 ≤ z.im := by rw [hzim]; exact mul_nonneg hr0.le hsin
    have hza : z.im < a / 2 := by
      rw [hzim]
      have h1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
      nlinarith
    have hq : 0 ≤ (deriv F z).im :=
      deriv_im_nonneg_of_im_nonneg ha hF hreal hnonneg hK hmax hz0 hza
    exact mul_nonneg hq hsin
  · push_neg at hsin
    have hconj_im : (starRingEnd ℂ z).im = r * (-Real.sin θ) := by
      rw [Complex.conj_im, hzim]; ring
    have hcz0 : 0 ≤ (starRingEnd ℂ z).im := by
      rw [hconj_im]; nlinarith
    have hcza : (starRingEnd ℂ z).im < a / 2 := by
      rw [hconj_im]
      have h1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
      nlinarith
    have hq : 0 ≤ (deriv F (starRingEnd ℂ z)).im :=
      deriv_im_nonneg_of_im_nonneg ha hF hreal hnonneg hK hmax hcz0 hcza
    rw [deriv_conj_symm ha hF hreal z hz_mem, Complex.conj_im] at hq
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hsin.le

/-! ### Step 4: Integral formula for `F''` and local Harnack inequality -/

private lemma w_mul_conj {r : ℝ} (θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (r : ℂ) ^ 2 := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  calc (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
        ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
      = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
    _ = (r : ℂ) ^ 2 * Complex.exp 0 := by rw [← Complex.exp_add, add_neg_cancel]
    _ = (r : ℂ) ^ 2 := by simp

private lemma w_norm {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
  simp

private lemma kernel_conj_eq {r u : ℝ} (hr : 0 < r) (hu : |u| ≤ r / 2) (θ : ℝ) :
    let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    w * (r : ℂ) ^ 2 / ((r : ℂ) ^ 2 - (u : ℂ) * w) ^ 2 =
      starRingEnd ℂ (w / (w - (u : ℂ)) ^ 2) := by
  intro w
  have hwc : w * starRingEnd ℂ w = (r : ℂ) ^ 2 := w_mul_conj θ
  have hwn : ‖w‖ = r := w_norm hr θ
  have hd1 : w - (u : ℂ) ≠ 0 := by
    intro h0
    have heq : w = (u : ℂ) := sub_eq_zero.mp h0
    have hnorm : ‖w‖ = |u| := by
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hd2 : (r : ℂ) ^ 2 - (u : ℂ) * w ≠ 0 := by
    intro h0
    have heq : (u : ℂ) * w = (r : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hwn, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hnorm
    nlinarith
  have hd1c : starRingEnd ℂ w - (u : ℂ) ≠ 0 := by
    intro h0
    apply hd1
    have := congrArg (starRingEnd ℂ) h0
    simpa [map_sub, Complex.conj_conj, Complex.conj_ofReal] using this
  rw [map_div₀, map_pow, map_sub, Complex.conj_ofReal]
  rw [div_eq_div_iff (pow_ne_zero 2 hd2) (pow_ne_zero 2 hd1c)]
  rw [← hwc]
  ring

private lemma neg_im_kernel_eq {r u : ℝ} (hr : 0 < r) (hu : |u| ≤ r / 2) (θ : ℝ) :
    -(((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (u : ℂ)) ^ 2).im =
      r * (r ^ 2 - u ^ 2) * Real.sin θ /
        ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (u : ℂ)‖ ^ 4 := by
  set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hwc : w * starRingEnd ℂ w = (r : ℂ) ^ 2 := w_mul_conj θ
  have hwn : ‖w‖ = r := w_norm hr θ
  set d : ℂ := w - (u : ℂ)
  have hd : d ≠ 0 := by
    intro h0
    have heq : w = (u : ℂ) := sub_eq_zero.mp h0
    have hnorm : ‖w‖ = |u| := by rw [heq, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hmul : d * starRingEnd ℂ d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmul4 : d ^ 2 * (starRingEnd ℂ d) ^ 2 = ((‖d‖ ^ 4 : ℝ) : ℂ) := by
    calc d ^ 2 * (starRingEnd ℂ d) ^ 2 = (d * starRingEnd ℂ d) ^ 2 := by ring
      _ = (((‖d‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hmul]
      _ = ((‖d‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have hfrac : w / d ^ 2 = (w * (starRingEnd ℂ d) ^ 2) / ((‖d‖ ^ 4 : ℝ) : ℂ) := by
    have hdn4 : ((‖d‖ ^ 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 4 hdnorm.ne'
    rw [div_eq_div_iff (pow_ne_zero 2 hd) hdn4, ← hmul4]
    ring
  have hnum : w * (starRingEnd ℂ d) ^ 2 =
      (r : ℂ) ^ 2 * starRingEnd ℂ w - 2 * (u : ℂ) * (r : ℂ) ^ 2 + (u : ℂ) ^ 2 * w := by
    have hdc : starRingEnd ℂ d = starRingEnd ℂ w - (u : ℂ) := by
      simp [d, map_sub, Complex.conj_ofReal]
    rw [hdc]
    linear_combination (starRingEnd ℂ w - 2 * (u : ℂ)) * hwc
  have hwim : w.im = r * Real.sin θ := by
    simp [w, Complex.mul_im, Complex.exp_im]
  have hnum_im : (w * (starRingEnd ℂ d) ^ 2).im = -(r * (r ^ 2 - u ^ 2) * Real.sin θ) := by
    rw [hnum]
    have hre1 : ((r : ℂ) ^ 2).re = r ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have him1 : ((r : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hre2 : ((u : ℂ) ^ 2).re = u ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have him2 : ((u : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have him3 : (2 * (u : ℂ) * (r : ℂ) ^ 2).im = 0 := by
      have h3 : (2 * (u : ℂ) * (r : ℂ) ^ 2) = ((2 * u * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h3, Complex.ofReal_im]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_im,
      hre1, him1, hre2, him2, him3, zero_mul, add_zero, sub_zero, hwim]
    ring
  rw [hfrac, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hnum_im, div_eq_mul_inv]
  ring

private lemma second_deriv_integral_formula {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a)) (hreal : ∀ x : ℝ, (F x).im = 0)
    {c₀ x : ℝ} (hx : |x - c₀| ≤ (a / 4) / 2) :
    let r : ℝ := a / 4
    let u : ℝ := x - c₀
    (deriv (deriv F) x).re = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (deriv F ((c₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im *
        (r * (r ^ 2 - u ^ 2) * Real.sin θ /
          ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (u : ℂ)‖ ^ 4) := by
  intro r u
  have hr : 0 < r := by dsimp [r]; linarith
  have hra : r < a := by dsimp [r]; linarith
  have h3ra : 3 * r / 2 < a := by dsimp [r]; linarith
  have hu : |u| ≤ r / 2 := hx
  let f : ℂ → ℂ := deriv F
  let f₀ : ℂ → ℂ := fun z => f z - f (x : ℂ)
  have hf_diff : DifferentiableOn ℂ f (strip a) := hF.deriv (isOpen_strip a)
  have hf₀_diff : DifferentiableOn ℂ f₀ (strip a) := hf_diff.sub (differentiableOn_const _)
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_cont : Continuous w :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hcm : ∀ θ : ℝ, circleMap (c₀ : ℂ) r θ = (c₀ : ℂ) + w θ := fun θ => by
    simp [circleMap, w]
  have hdcm : ∀ θ : ℝ, deriv (circleMap (c₀ : ℂ) r) θ = w θ * Complex.I := fun θ => by
    rw [deriv_circleMap]; simp [circleMap, w]
  have hwu_ne : ∀ θ : ℝ, w θ - (u : ℂ) ≠ 0 := by
    intro θ h0
    have heq : w θ = (u : ℂ) := sub_eq_zero.mp h0
    have h1 : ‖w θ‖ = r := w_norm hr θ
    have h2 : ‖w θ‖ = |u| := by rw [heq, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hw_ne : ∀ θ : ℝ, w θ ≠ 0 := by
    intro θ h0
    have h1 : ‖w θ‖ = r := w_norm hr θ
    rw [h0, norm_zero] at h1
    linarith
  have hmem_circle : ∀ θ : ℝ, (c₀ : ℂ) + w θ ∈ strip a := by
    intro θ
    apply closedBall_ofReal_subset_strip hra c₀
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (w_norm hr θ).le
  -- First Cauchy integral: g = dslope f x at x
  have hg_diff : DifferentiableOn ℂ (dslope f (x : ℂ)) (strip a) :=
    (Complex.differentiableOn_dslope ((isOpen_strip a).mem_nhds (ofReal_mem_strip ha x))).mpr hf_diff
  have hx_ball : (x : ℂ) ∈ ball (c₀ : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [u] at hu; linarith
  have hcauchy1 := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hx_ball
    (hg_diff.mono (closedBall_ofReal_subset_strip hra c₀)).continuousOn
    (fun z hz => hg_diff.differentiableAt ((isOpen_strip a).mem_nhds
      (ball_ofReal_subset_strip hra.le c₀ hz.1)))
  rw [dslope_same] at hcauchy1
  let K : ℝ → ℂ := fun θ => w θ / (w θ - (u : ℂ)) ^ 2
  have hI1 : deriv f (x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f₀ ((c₀ : ℂ) + w θ) * K θ := by
    rw [← hcauchy1, circleIntegral, ← intervalIntegral.integral_smul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    rw [hcm θ, hdcm θ]
    have hsub : (c₀ : ℂ) + w θ - (x : ℂ) = w θ - (u : ℂ) := by
      dsimp [u]; push_cast; ring
    have hne : (c₀ : ℂ) + w θ ≠ (x : ℂ) := by
      intro h
      apply hwu_ne θ
      rw [← hsub, h, sub_self]
    rw [dslope_of_ne f hne, slope_def_field, hsub]
    simp only [smul_eq_mul]
    dsimp [f₀, K]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [Complex.I_ne_zero, hpi, hwu_ne θ]
  -- Second Cauchy integral: k(z) = (z - c₀) * f₀(z) * r^2 / (r^2 - u*(z - c₀))^2 at c₀
  let k : ℂ → ℂ := fun z =>
    (z - (c₀ : ℂ)) * f₀ z * ((r : ℂ) ^ 2 / ((r : ℂ) ^ 2 - (u : ℂ) * (z - (c₀ : ℂ))) ^ 2)
  have hk_den_ne : ∀ z ∈ ball (c₀ : ℂ) (3 * r / 2),
      ((r : ℂ) ^ 2 - (u : ℂ) * (z - (c₀ : ℂ))) ^ 2 ≠ 0 := by
    intro z hz
    apply pow_ne_zero 2
    intro h0
    have heq : (u : ℂ) * (z - (c₀ : ℂ)) = (r : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr] at hnorm
    have hzd : ‖z - (c₀ : ℂ)‖ < 3 * r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    nlinarith [norm_nonneg (z - (c₀ : ℂ)), abs_nonneg u]
  have hk_diff : DifferentiableOn ℂ k (ball (c₀ : ℂ) (3 * r / 2)) := by
    have h1 : DifferentiableOn ℂ (fun z => z - (c₀ : ℂ)) (ball (c₀ : ℂ) (3 * r / 2)) :=
      differentiableOn_id.sub (differentiableOn_const _)
    have h2 : DifferentiableOn ℂ f₀ (ball (c₀ : ℂ) (3 * r / 2)) :=
      hf₀_diff.mono (ball_ofReal_subset_strip h3ra.le c₀)
    have h3 : DifferentiableOn ℂ (fun z => ((r : ℂ) ^ 2 - (u : ℂ) * (z - (c₀ : ℂ))) ^ 2)
        (ball (c₀ : ℂ) (3 * r / 2)) :=
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul h1)).pow 2
    exact (h1.mul h2).mul ((differentiableOn_const _).div h3 hk_den_ne)
  have hcl_sub : closedBall (c₀ : ℂ) r ⊆ ball (c₀ : ℂ) (3 * r / 2) :=
    closedBall_subset_ball (by linarith)
  have hcauchy2 := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty (mem_ball_self hr)
    (hk_diff.mono hcl_sub).continuousOn
    (fun z hz => hk_diff.differentiableAt (isOpen_ball.mem_nhds (hcl_sub (ball_subset_closedBall hz.1))))
  have hk0 : k (c₀ : ℂ) = 0 := by simp [k]
  rw [hk0] at hcauchy2
  have hI2 : (0 : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f₀ ((c₀ : ℂ) + w θ) * starRingEnd ℂ (K θ) := by
    rw [← hcauchy2, circleIntegral, ← intervalIntegral.integral_smul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    rw [hcm θ, hdcm θ]
    simp only [add_sub_cancel_left, smul_eq_mul]
    have hkc : w θ * (r : ℂ) ^ 2 / ((r : ℂ) ^ 2 - (u : ℂ) * w θ) ^ 2 = starRingEnd ℂ (K θ) :=
      kernel_conj_eq hr hu θ
    rw [← hkc]
    dsimp [k]
    simp only [add_sub_cancel_left]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hden : ((r : ℂ) ^ 2 - (u : ℂ) * w θ) ^ 2 ≠ 0 := by
      have h := hk_den_ne ((c₀ : ℂ) + w θ) (hcl_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (w_norm hr θ).le))
      simpa only [add_sub_cancel_left] using h
    field_simp [Complex.I_ne_zero, hpi, hw_ne θ, hden]
  -- Continuity for integrability
  have hf₀_cont : Continuous (fun θ => f₀ ((c₀ : ℂ) + w θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hfc : ContinuousAt f₀ ((c₀ : ℂ) + w θ) :=
      hf₀_diff.continuousOn.continuousAt ((isOpen_strip a).mem_nhds (hmem_circle θ))
    have h1 : ContinuousAt (fun t : ℝ => (c₀ : ℂ) + w t) θ :=
      continuousAt_const.add hw_cont.continuousAt
    have hfc' : Tendsto f₀ (𝓝 ((c₀ : ℂ) + w θ)) (𝓝 (f₀ ((c₀ : ℂ) + w θ))) := hfc
    have h1' : Tendsto (fun t : ℝ => (c₀ : ℂ) + w t) (𝓝 θ) (𝓝 ((c₀ : ℂ) + w θ)) := h1
    exact hfc'.comp h1'
  have hK_cont : Continuous K :=
    hw_cont.div ((hw_cont.sub continuous_const).pow 2) (fun θ => pow_ne_zero 2 (hwu_ne θ))
  have hA_int : IntervalIntegrable (fun θ => f₀ ((c₀ : ℂ) + w θ) * K θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf₀_cont.mul hK_cont).intervalIntegrable 0 (2 * Real.pi)
  have hB_int : IntervalIntegrable (fun θ => f₀ ((c₀ : ℂ) + w θ) * starRingEnd ℂ (K θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf₀_cont.mul (Complex.conjCLE.continuous.comp hK_cont)).intervalIntegrable 0 (2 * Real.pi)
  -- Subtract the two integrals
  have hsub_int : deriv f (x : ℂ) =
      (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I) := by
    have h1 : deriv f (x : ℂ) = deriv f (x : ℂ) - 0 := (sub_zero _).symm
    rw [h1, hI1, hI2, ← mul_sub, ← intervalIntegral.integral_sub hA_int hB_int]
    have hcongr : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (f₀ ((c₀ : ℂ) + w θ) * K θ - f₀ ((c₀ : ℂ) + w θ) * starRingEnd ℂ (K θ)) =
      2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hsc : K θ - starRingEnd ℂ (K θ) = 2 * ((K θ).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp <;> ring
      calc f₀ ((c₀ : ℂ) + w θ) * K θ - f₀ ((c₀ : ℂ) + w θ) * starRingEnd ℂ (K θ)
          = f₀ ((c₀ : ℂ) + w θ) * (K θ - starRingEnd ℂ (K θ)) := by ring
        _ = f₀ ((c₀ : ℂ) + w θ) * (2 * ((K θ).im : ℂ) * Complex.I) := by rw [hsc]
        _ = 2 * (f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I)) := by ring
    rw [hcongr, ← mul_assoc]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  -- Take real parts
  have hC_int : IntervalIntegrable
      (fun θ => f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf₀_cont.mul ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hK_cont)).mul
      continuous_const)).intervalIntegrable 0 (2 * Real.pi)
  have hre := congrArg Complex.re hsub_int
  rw [show ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I)).re =
    Real.pi⁻¹ * (Complex.reCLM (∫ θ in (0 : ℝ)..2 * Real.pi,
      f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I))) from by
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; rfl] at hre
  rw [← Complex.reCLM.intervalIntegral_comp_comm hC_int] at hre
  rw [show (deriv (deriv F) x).re = (deriv f (x : ℂ)).re from rfl, hre]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  change (f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I)).re = _
  have hfx_im : (f (x : ℂ)).im = 0 := deriv_im_ofReal ha hF hreal x
  have h1 : (f₀ ((c₀ : ℂ) + w θ) * (((K θ).im : ℂ) * Complex.I)).re =
      (f ((c₀ : ℂ) + w θ)).im * (-(K θ).im) := by
    simp only [f₀, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hfx_im, mul_zero, mul_one,
      zero_mul, add_zero, sub_zero]
    ring
  rw [h1]
  dsimp only [K, w]
  rw [neg_im_kernel_eq hr hu θ]

private lemma second_deriv_local_harnack {a K : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (hreal : ∀ x : ℝ, (F x).im = 0) (hnonneg : ∀ x : ℝ, 0 ≤ (F x).re)
    (hK : ∀ x : ℝ, (F x).re ≤ K * (1 + |x|))
    (hmax : ∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re)
    {c₀ x : ℝ} (hx : |x - c₀| ≤ (a / 4) / 2) :
    0 ≤ (deriv (deriv F) x).re ∧
      (deriv (deriv F) x).re ≤ 16 * (deriv (deriv F) c₀).re := by
  let r : ℝ := a / 4
  let u : ℝ := x - c₀
  have hr : 0 < r := by dsimp [r]; linarith
  have hra : r < a := by dsimp [r]; linarith
  have hr2 : r < a / 2 := by dsimp [r]; linarith
  have hu : |u| ≤ r / 2 := hx
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let p : ℝ → ℝ := fun θ => (deriv F ((c₀ : ℂ) + w θ)).im * Real.sin θ
  have hp_nonneg : ∀ θ : ℝ, 0 ≤ p θ := fun θ =>
    deriv_im_mul_sin_nonneg ha hr hr2 hF hreal hnonneg hK hmax c₀ θ
  have hform_x := second_deriv_integral_formula ha hF hreal hx
  have hc0_le : |c₀ - c₀| ≤ (a / 4) / 2 := by simp; linarith
  have hform_c := second_deriv_integral_formula ha hF hreal hc0_le
  have hpi_nonneg : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hIu_nonneg : ∀ θ : ℝ, 0 ≤ (deriv F ((c₀ : ℂ) + w θ)).im *
      (r * (r ^ 2 - u ^ 2) * Real.sin θ / ‖w θ - (u : ℂ)‖ ^ 4) := by
    intro θ
    have heq : (deriv F ((c₀ : ℂ) + w θ)).im *
        (r * (r ^ 2 - u ^ 2) * Real.sin θ / ‖w θ - (u : ℂ)‖ ^ 4) =
      p θ * (r * (r ^ 2 - u ^ 2) / ‖w θ - (u : ℂ)‖ ^ 4) := by
      dsimp [p]; ring
    rw [heq]
    have hru : 0 ≤ r ^ 2 - u ^ 2 := by
      have hu2 : u ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      nlinarith
    exact mul_nonneg (hp_nonneg θ) (div_nonneg (mul_nonneg hr.le hru) (pow_nonneg (norm_nonneg _) 4))
  constructor
  · rw [hform_x]
    exact mul_nonneg hpi_nonneg (intervalIntegral.integral_nonneg h2pi (fun θ _ => hIu_nonneg θ))
  · rw [hform_x, hform_c]
    have hmono : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (deriv F ((c₀ : ℂ) + w θ)).im *
          (r * (r ^ 2 - u ^ 2) * Real.sin θ / ‖w θ - (u : ℂ)‖ ^ 4) ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        16 * ((deriv F ((c₀ : ℂ) + w θ)).im *
          (r * (r ^ 2 - (c₀ - c₀) ^ 2) * Real.sin θ / ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ ^ 4)) := by
      have hw_cont : Continuous w :=
        continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))
      have hf_cont : Continuous (fun θ => (deriv F ((c₀ : ℂ) + w θ)).im) := by
        refine Complex.continuous_im.comp ?_
        rw [continuous_iff_continuousAt]
        intro θ
        have hmem : (c₀ : ℂ) + w θ ∈ strip a := by
          apply closedBall_ofReal_subset_strip hra c₀
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact (w_norm hr θ).le
        have hfc : ContinuousAt (deriv F) ((c₀ : ℂ) + w θ) :=
          (hF.deriv (isOpen_strip a)).continuousOn.continuousAt ((isOpen_strip a).mem_nhds hmem)
        have h1 : ContinuousAt (fun t : ℝ => (c₀ : ℂ) + w t) θ :=
          continuousAt_const.add hw_cont.continuousAt
        have hfc' : Tendsto (deriv F) (𝓝 ((c₀ : ℂ) + w θ)) (𝓝 (deriv F ((c₀ : ℂ) + w θ))) := hfc
        have h1' : Tendsto (fun t : ℝ => (c₀ : ℂ) + w t) (𝓝 θ) (𝓝 ((c₀ : ℂ) + w θ)) := h1
        exact hfc'.comp h1'
      have hwu_pos : ∀ θ : ℝ, r / 2 ≤ ‖w θ - (u : ℂ)‖ := by
        intro θ
        have h1 : ‖w θ‖ - ‖(u : ℂ)‖ ≤ ‖w θ - (u : ℂ)‖ := norm_sub_norm_le _ _
        rw [w_norm hr θ, Complex.norm_real, Real.norm_eq_abs] at h1
        linarith
      have hwu_ne : ∀ θ : ℝ, ‖w θ - (u : ℂ)‖ ^ 4 ≠ 0 := fun θ =>
        pow_ne_zero 4 (by linarith [hwu_pos θ])
      have hw0_ne : ∀ θ : ℝ, ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ ^ 4 ≠ 0 := fun θ => by
        rw [sub_self, Complex.ofReal_zero, sub_zero, w_norm hr θ]
        exact pow_ne_zero 4 hr.ne'
      have hint1 : IntervalIntegrable (fun θ => (deriv F ((c₀ : ℂ) + w θ)).im *
          (r * (r ^ 2 - u ^ 2) * Real.sin θ / ‖w θ - (u : ℂ)‖ ^ 4))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (hf_cont.mul ((continuous_const.mul Real.continuous_sin).div
          (((hw_cont.sub continuous_const).norm).pow 4) hwu_ne)).intervalIntegrable 0 (2 * Real.pi)
      have hint2 : IntervalIntegrable (fun θ => 16 * ((deriv F ((c₀ : ℂ) + w θ)).im *
          (r * (r ^ 2 - (c₀ - c₀) ^ 2) * Real.sin θ / ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ ^ 4)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul (hf_cont.mul ((continuous_const.mul Real.continuous_sin).div
          (((hw_cont.sub continuous_const).norm).pow 4) hw0_ne))).intervalIntegrable 0 (2 * Real.pi)
      refine intervalIntegral.integral_mono_on h2pi hint1 hint2 (fun θ _ => ?_)
      have hden0 : ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ = r := by
        rw [sub_self, Complex.ofReal_zero, sub_zero]
        exact w_norm hr θ
      have hden_ge : (r / 2) ^ 4 ≤ ‖w θ - (u : ℂ)‖ ^ 4 :=
        pow_le_pow_left₀ (by positivity) (hwu_pos θ) 4
      have hr4_pos : 0 < (r / 2) ^ 4 := by positivity
      have hden_pos : 0 < ‖w θ - (u : ℂ)‖ ^ 4 := lt_of_lt_of_le hr4_pos hden_ge
      have hfrac_le : r * (r ^ 2 - u ^ 2) / ‖w θ - (u : ℂ)‖ ^ 4 ≤ 16 * (r * r ^ 2 / r ^ 4) := by
        have hnum_le : r * (r ^ 2 - u ^ 2) ≤ r * r ^ 2 := by nlinarith [sq_nonneg u]
        calc r * (r ^ 2 - u ^ 2) / ‖w θ - (u : ℂ)‖ ^ 4
            ≤ r * r ^ 2 / ‖w θ - (u : ℂ)‖ ^ 4 := div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ ≤ r * r ^ 2 / (r / 2) ^ 4 := div_le_div_of_nonneg_left (by positivity) hr4_pos hden_ge
          _ = 16 * (r * r ^ 2 / r ^ 4) := by field_simp [hr.ne']; ring
      have hlhs : (deriv F ((c₀ : ℂ) + w θ)).im *
          (r * (r ^ 2 - u ^ 2) * Real.sin θ / ‖w θ - (u : ℂ)‖ ^ 4) =
        p θ * (r * (r ^ 2 - u ^ 2) / ‖w θ - (u : ℂ)‖ ^ 4) := by dsimp [p]; ring
      have hrhs : 16 * ((deriv F ((c₀ : ℂ) + w θ)).im *
          (r * (r ^ 2 - (c₀ - c₀) ^ 2) * Real.sin θ / ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ ^ 4)) =
        p θ * (16 * (r * r ^ 2 / r ^ 4)) := by
        rw [hden0]; simp only [sub_self, sq, mul_zero, sub_zero]; dsimp [p]; ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hfrac_le (hp_nonneg θ)
    rw [intervalIntegral.integral_const_mul] at hmono
    calc Real.pi⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (deriv F ((c₀ : ℂ) + w θ)).im *
            (r * (r ^ 2 - u ^ 2) * Real.sin θ / ‖w θ - (u : ℂ)‖ ^ 4)
        ≤ Real.pi⁻¹ * (16 * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (deriv F ((c₀ : ℂ) + w θ)).im *
            (r * (r ^ 2 - (c₀ - c₀) ^ 2) * Real.sin θ / ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hmono hpi_nonneg
      _ = 16 * (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (deriv F ((c₀ : ℂ) + w θ)).im *
            (r * (r ^ 2 - (c₀ - c₀) ^ 2) * Real.sin θ / ‖w θ - ((c₀ - c₀ : ℝ) : ℂ)‖ ^ 4)) := by
          ring

/-! ### Step 5: Chaining the local Harnack bound -/

private lemma second_deriv_chain_nat {a K : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip a))
    (hreal : ∀ x : ℝ, (F x).im = 0) (hnonneg : ∀ x : ℝ, 0 ≤ (F x).re)
    (hK : ∀ x : ℝ, (F x).re ≤ K * (1 + |x|))
    (hmax : ∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re)
    (n : ℕ) :
    ∀ x : ℝ, |x| ≤ (n : ℝ) * ((a / 4) / 2) →
      (deriv (deriv F) x).re ≤ (16 : ℝ) ^ n * (deriv (deriv F) 0).re := by
  let s : ℝ := (a / 4) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have h0_nonneg : 0 ≤ (deriv (deriv F) 0).re := by
    simpa using (second_deriv_local_harnack ha hF hreal hnonneg hK hmax (c₀ := 0) (x := 0)
      (by simp; linarith)).1
  change ∀ x : ℝ, |x| ≤ (n : ℝ) * s →
    (deriv (deriv F) x).re ≤ (16 : ℝ) ^ n * (deriv (deriv F) 0).re
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := abs_nonpos_iff.mp (by simpa using hx)
    subst hx0
    simp
  | succ n ih =>
    intro x hx
    by_cases hle : |x| ≤ (n : ℝ) * s
    · have h1 := ih x hle
      have hpow : (16 : ℝ) ^ n ≤ (16 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) n]
      nlinarith
    · push_neg at hle
      let c₀ : ℝ := if 0 ≤ x then (n : ℝ) * s else -((n : ℝ) * s)
      have hc₀_abs : |c₀| ≤ (n : ℝ) * s := by
        dsimp [c₀]
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_neg, abs_of_nonneg (by positivity)]
      have hstep : |x - c₀| ≤ s := by
        dsimp [c₀]
        split_ifs with hx0
        · rw [abs_of_nonneg hx0] at hle hx
          push_cast at hx
          rw [abs_of_nonneg (by linarith)]
          linarith
        · push_neg at hx0
          rw [abs_of_neg hx0] at hle hx
          push_cast at hx
          rw [sub_neg_eq_add, abs_of_nonpos (by linarith)]
          linarith
      have hloc := (second_deriv_local_harnack ha hF hreal hnonneg hK hmax hstep).2
      have hih := ih c₀ hc₀_abs
      calc (deriv (deriv F) x).re
          ≤ 16 * (deriv (deriv F) c₀).re := hloc
        _ ≤ 16 * ((16 : ℝ) ^ n * (deriv (deriv F) 0).re) := by linarith
        _ = (16 : ℝ) ^ (n + 1) * (deriv (deriv F) 0).re := by rw [pow_succ']; ring

/-- **The curvature on the real axis.** -/
theorem strip_curvature {a : ℝ} (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ ∀ F : ℂ → ℂ,
    DifferentiableOn ℂ F (strip a) → (∀ x : ℝ, (F x).im = 0) → (∀ x : ℝ, 0 ≤ (F x).re) →
    (∃ K : ℝ, ∀ x : ℝ, (F x).re ≤ K * (1 + |x|)) →
    (∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re) →
      ∀ x : ℝ, 0 ≤ (deriv (deriv F) x).re ∧
        (deriv (deriv F) x).re ≤ Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re := by
  let s : ℝ := (a / 4) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
  let c : ℝ := (s⁻¹ + 1) * Real.log 16
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro F hF hreal hnonneg ⟨K, hK⟩ hmax x
  have hpos_x : 0 ≤ (deriv (deriv F) x).re :=
    (second_deriv_local_harnack ha hF hreal hnonneg hK hmax (c₀ := x) (x := x)
      (by simp; linarith)).1
  have hpos_0 : 0 ≤ (deriv (deriv F) 0).re := by
    simpa using (second_deriv_local_harnack ha hF hreal hnonneg hK hmax (c₀ := 0) (x := 0)
      (by simp; linarith)).1
  refine ⟨hpos_x, ?_⟩
  let n : ℕ := ⌈|x| / s⌉₊
  have hn_ge : |x| ≤ (n : ℝ) * s := by
    have h1 : |x| / s ≤ (n : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hs).mp h1
  have hn_lt : (n : ℝ) < |x| / s + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (abs_nonneg x) hs.le)
  have hchain := second_deriv_chain_nat ha hF hreal hnonneg hK hmax n x hn_ge
  have hexp_eq : (16 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 16) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hle_exp : (n : ℝ) * Real.log 16 ≤ c * (1 + |x|) := by
    have h1 : (n : ℝ) ≤ (s⁻¹ + 1) * (1 + |x|) := by
      have hdiv : |x| / s = s⁻¹ * |x| := by rw [div_eq_mul_inv, mul_comm]
      have h2 : s⁻¹ * |x| + 1 ≤ (s⁻¹ + 1) * (1 + |x|) := by
        nlinarith [inv_pos.mpr hs, abs_nonneg x]
      linarith
    calc (n : ℝ) * Real.log 16
        ≤ (s⁻¹ + 1) * (1 + |x|) * Real.log 16 := mul_le_mul_of_nonneg_right h1 hlog.le
      _ = c * (1 + |x|) := by dsimp [c]; ring
  have hpow_le : (16 : ℝ) ^ n ≤ Real.exp (c * (1 + |x|)) := by
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr hle_exp
  calc (deriv (deriv F) x).re
      ≤ (16 : ℝ) ^ n * (deriv (deriv F) 0).re := hchain
    _ ≤ Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re :=
        mul_le_mul_of_nonneg_right hpow_le hpos_0

/-! ### Growth from a minimum at zero -/

private lemma quad_bound_of_second_deriv_le_nonneg {φ φ' φ'' : ℝ → ℝ} {M x : ℝ}
    (hx : 0 ≤ x) (h0 : φ 0 = 0) (h0' : φ' 0 = 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) x, φ'' t ≤ M) :
    φ x ≤ M * x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => M * t ^ 2 / 2 - φ t
  let g' : ℝ → ℝ := fun t => M * t - φ' t
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => M * s ^ 2 / 2) (M * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hm := (hsq.const_mul M).div_const 2
      convert hm using 1
      ring
    exact h1.sub (hφ t)
  have hg' : ∀ t, HasDerivAt g' (M - φ'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => M * s) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    exact h1.sub (hφ' t)
  have hg'_mono : MonotoneOn g' (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ => (hg' t).continuousAt.continuousWithinAt)
      (fun t _ => (hg' t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hg' t).deriv]
    have ht' : t ∈ Icc (0 : ℝ) x := interior_subset ht
    linarith [hbound t ht']
  have hg'_nonneg : ∀ t ∈ Icc (0 : ℝ) x, 0 ≤ g' t := by
    intro t ht
    have h := hg'_mono (left_mem_Icc.mpr hx) ht ht.1
    simp only [g', mul_zero, h0', sub_self] at h
    exact h
  have hg_mono : MonotoneOn g (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hg t).deriv]
    exact hg'_nonneg t (interior_subset ht)
  have hgx : g 0 ≤ g x := hg_mono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hg0 : g 0 = 0 := by simp [g, h0]
  rw [hg0] at hgx
  dsimp [g] at hgx
  linarith

private lemma quad_bound_of_second_deriv_le {φ φ' φ'' : ℝ → ℝ} {M x : ℝ}
    (h0 : φ 0 = 0) (h0' : φ' 0 = 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hbound : ∀ t, |t| ≤ |x| → φ'' t ≤ M) :
    φ x ≤ M * x ^ 2 / 2 := by
  by_cases hx : 0 ≤ x
  · refine quad_bound_of_second_deriv_le_nonneg hx h0 h0' hφ hφ' (fun t ht => hbound t ?_)
    rw [abs_of_nonneg ht.1, abs_of_nonneg hx]
    exact ht.2
  · push_neg at hx
    have hnx : 0 ≤ -x := by linarith
    have hψ : ∀ t, HasDerivAt (fun s => φ (-s)) (-φ' (-t)) t := by
      intro t
      simpa [Function.comp_def] using (hφ (-t)).comp t (hasDerivAt_neg t)
    have hψ' : ∀ t, HasDerivAt (fun s => -φ' (-s)) (φ'' (-t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => φ' (-s)) (-φ'' (-t)) t := by
        simpa [Function.comp_def] using (hφ' (-t)).comp t (hasDerivAt_neg t)
      simpa [neg_mul, one_mul, neg_neg] using h1.const_mul (-1 : ℝ)
    have hres := quad_bound_of_second_deriv_le_nonneg hnx (by simpa using h0) (by simpa using h0')
      hψ hψ' (fun t ht => hbound (-t) (by
        rw [abs_neg, abs_of_nonneg ht.1, abs_of_neg hx]
        exact ht.2))
    simpa [neg_sq] using hres

/-- **The growth from a minimum at zero.** -/
theorem strip_growth {a : ℝ} (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ ∀ F : ℂ → ℂ,
    DifferentiableOn ℂ F (strip a) → (∀ x : ℝ, (F x).im = 0) → (∀ x : ℝ, 0 ≤ (F x).re) →
    (∃ K : ℝ, ∀ x : ℝ, (F x).re ≤ K * (1 + |x|)) →
    (∀ x y : ℝ, |y| < a → (F (x + y * Complex.I)).re ≤ (F x).re) → F 0 = 0 →
      ∀ x : ℝ, (F x).re ≤ x ^ 2 * Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re := by
  obtain ⟨c, hc, hcurv⟩ := strip_curvature ha
  refine ⟨c, hc, ?_⟩
  intro F hF hreal hnonneg hK hmax hF0 x
  have hcurvF := hcurv F hF hreal hnonneg hK hmax
  let φ : ℝ → ℝ := fun t => (F t).re
  let φ' : ℝ → ℝ := fun t => (deriv F t).re
  let φ'' : ℝ → ℝ := fun t => (deriv (deriv F) t).re
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hFt : HasDerivAt F (deriv F t) (t : ℂ) :=
      (hF.differentiableAt ((isOpen_strip a).mem_nhds (ofReal_mem_strip ha t))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hFt.comp_ofReal
  have hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hF't : HasDerivAt (deriv F) (deriv (deriv F) t) (t : ℂ) :=
      ((hF.deriv (isOpen_strip a)).differentiableAt
        ((isOpen_strip a).mem_nhds (ofReal_mem_strip ha t))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hF't.comp_ofReal
  have h0 : φ 0 = 0 := by simp [φ, hF0]
  have hmin : IsLocalMin φ 0 :=
    Eventually.of_forall (fun t => by rw [h0]; exact hnonneg t)
  have h0' : φ' 0 = 0 := hmin.hasDerivAt_eq_zero (hφ 0)
  have h0_curv_nonneg : 0 ≤ (deriv (deriv F) 0).re := by
    simpa using (hcurvF 0).1
  let M : ℝ := Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re
  have hM_nonneg : 0 ≤ M := mul_nonneg (Real.exp_pos _).le h0_curv_nonneg
  have hbound : ∀ t : ℝ, |t| ≤ |x| → φ'' t ≤ M := by
    intro t ht
    calc φ'' t ≤ Real.exp (c * (1 + |t|)) * (deriv (deriv F) 0).re := (hcurvF t).2
      _ ≤ Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re := by
          apply mul_le_mul_of_nonneg_right _ h0_curv_nonneg
          exact Real.exp_le_exp.mpr (by nlinarith)
  have hq := quad_bound_of_second_deriv_le h0 h0' hφ hφ' hbound
  have hMx2 : 0 ≤ M * x ^ 2 := mul_nonneg hM_nonneg (sq_nonneg x)
  have hhalf : M * x ^ 2 / 2 ≤ M * x ^ 2 := by linarith
  have hfinal : φ x ≤ M * x ^ 2 := le_trans hq hhalf
  calc (F x).re = φ x := rfl
    _ ≤ M * x ^ 2 := hfinal
    _ = x ^ 2 * Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re := by dsimp [M]; ring

end HeisenbergDyson.Strip
