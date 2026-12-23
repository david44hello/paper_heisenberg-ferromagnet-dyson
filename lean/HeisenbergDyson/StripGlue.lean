-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Bounded functions on a strip

A continuous function that is holomorphic off a horizontal line is holomorphic. A bounded holomorphic
function on a strip with equal values on both edges is constant. A bound for the slope at the lower
edge from the bounds on both edges.
-/

noncomputable section
open Complex Set Filter Metric
open scoped Topology

namespace HeisenbergDyson.Strip

private lemma exists_convex_comb_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * b := by
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rcases hx with ⟨h1, h2⟩
    simp only [min_self, max_self] at h1 h2
    linarith
  · refine ⟨(x - a) / (b - a), ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hab with h | h
      · have h1 : a ≤ x := by simpa [min_eq_left h.le] using hx.1
        exact div_nonneg (by linarith) (by linarith)
      · have h2 : x ≤ a := by simpa [max_eq_left h.le] using hx.2
        have heq : (x - a) / (b - a) = (a - x) / (a - b) := by
          have : b - a ≠ 0 := by linarith
          have : a - b ≠ 0 := by linarith
          field_simp; ring
        rw [heq]
        exact div_nonneg (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne hab with h | h
      · have h2 : x ≤ b := by simpa [max_eq_right h.le] using hx.2
        rw [div_le_one (by linarith)]
        linarith
      · have h1 : b ≤ x := by simpa [min_eq_right h.le] using hx.1
        have heq : (x - a) / (b - a) = (a - x) / (a - b) := by
          have : b - a ≠ 0 := by linarith
          have : a - b ≠ 0 := by linarith
          field_simp; ring
        rw [heq, div_le_one (by linarith)]
        linarith
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      field_simp
      ring

private lemma abs_sub_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) : |x - a| ≤ |b - a| := by
  rcases hx with ⟨h1, h2⟩
  rcases le_total a b with h | h
  · simp only [min_eq_left h, max_eq_right h] at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp only [min_eq_right h, max_eq_left h] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma mem_ball_of_corners {c : ℂ} {r a b u v x t : ℝ}
    (h1 : (a : ℂ) + (u : ℂ) * Complex.I ∈ ball c r)
    (h2 : (a : ℂ) + (v : ℂ) * Complex.I ∈ ball c r)
    (h3 : (b : ℂ) + (u : ℂ) * Complex.I ∈ ball c r)
    (h4 : (b : ℂ) + (v : ℂ) * Complex.I ∈ ball c r)
    (hx : x ∈ uIcc a b) (ht : t ∈ uIcc u v) :
    (x : ℂ) + (t : ℂ) * Complex.I ∈ ball c r := by
  obtain ⟨s, hs0, hs1, hxs⟩ := exists_convex_comb_of_mem_uIcc hx
  obtain ⟨q, hq0, hq1, htq⟩ := exists_convex_comb_of_mem_uIcc ht
  have hconv := convex_ball c r
  have ha : (a : ℂ) + (t : ℂ) * Complex.I ∈ ball c r := by
    have hmem := hconv h1 h2 (sub_nonneg.mpr hq1) hq0 (sub_add_cancel 1 q)
    convert hmem using 1
    simp only [Complex.real_smul, htq]; push_cast; ring
  have hb : (b : ℂ) + (t : ℂ) * Complex.I ∈ ball c r := by
    have hmem := hconv h3 h4 (sub_nonneg.mpr hq1) hq0 (sub_add_cancel 1 q)
    convert hmem using 1
    simp only [Complex.real_smul, htq]; push_cast; ring
  have hmem := hconv ha hb (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  convert hmem using 1
  simp only [Complex.real_smul, hxs]; push_cast; ring

private lemma rect_subset_ball_of_corners {c : ℂ} {r a b u v : ℝ}
    (h1 : (a : ℂ) + (u : ℂ) * Complex.I ∈ ball c r)
    (h2 : (a : ℂ) + (v : ℂ) * Complex.I ∈ ball c r)
    (h3 : (b : ℂ) + (u : ℂ) * Complex.I ∈ ball c r)
    (h4 : (b : ℂ) + (v : ℂ) * Complex.I ∈ ball c r) :
    Complex.reProdIm (uIcc a b) (uIcc u v) ⊆ ball c r := by
  intro p hp
  rw [← Complex.re_add_im p]
  exact mem_ball_of_corners h1 h2 h3 h4 hp.1 hp.2

private lemma boundary_rect_integral_eq_zero_of_not_mem_uIoo {f : ℂ → ℂ} {c : ℂ} {r y : ℝ}
    (hc : ContinuousOn f (ball c r))
    (hd : DifferentiableOn ℂ f (ball c r \ {z | z.im = y}))
    (z w : ℂ) (hrect : Complex.reProdIm (uIcc z.re w.re) (uIcc z.im w.im) ⊆ ball c r)
    (hy : y ∉ Ioo (min z.im w.im) (max z.im w.im)) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
      Complex.I • (∫ t : ℝ in z.im..w.im, f (w.re + t * Complex.I)) -
      Complex.I • (∫ t : ℝ in z.im..w.im, f (z.re + t * Complex.I)) = 0 := by
  apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
  · exact hc.mono hrect
  · refine hd.mono fun p hp => ?_
    exact ⟨hrect ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩,
      fun him => hy (him ▸ hp.2)⟩

private lemma boundary_rect_integral_eq_zero_off_line {f : ℂ → ℂ} {c : ℂ} {r y : ℝ}
    (hc : ContinuousOn f (ball c r))
    (hd : DifferentiableOn ℂ f (ball c r \ {z | z.im = y}))
    (z w : ℂ) (hrect : Complex.reProdIm (uIcc z.re w.re) (uIcc z.im w.im) ⊆ ball c r) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
      Complex.I • (∫ t : ℝ in z.im..w.im, f (w.re + t * Complex.I)) -
      Complex.I • (∫ t : ℝ in z.im..w.im, f (z.re + t * Complex.I)) = 0 := by
  by_cases hy : y ∈ Ioo (min z.im w.im) (max z.im w.im)
  · let w₁ : ℂ := (w.re : ℂ) + (y : ℂ) * Complex.I
    let z₁ : ℂ := (z.re : ℂ) + (y : ℂ) * Complex.I
    have hw₁_re : w₁.re = w.re := by simp [w₁]
    have hw₁_im : w₁.im = y := by simp [w₁]
    have hz₁_re : z₁.re = z.re := by simp [z₁]
    have hz₁_im : z₁.im = y := by simp [z₁]
    have hy_mem : y ∈ uIcc z.im w.im := Ioo_subset_Icc_self hy
    have hsub1 : uIcc z.im y ⊆ uIcc z.im w.im := uIcc_subset_uIcc left_mem_uIcc hy_mem
    have hsub2 : uIcc y w.im ⊆ uIcc z.im w.im := uIcc_subset_uIcc hy_mem right_mem_uIcc
    have hrect1 : Complex.reProdIm (uIcc z.re w₁.re) (uIcc z.im w₁.im) ⊆ ball c r := by
      rw [hw₁_re, hw₁_im]
      exact fun p hp => hrect ⟨hp.1, hsub1 hp.2⟩
    have hrect2 : Complex.reProdIm (uIcc z₁.re w.re) (uIcc z₁.im w.im) ⊆ ball c r := by
      rw [hz₁_re, hz₁_im]
      exact fun p hp => hrect ⟨hp.1, hsub2 hp.2⟩
    have hnot1 : y ∉ Ioo (min z.im w₁.im) (max z.im w₁.im) := by
      rw [hw₁_im]; rintro ⟨h1, h2⟩
      rcases le_total z.im y with h | h
      · rw [max_eq_right h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_right h] at h1; exact lt_irrefl _ h1
    have hnot2 : y ∉ Ioo (min z₁.im w.im) (max z₁.im w.im) := by
      rw [hz₁_im]; rintro ⟨h1, h2⟩
      rcases le_total y w.im with h | h
      · rw [min_eq_left h] at h1; exact lt_irrefl _ h1
      · rw [max_eq_left h] at h2; exact lt_irrefl _ h2
    have h1 := boundary_rect_integral_eq_zero_of_not_mem_uIoo hc hd z w₁ hrect1 hnot1
    have h2 := boundary_rect_integral_eq_zero_of_not_mem_uIoo hc hd z₁ w hrect2 hnot2
    rw [hw₁_re, hw₁_im] at h1
    rw [hz₁_re, hz₁_im] at h2
    have hint_w1 : IntervalIntegrable (fun t : ℝ => f (w.re + t * Complex.I))
        MeasureTheory.volume z.im y :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => hrect ⟨by simpa using right_mem_uIcc, by simpa using hsub1 ht⟩).intervalIntegrable
    have hint_w2 : IntervalIntegrable (fun t : ℝ => f (w.re + t * Complex.I))
        MeasureTheory.volume y w.im :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => hrect ⟨by simpa using right_mem_uIcc, by simpa using hsub2 ht⟩).intervalIntegrable
    have hint_z1 : IntervalIntegrable (fun t : ℝ => f (z.re + t * Complex.I))
        MeasureTheory.volume z.im y :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => hrect ⟨by simpa using left_mem_uIcc, by simpa using hsub1 ht⟩).intervalIntegrable
    have hint_z2 : IntervalIntegrable (fun t : ℝ => f (z.re + t * Complex.I))
        MeasureTheory.volume y w.im :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => hrect ⟨by simpa using left_mem_uIcc, by simpa using hsub2 ht⟩).intervalIntegrable
    have hVw := intervalIntegral.integral_add_adjacent_intervals hint_w1 hint_w2
    have hVz := intervalIntegral.integral_add_adjacent_intervals hint_z1 hint_z2
    simp only [smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2 - Complex.I * hVw + Complex.I * hVz
  · exact boundary_rect_integral_eq_zero_of_not_mem_uIoo hc hd z w hrect hy

private lemma continuousOn_of_im_split {g g₁ g₂ : ℂ → ℂ} {U : Set ℂ} {y : ℝ}
    (h₁ : ContinuousOn g₁ (U ∩ {z | y ≤ z.im}))
    (h₂ : ContinuousOn g₂ (U ∩ {z | z.im ≤ y}))
    (heq₁ : EqOn g g₁ (U ∩ {z | y ≤ z.im}))
    (heq₂ : EqOn g g₂ (U ∩ {z | z.im ≤ y})) :
    ContinuousOn g U := by
  intro x hx
  set S₁ : Set ℂ := U ∩ {z | y ≤ z.im}
  set S₂ : Set ℂ := U ∩ {z | z.im ≤ y}
  have hU_eq : U = S₁ ∪ S₂ := by
    ext z; simp only [S₁, S₂, mem_union, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun hz => (le_total y z.im).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩),
      fun h => h.elim And.left And.left⟩
  rw [hU_eq, ContinuousWithinAt, nhdsWithin_union]
  refine Filter.Tendsto.sup ?_ ?_
  · by_cases hx1 : y ≤ x.im
    · exact (h₁ x ⟨hx, hx1⟩).congr heq₁ (heq₁ ⟨hx, hx1⟩)
    · have hopen : IsOpen {z : ℂ | z.im < y} := isOpen_lt Complex.continuous_im continuous_const
      have hmem : {z : ℂ | z.im < y} ∈ 𝓝 x := hopen.mem_nhds (lt_of_not_ge hx1)
      have hempty : (∅ : Set ℂ) ∈ 𝓝[S₁] x := by
        have hdisj : S₁ ∩ {z : ℂ | z.im < y} = ∅ := by
          ext z; simp only [S₁, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h1⟩, h2⟩; linarith
        rw [← hdisj]
        exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hmem)
      rw [Filter.empty_mem_iff_bot.mp hempty]
      exact tendsto_bot
  · by_cases hx2 : x.im ≤ y
    · exact (h₂ x ⟨hx, hx2⟩).congr heq₂ (heq₂ ⟨hx, hx2⟩)
    · have hopen : IsOpen {z : ℂ | y < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hmem : {z : ℂ | y < z.im} ∈ 𝓝 x := hopen.mem_nhds (lt_of_not_ge hx2)
      have hempty : (∅ : Set ℂ) ∈ 𝓝[S₂] x := by
        have hdisj : S₂ ∩ {z : ℂ | y < z.im} = ∅ := by
          ext z; simp only [S₂, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h1⟩, h2⟩; linarith
        rw [← hdisj]
        exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hmem)
      rw [Filter.empty_mem_iff_bot.mp hempty]
      exact tendsto_bot

/-- **A horizontal line is removable for continuous functions.** -/
theorem holomorphic_off_line {f : ℂ → ℂ} {c : ℂ} {r y : ℝ} (hc : ContinuousOn f (ball c r))
    (hd : DifferentiableOn ℂ f (ball c r \ {z | z.im = y})) : DifferentiableOn ℂ f (ball c r) := by
  let F : ℂ → ℂ := fun z =>
    (∫ x : ℝ in c.re..z.re, f (x + c.im * Complex.I)) +
      Complex.I * (∫ t : ℝ in c.im..z.im, f (z.re + t * Complex.I))
  have hF : ∀ z ∈ ball c r, HasDerivAt F (f z) z := by
    intro z hz
    have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hz
    have hc_mem : (c.re : ℂ) + (c.im : ℂ) * Complex.I ∈ ball c r := by
      rw [Complex.re_add_im]; exact mem_ball_self hr_pos
    have hz_mem : (z.re : ℂ) + (z.im : ℂ) * Complex.I ∈ ball c r := by
      rw [Complex.re_add_im]; exact hz
    have hzc : (z.re : ℂ) + (c.im : ℂ) * Complex.I ∈ ball c r := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have heq : (z.re : ℂ) + (c.im : ℂ) * Complex.I - c = ((z.re - c.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - c)) hz
    have hcont_wc : Continuous (fun w : ℂ => (w.re : ℂ) + (c.im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).add continuous_const
    have hcont_wz : Continuous (fun w : ℂ => (w.re : ℂ) + (z.im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).add continuous_const
    have hnhds_ball : ∀ᶠ w in 𝓝 z,
        w ∈ ball c r ∧
        (w.re : ℂ) + (c.im : ℂ) * Complex.I ∈ ball c r ∧
        (w.re : ℂ) + (z.im : ℂ) * Complex.I ∈ ball c r := by
      have h1 : ∀ᶠ w in 𝓝 z, w ∈ ball c r := isOpen_ball.mem_nhds hz
      have h2 : ∀ᶠ w in 𝓝 z, (w.re : ℂ) + (c.im : ℂ) * Complex.I ∈ ball c r :=
        (isOpen_ball.preimage hcont_wc).mem_nhds hzc
      have h3 : ∀ᶠ w in 𝓝 z, (w.re : ℂ) + (z.im : ℂ) * Complex.I ∈ ball c r :=
        (isOpen_ball.preimage hcont_wz).mem_nhds hz_mem
      exact h1.and (h2.and h3)
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_z : ContinuousAt f z := hc.continuousAt (isOpen_ball.mem_nhds hz)
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp hcont_z (ε / 2) (half_pos hε)
    have hnhds_δ : ∀ᶠ w in 𝓝 z, w ∈ ball z (δ / 2) := Metric.ball_mem_nhds z (half_pos hδ)
    refine (hnhds_ball.and hnhds_δ).mono fun w ⟨⟨hw, hwc, hwz⟩, hwδ⟩ => ?_
    have hw_mem : (w.re : ℂ) + (w.im : ℂ) * Complex.I ∈ ball c r := by
      rw [Complex.re_add_im]; exact hw
    have hint_cz : IntervalIntegrable (fun x : ℝ => f (x + c.im * Complex.I))
        MeasureTheory.volume c.re z.re :=
      (hc.comp ((Complex.continuous_ofReal).add continuous_const).continuousOn
        fun x hx => mem_ball_of_corners hc_mem hc_mem hzc hzc hx left_mem_uIcc).intervalIntegrable
    have hint_zw_c : IntervalIntegrable (fun x : ℝ => f (x + c.im * Complex.I))
        MeasureTheory.volume z.re w.re :=
      (hc.comp ((Complex.continuous_ofReal).add continuous_const).continuousOn
        fun x hx => mem_ball_of_corners hzc hzc hwc hwc hx left_mem_uIcc).intervalIntegrable
    have hint_w_cz : IntervalIntegrable (fun t : ℝ => f (w.re + t * Complex.I))
        MeasureTheory.volume c.im z.im :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => mem_ball_of_corners hwc hwz hwc hwz left_mem_uIcc ht).intervalIntegrable
    have hint_w_zw : IntervalIntegrable (fun t : ℝ => f (w.re + t * Complex.I))
        MeasureTheory.volume z.im w.im :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => mem_ball_of_corners hwz hw_mem hwz hw_mem left_mem_uIcc ht).intervalIntegrable
    have hint_zw_z : IntervalIntegrable (fun x : ℝ => f (x + z.im * Complex.I))
        MeasureTheory.volume z.re w.re :=
      (hc.comp ((Complex.continuous_ofReal).add continuous_const).continuousOn
        fun x hx => mem_ball_of_corners hz_mem hz_mem hwz hwz hx left_mem_uIcc).intervalIntegrable
    have hH := intervalIntegral.integral_add_adjacent_intervals hint_cz hint_zw_c
    have hV := intervalIntegral.integral_add_adjacent_intervals hint_w_cz hint_w_zw
    have hrect_R : Complex.reProdIm
        (uIcc ((z.re : ℂ) + (c.im : ℂ) * Complex.I).re ((w.re : ℂ) + (z.im : ℂ) * Complex.I).re)
        (uIcc ((z.re : ℂ) + (c.im : ℂ) * Complex.I).im ((w.re : ℂ) + (z.im : ℂ) * Complex.I).im) ⊆
        ball c r := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        zero_add]
      exact rect_subset_ball_of_corners hzc hz_mem hwc hwz
    have hR := boundary_rect_integral_eq_zero_off_line hc hd
      ((z.re : ℂ) + (c.im : ℂ) * Complex.I) ((w.re : ℂ) + (z.im : ℂ) * Complex.I) hrect_R
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, smul_eq_mul] at hR
    have hdiff_F : F w - F z =
        (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) +
          Complex.I * (∫ t : ℝ in z.im..w.im, f (w.re + t * Complex.I)) := by
      dsimp only [F]
      linear_combination -hH - Complex.I * hV + hR
    have hsubH : (∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)) =
        (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) - ((w.re - z.re : ℝ) : ℂ) * f z := by
      rw [intervalIntegral.integral_sub hint_zw_z
          (continuousOn_const : ContinuousOn (fun _ : ℝ => f z) (uIcc z.re w.re)).intervalIntegrable,
        intervalIntegral.integral_const, Complex.real_smul]
    have hsubV : (∫ t : ℝ in z.im..w.im, (f (w.re + t * Complex.I) - f z)) =
        (∫ t : ℝ in z.im..w.im, f (w.re + t * Complex.I)) - ((w.im - z.im : ℝ) : ℂ) * f z := by
      rw [intervalIntegral.integral_sub hint_w_zw
          (continuousOn_const : ContinuousOn (fun _ : ℝ => f z) (uIcc z.im w.im)).intervalIntegrable,
        intervalIntegral.integral_const, Complex.real_smul]
    have hwz_decomp : ((w.re - z.re : ℝ) : ℂ) + Complex.I * ((w.im - z.im : ℝ) : ℂ) = w - z := by
      apply Complex.ext <;> simp
    have hrem : F w - F z - (w - z) • f z =
        (∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)) +
          Complex.I * (∫ t : ℝ in z.im..w.im, (f (w.re + t * Complex.I) - f z)) := by
      rw [smul_eq_mul, hdiff_F, hsubH, hsubV, ← hwz_decomp]
      ring
    have hdist_wz : ‖w - z‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hwδ
    have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
    have him_le : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have hnormH : ‖∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)‖ ≤
        (ε / 2) * |w.re - z.re| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hx' : x ∈ uIcc z.re w.re := uIoc_subset_uIcc hx
      have hdx : dist ((x : ℂ) + (z.im : ℂ) * Complex.I) z < δ := by
        rw [dist_eq_norm]
        have heq : (x : ℂ) + (z.im : ℂ) * Complex.I - z = ((x - z.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_sub_le_of_mem_uIcc hx']
      exact (by simpa [dist_eq_norm] using (hδ_bound hdx).le)
    have hnormV : ‖Complex.I * ∫ t : ℝ in z.im..w.im, (f (w.re + t * Complex.I) - f z)‖ ≤
        (ε / 2) * |w.im - z.im| := by
      rw [norm_mul, Complex.norm_I, one_mul]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' : t ∈ uIcc z.im w.im := uIoc_subset_uIcc ht
      have hdt : dist ((w.re : ℂ) + (t : ℂ) * Complex.I) z < δ := by
        rw [dist_eq_norm]
        have heq : (w.re : ℂ) + (t : ℂ) * Complex.I - z =
            ((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [heq]
        have hle1 : ‖((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * Complex.I‖ ≤
            |w.re - z.re| + |t - z.im| := by
          calc ‖((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * Complex.I‖
              ≤ ‖((w.re - z.re : ℝ) : ℂ)‖ + ‖((t - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |w.re - z.re| + |t - z.im| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [abs_sub_le_of_mem_uIcc ht']
      exact (by simpa [dist_eq_norm] using (hδ_bound hdt).le)
    rw [hrem]
    calc ‖(∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)) +
          Complex.I * (∫ t : ℝ in z.im..w.im, (f (w.re + t * Complex.I) - f z))‖
        ≤ ‖∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)‖ +
          ‖Complex.I * ∫ t : ℝ in z.im..w.im, (f (w.re + t * Complex.I) - f z)‖ := norm_add_le _ _
      _ ≤ (ε / 2) * |w.re - z.re| + (ε / 2) * |w.im - z.im| := add_le_add hnormH hnormV
      _ ≤ (ε / 2) * ‖w - z‖ + (ε / 2) * ‖w - z‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hre_le (half_pos hε).le)
            (mul_le_mul_of_nonneg_left him_le (half_pos hε).le)
      _ = ε * ‖w - z‖ := by ring
  have hF_diff : DifferentiableOn ℂ F (ball c r) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hF_deriv : DifferentiableOn ℂ (deriv F) (ball c r) := hF_diff.deriv isOpen_ball
  exact hF_deriv.congr fun z hz => ((hF z hz).deriv).symm

/-- **Equal values on both edges.** -/
theorem strip_const {β : ℝ} (hβ : 0 < β) {F : ℂ → ℂ}
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β}) (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β})
    (hb : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ K)
    (he : ∀ t : ℝ, F t = F ((t : ℂ) + Complex.I * β)) (t : ℝ) : F t = F 0 := by
  let G : ℂ → ℂ := fun z => F (z - Complex.I * (β : ℂ) * ((⌊z.im / β⌋ : ℤ) : ℂ))
  have hG_real : ∀ s : ℝ, G s = F s := by
    intro s
    simp [G]
  have hG_bdd : Bornology.IsBounded (range G) := by
    obtain ⟨K, hK⟩ := hb
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨K, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    set n : ℤ := ⌊z.im / β⌋
    have him : (z - Complex.I * (β : ℂ) * (n : ℂ)).im = z.im - β * (n : ℝ) := by
      simp [Complex.mul_im, Complex.mul_re]
    have hlo : (n : ℝ) * β ≤ z.im := (le_div_iff₀ hβ).mp (Int.floor_le (z.im / β))
    have hhi : z.im < ((n : ℝ) + 1) * β := (div_lt_iff₀ hβ).mp (Int.lt_floor_add_one (z.im / β))
    exact hK _ (by linarith) (by linarith)
  have hG_diff : Differentiable ℂ G := by
    intro z₀
    set n : ℤ := ⌊z₀.im / β + 1 / 2⌋
    have hlo0 : (n : ℝ) * β ≤ z₀.im + β / 2 := by
      have h : (n : ℝ) ≤ z₀.im / β + 1 / 2 := Int.floor_le (z₀.im / β + 1 / 2)
      have h1 := mul_le_mul_of_nonneg_right h hβ.le
      have h2 : (z₀.im / β + 1 / 2) * β = z₀.im + β / 2 := by
        have hβ_ne : β ≠ 0 := ne_of_gt hβ
        field_simp <;> ring
      linarith
    have hhi0 : z₀.im + β / 2 < ((n : ℝ) + 1) * β := by
      have h : z₀.im / β + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (z₀.im / β + 1 / 2)
      have h1 := mul_lt_mul_of_pos_right h hβ
      have h2 : (z₀.im / β + 1 / 2) * β = z₀.im + β / 2 := by
        have hβ_ne : β ≠ 0 := ne_of_gt hβ
        field_simp <;> ring
      linarith
    have hball_im : ∀ z ∈ ball z₀ (β / 2),
        ((n : ℝ) - 1) * β < z.im ∧ z.im < ((n : ℝ) + 1) * β := by
      intro z hz
      have habs : |z.im - z₀.im| < β / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀))
          (by simpa [mem_ball, dist_eq_norm] using hz)
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    let G₁ : ℂ → ℂ := fun z => F (z - Complex.I * (β : ℂ) * (n : ℂ))
    let G₂ : ℂ → ℂ := fun z => F (z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ)))
    have hG_eq_G1 : ∀ z : ℂ, (n : ℝ) * β ≤ z.im → z.im < ((n : ℝ) + 1) * β → G z = G₁ z := by
      intro z h1 h2
      have hfl : ⌊z.im / β⌋ = n :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hβ).mpr h1, (div_lt_iff₀ hβ).mpr h2⟩
      simp [G, G₁, hfl]
    have hG_eq_G2 : ∀ z : ℂ, ((n : ℝ) - 1) * β ≤ z.im → z.im < (n : ℝ) * β → G z = G₂ z := by
      intro z h1 h2
      have hfl : ⌊z.im / β⌋ = n - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨(le_div_iff₀ hβ).mpr h1, (div_lt_iff₀ hβ).mpr (by linarith)⟩
      simp [G, G₂, hfl]
    have hG1_eq_G2 : ∀ z : ℂ, z.im = (n : ℝ) * β → G₁ z = G₂ z := by
      intro z hzim
      have h1 : z - Complex.I * (β : ℂ) * (n : ℂ) = (z.re : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [Complex.mul_im, Complex.mul_re, hzim]; ring
      have h2 : z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ)) = (z.re : ℂ) + Complex.I * (β : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [Complex.mul_im, Complex.mul_re, hzim]; ring
      dsimp only [G₁, G₂]
      rw [h1, h2]
      exact he z.re
    have hG_cont : ContinuousOn G (ball z₀ (β / 2)) := by
      refine continuousOn_of_im_split (g₁ := G₁) (g₂ := G₂) (y := (n : ℝ) * β) ?_ ?_ ?_ ?_
      · refine hc.comp (continuous_id.sub continuous_const).continuousOn ?_
        rintro z ⟨hzb, hzge⟩
        change (n : ℝ) * β ≤ z.im at hzge
        have ⟨_, hhi⟩ := hball_im z hzb
        have him : (z - Complex.I * (β : ℂ) * (n : ℂ)).im = z.im - (n : ℝ) * β := by
          simp [Complex.mul_im, Complex.mul_re] <;> ring
        change 0 ≤ (z - Complex.I * (β : ℂ) * (n : ℂ)).im ∧
          (z - Complex.I * (β : ℂ) * (n : ℂ)).im ≤ β
        rw [him]
        exact ⟨by linarith, by linarith⟩
      · refine hc.comp (continuous_id.sub continuous_const).continuousOn ?_
        rintro z ⟨hzb, hzle⟩
        change z.im ≤ (n : ℝ) * β at hzle
        have ⟨hlo, _⟩ := hball_im z hzb
        have him : (z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ))).im = z.im - ((n : ℝ) - 1) * β := by
          simp [Complex.mul_im, Complex.mul_re] <;> ring
        change 0 ≤ (z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ))).im ∧
          (z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ))).im ≤ β
        rw [him]
        exact ⟨by linarith, by linarith⟩
      · rintro z ⟨hzb, hzge⟩
        exact hG_eq_G1 z hzge (hball_im z hzb).2
      · rintro z ⟨hzb, hzle⟩
        change z.im ≤ (n : ℝ) * β at hzle
        rcases lt_or_eq_of_le hzle with hlt | heq'
        · exact hG_eq_G2 z (hball_im z hzb).1.le hlt
        · rw [hG_eq_G1 z heq'.ge (hball_im z hzb).2]
          exact hG1_eq_G2 z heq'
    have hstrip_open : IsOpen {z : ℂ | 0 < z.im ∧ z.im < β} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hG_diff_off : DifferentiableOn ℂ G (ball z₀ (β / 2) \ {z | z.im = (n : ℝ) * β}) := by
      rintro z ⟨hzb, hzne⟩
      have ⟨hlo, hhi⟩ := hball_im z hzb
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · have hopen2 : IsOpen {w : ℂ | ((n : ℝ) - 1) * β < w.im ∧ w.im < (n : ℝ) * β} :=
          (isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)
        have hevq : G =ᶠ[𝓝 z] G₂ :=
          Filter.mem_of_superset (hopen2.mem_nhds ⟨hlo, hlt⟩)
            fun w ⟨hw1, hw2⟩ => hG_eq_G2 w hw1.le hw2
        have him : (z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ))).im = z.im - β * ((n : ℝ) - 1) := by
          simp [Complex.mul_im, Complex.mul_re]
        have hF_at : DifferentiableAt ℂ F (z - Complex.I * (β : ℂ) * (((n - 1 : ℤ) : ℂ))) :=
          hd.differentiableAt (hstrip_open.mem_nhds ⟨by linarith, by linarith⟩)
        have hG2_at : DifferentiableAt ℂ G₂ z :=
          hF_at.comp z (differentiableAt_id.sub (differentiableAt_const _))
        exact (hG2_at.congr_of_eventuallyEq hevq).differentiableWithinAt
      · have hopen1 : IsOpen {w : ℂ | (n : ℝ) * β < w.im ∧ w.im < ((n : ℝ) + 1) * β} :=
          (isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)
        have hevq : G =ᶠ[𝓝 z] G₁ :=
          Filter.mem_of_superset (hopen1.mem_nhds ⟨hgt, hhi⟩)
            fun w ⟨hw1, hw2⟩ => hG_eq_G1 w hw1.le hw2
        have him : (z - Complex.I * (β : ℂ) * (n : ℂ)).im = z.im - β * (n : ℝ) := by
          simp [Complex.mul_im, Complex.mul_re]
        have hF_at : DifferentiableAt ℂ F (z - Complex.I * (β : ℂ) * (n : ℂ)) :=
          hd.differentiableAt (hstrip_open.mem_nhds ⟨by linarith, by linarith⟩)
        have hG1_at : DifferentiableAt ℂ G₁ z :=
          hF_at.comp z (differentiableAt_id.sub (differentiableAt_const _))
        exact (hG1_at.congr_of_eventuallyEq hevq).differentiableWithinAt
    have hball_diff := holomorphic_off_line hG_cont hG_diff_off
    exact hball_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hβ)))
  have hGt0 : G (t : ℂ) = G 0 := hG_diff.apply_eq_apply_of_bounded hG_bdd (t : ℂ) 0
  rw [hG_real t] at hGt0
  have hG0 : G 0 = F 0 := by simpa using hG_real 0
  rw [hG0] at hGt0
  exact hGt0

private lemma strip_three_lines {β : ℝ} (hβ : 0 < β) {F : ℂ → ℂ}
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β})
    (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β})
    (hK : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hFa : ∀ t : ℝ, ‖F t‖ ≤ a) (hFb : ∀ t : ℝ, ‖F ((t : ℂ) + Complex.I * β)‖ ≤ b)
    {y : ℝ} (hy0 : 0 < y) (hyβ : y < β) :
    ‖F ((y : ℂ) * Complex.I)‖ ≤ a * Real.exp (-(Real.log (a / b) / β) * y) := by
  obtain ⟨K, hK_bound⟩ := hK
  set K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hK'_bound : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ K' :=
    fun z h1 h2 => le_trans (hK_bound z h1 h2) (le_max_left K 1)
  set c : ℝ := Real.log (a / b) / β
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ‖F ((y : ℂ) * Complex.I)‖ ≤ a * Real.exp (-c * y) * Real.exp (ε * β ^ 2) := by
    intro ε hε
    let g : ℂ → ℂ := fun z => F z * Complex.exp (-Complex.I * (c : ℂ) * z - (ε : ℂ) * z ^ 2)
    have hre_exp : ∀ z : ℂ, (-Complex.I * (c : ℂ) * z - (ε : ℂ) * z ^ 2).re =
        c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2 := by
      intro z
      simp [sq, Complex.mul_re, Complex.mul_im]
      ring
    have hnorm_g : ∀ z : ℂ,
        ‖g z‖ = ‖F z‖ * Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2) := by
      intro z
      simp only [g, norm_mul, Complex.norm_exp, hre_exp]
    set R : ℝ := Real.sqrt (max 1 ((|c| * β - Real.log (a / K')) / ε))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    have hR_sq : (|c| * β - Real.log (a / K')) / ε ≤ R ^ 2 := by
      have hnonneg : 0 ≤ max 1 ((|c| * β - Real.log (a / K')) / ε) :=
        le_trans zero_le_one (le_max_left 1 _)
      rw [Real.sq_sqrt hnonneg]
      exact le_max_right 1 _
    have hR_ineq : |c| * β - ε * R ^ 2 ≤ Real.log (a / K') := by
      have hmul := (div_le_iff₀ hε).mp hR_sq
      linarith
    set U : Set ℂ := {z : ℂ | -R < z.re ∧ z.re < R ∧ 0 < z.im ∧ z.im < β}
    set Q : Set ℂ := {z : ℂ | -R ≤ z.re ∧ z.re ≤ R ∧ 0 ≤ z.im ∧ z.im ≤ β}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hQ_closed : IsClosed Q :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    have hUQ : U ⊆ Q := fun z ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩
    have hclosure : closure U ⊆ Q := closure_minimal hUQ hQ_closed
    have hU_bdd : Bornology.IsBounded U := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R + β, fun z hz => ?_⟩
      rw [mem_closedBall_zero_iff]
      have hre : |z.re| ≤ R := abs_le.mpr ⟨hz.1.le, hz.2.1.le⟩
      have him : |z.im| ≤ β := abs_le.mpr ⟨by linarith [hz.2.2.1], hz.2.2.2.le⟩
      calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R + β := add_le_add hre him
    have hexp_diff : Differentiable ℂ (fun z : ℂ =>
        Complex.exp (-Complex.I * (c : ℂ) * z - (ε : ℂ) * z ^ 2)) :=
      (((differentiable_id.const_mul (-Complex.I * (c : ℂ))).sub
        ((differentiable_id.pow 2).const_mul (ε : ℂ)))).cexp
    have hdiff : DiffContOnCl ℂ g U := by
      refine ⟨?_, ?_⟩
      · exact (hd.mono fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩).mul hexp_diff.differentiableOn
      · exact ((hc.mono fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩).mul
          hexp_diff.continuous.continuousOn).mono hclosure
    have hfrontier_bound : ∀ z ∈ frontier U, ‖g z‖ ≤ a * Real.exp (ε * β ^ 2) := by
      intro z hz
      have hzQ : z ∈ Q := hclosure hz.1
      have hznU : z ∉ U := by
        rw [frontier, hU_open.interior_eq] at hz
        exact hz.2
      have hcases : z.re = -R ∨ z.re = R ∨ z.im = 0 ∨ z.im = β := by
        by_contra hnone
        push_neg at hnone
        exact hznU ⟨lt_of_le_of_ne hzQ.1 (Ne.symm hnone.1),
          lt_of_le_of_ne hzQ.2.1 hnone.2.1,
          lt_of_le_of_ne hzQ.2.2.1 (Ne.symm hnone.2.2.1),
          lt_of_le_of_ne hzQ.2.2.2 hnone.2.2.2⟩
      rw [hnorm_g z]
      rcases hcases with hre_neg | hre_pos | him0 | himβ
      · have hsq : z.re ^ 2 = R ^ 2 := by rw [hre_neg]; ring
        have hcz : c * z.im ≤ |c| * β :=
          le_trans (le_abs_self _) (by
            rw [abs_mul, abs_of_nonneg hzQ.2.2.1]
            exact mul_le_mul_of_nonneg_left hzQ.2.2.2 (abs_nonneg c))
        have hzim2 : ε * z.im ^ 2 ≤ ε * β ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hzQ.2.2.1]) hzQ.2.2.2) hε.le
        have hexp1 : Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2) ≤
            Real.exp (|c| * β - ε * R ^ 2) * Real.exp (ε * β ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [hsq]; linarith
        have hexp2 : Real.exp (|c| * β - ε * R ^ 2) ≤ a / K' := by
          calc Real.exp (|c| * β - ε * R ^ 2)
              ≤ Real.exp (Real.log (a / K')) := Real.exp_le_exp.mpr hR_ineq
            _ = a / K' := Real.exp_log (div_pos ha hK'_pos)
        calc ‖F z‖ * Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2)
            ≤ K' * (Real.exp (|c| * β - ε * R ^ 2) * Real.exp (ε * β ^ 2)) :=
              mul_le_mul (hK'_bound z hzQ.2.2.1 hzQ.2.2.2) hexp1 (Real.exp_pos _).le hK'_pos.le
          _ ≤ K' * ((a / K') * Real.exp (ε * β ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le) hK'_pos.le
          _ = a * Real.exp (ε * β ^ 2) := by field_simp
      · have hsq : z.re ^ 2 = R ^ 2 := by rw [hre_pos]
        have hcz : c * z.im ≤ |c| * β :=
          le_trans (le_abs_self _) (by
            rw [abs_mul, abs_of_nonneg hzQ.2.2.1]
            exact mul_le_mul_of_nonneg_left hzQ.2.2.2 (abs_nonneg c))
        have hzim2 : ε * z.im ^ 2 ≤ ε * β ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hzQ.2.2.1]) hzQ.2.2.2) hε.le
        have hexp1 : Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2) ≤
            Real.exp (|c| * β - ε * R ^ 2) * Real.exp (ε * β ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [hsq]; linarith
        have hexp2 : Real.exp (|c| * β - ε * R ^ 2) ≤ a / K' := by
          calc Real.exp (|c| * β - ε * R ^ 2)
              ≤ Real.exp (Real.log (a / K')) := Real.exp_le_exp.mpr hR_ineq
            _ = a / K' := Real.exp_log (div_pos ha hK'_pos)
        calc ‖F z‖ * Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2)
            ≤ K' * (Real.exp (|c| * β - ε * R ^ 2) * Real.exp (ε * β ^ 2)) :=
              mul_le_mul (hK'_bound z hzQ.2.2.1 hzQ.2.2.2) hexp1 (Real.exp_pos _).le hK'_pos.le
          _ ≤ K' * ((a / K') * Real.exp (ε * β ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le) hK'_pos.le
          _ = a * Real.exp (ε * β ^ 2) := by field_simp
      · have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
        have hF_le : ‖F z‖ ≤ a := by rw [hz_eq]; exact hFa z.re
        have hexp_le : Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2) ≤ Real.exp (ε * β ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [him0]
          nlinarith [sq_nonneg z.re, sq_nonneg β]
        exact mul_le_mul hF_le hexp_le (Real.exp_pos _).le ha.le
      · have hz_eq : z = (z.re : ℂ) + Complex.I * (β : ℂ) := by
          apply Complex.ext <;> simp [himβ]
        have hF_le : ‖F z‖ ≤ b := by rw [hz_eq]; exact hFb z.re
        have hcβ : c * β = Real.log (a / b) := div_mul_cancel₀ _ (ne_of_gt hβ)
        have hexp_le : Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2) ≤
            (a / b) * Real.exp (ε * β ^ 2) := by
          calc Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2)
              ≤ Real.exp (Real.log (a / b) + ε * β ^ 2) := by
                apply Real.exp_le_exp.mpr
                rw [himβ, hcβ]
                nlinarith [sq_nonneg z.re]
            _ = Real.exp (Real.log (a / b)) * Real.exp (ε * β ^ 2) := Real.exp_add _ _
            _ = (a / b) * Real.exp (ε * β ^ 2) := by rw [Real.exp_log (div_pos ha hb)]
        calc ‖F z‖ * Real.exp (c * z.im + ε * z.im ^ 2 - ε * z.re ^ 2)
            ≤ b * ((a / b) * Real.exp (ε * β ^ 2)) :=
              mul_le_mul hF_le hexp_le (Real.exp_pos _).le hb.le
          _ = a * Real.exp (ε * β ^ 2) := by field_simp
    have hyU : (y : ℂ) * Complex.I ∈ U := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hR_pos, hy0, hyβ]
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      hU_bdd hdiff hfrontier_bound (subset_closure hyU)
    rw [hnorm_g] at hmax
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, mul_one, sub_zero, Complex.mul_im, zero_add, add_zero] at hmax
    have hcy_le : Real.exp (c * y) ≤ Real.exp (c * y + ε * y ^ 2 - ε * 0 ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg y]
    have h1 : ‖F ((y : ℂ) * Complex.I)‖ * Real.exp (c * y) ≤ a * Real.exp (ε * β ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_left hcy_le (norm_nonneg _)) hmax
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * y)).le
    calc ‖F ((y : ℂ) * Complex.I)‖
        = ‖F ((y : ℂ) * Complex.I)‖ * (Real.exp (c * y) * Real.exp (-c * y)) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ = (‖F ((y : ℂ) * Complex.I)‖ * Real.exp (c * y)) * Real.exp (-c * y) := by ring
      _ ≤ (a * Real.exp (ε * β ^ 2)) * Real.exp (-c * y) := h2
      _ = a * Real.exp (-c * y) * Real.exp (ε * β ^ 2) := by ring
  have hlim : Tendsto (fun ε : ℝ => a * Real.exp (-c * y) * Real.exp (ε * β ^ 2))
      (𝓝[>] 0) (𝓝 (a * Real.exp (-c * y))) := by
    have hcont : Continuous (fun ε : ℝ => a * Real.exp (-c * y) * Real.exp (ε * β ^ 2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    have h0 : Tendsto (fun ε : ℝ => a * Real.exp (-c * y) * Real.exp (ε * β ^ 2))
        (𝓝 (0 : ℝ)) (𝓝 (a * Real.exp (-c * y))) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim
    (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) => hbound_eps ε hε)

/-- **The slope at the lower edge.** The function `Φ` continues `F` from the real line to a disc. -/
theorem strip_slope {β : ℝ} (hβ : 0 < β) {F Φ : ℂ → ℂ}
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β}) (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β})
    (hK : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hFa : ∀ t : ℝ, ‖F t‖ ≤ a) (hFb : ∀ t : ℝ, ‖F ((t : ℂ) + Complex.I * β)‖ ≤ b) (h0 : F 0 = a)
    {r : ℝ} (hr : 0 < r) (hΦ : DifferentiableOn ℂ Φ (ball 0 r))
    (heq : ∀ t : ℝ, |t| < r → F t = Φ t) {D : ℂ} (hD : HasDerivAt Φ D 0) :
    a * Real.log (a / b) ≤ β * D.im := by
  set ρ : ℝ := min r β
  have hρ : 0 < ρ := lt_min hr hβ
  have hρr : ρ ≤ r := min_le_left r β
  have hρβ : ρ ≤ β := min_le_right r β
  let E : ℂ → ℂ := fun z => if 0 ≤ z.im then F z - Φ z else 0
  have hE_cont : ContinuousOn E (ball 0 ρ) := by
    refine continuousOn_of_im_split (g₁ := fun z => F z - Φ z) (g₂ := fun _ => 0) (y := 0) ?_ ?_ ?_ ?_
    · refine (hc.mono ?_).sub (hΦ.continuousOn.mono ?_)
      · rintro z ⟨hzb, hzim⟩
        have hle : z.im ≤ β := by
          have : |z.im| < ρ :=
            lt_of_le_of_lt (Complex.abs_im_le_norm z) (by simpa [mem_ball, dist_zero_right] using hzb)
          linarith [(abs_lt.mp this).2]
        exact ⟨hzim, hle⟩
      · exact fun z ⟨hzb, _⟩ => ball_subset_ball hρr hzb
    · exact continuousOn_const
    · rintro z ⟨_, hzim⟩
      change 0 ≤ z.im at hzim
      simp [E, hzim]
    · rintro z ⟨hzb, hzim⟩
      change z.im ≤ 0 at hzim
      by_cases h0z : 0 ≤ z.im
      · have hzim0 : z.im = 0 := le_antisymm hzim h0z
        have hz_real : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzim0]
        have hre_lt : |z.re| < r := by
          have : |z.re| < ρ :=
            lt_of_le_of_lt (Complex.abs_re_le_norm z) (by simpa [mem_ball, dist_zero_right] using hzb)
          linarith
        simp only [E, h0z, ↓reduceIte]
        rw [hz_real, heq z.re hre_lt, sub_self]
      · simp [E, h0z]
  have hstrip_open : IsOpen {z : ℂ | 0 < z.im ∧ z.im < β} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hE_diff_off : DifferentiableOn ℂ E (ball 0 ρ \ {z | z.im = 0}) := by
    rintro z ⟨hzb, hzne⟩
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · have hopen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      have hevq : E =ᶠ[𝓝 z] (fun _ => 0) :=
        Filter.mem_of_superset (hopen.mem_nhds hlt) fun w (hw : w.im < 0) => by
          simp [E, not_le.mpr hw]
      exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hevq).differentiableWithinAt
    · have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hevq : E =ᶠ[𝓝 z] (fun w => F w - Φ w) :=
        Filter.mem_of_superset (hopen.mem_nhds hgt) fun w (hw : 0 < w.im) => by
          simp [E, hw.le]
      have hltβ : z.im < β := by
        have : |z.im| < ρ :=
          lt_of_le_of_lt (Complex.abs_im_le_norm z) (by simpa [mem_ball, dist_zero_right] using hzb)
        linarith [(abs_lt.mp this).2]
      have hF_at : DifferentiableAt ℂ F z := hd.differentiableAt (hstrip_open.mem_nhds ⟨hgt, hltβ⟩)
      have hΦ_at : DifferentiableAt ℂ Φ z :=
        hΦ.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hρr hzb))
      exact ((hF_at.sub hΦ_at).congr_of_eventuallyEq hevq).differentiableWithinAt
  have hE_diff : DifferentiableOn ℂ E (ball 0 ρ) := holomorphic_off_line hE_cont hE_diff_off
  have hE_an : AnalyticOnNhd ℂ E (ball 0 ρ) := hE_diff.analyticOnNhd isOpen_ball
  let z₀ : ℂ := -((ρ / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_mem : z₀ ∈ ball 0 ρ := by
    rw [mem_ball, dist_zero_right]
    have : ‖z₀‖ = ρ / 2 := by
      simp only [z₀, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, abs_of_pos (half_pos hρ)]
    linarith
  have hz₀_im : z₀.im < 0 := by
    have : z₀.im = -(ρ / 2) := by simp [z₀]
    linarith
  have hE_ev0 : E =ᶠ[𝓝 z₀] (fun _ => 0) :=
    Filter.mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz₀_im)
      fun w (hw : w.im < 0) => by simp [E, not_le.mpr hw]
  have hE_zero : EqOn E (fun _ => 0) (ball 0 ρ) :=
    hE_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) ρ).isPreconnected hz₀_mem hE_ev0
  have hF_eq_Φ : ∀ y : ℝ, 0 < y → y < ρ → F ((y : ℂ) * Complex.I) = Φ ((y : ℂ) * Complex.I) := by
    intro y hy0 hyρ
    have hy_mem : (y : ℂ) * Complex.I ∈ ball 0 ρ := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos hy0]
      exact hyρ
    have hEz : E ((y : ℂ) * Complex.I) = 0 := hE_zero hy_mem
    have hyim : 0 ≤ ((y : ℂ) * Complex.I).im := by simp [hy0.le]
    simp only [E, hyim, ↓reduceIte] at hEz
    exact sub_eq_zero.mp hEz
  set c : ℝ := Real.log (a / b) / β
  let ψ : ℝ → ℝ := fun y => (Φ ((y : ℂ) * Complex.I)).re - a * Real.exp (-c * y)
  have hΦ0 : Φ 0 = (a : ℂ) := by
    have h0eq : F 0 = Φ 0 := by simpa using heq 0 (by simpa using hr)
    exact h0eq.symm.trans h0
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, hΦ0]
  have hψ_nonpos : ∀ y : ℝ, 0 < y → y < ρ → ψ y ≤ 0 := by
    intro y hy0 hyρ
    have hbound : ‖F ((y : ℂ) * Complex.I)‖ ≤ a * Real.exp (-c * y) :=
      strip_three_lines hβ hc hd hK ha hb hFa hFb hy0 (lt_of_lt_of_le hyρ hρβ)
    rw [hF_eq_Φ y hy0 hyρ] at hbound
    have hre : (Φ ((y : ℂ) * Complex.I)).re ≤ ‖Φ ((y : ℂ) * Complex.I)‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    dsimp only [ψ]
    linarith
  have hg1_deriv : HasDerivAt (fun y : ℝ => (Φ ((y : ℂ) * Complex.I)).re) (-D.im) 0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hΦ_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hD) hε
    have hcont_line : Continuous (fun y : ℝ => (y : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.mul continuous_const
    have htend0 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (hcont_line.continuousAt (x := (0 : ℝ))).tendsto
    refine (htend0.eventually hΦ_o).mono fun y hy => ?_
    have heq_re : (Φ ((y : ℂ) * Complex.I)).re - (Φ (((0 : ℝ) : ℂ) * Complex.I)).re - (y - 0) • (-D.im) =
        (Φ ((y : ℂ) * Complex.I) - Φ 0 - ((y : ℂ) * Complex.I - 0) • D).re := by
      simp [smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring
    rw [Real.norm_eq_abs, heq_re]
    calc |(Φ ((y : ℂ) * Complex.I) - Φ 0 - ((y : ℂ) * Complex.I - 0) • D).re|
        ≤ ‖Φ ((y : ℂ) * Complex.I) - Φ 0 - ((y : ℂ) * Complex.I - 0) • D‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ε * ‖(y : ℂ) * Complex.I - 0‖ := hy
      _ = ε * ‖y - 0‖ := by
          rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  have hg2_deriv : HasDerivAt (fun y : ℝ => a * Real.exp (-c * y)) (-(a * c)) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => -c * y) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-c * y)) (-c) 0 := by
      simpa using h1.exp
    simpa using h2.const_mul a
  have hψ_deriv : HasDerivAt ψ (a * c - D.im) 0 := by
    convert hg1_deriv.sub hg2_deriv using 1
    ring
  have htend_slope : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 (a * c - D.im)) :=
    (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
      (nhdsWithin_mono 0 fun y (hy : 0 < y) => ne_of_gt hy)
  have hmem : Ioi (0 : ℝ) ∩ {y : ℝ | y < ρ} ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds hρ))
  have hslope_le : ∀ᶠ y in 𝓝[>] (0 : ℝ), slope ψ 0 y ≤ 0 :=
    Filter.mem_of_superset hmem fun y ⟨(hy0 : 0 < y), (hyρ : y < ρ)⟩ => by
      change slope ψ 0 y ≤ 0
      rw [slope_def_field, hψ0, sub_zero, sub_zero]
      exact (div_le_iff₀ hy0).mpr (by rw [zero_mul]; exact hψ_nonpos y hy0 hyρ)
  have hderiv_le : a * c - D.im ≤ 0 := le_of_tendsto htend_slope hslope_le
  have h1 : a * c ≤ D.im := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  calc a * Real.log (a / b)
      = β * (a * c) := by dsimp only [c]; field_simp <;> ring
    _ ≤ β * D.im := h2

end HeisenbergDyson.Strip
