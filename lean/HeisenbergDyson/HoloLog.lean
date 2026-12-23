-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Holomorphic logarithms on the unit disc

A holomorphic function without zeros on the unit disc and with the value one at the origin has a
holomorphic logarithm that vanishes at the origin. Where the function is positive on the radius
`[0, 1)`, this logarithm is the real one.
-/

noncomputable section
open scoped Topology
open Metric

namespace HeisenbergDyson.Disc

theorem exists_log {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 1)
    (hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (g z) = f z := by
  have hquot : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 1) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hg0, hg⟩ := hquot.isExactOn_ball.with_val_at 0 0
  refine ⟨g, fun z hz => (hg z hz).differentiableAt.differentiableWithinAt, hg0, fun z hz => ?_⟩
  have hder : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun w => f w * Complex.exp (-g w)) 0 w := by
    intro w hw
    have h1 : HasDerivAt f (deriv f w) w :=
      ((hf w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2 := h1.mul (hg w hw).neg.cexp
    convert h2 using 1
    field_simp [hne w hw]
    ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hder w hw).deriv) hz (mem_ball_self one_pos)
  simp only [h0, hg0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [Complex.exp_neg] at hconst
  field_simp [Complex.exp_ne_zero] at hconst
  exact hconst.symm

/-- A continuous angle that starts at zero and always has the cosine one stays zero. -/
lemma angle_nonpos {θ : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hθ : ContinuousOn θ (Set.Icc 0 x))
    (h0 : θ 0 = 0) (hcos : ∀ t ∈ Set.Icc 0 x, Real.cos (θ t) = 1) : θ x ≤ 0 := by
  by_contra! hpos
  have hc : min (θ x) Real.pi ∈ Set.Icc (θ 0) (θ x) := by
    rw [h0]
    exact ⟨le_min hpos.le Real.pi_pos.le, min_le_left _ _⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hx hθ hc
  have h1 := hcos t ht
  rw [hte] at h1
  have h2 : 0 < min (θ x) Real.pi := lt_min hpos Real.pi_pos
  have h3 : min (θ x) Real.pi ≤ Real.pi := min_le_right _ _
  have h4 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).mp h1
  exact h2.ne' h4

/-- On the radius the holomorphic logarithm of a positive function is the real logarithm. -/
theorem log_real {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hexp : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (g z) = f z) {r : ℝ → ℝ}
    (hr : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 < r x ∧ f x = (r x : ℂ)) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    g x = (Real.log (r x) : ℂ) := by
  have hball : ∀ t ∈ Set.Icc 0 x, (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hx1
  have hcont : ContinuousOn (fun t : ℝ => (g t).im) (Set.Icc 0 x) :=
    Complex.continuous_im.comp_continuousOn
      (hg.continuousOn.comp Complex.continuous_ofReal.continuousOn hball)
  have hcos : ∀ t ∈ Set.Icc 0 x, Real.cos (g t).im = 1 := by
    intro t ht
    obtain ⟨hpos, hft⟩ := hr t ht.1 (ht.2.trans_lt hx1)
    have h1 := hexp t (hball t ht)
    rw [hft] at h1
    have h2 : Real.exp (g t).re * Real.cos (g t).im = r t := by
      rw [← Complex.exp_re, h1, Complex.ofReal_re]
    have h3 : Real.exp (g t).re = r t := by
      rw [← Complex.norm_exp, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [h3] at h2
    exact mul_left_cancel₀ hpos.ne' (h2.trans (mul_one _).symm)
  have him0 : (g ((0 : ℝ) : ℂ)).im = 0 := by simp [hg0]
  have h1 := angle_nonpos hx hcont him0 hcos
  have h2 := angle_nonpos (θ := fun t => -(g t).im) hx hcont.neg (by simp [hg0])
    (fun t ht => by rw [Real.cos_neg]; exact hcos t ht)
  have him : (g x).im = 0 := by linarith
  obtain ⟨hpos, hfx⟩ := hr x hx hx1
  have h3 := hexp x (hball x ⟨hx, le_rfl⟩)
  have h4 : Real.exp (g x).re = r x := by
    rw [← Complex.norm_exp, h3, hfx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  apply Complex.ext
  · rw [Complex.ofReal_re, ← h4, Real.log_exp]
  · rw [him, Complex.ofReal_im]

end HeisenbergDyson.Disc
