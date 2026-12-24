-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.StripCurvature
public import HeisenbergDyson.HoloLog

@[expose] public section

/-!
# The logarithm of a function without zeros on a strip
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology

namespace HeisenbergDyson.Tilt

/-! ### Holomorphic logarithm on a strip -/

section StripLog

open Metric Set

lemma isOpen_strip' (a : ℝ) : IsOpen (Strip.strip a) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma cayley_re_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < ((1 + u) / (1 - u)).re := by
  have h1u_ne : 1 - u ≠ 0 := by
    intro h
    have hu1 : u = 1 := (sub_eq_zero.mp h).symm
    rw [hu1, norm_one] at hu
    exact lt_irrefl 1 hu
  have hnsq_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u_ne
  have hdiv : ((1 + u) / (1 - u)).re =
      ((1 + u).re * (1 - u).re + (1 + u).im * (1 - u).im) / Complex.normSq (1 - u) := by
    rw [Complex.div_re]; ring
  rw [hdiv]
  have hnum : (1 + u).re * (1 - u).re + (1 + u).im * (1 - u).im = 1 - ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im]
    ring
  rw [hnum]
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact div_pos hpos hnsq_pos

lemma inv_cayley_norm_lt_one {w : ℂ} (hw : 0 < w.re) : ‖(w - 1) / (w + 1)‖ < 1 := by
  have hden_ne : w + 1 ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hden_pos : 0 < ‖w + 1‖ := norm_pos_iff.mpr hden_ne
  rw [norm_div, div_lt_one hden_pos]
  have hsq : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im]
    nlinarith
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

lemma abs_log_im_lt_pi_div_two {w : ℂ} (hw : 0 < w.re) :
    |(Complex.log w).im| < Real.pi / 2 := by
  have hw_ne : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hcos_pos : 0 < Real.cos (Complex.log w).im := by
    have hre := congr_arg Complex.re (Complex.exp_log hw_ne)
    rw [Complex.exp_re] at hre
    have hexp_pos : 0 < Real.exp (Complex.log w).re := Real.exp_pos _
    nlinarith
  have hlt : -Real.pi < (Complex.log w).im := by
    rw [Complex.log_im]; exact Complex.neg_pi_lt_arg w
  have hle : (Complex.log w).im ≤ Real.pi := by
    rw [Complex.log_im]; exact Complex.arg_le_pi w
  rw [abs_lt]
  constructor
  · by_contra h
    push_neg at h
    have hc : Real.cos (-(Complex.log w).im) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at hc
    linarith
  · by_contra h
    push_neg at h
    have hc : Real.cos (Complex.log w).im ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    linarith

lemma exists_strip_log {a₀ : ℝ} (ha₀ : 0 < a₀) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Strip.strip a₀)) (hΦ0 : Φ 0 = 1)
    (hΦne : ∀ ζ ∈ Strip.strip a₀, Φ ζ ≠ 0)
    (hΦreal : ∀ x : ℝ, 0 < (Φ x).re ∧ (Φ x).im = 0) :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Strip.strip a₀) ∧ Λ 0 = 0 ∧
      (∀ ζ ∈ Strip.strip a₀, Complex.exp (Λ ζ) = Φ ζ) ∧
      (∀ x : ℝ, Λ x = (Real.log (Φ x).re : ℂ)) := by
  let α : ℝ := Real.pi / (2 * a₀)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by linarith)
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)
  let φ : ℂ → ℂ := fun u => (α : ℂ)⁻¹ * Complex.log ((1 + u) / (1 - u))
  let ψ : ℂ → ℂ := fun ζ => (Complex.exp ((α : ℂ) * ζ) - 1) / (Complex.exp ((α : ℂ) * ζ) + 1)
  have hφ_maps : ∀ u ∈ ball (0 : ℂ) 1, φ u ∈ Strip.strip a₀ := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have hre := cayley_re_pos hu
    have him := abs_log_im_lt_pi_div_two hre
    change |(φ u).im| < a₀
    have hφ_im : (φ u).im = α⁻¹ * (Complex.log ((1 + u) / (1 - u))).im := by
      simp [φ, ← Complex.ofReal_inv]
    rw [hφ_im, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
    have hαa : α⁻¹ * (Real.pi / 2) = a₀ := by
      simp only [α, inv_div]
      rw [div_mul_div_comm, div_eq_iff (ne_of_gt (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))]
      ring
    nlinarith [inv_pos.mpr hα_pos]
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have h1u_ne : 1 - u ≠ 0 := by
      intro h; have : u = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hu; exact lt_irrefl 1 hu
    have hq : DifferentiableAt ℂ (fun z => (1 + z) / (1 - z)) u :=
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1u_ne
    have hslit : (1 + u) / (1 - u) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (cayley_re_pos hu))
    have hlog : DifferentiableAt ℂ Complex.log ((1 + u) / (1 - u)) :=
      (Complex.hasDerivAt_log hslit).differentiableAt
    exact ((hlog.comp u hq).const_mul (α : ℂ)⁻¹).differentiableWithinAt
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hcomp_diff : DifferentiableOn ℂ (Φ ∘ φ) (ball 0 1) := hΦ.comp hφ_diff hφ_maps
  have hcomp0 : (Φ ∘ φ) 0 = 1 := by simp [hφ0, hΦ0]
  have hcomp_ne : ∀ u ∈ ball (0 : ℂ) 1, (Φ ∘ φ) u ≠ 0 := fun u hu => hΦne (φ u) (hφ_maps u hu)
  obtain ⟨g, hg_diff, hg0, hg_exp⟩ := Disc.exists_log hcomp_diff hcomp0 hcomp_ne
  have hα_mul : α * a₀ = Real.pi / 2 := by
    simp only [α]
    rw [div_mul_eq_mul_div,
      div_eq_div_iff (ne_of_gt (by linarith : (0 : ℝ) < 2 * a₀)) (by norm_num)]
    ring
  have hexp_re_pos : ∀ ζ ∈ Strip.strip a₀, 0 < (Complex.exp ((α : ℂ) * ζ)).re := by
    intro ζ hζ
    change |ζ.im| < a₀ at hζ
    rw [Complex.exp_re]
    have him : ((α : ℂ) * ζ).im = α * ζ.im := by simp
    rw [him]
    have habs : |α * ζ.im| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα_pos]
      nlinarith
    have hbounds := abs_lt.mp habs
    have hcos : 0 < Real.cos (α * ζ.im) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hbounds.1], hbounds.2⟩
    exact mul_pos (Real.exp_pos _) hcos
  have hψ_maps : ∀ ζ ∈ Strip.strip a₀, ψ ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff]
    exact inv_cayley_norm_lt_one (hexp_re_pos ζ hζ)
  have hψ_diff : DifferentiableOn ℂ ψ (Strip.strip a₀) := by
    intro ζ hζ
    have hw := hexp_re_pos ζ hζ
    have hden : Complex.exp ((α : ℂ) * ζ) + 1 ≠ 0 := by
      intro h; have hre := congr_arg Complex.re h; simp at hre; linarith
    have he : DifferentiableAt ℂ (fun z => Complex.exp ((α : ℂ) * z)) ζ :=
      (differentiableAt_id.const_mul (α : ℂ)).cexp
    exact ((he.sub (differentiableAt_const _)).div (he.add (differentiableAt_const _))
      hden).differentiableWithinAt
  have hφψ : ∀ ζ ∈ Strip.strip a₀, φ (ψ ζ) = ζ := by
    intro ζ hζ
    have hw := hexp_re_pos ζ hζ
    set w := Complex.exp ((α : ℂ) * ζ)
    have hden : w + 1 ≠ 0 := by
      intro h; have hre := congr_arg Complex.re h; simp at hre; linarith
    have hfrac : (1 + ψ ζ) / (1 - ψ ζ) = w := by
      have h1 : 1 + ψ ζ = 2 * w / (w + 1) := by
        change 1 + (w - 1) / (w + 1) = 2 * w / (w + 1)
        rw [eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]
        ring
      have h2 : 1 - ψ ζ = 2 / (w + 1) := by
        change 1 - (w - 1) / (w + 1) = 2 / (w + 1)
        rw [eq_div_iff hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
        ring
      rw [h1, h2, div_div_div_cancel_right₀ hden]
      ring
    have him_abs : |((α : ℂ) * ζ).im| < Real.pi / 2 := by
      have him : ((α : ℂ) * ζ).im = α * ζ.im := by simp
      rw [him, abs_mul, abs_of_pos hα_pos]
      change |ζ.im| < a₀ at hζ
      nlinarith
    have him_bounds := abs_lt.mp him_abs
    have hlog : Complex.log w = (α : ℂ) * ζ :=
      Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simp only [φ, hfrac, hlog, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
  let Λ : ℂ → ℂ := fun ζ => g (ψ ζ)
  refine ⟨Λ, hg_diff.comp hψ_diff hψ_maps, ?_, ?_, ?_⟩
  · simp [Λ, ψ, hg0]
  · intro ζ hζ
    calc Complex.exp (Λ ζ) = Complex.exp (g (ψ ζ)) := rfl
      _ = Φ (φ (ψ ζ)) := hg_exp (ψ ζ) (hψ_maps ζ hζ)
      _ = Φ ζ := by rw [hφψ ζ hζ]
  · -- Show Λ x = Real.log (Φ x).re for all real x
    have hφ_real_pos : ∀ t : ℝ, 0 ≤ t → t < 1 →
        φ (t : ℂ) = ((α⁻¹ * Real.log ((1 + t) / (1 - t)) : ℝ) : ℂ) := by
      intro t ht0 ht1
      have hpos : 0 < (1 + t) / (1 - t) := div_pos (by linarith) (by linarith)
      simp only [φ]
      have harg : (1 + (t : ℂ)) / (1 - (t : ℂ)) = (((1 + t) / (1 - t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [harg, ← Complex.ofReal_log (le_of_lt hpos), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hg_nonneg : ∀ t : ℝ, 0 ≤ t → t < 1 →
        g (t : ℂ) = (Real.log (Φ (φ (t : ℂ))).re : ℂ) := by
      intro t ht0 ht1
      let r : ℝ → ℝ := fun u => (Φ ((α⁻¹ * Real.log ((1 + u) / (1 - u)) : ℝ) : ℂ)).re
      have hr : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 < r u ∧ (Φ ∘ φ) (u : ℂ) = (r u : ℂ) := by
        intro u hu0 hu1
        have hφu := hφ_real_pos u hu0 hu1
        have hre := hΦreal (α⁻¹ * Real.log ((1 + u) / (1 - u)))
        refine ⟨hre.1, ?_⟩
        change Φ (φ (u : ℂ)) = (r u : ℂ)
        rw [hφu]
        exact Complex.ext rfl (by rw [hre.2, Complex.ofReal_im])
      have h := Disc.log_real hg_diff hg0 hg_exp hr ht0 ht1
      have hφt := hφ_real_pos t ht0 ht1
      simpa [r, hφt] using h
    have hg_neg : ∀ t : ℝ, 0 ≤ t → t < 1 →
        g (-(t : ℂ)) = (Real.log (Φ (φ (-(t : ℂ)))).re : ℂ) := by
      intro t ht0 ht1
      let g' : ℂ → ℂ := fun z => g (-z)
      let f' : ℂ → ℂ := fun z => (Φ ∘ φ) (-z)
      have hg'_diff : DifferentiableOn ℂ g' (ball 0 1) :=
        hg_diff.comp (differentiable_id.neg.differentiableOn) fun z hz => by
          simpa [mem_ball_zero_iff] using hz
      have hg'0 : g' 0 = 0 := by simp [g', hg0]
      have hg'_exp : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (g' z) = f' z := fun z hz =>
        hg_exp (-z) (by simpa [mem_ball_zero_iff] using hz)
      have hφ_neg : ∀ u : ℝ, 0 ≤ u → u < 1 →
          φ (-(u : ℂ)) = ((α⁻¹ * Real.log ((1 - u) / (1 + u)) : ℝ) : ℂ) := by
        intro u hu0 hu1
        have hpos : 0 < (1 - u) / (1 + u) := div_pos (by linarith) (by linarith)
        simp only [φ]
        have harg : (1 + (-(u : ℂ))) / (1 - (-(u : ℂ))) = (((1 - u) / (1 + u) : ℝ) : ℂ) := by
          rw [sub_neg_eq_add, ← sub_eq_add_neg]; push_cast; rfl
        rw [harg, ← Complex.ofReal_log (le_of_lt hpos), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      let r' : ℝ → ℝ := fun u => (Φ ((α⁻¹ * Real.log ((1 - u) / (1 + u)) : ℝ) : ℂ)).re
      have hr' : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 < r' u ∧ f' (u : ℂ) = (r' u : ℂ) := by
        intro u hu0 hu1
        have hφu := hφ_neg u hu0 hu1
        have hre := hΦreal (α⁻¹ * Real.log ((1 - u) / (1 + u)))
        refine ⟨hre.1, ?_⟩
        change Φ (φ (-(u : ℂ))) = (r' u : ℂ)
        rw [hφu]
        exact Complex.ext rfl (by rw [hre.2, Complex.ofReal_im])
      have h := Disc.log_real hg'_diff hg'0 hg'_exp hr' ht0 ht1
      have hφt := hφ_neg t ht0 ht1
      simpa [g', r', hφt] using h
    intro x
    have hx_mem : (x : ℂ) ∈ Strip.strip a₀ := by simp [Strip.strip, ha₀]
    by_cases hx : 0 ≤ x
    · let t : ℝ := (Real.exp (α * x) - 1) / (Real.exp (α * x) + 1)
      have hexp1 : 1 ≤ Real.exp (α * x) := Real.one_le_exp (mul_nonneg (le_of_lt hα_pos) hx)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hψx : ψ (x : ℂ) = (t : ℂ) := by
        simp only [ψ, t]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
        push_cast; rfl
      calc Λ (x : ℂ) = g (ψ (x : ℂ)) := rfl
        _ = g (t : ℂ) := by rw [hψx]
        _ = (Real.log (Φ (φ (t : ℂ))).re : ℂ) := hg_nonneg t ht0 ht1
        _ = (Real.log (Φ (φ (ψ (x : ℂ)))).re : ℂ) := by rw [← hψx]
        _ = (Real.log (Φ (x : ℂ)).re : ℂ) := by rw [hφψ (x : ℂ) hx_mem]
    · push_neg at hx
      let t : ℝ := (Real.exp (α * (-x)) - 1) / (Real.exp (α * (-x)) + 1)
      have hexp1 : 1 ≤ Real.exp (α * (-x)) :=
        Real.one_le_exp (mul_nonneg (le_of_lt hα_pos) (by linarith))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hψx : ψ (x : ℂ) = -(t : ℂ) := by
        simp only [ψ, t]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
        have hreal_eq : (Real.exp (α * x) - 1) / (Real.exp (α * x) + 1) =
            -((Real.exp (α * (-x)) - 1) / (Real.exp (α * (-x)) + 1)) := by
          have hmul : Real.exp (α * x) * Real.exp (α * (-x)) = 1 := by
            rw [← Real.exp_add, show α * x + α * (-x) = 0 by ring, Real.exp_zero]
          have hd1 : Real.exp (α * x) + 1 ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (α * x)])
          have hd2 : Real.exp (α * (-x)) + 1 ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (α * (-x))])
          rw [← neg_div, div_eq_div_iff hd1 hd2]
          nlinarith
        have hc := congr_arg Complex.ofReal hreal_eq
        simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_one, Complex.ofReal_neg] using hc
      calc Λ (x : ℂ) = g (ψ (x : ℂ)) := rfl
        _ = g (-(t : ℂ)) := by rw [hψx]
        _ = (Real.log (Φ (φ (-(t : ℂ)))).re : ℂ) := hg_neg t ht0 ht1
        _ = (Real.log (Φ (φ (ψ (x : ℂ)))).re : ℂ) := by rw [← hψx]
        _ = (Real.log (Φ (x : ℂ)).re : ℂ) := by rw [hφψ (x : ℂ) hx_mem]


lemma exp_add_exp_neg_ge_two (u : ℝ) : 2 ≤ Real.exp u + Real.exp (-u) := by
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  rw [Real.exp_neg]
  have hmul : (Real.exp u + (Real.exp u)⁻¹ - 2) * Real.exp u = (Real.exp u - 1) ^ 2 := by
    rw [sub_mul, add_mul, inv_mul_cancel₀ (ne_of_gt hpos)]
    ring
  nlinarith

lemma second_deriv_log_le {a₀ : ℝ} (ha₀ : 0 < a₀) {Φ Λ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΦ' : Differentiable ℂ (deriv Φ))
    (hΦ0 : Φ 0 = 1) (hΦne : ∀ ζ ∈ Strip.strip a₀, Φ ζ ≠ 0)
    (hΦ'im : (deriv Φ 0).im = 0)
    (hΛ : DifferentiableOn ℂ Λ (Strip.strip a₀))
    (hexp : ∀ ζ ∈ Strip.strip a₀, Complex.exp (Λ ζ) = Φ ζ) :
    (deriv (deriv Λ) 0).re ≤ (deriv (deriv Φ) 0).re ∧ DifferentiableAt ℂ (deriv Λ) 0 := by
  have hU_open : IsOpen (Strip.strip a₀) := isOpen_strip' a₀
  have h0_mem : (0 : ℂ) ∈ Strip.strip a₀ := by simp [Strip.strip, ha₀]
  have hU_nhds : Strip.strip a₀ ∈ 𝓝 (0 : ℂ) := hU_open.mem_nhds h0_mem
  have hprod : ∀ ζ ∈ Strip.strip a₀, Φ ζ * deriv Λ ζ = deriv Φ ζ := by
    intro ζ hζ
    have hΛ_at : DifferentiableAt ℂ Λ ζ := hΛ.differentiableAt (hU_open.mem_nhds hζ)
    have h1 : HasDerivAt (fun z => Complex.exp (Λ z)) (Complex.exp (Λ ζ) * deriv Λ ζ) ζ :=
      hΛ_at.hasDerivAt.cexp
    have heq : (fun z => Complex.exp (Λ z)) =ᶠ[𝓝 ζ] Φ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Strip.strip a₀, hU_open.mem_nhds hζ, hexp⟩
    have h2 : deriv (fun z => Complex.exp (Λ z)) ζ = deriv Φ ζ := heq.deriv_eq
    rw [h1.deriv, hexp ζ hζ] at h2
    exact h2
  have hderivΛ_eq : deriv Λ =ᶠ[𝓝 (0 : ℂ)] fun ζ => deriv Φ ζ / Φ ζ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Strip.strip a₀, hU_nhds, fun ζ hζ => ?_⟩
    exact eq_div_of_mul_eq (hΦne ζ hζ) (by rw [mul_comm]; exact hprod ζ hζ)
  have hderivΛ_at : DifferentiableAt ℂ (deriv Λ) 0 :=
    ((hΦ' 0).div (hΦ 0) (by rw [hΦ0]; exact one_ne_zero)).congr_of_eventuallyEq hderivΛ_eq
  have hderivΛ0 : deriv Λ 0 = deriv Φ 0 := by
    have h := hprod 0 h0_mem
    rwa [hΦ0, one_mul] at h
  have hprod_deriv : HasDerivAt (fun ζ => Φ ζ * deriv Λ ζ)
      (deriv Φ 0 * deriv Λ 0 + Φ 0 * deriv (deriv Λ) 0) 0 :=
    (hΦ 0).hasDerivAt.mul hderivΛ_at.hasDerivAt
  have hprod_ev : (fun ζ => Φ ζ * deriv Λ ζ) =ᶠ[𝓝 (0 : ℂ)] deriv Φ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Strip.strip a₀, hU_nhds, hprod⟩
  have hsecond : deriv Φ 0 * deriv Λ 0 + Φ 0 * deriv (deriv Λ) 0 = deriv (deriv Φ) 0 := by
    rw [← hprod_deriv.deriv, hprod_ev.deriv_eq]
  rw [hderivΛ0, hΦ0, one_mul] at hsecond
  have hre := congr_arg Complex.re hsecond
  simp only [Complex.add_re, Complex.mul_re, hΦ'im, mul_zero, sub_zero] at hre
  refine ⟨?_, hderivΛ_at⟩
  nlinarith [sq_nonneg (deriv Φ 0).re]


lemma deriv_deriv_const_mul_strip {a₀ : ℝ} (ha₀ : 0 < a₀) {Λ : ℂ → ℂ}
    (hΛ : DifferentiableOn ℂ Λ (Strip.strip a₀)) (h' : DifferentiableAt ℂ (deriv Λ) 0) (w : ℂ) :
    deriv (deriv fun ζ => w * Λ ζ) 0 = w * deriv (deriv Λ) 0 := by
  have hopen := isOpen_strip' a₀
  have h0 : Strip.strip a₀ ∈ 𝓝 (0 : ℂ) := hopen.mem_nhds (by simp [Strip.strip, ha₀])
  have h1 : (deriv fun ζ => w * Λ ζ) =ᶠ[𝓝 (0 : ℂ)] fun ζ => w * deriv Λ ζ := by
    filter_upwards [h0] with ζ hζ
    exact deriv_const_mul w (hΛ.differentiableAt (hopen.mem_nhds hζ))
  rw [h1.deriv_eq, deriv_const_mul w h']

/-- The exponential sums that belong to a probability `p` on finitely many real numbers `u i`. -/
def expSum {ι : Type*} [Fintype ι] (p u : ι → ℝ) (ζ : ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * Complex.exp ((u i : ℂ) * ζ)

lemma expSum_ofReal {ι : Type*} [Fintype ι] (p u : ι → ℝ) (x : ℝ) :
    expSum p u x = ((∑ i, p i * Real.exp (u i * x) : ℝ) : ℂ) := by
  simp [expSum]

lemma expSum_hasDerivAt {ι : Type*} [Fintype ι] (p u : ι → ℝ) (ζ : ℂ) :
    HasDerivAt (expSum p u) (∑ i, (p i : ℂ) * ((u i : ℂ) * Complex.exp ((u i : ℂ) * ζ))) ζ := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
  have h : HasDerivAt (fun z : ℂ => (u i : ℂ) * z) (u i : ℂ) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (u i : ℂ)
  simpa [mul_comm] using h.cexp

lemma deriv_expSum {ι : Type*} [Fintype ι] (p u : ι → ℝ) :
    deriv (expSum p u) = expSum (fun i => p i * u i) u := by
  funext ζ
  rw [(expSum_hasDerivAt p u ζ).deriv]
  simp [expSum, mul_assoc]

lemma expSum_differentiable {ι : Type*} [Fintype ι] (p u : ι → ℝ) : Differentiable ℂ (expSum p u) :=
  fun ζ => (expSum_hasDerivAt p u ζ).differentiableAt

lemma norm_expSum_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (u : ι → ℝ) (x y : ℝ) :
    ‖expSum p u (x + y * Complex.I)‖ ≤ ∑ i, p i * Real.exp (u i * x) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i), Complex.norm_exp]
  simp

lemma one_le_expSum {ι : Type*} [Fintype ι] {p u : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (heven : ∀ t : ℝ, ∑ i, p i * Real.exp (u i * -t) = ∑ i, p i * Real.exp (u i * t)) (x : ℝ) :
    1 ≤ ∑ i, p i * Real.exp (u i * x) := by
  have h : ∑ i, p i * 2 ≤ ∑ i, (p i * Real.exp (u i * x) + p i * Real.exp (u i * -x)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add, mul_neg]
    exact mul_le_mul_of_nonneg_left (exp_add_exp_neg_ge_two _) (hp i)
  rw [Finset.sum_add_distrib, heven, ← Finset.sum_mul, hsum] at h
  linarith

lemma expSum_le {ι : Type*} [Fintype ι] {p u : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {B : ℝ} (hu : ∀ i, |u i| ≤ B) (x : ℝ) : ∑ i, p i * Real.exp (u i * x) ≤ Real.exp (B * |x|) := by
  calc ∑ i, p i * Real.exp (u i * x) ≤ ∑ i, p i * Real.exp (B * |x|) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp i)
        calc u i * x ≤ |u i * x| := le_abs_self _
          _ = |u i| * |x| := abs_mul _ _
          _ ≤ B * |x| := mul_le_mul_of_nonneg_right (hu i) (abs_nonneg x)
    _ = Real.exp (B * |x|) := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **The growth of an exponential sum without zeros on a strip.** The hypothesis `hgrowth` is the
statement of `Strip.strip_growth` for the constant `c`. -/
theorem expSum_growth {ι : Type*} [Fintype ι] {p u : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) {a₀ c B W E x : ℝ} (ha₀ : 0 < a₀) (hW : 0 < W)
    (hgrowth : ∀ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Strip.strip a₀) → (∀ x : ℝ, (F x).im = 0) →
      (∀ x : ℝ, 0 ≤ (F x).re) → (∃ K : ℝ, ∀ x : ℝ, (F x).re ≤ K * (1 + |x|)) →
      (∀ x y : ℝ, |y| < a₀ → (F (x + y * Complex.I)).re ≤ (F x).re) → F 0 = 0 →
        ∀ x : ℝ, (F x).re ≤ x ^ 2 * Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re)
    (hu : ∀ i, |u i| ≤ B) (hne : ∀ ζ : ℂ, |ζ.im| < a₀ → expSum p u ζ ≠ 0)
    (heven : ∀ t : ℝ, ∑ i, p i * Real.exp (u i * -t) = ∑ i, p i * Real.exp (u i * t))
    (hE : ∑ i, p i * u i ^ 2 ≤ W * E) (hx : x ^ 2 * Real.exp (c * (1 + |x|)) * E ≤ 1) :
    ∑ i, p i * Real.exp (u i * x) ≤ Real.exp W := by
  have hone := one_le_expSum hp hsum heven
  have hdiff := expSum_differentiable p u
  have hdiff' : Differentiable ℂ (deriv (expSum p u)) := by
    rw [deriv_expSum]; exact expSum_differentiable _ _
  have h0 : expSum p u 0 = 1 := by simp [expSum, ← Complex.ofReal_sum, hsum]
  have hre : ∀ t : ℝ, (expSum p u t).re = ∑ i, p i * Real.exp (u i * t) := fun t => by
    rw [expSum_ofReal, Complex.ofReal_re]
  obtain ⟨Λ, hΛ, hΛ0, hΛexp, hΛreal⟩ := exists_strip_log ha₀ hdiff.differentiableOn h0 hne
    (fun t => ⟨by rw [hre]; linarith [hone t], by rw [expSum_ofReal, Complex.ofReal_im]⟩)
  have hreal : ∀ t : ℝ, (Λ t).re = Real.log (∑ i, p i * Real.exp (u i * t)) := fun t => by
    rw [hΛreal, hre, Complex.ofReal_re]
  have hF : ∀ z : ℂ, (((W⁻¹ : ℝ) : ℂ) * z).re = W⁻¹ * z.re := fun z => by simp
  have hWi : 0 < W⁻¹ := inv_pos.2 hW
  have key := hgrowth (fun ζ => ((W⁻¹ : ℝ) : ℂ) * Λ ζ) (hΛ.const_mul _)
    (fun t => by simp [hΛreal]) (fun t => ?_) ⟨W⁻¹ * B, fun t => ?_⟩ (fun t y hy => ?_)
    (by simp [hΛ0]) x
  · have hsec := second_deriv_log_le ha₀ hdiff hdiff' h0 hne ?_ hΛ hΛexp
    · have hdd := deriv_deriv_const_mul_strip ha₀ hΛ hsec.2 ((W⁻¹ : ℝ) : ℂ)
      rw [hdd, hF, hF, hreal] at key
      have hd2 : (deriv (deriv (expSum p u)) 0).re = ∑ i, p i * u i ^ 2 := by
        rw [deriv_expSum, deriv_expSum]
        simp only [expSum, mul_zero, Complex.exp_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hd2] at hsec
      have h1 : W⁻¹ * (deriv (deriv Λ) 0).re ≤ E := by
        rw [inv_mul_le_iff₀ hW]; exact hsec.1.trans hE
      have h2 : W⁻¹ * Real.log (∑ i, p i * Real.exp (u i * x)) ≤ 1 :=
        key.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hx)
      rw [inv_mul_le_iff₀ hW, mul_one] at h2
      exact (Real.log_le_iff_le_exp (by linarith [hone x])).1 h2
    · rw [deriv_expSum]
      simp [expSum, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  · rw [hF, hreal]
    exact mul_nonneg hWi.le (Real.log_nonneg (hone t))
  · rw [hF, hreal, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hWi.le
    have hB : B * |t| ≤ B * (1 + |t|) := by
      rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
      · simp at hsum
      · nlinarith [(abs_nonneg _).trans (hu i)]
    refine le_trans ?_ hB
    rw [Real.log_le_iff_le_exp (by linarith [hone t])]
    exact expSum_le hp hsum hu t
  · rw [hF, hF]
    refine mul_le_mul_of_nonneg_left ?_ hWi.le
    have hmem : (t : ℂ) + y * Complex.I ∈ Strip.strip a₀ := by simpa [Strip.strip] using hy
    have hpos : 0 < ∑ i, p i * Real.exp (u i * t) := by linarith [hone t]
    rw [hreal, ← Real.exp_le_exp, Real.exp_log hpos, ← Complex.norm_exp, hΛexp _ hmem]
    exact norm_expSum_le hp u t y

end StripLog

end HeisenbergDyson.Tilt
