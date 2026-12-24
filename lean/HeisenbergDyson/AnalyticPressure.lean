-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PressureLimit
public import HeisenbergDyson.DiscLimit
public import HeisenbergDyson.HoloLog

@[expose] public section

/-!
# Theorem 1.3 (1): the pressure is analytic in positive fields

The partition polynomials of the cubes have no zeros in the unit disc, so their logarithms per site
are holomorphic there with one bound on the real parts, and they converge on `(0, 1)`. The limit is
holomorphic on the disc. This gives the analyticity of the pressure for `h > 0` and the holomorphic
extension of the magnetization as a function of `z = exp (-β h)`.
-/

noncomputable section
open scoped Classical BigOperators NNReal Topology
open Filter HeisenbergFerromagnet Metric
open HeisenbergDyson.LeeYang HeisenbergDyson.Ground

namespace HeisenbergDyson.Main

section Poly
variable {X : Type} [Fintype X]

lemma partitionPoly_differentiable (ℓ : ℕ) (c : X → X → ℝ≥0) :
    Differentiable ℂ (partitionPoly ℓ c) := by
  unfold partitionPoly
  fun_prop

lemma partitionPoly_norm_le (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖partitionPoly ℓ c z‖ ≤ ((ℓ : ℝ) + 1) ^ Fintype.card X := by
  refine le_trans ?_ (realPoly_le ℓ c one_pos le_rfl)
  unfold partitionPoly realPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (diag_exp_pos ℓ c k), norm_pow,
    one_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (diag_exp_pos ℓ c k).le

/-- The holomorphic logarithm of the partition polynomial. -/
lemma poly_log (ℓ : ℕ) (c : X → X → ℝ≥0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ Fintype.card X * Real.log ((ℓ : ℝ) + 1)) ∧
      ∀ x : ℝ, 0 ≤ x → x < 1 → g x = (Real.log (realPoly ℓ c x) : ℂ) := by
  obtain ⟨g, hg, hg0, hexp⟩ := Disc.exists_log (partitionPoly_differentiable ℓ c).differentiableOn
    (partitionPoly_zero ℓ c) fun z hz => partitionPoly_ne_zero ℓ c (mem_ball_zero_iff.mp hz)
  refine ⟨g, hg, hg0, fun z hz => ?_, fun x hx hx1 => ?_⟩
  · have h1 : Real.exp (g z).re ≤ ((ℓ : ℝ) + 1) ^ Fintype.card X := by
      rw [← Complex.norm_exp, hexp z hz]
      exact partitionPoly_norm_le ℓ c (mem_ball_zero_iff.mp hz).le
    rw [← Real.log_pow]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  · exact Disc.log_real hg hg0 hexp
      (fun t ht _ => ⟨realPoly_pos ℓ c ht, partitionPoly_ofReal ℓ c t⟩) hx hx1

end Poly

variable {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ}

/-- The logarithm of the partition polynomial per site has a holomorphic limit on the unit disc. -/
theorem siteLog_holomorphic (β : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ G 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, (G z).re ≤ Real.log ((C.S_twice : ℝ) + 1)) ∧
      ∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ) := by
  choose g hg hg0 hre hreal using fun N : ℕ =>
    poly_log C.S_twice (fun x y : cube d N => pairWeight C β x y)
  have hcard (N : ℕ) : (0 : ℝ) < (cube d N).card := by exact_mod_cast card_cube_pos d N
  let f : ℕ → ℂ → ℂ := fun N z => (((cube d N).card : ℝ)⁻¹ : ℂ) * g N z
  have hf0 (N : ℕ) : f N 0 = 0 := by simp [f, hg0]
  have hfre (N : ℕ) : ∀ z ∈ ball (0 : ℂ) 1, (f N z).re ≤ Real.log ((C.S_twice : ℝ) + 1) := by
    intro z hz
    have h1 := hre N z hz
    rw [Fintype.card_coe] at h1
    have h2 : (f N z).re = ((cube d N).card : ℝ)⁻¹ * (g N z).re := by
      simp only [f, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [h2, inv_mul_le_iff₀ (hcard N)]
    exact h1
  have hflim : ∀ x : ℝ, 0 < x → x < 1 →
      Tendsto (fun N => f N x) atTop (𝓝 (siteLog C β x : ℂ)) := by
    intro x hx hx1
    refine ((Complex.continuous_ofReal.tendsto _).comp
      (siteLog_tendsto C β hx hx1.le)).congr fun N => ?_
    simp only [Function.comp_apply, f, hreal N x hx.le hx1]
    rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rfl
  have hM : 0 < Real.log ((C.S_twice : ℝ) + 1) := by
    apply Real.log_pos
    have : (0 : ℝ) < C.S_twice := by exact_mod_cast C.hS_pos
    linarith
  obtain ⟨G, hG, hlim⟩ := Disc.holomorphic_limit hM (fun N => (hg N).const_mul _) hf0 hfre
    fun x hx hx1 => ⟨_, hflim x hx hx1⟩
  have hx_mem {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact hx1
  refine ⟨G, hG, ?_, fun z hz => ?_, fun x hx hx1 => ?_⟩
  · refine tendsto_nhds_unique (hlim 0 (mem_ball_self one_pos)) ?_
    exact tendsto_const_nhds.congr fun N => (hf0 N).symm
  · exact le_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hlim z hz)) fun N => hfre N z hz
  · exact tendsto_nhds_unique (hlim x (hx_mem hx hx1)) (hflim x hx hx1)

/-- The holomorphic function of the field whose real part on the positive axis is the pressure. -/
def complexPressure (G : ℂ → ℂ) (β : ℝ) (w : ℂ) : ℂ :=
  -C.e₀ + C.spin * w + (β : ℂ)⁻¹ * G (Complex.exp (-β * w))

lemma exp_mem_ball (hβ : 0 < β) {w : ℂ} (hw : 0 < w.re) :
    Complex.exp (-β * w) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp]
  apply Real.exp_lt_one_iff.mpr
  have : (-(β : ℂ) * w).re = -(β * w.re) := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  rw [this]
  exact neg_lt_zero.mpr (mul_pos hβ hw)

lemma complexPressure_hasDerivAt {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hβ : 0 < β)
    {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (complexPressure C G β)
      (C.spin - Complex.exp (-β * w) * deriv G (Complex.exp (-β * w))) w := by
  have hz := exp_mem_ball hβ hw
  have h1 : HasDerivAt G (deriv G (Complex.exp (-β * w))) (Complex.exp (-β * w)) :=
    ((hG _ hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => -(β : ℂ) * w) (-(β : ℂ)) w := by
    simpa using (hasDerivAt_id w).const_mul (-(β : ℂ))
  have h3 := (h1.comp w h2.cexp).const_mul (β : ℂ)⁻¹
  have h4 : HasDerivAt (fun w : ℂ => -(C.e₀ : ℂ) + C.spin * w) (C.spin : ℂ) w := by
    simpa using ((hasDerivAt_id w).const_mul (C.spin : ℂ)).const_add (-(C.e₀ : ℂ))
  have h5 := h4.add h3
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have h6 : (C.spin : ℂ) + (β : ℂ)⁻¹ * (deriv G (Complex.exp (-β * w)) *
      (Complex.exp (-β * w) * -(β : ℂ))) =
        C.spin - Complex.exp (-β * w) * deriv G (Complex.exp (-β * w)) := by
    linear_combination (-(deriv G (Complex.exp (-β * w)) * Complex.exp (-β * w))) *
      inv_mul_cancel₀ hβ'
  rw [← h6]
  exact h5

/-- **Theorem 1.3 (1).** -/
theorem analyticity : Analyticity C := by
  intro β hβ
  obtain ⟨G, hG, _, _, hreal⟩ := siteLog_holomorphic C β
  have hval : ∀ h : ℝ, 0 < h → complexPressure C G β h = (pressure C β h : ℂ) := by
    intro h hh
    have hz1 : fugacity β h < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1 : Complex.exp (-(β : ℂ) * h) = ((fugacity β h : ℝ) : ℂ) := by
      rw [fugacity]
      push_cast
      rfl
    rw [complexPressure, h1, hreal (fugacity β h) (Real.exp_pos _) hz1, pressure_eq C hβ hh.le]
    push_cast
    rfl
  constructor
  · intro h hh
    have hh' : (0 : ℝ) < h := hh
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : AnalyticAt ℂ (complexPressure C G β) (h : ℂ) := by
      apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
      · intro w hw
        exact (complexPressure_hasDerivAt C hG hβ hw).differentiableAt.differentiableWithinAt
      · exact hopen.mem_nhds (by simpa using hh')
    have h2 : AnalyticAt ℝ (fun x : ℝ => complexPressure C G β (x : ℂ)) h :=
      AnalyticAt.comp (g := complexPressure C G β) (f := fun x : ℝ => (x : ℂ))
        h1.restrictScalars (Complex.ofRealCLM.analyticAt h)
    have h3 : AnalyticAt ℝ (fun x : ℝ => (complexPressure C G β (x : ℂ)).re) h :=
      (Complex.reCLM.analyticAt _).comp h2
    refine h3.congr ?_
    filter_upwards [lt_mem_nhds hh'] with x hx
    rw [hval x hx, Complex.ofReal_re]
  · refine ⟨fun z => C.spin - z * deriv G z, ?_, ?_⟩
    · exact (differentiableOn_const _).sub (differentiableOn_id.mul (hG.deriv isOpen_ball))
    · intro h hh
      have h1 : HasDerivAt (fun x : ℝ => complexPressure C G β (x : ℂ)) _ h :=
        (complexPressure_hasDerivAt C hG hβ (w := (h : ℂ)) (by simpa using hh)).comp_ofReal
      have h2 : (fun x : ℝ => complexPressure C G β (x : ℂ)) =ᶠ[𝓝 h]
          fun x => (pressure C β x : ℂ) := by
        filter_upwards [lt_mem_nhds hh] with x hx using hval x hx
      have h3 : HasDerivAt (fun x : ℝ => (pressure C β x : ℂ)) _ h :=
        h1.congr_of_eventuallyEq h2.symm
      have h4 : HasDerivAt (pressure C β)
          (C.spin - Complex.exp (-β * h) * deriv G (Complex.exp (-β * h))).re h := by
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt h h3
      have h5 := h3.unique h4.ofReal_comp
      have h6 : ((fugacity β h : ℝ) : ℂ) = Complex.exp (-β * h) := by
        rw [fugacity]
        push_cast
        rfl
      change (C.spin : ℂ) - (fugacity β h : ℂ) * deriv G (fugacity β h : ℂ) = _
      rw [h6, h4.deriv]
      exact h5

end HeisenbergDyson.Main
