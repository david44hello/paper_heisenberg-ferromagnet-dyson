-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# Averages over the unit sphere of `ℝ³`

The projection of the uniform law of the unit sphere to an axis is uniform on `[-1, 1]`, in the form of
moments and of exponential moments. The proof computes `∫ (w · x) ^ k exp (-|x| ^ 2) dx` over `ℝ³` in
two ways: in polar coordinates and as a product of three integrals over the line.
-/

noncomputable section
open scoped BigOperators Topology
open MeasureTheory Set Metric Real

namespace HeisenbergDyson.Sphere

/-- Euclidean space of dimension three. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `∫ r ^ k exp (-r ^ 2)` over the positive half-line. -/
def halfMoment (k : ℕ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2)

lemma halfMoment_eq (k : ℕ) : halfMoment k = 1 / 2 * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k : ℝ)) (by norm_num)
    (by have := k.cast_nonneg (α := ℝ); linarith)
  rw [← h, halfMoment]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_natCast]
  norm_num

lemma halfMoment_pos (k : ℕ) : 0 < halfMoment k := by
  rw [halfMoment_eq]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
  positivity

lemma halfMoment_add_two (k : ℕ) : halfMoment (k + 2) = ((k : ℝ) + 1) / 2 * halfMoment k := by
  rw [halfMoment_eq, halfMoment_eq]
  have h : (((k + 2 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 := by push_cast; ring
  rw [h, Real.Gamma_add_one (by positivity)]
  ring

/-- `∫ t ^ k exp (-t ^ 2)` over the line. -/
lemma line_moment (k : ℕ) :
    ∫ t : ℝ, t ^ k * Real.exp (-t ^ 2) = (1 + (-1) ^ k) * halfMoment k := by
  rcases Nat.even_or_odd k with hk | hk
  · have h := integral_comp_abs (f := fun t : ℝ => t ^ k * Real.exp (-t ^ 2))
    simp only [hk.pow_abs, sq_abs] at h
    rw [h, hk.neg_one_pow, halfMoment]
    norm_num
  · have h := integral_neg_eq_self (fun t : ℝ => t ^ k * Real.exp (-t ^ 2)) volume
    simp only [hk.neg_pow, neg_sq, neg_mul, integral_neg] at h
    rw [hk.neg_one_pow]
    linarith

/-- The integral over `ℝ³` as a product of three integrals over the line. -/
lemma space_moment (k : ℕ) :
    ∫ x : E3, x 2 ^ k * Real.exp (-‖x‖ ^ 2) = π * ((1 + (-1) ^ k) * halfMoment k) := by
  have h1 : ∫ x : E3, x 2 ^ k * Real.exp (-‖x‖ ^ 2) =
      ∫ x : Fin 3 → ℝ, ∏ i, (if i = 2 then x i ^ k else 1) * Real.exp (-x i ^ 2) := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      (g := fun x : Fin 3 → ℝ => ∏ i, (if i = 2 then x i ^ k else 1) * Real.exp (-x i ^ 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.prod_mul_distrib,
      Fin.sum_univ_three, Fin.prod_univ_three, neg_add, Real.exp_add]
    simp
  rw [h1, integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (f := fun (i : Fin 3) (t : ℝ) => (if i = 2 then t ^ k else 1) * Real.exp (-t ^ 2)),
    Fin.prod_univ_three]
  have h2 : ∫ t : ℝ, Real.exp (-t ^ 2) = √π := by
    have := integral_gaussian 1
    simpa using this
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false, if_true,
    one_mul, h2, line_moment]
  rw [Real.mul_self_sqrt pi_pos.le]

/-- A unit vector as the image of the third axis under a linear isometry. -/
lemma exists_isometry {u : E3} (hu : ‖u‖ = 1) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, Q (EuclideanSpace.single 2 1) = u :=
  ⟨(Submodule.span ℝ {EuclideanSpace.single 2 1 - u})ᗮ.reflection,
    Submodule.reflection_sub (by simp [hu])⟩

lemma space_moment_unit {u : E3} (hu : ‖u‖ = 1) (k : ℕ) :
    ∫ x : E3, inner ℝ u x ^ k * Real.exp (-‖x‖ ^ 2) = π * ((1 + (-1) ^ k) * halfMoment k) := by
  obtain ⟨Q, hQ⟩ := exists_isometry hu
  rw [← space_moment k, ← Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← hQ, Q.inner_map_map, Q.norm_map]
  simp [EuclideanSpace.inner_single_left]

/-- The surface measure of the unit sphere. -/
abbrev surface : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere

/-- Polar coordinates. -/
lemma polar_moment (u : E3) (k : ℕ) :
    ∫ x : E3, inner ℝ u x ^ k * Real.exp (-‖x‖ ^ 2) =
      (∫ n : sphere (0 : E3) 1, inner ℝ u n ^ k ∂surface) * halfMoment (k + 2) := by
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp
  calc
    _ = ∫ x : ({(0)}ᶜ : Set E3), inner ℝ u x.1 ^ k * Real.exp (-‖x.1‖ ^ 2)
          ∂((volume : Measure E3).comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        fun x : E3 => inner ℝ u x ^ k * Real.exp (-‖x‖ ^ 2), restrict_compl_singleton]
    _ = ∫ p, (inner ℝ u (p.1 : E3) ^ k) * ((p.2 : ℝ) ^ k * Real.exp (-(p.2 : ℝ) ^ 2))
          ∂(surface.prod (.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
      rw [← (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 x.2
      simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
        inner_smul_right]
      rw [← mul_assoc, ← mul_pow, mul_right_comm, inv_mul_cancel₀ hx, one_mul]
    _ = _ := by
      rw [integral_prod_mul (μ := surface) (fun n : sphere (0 : E3) 1 => inner ℝ u (n : E3) ^ k)
        (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2)), hdim]
      congr 1
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
        integral_subtype_comap measurableSet_Ioi
          fun a : ℝ => Real.toNNReal (a ^ 2) • (a ^ k * Real.exp (-a ^ 2)), halfMoment]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
      ring

lemma sphere_moment_unit {u : E3} (hu : ‖u‖ = 1) (k : ℕ) :
    ∫ n : sphere (0 : E3) 1, inner ℝ u n ^ k ∂surface = 2 * π * (1 + (-1) ^ k) / (k + 1) := by
  have h := (polar_moment u k).symm.trans (space_moment_unit hu k)
  rw [halfMoment_add_two] at h
  have h1 := halfMoment_pos k
  have h2 : (0 : ℝ) < k + 1 := by positivity
  rw [eq_div_iff h2.ne']
  apply mul_right_cancel₀ (b := halfMoment k / 2) (by positivity)
  linear_combination h

lemma interval_moment (k : ℕ) :
    ∫ y in (-1 : ℝ)..1, y ^ k = (1 + (-1) ^ k) / (k + 1) := by
  rw [integral_pow]
  ring

lemma surface_univ : surface.real univ = 4 * π := by
  have h := sphere_moment_unit (u := EuclideanSpace.single 2 1) (by simp) 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Nat.cast_zero] at h
  rw [h]
  ring

lemma sphereAverage_eq (f : E3 → ℝ) :
    sphereAverage f = (4 * π)⁻¹ * ∫ n : sphere (0 : E3) 1, f n ∂surface := by
  rw [sphereAverage, average_eq, surface_univ, smul_eq_mul]

/-- **The moments of a component of a uniform point of the sphere.** -/
theorem sphereAverage_inner_pow (w : E3) (k : ℕ) :
    sphereAverage (fun v => inner ℝ w v ^ k) = ‖w‖ ^ k * (1 / 2 * ∫ y in (-1 : ℝ)..1, y ^ k) := by
  obtain ⟨u, hu, hw⟩ : ∃ u : E3, ‖u‖ = 1 ∧ w = ‖w‖ • u := by
    by_cases h : w = 0
    · exact ⟨EuclideanSpace.single 2 1, by simp, by simp [h]⟩
    · have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h
      exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1],
        by rw [smul_smul, mul_inv_cancel₀ h1, one_smul]⟩
  have h1 (v : E3) : inner ℝ w v ^ k = ‖w‖ ^ k * inner ℝ u v ^ k := by
    conv_lhs => rw [hw, inner_smul_left, RCLike.conj_to_real, mul_pow]
  simp only [h1]
  rw [sphereAverage_eq, integral_const_mul, sphere_moment_unit hu, interval_moment]
  field_simp
  ring

/-! ### Exponential moments -/

lemma integrable_surface {f : sphere (0 : E3) 1 → ℝ} (hf : Continuous f) : Integrable f surface :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The exponential series under the average. -/
theorem sphereAverage_exp_hasSum {a g : E3 → ℝ} (ha : Continuous a) (hg : Continuous g) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * sphereAverage fun v => a v ^ k * g v)
      (sphereAverage fun v => Real.exp (a v) * g v) := by
  have hc : Continuous fun n : sphere (0 : E3) 1 => a n := ha.comp continuous_subtype_val
  have hgc : Continuous fun n : sphere (0 : E3) 1 => g n := hg.comp continuous_subtype_val
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  have h1 : HasSum (fun k : ℕ => ∫ n : sphere (0 : E3) 1, (k.factorial : ℝ)⁻¹ * (a n ^ k * g n)
      ∂surface) (∫ n : sphere (0 : E3) 1, Real.exp (a n) * g n ∂surface) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k _ => (k.factorial : ℝ)⁻¹ * (A ^ k * B)) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (continuous_const.mul ((hc.pow k).mul hgc)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity)]
      have h2 := hA n (mem_univ _)
      have h3 := hB n (mem_univ _)
      have h4 : 0 ≤ A := (norm_nonneg _).trans h2
      gcongr
    · refine Filter.Eventually.of_forall fun n => ?_
      have := (Real.summable_pow_div_factorial A).mul_right B
      refine this.congr fun k => ?_
      ring
    · exact integrable_const _
    · refine Filter.Eventually.of_forall fun n => ?_
      have h2 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (a n)).mul_right (g n)
      rw [← Real.exp_eq_exp_ℝ] at h2
      refine h2.congr_fun fun k => ?_
      ring
  simp only [sphereAverage_eq]
  refine (h1.mul_left (4 * π)⁻¹).congr_fun fun k => ?_
  rw [integral_const_mul]
  ring

/-- **The exponential moments of a component.** -/
theorem sphereAverage_exp (w : E3) :
    sphereAverage (fun v => Real.exp (inner ℝ w v)) =
      1 / 2 * ∫ y in (-1 : ℝ)..1, Real.exp (‖w‖ * y) := by
  have h1 := sphereAverage_exp_hasSum (a := fun v => inner ℝ w v) (g := fun _ => 1)
    (by fun_prop) (by fun_prop)
  simp only [mul_one, sphereAverage_inner_pow] at h1
  have h2 : HasSum (fun k : ℕ => ∫ y in (-1 : ℝ)..1, (k.factorial : ℝ)⁻¹ * (‖w‖ * y) ^ k)
      (∫ y in (-1 : ℝ)..1, Real.exp (‖w‖ * y)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (k.factorial : ℝ)⁻¹ * ‖w‖ ^ k) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ => (k.factorial : ℝ)⁻¹ * (‖w‖ * y) ^ k).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y hy => ?_
      rw [uIoc_of_le (by norm_num)] at hy
      have h3 : |y| ≤ 1 := abs_le.2 ⟨hy.1.le, hy.2⟩
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), norm_mul, norm_norm,
        Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) h3
    · refine Filter.Eventually.of_forall fun y _ => ?_
      refine (Real.summable_pow_div_factorial ‖w‖).congr fun k => ?_
      ring
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun y _ => ?_
      have h2 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖w‖ * y)
      rw [← Real.exp_eq_exp_ℝ] at h2
      refine h2.congr_fun fun k => ?_
      ring
  refine h1.unique ((h2.mul_left (1 / 2)).congr_fun fun k => ?_)
  rw [intervalIntegral.integral_const_mul]
  simp only [mul_pow, intervalIntegral.integral_const_mul]
  ring

lemma sphereAverage_abs_le {f : E3 → ℝ} (hf : Continuous f) {g : E3 → ℝ} (hg : Continuous g)
    (h : ∀ v : E3, ‖v‖ = 1 → |f v| ≤ g v) : |sphereAverage f| ≤ sphereAverage g := by
  rw [sphereAverage_eq, sphereAverage_eq, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_surface (hg.comp continuous_subtype_val)) ?_
  exact Filter.Eventually.of_forall fun n => h n (mem_sphere_zero_iff_norm.1 n.2)

lemma sphereAverage_const_mul (c : ℝ) (f : E3 → ℝ) :
    sphereAverage (fun v => c * f v) = c * sphereAverage f := by
  rw [sphereAverage_eq, sphereAverage_eq, integral_const_mul]
  ring

end HeisenbergDyson.Sphere
