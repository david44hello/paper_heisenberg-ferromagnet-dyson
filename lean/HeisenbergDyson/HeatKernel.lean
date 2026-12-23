-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import HeisenbergFerromagnet.Core.Basic

@[expose] public section

/-!
# The heat kernel of the one-magnon walk

`siteKernel C t` is the transition kernel at the time `t` of the walk on `ℤ^d` that jumps by `v` at
the rate `S J(v)`, written as a Fourier integral. It solves the heat equation, it is a probability
kernel.
-/

noncomputable section
open scoped BigOperators Topology
open MeasureTheory HeisenbergFerromagnet

namespace HeisenbergDyson.Heat

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The heat kernel from `0` to `y` at the time `t`. -/
def siteKernel (t : ℝ) (y : Fin d → ℤ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ k in brillouinZone d,
    Real.exp (-t * C.dispersion k) * Real.cos (∑ j : Fin d, k j * (y j : ℝ))

private lemma brillouinZone_compact :
    IsCompact (brillouinZone d) := by
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma brillouinZone_volume_real :
    (volume (brillouinZone d)).toReal = (2 * Real.pi) ^ d := by
  have hv : volume (brillouinZone d) = (ENNReal.ofReal (2 * Real.pi)) ^ d := by
    unfold brillouinZone
    rw [volume_pi_pi]
    simp [Real.volume_Icc, ← two_mul]
  rw [hv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * Real.pi by positivity)]

private lemma siteKernel_zero_origin : siteKernel C 0 0 = 1 := by
  have hi : (∫ k in brillouinZone d, (1 : ℝ)) = (2 * Real.pi) ^ d := by
    rw [integral_const]
    change ((volume.restrict (brillouinZone d)) Set.univ).toReal * 1 =
      (2 * Real.pi) ^ d
    simpa only [Measure.restrict_apply_univ, mul_one] using
      (brillouinZone_volume_real (d := d))
  have hp : (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
  unfold siteKernel
  simp only [neg_zero, zero_mul, Real.exp_zero, Pi.zero_apply, Int.cast_zero,
    mul_zero, Finset.sum_const_zero, Real.cos_zero, one_mul]
  rw [hi]
  exact inv_mul_cancel₀ hp

private lemma integral_lattice_exp_eq_zero (m : ℤ) (hm : m ≠ 0) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (Complex.I * (x : ℂ) * (m : ℂ))) = 0 := by
  have hc : (m : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have hp :
      ((m : ℂ) * Complex.I) * (Real.pi : ℂ) =
        (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hn :
      ((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ) =
        -(((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hsin :
      Complex.sin (((m : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hends :
      Complex.exp (((m : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
    rw [hp, hn]
    simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      hsin, neg_zero, zero_mul, add_zero]
  have heq :
      (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (m : ℂ))) =
        (fun x : ℝ => Complex.exp (((m : ℂ) * Complex.I) * (x : ℂ))) := by
    funext x
    congr 1
    ring
  have hcast (x : ℝ) :
      HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hd (x : ℝ) :
      HasDerivAt
        (fun u : ℝ =>
          Complex.exp (((m : ℂ) * Complex.I) * (u : ℂ)) /
            ((m : ℂ) * Complex.I))
        (Complex.exp (((m : ℂ) * Complex.I) * (x : ℂ))) x := by
    first
    | simpa [hc] using
        (((hcast x).const_mul ((m : ℂ) * Complex.I)).cexp.div_const
          ((m : ℂ) * Complex.I))
    | simpa [hc] using
        ((((hasDerivAt_id (x : ℂ)).const_mul ((m : ℂ) * Complex.I)).cexp.div_const
          ((m : ℂ) * Complex.I)).comp_ofReal)
  have hint :
      IntervalIntegrable
        (fun x : ℝ => Complex.exp (((m : ℂ) * Complex.I) * (x : ℂ)))
        volume (-Real.pi) Real.pi := by
    have hcont : Continuous
        (fun x : ℝ => Complex.exp (((m : ℂ) * Complex.I) * (x : ℂ))) := by
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le
      (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  rw [heq]
  calc
    (∫ x in -Real.pi..Real.pi,
        Complex.exp (((m : ℂ) * Complex.I) * (x : ℂ))) =
        Complex.exp (((m : ℂ) * Complex.I) * (Real.pi : ℂ)) /
            ((m : ℂ) * Complex.I) -
          Complex.exp (((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) /
            ((m : ℂ) * Complex.I) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hint
    _ = 0 := by rw [hends, sub_self]

private lemma lattice_exp_eq_prod (y : Fin d → ℤ) (k : Fin d → ℝ) :
    Complex.exp (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ)) =
      ∏ j : Fin d, Complex.exp (Complex.I * (k j : ℂ) * (y j : ℂ)) := by
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma lattice_exp_indicator_eq_prod (y : Fin d → ℤ) (k : Fin d → ℝ) :
    (brillouinZone d).indicator
        (fun k => Complex.exp
          (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ))) k =
      ∏ j : Fin d,
        (Set.Icc (-Real.pi) Real.pi).indicator
          (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (y j : ℂ))) (k j) := by
  classical
  by_cases hk : k ∈ brillouinZone d
  · rw [Set.indicator_of_mem hk, lattice_exp_eq_prod y k]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Set.indicator_of_mem (hk j (Set.mem_univ j))]
  · obtain ⟨j, hj⟩ :
        ∃ j : Fin d, k j ∉ Set.Icc (-Real.pi) Real.pi := by
      by_contra h
      apply hk
      intro j _
      by_contra hj
      exact h ⟨j, hj⟩
    rw [Set.indicator_of_notMem hk]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact Set.indicator_of_notMem hj _

private lemma integral_lattice_exp_factor (y : Fin d → ℤ) :
    (∫ k in brillouinZone d,
      Complex.exp (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ))) =
      ∏ j : Fin d, ∫ x in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (x : ℂ) * (y j : ℂ)) := by
  classical
  rw [← integral_indicator (brillouinZone_compact (d := d)).measurableSet]
  calc
    _ = ∫ k : Fin d → ℝ, ∏ j : Fin d,
        (Set.Icc (-Real.pi) Real.pi).indicator
          (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (y j : ℂ))) (k j) :=
      integral_congr_ae
        (Filter.Eventually.of_forall (lattice_exp_indicator_eq_prod y))
    _ = ∏ j : Fin d, ∫ x : ℝ,
        (Set.Icc (-Real.pi) Real.pi).indicator
          (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (y j : ℂ))) x :=
      integral_fintype_prod_volume_eq_prod _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      exact integral_indicator measurableSet_Icc

private lemma integrable_lattice_exp (y : Fin d → ℤ) :
    Integrable
      (fun k : Fin d → ℝ =>
        Complex.exp (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ)))
      (volume.restrict (brillouinZone d)) := by
  letI : IsFiniteMeasure (volume.restrict (brillouinZone d)) :=
    ⟨by
      simpa only [Measure.restrict_apply_univ] using
        (brillouinZone_compact (d := d)).measure_lt_top (μ := volume)⟩
  have hc : Continuous
      (fun k : Fin d → ℝ =>
        Complex.exp (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ))) := by
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun k => by
    simp [Complex.norm_exp, Complex.mul_re]

private lemma integral_lattice_cos_eq_zero (y : Fin d → ℤ) (hy : y ≠ 0) :
    (∫ k in brillouinZone d,
      Real.cos (∑ j : Fin d, k j * (y j : ℝ))) = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin d, y j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  have hz :
      (∫ k in brillouinZone d,
        Complex.exp (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ))) = 0 := by
    rw [integral_lattice_exp_factor y]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (integral_lattice_exp_eq_zero (y j) hj)
  have hr := integral_re (integrable_lattice_exp y)
  have hre :
      (∫ k in brillouinZone d,
        Complex.exp (Complex.I * ((∑ j : Fin d, k j * (y j : ℝ) : ℝ) : ℂ))).re =
      ∫ k in brillouinZone d, Real.cos (∑ j : Fin d, k j * (y j : ℝ)) := by
    first
    | simpa [Complex.exp_re] using hr
    | simpa [Complex.exp_re] using hr.symm
  simpa only [hz, Complex.zero_re] using hre.symm

private lemma mem_support_neg (v : Fin d → ℤ) :
    -v ∈ C.support ↔ v ∈ C.support := by
  simp only [C.hJ_support, C.hJ_symm]

private lemma sum_support_neg (f : (Fin d → ℤ) → ℝ) :
    (∑ v ∈ C.support, f (-v)) = ∑ v ∈ C.support, f v := by
  classical
  refine Finset.sum_bij (fun v _ => -v) ?_ ?_ ?_ ?_
  · intro v hv
    exact (mem_support_neg C v).mpr hv
  · intro a ha b hb hab
    exact neg_injective hab
  · intro b hb
    exact ⟨-b, (mem_support_neg C b).mpr hb, neg_neg b⟩
  · intro v hv
    rfl

private lemma generator_cos_identity (k : Fin d → ℝ) (y : Fin d → ℤ) :
    C.spin * ∑ v ∈ C.support, C.J v *
        (Real.cos (∑ j : Fin d, k j * ((y + v) j : ℝ)) -
          Real.cos (∑ j : Fin d, k j * (y j : ℝ))) =
      -C.dispersion k * Real.cos (∑ j : Fin d, k j * (y j : ℝ)) := by
  classical
  let a : ℝ := ∑ j : Fin d, k j * (y j : ℝ)
  let b : (Fin d → ℤ) → ℝ := fun v => ∑ j : Fin d, k j * (v j : ℝ)
  have hadd (v : Fin d → ℤ) :
      (∑ j : Fin d, k j * ((y + v) j : ℝ)) = a + b v := by
    simp only [a, b, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  have hneg (v : Fin d → ℤ) : b (-v) = -b v := by
    simp only [b, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  have hsin : (∑ v ∈ C.support, C.J v * Real.sin (b v)) = 0 := by
    have h := sum_support_neg C (fun v => C.J v * Real.sin (b v))
    simp only [C.hJ_symm, hneg, Real.sin_neg, mul_neg,
      Finset.sum_neg_distrib] at h
    linarith
  have hsum :
      (∑ v ∈ C.support, C.J v * (Real.cos (a + b v) - Real.cos a)) =
        -(∑ v ∈ C.support, C.J v * (1 - Real.cos (b v))) * Real.cos a := by
    calc
      _ = ∑ v ∈ C.support,
          (-(C.J v * (1 - Real.cos (b v))) * Real.cos a -
            (C.J v * Real.sin (b v)) * Real.sin a) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Real.cos_add]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_neg_distrib, hsin]
        ring
  change C.spin * (∑ v ∈ C.support,
      C.J v * (Real.cos (∑ j : Fin d, k j * ((y + v) j : ℝ)) - Real.cos a)) =
    -(C.spin * ∑ v ∈ C.support, C.J v * (1 - Real.cos (b v))) * Real.cos a
  simp_rw [hadd]
  rw [hsum]
  ring

private lemma dispersion_continuous : Continuous C.dispersion := by
  unfold FiniteRangeCoupling.dispersion
  fun_prop

private lemma integrableOn_brillouinZone {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn f (brillouinZone d) := by
  exact hf.continuousOn.integrableOn_compact (brillouinZone_compact (d := d))

private lemma kernel_integrable (t : ℝ) (y : Fin d → ℤ) :
    IntegrableOn
      (fun k => Real.exp (-t * C.dispersion k) *
        Real.cos (∑ j : Fin d, k j * (y j : ℝ)))
      (brillouinZone d) := by
  apply integrableOn_brillouinZone
  have hdisp := dispersion_continuous C
  fun_prop

private lemma kernel_integral_hasDerivAt (t : ℝ) (y : Fin d → ℤ) :
    HasDerivAt
      (fun s => ∫ k in brillouinZone d,
        Real.exp (-s * C.dispersion k) *
          Real.cos (∑ j : Fin d, k j * (y j : ℝ)))
      (∫ k in brillouinZone d,
        (-C.dispersion k) * Real.exp (-t * C.dispersion k) *
          Real.cos (∑ j : Fin d, k j * (y j : ℝ))) t := by
  have hdisp := dispersion_continuous C
  let F : ℝ → (Fin d → ℝ) → ℝ := fun s k =>
    Real.exp (-s * C.dispersion k) *
      Real.cos (∑ j : Fin d, k j * (y j : ℝ))
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun s k =>
    (-C.dispersion k) * Real.exp (-s * C.dispersion k) *
      Real.cos (∑ j : Fin d, k j * (y j : ℝ))
  let bnd : (Fin d → ℝ) → ℝ := fun k =>
    |C.dispersion k| * Real.exp ((|t| + 1) * |C.dispersion k|)
  have hF (s : ℝ) : Continuous (F s) := by
    dsimp [F]
    fun_prop
  have hF' (s : ℝ) : Continuous (F' s) := by
    dsimp [F']
    fun_prop
  have hbnd : Continuous bnd := by
    dsimp [bnd]
    fun_prop
  change HasDerivAt
    (fun s => ∫ k, F s k ∂(volume.restrict (brillouinZone d)))
    (∫ k, F' t k ∂(volume.restrict (brillouinZone d))) t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (brillouinZone d))
    (F := F) (F' := F') (bound := bnd)
    (s := Set.Ioo (t - 1) (t + 1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (kernel_integrable C t y)
    (hF' t).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
    (integrableOn_brillouinZone hbnd)
    (Filter.Eventually.of_forall ?_)).2
  · intro k s hs
    have hsabs : |s| ≤ |t| + 1 := by
      apply abs_le.mpr
      constructor
      · linarith [hs.1, neg_abs_le t]
      · linarith [hs.2, le_abs_self t]
    have hexp :
        Real.exp (-s * C.dispersion k) ≤
          Real.exp ((|t| + 1) * |C.dispersion k|) := by
      apply Real.exp_le_exp.mpr
      calc
        -s * C.dispersion k ≤ |-s * C.dispersion k| := le_abs_self _
        _ = |s| * |C.dispersion k| := by rw [abs_mul, abs_neg]
        _ ≤ (|t| + 1) * |C.dispersion k| :=
          mul_le_mul_of_nonneg_right hsabs (abs_nonneg _)
    change ‖(-C.dispersion k) * Real.exp (-s * C.dispersion k) *
        Real.cos (∑ j : Fin d, k j * (y j : ℝ))‖ ≤
      |C.dispersion k| * Real.exp ((|t| + 1) * |C.dispersion k|)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |C.dispersion k| * Real.exp (-s * C.dispersion k) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = |C.dispersion k| * Real.exp (-s * C.dispersion k) := mul_one _
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  · intro k s hs
    dsimp [F, F']
    have hd :
        HasDerivAt (fun u : ℝ => -u * C.dispersion k) (-C.dispersion k) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (C.dispersion k)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      hd.exp.mul_const (Real.cos (∑ j : Fin d, k j * (y j : ℝ)))

private lemma siteKernel_generator_eq_integral (t : ℝ) (y : Fin d → ℤ) :
    C.spin * ∑ v ∈ C.support, C.J v *
        (siteKernel C t (y + v) - siteKernel C t y) =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ k in brillouinZone d,
        (-C.dispersion k) * Real.exp (-t * C.dispersion k) *
          Real.cos (∑ j : Fin d, k j * (y j : ℝ)) := by
  classical
  let a : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let f : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun z k =>
    Real.exp (-t * C.dispersion k) *
      Real.cos (∑ j : Fin d, k j * (z j : ℝ))
  have hf (z : Fin d → ℤ) :
      Integrable (f z) (volume.restrict (brillouinZone d)) :=
    kernel_integrable C t z
  have hpoint (k : Fin d → ℝ) :
      (-C.dispersion k) * Real.exp (-t * C.dispersion k) *
          Real.cos (∑ j : Fin d, k j * (y j : ℝ)) =
        C.spin * ∑ v ∈ C.support, C.J v * (f (y + v) k - f y k) := by
    have hsum :
        (∑ v ∈ C.support, C.J v * (f (y + v) k - f y k)) =
          Real.exp (-t * C.dispersion k) *
            ∑ v ∈ C.support, C.J v *
              (Real.cos (∑ j : Fin d, k j * ((y + v) j : ℝ)) -
                Real.cos (∑ j : Fin d, k j * (y j : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [f]
      ring
    rw [hsum]
    calc
      _ = Real.exp (-t * C.dispersion k) *
          (-C.dispersion k * Real.cos (∑ j : Fin d, k j * (y j : ℝ))) := by
        ring
      _ = Real.exp (-t * C.dispersion k) *
          (C.spin * ∑ v ∈ C.support, C.J v *
            (Real.cos (∑ j : Fin d, k j * ((y + v) j : ℝ)) -
              Real.cos (∑ j : Fin d, k j * (y j : ℝ)))) := by
        rw [generator_cos_identity C k y]
      _ = _ := by ring
  have hsumint :
      (∫ k in brillouinZone d,
        C.spin * ∑ v ∈ C.support, C.J v * (f (y + v) k - f y k)) =
        C.spin * ∑ v ∈ C.support, C.J v *
          ((∫ k in brillouinZone d, f (y + v) k) -
            (∫ k in brillouinZone d, f y k)) := by
    rw [integral_const_mul, integral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [integral_const_mul, integral_sub (hf (y + v)) (hf y)]
    · intro v _
      exact ((hf (y + v)).sub (hf y)).const_mul (C.J v)
  have hnorm :
      (∑ v ∈ C.support, C.J v *
        (siteKernel C t (y + v) - siteKernel C t y)) =
        a * ∑ v ∈ C.support, C.J v *
          ((∫ k in brillouinZone d, f (y + v) k) -
            (∫ k in brillouinZone d, f y k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [siteKernel, a, f]
    ring
  rw [hnorm]
  calc
    _ = a * (C.spin * ∑ v ∈ C.support, C.J v *
        ((∫ k in brillouinZone d, f (y + v) k) -
          (∫ k in brillouinZone d, f y k))) := by
      ring
    _ = a * (∫ k in brillouinZone d,
        C.spin * ∑ v ∈ C.support, C.J v * (f (y + v) k - f y k)) := by
      rw [hsumint]
    _ = _ := by
      congr 1
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun k => (hpoint k).symm)

/-- The heat equation. -/
theorem siteKernel_hasDerivAt (t : ℝ) (y : Fin d → ℤ) :
    HasDerivAt (fun s => siteKernel C s y)
      (C.spin * ∑ v ∈ C.support, C.J v * (siteKernel C t (y + v) - siteKernel C t y)) t := by
  rw [siteKernel_generator_eq_integral C t y]
  exact (kernel_integral_hasDerivAt C t y).const_mul (((2 * Real.pi) ^ d)⁻¹)

theorem siteKernel_zero (y : Fin d → ℤ) : siteKernel C 0 y = if y = 0 then 1 else 0 := by
  classical
  by_cases hy : y = 0
  · subst y
    simpa using siteKernel_zero_origin C
  · rw [if_neg hy]
    simp only [siteKernel, neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [integral_lattice_cos_eq_zero y hy, mul_zero]

theorem siteKernel_neg (t : ℝ) (y : Fin d → ℤ) : siteKernel C t (-y) = siteKernel C t y := by
  unfold siteKernel
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Real.cos_neg]

private def jumpSymbol (k : Fin d → ℝ) : ℝ :=
  ∑ v ∈ C.support, C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ))

private def cosineMoment (n : ℕ) (y : Fin d → ℤ) : ℝ :=
  ∫ k in brillouinZone d,
    jumpSymbol C k ^ n * Real.cos (∑ j : Fin d, k j * (y j : ℝ))

private lemma jumpSymbol_continuous : Continuous (jumpSymbol C) := by
  unfold jumpSymbol
  fun_prop

private lemma jumpSymbol_abs_le (k : Fin d → ℝ) :
    |jumpSymbol C k| ≤ C.wSite := by
  classical
  unfold jumpSymbol FiniteRangeCoupling.wSite
  calc
    |∑ v ∈ C.support, C.J v *
        Real.cos (∑ j : Fin d, k j * (v j : ℝ))| ≤
        ∑ v ∈ C.support, |C.J v *
          Real.cos (∑ j : Fin d, k j * (v j : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ C.support, C.J v := by
      apply Finset.sum_le_sum
      intro v _
      rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left
          (Real.abs_cos_le_one (∑ j : Fin d, k j * (v j : ℝ)))
          (C.hJ_nonneg v)

private lemma dispersion_eq_jumpSymbol (k : Fin d → ℝ) :
    C.dispersion k = C.spin * (C.wSite - jumpSymbol C k) := by
  unfold FiniteRangeCoupling.dispersion FiniteRangeCoupling.wSite jumpSymbol
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]

private lemma cosineMoment_integrable (n : ℕ) (y : Fin d → ℤ) :
    IntegrableOn
      (fun k => jumpSymbol C k ^ n *
        Real.cos (∑ j : Fin d, k j * (y j : ℝ)))
      (brillouinZone d) := by
  apply integrableOn_brillouinZone
  have hsymbol := jumpSymbol_continuous C
  fun_prop

private lemma lattice_cos_product (y v : Fin d → ℤ) (k : Fin d → ℝ) :
    Real.cos (∑ j : Fin d, k j * (v j : ℝ)) *
        Real.cos (∑ j : Fin d, k j * (y j : ℝ)) =
      (Real.cos (∑ j : Fin d, k j * ((y - v) j : ℝ)) +
        Real.cos (∑ j : Fin d, k j * ((y + v) j : ℝ))) / 2 := by
  have hsub :
      (∑ j : Fin d, k j * ((y - v) j : ℝ)) =
        (∑ j : Fin d, k j * (y j : ℝ)) -
          ∑ j : Fin d, k j * (v j : ℝ) := by
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  have hadd :
      (∑ j : Fin d, k j * ((y + v) j : ℝ)) =
        (∑ j : Fin d, k j * (y j : ℝ)) +
          ∑ j : Fin d, k j * (v j : ℝ) := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  rw [hsub, hadd, Real.cos_sub, Real.cos_add]
  ring

private lemma cosineMoment_zero (y : Fin d → ℤ) :
    cosineMoment C 0 y = if y = 0 then (2 * Real.pi) ^ d else 0 := by
  classical
  by_cases hy : y = 0
  · subst y
    rw [if_pos rfl]
    simp only [cosineMoment, pow_zero, Pi.zero_apply, Int.cast_zero,
      mul_zero, Finset.sum_const_zero, Real.cos_zero, one_mul]
    rw [integral_const]
    change ((volume.restrict (brillouinZone d)) Set.univ).toReal * 1 =
      (2 * Real.pi) ^ d
    simpa only [Measure.restrict_apply_univ, mul_one] using
      (brillouinZone_volume_real (d := d))
  · rw [if_neg hy]
    simpa only [cosineMoment, pow_zero, one_mul] using
      (integral_lattice_cos_eq_zero y hy)

private lemma cosineMoment_succ (n : ℕ) (y : Fin d → ℤ) :
    cosineMoment C (n + 1) y =
      ∑ v ∈ C.support, (C.J v / 2) *
        (cosineMoment C n (y - v) + cosineMoment C n (y + v)) := by
  classical
  let f : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun z k =>
    jumpSymbol C k ^ n * Real.cos (∑ j : Fin d, k j * (z j : ℝ))
  have hf (z : Fin d → ℤ) :
      Integrable (f z) (volume.restrict (brillouinZone d)) :=
    cosineMoment_integrable C n z
  have hpoint (k : Fin d → ℝ) :
      jumpSymbol C k ^ (n + 1) *
          Real.cos (∑ j : Fin d, k j * (y j : ℝ)) =
        ∑ v ∈ C.support, (C.J v / 2) * (f (y - v) k + f (y + v) k) := by
    calc
      _ = ∑ v ∈ C.support,
          (jumpSymbol C k ^ n *
            (C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ)))) *
              Real.cos (∑ j : Fin d, k j * (y j : ℝ)) := by
        rw [pow_succ]
        change
          (jumpSymbol C k ^ n *
            (∑ v ∈ C.support,
              C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ)))) *
                Real.cos (∑ j : Fin d, k j * (y j : ℝ)) = _
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        calc
          _ = C.J v * jumpSymbol C k ^ n *
              (Real.cos (∑ j : Fin d, k j * (v j : ℝ)) *
                Real.cos (∑ j : Fin d, k j * (y j : ℝ))) := by
            ring
          _ = _ := by
            rw [lattice_cos_product y v k]
            dsimp [f]
            ring
  change
    (∫ k in brillouinZone d,
      jumpSymbol C k ^ (n + 1) *
        Real.cos (∑ j : Fin d, k j * (y j : ℝ))) = _
  calc
    _ = ∫ k in brillouinZone d,
        ∑ v ∈ C.support, (C.J v / 2) * (f (y - v) k + f (y + v) k) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro v _
        rw [integral_const_mul, integral_add (hf (y - v)) (hf (y + v))]
        rfl
      · intro v _
        exact ((hf (y - v)).add (hf (y + v))).const_mul (C.J v / 2)

private lemma cosineMoment_nonneg (n : ℕ) (y : Fin d → ℤ) :
    0 ≤ cosineMoment C n y := by
  classical
  induction n generalizing y with
  | zero =>
      rw [cosineMoment_zero]
      split_ifs <;> positivity
  | succ n ih =>
      rw [cosineMoment_succ]
      apply Finset.sum_nonneg
      intro v _
      exact mul_nonneg (div_nonneg (C.hJ_nonneg v) (by norm_num))
        (add_nonneg (ih (y - v)) (ih (y + v)))

private lemma siteKernel_hasSum_cosineMoment (t : ℝ) (y : Fin d → ℤ) :
    HasSum
      (fun n : ℕ =>
        ((2 * Real.pi) ^ d)⁻¹ *
          Real.exp (-t * C.spin * C.wSite) *
          ((t * C.spin) ^ n / (Nat.factorial n : ℝ)) *
          cosineMoment C n y)
      (siteKernel C t y) := by
  have hw : 0 ≤ C.wSite := by
    unfold FiniteRangeCoupling.wSite
    exact Finset.sum_nonneg fun v _ => C.hJ_nonneg v
  have hsymbol := jumpSymbol_continuous C
  let a : ℝ := t * C.spin
  let F : ℕ → (Fin d → ℝ) → ℝ := fun n k =>
    ((a * jumpSymbol C k) ^ n / (Nat.factorial n : ℝ)) *
      Real.cos (∑ j : Fin d, k j * (y j : ℝ))
  let bnd : ℕ → (Fin d → ℝ) → ℝ := fun n _ =>
    (|a| * C.wSite) ^ n / (Nat.factorial n : ℝ)
  have hF (n : ℕ) : Continuous (F n) := by
    dsimp only [F]
    fun_prop
  have hbound (n : ℕ) (k : Fin d → ℝ) :
      ‖F n k‖ ≤ bnd n k := by
    dsimp only [F, bnd]
    have hfactorial :
        |(Nat.factorial n : ℝ)| = (Nat.factorial n : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfactorial]
    calc
      |a * jumpSymbol C k| ^ n / (Nat.factorial n : ℝ) *
          |Real.cos (∑ j : Fin d, k j * (y j : ℝ))| ≤
          ((|a| * C.wSite) ^ n / (Nat.factorial n : ℝ)) * 1 := by
        apply mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) ?_
        · apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          apply pow_le_pow_left₀ (abs_nonneg _) ?_ n
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (jumpSymbol_abs_le C k) (abs_nonneg a)
        · positivity
      _ = (|a| * C.wSite) ^ n / (Nat.factorial n : ℝ) := mul_one _
  have hexp (x : ℝ) :
      HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum
  have hseries :
      HasSum
        (fun n : ℕ => ∫ k in brillouinZone d, F n k)
        (∫ k in brillouinZone d,
          Real.exp (a * jumpSymbol C k) *
            Real.cos (∑ j : Fin d, k j * (y j : ℝ))) := by
    refine hasSum_integral_of_dominated_convergence bnd ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (hF n).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall (hbound n)
    · exact Filter.Eventually.of_forall fun _ =>
        Real.summable_pow_div_factorial (|a| * C.wSite)
    · exact integrableOn_brillouinZone
        (show Continuous
          (fun _ : Fin d → ℝ =>
            ∑' n : ℕ, (|a| * C.wSite) ^ n / (Nat.factorial n : ℝ))
          from continuous_const)
    · refine Filter.Eventually.of_forall ?_
      intro k
      exact (hexp (a * jumpSymbol C k)).mul_right
        (Real.cos (∑ j : Fin d, k j * (y j : ℝ)))
  have hterm (n : ℕ) :
      (∫ k in brillouinZone d, F n k) =
        (a ^ n / (Nat.factorial n : ℝ)) * cosineMoment C n y := by
    rw [cosineMoment, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro k
    dsimp only [F]
    rw [mul_pow]
    ring
  simp_rw [hterm] at hseries
  have hkernel :
      siteKernel C t y =
        (((2 * Real.pi) ^ d)⁻¹ * Real.exp (-t * C.spin * C.wSite)) *
          ∫ k in brillouinZone d,
            Real.exp (a * jumpSymbol C k) *
              Real.cos (∑ j : Fin d, k j * (y j : ℝ)) := by
    unfold siteKernel
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro k
    have hexponent :
        -t * C.dispersion k =
          -t * C.spin * C.wSite + a * jumpSymbol C k := by
      rw [dispersion_eq_jumpSymbol C k]
      dsimp only [a]
      ring
    dsimp only
    rw [hexponent, Real.exp_add]
    ring
  have hs := hseries.mul_left
    (((2 * Real.pi) ^ d)⁻¹ * Real.exp (-t * C.spin * C.wSite))
  rw [← hkernel] at hs
  convert hs using 1
  funext n
  dsimp only [a]
  ring

theorem siteKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (y : Fin d → ℤ) : 0 ≤ siteKernel C t y := by
  rw [← (siteKernel_hasSum_cosineMoment C t y).tsum_eq]
  apply tsum_nonneg
  intro n
  have hmoment := cosineMoment_nonneg C n y
  have hspin : 0 ≤ C.spin := by
    unfold FiniteRangeCoupling.spin
    positivity
  positivity

private lemma cosineMoment_hasSum (n : ℕ) :
    HasSum (cosineMoment C n) ((2 * Real.pi) ^ d * C.wSite ^ n) := by
  classical
  induction n with
  | zero =>
      have hzero :
          cosineMoment C 0 =
            (fun y : Fin d → ℤ => if y = 0 then (2 * Real.pi) ^ d else 0) := by
        funext y
        exact cosineMoment_zero C y
      rw [hzero, pow_zero, mul_one]
      exact hasSum_ite_eq _ _
  | succ n ih =>
      let M : ℝ := (2 * Real.pi) ^ d * C.wSite ^ n
      have htranslate (v : Fin d → ℤ) :
          HasSum (fun y => cosineMoment C n (y - v)) M ∧
            HasSum (fun y => cosineMoment C n (y + v)) M := by
        let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
          { toFun := fun y => y - v
            invFun := fun y => y + v
            left_inv := by intro y; simp
            right_inv := by intro y; simp }
        constructor
        · exact e.hasSum_iff.mpr ih
        · exact e.symm.hasSum_iff.mpr ih
      have hs :
          HasSum
            (fun y => ∑ v ∈ C.support, (C.J v / 2) *
              (cosineMoment C n (y - v) + cosineMoment C n (y + v)))
            (∑ v ∈ C.support, (C.J v / 2) * (M + M)) := by
        apply hasSum_sum
        intro v _
        exact ((htranslate v).1.add (htranslate v).2).mul_left (C.J v / 2)
      have hvalue :
          (∑ v ∈ C.support, (C.J v / 2) * (M + M)) =
            (2 * Real.pi) ^ d * C.wSite ^ (n + 1) := by
        calc
          _ = (∑ v ∈ C.support, C.J v) * M := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro v _
            ring
          _ = _ := by
            change C.wSite * ((2 * Real.pi) ^ d * C.wSite ^ n) =
              (2 * Real.pi) ^ d * C.wSite ^ (n + 1)
            rw [pow_succ]
            ring
      have hfun :
          cosineMoment C (n + 1) =
            (fun y => ∑ v ∈ C.support, (C.J v / 2) *
              (cosineMoment C n (y - v) + cosineMoment C n (y + v))) := by
        funext y
        exact cosineMoment_succ C n y
      rw [hfun, ← hvalue]
      exact hs

private lemma hasSum_exchange_nonneg {α β : Type*}
    (F : α → β → ℝ) (a : α → ℝ) (b : β → ℝ) {s : ℝ}
    (hF : ∀ i j, 0 ≤ F i j)
    (hrow : ∀ i, HasSum (F i) (a i))
    (hcol : ∀ j, HasSum (fun i => F i j) (b j))
    (houter : HasSum a s) :
    HasSum b s := by
  classical
  have hprod : Summable (fun p : α × β => F p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p : α × β => hF p.1 p.2)).mpr
    refine ⟨fun i => (hrow i).summable, ?_⟩
    have heq : (fun i => ∑' j, F i j) = a := by
      funext i
      exact (hrow i).tsum_eq
    rw [heq]
    exact houter.summable
  have hswap : Summable (fun p : β × α => F p.2 p.1) := by
    exact hprod.comp_injective (Equiv.prodComm β α).injective
  have hcols : Summable (fun j => ∑' i, F i j) :=
    ((summable_prod_of_nonneg
      (f := fun p : β × α => F p.2 p.1)
      (fun p => hF p.2 p.1)).mp hswap).2
  have hsummable : Summable b := by
    have heq : (fun j => ∑' i, F i j) = b := by
      funext j
      exact (hcol j).tsum_eq
    rw [heq] at hcols
    exact hcols
  have htotal : (∑' j, b j) = s := by
    calc
      _ = ∑' j, ∑' i, F i j :=
        tsum_congr fun j => (hcol j).tsum_eq.symm
      _ = ∑' p : β × α, F p.2 p.1 :=
        hswap.tsum_prod.symm
      _ = ∑' p : α × β, F p.1 p.2 := by
        have hs :
            HasSum (fun p : β × α => F p.2 p.1)
              (∑' p : α × β, F p.1 p.2) :=
          (Equiv.prodComm β α).hasSum_iff.mpr hprod.hasSum
        exact hs.tsum_eq
      _ = ∑' i, ∑' j, F i j :=
        hprod.tsum_prod
      _ = ∑' i, a i :=
        tsum_congr fun i => (hrow i).tsum_eq
      _ = s := houter.tsum_eq
  simpa only [htotal] using hsummable.hasSum

set_option maxHeartbeats 400000 in
theorem siteKernel_hasSum {t : ℝ} (ht : 0 ≤ t) : HasSum (siteKernel C t) 1 := by
  classical
  let V : ℝ := (2 * Real.pi) ^ d
  let b : ℝ := t * C.spin * C.wSite
  let F : ℕ → (Fin d → ℤ) → ℝ := fun n y =>
    V⁻¹ * Real.exp (-t * C.spin * C.wSite) *
      ((t * C.spin) ^ n / (Nat.factorial n : ℝ)) * cosineMoment C n y
  have hVpos : 0 < V := by
    dsimp only [V]
    positivity
  have hV : V ≠ 0 := ne_of_gt hVpos
  have hspin : 0 ≤ C.spin := by
    unfold FiniteRangeCoupling.spin
    positivity
  have hb : -t * C.spin * C.wSite = -b := by
    dsimp only [b]
    ring
  have hvalue (n : ℕ) :
      V⁻¹ * Real.exp (-t * C.spin * C.wSite) *
          ((t * C.spin) ^ n / (Nat.factorial n : ℝ)) *
          (V * C.wSite ^ n) =
        Real.exp (-b) * (b ^ n / (Nat.factorial n : ℝ)) := by
    rw [hb]
    calc
      _ = (V⁻¹ * V) * Real.exp (-b) *
          (((t * C.spin) ^ n * C.wSite ^ n) / (Nat.factorial n : ℝ)) := by
        ring
      _ = _ := by
        rw [inv_mul_cancel₀ hV, one_mul, ← mul_pow]
  have hrow (n : ℕ) :
      HasSum (F n) (Real.exp (-b) * (b ^ n / (Nat.factorial n : ℝ))) := by
    have hs := (cosineMoment_hasSum C n).mul_left
      (V⁻¹ * Real.exp (-t * C.spin * C.wSite) *
        ((t * C.spin) ^ n / (Nat.factorial n : ℝ)))
    change HasSum (F n)
      (V⁻¹ * Real.exp (-t * C.spin * C.wSite) *
        ((t * C.spin) ^ n / (Nat.factorial n : ℝ)) *
        (V * C.wSite ^ n)) at hs
    rw [hvalue] at hs
    exact hs
  have hcol (y : Fin d → ℤ) :
      HasSum (fun n => F n y) (siteKernel C t y) := by
    exact siteKernel_hasSum_cosineMoment C t y
  have hexp :
      HasSum (fun n : ℕ => b ^ n / (Nat.factorial n : ℝ)) (Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial b).hasSum
  have hexpvalue : Real.exp (-b) * Real.exp b = 1 := by
    rw [← Real.exp_add]
    simp
  have houter :
      HasSum
        (fun n : ℕ => Real.exp (-b) * (b ^ n / (Nat.factorial n : ℝ))) 1 := by
    simpa only [hexpvalue] using hexp.mul_left (Real.exp (-b))
  have hnonneg (n : ℕ) (y : Fin d → ℤ) : 0 ≤ F n y := by
    change 0 ≤ V⁻¹ * Real.exp (-t * C.spin * C.wSite) *
      ((t * C.spin) ^ n / (Nat.factorial n : ℝ)) * cosineMoment C n y
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hVpos)) (Real.exp_pos _).le)
        (div_nonneg (pow_nonneg (mul_nonneg ht hspin) n) (Nat.cast_nonneg _)))
      (cosineMoment_nonneg C n y)
  exact hasSum_exchange_nonneg F
    (fun n : ℕ => Real.exp (-b) * (b ^ n / (Nat.factorial n : ℝ)))
    (siteKernel C t) hnonneg hrow hcol houter

private lemma norm_ofReal_nonneg (x : ℝ) (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  simp [Real.norm_eq_abs, abs_of_nonneg hx]

private lemma norm_natCast_complex (m : ℕ) : ‖(m : ℂ)‖ = (m : ℝ) := by
  have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by
    push_cast
    rfl
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [hcast]
  exact norm_ofReal_nonneg (m : ℝ) hm

private def tiltedSymbol (θ : Fin d → ℝ) (k : Fin d → ℝ) : ℂ :=
  ∑ v ∈ C.support, (C.J v : ℂ) *
    Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ))

private def tiltedWeight (θ : Fin d → ℝ) : ℝ :=
  ∑ v ∈ C.support, C.J v * Real.exp (∑ j : Fin d, θ j * (v j : ℝ))

private lemma tiltedWeight_nonneg (θ : Fin d → ℝ) :
    0 ≤ tiltedWeight C θ := by
  unfold tiltedWeight
  exact Finset.sum_nonneg fun v _ => mul_nonneg (C.hJ_nonneg v) (Real.exp_pos _).le

private lemma tilted_exponent_eq (θ k : Fin d → ℝ) (v : Fin d → ℤ) :
    (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) =
      ((∑ j : Fin d, θ j * (v j : ℝ) : ℝ) : ℂ) +
        Complex.I * ((∑ j : Fin d, k j * (v j : ℝ) : ℝ) : ℂ) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma tiltedSymbol_continuous (θ : Fin d → ℝ) :
    Continuous (tiltedSymbol C θ) := by
  unfold tiltedSymbol
  fun_prop

private lemma tiltedSymbol_norm_le (θ k : Fin d → ℝ) :
    ‖tiltedSymbol C θ k‖ ≤ tiltedWeight C θ := by
  unfold tiltedSymbol tiltedWeight
  calc
    ‖∑ v ∈ C.support, (C.J v : ℂ) *
        Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ))‖ ≤
        ∑ v ∈ C.support, ‖(C.J v : ℂ) *
          Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ))‖ :=
      norm_sum_le _ _
    _ = ∑ v ∈ C.support, C.J v * Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [norm_mul, tilted_exponent_eq, Complex.norm_exp]
      simp [Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg (C.hJ_nonneg v)]

private lemma tiltedSymbol_zero (k : Fin d → ℝ) :
    tiltedSymbol C 0 k = (jumpSymbol C k : ℂ) := by
  let b : (Fin d → ℤ) → ℝ := fun v => ∑ j : Fin d, k j * (v j : ℝ)
  have hneg (v : Fin d → ℤ) : b (-v) = -b v := by
    simp only [b, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  have hsin : (∑ v ∈ C.support, C.J v * Real.sin (b v)) = 0 := by
    have h := sum_support_neg C (fun v => C.J v * Real.sin (b v))
    simp only [C.hJ_symm, hneg, Real.sin_neg, mul_neg,
      Finset.sum_neg_distrib] at h
    linarith
  have hterm (v : Fin d → ℤ) :
      (C.J v : ℂ) *
          Complex.exp (∑ j : Fin d, (((0 : Fin d → ℝ) j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) =
        ((C.J v * Real.cos (b v) : ℝ) : ℂ) +
          ((C.J v * Real.sin (b v) : ℝ) : ℂ) * Complex.I := by
    have hexp :
        (∑ j : Fin d, (((0 : Fin d → ℝ) j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) =
          ((b v : ℝ) : ℂ) * Complex.I := by
      rw [tilted_exponent_eq]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, zero_add]
      dsimp only [b]
      ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  unfold tiltedSymbol jumpSymbol
  calc
    _ = ∑ v ∈ C.support,
        (((C.J v * Real.cos (b v) : ℝ) : ℂ) +
          ((C.J v * Real.sin (b v) : ℝ) : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun v _ => hterm v
    _ = (∑ v ∈ C.support, ((C.J v * Real.cos (b v) : ℝ) : ℂ)) +
          (∑ v ∈ C.support, ((C.J v * Real.sin (b v) : ℝ) : ℂ)) * Complex.I := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ((∑ v ∈ C.support, C.J v * Real.cos (b v) : ℝ) : ℂ) +
          ((∑ v ∈ C.support, C.J v * Real.sin (b v) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rfl
    _ = ((∑ v ∈ C.support, C.J v * Real.cos (b v) : ℝ) : ℂ) := by
      rw [hsin]
      simp

private lemma integrableOn_brillouinZone_complex {f : (Fin d → ℝ) → ℂ}
    (hf : Continuous f) : IntegrableOn f (brillouinZone d) := by
  exact hf.continuousOn.integrableOn_compact (brillouinZone_compact (d := d))

private def tiltedMoment (θ : Fin d → ℝ) (n : ℕ) (y : Fin d → ℤ) : ℂ :=
  ∫ k in brillouinZone d,
    tiltedSymbol C θ k ^ n *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))

private lemma tiltedMoment_integrable (θ : Fin d → ℝ) (n : ℕ) (y : Fin d → ℤ) :
    IntegrableOn
      (fun k => tiltedSymbol C θ k ^ n *
        Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))))
      (brillouinZone d) := by
  apply integrableOn_brillouinZone_complex
  have hsymbol := tiltedSymbol_continuous C θ
  fun_prop

private lemma tiltedMoment_zero (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    tiltedMoment C θ 0 y = if y = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  classical
  by_cases hy : y = 0
  · subst y
    rw [if_pos rfl]
    simp only [tiltedMoment, pow_zero, one_mul, Pi.zero_apply, Int.cast_zero,
      mul_zero, Finset.sum_const_zero, neg_zero, Complex.exp_zero]
    rw [integral_const]
    change ((volume.restrict (brillouinZone d)) Set.univ).toReal • (1 : ℂ) =
      ((2 * Real.pi) ^ d : ℂ)
    rw [Measure.restrict_apply_univ, brillouinZone_volume_real (d := d),
      Complex.real_smul, mul_one]
    push_cast
    rfl
  · rw [if_neg hy]
    obtain ⟨j, hj⟩ : ∃ j : Fin d, (-y) j ≠ 0 := by
      by_contra h
      push_neg at h
      apply hy
      funext i
      have hi := h i
      simp only [Pi.neg_apply, neg_eq_zero] at hi
      exact hi
    have heq :
        (fun k : Fin d → ℝ =>
          tiltedSymbol C θ k ^ 0 *
            Complex.exp (-(Complex.I * ∑ i : Fin d, (k i : ℂ) * (y i : ℂ)))) =
          (fun k : Fin d → ℝ =>
            Complex.exp (Complex.I * ((∑ i : Fin d, k i * ((-y) i : ℝ) : ℝ) : ℂ))) := by
      funext k
      rw [pow_zero, one_mul]
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
      push_cast
      ring
    unfold tiltedMoment
    rw [heq, integral_lattice_exp_factor (-y)]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (integral_lattice_exp_eq_zero ((-y) j) hj)

private lemma tiltedMoment_succ (θ : Fin d → ℝ) (n : ℕ) (y : Fin d → ℤ) :
    tiltedMoment C θ (n + 1) y =
      ∑ v ∈ C.support,
        ((C.J v : ℂ) * ((Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ)) *
          tiltedMoment C θ n (y - v) := by
  classical
  let f : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun z k =>
    tiltedSymbol C θ k ^ n *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (z j : ℂ)))
  have hf (z : Fin d → ℤ) :
      Integrable (f z) (volume.restrict (brillouinZone d)) :=
    tiltedMoment_integrable C θ n z
  have hpoint (k : Fin d → ℝ) :
      tiltedSymbol C θ k ^ (n + 1) *
          Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))) =
        ∑ v ∈ C.support,
          ((C.J v : ℂ) * ((Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ)) *
            f (y - v) k := by
    calc
      _ = ∑ v ∈ C.support,
          (tiltedSymbol C θ k ^ n *
            ((C.J v : ℂ) *
              Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)))) *
            Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))) := by
        rw [pow_succ]
        change
          (tiltedSymbol C θ k ^ n *
            (∑ v ∈ C.support, (C.J v : ℂ) *
              Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)))) *
            Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))) = _
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        have hphase :
            Complex.exp (Complex.I * ((∑ j : Fin d, k j * (v j : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))) =
              Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y - v) j : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
          push_cast
          ring
        rw [tilted_exponent_eq, Complex.exp_add, ← Complex.ofReal_exp]
        dsimp only [f]
        calc
          _ = (C.J v : ℂ) * ((Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ) *
              tiltedSymbol C θ k ^ n *
              (Complex.exp (Complex.I * ((∑ j : Fin d, k j * (v j : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))) := by
            ring
          _ = _ := by
            rw [hphase]
            ring
  unfold tiltedMoment
  calc
    _ = ∫ k in brillouinZone d,
        ∑ v ∈ C.support,
          ((C.J v : ℂ) * ((Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ)) *
            f (y - v) k :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro v _
        rw [integral_const_mul]
      · intro v _
        exact (hf (y - v)).const_mul _

private lemma tiltedMoment_eq_exp_mul (θ : Fin d → ℝ) (n : ℕ) (y : Fin d → ℤ) :
    tiltedMoment C θ n y =
      ((Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) : ℝ) : ℂ) *
        tiltedMoment C 0 n y := by
  classical
  induction n generalizing y with
  | zero =>
      rw [tiltedMoment_zero, tiltedMoment_zero]
      by_cases hy : y = 0
      · subst y
        simp
      · simp [hy]
  | succ n ih =>
      rw [tiltedMoment_succ, tiltedMoment_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [ih (y - v)]
      have h0 : ((Real.exp (∑ j : Fin d, (0 : Fin d → ℝ) j * (v j : ℝ)) : ℝ) : ℂ) = 1 := by
        simp
      have hexp :
          Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) *
              Real.exp (∑ j : Fin d, θ j * ((y - v) j : ℝ)) =
            Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [h0, mul_one]
      calc
        _ = (C.J v : ℂ) *
            (((Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) *
                Real.exp (∑ j : Fin d, θ j * ((y - v) j : ℝ)) : ℝ) : ℂ)) *
            tiltedMoment C 0 n (y - v) := by
          push_cast
          ring
        _ = _ := by
          rw [hexp]
          ring

private lemma complex_hasSum_exp (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) (Complex.exp z) := by
  have hnorm (n : ℕ) :
      ‖z ^ n / (Nat.factorial n : ℂ)‖ = ‖z‖ ^ n / (Nat.factorial n : ℝ) := by
    rw [norm_div, norm_pow, norm_natCast_complex (Nat.factorial n)]
  have hsummable : Summable (fun n : ℕ => z ^ n / (Nat.factorial n : ℂ)) := by
    apply Summable.of_norm
    have hfun :
        (fun n : ℕ => ‖z ^ n / (Nat.factorial n : ℂ)‖) =
          (fun n : ℕ => ‖z‖ ^ n / (Nat.factorial n : ℝ)) :=
      funext hnorm
    rw [hfun]
    exact Real.summable_pow_div_factorial ‖z‖
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact hsummable.hasSum

private def tiltedIntegral (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) : ℂ :=
  ∫ k in brillouinZone d,
    Complex.exp ((t : ℂ) * (C.spin : ℂ) * ∑ v ∈ C.support, (C.J v : ℂ) *
        (Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))

private lemma tiltedIntegrand_integrable (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    IntegrableOn
      (fun k =>
        Complex.exp ((t : ℂ) * (C.spin : ℂ) * ∑ v ∈ C.support, (C.J v : ℂ) *
            (Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
          Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))))
      (brillouinZone d) := by
  apply integrableOn_brillouinZone_complex
  fun_prop

private lemma tiltedIntegral_re (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    (tiltedIntegral C t θ y).re =
      ∫ k in brillouinZone d,
        (Complex.exp ((t : ℂ) * (C.spin : ℂ) * ∑ v ∈ C.support, (C.J v : ℂ) *
            (Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
          Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))).re := by
  have hr := integral_re (tiltedIntegrand_integrable C t θ y)
  unfold tiltedIntegral
  first
  | exact hr
  | exact hr.symm

private lemma tiltedIntegral_hasSum (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    HasSum
      (fun n : ℕ =>
        Complex.exp (-(t : ℂ) * (C.spin : ℂ) * (C.wSite : ℂ)) *
          (((t : ℂ) * (C.spin : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
          tiltedMoment C θ n y)
      (tiltedIntegral C t θ y) := by
  have hsymbol := tiltedSymbol_continuous C θ
  let a : ℂ := (t : ℂ) * (C.spin : ℂ)
  let W : ℝ := tiltedWeight C θ
  let F : ℕ → (Fin d → ℝ) → ℂ := fun n k =>
    ((a * tiltedSymbol C θ k) ^ n / (Nat.factorial n : ℂ)) *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))
  let bnd : ℕ → (Fin d → ℝ) → ℝ := fun n _ =>
    (‖a‖ * W) ^ n / (Nat.factorial n : ℝ)
  have hF (n : ℕ) : Continuous (F n) := by
    dsimp only [F]
    fun_prop
  have hphase_norm (k : Fin d → ℝ) :
      ‖Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))‖ = 1 := by
    have hexp :
        -(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) =
          Complex.I * ((-(∑ j : Fin d, k j * (y j : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp]
    simp [Complex.mul_re]
  have hbound (n : ℕ) (k : Fin d → ℝ) :
      ‖F n k‖ ≤ bnd n k := by
    dsimp only [F, bnd]
    rw [norm_mul, norm_div, norm_pow, norm_natCast_complex (Nat.factorial n),
      hphase_norm k, mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (tiltedSymbol_norm_le C θ k) (norm_nonneg a)
  have hseries :
      HasSum
        (fun n : ℕ => ∫ k in brillouinZone d, F n k)
        (∫ k in brillouinZone d,
          Complex.exp (a * tiltedSymbol C θ k) *
            Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))) := by
    refine hasSum_integral_of_dominated_convergence bnd ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (hF n).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall (hbound n)
    · exact Filter.Eventually.of_forall fun _ =>
        Real.summable_pow_div_factorial (‖a‖ * W)
    · exact integrableOn_brillouinZone
        (show Continuous
          (fun _ : Fin d → ℝ =>
            ∑' n : ℕ, (‖a‖ * W) ^ n / (Nat.factorial n : ℝ))
          from continuous_const)
    · refine Filter.Eventually.of_forall ?_
      intro k
      exact (complex_hasSum_exp (a * tiltedSymbol C θ k)).mul_right
        (Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))))
  have hterm (n : ℕ) :
      (∫ k in brillouinZone d, F n k) =
        (a ^ n / (Nat.factorial n : ℂ)) * tiltedMoment C θ n y := by
    rw [tiltedMoment, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro k
    dsimp only [F]
    rw [mul_pow]
    ring
  simp_rw [hterm] at hseries
  have hkernel :
      tiltedIntegral C t θ y =
        Complex.exp (-(t : ℂ) * (C.spin : ℂ) * (C.wSite : ℂ)) *
          ∫ k in brillouinZone d,
            Complex.exp (a * tiltedSymbol C θ k) *
              Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))) := by
    unfold tiltedIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro k
    have hsum :
        (∑ v ∈ C.support, (C.J v : ℂ) *
            (Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) =
          tiltedSymbol C θ k - (C.wSite : ℂ) := by
      unfold tiltedSymbol FiniteRangeCoupling.wSite
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      push_cast
      rfl
    have hexponent :
        (t : ℂ) * (C.spin : ℂ) *
            (∑ v ∈ C.support, (C.J v : ℂ) *
              (Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) =
          -(t : ℂ) * (C.spin : ℂ) * (C.wSite : ℂ) + a * tiltedSymbol C θ k := by
      rw [hsum]
      dsimp only [a]
      ring
    dsimp only
    rw [hexponent, Complex.exp_add]
    ring
  have hs := hseries.mul_left (Complex.exp (-(t : ℂ) * (C.spin : ℂ) * (C.wSite : ℂ)))
  rw [← hkernel] at hs
  convert hs using 1
  funext n
  dsimp only [a]
  ring

private lemma tiltedIntegral_eq_exp_mul (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    tiltedIntegral C t θ y =
      ((Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) : ℝ) : ℂ) *
        tiltedIntegral C t 0 y := by
  have hθ := tiltedIntegral_hasSum C t θ y
  have h0 := (tiltedIntegral_hasSum C t 0 y).mul_left
    ((Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) : ℝ) : ℂ)
  have hfun :
      (fun n : ℕ =>
        Complex.exp (-(t : ℂ) * (C.spin : ℂ) * (C.wSite : ℂ)) *
          (((t : ℂ) * (C.spin : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
          tiltedMoment C θ n y) =
        (fun n : ℕ =>
          ((Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (-(t : ℂ) * (C.spin : ℂ) * (C.wSite : ℂ)) *
              (((t : ℂ) * (C.spin : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
              tiltedMoment C 0 n y)) := by
    funext n
    rw [tiltedMoment_eq_exp_mul C θ n y]
    ring
  rw [hfun] at hθ
  exact hθ.unique h0

private lemma ofReal_mul_re (r : ℝ) (z : ℂ) :
    ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private lemma ofReal_mul_add_mul_I_re (r c s : ℝ) :
    ((r : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I)).re = r * c := by
  simp [Complex.mul_re]

private lemma tiltedIntegral_zero_re (t : ℝ) (y : Fin d → ℤ) :
    (tiltedIntegral C t 0 y).re =
      ∫ k in brillouinZone d,
        Real.exp (-t * C.dispersion k) *
          Real.cos (∑ j : Fin d, k j * (y j : ℝ)) := by
  rw [tiltedIntegral_re C t 0 y]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro k
  have hsum :
      (∑ v ∈ C.support, (C.J v : ℂ) *
          (Complex.exp (∑ j : Fin d, (((0 : Fin d → ℝ) j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) =
        ((jumpSymbol C k - C.wSite : ℝ) : ℂ) := by
    have h1 :
        (∑ v ∈ C.support, (C.J v : ℂ) *
            (Complex.exp (∑ j : Fin d, (((0 : Fin d → ℝ) j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) =
          tiltedSymbol C 0 k - (C.wSite : ℂ) := by
      unfold tiltedSymbol FiniteRangeCoupling.wSite
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      push_cast
      rfl
    rw [h1, tiltedSymbol_zero C k]
    push_cast
    rfl
  have hexp1 :
      Complex.exp ((t : ℂ) * (C.spin : ℂ) *
          ∑ v ∈ C.support, (C.J v : ℂ) *
            (Complex.exp (∑ j : Fin d, (((0 : Fin d → ℝ) j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) =
        ((Real.exp (-t * C.dispersion k) : ℝ) : ℂ) := by
    rw [hsum, Complex.ofReal_exp]
    congr 1
    rw [dispersion_eq_jumpSymbol C k]
    push_cast
    ring
  have hexp2 :
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ))) =
        Complex.exp (((-(∑ j : Fin d, k j * (y j : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  dsimp only
  rw [hexp1, hexp2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ofReal_mul_add_mul_I_re, Real.cos_neg]

/-- The tilted Fourier integral: a real shift `θ` of the frequency multiplies the kernel by
`exp (θ · y)`. -/
theorem siteKernel_tilt (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    siteKernel C t y * Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ k in brillouinZone d,
        (Complex.exp ((t : ℂ) * (C.spin : ℂ) * ∑ v ∈ C.support, (C.J v : ℂ) *
            (Complex.exp (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
          Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))).re := by
  rw [← tiltedIntegral_re C t θ y, tiltedIntegral_eq_exp_mul C t θ y,
    ofReal_mul_re, tiltedIntegral_zero_re C t y]
  unfold siteKernel
  ring

end HeisenbergDyson.Heat
