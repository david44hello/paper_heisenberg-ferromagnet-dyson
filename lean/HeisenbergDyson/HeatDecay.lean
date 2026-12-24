-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.HeatKernel
public import HeisenbergFerromagnet.Spectral.DispersionAndNN
public import Mathlib

@[expose] public section

/-!
# Diffusive decay of the heat kernel

The heat kernel of the one-magnon walk and its first and second differences decay exponentially on
the scale `√(1 + t)`, with one more power of `(1 + t)^(-1/2)` for each difference.
-/

noncomputable section
open scoped BigOperators Topology
open MeasureTheory HeisenbergFerromagnet

namespace HeisenbergDyson.Heat

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The exponential weight on the scale `√(1 + t)`. -/
def decay (t : ℝ) (y : Fin d → ℤ) : ℝ := Real.exp (-(‖y‖ / Real.sqrt (1 + t)))

private lemma heatDecay_spin_pos : 0 < C.spin := by
  change 0 < (C.S_twice : ℝ) / 2
  exact div_pos (by exact_mod_cast C.hS_pos) (by norm_num)

private lemma heatDecay_dispersion_nonneg (k : Fin d → ℝ) :
    0 ≤ C.dispersion k := by
  unfold FiniteRangeCoupling.dispersion
  refine mul_nonneg (heatDecay_spin_pos C).le (Finset.sum_nonneg ?_)
  intro v hv
  exact mul_nonneg (C.hJ_nonneg v)
    (sub_nonneg.mpr (Real.cos_le_one _))

private lemma heatDecay_continuous_dispersion : Continuous C.dispersion := by
  unfold FiniteRangeCoupling.dispersion
  fun_prop

private lemma heatDecay_decay_pos (t : ℝ) (y : Fin d → ℤ) :
    0 < decay t y := by
  exact Real.exp_pos _

private lemma heatDecay_decay_le_one (t : ℝ) (y : Fin d → ℤ) :
    decay t y ≤ 1 := by
  unfold decay
  calc
    Real.exp (-(‖y‖ / Real.sqrt (1 + t))) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr
        (neg_nonpos.mpr (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
    _ = 1 := Real.exp_zero

private lemma heatDecay_time_zero_le (y : Fin d → ℤ) :
    |siteKernel C 0 y| ≤ decay 0 y := by
  classical
  by_cases hy : y = 0
  · subst y
    simp [siteKernel_zero, decay]
  · rw [siteKernel_zero, if_neg hy, abs_zero]
    exact (heatDecay_decay_pos 0 y).le

private lemma heatDecay_zone_compact :
    IsCompact (brillouinZone d) := by
  have hz : brillouinZone d =
      Set.Icc (fun _ : Fin d => -Real.pi) (fun _ : Fin d => Real.pi) := by
    ext k
    simp only [brillouinZone, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
    change (∀ j, -Real.pi ≤ k j ∧ k j ≤ Real.pi) ↔
      ((∀ j, -Real.pi ≤ k j) ∧ ∀ j, k j ≤ Real.pi)
    constructor
    · intro h
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    · rintro ⟨hl, hu⟩ j
      exact ⟨hl j, hu j⟩
  rw [hz]
  exact isCompact_Icc

private lemma heatDecay_integrableOn_of_continuous
    (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    IntegrableOn f (brillouinZone d) := by
  have hK : IsCompact (brillouinZone d) := heatDecay_zone_compact
  first
  | exact hf.continuousOn.integrableOn_compact hK
  | exact hK.integrableOn_of_continuousOn hf.continuousOn
  | exact ContinuousOn.integrableOn_compact hK hf.continuousOn

private lemma heatDecay_zone_sq_sum_le (k : Fin d → ℝ)
    (hk : k ∈ brillouinZone d) :
    (∑ j : Fin d, (k j) ^ 2) ≤ (d : ℝ) * Real.pi ^ 2 := by
  have hj (j : Fin d) : -Real.pi ≤ k j ∧ k j ≤ Real.pi :=
    hk j (Set.mem_univ j)
  calc
    (∑ j : Fin d, (k j) ^ 2) ≤ ∑ _j : Fin d, Real.pi ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have ha : |k j| ≤ Real.pi := abs_le.mpr (hj j)
      have hsq := mul_self_le_mul_self (abs_nonneg (k j)) ha
      nlinarith only [hsq, sq_abs (k j)]
    _ = (d : ℝ) * Real.pi ^ 2 := by simp

/-- The scalar inequality needed after pairing opposite jumps. -/
private lemma heatDecay_cosh_cos_le (a b : ℝ) :
    Real.cosh a * Real.cos b - 1 ≤
      (Real.cosh a - 1) - (1 - Real.cos b) := by
  have ha : 0 ≤ Real.cosh a - 1 :=
    sub_nonneg.mpr (Real.one_le_cosh a)
  have hb : 0 ≤ 1 - Real.cos b :=
    sub_nonneg.mpr (Real.cos_le_one b)
  nlinarith [mul_nonneg ha hb]

/-- The exponential estimate for the real, symmetrized tilted symbol. -/
private lemma heatDecay_cosh_symbol_bound
    (t : ℝ) (ht : 0 ≤ t) (θ k : Fin d → ℝ) :
    Real.exp (t * C.spin *
      ∑ v ∈ C.support, C.J v *
        (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) *
          Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1)) ≤
      Real.exp (t * C.spin *
        ∑ v ∈ C.support, C.J v *
          (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
        Real.exp (-t * C.dispersion k) := by
  calc
    _ ≤ Real.exp (t * C.spin *
        ∑ v ∈ C.support, C.J v *
          ((Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1) -
            (1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ))))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left
            (heatDecay_cosh_cos_le _ _) (C.hJ_nonneg v))
        (mul_nonneg ht (heatDecay_spin_pos C).le)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      simp only [FiniteRangeCoupling.dispersion, mul_sub,
        Finset.sum_sub_distrib]
      ring

private lemma heatDecay_support_neg {v : Fin d → ℤ}
    (hv : v ∈ C.support) : -v ∈ C.support := by
  rw [C.hJ_support, C.hJ_symm]
  exact (C.hJ_support v).mp hv

private lemma heatDecay_sum_neg (f : (Fin d → ℤ) → ℝ) :
    (∑ v ∈ C.support, f (-v)) = ∑ v ∈ C.support, f v := by
  classical
  refine Finset.sum_bij (fun v _ => -v) ?_ ?_ ?_ ?_
  · intro v hv
    exact heatDecay_support_neg C hv
  · intro v hv w hw h
    exact neg_injective h
  · intro v hv
    exact ⟨-v, heatDecay_support_neg C hv, neg_neg v⟩
  · intro v hv
    rfl

/-- Pairing the jump `v` with `-v` replaces the real exponential by `cosh`. -/
private lemma heatDecay_symmetrize (θ k : Fin d → ℝ) :
    (∑ v ∈ C.support, C.J v *
      (Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) *
        Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1)) =
    ∑ v ∈ C.support, C.J v *
      (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) *
        Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1) := by
  let f : (Fin d → ℤ) → ℝ := fun v => C.J v *
    (Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) *
      Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1)
  let g : (Fin d → ℤ) → ℝ := fun v => C.J v *
    (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) *
      Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1)
  have hpair : ∀ v, f v + f (-v) = 2 * g v := by
    intro v
    dsimp [f, g]
    simp only [C.hJ_symm, Pi.neg_apply, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib, Real.cos_neg, Real.cosh_eq]
    ring
  have hs :
      (∑ v ∈ C.support, f v) + (∑ v ∈ C.support, f (-v)) =
        2 * ∑ v ∈ C.support, g v := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => hpair v)
  rw [heatDecay_sum_neg C f] at hs
  change (∑ v ∈ C.support, f v) = ∑ v ∈ C.support, g v
  linarith

private lemma heatDecay_symbol_re (t : ℝ) (θ k : Fin d → ℝ) :
    ((t : ℂ) * (C.spin : ℂ) *
      ∑ v ∈ C.support, (C.J v : ℂ) *
        (Complex.exp
          (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) -
            1)).re =
      t * C.spin *
        ∑ v ∈ C.support, C.J v *
          (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) *
            Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1) := by
  calc
    _ = t * C.spin *
        ∑ v ∈ C.support, C.J v *
          (Real.exp (∑ j : Fin d, θ j * (v j : ℝ)) *
            Real.cos (∑ j : Fin d, k j * (v j : ℝ)) - 1) := by
      simp [Complex.mul_re, Complex.mul_im, Complex.exp_re]
    _ = _ := by rw [heatDecay_symmetrize C θ k]

/-- The pointwise estimate for the full complex tilted integrand. -/
private lemma heatDecay_tilted_integrand_bound
    (t : ℝ) (ht : 0 ≤ t) (θ k : Fin d → ℝ) (y : Fin d → ℤ) :
    ‖Complex.exp ((t : ℂ) * (C.spin : ℂ) *
        ∑ v ∈ C.support, (C.J v : ℂ) *
          (Complex.exp
            (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) -
              1)) *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))‖ ≤
      Real.exp (t * C.spin *
        ∑ v ∈ C.support, C.J v *
          (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
        Real.exp (-t * C.dispersion k) := by
  have hphase :
      ‖Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, hphase, mul_one, Complex.norm_exp,
    heatDecay_symbol_re C t θ k]
  exact heatDecay_cosh_symbol_bound C t ht θ k

/-- The product Gaussian integral, before estimating its dependence on time. -/
private lemma heatDecay_gaussian_integral (b : ℝ) :
    (∫ k : Fin d → ℝ, Real.exp (-b * ∑ j : Fin d, (k j) ^ 2)) =
      (Real.sqrt (Real.pi / b)) ^ d := by
  calc
    _ = ∫ k : Fin d → ℝ, ∏ j : Fin d, Real.exp (-b * (k j) ^ 2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun k => by
        change Real.exp (-b * ∑ j : Fin d, (k j) ^ 2) =
          ∏ j : Fin d, Real.exp (-b * (k j) ^ 2)
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
    _ = (∫ x : ℝ, Real.exp (-b * x ^ 2)) ^ d := by
      simpa only [Fintype.card_fin] using
        (MeasureTheory.integral_fintype_prod_volume_eq_pow
          (ι := Fin d) (fun x : ℝ => Real.exp (-b * x ^ 2)))
    _ = _ := by
      first
      | rw [integral_gaussian]
      | rw [Real.integral_gaussian]

/-- Positivity of the computed integral also establishes Gaussian integrability. -/
private lemma heatDecay_gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable
      (fun k : Fin d → ℝ => Real.exp (-b * ∑ j : Fin d, (k j) ^ 2)) := by
  by_contra h
  have hp :
      0 < ∫ k : Fin d → ℝ, Real.exp (-b * ∑ j : Fin d, (k j) ^ 2) := by
    rw [heatDecay_gaussian_integral]
    exact pow_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)) d
  rw [integral_undef h] at hp
  exact (lt_irrefl 0) hp

/-- The Gaussian with parameter `c * (1 + t)` has the desired diffusive power. -/
private lemma heatDecay_gaussian_scaled (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    (∫ k : Fin d → ℝ,
      Real.exp (-(c * (1 + t)) * ∑ j : Fin d, (k j) ^ 2)) =
      (Real.pi / c) ^ ((d : ℝ) / 2) *
        (1 + t) ^ (-(d : ℝ) / 2) := by
  have hs : 0 < 1 + t := by linarith
  have hbase : 0 ≤ Real.pi / (c * (1 + t)) := by positivity
  have hdiv : Real.pi / (c * (1 + t)) = (Real.pi / c) / (1 + t) :=
    (div_div _ _ _).symm
  rw [heatDecay_gaussian_integral, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  have hexp : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
  rw [hexp, hdiv,
    Real.div_rpow (by positivity : 0 ≤ Real.pi / c) hs.le,
    div_eq_mul_inv, ← Real.rpow_neg hs.le]
  congr 2 <;> ring

/-- Removing a tilt whose scalar product dominates the desired spatial weight. -/
private lemma heatDecay_remove_tilt
    (t : ℝ) (y : Fin d → ℤ) (θ : Fin d → ℝ) (M : ℝ)
    (hθ : ‖y‖ / Real.sqrt (1 + t) ≤ ∑ j : Fin d, θ j * (y j : ℝ))
    (hbound :
      |siteKernel C t y * Real.exp (∑ j : Fin d, θ j * (y j : ℝ))| ≤ M) :
    |siteKernel C t y| ≤ M * decay t y := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hbound
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hbound
  have hcancel :
      Real.exp (∑ j : Fin d, θ j * (y j : ℝ)) *
        Real.exp (-(∑ j : Fin d, θ j * (y j : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp := mul_le_mul_of_nonneg_right hbound
    (Real.exp_pos (-(∑ j : Fin d, θ j * (y j : ℝ)))).le
  rw [mul_assoc, hcancel, mul_one] at hp
  unfold decay
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hθ)) hM)

/-- Integrating the pointwise tilted estimate leaves a real Gaussian-type integral. -/
private lemma heatDecay_tilted_kernel_bound
    (t : ℝ) (ht : 0 ≤ t) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    |siteKernel C t y * Real.exp (∑ j : Fin d, θ j * (y j : ℝ))| ≤
      ((2 * Real.pi) ^ d)⁻¹ *
        Real.exp (t * C.spin *
          ∑ v ∈ C.support, C.J v *
            (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
        (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) := by
  let F : (Fin d → ℝ) → ℂ := fun k =>
    Complex.exp ((t : ℂ) * (C.spin : ℂ) *
      ∑ v ∈ C.support, (C.J v : ℂ) *
        (Complex.exp
          (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))
  let A : ℝ := Real.exp (t * C.spin *
    ∑ v ∈ C.support, C.J v *
      (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1))
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hAbs : IntegrableOn (fun k => |(F k).re|) (brillouinZone d) :=
    heatDecay_integrableOn_of_continuous _
      (Complex.continuous_re.comp hF).abs
  have hG : Continuous (fun k : Fin d → ℝ =>
      A * Real.exp (-t * C.dispersion k)) := by
    exact continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (heatDecay_continuous_dispersion C)))
  have hGI := heatDecay_integrableOn_of_continuous _ hG
  have hint :
      |∫ k in brillouinZone d, (F k).re| ≤
        A * (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) := by
    calc
      _ ≤ ∫ k in brillouinZone d, |(F k).re| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (f := fun k : Fin d → ℝ => (F k).re)
            (μ := volume.restrict (brillouinZone d)))
      _ ≤ ∫ k in brillouinZone d, A * Real.exp (-t * C.dispersion k) := by
        apply integral_mono_ae hAbs hGI
        exact Filter.Eventually.of_forall fun k =>
          (Complex.abs_re_le_norm (F k)).trans
            (heatDecay_tilted_integrand_bound C t ht θ k y)
      _ = _ := by rw [integral_const_mul]
  have hpre : 0 < ((2 * Real.pi) ^ d)⁻¹ := by positivity
  rw [siteKernel_tilt]
  change |((2 * Real.pi) ^ d)⁻¹ * (∫ k in brillouinZone d, (F k).re)| ≤ _
  rw [abs_mul, abs_of_pos hpre]
  calc
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
        (A * (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k))) :=
      mul_le_mul_of_nonneg_left hint hpre.le
    _ = _ := by
      dsimp [A]
      ring

/-- The untilted estimate bounds every site by the value at the origin. -/
private lemma heatDecay_le_origin
    (t : ℝ) (ht : 0 ≤ t) (y : Fin d → ℤ) :
    |siteKernel C t y| ≤ siteKernel C t 0 := by
  simpa [siteKernel] using
    (heatDecay_tilted_kernel_bound C t ht (0 : Fin d → ℝ) y)

/--
Using all coordinate signs avoids choosing a coordinate attaining the supremum norm.
The resulting scalar product is the lattice `ℓ¹` norm divided by `√(1 + t)`.
-/
private lemma heatDecay_choose_tilt (t : ℝ) (y : Fin d → ℤ) :
    ∃ θ : Fin d → ℝ,
      ‖y‖ / Real.sqrt (1 + t) ≤ (∑ j : Fin d, θ j * (y j : ℝ)) ∧
      ∀ j : Fin d, |θ j| ≤ 1 / Real.sqrt (1 + t) := by
  classical
  let r : ℝ := 1 / Real.sqrt (1 + t)
  have hr : 0 ≤ r := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  let θ : Fin d → ℝ := fun j => if 0 ≤ y j then r else -r
  have hcast (n : ℤ) : |(n : ℝ)| = ‖n‖ := by
    first
    | simpa only [Real.norm_eq_abs] using (Int.norm_cast_real n)
    | simpa using (Int.norm_eq_abs n).symm
    | norm_cast
  have hsum : ‖y‖ ≤ ∑ j : Fin d, ‖y j‖ := by
    apply (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg (fun j _ => norm_nonneg (y j)))).mpr
    intro j
    exact Finset.single_le_sum
      (fun i _ => norm_nonneg (y i)) (Finset.mem_univ j)
  have hprod (j : Fin d) : θ j * (y j : ℝ) = r * ‖y j‖ := by
    dsimp only [θ]
    by_cases hj : 0 ≤ y j
    · have hj' : 0 ≤ (y j : ℝ) := by exact_mod_cast hj
      rw [if_pos hj, ← hcast (y j), abs_of_nonneg hj']
    · have hj' : (y j : ℝ) ≤ 0 := by
        exact_mod_cast (le_of_lt (lt_of_not_ge hj))
      rw [if_neg hj, ← hcast (y j), abs_of_nonpos hj']
      ring
  have habs (j : Fin d) : |θ j| ≤ r := by
    dsimp only [θ]
    split_ifs <;> simp [abs_of_nonneg hr]
  refine ⟨θ, ?_, habs⟩
  calc
    ‖y‖ / Real.sqrt (1 + t) = r * ‖y‖ := by
      dsimp [r]
      ring
    _ ≤ r * (∑ j : Fin d, ‖y j‖) :=
      mul_le_mul_of_nonneg_left hsum hr
    _ = ∑ j : Fin d, θ j * (y j : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (hprod j).symm)

/-- Coordinate bounds on a tilt control its scalar product with every jump. -/
private lemma heatDecay_tilt_dot_le
    (t : ℝ) (θ : Fin d → ℝ)
    (hθ : ∀ j : Fin d, |θ j| ≤ 1 / Real.sqrt (1 + t))
    (v : Fin d → ℤ) :
    |∑ j : Fin d, θ j * (v j : ℝ)| ≤
      (∑ j : Fin d, |(v j : ℝ)|) / Real.sqrt (1 + t) := by
  calc
    _ ≤ ∑ j : Fin d, |θ j * (v j : ℝ)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j : Fin d => θ j * (v j : ℝ)))
    _ ≤ ∑ j : Fin d, (1 / Real.sqrt (1 + t)) * |(v j : ℝ)| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hθ j) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      ring

/-- A bounded-interval quadratic estimate, using the exponential remainder near zero. -/
private lemma heatDecay_cosh_quadratic (L x : ℝ) (hx : |x| ≤ L) :
    Real.cosh x - 1 ≤ (1 + Real.exp L) * x ^ 2 := by
  by_cases hsmall : |x| ≤ 1
  · have hexp (z : ℝ) (hz : |z| ≤ 1) :
        Real.exp z - 1 - z ≤ z ^ 2 := by
      have hnorm : ‖z‖ ≤ 1 := by
        simpa only [Real.norm_eq_abs] using hz
      have h := Real.norm_exp_sub_one_sub_id_le hnorm
      have habs : |Real.exp z - 1 - z| ≤ z ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using h
      exact (le_abs_self _).trans habs
    have hp := hexp x hsmall
    have hn := hexp (-x) (by simpa only [abs_neg] using hsmall)
    have hc : Real.cosh x - 1 ≤ x ^ 2 := by
      rw [Real.cosh_eq]
      nlinarith
    exact hc.trans (by
      nlinarith [mul_nonneg (Real.exp_pos L).le (sq_nonneg x)])
  · have hlarge : 1 ≤ x ^ 2 := by
      have hgt : 1 < |x| := lt_of_not_ge hsmall
      nlinarith [sq_abs x]
    have hp : Real.exp x ≤ Real.exp L :=
      Real.exp_le_exp.mpr (abs_le.mp hx).2
    have hn : Real.exp (-x) ≤ Real.exp L := by
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp hx).1]
    have hc : Real.cosh x ≤ Real.exp L := by
      rw [Real.cosh_eq]
      linarith
    calc
      Real.cosh x - 1 ≤ Real.exp L := by linarith
      _ ≤ Real.exp L * x ^ 2 := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hlarge (Real.exp_pos L).le)
      _ ≤ (1 + Real.exp L) * x ^ 2 := by
        nlinarith [sq_nonneg x]

/-- The diffusive bound on the argument cancels the factor of time in the tilt cost. -/
private lemma heatDecay_timed_cosh_bound
    (t L x : ℝ) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hx : |x| ≤ L / Real.sqrt (1 + t)) :
    t * (Real.cosh x - 1) ≤ (1 + Real.exp L) * L ^ 2 := by
  have hs : 0 < Real.sqrt (1 + t) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsquare : (Real.sqrt (1 + t)) ^ 2 = 1 + t :=
    Real.sq_sqrt (by linarith)
  have hsone : 1 ≤ Real.sqrt (1 + t) := by
    nlinarith [Real.sqrt_nonneg (1 + t)]
  have hmul : |x| * Real.sqrt (1 + t) ≤ L :=
    (le_div_iff₀ hs).mp hx
  have hxL : |x| ≤ L := by
    calc
      |x| = |x| * 1 := (mul_one _).symm
      _ ≤ |x| * Real.sqrt (1 + t) :=
        mul_le_mul_of_nonneg_left hsone (abs_nonneg x)
      _ ≤ L := hmul
  have hxSq : x ^ 2 * (1 + t) ≤ L ^ 2 := by
    calc
      x ^ 2 * (1 + t) = (|x| * Real.sqrt (1 + t)) ^ 2 := by
        rw [mul_pow, sq_abs, hsquare]
      _ ≤ L ^ 2 := by
        have h := mul_self_le_mul_self
          (mul_nonneg (abs_nonneg x) hs.le) hmul
        nlinarith
  have htxSq : t * x ^ 2 ≤ L ^ 2 := by
    nlinarith [sq_nonneg x]
  calc
    t * (Real.cosh x - 1) ≤ t * ((1 + Real.exp L) * x ^ 2) :=
      mul_le_mul_of_nonneg_left (heatDecay_cosh_quadratic L x hxL) ht
    _ = (1 + Real.exp L) * (t * x ^ 2) := by ring
    _ ≤ (1 + Real.exp L) * L ^ 2 :=
      mul_le_mul_of_nonneg_left htxSq (by positivity)

/-- The total cost of every admissible tilt is bounded independently of time. -/
private lemma heatDecay_tilt_cost :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ θ : Fin d → ℝ,
        (∀ j : Fin d, |θ j| ≤ 1 / Real.sqrt (1 + t)) →
        t * C.spin *
          ∑ v ∈ C.support, C.J v *
            (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1) ≤ M := by
  let L : (Fin d → ℤ) → ℝ := fun v => ∑ j : Fin d, |(v j : ℝ)|
  let Q : (Fin d → ℤ) → ℝ := fun v => (1 + Real.exp (L v)) * (L v) ^ 2
  have hQ (v : Fin d → ℤ) : 0 ≤ Q v := by
    dsimp [Q]
    positivity
  refine ⟨C.spin * ∑ v ∈ C.support, C.J v * Q v, ?_, ?_⟩
  · exact mul_nonneg (heatDecay_spin_pos C).le
      (Finset.sum_nonneg fun v _ => mul_nonneg (C.hJ_nonneg v) (hQ v))
  · intro t ht θ hθ
    calc
      t * C.spin *
          ∑ v ∈ C.support, C.J v *
            (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1) =
          C.spin * ∑ v ∈ C.support, C.J v *
            (t * (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
      _ ≤ C.spin * ∑ v ∈ C.support, C.J v * Q v := by
        apply mul_le_mul_of_nonneg_left _ (heatDecay_spin_pos C).le
        apply Finset.sum_le_sum
        intro v hv
        apply mul_le_mul_of_nonneg_left _ (C.hJ_nonneg v)
        exact heatDecay_timed_cosh_bound t (L v)
          (∑ j : Fin d, θ j * (v j : ℝ)) ht
          (Finset.sum_nonneg fun j _ => abs_nonneg _)
          (heatDecay_tilt_dot_le t θ hθ v)

/-- The precise coercivity input needed for the Gaussian comparison. -/
private lemma heatDecay_coercive_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ brillouinZone d,
      c * (∑ j : Fin d, (k j) ^ 2) ≤ C.dispersion k := by
  exact C.dispersion_coercive

/--
Adding `1` to time costs only a bounded exponential on the zone, so one Gaussian comparison
handles both small and large times.
-/
private lemma heatDecay_dispersion_integral_decay_of_coercive
    (c : ℝ) (hc : 0 < c)
    (hcoercive : ∀ k ∈ brillouinZone d,
      c * (∑ j : Fin d, (k j) ^ 2) ≤ C.dispersion k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ), 0 ≤ t →
      ((2 * Real.pi) ^ d)⁻¹ *
          (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
        K * (1 + t) ^ (-(d : ℝ) / 2) := by
  let B : ℝ := (d : ℝ) * Real.pi ^ 2
  let A : ℝ := Real.exp (c * B)
  let P : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let H : ℝ := (Real.pi / c) ^ ((d : ℝ) / 2)
  have hA : 0 < A := Real.exp_pos _
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hH : 0 < H :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _
  refine ⟨P * A * H, mul_pos (mul_pos hP hA) hH, ?_⟩
  intro t ht
  let b : ℝ := c * (1 + t)
  let G : (Fin d → ℝ) → ℝ :=
    fun k => Real.exp (-b * ∑ j : Fin d, (k j) ^ 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hG : Integrable G := heatDecay_gaussian_integrable hb
  have hsrc :
      IntegrableOn (fun k => Real.exp (-t * C.dispersion k)) (brillouinZone d) :=
    heatDecay_integrableOn_of_continuous _
      (Real.continuous_exp.comp
        (continuous_const.mul (heatDecay_continuous_dispersion C)))
  have htarg : IntegrableOn (fun k => A * G k) (brillouinZone d) :=
    (hG.const_mul A).integrableOn
  have hpoint : ∀ k ∈ brillouinZone d,
      Real.exp (-t * C.dispersion k) ≤ A * G k := by
    intro k hk
    have hq := mul_le_mul_of_nonneg_left
      (heatDecay_zone_sq_sum_le k hk) hc.le
    have htq := mul_le_mul_of_nonneg_left (hcoercive k hk) ht
    dsimp only [A, G, b]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -t * C.dispersion k ≤
      c * ((d : ℝ) * Real.pi ^ 2) +
        -(c * (1 + t)) * (∑ j : Fin d, (k j) ^ 2)
    nlinarith only [hq, htq]
  have hz : MeasurableSet (brillouinZone d) :=
    heatDecay_zone_compact.isClosed.measurableSet
  have hlocal :
      (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
        ∫ k in brillouinZone d, A * G k := by
    apply integral_mono_ae hsrc htarg
    filter_upwards [ae_restrict_mem hz] with k hk
    exact hpoint k hk
  have hglobal :
      (∫ k in brillouinZone d, G k) ≤ ∫ k, G k := by
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun k => (Real.exp_pos _).le) hG
  have hint :
      (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
        A * (∫ k, G k) := by
    calc
      _ ≤ ∫ k in brillouinZone d, A * G k := hlocal
      _ = A * (∫ k in brillouinZone d, G k) := by rw [integral_const_mul]
      _ ≤ A * (∫ k, G k) :=
        mul_le_mul_of_nonneg_left hglobal hA.le
  have hscaled :
      (∫ k, G k) = H * (1 + t) ^ (-(d : ℝ) / 2) := by
    simpa only [G, b, H] using
      (heatDecay_gaussian_scaled (d := d) c t hc ht)
  change P * (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
    (P * A * H) * (1 + t) ^ (-(d : ℝ) / 2)
  calc
    _ ≤ P * (A * (∫ k, G k)) :=
      mul_le_mul_of_nonneg_left hint hP.le
    _ = _ := by
      rw [hscaled]
      ring

/-- The remaining size input is the untilted, normalized dispersion integral estimate. -/
private lemma heatDecay_dispersion_integral_decay :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ), 0 ≤ t →
      ((2 * Real.pi) ^ d)⁻¹ *
          (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
        K * (1 + t) ^ (-(d : ℝ) / 2) := by
  obtain ⟨c, hc, hcoercive⟩ := heatDecay_coercive_bound C
  exact heatDecay_dispersion_integral_decay_of_coercive C c hc hcoercive

/--
The remaining analytic input is uniform over all tilts with the prescribed coordinate bounds.
It combines the bounded tilt cost with diffusive decay of the real dispersion integral.
-/
private lemma heatDecay_uniform_tilt_gaussian :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ θ : Fin d → ℝ,
        (∀ j : Fin d, |θ j| ≤ 1 / Real.sqrt (1 + t)) →
        ((2 * Real.pi) ^ d)⁻¹ *
            Real.exp (t * C.spin *
              ∑ v ∈ C.support, C.J v *
                (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
            (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
          K * (1 + t) ^ (-(d : ℝ) / 2) := by
  obtain ⟨M, hM, hcost⟩ := heatDecay_tilt_cost C
  obtain ⟨K, hK, hgaussian⟩ := heatDecay_dispersion_integral_decay C
  refine ⟨Real.exp M * K, mul_pos (Real.exp_pos M) hK, ?_⟩
  intro t ht θ hθ
  have hpre : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have hI : 0 ≤ ∫ k in brillouinZone d, Real.exp (-t * C.dispersion k) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  calc
    ((2 * Real.pi) ^ d)⁻¹ *
          Real.exp (t * C.spin *
            ∑ v ∈ C.support, C.J v *
              (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
          (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
        ((2 * Real.pi) ^ d)⁻¹ * Real.exp M *
          (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (hcost t ht θ hθ)) hpre) hI
    _ = Real.exp M * (((2 * Real.pi) ^ d)⁻¹ *
        (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k))) := by ring
    _ ≤ Real.exp M * (K * (1 + t) ^ (-(d : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hgaussian t ht) (Real.exp_pos M).le
    _ = (Real.exp M * K) * (1 + t) ^ (-(d : ℝ) / 2) := by ring

/--
The remaining real-variable input for the size estimate: choose a spatial tilt and bound its
cost together with the Gaussian integral. No heat kernel or complex integral occurs here.
-/
private lemma heatDecay_tilt_choice_gaussian :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) (y : Fin d → ℤ), 0 ≤ t →
      ∃ θ : Fin d → ℝ,
        ‖y‖ / Real.sqrt (1 + t) ≤ (∑ j : Fin d, θ j * (y j : ℝ)) ∧
        ((2 * Real.pi) ^ d)⁻¹ *
            Real.exp (t * C.spin *
              ∑ v ∈ C.support, C.J v *
                (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
            (∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)) ≤
          K * (1 + t) ^ (-(d : ℝ) / 2) := by
  obtain ⟨K, hK, hbound⟩ := heatDecay_uniform_tilt_gaussian C
  refine ⟨K, hK, ?_⟩
  intro t y ht
  obtain ⟨θ, hspatial, hcoord⟩ := heatDecay_choose_tilt t y
  exact ⟨θ, hspatial, hbound t ht θ hcoord⟩

theorem siteKernel_le : ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) (y : Fin d → ℤ), 0 ≤ t →
    |siteKernel C t y| ≤ K * (1 + t) ^ (-(d : ℝ) / 2) * decay t y := by
  obtain ⟨K, hK, hbound⟩ := heatDecay_tilt_choice_gaussian C
  refine ⟨K, hK, ?_⟩
  intro t y ht
  obtain ⟨θ, hθ, hGaussian⟩ := hbound t y ht
  exact heatDecay_remove_tilt C t y θ
    (K * (1 + t) ^ (-(d : ℝ) / 2)) hθ
    ((heatDecay_tilted_kernel_bound C t ht θ y).trans hGaussian)

/-- First-order exponential remainder, with no smallness assumption. -/
private lemma heatDecay_complex_exp_sub_one_bound (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using (Complex.norm_exp_sub_sum_le_norm_mul_exp z 1)

/-- The linear terms cancel in the symmetric second difference. -/
private lemma heatDecay_complex_exp_second_bound (z : ℂ) :
    ‖Complex.exp z + Complex.exp (-z) - 2‖ ≤
      2 * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  have hrem (w : ℂ) :
      ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
    have hsum :
        (∑ m ∈ Finset.range 2, w ^ m / (Nat.factorial m : ℂ)) = 1 + w := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at h
    calc
      _ = ‖Complex.exp w - (1 + w)‖ := by
        congr 1
        ring
      _ ≤ _ := h
  have hn := hrem (-z)
  simp only [norm_neg] at hn
  calc
    _ = ‖(Complex.exp z - 1 - z) +
        (Complex.exp (-z) - 1 - (-z))‖ := by
      congr 1
      ring
    _ ≤ ‖Complex.exp z - 1 - z‖ +
        ‖Complex.exp (-z) - 1 - (-z)‖ := norm_add_le _ _
    _ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ +
        ‖z‖ ^ 2 * Real.exp ‖z‖ := add_le_add (hrem z) hn
    _ = _ := by ring

/-- A coordinate bound on the real tilt controls the entire complex jump argument. -/
private lemma heatDecay_complex_dot_bound
    (r : ℝ) (θ k : Fin d → ℝ)
    (hθ : ∀ j : Fin d, |θ j| ≤ r) (v : Fin d → ℤ) :
    ‖∑ j : Fin d,
        ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)‖ ≤
      (∑ j : Fin d, ‖(v j : ℂ)‖) * (r + ‖k‖) := by
  calc
    _ ≤ ∑ j : Fin d,
        ‖((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (r + ‖k‖) * ‖(v j : ℂ)‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hkj : |k j| ≤ ‖k‖ := by
        have hpi : ∀ i : Fin d, ‖k i‖ ≤ ‖k‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg k)).mp le_rfl
        simpa only [Real.norm_eq_abs] using hpi j
      calc
        _ ≤ ‖(θ j : ℂ)‖ + ‖Complex.I * (k j : ℂ)‖ := norm_add_le _ _
        _ = |θ j| + |k j| := by simp [norm_mul, Real.norm_eq_abs]
        _ ≤ r + ‖k‖ := add_le_add (hθ j) hkj
    _ = _ := by
      rw [← Finset.mul_sum]
      ring

/-- The supremum norm is controlled by the Euclidean quadratic form. -/
private lemma heatDecay_norm_sq_le_sum_sq (k : Fin d → ℝ) :
    ‖k‖ ^ 2 ≤ ∑ j : Fin d, (k j) ^ 2 := by
  have hq : 0 ≤ ∑ j : Fin d, (k j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  have hsquare :
      (Real.sqrt (∑ j : Fin d, (k j) ^ 2)) ^ 2 =
        ∑ j : Fin d, (k j) ^ 2 := Real.sq_sqrt hq
  have hn : ‖k‖ ≤ Real.sqrt (∑ j : Fin d, (k j) ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    have hj : (k j) ^ 2 ≤ ∑ i : Fin d, (k i) ^ 2 :=
      Finset.single_le_sum
        (fun i _ => sq_nonneg (k i)) (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (k j), abs_nonneg (k j), Real.sqrt_nonneg
      (∑ i : Fin d, (k i) ^ 2)]
  have hm := mul_self_le_mul_self (norm_nonneg k) hn
  nlinarith only [hm, hsquare]

/-- A polynomial factor can be absorbed by half of an exponential. -/
private lemma heatDecay_exp_absorb_linear (u : ℝ) :
    u * Real.exp (-u) ≤ 1 := by
  have hu : u ≤ Real.exp u := by
    linarith [Real.add_one_le_exp u]
  calc
    _ ≤ Real.exp u * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- A useful form of the second-moment Gaussian estimate. -/
private lemma heatDecay_gaussian_linear_absorb
    (a q : ℝ) (ha : 0 < a) :
    q * Real.exp (-a * q) ≤
      (2 / a) * Real.exp (-(a / 2) * q) := by
  have hu :
      ((a / 2) * q) * Real.exp (-(a / 2) * q) ≤ 1 := by
    simpa only [neg_mul] using
      (heatDecay_exp_absorb_linear ((a / 2) * q))
  have hhalf :
      q * Real.exp (-(a / 2) * q) ≤ 2 / a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hu]
  have hsplit :
      Real.exp (-a * q) =
        Real.exp (-(a / 2) * q) * Real.exp (-(a / 2) * q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (q * Real.exp (-(a / 2) * q)) *
        Real.exp (-(a / 2) * q) := by rw [hsplit]; ring
    _ ≤ (2 / a) * Real.exp (-(a / 2) * q) :=
      mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le

private lemma heatDecay_gaussian_norm_sq_absorb
    (a : ℝ) (ha : 0 < a) (k : Fin d → ℝ) :
    ‖k‖ ^ 2 * Real.exp (-a * ∑ j : Fin d, (k j) ^ 2) ≤
      (2 / a) * Real.exp (-(a / 2) * ∑ j : Fin d, (k j) ^ 2) := by
  exact (mul_le_mul_of_nonneg_right
    (heatDecay_norm_sq_le_sum_sq k) (Real.exp_pos _).le).trans
      (heatDecay_gaussian_linear_absorb a
        (∑ j : Fin d, (k j) ^ 2) ha)

/-- The rescaled first-difference weight has a quadratic bound with constant term `2`. -/
private lemma heatDecay_scaled_spatial_weight_sq
    (t : ℝ) (ht : 0 ≤ t) (k : Fin d → ℝ) :
    (Real.sqrt (1 + t) *
        (1 / Real.sqrt (1 + t) + ‖k‖)) ^ 2 ≤
      2 + 2 * (1 + t) * (∑ j : Fin d, (k j) ^ 2) := by
  have hs : 0 < Real.sqrt (1 + t) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsquare : (Real.sqrt (1 + t)) ^ 2 = 1 + t :=
    Real.sq_sqrt (by linarith)
  have hcancel :
      Real.sqrt (1 + t) * (1 / Real.sqrt (1 + t)) = 1 := by
    field_simp [ne_of_gt hs]
  have heq :
      Real.sqrt (1 + t) * (1 / Real.sqrt (1 + t) + ‖k‖) =
        1 + Real.sqrt (1 + t) * ‖k‖ := by
    rw [mul_add, hcancel]
  have hpow :
      (Real.sqrt (1 + t) * ‖k‖) ^ 2 = (1 + t) * ‖k‖ ^ 2 := by
    rw [mul_pow, hsquare]
  have hmul := mul_le_mul_of_nonneg_left
    (heatDecay_norm_sq_le_sum_sq k)
    (show 0 ≤ 2 * (1 + t) by positivity)
  rw [heq]
  nlinarith only [hpow, hmul,
    sq_nonneg (Real.sqrt (1 + t) * ‖k‖ - 1)]

/--
Both the first and second rescaled weights are absorbed by half of the Gaussian.
Apply this with `s = 1 + t`, `q = ∑ j, (k j)^2`, and
`w = sqrt (1 + t) * (1 / sqrt (1 + t) + ‖k‖)`.
-/
private lemma heatDecay_gaussian_weight_absorb
    (c s q w : ℝ) (hc : 0 < c) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hw : w ^ 2 ≤ 2 + 2 * s * q) :
    w * Real.exp (-c * s * q) ≤
        (3 + 4 / c) * Real.exp (-(c / 2) * s * q) ∧
      w ^ 2 * Real.exp (-c * s * q) ≤
        (3 + 4 / c) * Real.exp (-(c / 2) * s * q) := by
  let u : ℝ := (c / 2) * s * q
  have hu0 : 0 ≤ u := by
    dsimp [u]
    positivity
  have hE : Real.exp (-u) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hu0)
      _ = 1 := Real.exp_zero
  have hterm : s * q * Real.exp (-u) ≤ 2 / c := by
    have h := heatDecay_exp_absorb_linear u
    have hid :
        u * Real.exp (-u) =
          (c / 2) * (s * q * Real.exp (-u)) := by
      dsimp [u]
      ring
    rw [hid] at h
    apply (le_div_iff₀ hc).mpr
    nlinarith only [h]
  have hsecond :
      w ^ 2 * Real.exp (-u) ≤ 2 + 4 / c := by
    calc
      _ ≤ (2 + 2 * s * q) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hw (Real.exp_pos (-u)).le
      _ = 2 * Real.exp (-u) + 2 * (s * q * Real.exp (-u)) := by ring
      _ ≤ 2 * 1 + 2 * (2 / c) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hE (by norm_num))
          (mul_le_mul_of_nonneg_left hterm (by norm_num))
      _ = 2 + 4 / c := by ring
  have hfirst :
      w * Real.exp (-u) ≤ 3 + 4 / c := by
    have hw' : w ≤ 1 + w ^ 2 := by
      nlinarith [sq_nonneg (w - 1)]
    have h := mul_le_mul_of_nonneg_right hw' (Real.exp_pos (-u)).le
    nlinarith only [h, hsecond, hE]
  have hsplit :
      Real.exp (-c * s * q) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  have hright :
      Real.exp (-(c / 2) * s * q) = Real.exp (-u) := by
    congr 1
    dsimp [u]
    ring
  constructor
  · calc
      _ = (w * Real.exp (-u)) * Real.exp (-u) := by rw [hsplit]; ring
      _ ≤ (3 + 4 / c) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hfirst (Real.exp_pos _).le
      _ = _ := by rw [hright]
  · have hsecond' :
        w ^ 2 * Real.exp (-u) ≤ 3 + 4 / c := by
      linarith only [hsecond]
    calc
      _ = (w ^ 2 * Real.exp (-u)) * Real.exp (-u) := by rw [hsplit]; ring
      _ ≤ (3 + 4 / c) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hsecond' (Real.exp_pos _).le
      _ = _ := by rw [hright]

/-- The first two rescaled spatial moments have the same decay as the size integral. -/
private lemma heatDecay_rescaled_moment_decay :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ n : ℕ, (n = 1 ∨ n = 2) →
        ((2 * Real.pi) ^ d)⁻¹ *
            (∫ k in brillouinZone d,
              (Real.sqrt (1 + t) *
                (1 / Real.sqrt (1 + t) + ‖k‖)) ^ n *
                  Real.exp (-t * C.dispersion k)) ≤
          K * (1 + t) ^ (-(d : ℝ) / 2) := by
  obtain ⟨c, hc, hcoercive⟩ := heatDecay_coercive_bound C
  let B : ℝ := (d : ℝ) * Real.pi ^ 2
  let A : ℝ := Real.exp (c * B)
  let D : ℝ := 3 + 4 / c
  let P : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let H : ℝ := (Real.pi / (c / 2)) ^ ((d : ℝ) / 2)
  have hcHalf : 0 < c / 2 := by positivity
  have hA : 0 < A := Real.exp_pos _
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hH : 0 < H :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hcHalf) _
  refine ⟨P * (A * D) * H, mul_pos (mul_pos hP (mul_pos hA hD)) hH, ?_⟩
  intro t ht n hn
  let W : (Fin d → ℝ) → ℝ := fun k =>
    Real.sqrt (1 + t) * (1 / Real.sqrt (1 + t) + ‖k‖)
  let b : ℝ := (c / 2) * (1 + t)
  let G : (Fin d → ℝ) → ℝ := fun k =>
    Real.exp (-b * ∑ j : Fin d, (k j) ^ 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hW : Continuous W := by
    dsimp [W]
    fun_prop
  have hW0 (k : Fin d → ℝ) : 0 ≤ W k := by
    dsimp [W]
    positivity
  have hG : Integrable G := heatDecay_gaussian_integrable hb
  have hsrc :
      IntegrableOn
        (fun k => (W k) ^ n * Real.exp (-t * C.dispersion k))
        (brillouinZone d) :=
    heatDecay_integrableOn_of_continuous _
      ((hW.pow n).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (heatDecay_continuous_dispersion C))))
  have htarg :
      IntegrableOn (fun k => (A * D) * G k) (brillouinZone d) :=
    (hG.const_mul (A * D)).integrableOn
  have habsorb (k : Fin d → ℝ) :
      (W k) ^ n * Real.exp (-c * (1 + t) * ∑ j : Fin d, (k j) ^ 2) ≤
        D * G k := by
    have h := heatDecay_gaussian_weight_absorb
      c (1 + t) (∑ j : Fin d, (k j) ^ 2) (W k) hc
      (by linarith)
      (Finset.sum_nonneg fun j _ => sq_nonneg (k j))
      (heatDecay_scaled_spatial_weight_sq t ht k)
    rcases hn with rfl | rfl
    · simpa only [pow_one, D, G, b, neg_mul] using h.1
    · simpa only [D, G, b, neg_mul] using h.2
  have hplain (k : Fin d → ℝ) (hk : k ∈ brillouinZone d) :
      Real.exp (-t * C.dispersion k) ≤
        A * Real.exp (-c * (1 + t) * ∑ j : Fin d, (k j) ^ 2) := by
    have hq := mul_le_mul_of_nonneg_left
      (heatDecay_zone_sq_sum_le k hk) hc.le
    have htq := mul_le_mul_of_nonneg_left (hcoercive k hk) ht
    dsimp only [A]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -t * C.dispersion k ≤
      c * ((d : ℝ) * Real.pi ^ 2) +
        -c * (1 + t) * (∑ j : Fin d, (k j) ^ 2)
    nlinarith only [hq, htq]
  have hpoint (k : Fin d → ℝ) (hk : k ∈ brillouinZone d) :
      (W k) ^ n * Real.exp (-t * C.dispersion k) ≤ (A * D) * G k := by
    calc
      _ ≤ (W k) ^ n *
          (A * Real.exp (-c * (1 + t) * ∑ j : Fin d, (k j) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hplain k hk) (pow_nonneg (hW0 k) n)
      _ = A *
          ((W k) ^ n * Real.exp (-c * (1 + t) * ∑ j : Fin d, (k j) ^ 2)) := by
        ring
      _ ≤ A * (D * G k) :=
        mul_le_mul_of_nonneg_left (habsorb k) hA.le
      _ = (A * D) * G k := by ring
  have hz : MeasurableSet (brillouinZone d) :=
    heatDecay_zone_compact.isClosed.measurableSet
  have hlocal :
      (∫ k in brillouinZone d, (W k) ^ n * Real.exp (-t * C.dispersion k)) ≤
        ∫ k in brillouinZone d, (A * D) * G k := by
    apply integral_mono_ae hsrc htarg
    filter_upwards [ae_restrict_mem hz] with k hk
    exact hpoint k hk
  have hglobal :
      (∫ k in brillouinZone d, G k) ≤ ∫ k, G k := by
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun k => (Real.exp_pos _).le) hG
  have hint :
      (∫ k in brillouinZone d, (W k) ^ n * Real.exp (-t * C.dispersion k)) ≤
        (A * D) * (∫ k, G k) := by
    calc
      _ ≤ ∫ k in brillouinZone d, (A * D) * G k := hlocal
      _ = (A * D) * (∫ k in brillouinZone d, G k) := by
        rw [integral_const_mul]
      _ ≤ (A * D) * (∫ k, G k) :=
        mul_le_mul_of_nonneg_left hglobal (mul_pos hA hD).le
  have hscaled :
      (∫ k, G k) = H * (1 + t) ^ (-(d : ℝ) / 2) := by
    simpa only [G, b, H] using
      (heatDecay_gaussian_scaled (d := d) (c / 2) t hcHalf ht)
  change P *
      (∫ k in brillouinZone d, (W k) ^ n * Real.exp (-t * C.dispersion k)) ≤
    (P * (A * D) * H) * (1 + t) ^ (-(d : ℝ) / 2)
  calc
    _ ≤ P * ((A * D) * (∫ k, G k)) :=
      mul_le_mul_of_nonneg_left hint hP.le
    _ = _ := by
      rw [hscaled]
      ring

/-- Removing the rescaling gives the extra half-power for each spatial difference. -/
private lemma heatDecay_spatial_moment_decay :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ n : ℕ, (n = 1 ∨ n = 2) →
        ((2 * Real.pi) ^ d)⁻¹ *
            (∫ k in brillouinZone d,
              (1 / Real.sqrt (1 + t) + ‖k‖) ^ n *
                Real.exp (-t * C.dispersion k)) ≤
          K * (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2) := by
  obtain ⟨K, hK, hrescaled⟩ := heatDecay_rescaled_moment_decay C
  refine ⟨K, hK, ?_⟩
  intro t ht n hn
  have hs : 0 < 1 + t := by linarith
  have hsqrt : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr hs
  have hpow :
      (Real.sqrt (1 + t)) ^ n = (1 + t) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1 <;> ring
  have htime :
      (1 + t) ^ (-(d : ℝ) / 2) =
        (Real.sqrt (1 + t)) ^ n *
          (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2) := by
    rw [hpow, ← Real.rpow_add hs]
    congr 1 <;> ring
  have hIntegral :
      (∫ k in brillouinZone d,
        (Real.sqrt (1 + t) *
          (1 / Real.sqrt (1 + t) + ‖k‖)) ^ n *
            Real.exp (-t * C.dispersion k)) =
      (Real.sqrt (1 + t)) ^ n *
        (∫ k in brillouinZone d,
          (1 / Real.sqrt (1 + t) + ‖k‖) ^ n *
            Real.exp (-t * C.dispersion k)) := by
    calc
      _ = ∫ k in brillouinZone d,
          (Real.sqrt (1 + t)) ^ n *
            ((1 / Real.sqrt (1 + t) + ‖k‖) ^ n *
              Real.exp (-t * C.dispersion k)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k => by
          dsimp only
          rw [mul_pow, mul_assoc]
      _ = _ := by rw [integral_const_mul]
  have hbound := hrescaled t ht n hn
  rw [hIntegral, htime] at hbound
  suffices hscaled :
      (Real.sqrt (1 + t)) ^ n *
          (((2 * Real.pi) ^ d)⁻¹ *
            (∫ k in brillouinZone d,
              (1 / Real.sqrt (1 + t) + ‖k‖) ^ n *
                Real.exp (-t * C.dispersion k))) ≤
        (Real.sqrt (1 + t)) ^ n *
          (K * (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2)) by
    by_contra hnot
    exact (not_lt_of_ge hscaled)
      (mul_lt_mul_of_pos_left (lt_of_not_ge hnot) (pow_pos hsqrt n))
  calc
    (Real.sqrt (1 + t)) ^ n *
        (((2 * Real.pi) ^ d)⁻¹ *
          (∫ k in brillouinZone d,
            (1 / Real.sqrt (1 + t) + ‖k‖) ^ n *
              Real.exp (-t * C.dispersion k))) =
        ((2 * Real.pi) ^ d)⁻¹ *
          ((Real.sqrt (1 + t)) ^ n *
            (∫ k in brillouinZone d,
              (1 / Real.sqrt (1 + t) + ‖k‖) ^ n *
                Real.exp (-t * C.dispersion k))) := by ring
    _ ≤ K *
        ((Real.sqrt (1 + t)) ^ n *
          (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2)) := hbound
    _ = (Real.sqrt (1 + t)) ^ n *
        (K * (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2)) := by ring

private def heatDecay_jump (θ k : Fin d → ℝ) (v : Fin d → ℤ) : ℂ :=
  ∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)

private def heatDecay_fourier
    (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (C.spin : ℂ) *
    ∑ v ∈ C.support, (C.J v : ℂ) *
      (Complex.exp
        (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
    Complex.exp (-heatDecay_jump θ k y)

private def heatDecay_difference
    (n : ℕ) (f : (Fin d → ℤ) → ℝ) (y v : Fin d → ℤ) : ℝ :=
  if n = 1 then f (y + v) - f y
  else f (y + v) + f (y - v) - 2 * f y

private def heatDecay_multiplier (n : ℕ) (z : ℂ) : ℂ :=
  if n = 1 then Complex.exp (-z) - 1
  else Complex.exp (-z) + Complex.exp z - 2

/-- Put the spatial tilt inside the Fourier integrand. -/
private lemma heatDecay_fourier_representation
    (t : ℝ) (θ : Fin d → ℝ) (y : Fin d → ℤ) :
    siteKernel C t y =
      ((2 * Real.pi) ^ d)⁻¹ *
        ∫ k in brillouinZone d, (heatDecay_fourier C t θ y k).re := by
  let a : ℝ := ∑ j : Fin d, θ j * (y j : ℝ)
  let F : (Fin d → ℝ) → ℂ := fun k =>
    Complex.exp ((t : ℂ) * (C.spin : ℂ) *
      ∑ v ∈ C.support, (C.J v : ℂ) *
        (Complex.exp
          (∑ j : Fin d, ((θ j : ℂ) + Complex.I * (k j : ℂ)) * (v j : ℂ)) - 1)) *
      Complex.exp (-(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)))
  have he : Complex.exp ((-a : ℝ) : ℂ) = (Real.exp (-a) : ℂ) := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have hpoint (k : Fin d → ℝ) :
      heatDecay_fourier C t θ y k = (Real.exp (-a) : ℂ) * F k := by
    have hz :
        -heatDecay_jump θ k y =
          ((-a : ℝ) : ℂ) +
            -(Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) := by
      apply Complex.ext <;>
        simp [heatDecay_jump, a, Complex.mul_re, Complex.mul_im]
    dsimp only [heatDecay_fourier, F]
    rw [hz, Complex.exp_add, he]
    ring
  have hre (k : Fin d → ℝ) :
      (heatDecay_fourier C t θ y k).re = Real.exp (-a) * (F k).re := by
    rw [hpoint]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hint :
      ((2 * Real.pi) ^ d)⁻¹ *
          (∫ k in brillouinZone d, (heatDecay_fourier C t θ y k).re) =
        Real.exp (-a) * (siteKernel C t y * Real.exp a) := by
    calc
      _ = Real.exp (-a) *
          (((2 * Real.pi) ^ d)⁻¹ * (∫ k in brillouinZone d, (F k).re)) := by
        simp_rw [hre]
        rw [integral_const_mul]
        ring
      _ = _ := by
        rw [siteKernel_tilt C t θ y]
  have hcancel : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    siteKernel C t y = siteKernel C t y * (Real.exp (-a) * Real.exp a) := by
      rw [hcancel, mul_one]
    _ = Real.exp (-a) * (siteKernel C t y * Real.exp a) := by ring
    _ = _ := hint.symm

private lemma heatDecay_fourier_bound
    (t : ℝ) (ht : 0 ≤ t) (θ k : Fin d → ℝ) (y : Fin d → ℤ) :
    ‖heatDecay_fourier C t θ y k‖ ≤
      Real.exp (t * C.spin *
        ∑ v ∈ C.support, C.J v *
          (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
        Real.exp (-t * C.dispersion k) *
          Real.exp (-(∑ j : Fin d, θ j * (y j : ℝ))) := by
  have hre :
      (-heatDecay_jump θ k y).re = -(∑ j : Fin d, θ j * (y j : ℝ)) := by
    simp [heatDecay_jump, Complex.mul_re, Complex.mul_im]
  rw [heatDecay_fourier, norm_mul, Complex.norm_exp, Complex.norm_exp,
    heatDecay_symbol_re C t θ k, hre]
  exact mul_le_mul_of_nonneg_right
    (heatDecay_cosh_symbol_bound C t ht θ k) (Real.exp_pos _).le

/-- Both differences are represented by their corresponding exponential multiplier. -/
private lemma heatDecay_difference_integral
    (t : ℝ) (θ : Fin d → ℝ) (y v : Fin d → ℤ) (n : ℕ) :
    heatDecay_difference n (siteKernel C t) y v =
      ((2 * Real.pi) ^ d)⁻¹ *
        ∫ k in brillouinZone d,
          (heatDecay_fourier C t θ y k *
            heatDecay_multiplier n (heatDecay_jump θ k v)).re := by
  classical
  have hI (x : Fin d → ℤ) :
      IntegrableOn (fun k => (heatDecay_fourier C t θ x k).re)
        (brillouinZone d) := by
    apply heatDecay_integrableOn_of_continuous
    dsimp [heatDecay_fourier, heatDecay_jump]
    fun_prop
  have hp (k : Fin d → ℝ) :
      heatDecay_fourier C t θ (y + v) k =
        heatDecay_fourier C t θ y k * Complex.exp (-heatDecay_jump θ k v) := by
    have hz :
        heatDecay_jump θ k (y + v) =
          heatDecay_jump θ k y + heatDecay_jump θ k v := by
      simp [heatDecay_jump, Pi.add_apply, Int.cast_add, mul_add,
        Finset.sum_add_distrib]
    simp only [heatDecay_fourier, hz, neg_add, Complex.exp_add]
    ring
  have hm (k : Fin d → ℝ) :
      heatDecay_fourier C t θ (y - v) k =
        heatDecay_fourier C t θ y k * Complex.exp (heatDecay_jump θ k v) := by
    have hz :
        heatDecay_jump θ k (y - v) =
          heatDecay_jump θ k y - heatDecay_jump θ k v := by
      simp [heatDecay_jump, Pi.sub_apply, Int.cast_sub, mul_sub,
        Finset.sum_sub_distrib]
    have hz' :
        -(heatDecay_jump θ k y - heatDecay_jump θ k v) =
          -heatDecay_jump θ k y + heatDecay_jump θ k v := by ring
    simp only [heatDecay_fourier, hz, hz', Complex.exp_add]
    ring
  by_cases hn : n = 1
  · simp only [heatDecay_difference, if_pos hn]
    rw [heatDecay_fourier_representation C t θ (y + v),
      heatDecay_fourier_representation C t θ y, ← mul_sub,
      ← integral_sub (hI (y + v)) (hI y)]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      dsimp only
      rw [hp]
      simp [heatDecay_multiplier, hn, mul_sub, Complex.sub_re]
  · simp only [heatDecay_difference, if_neg hn]
    calc
      _ = ((2 * Real.pi) ^ d)⁻¹ *
          ((∫ k in brillouinZone d, (heatDecay_fourier C t θ (y + v) k).re) +
            (∫ k in brillouinZone d, (heatDecay_fourier C t θ (y - v) k).re) -
            2 * (∫ k in brillouinZone d, (heatDecay_fourier C t θ y k).re)) := by
        rw [heatDecay_fourier_representation C t θ (y + v),
          heatDecay_fourier_representation C t θ (y - v),
          heatDecay_fourier_representation C t θ y]
        ring
      _ = ((2 * Real.pi) ^ d)⁻¹ *
          (∫ k in brillouinZone d,
            ((heatDecay_fourier C t θ (y + v) k).re +
              (heatDecay_fourier C t θ (y - v) k).re -
              2 * (heatDecay_fourier C t θ y k).re)) := by
        congr 1
        symm
        calc
          (∫ k in brillouinZone d,
              (heatDecay_fourier C t θ (y + v) k).re +
                (heatDecay_fourier C t θ (y - v) k).re -
                2 * (heatDecay_fourier C t θ y k).re) =
              (∫ k in brillouinZone d,
                (heatDecay_fourier C t θ (y + v) k).re +
                  (heatDecay_fourier C t θ (y - v) k).re) -
              (∫ k in brillouinZone d,
                2 * (heatDecay_fourier C t θ y k).re) :=
            integral_sub ((hI (y + v)).add (hI (y - v))) ((hI y).const_mul 2)
          _ = _ := by
            congr 1
            · exact integral_add (hI (y + v)) (hI (y - v))
            · rw [integral_const_mul]
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k => by
          dsimp only
          rw [hp, hm]
          simp [heatDecay_multiplier, hn, mul_add, mul_sub, mul_two,
            Complex.add_re, Complex.sub_re]
          <;> ring

/-- The two jump multipliers have uniform linear and quadratic bounds on the zone. -/
private lemma heatDecay_multiplier_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ θ : Fin d → ℝ,
        (∀ j : Fin d, |θ j| ≤ 1 / Real.sqrt (1 + t)) →
      ∀ k ∈ brillouinZone d, ∀ v ∈ C.support,
      ∀ n : ℕ, (n = 1 ∨ n = 2) →
        ‖heatDecay_multiplier n (heatDecay_jump θ k v)‖ ≤
          D * (1 / Real.sqrt (1 + t) + ‖k‖) ^ n := by
  classical
  let l : (Fin d → ℤ) → ℝ := fun v => ∑ j : Fin d, ‖(v j : ℂ)‖
  let L : ℝ := 1 + ∑ v ∈ C.support, l v
  let R : ℝ := L * (1 + Real.pi)
  have hl0 (v : Fin d → ℤ) : 0 ≤ l v :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hL : 1 ≤ L := by
    have h := Finset.sum_nonneg (fun v (_ : v ∈ C.support) => hl0 v)
    dsimp only [L]
    linarith
  have hLpos : 0 < L := by linarith
  have hl (v : Fin d → ℤ) (hv : v ∈ C.support) : l v ≤ L := by
    have h := Finset.single_le_sum
      (fun w (_ : w ∈ C.support) => hl0 w) hv
    dsimp only [L]
    linarith
  refine ⟨2 * L ^ 2 * Real.exp R, by positivity, ?_⟩
  intro t ht θ hθ k hk v hv n hn
  let w : ℝ := 1 / Real.sqrt (1 + t) + ‖k‖
  let z : ℂ := heatDecay_jump θ k v
  have hw : 0 ≤ w := by
    dsimp [w]
    positivity
  have hs : 0 < Real.sqrt (1 + t) :=
    Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ Real.sqrt (1 + t) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t by linarith),
      Real.sqrt_nonneg (1 + t)]
  have hr1 : 1 / Real.sqrt (1 + t) ≤ 1 := by
    apply (div_le_iff₀ hs).mpr
    simpa using hs1
  have hk1 : ‖k‖ ≤ Real.pi := by
    apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    intro j
    simpa only [Real.norm_eq_abs] using abs_le.mpr (hk j (Set.mem_univ j))
  have hz : ‖z‖ ≤ L * w := by
    calc
      _ ≤ l v * w := heatDecay_complex_dot_bound
        (1 / Real.sqrt (1 + t)) θ k hθ v
      _ ≤ L * w := mul_le_mul_of_nonneg_right (hl v hv) hw
  have hzR : ‖z‖ ≤ R := by
    calc
      _ ≤ L * w := hz
      _ ≤ L * (1 + Real.pi) :=
        mul_le_mul_of_nonneg_left (add_le_add hr1 hk1) hLpos.le
      _ = R := rfl
  have hpow : ‖z‖ ^ n ≤ L ^ 2 * w ^ n := by
    rcases hn with rfl | rfl
    · simp only [pow_one]
      exact hz.trans
        (mul_le_mul_of_nonneg_right (by nlinarith : L ≤ L ^ 2) hw)
    · have h := mul_self_le_mul_self (norm_nonneg z) hz
      nlinarith only [h]
  have hrem :
      ‖heatDecay_multiplier n z‖ ≤ 2 * ‖z‖ ^ n * Real.exp ‖z‖ := by
    rcases hn with rfl | rfl
    · have h := heatDecay_complex_exp_sub_one_bound (-z)
      simp only [norm_neg] at h
      simp only [heatDecay_multiplier, if_pos rfl, pow_one]
      exact h.trans (by
        nlinarith [mul_nonneg (norm_nonneg z) (Real.exp_pos ‖z‖).le])
    · simpa only [heatDecay_multiplier,
        if_neg (by decide : (2 : ℕ) ≠ 1), neg_neg, norm_neg] using
        (heatDecay_complex_exp_second_bound (-z))
  calc
    _ ≤ 2 * ‖z‖ ^ n * Real.exp ‖z‖ := hrem
    _ ≤ 2 * (L ^ 2 * w ^ n) * Real.exp R := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      · exact Real.exp_le_exp.mpr hzR
      · positivity
      · positivity
    _ = _ := by
      dsimp only [w]
      ring

/-- A common estimate for the first and symmetric second differences. -/
private lemma heatDecay_difference_decay :
    ∃ K : ℝ, 0 < K ∧
      ∀ (t : ℝ) (y v : Fin d → ℤ), 0 ≤ t → v ∈ C.support →
      ∀ n : ℕ, (n = 1 ∨ n = 2) →
        |heatDecay_difference n (siteKernel C t) y v| ≤
          K * (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2) * decay t y := by
  classical
  obtain ⟨M, hM, hcost⟩ := heatDecay_tilt_cost C
  obtain ⟨D, hD, hmult⟩ := heatDecay_multiplier_bound C
  obtain ⟨K, hK, hmoment⟩ := heatDecay_spatial_moment_decay C
  refine ⟨Real.exp M * D * K, mul_pos (mul_pos (Real.exp_pos M) hD) hK, ?_⟩
  intro t y v ht hv n hn
  obtain ⟨θ, hspatial, hcoord⟩ := heatDecay_choose_tilt t y
  let A : ℝ := Real.exp M * D * decay t y
  let Q : (Fin d → ℝ) → ℝ := fun k =>
    (heatDecay_fourier C t θ y k *
      heatDecay_multiplier n (heatDecay_jump θ k v)).re
  let T : (Fin d → ℝ) → ℝ := fun k =>
    (1 / Real.sqrt (1 + t) + ‖k‖) ^ n * Real.exp (-t * C.dispersion k)
  have hdecay : 0 < decay t y := heatDecay_decay_pos t y
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hQ : Continuous Q := by
    dsimp [Q, heatDecay_fourier, heatDecay_jump, heatDecay_multiplier]
    split_ifs <;> fun_prop
  have hT : Continuous T := by
    exact ((continuous_const.add continuous_norm).pow n).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (heatDecay_continuous_dispersion C)))
  have hAbs : IntegrableOn (fun k => |Q k|) (brillouinZone d) :=
    heatDecay_integrableOn_of_continuous _ hQ.abs
  have hAT : IntegrableOn (fun k => A * T k) (brillouinZone d) :=
    heatDecay_integrableOn_of_continuous _ (continuous_const.mul hT)
  have hpoint (k : Fin d → ℝ) (hk : k ∈ brillouinZone d) :
      |Q k| ≤ A * T k := by
    have hc :
        Real.exp (t * C.spin *
          ∑ v ∈ C.support, C.J v *
            (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) ≤
          Real.exp M :=
      Real.exp_le_exp.mpr (hcost t ht θ hcoord)
    have hsp :
        Real.exp (-(∑ j : Fin d, θ j * (y j : ℝ))) ≤ decay t y :=
      Real.exp_le_exp.mpr (neg_le_neg hspatial)
    have hF :
        ‖heatDecay_fourier C t θ y k‖ ≤
          Real.exp M * Real.exp (-t * C.dispersion k) * decay t y := by
      calc
        _ ≤ Real.exp (t * C.spin *
              ∑ v ∈ C.support, C.J v *
                (Real.cosh (∑ j : Fin d, θ j * (v j : ℝ)) - 1)) *
              Real.exp (-t * C.dispersion k) *
              Real.exp (-(∑ j : Fin d, θ j * (y j : ℝ))) :=
          heatDecay_fourier_bound C t ht θ k y
        _ ≤ _ := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
          · exact hsp
          · exact (Real.exp_pos _).le
          · positivity
    have hm := hmult t ht θ hcoord k hk v hv n hn
    calc
      |Q k| ≤ ‖heatDecay_fourier C t θ y k *
          heatDecay_multiplier n (heatDecay_jump θ k v)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖heatDecay_fourier C t θ y k‖ *
          ‖heatDecay_multiplier n (heatDecay_jump θ k v)‖ := norm_mul _ _
      _ ≤ (Real.exp M * Real.exp (-t * C.dispersion k) * decay t y) *
          (D * (1 / Real.sqrt (1 + t) + ‖k‖) ^ n) := by
        apply mul_le_mul hF hm (norm_nonneg _)
        positivity
      _ = A * T k := by
        dsimp only [A, T]
        ring
  have hz : MeasurableSet (brillouinZone d) :=
    heatDecay_zone_compact.isClosed.measurableSet
  have hint :
      |∫ k in brillouinZone d, Q k| ≤ A * (∫ k in brillouinZone d, T k) := by
    calc
      _ ≤ ∫ k in brillouinZone d, |Q k| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (f := Q) (μ := volume.restrict (brillouinZone d)))
      _ ≤ ∫ k in brillouinZone d, A * T k := by
        apply integral_mono_ae hAbs hAT
        filter_upwards [ae_restrict_mem hz] with k hk
        exact hpoint k hk
      _ = _ := by rw [integral_const_mul]
  have hP : 0 < ((2 * Real.pi) ^ d)⁻¹ := by positivity
  rw [heatDecay_difference_integral C t θ y v n, abs_mul, abs_of_pos hP]
  change ((2 * Real.pi) ^ d)⁻¹ * |∫ k in brillouinZone d, Q k| ≤ _
  calc
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
        (A * (∫ k in brillouinZone d, T k)) :=
      mul_le_mul_of_nonneg_left hint hP.le
    _ = A * (((2 * Real.pi) ^ d)⁻¹ *
        (∫ k in brillouinZone d, T k)) := by ring
    _ ≤ A * (K * (1 + t) ^ (-((d : ℝ) + (n : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left (hmoment t ht n hn) hA.le
    _ = _ := by
      dsimp only [A]
      ring

theorem siteKernel_step : ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) (y v : Fin d → ℤ), 0 ≤ t → v ∈ C.support →
    |siteKernel C t (y + v) - siteKernel C t y| ≤
      K * (1 + t) ^ (-((d : ℝ) + 1) / 2) * decay t y := by
  obtain ⟨K, hK, hbound⟩ := heatDecay_difference_decay C
  refine ⟨K, hK, ?_⟩
  intro t y v ht hv
  simpa [heatDecay_difference] using hbound t y v ht hv 1 (Or.inl rfl)

theorem siteKernel_second : ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) (y v : Fin d → ℤ), 0 ≤ t → v ∈ C.support →
    |siteKernel C t (y + v) + siteKernel C t (y - v) - 2 * siteKernel C t y| ≤
      K * (1 + t) ^ (-((d : ℝ) + 2) / 2) * decay t y := by
  obtain ⟨K, hK, hbound⟩ := heatDecay_difference_decay C
  refine ⟨K, hK, ?_⟩
  intro t y v ht hv
  simpa [heatDecay_difference] using hbound t y v ht hv 2 (Or.inr rfl)

end HeisenbergDyson.Heat
