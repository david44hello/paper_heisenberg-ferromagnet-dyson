-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import HeisenbergFerromagnet.Core.Basic
public import HeisenbergFerromagnet.Spectral.DispersionAndNN
public import HeisenbergFerromagnet.Spectral.GaussianDispersion
public import HeisenbergFerromagnet.Thermodynamics.IntegrationAndEnergy
public import HeisenbergFerromagnet.Spherical.SinhSincAndDuhamel
public import HeisenbergFerromagnet.Analyticity.CauchyChebyshev

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Helper 1: Elementary log-vs-power absorption & `polylog` / `heatKernelOrigin` utilities -/

lemma one_add_log_cube_mul_rpow_neg_le {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 1 ≤ β → (1 + Real.log β) ^ 3 * β ^ (-α) ≤ K := by
  let c : ℝ := α / 3
  have hc : 0 < c := by dsimp [c]; linarith
  let M : ℝ := max 1 (1 / c)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M ^ 3, by positivity, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hexp : 1 + c * Real.log β ≤ β ^ c := by
    rw [Real.rpow_def_of_pos hβ_pos, mul_comm]
    linarith [Real.add_one_le_exp (Real.log β * c)]
  have hlin : 1 + Real.log β ≤ M * (1 + c * Real.log β) := by
    have h1 : 1 ≤ M := le_max_left _ _
    have h2 : 1 ≤ M * c := by
      have : 1 / c ≤ M := le_max_right _ _
      have h := mul_le_mul_of_nonneg_right this hc.le
      rwa [one_div_mul_cancel hc.ne'] at h
    nlinarith
  have hstep : 1 + Real.log β ≤ M * β ^ c :=
    hlin.trans (mul_le_mul_of_nonneg_left hexp hM_pos.le)
  have hcube : (1 + Real.log β) ^ 3 ≤ M ^ 3 * β ^ α := by
    calc (1 + Real.log β) ^ 3
        ≤ (M * β ^ c) ^ 3 := pow_le_pow_left₀ (by linarith) hstep 3
      _ = M ^ 3 * (β ^ c) ^ 3 := mul_pow M (β ^ c) 3
      _ = M ^ 3 * β ^ α := by
          rw [← Real.rpow_natCast (β ^ c) 3, ← Real.rpow_mul hβ_pos.le]
          dsimp [c]; congr 2; ring
  calc (1 + Real.log β) ^ 3 * β ^ (-α)
      ≤ (M ^ 3 * β ^ α) * β ^ (-α) :=
        mul_le_mul_of_nonneg_right hcube (Real.rpow_nonneg hβ_pos.le _)
    _ = M ^ 3 * (β ^ α * β ^ (-α)) := by ring
    _ = M ^ 3 * 1 := by rw [← Real.rpow_add hβ_pos, add_neg_cancel, Real.rpow_zero]
    _ = M ^ 3 := mul_one _

lemma summable_succ_rpow_inv {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ s)⁻¹) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) := (summable_nat_add_iff 1).mpr h1
  exact h2.congr fun n => by push_cast; rfl

lemma polylog_one_eq_zetaReal (s : ℝ) : polylog s 1 = zetaReal s := by
  unfold polylog zetaReal
  refine tsum_congr fun n => ?_
  rw [one_pow, one_div]

lemma heatKernelOrigin_bounds {d : ℕ} (C : FiniteRangeCoupling d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ C.heatKernelOrigin t ∧ C.heatKernelOrigin t ≤ 1 := by
  have hdisp_nn : ∀ k : Fin d → ℝ, 0 ≤ C.dispersion k :=
    (t01_dispersion_stiffness_and_3d_dyson_constants.1 d C).2.2.2.2.1
  unfold FiniteRangeCoupling.heatKernelOrigin
  have hpow_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hvol : (volume (brillouinZone d)).toReal = (2 * Real.pi) ^ d := by
    unfold brillouinZone
    rw [volume_pi, Measure.pi_pi]
    have hterm : volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hterm,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hbox_compact : IsCompact (brillouinZone d) := isCompact_univ_pi fun _ => isCompact_Icc
  have hF_cont : Continuous (fun k : Fin d → ℝ => Real.exp (-t * C.dispersion k)) := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    unfold FiniteRangeCoupling.dispersion
    exact continuous_const.mul (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_const.sub
        (Real.continuous_cos.comp (continuous_finsetSum _ fun j _ =>
          (continuous_apply j).mul continuous_const))))
  constructor
  · exact mul_nonneg hpow_pos.le (setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      fun k _ => (Real.exp_pos _).le)
  · have hle : ∫ k in brillouinZone d, Real.exp (-t * C.dispersion k) ≤
        ∫ _ in brillouinZone d, (1 : ℝ) := by
      refine setIntegral_mono_on (hF_cont.continuousOn.integrableOn_compact hbox_compact)
        (continuousOn_const.integrableOn_compact hbox_compact)
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun k _ => ?_
      exact Real.exp_le_one_iff.mpr (by nlinarith [hdisp_nn k])
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol] at hle
    calc (2 * Real.pi) ^ (-(d : ℝ)) * ∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)
        ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d :=
          mul_le_mul_of_nonneg_left hle hpow_pos.le
      _ = 1 := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          exact inv_mul_cancel₀ (pow_ne_zero d (by positivity))

lemma summable_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    rw [zero_pow hn0, mul_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    let q : ℝ := (r + 1) / 2
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hq_lt : q < 1 := by dsimp [q]; linarith
    have hrq_lt : r / q < 1 := by rw [div_lt_one hq_pos]; dsimp [q]; linarith
    have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r / q) ^ n) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (r / q) ^ n) atTop (nhds 0) :=
        tendsto_self_mul_const_pow_of_lt_one (by positivity) hrq_lt
      have h2 : Tendsto (fun n : ℕ => (r / q) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrq_lt
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr fun n => ?_
      push_cast; ring
    have hev : ∀ᶠ n : ℕ in atTop, ‖((n + 1 : ℕ) : ℝ) * r ^ n‖ ≤ q ^ n := by
      filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      have hrew : ((n + 1 : ℕ) : ℝ) * r ^ n = (((n + 1 : ℕ) : ℝ) * (r / q) ^ n) * q ^ n := by
        rw [div_pow]; field_simp [pow_ne_zero n hq_pos.ne']
      rw [hrew]
      calc (((n + 1 : ℕ) : ℝ) * (r / q) ^ n) * q ^ n
          ≤ 1 * q ^ n := mul_le_mul_of_nonneg_right hn.le (pow_nonneg hq_pos.le n)
        _ = q ^ n := one_mul _
    exact Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq_pos.le hq_lt) hev

/-! ### Helper 2: Holomorphicity, bounds, and derivatives of `shiftedSpinWaveSeries` -/

lemma shiftedSpinWaveSeries_zero {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) :
    C.shiftedSpinWaveSeries β 0 = (C.heatKernelOrigin β : ℂ) := by
  unfold FiniteRangeCoupling.shiftedSpinWaveSeries
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

lemma shiftedSpinWaveSeries_norm_le {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖C.shiftedSpinWaveSeries β w‖ ≤ 1 / (1 - ‖w‖) := by
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hgeom : HasSum (fun n : ℕ => ‖w‖ ^ n) (1 / (1 - ‖w‖)) := by
    rw [one_div]; exact hasSum_geometric_of_lt_one (norm_nonneg w) hw_lt
  have hterm : ∀ n : ℕ,
      ‖w ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)‖ ≤ ‖w‖ ^ n := fun n => by
    have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hhk.1]
    calc ‖w‖ ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
        ≤ ‖w‖ ^ n * 1 := mul_le_mul_of_nonneg_left hhk.2 (pow_nonneg (norm_nonneg w) n)
      _ = ‖w‖ ^ n := mul_one _
  have hsumm : Summable (fun n : ℕ => ‖w ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
  unfold FiniteRangeCoupling.shiftedSpinWaveSeries
  calc ‖∑' n : ℕ, w ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)‖
      ≤ ∑' n : ℕ, ‖w ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n : ℕ, ‖w‖ ^ n := hsumm.tsum_le_tsum hterm hgeom.summable
    _ = 1 / (1 - ‖w‖) := hgeom.tsum_eq

lemma shiftedSpinWaveSeries_differentiableOn {d : ℕ} (C : FiniteRangeCoupling d)
    {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ (C.shiftedSpinWaveSeries β) (Metric.ball 0 1) := by
  intro w hw
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  let r : ℝ := (‖w‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_r : w ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have h0_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [hr_pos]
  let g : ℕ → ℂ → ℂ := fun n z => z ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)
  let g' : ℕ → ℂ → ℂ := fun n z =>
    (n : ℂ) * z ^ (n - 1) * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) * r ^ (n - 1)
  have hu : Summable u := by
    have hshift : Summable (fun n : ℕ => u (n + 1)) := by
      have heq : (fun n : ℕ => u (n + 1)) = fun n => ((n + 1 : ℕ) : ℝ) * r ^ n := by
        ext n; dsimp [u]
      rw [heq]
      exact summable_succ_mul_pow hr_pos.le hr_lt
    exact (summable_nat_add_iff 1).mp hshift
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n y) y := fun n y _ => by
    dsimp [g, g']
    simpa [mul_assoc] using (hasDerivAt_pow n y).mul_const
      (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → ‖g' n y‖ ≤ u n := fun n y hy => by
    have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
    dsimp [g', u]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hhk.1]
      calc (n : ℝ) * ‖y‖ ^ (n - 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
          ≤ (n : ℝ) * r ^ (n - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_lt.le _)
              (Nat.cast_nonneg n)) hhk.2 hhk.1 (by positivity)
        _ = (n : ℝ) * r ^ (n - 1) := mul_one _
  have hg0 : Summable fun n => g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    dsimp [g]; simp [zero_pow hn0]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' h0_r hg0 hw_r
  exact hd.differentiableAt.differentiableWithinAt

lemma mul_shiftedSpinWaveSeries_hasDerivAt {d : ℕ} (C : FiniteRangeCoupling d)
    {β : ℝ} (hβ : 0 < β) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun z : ℂ => z * C.shiftedSpinWaveSeries β z)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * w ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)) w := by
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  let r : ℝ := (‖w‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_r : w ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have h0_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [hr_pos]
  let g : ℕ → ℂ → ℂ := fun n z => z ^ (n + 1) * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)
  let g' : ℕ → ℂ → ℂ := fun n z =>
    ((n + 1 : ℕ) : ℂ) * z ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)
  have hu : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) :=
    summable_succ_mul_pow hr_pos.le hr_lt
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n y) y := fun n y _ => by
    dsimp [g, g']
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) y).mul_const
      (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) r → ‖g' n y‖ ≤ ((n + 1 : ℕ) : ℝ) * r ^ n := fun n y hy => by
    have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
    dsimp [g']
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hhk.1]
    calc ((n + 1 : ℕ) : ℝ) * ‖y‖ ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
        ≤ ((n + 1 : ℕ) : ℝ) * r ^ n * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_lt.le n)
            (Nat.cast_nonneg _)) hhk.2 hhk.1 (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * r ^ n := mul_one _
  have hg0 : Summable fun n => g n 0 := by
    refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
    dsimp [g]; simp [zero_pow (Nat.succ_ne_zero n)]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' h0_r hg0 hw_r
  have heq : (fun z : ℂ => z * C.shiftedSpinWaveSeries β z) = fun z => ∑' n : ℕ, g n z := by
    ext z
    unfold FiniteRangeCoupling.shiftedSpinWaveSeries
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [g]; rw [pow_succ']; ring
  rwa [← heq] at hd

lemma shiftedSpinWaveSeries_ofReal_eq {d : ℕ} (C : FiniteRangeCoupling d)
    {β : ℝ} (hβ : 0 < β) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    C.shiftedSpinWaveSeries β (u : ℂ) =
      ((∑' n : ℕ, u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) := by
  have hsumm : Summable (fun n : ℕ => u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
    refine Summable.of_nonneg_of_le (fun n => by
      have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
      exact mul_nonneg (pow_nonneg hu0 n) hhk.1) (fun n => ?_) (summable_geometric_of_lt_one hu0 hu1)
    have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
    calc u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
        ≤ u ^ n * 1 := mul_le_mul_of_nonneg_left hhk.2 (pow_nonneg hu0 n)
      _ = u ^ n := mul_one _
  unfold FiniteRangeCoupling.shiftedSpinWaveSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  push_cast; rfl

lemma shiftedSpinWaveSeries_idealMagnon {d : ℕ} (C : FiniteRangeCoupling d)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    let z := Real.exp (-β * h)
    z * (C.shiftedSpinWaveSeries β (z : ℂ)).re = C.idealMagnonDensity β h ∧
    (C.shiftedSpinWaveSeries β (z : ℂ)).im = 0 := by
  intro z
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hreal := shiftedSpinWaveSeries_ofReal_eq C hβ hz0.le hz1
  have him : (C.shiftedSpinWaveSeries β (z : ℂ)).im = 0 := by rw [hreal, Complex.ofReal_im]
  have hre : (C.shiftedSpinWaveSeries β (z : ℂ)).re =
      ∑' n : ℕ, z ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := by
    rw [hreal, Complex.ofReal_re]
  have hsum := ((t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β h hβ hh.le).2.1
  refine ⟨?_, him⟩
  rw [hre, ← tsum_mul_left, ← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [z]; rw [pow_succ']; ring

/-! ### Clause 1: Real-analyticity of `M.pressure β` on `(0, ∞)` -/

lemma t07_clause1_analyticity {d : ℕ} {C : FiniteRangeCoupling d}
    (M : ThermodynamicLeeYangModel d C) (β : ℝ) (hβ : 0 < β) :
    AnalyticOnNhd ℝ (M.pressure β) (Set.Ioi 0) ∧
    DifferentiableOn ℂ (fun z => (C.spin : ℂ) - z * M.gHol β z) (Metric.ball 0 1) := by
  have hhol_mag : DifferentiableOn ℂ (fun z => (C.spin : ℂ) - z * M.gHol β z) (Metric.ball 0 1) :=
    (differentiableOn_const _).sub (differentiableOn_id.mul (M.hgHol_diff β hβ))
  refine ⟨?_, hhol_mag⟩
  intro h₀ hh₀
  have hh₀_pos : 0 < h₀ := hh₀
  -- Define holomorphic H(w) = S - exp(-β w) * gHol(exp(-β w)) on U = {w | exp(-β w) ∈ ball 0 1}
  let H : ℂ → ℂ := fun w =>
    (C.spin : ℂ) - Complex.exp (-(β : ℂ) * w) * M.gHol β (Complex.exp (-(β : ℂ) * w))
  let U : Set ℂ := (fun w : ℂ => Complex.exp (-(β : ℂ) * w)) ⁻¹' Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
  have hh₀_memU : (h₀ : ℂ) ∈ U := by
    simp only [U, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have heq : Complex.exp (-(β : ℂ) * (h₀ : ℂ)) = ((Real.exp (-β * h₀) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  rcases Metric.isOpen_iff.mp hU_open (h₀ : ℂ) hh₀_memU with ⟨R₀, hR₀_pos, hR₀_sub⟩
  let r : ℝ := min (R₀ / 4) (h₀ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hball2_sub : Metric.closedBall (h₀ : ℂ) (2 * r) ⊆ U := fun w hw => by
    refine hR₀_sub ?_
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hw ⊢
    have : r ≤ R₀ / 4 := min_le_left _ _
    linarith
  have hH_diff : DifferentiableOn ℂ H (Metric.closedBall (h₀ : ℂ) (2 * r)) := by
    have hexp_diff : DifferentiableOn ℂ (fun w : ℂ => Complex.exp (-(β : ℂ) * w))
        (Metric.closedBall (h₀ : ℂ) (2 * r)) :=
      (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
    exact (differentiableOn_const _).sub
      (hexp_diff.mul ((M.hgHol_diff β hβ).comp hexp_diff hball2_sub))
  -- Bound ‖H ζ‖ ≤ B on sphere (h₀ : ℂ) (2 * r)
  have hcomp_sph : IsCompact (Metric.closedBall (h₀ : ℂ) (2 * r)) := isCompact_closedBall _ _
  rcases hcomp_sph.exists_isMaxOn ⟨(h₀ : ℂ), Metric.mem_closedBall_self (by linarith)⟩
      hH_diff.continuousOn.norm with ⟨ζM, _, hζM⟩
  let B : ℝ := ‖H ζM‖ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hH_bd : ∀ ζ ∈ Metric.sphere (h₀ : ℂ) (2 * r), ‖H ζ‖ ≤ B := fun ζ hζ => by
    have : ‖H ζ‖ ≤ ‖H ζM‖ := hζM (Metric.sphere_subset_closedBall hζ)
    dsimp [B]; linarith
  -- Construct holomorphic antiderivative F on ball (h₀ : ℂ) r
  let a : ℕ → ℂ := fun n => iteratedDeriv n H (h₀ : ℂ) / (Nat.factorial n : ℂ)
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ B / (2 * r) ^ n := fun n => by
    dsimp [a]
    rw [norm_div, Complex.norm_natCast]
    exact complex_norm_iteratedDeriv_div_fact_le (by linarith) hB_pos.le n hH_diff hH_bd
  let F : ℂ → ℂ := fun w =>
    (M.pressure β h₀ : ℂ) + ∑' n : ℕ, (a n / ((n + 1 : ℕ) : ℂ)) * (w - (h₀ : ℂ)) ^ (n + 1)
  have hF_hasDeriv : ∀ w ∈ Metric.ball (h₀ : ℂ) r, HasDerivAt F (H w) w := fun w hw => by
    have hw_lt : ‖w - (h₀ : ℂ)‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    let g : ℕ → ℂ → ℂ := fun n z => (a n / ((n + 1 : ℕ) : ℂ)) * (z - (h₀ : ℂ)) ^ (n + 1)
    let g' : ℕ → ℂ → ℂ := fun n z => a n * (z - (h₀ : ℂ)) ^ n
    have hu : Summable (fun n : ℕ => B * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
    have hg : ∀ n y, y ∈ Metric.ball (h₀ : ℂ) r → HasDerivAt (g n) (g' n y) y := fun n y _ => by
      dsimp [g, g']
      have h1 : HasDerivAt (fun z : ℂ => z - (h₀ : ℂ)) 1 y :=
        (hasDerivAt_id y).sub_const (h₀ : ℂ)
      have h2 := (h1.pow (n + 1)).const_mul (a n / ((n + 1 : ℕ) : ℂ))
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      convert h2 using 1
      simp only [Nat.add_sub_cancel, mul_one]
      field_simp [hn1]
    have hg' : ∀ n y, y ∈ Metric.ball (h₀ : ℂ) r → ‖g' n y‖ ≤ B * (1 / 2 : ℝ) ^ n := fun n y hy => by
      have hy_lt : ‖y - (h₀ : ℂ)‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      dsimp [g']
      rw [norm_mul, norm_pow]
      calc ‖a n‖ * ‖y - (h₀ : ℂ)‖ ^ n
          ≤ (B / (2 * r) ^ n) * r ^ n :=
            mul_le_mul (ha_bd n) (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le n)
              (pow_nonneg (norm_nonneg _) n) (by positivity)
        _ = B * (1 / 2 : ℝ) ^ n := by
            rw [mul_pow, one_div_pow]; field_simp [pow_ne_zero n hr_pos.ne']
    have hg0 : Summable fun n => g n (h₀ : ℂ) := by
      refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      dsimp [g]; simp [zero_pow (Nat.succ_ne_zero n)]
    have hd_sum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (h₀ : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hw
    have hd_F : HasDerivAt F (∑' n : ℕ, a n * (w - (h₀ : ℂ)) ^ n) w := by
      have h0 := (hasDerivAt_const w (M.pressure β h₀ : ℂ)).add hd_sum
      rwa [zero_add] at h0
    -- Identify ∑' n, a n * (w - h₀)^n = H w via complex_taylor_remainder_le!
    have hHw : (∑' n : ℕ, a n * (w - (h₀ : ℂ)) ^ n) = H w := by
      have hsumm_w : Summable (fun n : ℕ => a n * (w - (h₀ : ℂ)) ^ n) :=
        Summable.of_norm_bounded hu fun n => hg' n w hw
      have hlim_part : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), a n * (w - (h₀ : ℂ)) ^ n)
          atTop (nhds (∑' n : ℕ, a n * (w - (h₀ : ℂ)) ^ n)) :=
        (hsumm_w.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have hlim_H : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), a n * (w - (h₀ : ℂ)) ^ n)
          atTop (nhds (H w)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have htop : Tendsto (fun N : ℕ => B * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
          simpa [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul B
        refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htop
        rw [norm_sub_rev]
        exact complex_taylor_remainder_le hr_pos hB_pos.le hH_diff hH_bd N hw_lt.le
      exact tendsto_nhds_unique hlim_part hlim_H
    rwa [hHw] at hd_F
  have hF_diffOn : DifferentiableOn ℂ F (Metric.ball (h₀ : ℂ) r) := fun w hw =>
    (hF_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hF_an : AnalyticAt ℂ F (h₀ : ℂ) :=
    (hF_diffOn.analyticOnNhd Metric.isOpen_ball) (h₀ : ℂ) (Metric.mem_ball_self hr_pos)
  have hF_real_an : AnalyticAt ℝ (fun h : ℝ => F (h : ℂ)) h₀ :=
    (hF_an.restrictScalars).comp (Complex.ofRealCLM.analyticAt h₀)
  have hFre_an : AnalyticAt ℝ (fun h : ℝ => (F (h : ℂ)).re) h₀ :=
    (Complex.reCLM.analyticAt (F (h₀ : ℂ))).comp (f := fun h : ℝ => F (h : ℂ)) hF_real_an
  -- Show M.pressure β agrees with fun h => (F (h : ℂ)).re on Metric.ball h₀ r
  have heq_ball : Set.EqOn (M.pressure β) (fun h : ℝ => (F (h : ℂ)).re) (Metric.ball h₀ r) := by
    have hdiff_zero : ∀ h ∈ Metric.ball h₀ r,
        deriv (fun x : ℝ => M.pressure β x - (F (x : ℂ)).re) h = 0 := fun h hh => by
      have hh_pos : 0 < h := by
        have h1 : |h - h₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hh
        have h2 : r ≤ h₀ / 2 := min_le_right _ _
        linarith [(abs_lt.mp h1).1]
      have hh_c : (h : ℂ) ∈ Metric.ball (h₀ : ℂ) r := by
        simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hh
      have hd1 := M.hgHol_pressure β hβ h hh_pos
      have hd2 : HasDerivAt (fun x : ℝ => (F (x : ℂ)).re) (H (h : ℂ)).re h := by
        have h1 := (hF_hasDeriv (h : ℂ) hh_c).comp_ofReal
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt h h1
      have hHre : (H (h : ℂ)).re =
          C.spin - Real.exp (-β * h) * (M.gHol β (Real.exp (-β * h))).re := by
        dsimp [H]
        have hexp : Complex.exp (-(β : ℂ) * (h : ℂ)) = ((Real.exp (-β * h) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
        rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hHre] at hd2
      have hsub := hd1.sub hd2
      rw [sub_self] at hsub
      exact hsub.deriv
    have hconst : ∀ h ∈ Metric.ball h₀ r,
        M.pressure β h - (F (h : ℂ)).re = M.pressure β h₀ - (F (h₀ : ℂ)).re := by
      intro h hh
      refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun x : ℝ => M.pressure β x - (F (x : ℂ)).re)
        (convex_ball h₀ r) ?_ ?_ hh (Metric.mem_ball_self hr_pos)
      · intro x hx
        have hx_pos : 0 < x := by
          have h1 : |x - h₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 : r ≤ h₀ / 2 := min_le_right _ _
          linarith [(abs_lt.mp h1).1]
        have hx_c : (x : ℂ) ∈ Metric.ball (h₀ : ℂ) r := by
          simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hx
        exact ((M.hgHol_pressure β hβ x hx_pos).differentiableAt.sub
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
            ((hF_hasDeriv (x : ℂ) hx_c).comp_ofReal)).differentiableAt).differentiableWithinAt
      · intro x hx
        have hx_pos : 0 < x := by
          have h1 : |x - h₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 : r ≤ h₀ / 2 := min_le_right _ _
          linarith [(abs_lt.mp h1).1]
        have hx_c : (x : ℂ) ∈ Metric.ball (h₀ : ℂ) r := by
          simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hx
        have hd_x : HasDerivAt (fun t : ℝ => M.pressure β t - (F (t : ℂ)).re) 0 x := by
          have h1 := M.hgHol_pressure β hβ x hx_pos
          have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
            ((hF_hasDeriv (x : ℂ) hx_c).comp_ofReal)
          have h3 := h1.fun_sub h2
          rw [← hdiff_zero x hx]
          exact h3.differentiableAt.hasDerivAt
        rw [hd_x.hasFDerivAt.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn x hx)]
        ext
        simp
    intro h hh
    have hF0 : (F (h₀ : ℂ)).re = M.pressure β h₀ := by
      dsimp [F]
      simp [zero_pow (Nat.succ_ne_zero _)]
    have h1 := hconst h hh
    rw [hF0, sub_self] at h1
    exact sub_eq_zero.mp h1
  exact hFre_an.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball h₀ r, Metric.ball_mem_nhds h₀ hr_pos, fun x hx => (heq_ball hx).symm⟩)

/-! ### Helper 3: Core Cauchy–Chebyshev upgrade on `ℱ_β = M.gHol β - C.shiftedSpinWaveSeries β` -/

lemma t07_core_residual_bounds {d : ℕ} {C : FiniteRangeCoupling d}
    (M : ThermodynamicLeeYangModel d C) :
    ∃ (β₁ C_lin C_cc : ℝ), M.β₀ ≤ β₁ ∧ 0 < C_lin ∧ 0 < C_cc ∧
      (∀ β ≥ β₁,
        let ε_β := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
        0 < ε_β ∧ ε_β ≤ 1 ∧
        |C.spin - M.magnetization β 0 - C.idealMagnonDensity β 0| ≤ ε_β ∧
        ∀ h > 0,
          let z := Real.exp (-β * h)
          let ℱ : ℂ → ℂ := fun w => M.gHol β w - C.shiftedSpinWaveSeries β w
          let ℰ : ℂ → ℂ := fun w => w * ℱ w
          (ℰ (z : ℂ)).re = C.spin - M.magnetization β h - C.idealMagnonDensity β h ∧
          ‖ℰ (z : ℂ)‖ ≤ C_cc * z ^ 2 * ε_β * (1 + Real.log (1 / ε_β)) ^ 3 ∧
          ‖deriv ℰ (z : ℂ)‖ ≤
            C_cc * (z * ε_β / (1 - z)) * (1 + Real.log (1 / (ε_β * (1 - z)))) ^ 3) := by
  rcases (t05_thermodynamic_integration_and_internal_energy.2.2 d C M).1 with ⟨C_lin, hC_lin_pos, hlin⟩
  let M₀ : ℝ := (C.slotMult : ℝ) + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  rcases t06_lee_yang_cauchy_chebyshev_and_quadratic_fugacity.2.2 M₀ hM₀_pos with
    ⟨C_cc, hC_cc_pos, hcc⟩
  -- Pick β₁ ≥ M.β₀ so that C_lin * β ^ (-(d+2)/2 - σ) ≤ 1 for all β ≥ β₁
  let α : ℝ := ((d : ℝ) + 2) / 2 + sigmaExp d
  have hα_pos : 0 < α := by dsimp [α, sigmaExp]; have := C.hd; positivity
  let β₁ : ℝ := max M.β₀ (max 2 ((max 1 C_lin) ^ (α⁻¹)))
  have hβ₁_ge : M.β₀ ≤ β₁ := le_max_left _ _
  refine ⟨β₁, C_lin, C_cc, hβ₁_ge, hC_lin_pos, hC_cc_pos, fun β hβ => ?_⟩
  have hβ_ge0 : M.β₀ ≤ β := le_trans hβ₁_ge hβ
  have hβ_ge2 : 2 ≤ β := le_trans M.hβ₀_pos hβ_ge0
  have hβ_pos : 0 < β := by linarith
  let ε_β : ℝ := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
  have hε_pos : 0 < ε_β := mul_pos hC_lin_pos (Real.rpow_pos_of_pos hβ_pos _)
  have hε_le1 : ε_β ≤ 1 := by
    have hpow_ge : max 1 C_lin ≤ β ^ α := by
      have h1 : (max 1 C_lin) ^ (α⁻¹) ≤ β := by
        dsimp [β₁] at hβ
        exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
      calc max 1 C_lin = ((max 1 C_lin) ^ (α⁻¹)) ^ α := by
            rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _)),
              inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
        _ ≤ β ^ α := Real.rpow_le_rpow (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
            h1 hα_pos.le
    have hC_le : C_lin ≤ β ^ α := le_trans (le_max_right _ _) hpow_ge
    have hexp_eq : -((d : ℝ) + 2) / 2 - sigmaExp d = -α := by dsimp [α]; ring
    dsimp [ε_β]
    rw [hexp_eq, Real.rpow_neg hβ_pos.le]
    calc C_lin * (β ^ α)⁻¹ ≤ β ^ α * (β ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr (Real.rpow_nonneg hβ_pos.le _))
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hβ_pos _).ne'
  have h0_bd : |C.spin - M.magnetization β 0 - C.idealMagnonDensity β 0| ≤ ε_β := by
    simp only [ThermodynamicLeeYangModel.magnetization, ↓reduceIte]
    exact (hlin β hβ_ge0).2.1
  -- Set up ℱ w = M.gHol β w - C.shiftedSpinWaveSeries β w
  let ℱ : ℂ → ℂ := fun w => M.gHol β w - C.shiftedSpinWaveSeries β w
  have hℱ_diff : DifferentiableOn ℂ ℱ (Metric.ball 0 1) :=
    (M.hgHol_diff β hβ_pos).sub (shiftedSpinWaveSeries_differentiableOn C hβ_pos)
  have hℱ_0 : ℱ 0 = 0 := by
    dsimp [ℱ]
    rw [M.hgHol_zero β hβ_pos, shiftedSpinWaveSeries_zero C β, sub_self]
  have hℱ_disk : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ℱ w‖ ≤ M₀ / (1 - ‖w‖) := fun w hw => by
    dsimp [ℱ, M₀]
    calc ‖M.gHol β w - C.shiftedSpinWaveSeries β w‖
        ≤ ‖M.gHol β w‖ + ‖C.shiftedSpinWaveSeries β w‖ := norm_sub_le _ _
      _ ≤ (C.slotMult : ℝ) / (1 - ‖w‖) + 1 / (1 - ‖w‖) :=
          add_le_add (M.hgHol_bound β hβ_pos w hw) (shiftedSpinWaveSeries_norm_le C hβ_pos hw)
      _ = ((C.slotMult : ℝ) + 1) / (1 - ‖w‖) := by ring
  have hℱ_real : ∀ u : ℝ, 0 ≤ u → u < 1 → ‖ℱ (u : ℂ)‖ ≤ ε_β := fun u hu0 hu1 => by
    by_cases hu : u = 0
    · subst hu; rw [Complex.ofReal_zero, hℱ_0, norm_zero]; exact hε_pos.le
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      let h : ℝ := -(Real.log u) / β
      have hh_pos : 0 < h := by
        dsimp [h]
        have hlog_neg : Real.log u < 0 := Real.log_neg hu_pos hu1
        exact div_pos (by linarith) hβ_pos
      have hu_exp : Real.exp (-β * h) = u := by
        dsimp [h]
        rw [show -β * (-(Real.log u) / β) = Real.log u by field_simp [hβ_pos.ne']]
        exact Real.exp_log hu_pos
      have hsw := shiftedSpinWaveSeries_idealMagnon C hβ_pos hh_pos
      rw [hu_exp] at hsw
      have hℱ_im : (ℱ (u : ℂ)).im = 0 := by
        dsimp [ℱ]; rw [M.hgHol_real β hβ_pos u hu0 hu1, hsw.2, sub_self]
      have hℱ_norm : ‖ℱ (u : ℂ)‖ = |(ℱ (u : ℂ)).re| := by
        have heq : ℱ (u : ℂ) = ((ℱ (u : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hℱ_im])
        conv_lhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hℱ_norm]
      have hder := M.hgHol_pressure β hβ_pos h hh_pos
      have hdw : derivWithin (M.pressure β) (Set.Ici h) h =
          C.spin - u * (M.gHol β (u : ℂ)).re := by
        rw [hder.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici h), hu_exp]
      have hlin_h := ((hlin β hβ_ge0).1 h hh_pos).1
      rw [hdw, hu_exp] at hlin_h
      have hdiff_eq : C.spin - (C.spin - u * (M.gHol β (u : ℂ)).re) - C.idealMagnonDensity β h =
          u * (ℱ (u : ℂ)).re := by
        dsimp [ℱ]
        rw [← hsw.1]
        ring
      rw [hdiff_eq, abs_mul, abs_of_pos hu_pos] at hlin_h
      have hrew : C_lin * u * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) = u * ε_β := by
        dsimp [ε_β]; ring
      rw [hrew] at hlin_h
      exact le_of_mul_le_mul_left hlin_h hu_pos
  refine ⟨hε_pos, hε_le1, h0_bd, fun h hh_pos => ?_⟩
  let z : ℝ := Real.exp (-β * h)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hcc_z := hcc ε_β ℱ hε_pos hε_le1 hℱ_diff hℱ_0 hℱ_disk hℱ_real z hz0.le hz1
  have hsw := shiftedSpinWaveSeries_idealMagnon C hβ_pos hh_pos
  have hre_E : ((z : ℂ) * ℱ (z : ℂ)).re =
      C.spin - M.magnetization β h - C.idealMagnonDensity β h := by
    simp only [ThermodynamicLeeYangModel.magnetization, hh_pos.ne', ↓reduceIte]
    dsimp [ℱ]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, mul_sub]
    have h1 : z * (C.shiftedSpinWaveSeries β (z : ℂ)).re = C.idealMagnonDensity β h := hsw.1
    dsimp [z] at h1 ⊢
    linarith
  exact ⟨hre_E, hcc_z.2.1, hcc_z.2.2⟩

/-! ### Clause 2: Quadratic fugacity free-energy and magnetization bounds -/

lemma t07_clause2_freeEnergy_and_mag {d : ℕ} {C : FiniteRangeCoupling d}
    (M : ThermodynamicLeeYangModel d C)
    (β₁ C_lin C_cc : ℝ) (hβ₁_ge : M.β₀ ≤ β₁) (hC_lin : 0 < C_lin) (hC_cc : 0 < C_cc)
    (hcore : ∀ β ≥ β₁,
      let ε_β := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
      0 < ε_β ∧ ε_β ≤ 1 ∧
      |C.spin - M.magnetization β 0 - C.idealMagnonDensity β 0| ≤ ε_β ∧
      ∀ h > 0,
        let z := Real.exp (-β * h)
        let ℱ : ℂ → ℂ := fun w => M.gHol β w - C.shiftedSpinWaveSeries β w
        let ℰ : ℂ → ℂ := fun w => w * ℱ w
        (ℰ (z : ℂ)).re = C.spin - M.magnetization β h - C.idealMagnonDensity β h ∧
        ‖ℰ (z : ℂ)‖ ≤ C_cc * z ^ 2 * ε_β * (1 + Real.log (1 / ε_β)) ^ 3 ∧
        ‖deriv ℰ (z : ℂ)‖ ≤
          C_cc * (z * ε_β / (1 - z)) * (1 + Real.log (1 / (ε_β * (1 - z)))) ^ 3)
    (σ' : ℝ) (hσ'_pos : 0 < σ') (hσ'_lt : σ' < sigmaExp d) :
    ∃ C_fe C_mag : ℝ, 0 < C_fe ∧ 0 < C_mag ∧
      ∀ β ≥ β₁, ∀ h ≥ 0,
        let z := Real.exp (-β * h)
        |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
          C_fe * z ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
        |M.freeEnergy β h -
          (C.e₀ - C.spin * h -
            C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
          C_fe * z * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
        |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
          C_mag * z ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') ∧
        |C.spin - M.magnetization β h -
          C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
          C_mag * z * β ^ (-((d : ℝ) + 2) / 2 - σ') := by
  rcases (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.2 with
    ⟨C₂, C₃, hC₂_pos, hC₃_pos, ht04_asym⟩
  -- Absorb (1 + log(1 / ε_β))^3 * β^(-(σ - σ')) ≤ K_log
  let α_exp : ℝ := ((d : ℝ) + 2) / 2 + sigmaExp d
  have hα_pos : 0 < α_exp := by dsimp [α_exp, sigmaExp]; have := C.hd; positivity
  let L_c : ℝ := max 1 (1 + |Real.log C_lin|) + α_exp
  have hL_c_pos : 0 < L_c := by
    dsimp [L_c]; have : (1 : ℝ) ≤ max 1 (1 + |Real.log C_lin|) := le_max_left _ _; linarith
  rcases one_add_log_cube_mul_rpow_neg_le (sub_pos.mpr hσ'_lt) with ⟨K_log, hK_log_pos, hK_log⟩
  let C_mag0 : ℝ := max C_lin (C_cc * C_lin * L_c ^ 3 * K_log)
  have hC_mag0_pos : 0 < C_mag0 := lt_of_lt_of_le hC_lin (le_max_left _ _)
  let C_mag : ℝ := C_mag0 + C₂
  let C_fe : ℝ := C_mag0 / 2 + C₃
  have hC_mag_pos : 0 < C_mag := by dsimp [C_mag]; linarith
  have hC_fe_pos : 0 < C_fe := by dsimp [C_fe]; linarith
  have hσ_lt1 : sigmaExp d < 1 := by
    unfold sigmaExp
    rw [div_lt_one (by have := C.hd; positivity)]
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
    linarith
  -- Step 1: Prove magnetization vs idealMagnonDensity with constant C_mag0 for all β ≥ β₁, h ≥ 0
  have hmag_ideal : ∀ β ≥ β₁, ∀ h ≥ 0,
      |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
        C_mag0 * (Real.exp (-β * h)) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') := by
    intro β hβ h hh
    have hβ_ge2 : 2 ≤ β := le_trans M.hβ₀_pos (le_trans hβ₁_ge hβ)
    have hβ_ge1 : 1 ≤ β := by linarith
    have hβ_pos : 0 < β := by linarith
    have hc := hcore β hβ
    set ε_β : ℝ := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
    have hpow_le : β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ≤ β ^ (-((d : ℝ) + 2) / 2 - σ') :=
      Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by linarith)
    by_cases hh0 : h = 0
    · subst hh0
      simp only [mul_zero, Real.exp_zero, one_pow, mul_one]
      calc |C.spin - M.magnetization β 0 - C.idealMagnonDensity β 0|
          ≤ C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := hc.2.2.1
        _ ≤ C_lin * β ^ (-((d : ℝ) + 2) / 2 - σ') :=
            mul_le_mul_of_nonneg_left hpow_le hC_lin.le
        _ ≤ C_mag0 * β ^ (-((d : ℝ) + 2) / 2 - σ') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ_pos.le _)
    · have hh_pos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
      have hch := hc.2.2.2 h hh_pos
      have hlog_bd : 1 + Real.log (1 / ε_β) ≤ L_c * (1 + Real.log β) := by
        have h1 : Real.log (1 / ε_β) = -Real.log C_lin + α_exp * Real.log β := by
          dsimp [ε_β, α_exp]
          rw [one_div, Real.log_inv, Real.log_mul hC_lin.ne' (Real.rpow_pos_of_pos hβ_pos _).ne',
            Real.log_rpow hβ_pos]
          ring
        rw [h1]
        have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ_ge1
        have hneg_le : -Real.log C_lin ≤ |Real.log C_lin| := neg_le_abs _
        have hL1 : 1 + |Real.log C_lin| ≤ L_c := by
          dsimp [L_c]; linarith [le_max_right (1 : ℝ) (1 + |Real.log C_lin|)]
        have hL2 : α_exp ≤ L_c := by
          dsimp [L_c]; linarith [le_max_left (1 : ℝ) (1 + |Real.log C_lin|)]
        nlinarith
      have hlog_nn : 0 ≤ 1 + Real.log (1 / ε_β) := by
        have : 0 ≤ Real.log (1 / ε_β) := Real.log_nonneg ((one_le_div hc.1).mpr hc.2.1)
        linarith
      have habs_le : |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
          ‖(Real.exp (-β * h) : ℂ) * (M.gHol β (Real.exp (-β * h)) -
            C.shiftedSpinWaveSeries β (Real.exp (-β * h)))‖ := by
        rw [← hch.1]
        exact Complex.abs_re_le_norm _
      refine habs_le.trans (hch.2.1.trans ?_)
      have hexp_split : β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) =
          β ^ (-((d : ℝ) + 2) / 2 - σ') * β ^ (-(sigmaExp d - σ')) := by
        rw [← Real.rpow_add hβ_pos]; congr 1; ring
      calc C_cc * (Real.exp (-β * h)) ^ 2 * ε_β * (1 + Real.log (1 / ε_β)) ^ 3
          ≤ C_cc * (Real.exp (-β * h)) ^ 2 * ε_β * (L_c * (1 + Real.log β)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_bd 3) (by positivity)
        _ = (C_cc * C_lin * L_c ^ 3) * (Real.exp (-β * h)) ^ 2 *
              β ^ (-((d : ℝ) + 2) / 2 - σ') * ((1 + Real.log β) ^ 3 * β ^ (-(sigmaExp d - σ'))) := by
            dsimp [ε_β]; rw [hexp_split, mul_pow]; ring
        _ ≤ (C_cc * C_lin * L_c ^ 3) * (Real.exp (-β * h)) ^ 2 *
              β ^ (-((d : ℝ) + 2) / 2 - σ') * K_log :=
            mul_le_mul_of_nonneg_left (hK_log β hβ_ge1) (by positivity)
        _ = (C_cc * C_lin * L_c ^ 3 * K_log) * (Real.exp (-β * h)) ^ 2 *
              β ^ (-((d : ℝ) + 2) / 2 - σ') := by ring
        _ ≤ C_mag0 * (Real.exp (-β * h)) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') := by
            gcongr; exact le_max_right _ _
  -- Step 2: Integrate hmag_ideal from h to ∞ to get freeEnergy vs idealFreeEnergy with C_mag0 / 2!
  have hfe_ideal : ∀ β ≥ β₁, ∀ h ≥ 0,
      |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
        (C_mag0 / 2) * (Real.exp (-β * h)) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
    intro β hβ h hh
    have hβ_ge0 : M.β₀ ≤ β := le_trans hβ₁_ge hβ
    have hβ_ge2 : 2 ≤ β := le_trans M.hβ₀_pos hβ_ge0
    have hβ_pos : 0 < β := by linarith
    let Δ : ℝ → ℝ := fun u => M.freeEnergy β u - C.idealFreeEnergy β u
    -- Step 2a: Δ is continuous on [0, ∞)
    have hpress_cont : Continuous (M.pressure β) := by
      have h1 := (M.hp_convex_h β hβ_ge0).continuousOn_interior
      rwa [interior_univ, continuousOn_univ] at h1
    have hideal_eq : ∀ u ≥ 0, C.idealFreeEnergy β u =
        C.e₀ - C.spin * u - ∫ t in Set.Ioi u, C.idealMagnonDensity β t := fun u hu => by
      have h1 := ((t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β u hβ_pos hu).2.2.2.2.2
      linarith
    have hint0 : IntegrableOn (C.idealMagnonDensity β) (Set.Ioi 0) volume :=
      ((t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β 0 hβ_pos le_rfl).2.2.2.2.1
    have htail_eq : ∀ u ≥ 0,
        (∫ t in Set.Ioi (0 : ℝ), C.idealMagnonDensity β t) -
          (∫ t in Set.Ioi u, C.idealMagnonDensity β t) =
          ∫ t in (0 : ℝ)..u, C.idealMagnonDensity β t := fun u hu => by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 u ∪ Set.Ioi u :=
        (Set.Ioc_union_Ioi_eq_Ioi hu).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) u) (Set.Ioi u) := Set.Ioc_disjoint_Ioi_same
      have hint_ioc : IntegrableOn (C.idealMagnonDensity β) (Set.Ioc 0 u) volume :=
        hint0.mono_set (Set.Ioc_subset_Ioi_self)
      have hint_ioi : IntegrableOn (C.idealMagnonDensity β) (Set.Ioi u) volume :=
        hint0.mono_set (Set.Ioi_subset_Ioi hu)
      have h1 : ∫ t in Set.Ioi (0 : ℝ), C.idealMagnonDensity β t =
          (∫ t in Set.Ioc 0 u, C.idealMagnonDensity β t) +
            (∫ t in Set.Ioi u, C.idealMagnonDensity β t) := by
        conv_lhs => rw [hsplit]
        exact setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi
      rw [intervalIntegral.integral_of_le hu]
      linarith
    have hΔ_cont_on : ContinuousOn Δ (Set.Ici 0) := by
      have hfe_cont : Continuous (M.freeEnergy β) := hpress_cont.neg
      have hI_cont : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, C.idealMagnonDensity β t) (Set.Ici 0) := by
        intro u hu
        have hint_u : ∀ a b, 0 ≤ a → 0 ≤ b →
            IntervalIntegrable (C.idealMagnonDensity β) volume a b := fun a b ha hb => by
          rw [intervalIntegrable_iff]
          exact hint0.mono_set (by
            intro x hx
            simp only [Set.mem_uIoc, Set.mem_Ioi] at hx ⊢
            rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)
        have hcont_at : ContinuousWithinAt
            (fun v => ∫ t in (0 : ℝ)..v, C.idealMagnonDensity β t) (Set.Ici 0) u := by
          have hu_nn : 0 ≤ u := Set.mem_Ici.mp hu
          have hint_uIcc : IntegrableOn (C.idealMagnonDensity β) (Set.uIcc 0 (u + 1)) volume := by
            rw [Set.uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
            exact hint0.mono_set Set.Ioc_subset_Ioi_self
          have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := u + 1)
            (f := C.idealMagnonDensity β) (μ := volume) hint_uIcc
          have hnhds : Set.Icc (0 : ℝ) (u + 1) ∈ 𝓝[Set.Ici 0] u := by
            rw [mem_nhdsWithin]
            exact ⟨Set.Iio (u + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith),
              fun x ⟨hx1, hx2⟩ => ⟨Set.mem_Ici.mp hx2, (Set.mem_Iio.mp hx1).le⟩⟩
          rw [Set.uIcc_of_le (by linarith)] at h1
          exact (h1 u ⟨hu_nn, by linarith⟩).mono_of_mem_nhdsWithin hnhds
        exact hcont_at
      have hcongr : Set.EqOn Δ (fun u =>
          M.freeEnergy β u - (C.e₀ - C.spin * u -
            ((∫ t in Set.Ioi (0 : ℝ), C.idealMagnonDensity β t) -
              ∫ t in (0 : ℝ)..u, C.idealMagnonDensity β t))) (Set.Ici 0) := fun u hu => by
        dsimp [Δ]
        rw [hideal_eq u hu, ← htail_eq u hu]
        ring
      refine ContinuousOn.congr ?_ hcongr
      exact hfe_cont.continuousOn.sub ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
        (continuousOn_const.sub hI_cont))
    -- Step 2b: For any a, b with 0 < a ≤ b, |Δ b - Δ a| ≤ (C_mag0 / 2) * (exp(-β a))^2 * β^(-(d+4)/2 - σ')
    have hdiff_ab : ∀ a b : ℝ, 0 < a → a ≤ b →
        |Δ b - Δ a| ≤ (C_mag0 / 2) * (Real.exp (-β * a)) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
      intro a b ha hab
      have hdiff_press : M.pressure β b - M.pressure β a =
          ∫ u in a..b, (C.spin - (C.spin - M.magnetization β u)) := by
        have hd : ∀ u ∈ Set.uIcc a b,
            HasDerivAt (M.pressure β) (C.spin - (C.spin - M.magnetization β u)) u := fun u hu => by
          have hu_pos : 0 < u := by
            rw [Set.uIcc_of_le hab] at hu; linarith [hu.1]
          simp only [ThermodynamicLeeYangModel.magnetization, hu_pos.ne', ↓reduceIte, sub_sub_cancel]
          exact M.hgHol_pressure β hβ_pos u hu_pos
        have hcont_mag : ContinuousOn (fun u => C.spin - (C.spin - M.magnetization β u)) (Set.uIcc a b) := by
          rw [Set.uIcc_of_le hab]
          have hcongr : Set.EqOn (fun u => C.spin - (C.spin - M.magnetization β u))
              (fun u => C.spin - Real.exp (-β * u) * (M.gHol β (Real.exp (-β * u))).re) (Set.Icc a b) :=
            fun u hu => by
              have hu_pos : 0 < u := by linarith [hu.1]
              simp [ThermodynamicLeeYangModel.magnetization, hu_pos.ne']
          refine ContinuousOn.congr ?_ hcongr
          refine continuousOn_const.sub ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn.mul ?_)
          refine Complex.continuous_re.continuousOn.comp
            ((M.hgHol_diff β hβ_pos).continuousOn.comp
              (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).continuousOn ?_)
            (Set.mapsTo_univ _ _)
          intro u hu
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_lt_one_iff.mpr (by nlinarith [hu.1])
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_mag.intervalIntegrable)).symm
      have hdiff_ideal : C.idealFreeEnergy β b - C.idealFreeEnergy β a =
          -C.spin * (b - a) + ∫ u in a..b, C.idealMagnonDensity β u := by
        rw [hideal_eq b (by linarith), hideal_eq a ha.le]
        have hsplit : ∫ u in a..b, C.idealMagnonDensity β u =
            (∫ t in (0 : ℝ)..b, C.idealMagnonDensity β t) -
              (∫ t in (0 : ℝ)..a, C.idealMagnonDensity β t) := by
          have h1 : IntervalIntegrable (C.idealMagnonDensity β) volume 0 a := by
            rw [intervalIntegrable_iff]; exact hint0.mono_set (by
              intro x hx; rw [Set.uIoc_of_le ha.le] at hx; exact hx.1)
          have h2 : IntervalIntegrable (C.idealMagnonDensity β) volume a b := by
            rw [intervalIntegrable_iff]; exact hint0.mono_set (by
              intro x hx; rw [Set.uIoc_of_le hab] at hx; exact lt_trans ha hx.1)
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        rw [hsplit, ← htail_eq b (by linarith), ← htail_eq a ha.le]
        ring
      have hΔ_int : Δ b - Δ a =
          ∫ u in a..b, ((C.spin - M.magnetization β u) - C.idealMagnonDensity β u) := by
        have hint_1 : IntervalIntegrable (fun u => C.spin - M.magnetization β u) volume a b := by
          have hcongr : Set.EqOn (fun u => C.spin - M.magnetization β u)
              (fun u => Real.exp (-β * u) * (M.gHol β (Real.exp (-β * u))).re) (Set.uIcc a b) :=
            fun u hu => by
              rw [Set.uIcc_of_le hab] at hu
              have hu_pos : 0 < u := by linarith [hu.1]
              simp [ThermodynamicLeeYangModel.magnetization, hu_pos.ne']
          refine ContinuousOn.intervalIntegrable (ContinuousOn.congr ?_ hcongr)
          refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
          refine Complex.continuous_re.continuousOn.comp
            ((M.hgHol_diff β hβ_pos).continuousOn.comp
              (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).continuousOn ?_)
            (Set.mapsTo_univ _ _)
          intro u hu
          rw [Set.uIcc_of_le hab] at hu
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_lt_one_iff.mpr (by nlinarith [hu.1])
        have hint_2 : IntervalIntegrable (C.idealMagnonDensity β) volume a b := by
          rw [intervalIntegrable_iff]
          exact hint0.mono_set fun x hx => by
            rw [Set.uIoc_of_le hab] at hx; exact lt_trans ha hx.1
        rw [intervalIntegral.integral_sub hint_1 hint_2]
        have hpress_sub : M.pressure β b - M.pressure β a =
            C.spin * (b - a) - ∫ u in a..b, (C.spin - M.magnetization β u) := by
          rw [hdiff_press, intervalIntegral.integral_sub intervalIntegrable_const hint_1,
            intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        dsimp [Δ, ThermodynamicLeeYangModel.freeEnergy]
        linarith [hdiff_ideal, hpress_sub]
      rw [hΔ_int]
      have hnorm : |∫ u in a..b, ((C.spin - M.magnetization β u) - C.idealMagnonDensity β u)| ≤
          ∫ u in a..b, |(C.spin - M.magnetization β u) - C.idealMagnonDensity β u| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      refine hnorm.trans ?_
      have hint_abs : IntervalIntegrable
          (fun u => |(C.spin - M.magnetization β u) - C.idealMagnonDensity β u|) volume a b := by
        have hint_1 : IntervalIntegrable (fun u => C.spin - M.magnetization β u) volume a b := by
          have hcongr : Set.EqOn (fun u => C.spin - M.magnetization β u)
              (fun u => Real.exp (-β * u) * (M.gHol β (Real.exp (-β * u))).re) (Set.uIcc a b) :=
            fun u hu => by
              rw [Set.uIcc_of_le hab] at hu
              have hu_pos : 0 < u := by linarith [hu.1]
              simp [ThermodynamicLeeYangModel.magnetization, hu_pos.ne']
          refine ContinuousOn.intervalIntegrable (ContinuousOn.congr ?_ hcongr)
          refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
          refine Complex.continuous_re.continuousOn.comp
            ((M.hgHol_diff β hβ_pos).continuousOn.comp
              (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).continuousOn ?_)
            (Set.mapsTo_univ _ _)
          intro u hu
          rw [Set.uIcc_of_le hab] at hu
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_lt_one_iff.mpr (by nlinarith [hu.1])
        have hint_2 : IntervalIntegrable (C.idealMagnonDensity β) volume a b := by
          rw [intervalIntegrable_iff]
          exact hint0.mono_set fun x hx => by
            rw [Set.uIoc_of_le hab] at hx; exact lt_trans ha hx.1
        exact (hint_1.sub hint_2).abs
      have hint_rhs : IntervalIntegrable
          (fun u => C_mag0 * (Real.exp (-β * u)) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ')) volume a b :=
        ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).pow 2)).mul continuous_const).intervalIntegrable _ _
      have hmono : ∫ u in a..b, |(C.spin - M.magnetization β u) - C.idealMagnonDensity β u| ≤
          ∫ u in a..b, C_mag0 * (Real.exp (-β * u)) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') :=
        intervalIntegral.integral_mono_on hab hint_abs hint_rhs fun u hu =>
          hmag_ideal β hβ u (by linarith [hu.1])
      refine hmono.trans ?_
      -- Evaluate ∫_a^b exp(-2 β u) du = (exp(-2 β a) - exp(-2 β b)) / (2 β) ≤ exp(-2 β a) / (2 β)
      have hexp_int : ∫ u in a..b, (Real.exp (-β * u)) ^ 2 =
          (Real.exp (-2 * β * a) - Real.exp (-2 * β * b)) / (2 * β) := by
        have hrew : (fun u : ℝ => (Real.exp (-β * u)) ^ 2) = fun u => Real.exp (-2 * β * u) := by
          ext u; rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hrew]
        have hd : ∀ u ∈ Set.uIcc a b,
            HasDerivAt (fun t : ℝ => -Real.exp (-2 * β * t) / (2 * β)) (Real.exp (-2 * β * u)) u :=
          fun u _ => by
            have h1 : HasDerivAt (fun t : ℝ => -2 * β * t) (-2 * β) u := by
              simpa using (hasDerivAt_id u).const_mul (-2 * β)
            have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * β * t))
                (Real.exp (-2 * β * u) * (-2 * β)) u :=
              (Real.hasDerivAt_exp (-2 * β * u)).comp u h1
            have h3 := (h2.neg).div_const (2 * β)
            rwa [show -(Real.exp (-2 * β * u) * (-2 * β)) / (2 * β) = Real.exp (-2 * β * u) by
              field_simp [hβ_pos.ne']] at h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
        ring
      have hfactor : ∫ u in a..b, C_mag0 * (Real.exp (-β * u)) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') =
          (C_mag0 * β ^ (-((d : ℝ) + 2) / 2 - σ')) * ∫ u in a..b, (Real.exp (-β * u)) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hfactor, hexp_int]
      have hle_exp : (Real.exp (-2 * β * a) - Real.exp (-2 * β * b)) / (2 * β) ≤
          (Real.exp (-β * a)) ^ 2 / (2 * β) := by
        have h1 : Real.exp (-2 * β * a) = (Real.exp (-β * a)) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * β * b)]) (by positivity)
      calc (C_mag0 * β ^ (-((d : ℝ) + 2) / 2 - σ')) *
              ((Real.exp (-2 * β * a) - Real.exp (-2 * β * b)) / (2 * β))
          ≤ (C_mag0 * β ^ (-((d : ℝ) + 2) / 2 - σ')) * ((Real.exp (-β * a)) ^ 2 / (2 * β)) :=
            mul_le_mul_of_nonneg_left hle_exp (by positivity)
        _ = (C_mag0 / 2) * (Real.exp (-β * a)) ^ 2 * (β ^ (-((d : ℝ) + 2) / 2 - σ') * β ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = (C_mag0 / 2) * (Real.exp (-β * a)) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
            rw [← Real.rpow_add hβ_pos]; congr 2; ring
    -- Step 2c: Let a → h+ to get |Δ b - Δ h| ≤ (C_mag0 / 2) * (exp(-β h))^2 * β^(-(d+4)/2 - σ') for all b > h
    have hdiff_hb : ∀ b : ℝ, h < b →
        |Δ b - Δ h| ≤ (C_mag0 / 2) * (Real.exp (-β * h)) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
      intro b hb
      let seq : ℕ → ℝ := fun n => h + (b - h) / ((n + 2 : ℕ) : ℝ)
      have hseq_gt : ∀ n, 0 < seq n := fun n => by dsimp [seq]; positivity
      have hseq_le : ∀ n, seq n ≤ b := fun n => by
        dsimp [seq]
        have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
        have h2 : (b - h) / ((n + 2 : ℕ) : ℝ) ≤ b - h :=
          div_le_self (by linarith) h1
        linarith
      have hseq_tend : Tendsto seq atTop (𝓝[Set.Ici 0] h) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => (hseq_gt n).le⟩
        have h0 : Tendsto (fun n : ℕ => (b - h) / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
          have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
          simpa [div_eq_mul_inv, mul_zero] using hinv.const_mul (b - h)
        simpa [seq, add_zero] using (tendsto_const_nhds (x := h)).add h0
      have hlhs_tend : Tendsto (fun n => |Δ b - Δ (seq n)|) atTop (nhds |Δ b - Δ h|) :=
        (((tendsto_const_nhds (x := Δ b)).sub ((hΔ_cont_on h hh).tendsto.comp hseq_tend)).abs)
      have hrhs_tend : Tendsto
          (fun n => (C_mag0 / 2) * (Real.exp (-β * seq n)) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ'))
          atTop (nhds ((C_mag0 / 2) * (Real.exp (-β * h)) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ'))) := by
        have hseq_tend' : Tendsto seq atTop (nhds h) := hseq_tend.mono_right nhdsWithin_le_nhds
        exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).pow 2).continuousAt.tendsto.comp
          hseq_tend' |>.const_mul (C_mag0 / 2)).mul_const _
      exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (Eventually.of_forall fun n => hdiff_ab (seq n) b (hseq_gt n) (hseq_le n))
    -- Step 2d: Let b → +∞; since Δ b → 0, conclude |Δ h| ≤ ...
    have hΔ_tend0 : Tendsto (fun n : ℕ => Δ (h + (n + 1 : ℝ))) atTop (nhds 0) := by
      have hS_nn : 0 ≤ C.spin := by unfold FiniteRangeCoupling.spin; positivity
      have hexp_tend0 : Tendsto (fun n : ℕ => Real.exp (-β * (h + (n + 1 : ℝ)))) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => β * (h + (n + 1 : ℝ))) atTop atTop :=
          Tendsto.const_mul_atTop hβ_pos
            (tendsto_atTop_add_const_left atTop h
              (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
        have h2 : (fun n : ℕ => Real.exp (-β * (h + ((n : ℝ) + 1)))) =
            fun (n : ℕ) => Real.exp (-(β * (h + ((n : ℝ) + 1)))) := by ext n; ring_nf
        rw [h2]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      have hp1 : Tendsto (fun n : ℕ =>
          M.freeEnergy β (h + (n + 1 : ℝ)) - (C.e₀ - C.spin * (h + (n + 1 : ℝ)))) atTop (nhds 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have htop : Tendsto (fun n : ℕ => (2 * C.spin / β) * Real.exp (-β * (h + (n + 1 : ℝ))))
            atTop (nhds 0) := by simpa [mul_zero] using hexp_tend0.const_mul (2 * C.spin / β)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htop
        have hhf := M.hp_high_field β hβ_ge0 (h + (n + 1 : ℝ)) (by positivity)
        rw [sub_zero, Real.norm_eq_abs]
        dsimp [ThermodynamicLeeYangModel.freeEnergy]
        have hrew : -M.pressure β (h + (n + 1 : ℝ)) - (C.e₀ - C.spin * (h + (n + 1 : ℝ))) =
            -(M.pressure β (h + (n + 1 : ℝ)) - C.spin * (h + (n + 1 : ℝ)) + C.e₀) := by ring
        rw [hrew, abs_neg, abs_of_nonneg hhf.1]
        exact hhf.2
      have hp2 : Tendsto (fun n : ℕ =>
          C.idealFreeEnergy β (h + (n + 1 : ℝ)) - (C.e₀ - C.spin * (h + (n + 1 : ℝ)))) atTop (nhds 0) := by
        -- From t04: |C.idealFreeEnergy β u - (C.e₀ - C.spin * u - C.kappa * (...))| ≤ C₃ * exp(-β u) * ...
        -- and polylog s z ≤ z * zetaReal s for s > 1, 0 ≤ z ≤ 1!
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h21 : ∀ u ≥ 0, |C.idealFreeEnergy β u - (C.e₀ - C.spin * u)| ≤
            (C.kappa * (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)) +
              C₃ * β ^ (-((d : ℝ) + 6) / 2)) * Real.exp (-β * u) := fun u hu => by
          have ht4 := (ht04_asym β u (by linarith) hu).2
          set z := Real.exp (-β * u)
          have hz0 : 0 ≤ z := (Real.exp_pos _).le
          have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hpoly_le : ∀ s : ℝ, 1 < s → 0 ≤ polylog s z ∧ polylog s z ≤ z * zetaReal s :=
            fun s hs => by
              have hsumm_z : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ s)⁻¹) :=
                summable_succ_rpow_inv hs
              have hterm_le : ∀ m : ℕ, z ^ (m + 1) / ((m + 1 : ℝ) ^ s) ≤
                  z * ((m + 1 : ℝ) ^ s)⁻¹ := fun m => by
                rw [div_eq_mul_inv, pow_succ']
                have hm_le : z ^ m ≤ 1 := pow_le_one₀ hz0 hz1
                exact mul_le_mul_of_nonneg_right
                  (by calc z * z ^ m ≤ z * 1 := mul_le_mul_of_nonneg_left hm_le hz0
                    _ = z := mul_one z) (by positivity)
              have hsumm_p : Summable (fun m : ℕ => z ^ (m + 1) / ((m + 1 : ℝ) ^ s)) :=
                Summable.of_nonneg_of_le (fun m => by positivity) hterm_le (hsumm_z.mul_left z)
              refine ⟨tsum_nonneg fun m => by positivity, ?_⟩
              unfold polylog zetaReal
              rw [← tsum_mul_left]
              exact hsumm_p.tsum_le_tsum hterm_le (hsumm_z.mul_left z)
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
          have hp_d2 := hpoly_le (((d : ℝ) + 2) / 2) (by linarith)
          have hp_d4 := hpoly_le (((d : ℝ) + 4) / 2) (by linarith)
          have hkap_pos : 0 < C.kappa := (t01_dispersion_stiffness_and_3d_dyson_constants.1 d C).2.2.1
          have hq_pos : 0 < C.quarticConst :=
            (t01_dispersion_stiffness_and_3d_dyson_constants.1 d C).2.2.2.1
          have hmain_le :
              |C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2))| ≤
              C.kappa * (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
                C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)) * z := by
            rw [abs_of_nonneg (by positivity [hp_d2.1, hp_d4.1])]
            have h1 : polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) ≤
                z * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) :=
              mul_le_mul_of_nonneg_right hp_d2.2 (Real.rpow_nonneg hβ_pos.le _)
            have h2 : C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2) ≤
                C.quarticConst * (z * zetaReal (((d : ℝ) + 4) / 2)) * β ^ (-((d : ℝ) + 4) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_d4.2 hq_pos.le)
                (Real.rpow_nonneg hβ_pos.le _)
            have hadd := add_le_add h1 h2
            have hmul := mul_le_mul_of_nonneg_left hadd hkap_pos.le
            linarith
          have htri : |C.idealFreeEnergy β u - (C.e₀ - C.spin * u)| ≤
              |C.idealFreeEnergy β u - (C.e₀ - C.spin * u -
                C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                  C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| +
              |C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2))| := by
            have hrew : C.idealFreeEnergy β u - (C.e₀ - C.spin * u) =
                (C.idealFreeEnergy β u - (C.e₀ - C.spin * u -
                  C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                    C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))) -
                C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                  C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)) := by ring
            rw [hrew]; exact abs_sub _ _
          linarith
        let K_id : ℝ := C.kappa * (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
            C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)) +
            C₃ * β ^ (-((d : ℝ) + 6) / 2)
        have htop : Tendsto (fun n : ℕ => K_id * Real.exp (-β * (h + (n + 1 : ℝ)))) atTop (nhds 0) := by
          simpa [mul_zero] using hexp_tend0.const_mul K_id
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htop
        rw [sub_zero, Real.norm_eq_abs]
        exact h21 (h + (n + 1 : ℝ)) (by positivity)
      have hsub := hp1.sub hp2
      rw [sub_self] at hsub
      refine hsub.congr fun n => ?_
      dsimp [Δ]; ring
    have hlhs : Tendsto (fun n : ℕ => |Δ (h + (n + 1 : ℝ)) - Δ h|) atTop (nhds |Δ h|) := by
      have h1 := (hΔ_tend0.sub_const (Δ h)).abs
      simpa [zero_sub, abs_neg] using h1
    exact le_of_tendsto hlhs
      (Eventually.of_forall fun n => hdiff_hb (h + (n + 1 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  -- Step 3: Assemble all 4 bounds!
  refine ⟨C_fe, C_mag, hC_fe_pos, hC_mag_pos, fun β hβ h hh => ?_⟩
  have hβ_ge2 : 2 ≤ β := le_trans M.hβ₀_pos (le_trans hβ₁_ge hβ)
  have hβ_ge1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  set z : ℝ := Real.exp (-β * h)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hz_sq_le : z ^ 2 ≤ z := by nlinarith
  have ht4 := ht04_asym β h hβ_ge1 hh
  have h1 := hfe_ideal β hβ h hh
  have h3 := hmag_ideal β hβ h hh
  have hB1 : |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
      C_fe * z ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
    refine h1.trans ?_
    gcongr; dsimp [C_fe]; linarith
  have hB3 : |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
      C_mag * z ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') := by
    refine h3.trans ?_
    gcongr; dsimp [C_mag]; linarith
  have hB2 : |M.freeEnergy β h -
      (C.e₀ - C.spin * h -
        C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
          C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
      C_fe * z * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
    have hpow_le : β ^ (-((d : ℝ) + 6) / 2) ≤ β ^ (-((d : ℝ) + 4) / 2 - σ') :=
      Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by linarith)
    have htri := abs_sub_le (M.freeEnergy β h) (C.idealFreeEnergy β h)
      (C.e₀ - C.spin * h - C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
        C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))
    have h1' : |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
        (C_mag0 / 2) * z * β ^ (-((d : ℝ) + 4) / 2 - σ') :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq_le (by positivity))
        (Real.rpow_nonneg hβ_pos.le _))
    have h2' : |C.idealFreeEnergy β h -
        (C.e₀ - C.spin * h -
          C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
        C₃ * z * β ^ (-((d : ℝ) + 4) / 2 - σ') :=
      ht4.2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    dsimp [C_fe]; linarith
  have hB4 : |C.spin - M.magnetization β h -
      C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
        C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
      C_mag * z * β ^ (-((d : ℝ) + 2) / 2 - σ') := by
    have hpow_le : β ^ (-((d : ℝ) + 4) / 2) ≤ β ^ (-((d : ℝ) + 2) / 2 - σ') :=
      Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by linarith)
    have htri := abs_sub_le (C.spin - M.magnetization β h) (C.idealMagnonDensity β h)
      (C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
        C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2)))
    have h1' : |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
        C_mag0 * z * β ^ (-((d : ℝ) + 2) / 2 - σ') :=
      h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq_le hC_mag0_pos.le)
        (Real.rpow_nonneg hβ_pos.le _))
    have h2' : |C.idealMagnonDensity β h -
        C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
          C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
        C₂ * z * β ^ (-((d : ℝ) + 2) / 2 - σ') :=
      ht4.1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    dsimp [C_mag]; linarith
  exact ⟨hB1, hB2, hB3, hB4⟩

/-! ### Clause 4: Longitudinal susceptibility asymptotics -/

lemma t07_clause4_susceptibility {d : ℕ} {C : FiniteRangeCoupling d}
    (M : ThermodynamicLeeYangModel d C)
    (β₁ C_lin C_cc : ℝ) (hβ₁_ge : M.β₀ ≤ β₁) (hC_lin : 0 < C_lin) (hC_cc : 0 < C_cc)
    (hcore : ∀ β ≥ β₁,
      let ε_β := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
      0 < ε_β ∧ ε_β ≤ 1 ∧
      |C.spin - M.magnetization β 0 - C.idealMagnonDensity β 0| ≤ ε_β ∧
      ∀ h > 0,
        let z := Real.exp (-β * h)
        let ℱ : ℂ → ℂ := fun w => M.gHol β w - C.shiftedSpinWaveSeries β w
        let ℰ : ℂ → ℂ := fun w => w * ℱ w
        (ℰ (z : ℂ)).re = C.spin - M.magnetization β h - C.idealMagnonDensity β h ∧
        ‖ℰ (z : ℂ)‖ ≤ C_cc * z ^ 2 * ε_β * (1 + Real.log (1 / ε_β)) ^ 3 ∧
        ‖deriv ℰ (z : ℂ)‖ ≤
          C_cc * (z * ε_β / (1 - z)) * (1 + Real.log (1 / (ε_β * (1 - z)))) ^ 3) :
    ∃ C_chi : ℝ, 0 < C_chi ∧ ∀ β ≥ β₁, ∀ h > 0,
      let z := Real.exp (-β * h)
      |M.susceptibility β h -
        C.kappa * β ^ (1 - (d : ℝ) / 2) *
          (polylog (((d : ℝ) - 2) / 2) z +
            C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
        C_chi * (z * β ^ (-(d : ℝ) / 2 - 1) +
          (z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
            (1 + Real.log (β / (1 - z))) ^ 3) := by
  rcases (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).1 with ⟨C₁, hC₁_pos, hhk_asym⟩
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
  have hzeta_pos : 0 < zetaReal ((d : ℝ) / 2 + 1) := by
    have hsumm : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹) :=
      summable_succ_rpow_inv (show (1 : ℝ) < (d : ℝ) / 2 + 1 by linarith)
    have h0 : 0 < ((((0 : ℕ) : ℝ) + 1) ^ ((d : ℝ) / 2 + 1))⁻¹ := by positivity
    exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 fun n _ => by positivity)
  let α_exp : ℝ := ((d : ℝ) + 2) / 2 + sigmaExp d
  have hα_ge1 : 1 ≤ α_exp := by dsimp [α_exp, sigmaExp]; linarith [show (0 : ℝ) < 1 / (800 * (d : ℝ)) by positivity]
  let L_chi : ℝ := α_exp + |Real.log C_lin| + 1
  have hL_chi_pos : 0 < L_chi := by dsimp [L_chi]; positivity
  let C_chi : ℝ := max (C₁ * zetaReal ((d : ℝ) / 2 + 1)) (C_cc * C_lin * L_chi ^ 3)
  have hC_chi_pos : 0 < C_chi := lt_of_lt_of_le (mul_pos hC₁_pos hzeta_pos) (le_max_left _ _)
  refine ⟨C_chi, hC_chi_pos, fun β hβ h hh_pos => ?_⟩
  have hβ_ge2 : 2 ≤ β := le_trans M.hβ₀_pos (le_trans hβ₁_ge hβ)
  have hβ_ge1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  let z : ℝ := Real.exp (-β * h)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz0.le]
    exact hz1
  let ℱ : ℂ → ℂ := fun w => M.gHol β w - C.shiftedSpinWaveSeries β w
  let ℰ : ℂ → ℂ := fun w => w * ℱ w
  -- Step 1: Express M.susceptibility β h = β * z * (deriv ℰ z).re + β * z * (deriv (w * sw) z).re
  have hℰ_diffAt : DifferentiableAt ℂ ℰ (z : ℂ) :=
    differentiableAt_id.mul (((M.hgHol_diff β hβ_pos).sub
      (shiftedSpinWaveSeries_differentiableOn C hβ_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz_ball))
  have hsw_d := mul_shiftedSpinWaveSeries_hasDerivAt C hβ_pos hz_ball
  have hchi_eq : M.susceptibility β h =
      β * z * (deriv ℰ (z : ℂ)).re +
      β * z * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
    -- On Set.Ioi 0, deriv (M.pressure β) u = C.spin - (ℰ (exp(-β u))).re - (exp(-β u) * sw (exp(-β u))).re
    have hev_eq : (fun u => deriv (M.pressure β) u) =ᶠ[𝓝 h]
        fun u => C.spin - (ℰ (Real.exp (-β * u) : ℂ)).re -
          ((Real.exp (-β * u) : ℂ) * C.shiftedSpinWaveSeries β (Real.exp (-β * u) : ℂ)).re := by
      filter_upwards [isOpen_Ioi.mem_nhds hh_pos] with u hu
      rw [(M.hgHol_pressure β hβ_pos u hu).deriv]
      dsimp [ℰ, ℱ]
      rw [mul_sub, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    have hexp_d : HasDerivAt (fun u : ℝ => Real.exp (-β * u)) (-β * z) h := by
      have h1 : HasDerivAt (fun u : ℝ => -β * u) (-β) h := by
        simpa using (hasDerivAt_id h).const_mul (-β)
      have h2 := (Real.hasDerivAt_exp (-β * h)).comp h h1
      dsimp [z]; rwa [mul_comm] at h2
    have hℰ_d : HasDerivAt (fun u : ℝ => (ℰ (Real.exp (-β * u) : ℂ)).re)
        ((deriv ℰ (z : ℂ)).re * (-β * z)) h := by
      have h1 : HasDerivAt (fun t : ℝ => (ℰ (t : ℂ)).re) (deriv ℰ (z : ℂ)).re z :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (hℰ_diffAt.hasDerivAt.comp_ofReal)
      exact h1.comp h hexp_d
    have hsw_re_d : HasDerivAt
        (fun u : ℝ => ((Real.exp (-β * u) : ℂ) * C.shiftedSpinWaveSeries β (Real.exp (-β * u) : ℂ)).re)
        ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) *
          (-β * z)) h := by
      have hsumm_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * z ^ n *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
        refine Summable.of_nonneg_of_le (fun n => by
          have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
          exact mul_nonneg (by positivity) hhk.1) (fun n => ?_)
          (summable_succ_mul_pow hz0.le hz1)
        have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
        calc ((n + 1 : ℕ) : ℝ) * z ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
            ≤ ((n + 1 : ℕ) : ℝ) * z ^ n * 1 := mul_le_mul_of_nonneg_left hhk.2 (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) * z ^ n := mul_one _
      have hsum_cast : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (z : ℂ) ^ n *
            (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)).re =
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := by
        have hrew : (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (z : ℂ) ^ n *
            (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)) =
            fun n => (((((n + 1 : ℕ) : ℝ) * z ^ n *
              C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ)) := by
          ext n; push_cast; rfl
        rw [hrew, ← Complex.ofReal_tsum, Complex.ofReal_re]
      have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ) * C.shiftedSpinWaveSeries β (t : ℂ)).re)
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) z := by
        rw [← hsum_cast]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (hsw_d.comp_ofReal)
      exact h1.comp h hexp_d
    have htot := ((hasDerivAt_const h C.spin).fun_sub hℰ_d).fun_sub hsw_re_d
    unfold ThermodynamicLeeYangModel.susceptibility
    rw [hev_eq.deriv_eq, htot.deriv]
    ring
  -- Step 2: Bound the main-term spin-wave error vs polylog expansion
  have hmain_err :
      |β * z * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n *
          C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
        C.kappa * β ^ (1 - (d : ℝ) / 2) *
          (polylog (((d : ℝ) - 2) / 2) z +
            C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
      (C₁ * zetaReal ((d : ℝ) / 2 + 1)) * (z * β ^ (-(d : ℝ) / 2 - 1)) := by
    have hsumm_lhs : Summable (fun n : ℕ =>
        β * (((n + 1 : ℕ) : ℝ) * z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))) := by
      refine (Summable.of_nonneg_of_le (fun n => by
        have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
        exact mul_nonneg (by positivity) hhk.1) (fun n => ?_)
        ((summable_succ_mul_pow hz0.le hz1).mul_left z)).mul_left β
      have hhk := heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)
      rw [pow_succ']
      calc ((n + 1 : ℕ) : ℝ) * (z * z ^ n) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
          ≤ ((n + 1 : ℕ) : ℝ) * (z * z ^ n) * 1 := mul_le_mul_of_nonneg_left hhk.2 (by positivity)
        _ = z * (((n + 1 : ℕ) : ℝ) * z ^ n) := by ring
    have hsumm_p1 : Summable (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ (((d : ℝ) - 2) / 2))) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((summable_geometric_of_lt_one hz0.le hz1).mul_left z)
      rw [pow_succ']
      have hden_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (((d : ℝ) - 2) / 2) :=
        Real.one_le_rpow (by linarith) (by linarith)
      exact div_le_self (by positivity) hden_ge1
    have hsumm_p2 : Summable (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ ((d : ℝ) / 2))) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((summable_geometric_of_lt_one hz0.le hz1).mul_left z)
      rw [pow_succ']
      have hden_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((d : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by linarith)
      exact div_le_self (by positivity) hden_ge1
    have hsumm_zeta : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹) :=
      summable_succ_rpow_inv (show (1 : ℝ) < (d : ℝ) / 2 + 1 by linarith)
    let term1 : ℕ → ℝ := fun n =>
      β * (((n + 1 : ℕ) : ℝ) * z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
    let term2 : ℕ → ℝ := fun n =>
      C.kappa * β ^ (1 - (d : ℝ) / 2) *
        (z ^ (n + 1) / ((n + 1 : ℝ) ^ (((d : ℝ) - 2) / 2)) +
          C.quarticConst * β⁻¹ * (z ^ (n + 1) / ((n + 1 : ℝ) ^ ((d : ℝ) / 2))))
    have hsumm_t2 : Summable term2 :=
      (hsumm_p1.add (hsumm_p2.mul_left (C.quarticConst * β⁻¹))).mul_left
        (C.kappa * β ^ (1 - (d : ℝ) / 2))
    have hlhs_eq : β * z * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) = ∑' n : ℕ, term1 n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      dsimp [term1]; rw [pow_succ']; ring
    have hrhs_eq : C.kappa * β ^ (1 - (d : ℝ) / 2) *
        (polylog (((d : ℝ) - 2) / 2) z + C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z) =
        ∑' n : ℕ, term2 n := by
      unfold polylog
      rw [← tsum_mul_left, ← hsumm_p1.tsum_add (hsumm_p2.mul_left (C.quarticConst * β⁻¹)),
        ← tsum_mul_left]
    have hterm_diff : ∀ n : ℕ, |term1 n - term2 n| ≤
        (C₁ * (z * β ^ (-(d : ℝ) / 2 - 1))) * ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ := fun n => by
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have ht_ge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * β := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      have hhk := hhk_asym (((n + 1 : ℕ) : ℝ) * β) ht_ge1
      have ht2_eq : term2 n = β * (((n + 1 : ℕ) : ℝ) * z ^ (n + 1) *
          (C.kappa * (((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2) *
            (1 + C.quarticConst * (((n + 1 : ℕ) : ℝ) * β)⁻¹))) := by
        dsimp [term2]
        have hn_cast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
        rw [hn_cast, Real.mul_rpow hn1_pos.le hβ_pos.le, mul_inv]
        have hβ_pow1 : β * β ^ (-(d : ℝ) / 2) = β ^ (1 - (d : ℝ) / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one β]
          rw [← Real.rpow_add hβ_pos]; congr 1; ring
        have hn_pow1 : (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(d : ℝ) / 2) =
            ((n + 1 : ℝ) ^ (((d : ℝ) - 2) / 2))⁻¹ := by
          conv_lhs => arg 1; rw [← Real.rpow_one ((n : ℝ) + 1)]
          rw [← Real.rpow_add hn1_pos, ← Real.rpow_neg hn1_pos.le]
          congr 1; ring
        have hn_pow2 : (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(d : ℝ) / 2) * (n + 1 : ℝ)⁻¹ =
            ((n + 1 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
          rw [mul_assoc, mul_comm ((n + 1 : ℝ) ^ (-(d : ℝ) / 2)), ← mul_assoc,
            mul_inv_cancel₀ hn1_pos.ne', one_mul, ← Real.rpow_neg hn1_pos.le]
          congr 1; ring
        calc C.kappa * β ^ (1 - (d : ℝ) / 2) *
              (z ^ (n + 1) / (n + 1 : ℝ) ^ (((d : ℝ) - 2) / 2) +
                C.quarticConst * β⁻¹ * (z ^ (n + 1) / (n + 1 : ℝ) ^ ((d : ℝ) / 2)))
            = C.kappa * (β * β ^ (-(d : ℝ) / 2)) * z ^ (n + 1) *
                (((n + 1 : ℝ) ^ (((d : ℝ) - 2) / 2))⁻¹ +
                  C.quarticConst * β⁻¹ * ((n + 1 : ℝ) ^ ((d : ℝ) / 2))⁻¹) := by
                rw [hβ_pow1]; simp only [div_eq_mul_inv]; ring
          _ = C.kappa * (β * β ^ (-(d : ℝ) / 2)) * z ^ (n + 1) *
                ((n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(d : ℝ) / 2) +
                  C.quarticConst * β⁻¹ * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(d : ℝ) / 2) * (n + 1 : ℝ)⁻¹)) := by
                rw [hn_pow2, hn_pow1]
          _ = β * ((n + 1 : ℝ) * z ^ (n + 1) *
                (C.kappa * ((n + 1 : ℝ) ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) *
                  (1 + C.quarticConst * ((n + 1 : ℝ)⁻¹ * β⁻¹)))) := by ring
      rw [ht2_eq]
      dsimp [term1]
      rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos hβ_pos, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * z ^ (n + 1))]
      have h1 : β * (((n + 1 : ℕ) : ℝ) * z ^ (n + 1) *
          |C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) -
            C.kappa * (((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2) *
              (1 + C.quarticConst * (((n + 1 : ℕ) : ℝ) * β)⁻¹)|) ≤
          β * (((n + 1 : ℕ) : ℝ) * z ^ (n + 1) * (C₁ * (((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2 - 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhk (by positivity)) hβ_pos.le
      refine h1.trans ?_
      have hn_cast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hn_cast, Real.mul_rpow hn1_pos.le hβ_pos.le]
      have hβ_pow : β * β ^ (-(d : ℝ) / 2 - 2) = β ^ (-(d : ℝ) / 2 - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one β]
        rw [← Real.rpow_add hβ_pos]; congr 1; ring
      have hn_pow : (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(d : ℝ) / 2 - 2) =
          ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((n : ℝ) + 1)]
        rw [← Real.rpow_add hn1_pos, ← Real.rpow_neg hn1_pos.le]
        congr 1; ring
      have hz_le : z ^ (n + 1) ≤ z := by
        rw [pow_succ']
        calc z * z ^ n ≤ z * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz0.le hz1.le) hz0.le
          _ = z := mul_one z
      calc β * ((n + 1 : ℝ) * z ^ (n + 1) * (C₁ * ((n + 1 : ℝ) ^ (-(d : ℝ) / 2 - 2) * β ^ (-(d : ℝ) / 2 - 2))))
          = C₁ * z ^ (n + 1) * (β * β ^ (-(d : ℝ) / 2 - 2)) * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(d : ℝ) / 2 - 2)) := by
              ring
        _ = C₁ * z ^ (n + 1) * β ^ (-(d : ℝ) / 2 - 1) * ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ := by
              rw [hβ_pow, hn_pow]
        _ ≤ C₁ * z * β ^ (-(d : ℝ) / 2 - 1) * ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ := by
              gcongr
        _ = C₁ * (z * β ^ (-(d : ℝ) / 2 - 1)) * ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ := by ring
    rw [hlhs_eq, hrhs_eq, ← hsumm_lhs.tsum_sub hsumm_t2]
    have hsumm_abs : Summable (fun n : ℕ => |term1 n - term2 n|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_diff
        (hsumm_zeta.mul_left (C₁ * (z * β ^ (-(d : ℝ) / 2 - 1))))
    have hsumm_norm : Summable (fun n : ℕ => ‖term1 n - term2 n‖) := by
      simpa only [Real.norm_eq_abs] using hsumm_abs
    have hnorm_tsum : |∑' n : ℕ, (term1 n - term2 n)| ≤ ∑' n : ℕ, |term1 n - term2 n| := by
      have h1 := norm_tsum_le_tsum_norm hsumm_norm
      simpa only [Real.norm_eq_abs] using h1
    calc |∑' n : ℕ, (term1 n - term2 n)|
        ≤ ∑' n : ℕ, |term1 n - term2 n| := hnorm_tsum
      _ ≤ ∑' n : ℕ, (C₁ * (z * β ^ (-(d : ℝ) / 2 - 1))) * ((n + 1 : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ :=
          hsumm_abs.tsum_le_tsum hterm_diff (hsumm_zeta.mul_left _)
      _ = (C₁ * zetaReal ((d : ℝ) / 2 + 1)) * (z * β ^ (-(d : ℝ) / 2 - 1)) := by
          rw [tsum_mul_left]; unfold zetaReal; ring
  -- Step 3: Bound the Cauchy–Chebyshev derivative error |β * z * (deriv ℰ z).re|
  have hcc_err : |β * z * (deriv ℰ (z : ℂ)).re| ≤
      (C_cc * C_lin * L_chi ^ 3) *
        ((z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
          (1 + Real.log (β / (1 - z))) ^ 3) := by
    have hc := hcore β hβ
    have hch := hc.2.2.2 h hh_pos
    set ε_β : ℝ := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
    have h1z_pos : 0 < 1 - z := by linarith
    have hlog_bd : 1 + Real.log (1 / (ε_β * (1 - z))) ≤ L_chi * (1 + Real.log (β / (1 - z))) := by
      have h1 : Real.log (1 / (ε_β * (1 - z))) =
          -Real.log C_lin + α_exp * Real.log β + Real.log (1 / (1 - z)) := by
        dsimp [ε_β, α_exp]
        rw [show 1 / (C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * (1 - z)) =
            (C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d))⁻¹ * (1 / (1 - z)) by
              rw [one_div, one_div, mul_inv],
          Real.log_mul (by positivity) (by positivity), Real.log_inv,
          Real.log_mul hC_lin.ne' (Real.rpow_pos_of_pos hβ_pos _).ne', Real.log_rpow hβ_pos]
        ring
      have h2 : Real.log (β / (1 - z)) = Real.log β + Real.log (1 / (1 - z)) := by
        rw [show β / (1 - z) = β * (1 / (1 - z)) by ring, Real.log_mul hβ_pos.ne' (by positivity)]
      rw [h1, h2]
      have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ_ge1
      have hlog1z_nn : 0 ≤ Real.log (1 / (1 - z)) := Real.log_nonneg ((one_le_div h1z_pos).mpr (by linarith))
      have hneg_le : -Real.log C_lin ≤ |Real.log C_lin| := neg_le_abs _
      dsimp [L_chi]
      nlinarith [abs_nonneg (Real.log C_lin), hα_ge1]
    have hlog_nn : 0 ≤ 1 + Real.log (1 / (ε_β * (1 - z))) := by
      have h1 : ε_β * (1 - z) ≤ 1 := by nlinarith [hc.1, hc.2.1]
      have : 0 ≤ Real.log (1 / (ε_β * (1 - z))) := Real.log_nonneg ((one_le_div (by positivity)).mpr h1)
      linarith
    have hβ_pow : β * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) = β ^ (-(d : ℝ) / 2 - sigmaExp d) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ_pos]; congr 1; ring
    calc |β * z * (deriv ℰ (z : ℂ)).re|
        = β * z * |(deriv ℰ (z : ℂ)).re| := by rw [abs_mul, abs_of_pos (mul_pos hβ_pos hz0)]
      _ ≤ β * z * ‖deriv ℰ (z : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ β * z * (C_cc * (z * ε_β / (1 - z)) * (1 + Real.log (1 / (ε_β * (1 - z)))) ^ 3) :=
          mul_le_mul_of_nonneg_left hch.2.2 (by positivity)
      _ ≤ β * z * (C_cc * (z * ε_β / (1 - z)) * (L_chi * (1 + Real.log (β / (1 - z)))) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_bd 3) (by positivity))
            (by positivity)
      _ = (C_cc * C_lin * L_chi ^ 3) *
            ((z ^ 2 * (β * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) / (1 - z)) *
              (1 + Real.log (β / (1 - z))) ^ 3) := by
          dsimp [ε_β]; rw [mul_pow]; ring
      _ = (C_cc * C_lin * L_chi ^ 3) *
            ((z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
              (1 + Real.log (β / (1 - z))) ^ 3) := by rw [hβ_pow]
  -- Combine Step 2 + Step 3
  rw [hchi_eq]
  have htri : |β * z * (deriv ℰ (z : ℂ)).re +
      β * z * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
      C.kappa * β ^ (1 - (d : ℝ) / 2) *
        (polylog (((d : ℝ) - 2) / 2) z + C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
      |β * z * (deriv ℰ (z : ℂ)).re| +
      |β * z * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n *
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
      C.kappa * β ^ (1 - (d : ℝ) / 2) *
        (polylog (((d : ℝ) - 2) / 2) z + C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| := by
    rw [add_sub_assoc]; exact abs_add_le _ _
  have hlogz_nn : 0 ≤ (1 + Real.log (β / (1 - z))) ^ 3 := by
    have h1 : 1 ≤ β / (1 - z) := (one_le_div (by linarith)).mpr (by linarith)
    have : 0 ≤ Real.log (β / (1 - z)) := Real.log_nonneg h1
    positivity
  have ht1 : (C₁ * zetaReal ((d : ℝ) / 2 + 1)) * (z * β ^ (-(d : ℝ) / 2 - 1)) ≤
      C_chi * (z * β ^ (-(d : ℝ) / 2 - 1)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have ht2 : (C_cc * C_lin * L_chi ^ 3) *
      ((z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) * (1 + Real.log (β / (1 - z))) ^ 3) ≤
      C_chi * ((z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) * (1 + Real.log (β / (1 - z))) ^ 3) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

/-! ### Main Target 07 Theorem (Exact Frozen Signature) -/

theorem t07_main_free_energy_bloch_dyson_and_susceptibility :
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : ThermodynamicLeeYangModel d C),
      (∀ β > 0,
        AnalyticOnNhd ℝ (M.pressure β) (Set.Ioi 0) ∧
        DifferentiableOn ℂ (fun z => (C.spin : ℂ) - z * M.gHol β z) (Metric.ball 0 1)) ∧
      (∃ β₁ : ℝ, M.β₀ ≤ β₁ ∧
        (∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d →
          ∃ C_fe C_mag : ℝ, 0 < C_fe ∧ 0 < C_mag ∧
            ∀ β ≥ β₁, ∀ h ≥ 0,
              let z := Real.exp (-β * h)
              |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
                C_fe * z ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
              |M.freeEnergy β h -
                (C.e₀ - C.spin * h -
                  C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                    C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
                C_fe * z * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
              |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
                C_mag * z ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') ∧
              |C.spin - M.magnetization β h -
                C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
                  C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
                C_mag * z * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
        (∃ C_u : ℝ, 0 < C_u ∧ ∀ β ≥ β₁,
          let g : ℝ → ℝ := fun b => b * M.pressure b 0
          |(-derivWithin g (Set.Ici β) β) - C.e₀ -
            ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
            C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
          |(-derivWithin g (Set.Iic β) β) - C.e₀ -
            ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
            C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)) ∧
        (∃ C_chi : ℝ, 0 < C_chi ∧ ∀ β ≥ β₁, ∀ h > 0,
          let z := Real.exp (-β * h)
          |M.susceptibility β h -
            C.kappa * β ^ (1 - (d : ℝ) / 2) *
              (polylog (((d : ℝ) - 2) / 2) z +
                C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
            C_chi * (z * β ^ (-(d : ℝ) / 2 - 1) +
              (z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
                (1 + Real.log (β / (1 - z))) ^ 3)) ∧
        (∀ a : ℝ, 0 < a → a < sigmaExp d → ∀ η > 0,
          ∃ β₂ : ℝ, β₁ ≤ β₂ ∧ ∀ β ≥ β₂, ∀ h > 0,
            let z := Real.exp (-β * h)
            β ^ (-a) ≤ 1 - z →
            |M.susceptibility β h -
              C.kappa * β ^ (1 - (d : ℝ) / 2) *
                (polylog (((d : ℝ) - 2) / 2) z +
                  C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
              η * z * β ^ (-(d : ℝ) / 2)))) ∧
    (∀ (S_twice : ℕ) (hS : 0 < S_twice)
      (M : ThermodynamicLeeYangModel 3 (nn3D S_twice hS)),
      let C := nn3D S_twice hS
      ∃ β₁ : ℝ, M.β₀ ≤ β₁ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp 3 →
        ∃ C_nn : ℝ, 0 < C_nn ∧ ∀ β ≥ β₁,
          |M.freeEnergy β 0 -
            (-3 * C.spin ^ 2 -
              zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ)) *
                β ^ (-(5 / 2 : ℝ)) -
              3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) *
                β ^ (-(7 / 2 : ℝ)))| ≤
            C_nn * β ^ (-(7 / 2 : ℝ) - σ')) := by
  have hmain : ∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : ThermodynamicLeeYangModel d C),
      (∀ β > 0,
        AnalyticOnNhd ℝ (M.pressure β) (Set.Ioi 0) ∧
        DifferentiableOn ℂ (fun z => (C.spin : ℂ) - z * M.gHol β z) (Metric.ball 0 1)) ∧
      (∃ β₁ : ℝ, M.β₀ ≤ β₁ ∧
        (∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d →
          ∃ C_fe C_mag : ℝ, 0 < C_fe ∧ 0 < C_mag ∧
            ∀ β ≥ β₁, ∀ h ≥ 0,
              let z := Real.exp (-β * h)
              |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
                C_fe * z ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
              |M.freeEnergy β h -
                (C.e₀ - C.spin * h -
                  C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                    C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
                C_fe * z * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
              |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
                C_mag * z ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') ∧
              |C.spin - M.magnetization β h -
                C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
                  C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
                C_mag * z * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
        (∃ C_u : ℝ, 0 < C_u ∧ ∀ β ≥ β₁,
          let g : ℝ → ℝ := fun b => b * M.pressure b 0
          |(-derivWithin g (Set.Ici β) β) - C.e₀ -
            ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
            C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
          |(-derivWithin g (Set.Iic β) β) - C.e₀ -
            ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
            C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)) ∧
        (∃ C_chi : ℝ, 0 < C_chi ∧ ∀ β ≥ β₁, ∀ h > 0,
          let z := Real.exp (-β * h)
          |M.susceptibility β h -
            C.kappa * β ^ (1 - (d : ℝ) / 2) *
              (polylog (((d : ℝ) - 2) / 2) z +
                C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
            C_chi * (z * β ^ (-(d : ℝ) / 2 - 1) +
              (z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
                (1 + Real.log (β / (1 - z))) ^ 3)) ∧
        (∀ a : ℝ, 0 < a → a < sigmaExp d → ∀ η > 0,
          ∃ β₂ : ℝ, β₁ ≤ β₂ ∧ ∀ β ≥ β₂, ∀ h > 0,
            let z := Real.exp (-β * h)
            β ^ (-a) ≤ 1 - z →
            |M.susceptibility β h -
              C.kappa * β ^ (1 - (d : ℝ) / 2) *
                (polylog (((d : ℝ) - 2) / 2) z +
                  C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
              η * z * β ^ (-(d : ℝ) / 2))) := by
    intro d C M
    refine ⟨t07_clause1_analyticity M, ?_⟩
    rcases t07_core_residual_bounds M with ⟨β₁_c, C_lin, C_cc, hβ₁_c, hC_lin, hC_cc, hcore⟩
    rcases (t05_thermodynamic_integration_and_internal_energy.2.2 d C M).2 with
      ⟨C_u, β₁_u, hC_u_pos, hβ₁_u, hu_bd⟩
    let β₁ : ℝ := max β₁_c β₁_u
    have hβ₁_ge : M.β₀ ≤ β₁ := le_trans hβ₁_c (le_max_left _ _)
    have hcore' : ∀ β ≥ β₁,
        let ε_β := C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)
        0 < ε_β ∧ ε_β ≤ 1 ∧
        |C.spin - M.magnetization β 0 - C.idealMagnonDensity β 0| ≤ ε_β ∧
        ∀ h > 0,
          let z := Real.exp (-β * h)
          let ℱ : ℂ → ℂ := fun w => M.gHol β w - C.shiftedSpinWaveSeries β w
          let ℰ : ℂ → ℂ := fun w => w * ℱ w
          (ℰ (z : ℂ)).re = C.spin - M.magnetization β h - C.idealMagnonDensity β h ∧
          ‖ℰ (z : ℂ)‖ ≤ C_cc * z ^ 2 * ε_β * (1 + Real.log (1 / ε_β)) ^ 3 ∧
          ‖deriv ℰ (z : ℂ)‖ ≤
            C_cc * (z * ε_β / (1 - z)) * (1 + Real.log (1 / (ε_β * (1 - z)))) ^ 3 :=
      fun β hβ => hcore β (le_trans (le_max_left _ _) hβ)
    rcases t07_clause4_susceptibility M β₁ C_lin C_cc hβ₁_ge hC_lin hC_cc hcore' with
      ⟨C_chi, hC_chi_pos, hchi⟩
    refine ⟨β₁, hβ₁_ge,
      fun σ' hσ'_pos hσ'_lt => t07_clause2_freeEnergy_and_mag M β₁ C_lin C_cc hβ₁_ge hC_lin hC_cc
        hcore' σ' hσ'_pos hσ'_lt,
      ⟨C_u, hC_u_pos, fun β hβ => hu_bd β (le_trans (le_max_right _ _) hβ)⟩,
      ⟨C_chi, hC_chi_pos, hchi⟩,
      ?_⟩
    -- Clause 5: Uniform susceptibility corollary when 1 - z ≥ β^(-a)
    intro a ha_pos ha_lt η hη_pos
    let δ : ℝ := (sigmaExp d - a) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr ha_lt)
    rcases one_add_log_cube_mul_rpow_neg_le hδ_pos with ⟨K_l, hK_l_pos, hK_l⟩
    let M_a : ℝ := C_chi * (1 + a) ^ 3 * K_l
    have hM_a_pos : 0 < M_a := by dsimp [M_a]; positivity
    let β₂ : ℝ := max β₁ (max (2 * C_chi / η) ((max 1 (2 * M_a / η)) ^ (δ⁻¹)))
    refine ⟨β₂, le_max_left _ _, fun β hβ h hh_pos h1z => ?_⟩
    have hβ_ge1_b : β₁ ≤ β := le_trans (le_max_left _ _) hβ
    have hβ_ge2 : 2 ≤ β := le_trans M.hβ₀_pos (le_trans hβ₁_ge hβ_ge1_b)
    have hβ_pos : 0 < β := by linarith
    have hbase := hchi β hβ_ge1_b h hh_pos
    set z : ℝ := Real.exp (-β * h)
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1z_pos : 0 < 1 - z := by linarith
    -- Term 1: C_chi * (z * β^(-d/2 - 1)) ≤ (η / 2) * z * β^(-d/2)
    have ht1 : C_chi * (z * β ^ (-(d : ℝ) / 2 - 1)) ≤ (η / 2) * z * β ^ (-(d : ℝ) / 2) := by
      have hβ_big : 2 * C_chi / η ≤ β :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
      have h1 : C_chi * β ^ (-1 : ℝ) ≤ η / 2 := by
        rw [Real.rpow_neg_one, mul_inv_le_iff₀ hβ_pos]
        have h2 := (div_le_iff₀ hη_pos).mp hβ_big
        linarith
      have hpow : β ^ (-(d : ℝ) / 2 - 1) = β ^ (-1 : ℝ) * β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hβ_pos]; congr 1; ring
      rw [hpow]
      calc C_chi * (z * (β ^ (-1 : ℝ) * β ^ (-(d : ℝ) / 2)))
          = (C_chi * β ^ (-1 : ℝ)) * (z * β ^ (-(d : ℝ) / 2)) := by ring
        _ ≤ (η / 2) * (z * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (η / 2) * z * β ^ (-(d : ℝ) / 2) := by ring
    -- Term 2: C_chi * ((z^2 * β^(-d/2 - σ) / (1 - z)) * (1 + log(β / (1 - z)))^3) ≤ (η / 2) * z * β^(-d/2)
    have ht2 : C_chi * ((z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
        (1 + Real.log (β / (1 - z))) ^ 3) ≤ (η / 2) * z * β ^ (-(d : ℝ) / 2) := by
      have hinv1z : (1 - z)⁻¹ ≤ β ^ a := by
        have h := inv_anti₀ (Real.rpow_pos_of_pos hβ_pos (-a)) h1z
        rwa [← Real.rpow_neg hβ_pos.le, neg_neg] at h
      have hlog_le : 1 + Real.log (β / (1 - z)) ≤ (1 + a) * (1 + Real.log β) := by
        have hdiv : β / (1 - z) ≤ β ^ (1 + a) := by
          rw [div_eq_mul_inv, Real.rpow_add hβ_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left hinv1z hβ_pos.le
        have hl : Real.log (β / (1 - z)) ≤ (1 + a) * Real.log β := by
          calc Real.log (β / (1 - z))
              ≤ Real.log (β ^ (1 + a)) := Real.log_le_log (by positivity) hdiv
            _ = (1 + a) * Real.log β := Real.log_rpow hβ_pos _
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ β)]
      have hlog_nn : 0 ≤ 1 + Real.log (β / (1 - z)) := by
        have : 0 ≤ Real.log (β / (1 - z)) := Real.log_nonneg ((one_le_div h1z_pos).mpr (by linarith))
        linarith
      have hβ_big2 : 2 * M_a / η ≤ β ^ δ := by
        have h1 : (max 1 (2 * M_a / η)) ^ (δ⁻¹) ≤ β :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
        have h2 : max 1 (2 * M_a / η) ≤ β ^ δ := by
          calc max 1 (2 * M_a / η) = ((max 1 (2 * M_a / η)) ^ (δ⁻¹)) ^ δ := by
                rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _)),
                  inv_mul_cancel₀ hδ_pos.ne', Real.rpow_one]
            _ ≤ β ^ δ := Real.rpow_le_rpow
                (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) h1 hδ_pos.le
        exact le_trans (le_max_right _ _) h2
      have hM_pow : M_a * β ^ (-δ) ≤ η / 2 := by
        rw [Real.rpow_neg hβ_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hβ_pos δ)]
        have h2 := (div_le_iff₀ hη_pos).mp hβ_big2
        linarith
      have hpow_split : β ^ (-(d : ℝ) / 2 - sigmaExp d) * β ^ a =
          β ^ (-(d : ℝ) / 2) * β ^ (-δ) * β ^ (-δ) := by
        rw [← Real.rpow_add hβ_pos, ← Real.rpow_add hβ_pos, ← Real.rpow_add hβ_pos]
        congr 1; dsimp [δ]; ring
      have hz_sq_le : z ^ 2 ≤ z := by nlinarith
      calc C_chi * ((z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
              (1 + Real.log (β / (1 - z))) ^ 3)
          ≤ C_chi * ((z * β ^ (-(d : ℝ) / 2 - sigmaExp d) * β ^ a) *
              ((1 + a) * (1 + Real.log β)) ^ 3) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_chi_pos.le
            refine mul_le_mul ?_ (pow_le_pow_left₀ hlog_nn hlog_le 3) (pow_nonneg hlog_nn 3) (by positivity)
            rw [div_eq_mul_inv]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hz_sq_le (Real.rpow_nonneg hβ_pos.le _))
              hinv1z (inv_nonneg.mpr h1z_pos.le) (by positivity)
        _ = (C_chi * (1 + a) ^ 3) * ((1 + Real.log β) ^ 3 * β ^ (-δ)) *
              β ^ (-δ) * (z * β ^ (-(d : ℝ) / 2)) := by
            rw [mul_pow, mul_assoc z, hpow_split]; ring
        _ ≤ (C_chi * (1 + a) ^ 3) * K_l * β ^ (-δ) * (z * β ^ (-(d : ℝ) / 2)) := by
            have h1 := hK_l β (by linarith)
            gcongr
        _ = (M_a * β ^ (-δ)) * (z * β ^ (-(d : ℝ) / 2)) := by dsimp [M_a]
        _ ≤ (η / 2) * (z * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_right hM_pow (by positivity)
        _ = (η / 2) * z * β ^ (-(d : ℝ) / 2) := by ring
    linarith
  refine ⟨hmain, ?_⟩
  -- Clause 6: 3D nearest-neighbor explicit constants at h = 0
  intro S_twice hS M
  let C := nn3D S_twice hS
  rcases (hmain 3 C M).2 with ⟨β₁, hβ₁_ge, hcl2, _, _, _⟩
  refine ⟨β₁, hβ₁_ge, fun σ' hσ'_pos hσ'_lt => ?_⟩
  rcases hcl2 σ' hσ'_pos hσ'_lt with ⟨C_fe, _, hC_fe_pos, _, hbd⟩
  refine ⟨C_fe, hC_fe_pos, fun β hβ => ?_⟩
  have h1 := (hbd β hβ 0 le_rfl).2.1
  have hnn := t01_dispersion_stiffness_and_3d_dyson_constants.2 S_twice hS
  simp only [mul_zero, Real.exp_zero, sub_zero, mul_one, polylog_one_eq_zetaReal] at h1
  have hval : C.e₀ - C.kappa * (zetaReal (((3 : ℝ) + 2) / 2) * β ^ (-((3 : ℝ) + 2) / 2) +
        C.quarticConst * zetaReal (((3 : ℝ) + 4) / 2) * β ^ (-((3 : ℝ) + 4) / 2)) =
      -3 * C.spin ^ 2 -
        zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ)) * β ^ (-(5 / 2 : ℝ)) -
        3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) *
          β ^ (-(7 / 2 : ℝ)) := by
    have he0 : C.e₀ = -3 * C.spin ^ 2 := hnn.1
    have hkap : C.kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))⁻¹ := hnn.2.2.2.1
    have hkq : C.kappa * C.quarticConst =
        3 / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) := hnn.2.2.2.2.2
    have h52 : (((3 : ℝ) + 2) / 2) = (5 / 2 : ℝ) := by norm_num
    have h72 : (((3 : ℝ) + 4) / 2) = (7 / 2 : ℝ) := by norm_num
    have hn52 : (-((3 : ℝ) + 2) / 2) = -(5 / 2 : ℝ) := by norm_num
    have hn72 : (-((3 : ℝ) + 4) / 2) = -(7 / 2 : ℝ) := by norm_num
    rw [he0, h52, h72, hn52, hn72]
    calc -3 * C.spin ^ 2 - C.kappa * (zetaReal (5 / 2) * β ^ (-(5 / 2 : ℝ)) +
            C.quarticConst * zetaReal (7 / 2) * β ^ (-(7 / 2 : ℝ)))
        = -3 * C.spin ^ 2 - C.kappa * zetaReal (5 / 2) * β ^ (-(5 / 2 : ℝ)) -
            (C.kappa * C.quarticConst) * zetaReal (7 / 2) * β ^ (-(7 / 2 : ℝ)) := by ring
      _ = -3 * C.spin ^ 2 -
            (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))⁻¹ * zetaReal (5 / 2) *
              β ^ (-(5 / 2 : ℝ)) -
            (3 / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ))) * zetaReal (7 / 2) *
              β ^ (-(7 / 2 : ℝ)) := by rw [hkq, hkap]
      _ = -3 * C.spin ^ 2 -
            zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ)) *
              β ^ (-(5 / 2 : ℝ)) -
            3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) *
              β ^ (-(7 / 2 : ℝ)) := by ring
  have h1' : |M.freeEnergy β 0 -
      (C.e₀ - C.kappa * (zetaReal (((3 : ℝ) + 2) / 2) * β ^ (-((3 : ℝ) + 2) / 2) +
        C.quarticConst * zetaReal (((3 : ℝ) + 4) / 2) * β ^ (-((3 : ℝ) + 4) / 2)))| ≤
      C_fe * β ^ (-((3 : ℝ) + 4) / 2 - σ') := by
    simpa [Nat.cast_ofNat] using h1
  have hn72 : (-((3 : ℝ) + 4) / 2 - σ') = -(7 / 2 : ℝ) - σ' := by norm_num
  rwa [hval, hn72] at h1'

end HeisenbergFerromagnet
