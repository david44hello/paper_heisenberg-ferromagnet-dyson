-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Convergence on the unit disc from convergence on a radius

Holomorphic functions on the unit disc whose Taylor coefficients at `0` are bounded by one constant
and which converge at every point of `(0, 1)` converge locally uniformly to a holomorphic function.
The coefficients converge one after the other, so no compactness theorem is needed.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace HeisenbergDyson.Disc

/-- The power series with the coefficients `c`. -/
def series (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n * z ^ n

variable {K : ℝ}

lemma summable_series {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => c n * z ^ n := by
  apply Summable.of_norm_bounded (g := fun n => K * ‖z‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left K)
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

lemma series_shift {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    series c z = c 0 + z * series (fun n => c (n + 1)) z := by
  unfold series
  rw [(summable_series hc hz).tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  ring

lemma norm_series_le {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖series c z‖ ≤ K * (1 - ‖z‖)⁻¹ := by
  have hg := summable_geometric_of_lt_one (norm_nonneg z) hz
  have h := tsum_of_norm_bounded (f := fun n => c n * z ^ n)
    ((hg.mul_left K).hasSum) (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
  rwa [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz] at h

/-- The first coefficient converges. -/
lemma head_converges {c : ℕ → ℕ → ℂ} (hc : ∀ N n, ‖c N n‖ ≤ K)
    (hlim : ∀ x : ℝ, 0 < x → x < 1 → ∃ l : ℂ, Tendsto (fun N => series (c N) x) atTop (𝓝 l)) :
    ∃ l : ℂ, Tendsto (fun N => c N 0) atTop (𝓝 l) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc 0 0)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 2 ∧ x * (2 * K) ≤ ε / 4 := by
    refine ⟨min (1 / 2) (ε / (4 * (2 * K + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (ε / (4 * (2 * K + 1))) * (2 * K) ≤ ε / (4 * (2 * K + 1)) * (2 * K) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hxlt : ‖(x : ℂ)‖ < 1 := by rw [hxn]; linarith
  have htail (N : ℕ) : ‖series (c N) x - c N 0‖ ≤ ε / 4 := by
    rw [series_shift (hc N) hxlt, add_sub_cancel_left, norm_mul, hxn]
    have h1 := norm_series_le (fun n => hc N (n + 1)) hxlt
    rw [hxn] at h1
    have h2 : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc x * ‖series (fun n => c N (n + 1)) x‖ ≤ x * (K * (1 - x)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 hx0.le
      _ ≤ x * (K * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK) hx0.le
      _ = x * (2 * K) := by ring
      _ ≤ _ := hx
  obtain ⟨l, hl⟩ := hlim x hx0 (by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.mp hl.cauchySeq (ε / 4) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [dist_eq_norm] at h1 ⊢
  have e : c N 0 - c N₀ 0 = -(series (c N) x - c N 0) +
      (series (c N) x - series (c N₀) x) + (series (c N₀) x - c N₀ 0) := by ring
  rw [e]
  calc _ ≤ ‖-(series (c N) x - c N 0) + (series (c N) x - series (c N₀) x)‖ +
        ‖series (c N₀) x - c N₀ 0‖ := norm_add_le _ _
    _ ≤ ‖-(series (c N) x - c N 0)‖ + ‖series (c N) x - series (c N₀) x‖ +
        ‖series (c N₀) x - c N₀ 0‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by rw [norm_neg]; linarith [htail N, htail N₀]

/-- All coefficients converge. -/
lemma coefficients_converge {c : ℕ → ℕ → ℂ} (hc : ∀ N n, ‖c N n‖ ≤ K)
    (hlim : ∀ x : ℝ, 0 < x → x < 1 → ∃ l : ℂ, Tendsto (fun N => series (c N) x) atTop (𝓝 l))
    (n : ℕ) : ∃ l : ℂ, Tendsto (fun N => c N n) atTop (𝓝 l) := by
  induction n generalizing c with
  | zero => exact head_converges hc hlim
  | succ n ih =>
    refine ih (c := fun N n => c N (n + 1)) (fun N n => hc N (n + 1)) ?_
    intro x hx0 hx1
    obtain ⟨l₀, hl₀⟩ := head_converges hc hlim
    obtain ⟨l, hl⟩ := hlim x hx0 hx1
    have hxlt : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
    have hx : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    refine ⟨(x : ℂ)⁻¹ * (l - l₀), ((hl.sub hl₀).const_mul (x : ℂ)⁻¹).congr fun N => ?_⟩
    rw [series_shift (hc N) hxlt, add_sub_cancel_left, inv_mul_cancel_left₀ hx]

/-- **Convergence on the disc.** -/
theorem converges_on_disc {c : ℕ → ℕ → ℂ} (hc : ∀ N n, ‖c N n‖ ≤ K)
    (hlim : ∀ x : ℝ, 0 < x → x < 1 → ∃ l : ℂ, Tendsto (fun N => series (c N) x) atTop (𝓝 l)) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ K) ∧
      ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun N => series (c N) z) atTop (𝓝 (series a z)) := by
  choose a ha using coefficients_converge hc hlim
  refine ⟨a, fun n => le_of_tendsto (ha n).norm (Eventually.of_forall fun N => hc N n), ?_⟩
  intro z hz
  unfold series
  apply tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left K)
  · intro n
    exact (ha n).mul_const _
  · apply Eventually.of_forall
    intro N n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc N n) (by positivity)

/-- A series with bounded coefficients is holomorphic on the unit disc. -/
theorem series_differentiableOn {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ K) :
    DifferentiableOn ℂ (series a) (Metric.ball 0 1) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (ha 0)
  have hloc : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (series a) z := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨r, hzr, hr1⟩ := exists_between hz
    have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
    have h := Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => a n * z ^ n)
      (u := fun n => K * r ^ n) ((summable_geometric_of_lt_one hr0 hr1).mul_left K)
      (fun n => ((differentiable_id.pow n).const_mul (a n)).differentiableOn)
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := r)) (fun n w hw => by
        rw [mem_ball_zero_iff] at hw
        rw [norm_mul, norm_pow]
        exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (by positivity) hK)
    exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr))
  exact fun z hz => (hloc z hz).differentiableWithinAt

/-- Convergence on a smaller disc. -/
lemma limit_on_ball {f : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hf : ∀ N, DifferentiableOn ℂ (f N) (Metric.ball 0 1)) (h0 : ∀ N, f N 0 = 0)
    (hre : ∀ N, ∀ z ∈ Metric.ball (0 : ℂ) 1, (f N z).re ≤ M)
    (hlim : ∀ x : ℝ, 0 < x → x < 1 → ∃ l : ℂ, Tendsto (fun N => f N x) atTop (𝓝 l))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, Tendsto (fun N => f N z) atTop (𝓝 (g z)) := by
  let c : ℕ → ℕ → ℂ := fun N n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f N) 0 * (R : ℂ) ^ n
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hc : ∀ N n, ‖c N n‖ ≤ 2 * M * R / (1 - R) := by
    intro N n
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f N z‖ ≤ 2 * M * R / (1 - R) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have h := Complex.borelCaratheodory_zero hM (hf N) (fun w hw => hre N w hw) one_pos
        (mem_ball_zero_iff.mpr (by rw [hz]; exact hR1)) (h0 N)
      rwa [hz] at h
    have hcont : DiffContOnCl ℂ (f N) (Metric.ball 0 R) :=
      ((hf N).mono (Metric.closedBall_subset_ball hR1)).diffContOnCl_ball subset_rfl
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR0 hcont hsphere
    have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    calc ‖c N n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n (f N) 0‖ * R ^ n := by
          simp only [c, norm_mul, norm_inv, norm_pow, hRn, Complex.norm_natCast]
      _ ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (2 * M * R / (1 - R)) / R ^ n) * R ^ n := by
          gcongr
      _ = _ := by
          have : R ^ n ≠ 0 := by positivity
          field_simp
  have hseries : ∀ N, ∀ w : ℂ, ‖w‖ < 1 → series (c N) w = f N (R * w) := by
    intro N w hw
    have hmem : (R : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hRn]
      nlinarith [norm_nonneg w]
    have h := (Complex.hasSum_taylorSeries_on_ball (hf N) hmem).tsum_eq
    rw [← h]
    unfold series
    apply tsum_congr
    intro n
    simp only [c, smul_eq_mul, sub_zero, mul_pow]
    ring
  obtain ⟨a, ha, hconv⟩ := converges_on_disc hc (by
    intro x hx0 hx1
    obtain ⟨l, hl⟩ := hlim (R * x) (by positivity) (by nlinarith)
    refine ⟨l, hl.congr fun N => ?_⟩
    have hxlt : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
    rw [hseries N x hxlt]
    push_cast
    rfl)
  have hscale : ∀ z ∈ Metric.ball (0 : ℂ) R, (R : ℂ)⁻¹ * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, hRn, inv_mul_lt_one₀ hR0]
    exact hz
  refine ⟨fun z => series a ((R : ℂ)⁻¹ * z), ?_, ?_⟩
  · exact (series_differentiableOn ha).comp
      ((differentiable_id.const_mul (R : ℂ)⁻¹).differentiableOn) hscale
  · intro z hz
    have hw := mem_ball_zero_iff.mp (hscale z hz)
    refine (hconv _ hw).congr fun N => ?_
    rw [hseries N _ hw, mul_inv_cancel_left₀ hRne]

/-- **Convergence of holomorphic functions on the unit disc** with `f N 0 = 0`, real parts bounded
by one constant, and convergence on the radius `(0, 1)`. -/
theorem holomorphic_limit {f : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hf : ∀ N, DifferentiableOn ℂ (f N) (Metric.ball 0 1)) (h0 : ∀ N, f N 0 = 0)
    (hre : ∀ N, ∀ z ∈ Metric.ball (0 : ℂ) 1, (f N z).re ≤ M)
    (hlim : ∀ x : ℝ, 0 < x → x < 1 → ∃ l : ℂ, Tendsto (fun N => f N x) atTop (𝓝 l)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Tendsto (fun N => f N z) atTop (𝓝 (g z)) := by
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧ R < 1 ∧ z ∈ Metric.ball (0 : ℂ) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨R, h1, h2⟩ := exists_between hz
    exact ⟨R, (norm_nonneg z).trans_lt h1, h2, mem_ball_zero_iff.mpr h1⟩
  refine ⟨fun z => limUnder atTop fun N => f N z, ?_, ?_⟩
  · intro z hz
    obtain ⟨R, hR0, hR1, hzR⟩ := hball z hz
    obtain ⟨g, hg, hconv⟩ := limit_on_ball hM hf h0 hre hlim hR0 hR1
    have h1 : DifferentiableAt ℂ g z :=
      (hg z hzR).differentiableAt (Metric.isOpen_ball.mem_nhds hzR)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
    exact (hconv w hw).limUnder_eq
  · intro z hz
    obtain ⟨R, hR0, hR1, hzR⟩ := hball z hz
    obtain ⟨g, _, hconv⟩ := limit_on_ball hM hf h0 hre hlim hR0 hR1
    exact tendsto_nhds_limUnder ⟨g z, hconv z hzR⟩

end HeisenbergDyson.Disc
