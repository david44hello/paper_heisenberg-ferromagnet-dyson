-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalModelLaw

@[expose] public section

/-!
# Limit laws of the total spin and of its third component

The bounds (9.33) and (9.34) force the total spin per volume to the radius `m`. The means over the
equally spaced levels are Riemann sums, so the third component becomes uniform on `[-m, m]`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open MeasureTheory Set Filter

namespace HeisenbergDyson.Spherical

/-! ### Riemann sums -/

/-- **The mean over the levels of one total spin** differs from the mean over the interval by at most
the Lipschitz constant divided by the volume. -/
lemma riemann_level {f : ℝ → ℝ} (hf : Continuous f) {S K V : ℝ} (hV : 0 < V) (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ S → |y| ≤ S → |f x - f y| ≤ K * |x - y|) (j : ℕ) (hj : (j : ℝ) / 2 / V ≤ S) :
    |((j : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (j + 1), f (((i : ℝ) - (j : ℝ) / 2) / V) -
      1 / 2 * ∫ y in (-1 : ℝ)..1, f ((j : ℝ) / 2 / V * y)| ≤ K / V := by
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun i => -1 + 2 * i / ((j : ℝ) + 1)
  have hstep (i : ℕ) : a (i + 1) - a i = 2 / ((j : ℝ) + 1) := by
    simp only [a]; push_cast; ring
  have hmono (i : ℕ) : a i ≤ a (i + 1) := by
    have h1 := hstep i
    have h2 : 0 < 2 / ((j : ℝ) + 1) := by positivity
    linarith
  have hg : Continuous fun y => f ((j : ℝ) / 2 / V * y) := by fun_prop
  have h1 : ∑ i ∈ Finset.range (j + 1), ∫ y in a i..a (i + 1), f ((j : ℝ) / 2 / V * y) =
      ∫ y in (-1 : ℝ)..1, f ((j : ℝ) / 2 / V * y) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hg.intervalIntegrable _ _]
    congr 1
    · simp [a]
    · simp only [a]; push_cast; field_simp; ring
  have h2 : ∀ i ∈ Finset.range (j + 1),
      |∫ y in a i..a (i + 1), (f (((i : ℝ) - (j : ℝ) / 2) / V) - f ((j : ℝ) / 2 / V * y))| ≤
        K / V * (2 / ((j : ℝ) + 1)) := by
    intro i hi
    have hij : ((i : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [← hstep i, ← abs_of_nonneg (sub_nonneg.2 (hmono i)), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le (hmono i)] at hy
    have hy1 : -1 + 2 * i / ((j : ℝ) + 1) < y := hy.1
    have hy2 : y ≤ -1 + 2 * ((i : ℝ) + 1) / ((j : ℝ) + 1) := by
      have := hy.2
      simp only [a] at this
      push_cast at this
      exact this
    have h3 : 2 * (i : ℝ) < (y + 1) * (j + 1) := by
      rw [← div_lt_iff₀ hj0]; linarith
    have h4 : (y + 1) * (j + 1) ≤ 2 * ((i : ℝ) + 1) := by
      rw [← le_div_iff₀ hj0]; linarith
    have hy3 : -1 ≤ y := by
      by_contra hc
      nlinarith [not_le.1 hc]
    have hy4 : y ≤ 1 := by
      by_contra hc
      nlinarith [not_le.1 hc]
    have h5 : |((i : ℝ) - (j : ℝ) / 2) - (j : ℝ) / 2 * y| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have h6 : ((i : ℝ) - (j : ℝ) / 2) / V - (j : ℝ) / 2 / V * y =
        (((i : ℝ) - (j : ℝ) / 2) - (j : ℝ) / 2 * y) / V := by ring
    have h7 : |((i : ℝ) - (j : ℝ) / 2) / V| ≤ S := by
      refine le_trans ?_ hj
      rw [abs_div, abs_of_pos hV]
      gcongr
      rw [abs_le]
      constructor <;> linarith
    have h8 : |(j : ℝ) / 2 / V * y| ≤ S := by
      refine le_trans ?_ hj
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨hy3, hy4⟩)
    rw [Real.norm_eq_abs]
    refine (hK _ _ h7 h8).trans ?_
    rw [h6, abs_div, abs_of_pos hV, div_eq_mul_inv K V]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) h5
  have h3 : ((j : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (j + 1), f (((i : ℝ) - (j : ℝ) / 2) / V) -
      1 / 2 * ∫ y in (-1 : ℝ)..1, f ((j : ℝ) / 2 / V * y) =
      1 / 2 * ∑ i ∈ Finset.range (j + 1),
        ∫ y in a i..a (i + 1), (f (((i : ℝ) - (j : ℝ) / 2) / V) - f ((j : ℝ) / 2 / V * y)) := by
    rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const, hstep, smul_eq_mul]
    ring
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc _ ≤ 1 / 2 * ∑ i ∈ Finset.range (j + 1), K / V * (2 / ((j : ℝ) + 1)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h2)
    _ = K / V := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

section Fixed
variable {N : ℕ} {W : ℕ → ℝ} {V S : ℝ}

lemma mean_component (h : SpinLaw N W) (hV : 0 < V) (hN : (N : ℝ) = 2 * S * V) {f : ℝ → ℝ}
    (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ S → |y| ≤ S → |f x - f y| ≤ K * |x - y|) :
    |∑ i : Level N, wt W i * f (comp V i) -
      ∑ i : Level N, wt W i * (1 / 2 * ∫ y in (-1 : ℝ)..1, f (rad V i * y))| ≤ K / V := by
  rw [level_mean_rad W V fun r => 1 / 2 * ∫ y in (-1 : ℝ)..1, f (r * y),
    level_mean W V fun _ y => f y, ← Finset.sum_sub_distrib]
  have h1 : ∀ j ∈ Finset.range (N + 1), |W j * (((j : ℝ) + 1)⁻¹ *
      ∑ i ∈ Finset.range (j + 1), f (((i : ℝ) - (j : ℝ) / 2) / V)) -
      W j * (1 / 2 * ∫ y in (-1 : ℝ)..1, f ((j : ℝ) / 2 / V * y))| ≤ W j * (K / V) := by
    intro j hj
    have h2 : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← mul_sub, abs_mul, abs_of_nonneg (h.nonneg j)]
    refine mul_le_mul_of_nonneg_left (riemann_level hf hV hK0 hK j ?_) (h.nonneg j)
    rw [div_le_iff₀ hV]
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [← Finset.sum_mul, h.total, one_mul]

lemma pow_lipschitz (hS : 0 ≤ S) (k : ℕ) (x y : ℝ) (hx : |x| ≤ S) (hy : |y| ≤ S) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * S ^ (k - 1) * |x - y| := by
  refine (abs_pow_sub_pow_le x y k).trans ?_
  have h1 : max |x| |y| ≤ S := max_le hx hy
  have h2 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  calc |x - y| * k * max |x| |y| ^ (k - 1) ≤ |x - y| * k * S ^ (k - 1) := by gcongr
    _ = _ := by ring

/-- The moments of the third component against those of the total spin. -/
lemma moment_component (h : SpinLaw N W) (hV : 0 < V) (hS : 0 ≤ S) (hN : (N : ℝ) = 2 * S * V)
    (k : ℕ) :
    |∑ i : Level N, wt W i * comp V i ^ k -
      (1 / 2 * ∫ y in (-1 : ℝ)..1, y ^ k) * ∑ i : Level N, wt W i * rad V i ^ k| ≤
      (k : ℝ) * S ^ (k - 1) / V := by
  have h1 := mean_component h hV hN (f := fun x => x ^ k) (by fun_prop)
    (K := (k : ℝ) * S ^ (k - 1)) (by positivity) (fun x y => pow_lipschitz hS k x y)
  convert h1 using 3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow, intervalIntegral.integral_const_mul]
  ring

end Fixed

/-! ### Concentration -/

/-- A sequence of laws of the total spin that satisfies the bounds (9.33) and (9.34). -/
structure Concentrates (S m : ℝ) (N : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (V : ℕ → ℝ) : Prop where
  law : ∀ n, SpinLaw (N n) (W n)
  V_pos : ∀ n, 0 < V n
  V_top : Tendsto V atTop atTop
  size : ∀ n, (N n : ℝ) = 2 * S * V n
  m_pos : 0 < m
  m_le : m ≤ S
  lower : ∀ r : ℝ, r < m ^ 2 →
    ∀ᶠ n in atTop, r ≤ ∑ i : Level (N n), wt (W n) i * rad (V n) i ^ 2
  upper : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => tiltUpper (N n) (W n) (V n) 0 (m + ε)) atTop (𝓝 0)

section Sequence
variable {S m : ℝ} {N : ℕ → ℕ} {W : ℕ → ℕ → ℝ} {V : ℕ → ℝ}

lemma radius_pointwise {r : ℝ} (hr : 0 ≤ r) (hrS : r ≤ S) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    m * |r - m| ≤ m ^ 2 - r ^ 2 + 2 * (2 * m * ε + ε ^ 2) + 2 * S ^ 2 * if m + ε < r then 1 else 0 := by
  have h1 : r ^ 2 ≤ S ^ 2 := by gcongr
  split_ifs with h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  · have h2 := not_lt.1 h
    rcases le_total r m with h3 | h3
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
    · rw [abs_of_nonneg (by linarith)]
      nlinarith

/-- **The total spin per volume tends to `m`** in mean. -/
theorem Concentrates.radius (h : Concentrates S m N W V) :
    Tendsto (fun n => ∑ i : Level (N n), wt (W n) i * |rad (V n) i - m|) atTop (𝓝 0) := by
  have hm := h.m_pos
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * (2 * m * ε + ε ^ 2) ≤ m * η / 4 := by
    refine ⟨min 1 (m * η / (8 * (2 * m + 1))), lt_min one_pos (by positivity), ?_⟩
    set ε := min 1 (m * η / (8 * (2 * m + 1)))
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ m * η / (8 * (2 * m + 1)) := min_le_right _ _
    have h3 : 0 < ε := lt_min one_pos (by positivity)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  have h1 := h.lower (m ^ 2 - m * η / 4) (by nlinarith [mul_pos hm hη])
  have h2 : ∀ᶠ n in atTop, 2 * S ^ 2 * tiltUpper (N n) (W n) (V n) 0 (m + ε) < m * η / 4 := by
    have h3 := (h.upper ε hε).const_mul (2 * S ^ 2)
    rw [mul_zero] at h3
    exact h3.eventually_lt_const (by positivity)
  filter_upwards [h1, h2] with n h1 h2
  have h3 : m * ∑ i : Level (N n), wt (W n) i * |rad (V n) i - m| ≤
      m ^ 2 - ∑ i : Level (N n), wt (W n) i * rad (V n) i ^ 2 + 2 * (2 * m * ε + ε ^ 2) +
        2 * S ^ 2 * tiltUpper (N n) (W n) (V n) 0 (m + ε) := by
    have h4 : ∀ i : Level (N n), m * (wt (W n) i * |rad (V n) i - m|) ≤
        wt (W n) i * (m ^ 2 + 2 * (2 * m * ε + ε ^ 2)) - wt (W n) i * rad (V n) i ^ 2 +
          2 * S ^ 2 * if m + ε < rad (V n) i then wt (W n) i else 0 := by
      intro i
      have h5 := mul_le_mul_of_nonneg_left (radius_pointwise (rad_nonneg (h.V_pos n) i)
        (rad_le (h.V_pos n) (h.size n) i) hm hε) (wt_nonneg (h.law n) i)
      split_ifs at h5 ⊢ <;> linarith
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, wt_total (h.law n),
      ← Finset.mul_sum, tiltUpper_zero (h.law n)]
    ring
  have h6 : 0 ≤ ∑ i : Level (N n), wt (W n) i * |rad (V n) i - m| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (wt_nonneg (h.law n) i) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h6]
  have h7 : m * ∑ i : Level (N n), wt (W n) i * |rad (V n) i - m| < m * η := by
    linarith [mul_pos hm hη]
  exact lt_of_mul_lt_mul_left h7 hm.le

/-- **The third component becomes uniform on `[-m, m]`**, tested on Lipschitz functions. -/
theorem Concentrates.component (h : Concentrates S m N W V) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x y, |f x - f y| ≤ K * |x - y|) :
    Tendsto (fun n => ∑ i : Level (N n), wt (W n) i * f (comp (V n) i)) atTop
      (𝓝 (1 / 2 * ∫ y in (-1 : ℝ)..1, f (m * y))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun n => K / V n + K * ∑ i : Level (N n), wt (W n) i * |rad (V n) i - m|)
      atTop (𝓝 0) := by
    have h2 := (h.V_top.const_div_atTop K).add (h.radius.const_mul K)
    simpa using h2
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h1
  have h3 := mean_component (h.law n) (h.V_pos n) (h.size n) hf hK0 fun x y _ _ => hK x y
  have h4 : |∑ i : Level (N n), wt (W n) i * (1 / 2 * ∫ y in (-1 : ℝ)..1, f (rad (V n) i * y)) -
      1 / 2 * ∫ y in (-1 : ℝ)..1, f (m * y)| ≤
      K * ∑ i : Level (N n), wt (W n) i * |rad (V n) i - m| := by
    have h5 : (1 / 2 * ∫ y in (-1 : ℝ)..1, f (m * y)) =
        ∑ i : Level (N n), wt (W n) i * (1 / 2 * ∫ y in (-1 : ℝ)..1, f (m * y)) := by
      rw [← Finset.sum_mul, wt_total (h.law n), one_mul]
    rw [h5, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h6 (r : ℝ) : Continuous fun y => f (r * y) := by fun_prop
    rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub ((h6 _).intervalIntegrable _ _)
      ((h6 _).intervalIntegrable _ _), abs_mul, abs_of_nonneg (wt_nonneg (h.law n) i), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h7 : |∫ y in (-1 : ℝ)..1, (f (rad (V n) i * y) - f (m * y))| ≤
        K * |rad (V n) i - m| * |(1 : ℝ) - -1| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le (by norm_num)] at hy
      rw [Real.norm_eq_abs]
      refine (hK _ _).trans ?_
      rw [← sub_mul, abs_mul, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨hy.1.le, hy.2⟩)
    have h8 : |(1 : ℝ) - -1| = 2 := by norm_num
    rw [h8] at h7
    have h9 := wt_nonneg (h.law n) i
    calc _ ≤ wt (W n) i * (1 / 2 * (K * |rad (V n) i - m| * 2)) := by gcongr
      _ = _ := by ring
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add h3 h4)

/-- The ramp from `0` at `c` to `1` at `c + δ`. -/
def ramp (c δ x : ℝ) : ℝ := min 1 (max 0 ((x - c) / δ))

lemma ramp_continuous (c δ : ℝ) : Continuous (ramp c δ) := by unfold ramp; fun_prop

lemma ramp_lipschitz (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |ramp c δ x - ramp c δ y| ≤ δ⁻¹ * |x - y| := by
  have h1 (u v : ℝ) : |min 1 (max 0 u) - min 1 (max 0 v)| ≤ |u - v| := by
    have h2 := abs_min_sub_min_le_max 1 (max 0 u) 1 (max 0 v)
    have h3 := abs_max_sub_max_le_max 0 u 0 v
    simp only [sub_self, abs_zero] at h2 h3
    rw [max_eq_right (abs_nonneg (max 0 u - max 0 v))] at h2
    rw [max_eq_right (abs_nonneg (u - v))] at h3
    exact h2.trans h3
  refine (h1 _ _).trans (le_of_eq ?_)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ]
  ring

lemma ramp_nonneg (c δ x : ℝ) : 0 ≤ ramp c δ x := le_min zero_le_one (le_max_left _ _)
lemma ramp_le_one (c δ x : ℝ) : ramp c δ x ≤ 1 := min_le_left _ _

lemma ramp_zero {c δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ c) : ramp c δ x = 0 := by
  have h1 : (x - c) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [ramp, max_eq_left h1, min_eq_right zero_le_one]

lemma ramp_one {c δ x : ℝ} (hδ : 0 < δ) (hx : c + δ ≤ x) : ramp c δ x = 1 := by
  have h1 : 1 ≤ (x - c) / δ := by rw [one_le_div hδ]; linarith
  rw [ramp, min_eq_left (h1.trans (le_max_right _ _))]

/-- The mean of a ramp under the uniform law of `[-m, m]`. -/
lemma ramp_mean (hm : 0 < m) {c δ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hcm : c + δ ≤ m) :
    (1 - (c + δ) / m) / 2 ≤ 1 / 2 * ∫ y in (-1 : ℝ)..1, ramp c δ (m * y) ∧
      1 / 2 * ∫ y in (-1 : ℝ)..1, ramp c δ (m * y) ≤ (1 - c / m) / 2 := by
  have hcont : Continuous fun y => ramp c δ (m * y) := (ramp_continuous c δ).comp (by fun_prop)
  have hint (a b : ℝ) : IntervalIntegrable (fun y => ramp c δ (m * y)) volume a b :=
    hcont.intervalIntegrable a b
  have h1 : 0 ≤ c / m := by positivity
  have h2 : (c + δ) / m ≤ 1 := (div_le_one hm).2 hcm
  have h3 : c / m ≤ (c + δ) / m := by gcongr; linarith
  constructor
  · have h4 : ∫ y in ((c + δ) / m)..1, ramp c δ (m * y) = 1 - (c + δ) / m := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro y hy
        rw [uIcc_of_le h2] at hy
        refine ramp_one hδ ?_
        rw [mul_comm]
        exact (div_le_iff₀ hm).1 hy.1
    have h5 : 0 ≤ ∫ y in (-1 : ℝ)..((c + δ) / m), ramp c δ (m * y) :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ => ramp_nonneg _ _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) ((c + δ) / m)) (hint _ 1), h4]
    linarith
  · have h4 : ∫ y in (-1 : ℝ)..(c / m), ramp c δ (m * y) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro y hy
        rw [uIcc_of_le (by linarith)] at hy
        refine ramp_zero hδ ?_
        rw [mul_comm]
        exact (le_div_iff₀ hm).1 hy.2
    have h5 : ∫ y in (c / m)..1, ramp c δ (m * y) ≤ ∫ _ in (c / m)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (h3.trans h2) (hint _ _) intervalIntegrable_const
        fun y _ => ramp_le_one _ _ _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h5
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) (c / m)) (hint _ 1), h4]
    linarith

/-- **The probability of a large third component**, (10.10). -/
theorem Concentrates.upper_level (h : Concentrates S m N W V) {ε : ℝ} (hε : 0 < ε) (hεm : ε < m) :
    Tendsto (fun n => ∑ i : Level (N n), if m - ε / 2 < comp (V n) i then wt (W n) i else 0) atTop
      (𝓝 (ε / (4 * m))) := by
  have hm := h.m_pos
  set a := m - ε / 2 with ha
  have h0 : (1 - a / m) / 2 = ε / (4 * m) := by rw [ha]; field_simp; ring
  rw [← h0, Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ a + δ ≤ m ∧ δ / m / 2 ≤ η / 2 := by
    refine ⟨min (min a (ε / 2)) (m * η), ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · linarith [(min_le_left (min a (ε / 2)) (m * η)).trans (min_le_right _ _)]
    · have h1 : min (min a (ε / 2)) (m * η) / m ≤ η := by
        rw [div_le_iff₀ hm, mul_comm η]; exact min_le_right _ _
      linarith
  have hlow := h.component (ramp_continuous a δ) (inv_nonneg.2 hδ.le) (ramp_lipschitz a hδ)
  have hupp := h.component (ramp_continuous (a - δ) δ) (inv_nonneg.2 hδ.le)
    (ramp_lipschitz (a - δ) hδ)
  have h1 := (ramp_mean hm hδ (by linarith : (0 : ℝ) ≤ a) hδ2).1
  have h2 := (ramp_mean hm hδ (by linarith : (0 : ℝ) ≤ a - δ) (by linarith)).2
  have h3 : (a + δ) / m = a / m + δ / m := add_div _ _ _
  have h4 : (a - δ) / m = a / m - δ / m := sub_div _ _ _
  rw [h3] at h1
  rw [h4] at h2
  have h5 := hlow.eventually_const_lt (show (1 - a / m) / 2 - η < _ by linarith)
  have h6 := hupp.eventually_lt_const (show _ < (1 - a / m) / 2 + η by linarith)
  filter_upwards [h5, h6] with n h5 h6
  rw [Real.dist_eq, abs_lt]
  have h7 : ∑ i : Level (N n), wt (W n) i * ramp a δ (comp (V n) i) ≤
      ∑ i : Level (N n), if a < comp (V n) i then wt (W n) i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h8 := wt_nonneg (h.law n) i
    split_ifs with h9
    · exact mul_le_of_le_one_right h8 (ramp_le_one _ _ _)
    · rw [ramp_zero hδ (not_lt.1 h9), mul_zero]
  have h8 : (∑ i : Level (N n), if a < comp (V n) i then wt (W n) i else 0) ≤
      ∑ i : Level (N n), wt (W n) i * ramp (a - δ) δ (comp (V n) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h9
    · rw [ramp_one hδ (by linarith), mul_one]
    · exact mul_nonneg (wt_nonneg (h.law n) i) (ramp_nonneg _ _ _)
  constructor <;> linarith

/-- **The exponential bound (9.34)** from the growth of the partition ratio. -/
theorem exists_tail (hS : 0 ≤ S) (hlaw : ∀ n, SpinLaw (N n) (W n)) (hV : ∀ n, 0 < V n)
    (hsize : ∀ n, (N n : ℝ) = 2 * S * V n) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hP : ∀ᶠ n in atTop, rphi (N n) (W n) (V n) (κ * V n) ≤ Real.exp (κ * V n * (m + ε / 4))) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ n, tiltUpper (N n) (W n) (V n) 0 (m + ε) ≤ A * Real.exp (-c * V n) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hP
  set B := ∑ n ∈ Finset.range n₀, V n with hB
  refine ⟨8 * S / (κ * ε) + 1 + Real.exp (κ * ε / 2 * B), κ * ε / 2, by positivity, by positivity,
    fun n => ?_⟩
  have hpos : 0 ≤ 8 * S / (κ * ε) := by positivity
  rcases lt_or_ge n n₀ with hn | hn
  · have h1 : V n ≤ B := Finset.single_le_sum (f := V) (fun i _ => (hV i).le) (Finset.mem_range.2 hn)
    refine (tiltUpper_le_one (hlaw n) _ _ _).trans ?_
    have h2 : 1 ≤ Real.exp (κ * ε / 2 * B) * Real.exp (-(κ * ε / 2) * V n) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_pos hκ hε]
    nlinarith [Real.exp_pos (-(κ * ε / 2) * V n)]
  · have h1 := upper_le_rphi (hlaw n) (V n) (mul_pos hκ (hV n)).le (m + ε)
    have h2 := hn₀ n hn
    set x := κ * ε / 4 * V n with hx
    have hx0 : 0 ≤ x := by have := (hV n).le; positivity
    have h3 : (N n : ℝ) + 1 ≤ (8 * S / (κ * ε) + 1) * Real.exp x := by
      have h4 : (N n : ℝ) = 8 * S / (κ * ε) * x := by
        rw [hsize, hx]; field_simp; ring
      have h5 := Real.add_one_le_exp x
      have h6 : 1 ≤ Real.exp x := Real.one_le_exp hx0
      rw [h4]
      nlinarith
    calc _ ≤ ((N n : ℝ) + 1) * Real.exp (-(κ * V n * (m + ε))) * Real.exp (κ * V n * (m + ε / 4)) :=
          h1.trans (by gcongr)
      _ ≤ (8 * S / (κ * ε) + 1) * Real.exp x * Real.exp (-(κ * V n * (m + ε))) *
          Real.exp (κ * V n * (m + ε / 4)) := by gcongr
      _ = (8 * S / (κ * ε) + 1) * Real.exp (-(κ * ε / 2) * V n) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          rw [hx]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (κ * ε / 2 * B)])
          (Real.exp_pos _).le

end Sequence

end HeisenbergDyson.Spherical
