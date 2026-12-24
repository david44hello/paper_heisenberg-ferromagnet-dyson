-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.HeatDecay
public import HeisenbergDyson.LatticeSums

@[expose] public section

/-!
# The free potential of the later periods

`later C β z s y = ∑_{n ≥ 1} z ^ n p_{nβ + s}(y)` is the smooth part of the damped free potential,
carried on by the time `s`. It solves the heat equation, and it, its differences and its second
differences are bounded by the weights `smoothG`, `smoothW` and one more power of the distance, all
with the factor `z`.
-/

noncomputable section
open scoped BigOperators Topology
open HeisenbergFerromagnet HeisenbergDyson.Sums

namespace HeisenbergDyson.Heat

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- `∑_{n ≥ 1} z ^ n p_{nβ + s}(y)`. -/
def later (β z s : ℝ) (y : Fin d → ℤ) : ℝ :=
  ∑' n : ℕ, z ^ (n + 1) * siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) y

include C in
/-- A bound for one time gives a bound for the series. -/
lemma series_bound (j : ℕ) (hj : j ≤ 2) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℝ) (y : Fin d → ℤ),
      (∀ t : ℝ, 0 ≤ t → |f t| ≤ K₀ * (1 + t) ^ (-((d : ℝ) + j) / 2) * decay t y) →
      ∀ β z s : ℝ, 1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ s → s ≤ β →
        Summable (fun n : ℕ => z ^ (n + 1) * f (((n + 1 : ℕ) : ℝ) * β + s)) ∧
        |∑' n : ℕ, z ^ (n + 1) * f (((n + 1 : ℕ) : ℝ) * β + s)| ≤
          K * z * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ) - j)) := by
  obtain ⟨K₁, hK₁, h⟩ := period_series C.hd j hj
  refine ⟨K₀ * K₁, by positivity, fun f y hf β z s hβ hz hz1 hs hsβ => ?_⟩
  obtain ⟨hsum, hle⟩ := h β s ‖y‖ hβ hs hsβ (norm_nonneg y)
  set u : ℕ → ℝ := fun n => (1 + (((n + 1 : ℕ) : ℝ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
    Real.exp (-(‖y‖ / Real.sqrt (1 + (((n + 1 : ℕ) : ℝ) * β + s)))) with hu
  have hterm : ∀ n, ‖z ^ (n + 1) * f (((n + 1 : ℕ) : ℝ) * β + s)‖ ≤ K₀ * z * u n := by
    intro n
    have ht : 0 ≤ ((n + 1 : ℕ) : ℝ) * β + s := by positivity
    have h1 := hf _ ht
    have h2 : z ^ (n + 1) ≤ z := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hz (pow_le_one₀ hz hz1)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz _)]
    calc z ^ (n + 1) * |f (((n + 1 : ℕ) : ℝ) * β + s)| ≤ z * (K₀ *
          (1 + (((n + 1 : ℕ) : ℝ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
            decay (((n + 1 : ℕ) : ℝ) * β + s) y) :=
          mul_le_mul h2 h1 (abs_nonneg _) hz
      _ = K₀ * z * u n := by rw [hu, decay]; ring
  have hsum' : Summable fun n => K₀ * z * u n := hsum.mul_left _
  refine ⟨Summable.of_norm_bounded hsum' hterm, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hsum'.hasSum hterm).trans ?_
  rw [tsum_mul_left]
  calc K₀ * z * ∑' n, u n ≤ K₀ * z * (K₁ * β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ) - j)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

theorem later_summable {β z s : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 ≤ s)
    (hsβ : s ≤ β) (y : Fin d → ℤ) :
    Summable fun n : ℕ => z ^ (n + 1) * siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) y := by
  obtain ⟨K₀, hK₀, h0⟩ := siteKernel_le C
  obtain ⟨K, _, h⟩ := series_bound C 0 (by norm_num) hK₀
  exact (h (fun t => siteKernel C t y) y (fun t ht => by simpa using h0 t y ht) β z s hβ hz hz1 hs
    hsβ).1

theorem later_nonneg {β z s : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hs : 0 ≤ s) (y : Fin d → ℤ) :
    0 ≤ later C β z s y :=
  tsum_nonneg fun n => mul_nonneg (pow_nonneg hz _) (siteKernel_nonneg C (by positivity) y)

theorem later_le : ∃ K : ℝ, 0 < K ∧ ∀ (β z s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 →
    0 ≤ s → s ≤ β → later C β z s y ≤ K * z * smoothG β y := by
  obtain ⟨K₀, hK₀, h0⟩ := siteKernel_le C
  obtain ⟨K, hK, h⟩ := series_bound C 0 (by norm_num) hK₀
  refine ⟨K, hK, fun β z s y hβ hz hz1 hs hsβ => ?_⟩
  have h1 := (h (fun t => siteKernel C t y) y (fun t ht => by simpa using h0 t y ht) β z s hβ hz
    hz1 hs hsβ).2
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  simp [smoothG]

theorem later_step : ∃ K : ℝ, 0 < K ∧ ∀ (β z s : ℝ) (y v : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 →
    0 ≤ s → s ≤ β → v ∈ C.support →
      |later C β z s (y + v) - later C β z s y| ≤ K * z * smoothW β y := by
  obtain ⟨K₀, hK₀, h0⟩ := siteKernel_step C
  obtain ⟨K, hK, h⟩ := series_bound C 1 (by norm_num) hK₀
  refine ⟨K, hK, fun β z s y v hβ hz hz1 hs hsβ hv => ?_⟩
  have h1 := (h (fun t => siteKernel C t (y + v) - siteKernel C t y) y
    (fun t ht => by simpa using h0 t y v ht hv) β z s hβ hz hz1 hs hsβ).2
  have h2 : later C β z s (y + v) - later C β z s y = ∑' n : ℕ, z ^ (n + 1) *
      (siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) (y + v) -
        siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) y) := by
    rw [later, later, ← (later_summable C hβ hz hz1 hs hsβ (y + v)).tsum_sub
      (later_summable C hβ hz hz1 hs hsβ y)]
    simp only [mul_sub]
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  rw [smoothW, show (2 : ℝ) - d - ((1 : ℕ) : ℝ) = 1 - d by push_cast; ring]

theorem later_second : ∃ K : ℝ, 0 < K ∧ ∀ (β z s : ℝ) (y v : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 →
    0 ≤ s → s ≤ β → v ∈ C.support →
      |later C β z s (y + v) + later C β z s (y - v) - 2 * later C β z s y| ≤
        K * z * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))) := by
  obtain ⟨K₀, hK₀, h0⟩ := siteKernel_second C
  obtain ⟨K, hK, h⟩ := series_bound C 2 le_rfl hK₀
  refine ⟨K, hK, fun β z s y v hβ hz hz1 hs hsβ hv => ?_⟩
  have h1 := (h (fun t => siteKernel C t (y + v) + siteKernel C t (y - v) - 2 * siteKernel C t y) y
    (fun t ht => by simpa using h0 t y v ht hv) β z s hβ hz hz1 hs hsβ).2
  have e1 := later_summable C hβ hz hz1 hs hsβ (y + v)
  have e2 := later_summable C hβ hz hz1 hs hsβ (y - v)
  have e3 := later_summable C hβ hz hz1 hs hsβ y
  have h2 : later C β z s (y + v) + later C β z s (y - v) - 2 * later C β z s y =
      ∑' n : ℕ, z ^ (n + 1) * (siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) (y + v) +
        siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) (y - v) -
          2 * siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) y) := by
    rw [later, later, later, ← tsum_mul_left, ← e1.tsum_add e2,
      ← (e1.add e2).tsum_sub (e3.mul_left 2)]
    apply tsum_congr
    intro n
    ring
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  rw [show (2 : ℝ) - d - ((2 : ℕ) : ℝ) = -d by push_cast; ring]

/-- The heat equation for the later periods. -/
theorem later_hasDerivAt {β z s : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s)
    (hsβ : s < β) (y : Fin d → ℤ) :
    HasDerivAt (fun u => later C β z u y)
      (C.spin * ∑ v ∈ C.support, C.J v * (later C β z s (y + v) - later C β z s y)) s := by
  obtain ⟨K₀, hK₀, h0⟩ := siteKernel_le C
  obtain ⟨K₁, _, h1⟩ := period_series C.hd 0 (by norm_num)
  -- the derivative of one term is bounded by a summable sequence, uniformly in the time
  set M : ℝ := C.spin * ∑ v ∈ C.support, C.J v * 2 with hM
  have hspin : 0 ≤ C.spin := by unfold FiniteRangeCoupling.spin; positivity
  have hker (t : ℝ) (ht : 0 ≤ t) (x : Fin d → ℤ) :
      |siteKernel C t x| ≤ K₀ * (1 + t) ^ (-(d : ℝ) / 2) := by
    refine (h0 t x ht).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let D : ℕ → ℝ → ℝ := fun n u => z ^ (n + 1) * (C.spin * ∑ v ∈ C.support, C.J v *
    (siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) (y + v) -
      siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) y))
  let b : ℕ → ℝ := fun n => M * (K₀ * (1 + (((n + 1 : ℕ) : ℝ) * β + 0)) ^ (-((d : ℝ) + (0 : ℕ)) / 2))
  have hb : Summable b := by
    have h2 := (h1 β 0 0 hβ le_rfl (by linarith) le_rfl).1
    simp only [zero_div, neg_zero, Real.exp_zero, mul_one] at h2
    exact (h2.mul_left K₀).mul_left M
  have hD : ∀ n, ∀ u ∈ Set.Ioo 0 β, ‖D n u‖ ≤ b n := by
    intro n u hu
    have ht : 0 ≤ ((n + 1 : ℕ) : ℝ) * β + u := by have := hu.1; positivity
    have hmono : (1 + (((n + 1 : ℕ) : ℝ) * β + u)) ^ (-(d : ℝ) / 2) ≤
        (1 + (((n + 1 : ℕ) : ℝ) * β + 0)) ^ (-(d : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.1])
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hone : ∀ x, |siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) x| ≤
        K₀ * (1 + (((n + 1 : ℕ) : ℝ) * β + 0)) ^ (-(d : ℝ) / 2) := fun x =>
      (hker _ ht x).trans (mul_le_mul_of_nonneg_left hmono hK₀.le)
    have hsum : |∑ v ∈ C.support, C.J v * (siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) (y + v) -
        siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) y)| ≤ (∑ v ∈ C.support, C.J v * 2) *
          (K₀ * (1 + (((n + 1 : ℕ) : ℝ) * β + 0)) ^ (-(d : ℝ) / 2)) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (C.hJ_nonneg v)
      have := abs_sub (siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) (y + v))
        (siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) y)
      linarith [hone (y + v), hone y]
    dsimp only [D, b]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz _), abs_mul,
      abs_of_nonneg hspin, hM, Nat.cast_zero, add_zero, mul_assoc C.spin]
    calc z ^ (n + 1) * (C.spin * _) ≤ 1 * (C.spin * _) := by
          apply mul_le_mul_of_nonneg_right (pow_le_one₀ hz hz1)
          exact mul_nonneg hspin (abs_nonneg _)
      _ = C.spin * _ := one_mul _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hspin).trans (le_of_eq (by simp only [add_zero]))
  have hder : ∀ n, ∀ u ∈ Set.Ioo 0 β, HasDerivAt
      (fun u => z ^ (n + 1) * siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) y) (D n u) u := by
    intro n u _
    have h2 := (siteKernel_hasDerivAt C (((n + 1 : ℕ) : ℝ) * β + u) y).comp_const_add
      (((n + 1 : ℕ) : ℝ) * β) u
    exact h2.const_mul _
  have hmain := hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioo isPreconnected_Ioo hder hD
    (⟨hs, hsβ⟩ : s ∈ Set.Ioo 0 β) (later_summable C hβ hz hz1 hs.le hsβ.le y) ⟨hs, hsβ⟩
  have hvalue : ∑' n, D n s =
      C.spin * ∑ v ∈ C.support, C.J v * (later C β z s (y + v) - later C β z s y) := by
    have e (x : Fin d → ℤ) := later_summable C hβ hz hz1 hs.le hsβ.le x
    have h3 : ∀ v ∈ C.support, HasSum (fun n : ℕ => C.J v * (z ^ (n + 1) *
        siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) (y + v) - z ^ (n + 1) *
          siteKernel C (((n + 1 : ℕ) : ℝ) * β + s) y))
        (C.J v * (later C β z s (y + v) - later C β z s y)) := fun v _ =>
      ((e (y + v)).hasSum.sub (e y).hasSum).mul_left _
    have h4 := (hasSum_sum h3).mul_left C.spin
    rw [← h4.tsum_eq]
    apply tsum_congr
    intro n
    dsimp only [D]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [← hvalue]
  exact hmain

end HeisenbergDyson.Heat
