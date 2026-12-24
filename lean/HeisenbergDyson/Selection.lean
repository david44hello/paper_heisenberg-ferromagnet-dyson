-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DiscLimit
public import HeisenbergDyson.HoloLog

@[expose] public section

/-!
# A limit of random functions without zeros on the right half-plane

The logarithms of functions without zeros are holomorphic. If second moments of random functions
`Z` have the exponential rate `2 s`, and the products at finitely many points have the rates of
independent factors, then `s` is the restriction of a holomorphic function.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology

namespace HeisenbergDyson.Selection

/-- The right half-plane. -/
def right : Set ℂ := {ζ | 0 < ζ.re}

/-- **The moments of random functions**, for the points of `p`, the bounds `K` on the arguments and the
tolerance `ε`, at arbitrarily large scales `T`. -/
def Moments (s : ℝ → ℝ) : Prop :=
  ∀ (K : ℝ) (p : Finset ℝ) (ε T₀ : ℝ), 1 ≤ K → (∀ x ∈ p, 0 < x) → 0 < ε →
    ∃ (T : ℝ) (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Z : Ω → ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
      (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧ (∀ ω, Differentiable ℂ (Z ω)) ∧
      (∀ ω ζ, 0 < ζ.re → Z ω ζ ≠ 0) ∧
      (∀ ζ : ℂ, K⁻¹ ≤ ζ.re → ‖ζ‖ ≤ K → ∑ ω, w ω * ‖Z ω ζ‖ ^ 2 ≤ Real.exp (T * (2 * s ζ.re + ε))) ∧
      Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) ≤ ∑ ω, w ω * ∏ x ∈ p, ‖Z ω x‖ ^ 2 ∧
      ∑ ω, w ω * (∏ x ∈ p, ‖Z ω x‖ ^ 2) ^ 2 ≤ Real.exp (T * (4 * ∑ x ∈ p, s x + ε))

/-- An elementary quadratic bound for the indicator of an upper level set. -/
private lemma threshold_quadratic {A q u : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    q * u ≤ q * A / 2 + q ^ 2 / 2 * u ^ 2 +
      (if A / 2 ≤ u then (1 / 2 : ℝ) else 0) := by
  split_ifs with hu
  · have hqa : 0 ≤ q * A := mul_nonneg hq hA
    nlinarith [sq_nonneg (q * u - 1)]
  · have hle : q * u ≤ q * (A / 2) :=
      mul_le_mul_of_nonneg_left (lt_of_not_ge hu).le hq
    have hnn : 0 ≤ q ^ 2 / 2 * u ^ 2 := by positivity
    nlinarith

/-- Sum the quadratic indicator bound against a finite probability distribution. -/
private lemma weighted_threshold_inequality {Ω : Type*} [Fintype Ω]
    (w U : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    q * (∑ ω, w ω * U ω) ≤ q * A / 2 +
      q ^ 2 / 2 * (∑ ω, w ω * U ω ^ 2) +
      (1 / 2 : ℝ) * (∑ ω, if A / 2 ≤ U ω then w ω else 0) := by
  classical
  have hp (ω : Ω) :
      q * (w ω * U ω) ≤ (q * A / 2) * w ω +
        (q ^ 2 / 2) * (w ω * U ω ^ 2) +
        (1 / 2 : ℝ) * (if A / 2 ≤ U ω then w ω else 0) := by
    have hω := mul_le_mul_of_nonneg_left
      (threshold_quadratic (u := U ω) hA hq) (hw ω)
    by_cases hg : A / 2 ≤ U ω
    · simp only [if_pos hg] at hω ⊢
      convert hω using 1 <;> ring
    · simp only [if_neg hg] at hω ⊢
      convert hω using 1 <;> ring
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hp ω)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one] using htotal

/-- The weight above half a lower bound for the first moment is controlled from below
by the upper bound for the second moment. -/
private lemma weighted_threshold_bound {Ω : Type*} [Fintype Ω]
    (w U : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlower : A ≤ ∑ ω, w ω * U ω)
    (hupper : ∑ ω, w ω * U ω ^ 2 ≤ B) :
    A ^ 2 / (4 * B) ≤ ∑ ω, if A / 2 ≤ U ω then w ω else 0 := by
  classical
  let q : ℝ := A / (2 * B)
  have hq : 0 ≤ q := by
    dsimp only [q]
    positivity
  have htotal := weighted_threshold_inequality w U hw hsum hA.le hq
  have hl := mul_le_mul_of_nonneg_left hlower hq
  have hu := mul_le_mul_of_nonneg_left hupper
    (show 0 ≤ q ^ 2 / 2 by positivity)
  calc
    A ^ 2 / (4 * B) = q * A - q ^ 2 * B := by
      dsimp only [q]
      field_simp [ne_of_gt hB] <;> ring
    _ ≤ ∑ ω, if A / 2 ≤ U ω then w ω else 0 := by
      linarith only [htotal, hl, hu]

/-- If the good event has greater weight than the bad event, a positive-weight
sample is good and not bad. -/
private lemma weighted_good_outside_bad {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (good bad : Ω → Prop)
    (hgap : (∑ ω, if bad ω then w ω else 0) <
      ∑ ω, if good ω then w ω else 0) :
    ∃ ω, 0 < w ω ∧ good ω ∧ ¬ bad ω := by
  classical
  by_contra hn
  have hm (ω : Ω) :
      (if good ω then w ω else 0) ≤ (if bad ω then w ω else 0) := by
    by_cases hg : good ω
    · by_cases hb : bad ω
      · simp only [if_pos hg, if_pos hb, le_refl]
      · have hnonpos : w ω ≤ 0 :=
          le_of_not_gt (fun hpos => hn ⟨ω, hpos, hg, hb⟩)
        simpa only [if_pos hg, if_neg hb] using hnonpos
    · simp only [if_neg hg]
      split_ifs
      · exact hw ω
      · exact le_rfl
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hm ω)
  exact (not_lt_of_ge hle) hgap

/-- A second-moment lower bound supplies a large sample outside any event whose
weight is smaller than the resulting threshold bound. -/
private lemma second_moment_selection {Ω : Type*} [Fintype Ω]
    (w U : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlower : A ≤ ∑ ω, w ω * U ω)
    (hupper : ∑ ω, w ω * U ω ^ 2 ≤ B)
    (bad : Ω → Prop)
    (hbad : (∑ ω, if bad ω then w ω else 0) < A ^ 2 / (4 * B)) :
    ∃ ω, 0 < w ω ∧ A / 2 ≤ U ω ∧ ¬ bad ω := by
  apply weighted_good_outside_bad w hw (fun ω => A / 2 ≤ U ω) bad
  exact hbad.trans_le (weighted_threshold_bound w U hw hsum hA hB hlower hupper)

/-- Markov's inequality for an event on which a nonnegative quantity exceeds a threshold. -/
private lemma weighted_event_bound {Ω : Type*} [Fintype Ω]
    (w U : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hU : ∀ ω, 0 ≤ U ω)
    {A B : ℝ} (hA : 0 < A) (hmean : ∑ ω, w ω * U ω ≤ B)
    (bad : Ω → Prop) (hbad : ∀ ω, bad ω → A ≤ U ω) :
    (∑ ω, if bad ω then w ω else 0) ≤ B / A := by
  classical
  have hp (ω : Ω) :
      A * (if bad ω then w ω else 0) ≤ w ω * U ω := by
    by_cases hb : bad ω
    · simp only [if_pos hb]
      calc
        A * w ω = w ω * A := mul_comm _ _
        _ ≤ w ω * U ω := mul_le_mul_of_nonneg_left (hbad ω hb) (hw ω)
    · simp only [if_neg hb, mul_zero]
      exact mul_nonneg (hw ω) (hU ω)
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hp ω)
  apply (le_div_iff₀ hA).2
  calc
    (∑ ω, if bad ω then w ω else 0) * A =
        A * (∑ ω, if bad ω then w ω else 0) := mul_comm _ _
    _ ≤ ∑ ω, w ω * U ω := by
      simpa only [Finset.mul_sum] using htotal
    _ ≤ B := hmean

/-- The weight of a finite union of events is at most the sum of their weights. -/
private lemma weighted_finite_union_bound {ι Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (p : Finset ι) (bad : ι → Ω → Prop) :
    (∑ ω, if (∃ i ∈ p, bad i ω) then w ω else 0) ≤
      ∑ i ∈ p, ∑ ω, if bad i ω then w ω else 0 := by
  classical
  have hnn (i : ι) (ω : Ω) :
      0 ≤ (if bad i ω then w ω else 0) := by
    split_ifs
    · exact hw ω
    · exact le_rfl
  have hp (ω : Ω) :
      (if (∃ i ∈ p, bad i ω) then w ω else 0) ≤
        ∑ i ∈ p, if bad i ω then w ω else 0 := by
    by_cases hb : ∃ i ∈ p, bad i ω
    · rw [if_pos hb]
      obtain ⟨i, hi, hbi⟩ := hb
      calc
        w ω = (if bad i ω then w ω else 0) := (if_pos hbi).symm
        _ ≤ ∑ i ∈ p, if bad i ω then w ω else 0 :=
          Finset.single_le_sum (fun j _ => hnn j ω) hi
    · rw [if_neg hb]
      exact Finset.sum_nonneg (fun i _ => hnn i ω)
  calc
    _ ≤ ∑ ω, ∑ i ∈ p, if bad i ω then w ω else 0 :=
      Finset.sum_le_sum (fun ω _ => hp ω)
    _ = ∑ i ∈ p, ∑ ω, if bad i ω then w ω else 0 := by
      rw [Finset.sum_comm]

/-- Combine finitely many Markov bounds with a second-moment lower bound. -/
private lemma finite_threshold_selection {ι Ω : Type*} [Fintype Ω]
    (p : Finset ι) (w U : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hlower : C ≤ ∑ ω, w ω * U ω)
    (hupper : ∑ ω, w ω * U ω ^ 2 ≤ D)
    (V : ι → Ω → ℝ) (A B : ι → ℝ)
    (hV : ∀ i ∈ p, ∀ ω, 0 ≤ V i ω)
    (hA : ∀ i ∈ p, 0 < A i)
    (hmean : ∀ i ∈ p, ∑ ω, w ω * V i ω ≤ B i)
    (hgap : (∑ i ∈ p, B i / A i) < C ^ 2 / (4 * D)) :
    ∃ ω, 0 < w ω ∧ C / 2 ≤ U ω ∧ ∀ i ∈ p, V i ω < A i := by
  classical
  have hb :
      (∑ ω, if (∃ i ∈ p, A i ≤ V i ω) then w ω else 0) <
        C ^ 2 / (4 * D) := by
    calc
      _ ≤ ∑ i ∈ p, ∑ ω, if A i ≤ V i ω then w ω else 0 :=
        weighted_finite_union_bound w hw p (fun i ω => A i ≤ V i ω)
      _ ≤ ∑ i ∈ p, B i / A i := by
        apply Finset.sum_le_sum
        intro i hi
        exact weighted_event_bound w (V i) hw (hV i hi)
          (hA i hi) (hmean i hi) (fun ω => A i ≤ V i ω)
          (fun _ hω => hω)
      _ < C ^ 2 / (4 * D) := hgap
  obtain ⟨ω, hwω, hUω, hnω⟩ :=
    second_moment_selection w U hw hsum hC hD hlower hupper
      (fun ω => ∃ i ∈ p, A i ≤ V i ω) (by
        calc
          _ = (∑ ω, if (∃ i ∈ p, A i ≤ V i ω) then w ω else 0) := by
            apply Finset.sum_congr rfl
            intro ω _
            by_cases hω : ∃ i ∈ p, A i ≤ V i ω
            · simp only [if_pos hω]
            · simp only [if_neg hω]
          _ < C ^ 2 / (4 * D) := hb)
  refine ⟨ω, hwω, hUω, ?_⟩
  intro i hi
  exact lt_of_not_ge (fun h => hnω ⟨i, hi, h⟩)

/-- The threshold probability furnished by the two exponential moment bounds. -/
private lemma exponential_threshold_ratio (T σ ε : ℝ) :
    Real.exp (T * (2 * σ - ε)) ^ 2 /
        (4 * Real.exp (T * (4 * σ + ε))) =
      Real.exp (-(3 * ε) * T) / 4 := by
  rw [sq, ← Real.exp_add]
  rw [mul_comm (4 : ℝ) (Real.exp (T * (4 * σ + ε))),
    ← div_div, ← Real.exp_sub]
  congr 2 <;> ring

/-- An exponentially smaller bad-event bound eventually lies below the threshold probability. -/
private lemma exponential_gap_at_large_scale {C ε η : ℝ}
    (hC : 0 ≤ C) (hgap : 3 * ε < η) (T₀ : ℝ) :
    ∃ T₁ : ℝ, T₀ ≤ T₁ ∧ 0 < T₁ ∧
      ∀ T : ℝ, T₁ ≤ T →
        C * Real.exp (-η * T) < Real.exp (-(3 * ε) * T) / 4 := by
  let δ : ℝ := η - 3 * ε
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  let T₁ : ℝ := max (max T₀ 1) ((Real.log (4 * C + 1) + 1) / δ)
  have hT₀ : T₀ ≤ T₁ :=
    (le_max_left T₀ 1).trans (le_max_left _ _)
  have hT₁ : 1 ≤ T₁ :=
    (le_max_right T₀ 1).trans (le_max_left _ _)
  refine ⟨T₁, hT₀, lt_of_lt_of_le zero_lt_one hT₁, ?_⟩
  intro T hT
  have hscale : (Real.log (4 * C + 1) + 1) / δ ≤ T :=
    (le_max_right _ _).trans hT
  have hlog : Real.log (4 * C + 1) < δ * T := by
    have hh := (div_le_iff₀ hδ).1 hscale
    nlinarith
  have hp : 0 < 4 * C + 1 := by positivity
  have hexp : 4 * C < Real.exp (δ * T) := by
    have hh := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log hp] at hh
    linarith
  have hmul := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-η * T))
  have hid :
      Real.exp (δ * T) * Real.exp (-η * T) =
        Real.exp (-(3 * ε) * T) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [δ]
    ring
  rw [hid] at hmul
  nlinarith

/-- Applying the mean value property to the square gives a squared-norm estimate
without invoking Cauchy--Schwarz for circle averages. -/
private lemma norm_sq_le_circleAverage {Z : ℂ → ℂ}
    (hZ : Differentiable ℂ Z) (c : ℂ) (r : ℝ) :
    ‖Z c‖ ^ 2 ≤ Real.circleAverage (fun ζ => ‖Z ζ‖ ^ 2) c r := by
  have hpow : Differentiable ℂ (fun ζ => Z ζ ^ 2) := hZ.pow 2
  have hmean :
      Real.circleAverage (fun ζ => Z ζ ^ 2) c r = Z c ^ 2 := by
    first
    | exact Complex.circleAverage_of_differentiable_on_off_countable
        (s := (∅ : Set ℂ)) Set.countable_empty
        hpow.continuous.continuousOn (fun ζ _ => hpow ζ)
    | exact Real.circleAverage_of_differentiable_on_off_countable
        (s := (∅ : Set ℂ)) Set.countable_empty
        hpow.continuous.continuousOn (fun ζ _ => hpow ζ)
    | exact circleAverage_of_differentiable_on_off_countable
        (s := (∅ : Set ℂ)) Set.countable_empty
        hpow.continuous.continuousOn (fun ζ _ => hpow ζ)
  calc
    ‖Z c‖ ^ 2 = ‖Real.circleAverage (fun ζ => Z ζ ^ 2) c r‖ := by
      rw [hmean, norm_pow]
    _ ≤ Real.circleAverage (fun ζ => ‖Z ζ ^ 2‖) c r :=
      Real.norm_circleAverage_le_circleAverage_norm
    _ = Real.circleAverage (fun ζ => ‖Z ζ‖ ^ 2) c r := by
      simp only [norm_pow]

/-- The generalized mean value property applied to the square gives the
off-center estimate with the absolute value of the Cauchy kernel. -/
private lemma norm_sq_le_weighted_circleAverage {Z : ℂ → ℂ}
    (hZ : Differentiable ℂ Z) {c w : ℂ} {r : ℝ}
    (hw : w ∈ Metric.ball c |r|) :
    ‖Z w‖ ^ 2 ≤
      Real.circleAverage
        (fun ζ => ‖(ζ - c) / (ζ - w)‖ * ‖Z ζ‖ ^ 2) c r := by
  have hpow : Differentiable ℂ (fun ζ => Z ζ ^ 2) := hZ.pow 2
  have hmean :
      Real.circleAverage
        (fun ζ => ((ζ - c) / (ζ - w)) • (Z ζ ^ 2)) c r = Z w ^ 2 :=
    circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable
      (s := (∅ : Set ℂ)) Set.countable_empty
      hpow.continuous.continuousOn (fun ζ _ => hpow ζ) hw
  calc
    ‖Z w‖ ^ 2 =
        ‖Real.circleAverage
          (fun ζ => ((ζ - c) / (ζ - w)) • (Z ζ ^ 2)) c r‖ := by
      rw [hmean, norm_pow]
    _ ≤ Real.circleAverage
        (fun ζ => ‖((ζ - c) / (ζ - w)) • (Z ζ ^ 2)‖) c r :=
      Real.norm_circleAverage_le_circleAverage_norm
    _ = Real.circleAverage
        (fun ζ => ‖(ζ - c) / (ζ - w)‖ * ‖Z ζ‖ ^ 2) c r := by
      simp only [norm_smul, norm_pow]

/-- On the outer circle the Cauchy kernel is bounded by two when the
evaluation point lies in the concentric closed disc of half the radius. -/
private lemma norm_circle_kernel_le_two {c w ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : ‖w - c‖ ≤ r / 2) (hζ : ‖ζ - c‖ = r) :
    ‖(ζ - c) / (ζ - w)‖ ≤ 2 := by
  have htriangle : ‖ζ - c‖ ≤ ‖ζ - w‖ + ‖w - c‖ := by
    calc
      ‖ζ - c‖ = ‖(ζ - w) + (w - c)‖ := by
        congr 1 <;> ring
      _ ≤ ‖ζ - w‖ + ‖w - c‖ := norm_add_le _ _
  rw [hζ] at htriangle
  have hden : 0 < ‖ζ - w‖ := by
    linarith
  rw [norm_div, hζ]
  exact (div_le_iff₀ hden).2 (by linarith)

/-- A single circle average bounds the square norm throughout the closed disc
of half its radius. -/
private lemma norm_sq_le_two_circleAverage {Z : ℂ → ℂ}
    (hZ : Differentiable ℂ Z) {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : ‖w - c‖ ≤ r / 2) :
    ‖Z w‖ ^ 2 ≤ 2 * Real.circleAverage (fun ζ => ‖Z ζ‖ ^ 2) c r := by
  have hwball : w ∈ Metric.ball c |r| := by
    rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hr]
    linarith
  have hden : ∀ ζ ∈ Metric.sphere c r, ζ - w ≠ 0 := by
    intro ζ hζ heq
    have hζr : ‖ζ - c‖ = r := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hζ
    have hzw : ζ = w := sub_eq_zero.mp heq
    rw [hzw] at hζr
    linarith
  have hkernel : ContinuousOn (fun ζ : ℂ => (ζ - c) / (ζ - w))
      (Metric.sphere c r) :=
    (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hden
  have hweighted : CircleIntegrable
      (fun ζ => ‖(ζ - c) / (ζ - w)‖ * ‖Z ζ‖ ^ 2) c r :=
    ContinuousOn.circleIntegrable hr.le
      (hkernel.norm.mul (hZ.continuous.norm.pow 2).continuousOn)
  have htwo : CircleIntegrable (fun ζ => (2 : ℝ) * ‖Z ζ‖ ^ 2) c r :=
    ContinuousOn.circleIntegrable hr.le
      (continuous_const.mul (hZ.continuous.norm.pow 2)).continuousOn
  calc
    ‖Z w‖ ^ 2 ≤ Real.circleAverage
        (fun ζ => ‖(ζ - c) / (ζ - w)‖ * ‖Z ζ‖ ^ 2) c r :=
      norm_sq_le_weighted_circleAverage hZ hwball
    _ ≤ Real.circleAverage (fun ζ => (2 : ℝ) * ‖Z ζ‖ ^ 2) c r := by
      apply Real.circleAverage_mono hweighted htwo
      intro ζ hζ
      have hζr : ‖ζ - c‖ = r := by
        simpa only [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr] using hζ
      exact mul_le_mul_of_nonneg_right
        (norm_circle_kernel_le_two hr hw hζr) (sq_nonneg _)
    _ = 2 * Real.circleAverage (fun ζ => ‖Z ζ‖ ^ 2) c r := by
      simpa only [smul_eq_mul] using
        (Real.circleAverage_fun_smul (a := (2 : ℝ))
          (f := fun ζ => ‖Z ζ‖ ^ 2) (c := c) (R := r))

/-- Finite weighted expectations commute with circle averages of square norms. -/
private lemma weighted_circleAverage_sum {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Z : Ω → ℂ → ℂ)
    (hZ : ∀ ω, Differentiable ℂ (Z ω)) (c : ℂ) (r : ℝ) :
    (∑ ω, w ω * Real.circleAverage (fun ζ => ‖Z ω ζ‖ ^ 2) c r) =
      Real.circleAverage (fun ζ => ∑ ω, w ω * ‖Z ω ζ‖ ^ 2) c r := by
  have hint (ω : Ω) : CircleIntegrable
      (fun ζ => w ω * ‖Z ω ζ‖ ^ 2) c r :=
    ((continuous_const.mul ((hZ ω).continuous.norm.pow 2)).comp
      (continuous_circleMap c r)).intervalIntegrable 0 (2 * Real.pi)
  rw [Real.circleAverage_fun_sum (fun ω _ => hint ω)]
  apply Finset.sum_congr rfl
  intro ω _
  symm
  simpa only [smul_eq_mul] using
    (Real.circleAverage_fun_smul (a := w ω)
      (f := fun ζ => ‖Z ω ζ‖ ^ 2) (c := c) (R := r))

/-- A pointwise moment bound on a circle also bounds the expected circle average. -/
private lemma weighted_circleAverage_le {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Z : Ω → ℂ → ℂ)
    (hZ : ∀ ω, Differentiable ℂ (Z ω)) (c : ℂ) (r B : ℝ)
    (hbound : ∀ ζ ∈ Metric.sphere c |r|,
      (∑ ω, w ω * ‖Z ω ζ‖ ^ 2) ≤ B) :
    (∑ ω, w ω * Real.circleAverage (fun ζ => ‖Z ω ζ‖ ^ 2) c r) ≤ B := by
  have hcont : Continuous (fun ζ : ℂ => ∑ ω, w ω * ‖Z ω ζ‖ ^ 2) :=
    continuous_finset_sum _ (fun ω _ =>
      continuous_const.mul ((hZ ω).continuous.norm.pow 2))
  have hint : CircleIntegrable
      (fun ζ => ∑ ω, w ω * ‖Z ω ζ‖ ^ 2) c r :=
    (hcont.comp (continuous_circleMap c r)).intervalIntegrable 0 (2 * Real.pi)
  have hconst : Real.circleAverage (fun _ : ℂ => B) c r = B := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero] <;> ring
  rw [weighted_circleAverage_sum w Z hZ c r]
  calc
    _ ≤ Real.circleAverage (fun _ : ℂ => B) c r :=
      Real.circleAverage_mono hint (circleIntegrable_const B c r) hbound
    _ = B := hconst

/-- Circle-average Markov bounds give one sample controlled on finitely many
closed discs, simultaneously with the lower product bound. -/
private lemma finite_circle_threshold_selection {ι Ω : Type*} [Fintype Ω]
    (p : Finset ι) (w U : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hlower : C ≤ ∑ ω, w ω * U ω)
    (hupper : ∑ ω, w ω * U ω ^ 2 ≤ D)
    (Z : Ω → ℂ → ℂ) (hZ : ∀ ω, Differentiable ℂ (Z ω))
    (c : ι → ℂ) (r A B : ι → ℝ)
    (hr : ∀ i ∈ p, 0 < r i) (hA : ∀ i ∈ p, 0 < A i)
    (hmean : ∀ i ∈ p,
      (∑ ω, w ω * Real.circleAverage (fun ζ => ‖Z ω ζ‖ ^ 2) (c i) (r i)) ≤ B i)
    (hgap : (∑ i ∈ p, (2 * B i) / A i) < C ^ 2 / (4 * D)) :
    ∃ ω, 0 < w ω ∧ C / 2 ≤ U ω ∧
      ∀ i ∈ p, ∀ ζ : ℂ, ‖ζ - c i‖ ≤ r i / 2 → ‖Z ω ζ‖ ^ 2 < A i := by
  let V : ι → Ω → ℝ :=
    fun i ω => 2 * Real.circleAverage (fun ζ => ‖Z ω ζ‖ ^ 2) (c i) (r i)
  have hV : ∀ i ∈ p, ∀ ω, 0 ≤ V i ω := by
    intro i _ ω
    dsimp only [V]
    exact mul_nonneg (by norm_num)
      ((sq_nonneg _).trans (norm_sq_le_circleAverage (hZ ω) (c i) (r i)))
  have hVM : ∀ i ∈ p, (∑ ω, w ω * V i ω) ≤ 2 * B i := by
    intro i hi
    calc
      (∑ ω, w ω * V i ω) =
          2 * (∑ ω, w ω *
            Real.circleAverage (fun ζ => ‖Z ω ζ‖ ^ 2) (c i) (r i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        dsimp only [V]
        ring
      _ ≤ 2 * B i :=
        mul_le_mul_of_nonneg_left (hmean i hi) (by norm_num)
  obtain ⟨ω, hwω, hUω, hpoint⟩ :=
    finite_threshold_selection p w U hw hsum hC hD hlower hupper
      V A (fun i => 2 * B i) hV hA hVM hgap
  refine ⟨ω, hwω, hUω, ?_⟩
  intro i hi ζ hζ
  exact (norm_sq_le_two_circleAverage (hZ ω) (hr i hi) hζ).trans_lt
    (hpoint i hi)

/-- A finite-point version of the good-sample construction. The lower product
bound and all upper bounds are attained by the same entire, zero-free sample. -/
private lemma moments_finite_sample {s : ℝ → ℝ} (h : Moments s)
    (K : ℝ) (p : Finset ℝ) (q : Finset ℂ) (ε η T₀ : ℝ)
    (hK : 1 ≤ K) (hp : ∀ x ∈ p, 0 < x)
    (hq : ∀ ζ ∈ q, K⁻¹ ≤ ζ.re ∧ ‖ζ‖ ≤ K)
    (hε : 0 < ε) (hη : 4 * ε < η) :
    ∃ (T : ℝ) (Z : ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
      Differentiable ℂ Z ∧ (∀ ζ, 0 < ζ.re → Z ζ ≠ 0) ∧
      Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 ≤
        ∏ x ∈ p, ‖Z x‖ ^ 2 ∧
      ∀ ζ ∈ q, ‖Z ζ‖ ^ 2 < Real.exp (T * (2 * s ζ.re + η)) := by
  obtain ⟨T₁, hT₀, _, hlarge⟩ :=
    exponential_gap_at_large_scale
      (C := (q.card : ℝ)) (ε := ε) (η := η - ε)
      (Nat.cast_nonneg _) (by linarith) T₀
  obtain ⟨T, Ω, hΩ, w, Z, hTT, hT, hw, hsum, hZ, hzero, hm, hl, hu⟩ :=
    h K p ε T₁ hK hp hε
  letI : Fintype Ω := hΩ
  have hratio (ζ : ℂ) :
      Real.exp (T * (2 * s ζ.re + ε)) /
          Real.exp (T * (2 * s ζ.re + η)) =
        Real.exp (-(η - ε) * T) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hgap :
      (∑ ζ ∈ q, Real.exp (T * (2 * s ζ.re + ε)) /
          Real.exp (T * (2 * s ζ.re + η))) <
        Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) ^ 2 /
          (4 * Real.exp (T * (4 * ∑ x ∈ p, s x + ε))) := by
    calc
      _ = (q.card : ℝ) * Real.exp (-(η - ε) * T) := by
        simp only [hratio, Finset.sum_const, nsmul_eq_mul]
      _ < Real.exp (-(3 * ε) * T) / 4 := hlarge T hTT
      _ = _ := (exponential_threshold_ratio T (∑ x ∈ p, s x) ε).symm
  obtain ⟨ω, _, hprod, hpoint⟩ :=
    finite_threshold_selection q w (fun ω => ∏ x ∈ p, ‖Z ω x‖ ^ 2)
      hw hsum
      (Real.exp_pos (T * (2 * ∑ x ∈ p, s x - ε)))
      (Real.exp_pos (T * (4 * ∑ x ∈ p, s x + ε)))
      hl hu
      (fun ζ ω => ‖Z ω ζ‖ ^ 2)
      (fun ζ => Real.exp (T * (2 * s ζ.re + η)))
      (fun ζ => Real.exp (T * (2 * s ζ.re + ε)))
      (fun _ _ _ => sq_nonneg _)
      (fun _ _ => Real.exp_pos _)
      (fun ζ hζ => hm ζ (hq ζ hζ).1 (hq ζ hζ).2)
      hgap
  exact ⟨T, Z ω, hT₀.trans hTT, hT, hZ ω, hzero ω, hprod, hpoint⟩

/-- Transfer the Lipschitz bound to the real parts of two complex arguments. -/
private lemma rate_le_of_norm_sub_le {S r : ℝ} {s : ℝ → ℝ}
    (hs : ∀ x y, |s x - s y| ≤ S * |x - y|) (hS : 0 ≤ S)
    {c ζ : ℂ} (hd : ‖ζ - c‖ ≤ r) :
    s ζ.re ≤ s c.re + S * r := by
  have hdre : |ζ.re - c.re| ≤ r := by
    simpa only [Complex.sub_re] using
      (Complex.abs_re_le_norm (ζ - c)).trans hd
  have hle : s ζ.re - s c.re ≤ S * r :=
    (le_abs_self _).trans
      ((hs ζ.re c.re).trans
        (mul_le_mul_of_nonneg_left hdre hS))
  linarith

/-- A good sample on finitely many half-radius discs. The outer circles must
lie in the region where the moment bound is available. The rate in the final
bound is evaluated at the actual argument, not at the center of its disc. -/
private lemma moments_circle_sample {S : ℝ} {s : ℝ → ℝ}
    (hs : ∀ x y, |s x - s y| ≤ S * |x - y|) (h : Moments s)
    (K : ℝ) (p : Finset ℝ) (q : Finset ℂ) (r ε η T₀ : ℝ)
    (hK : 1 ≤ K) (hp : ∀ x ∈ p, 0 < x)
    (hcircle : ∀ c ∈ q, ∀ ζ ∈ Metric.sphere c r,
      K⁻¹ ≤ ζ.re ∧ ‖ζ‖ ≤ K)
    (hr : 0 < r) (hε : 0 < ε) (hη : 4 * ε < η)
    (hrad : 3 * S * r ≤ η) :
    ∃ (T : ℝ) (Z : ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
      Differentiable ℂ Z ∧ (∀ ζ, 0 < ζ.re → Z ζ ≠ 0) ∧
      Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 ≤
        ∏ x ∈ p, ‖Z x‖ ^ 2 ∧
      ∀ c ∈ q, ∀ ζ : ℂ, ‖ζ - c‖ ≤ r / 2 →
        ‖Z ζ‖ ^ 2 < Real.exp (T * (2 * s ζ.re + 2 * η)) := by
  have hS : 0 ≤ S := by
    have h01 : |s 1 - s 0| ≤ S := by
      simpa only [sub_zero, abs_one, mul_one] using hs 1 0
    exact (abs_nonneg _).trans h01
  obtain ⟨T₁, hT₀, _, hlarge⟩ :=
    exponential_gap_at_large_scale
      (C := 2 * (q.card : ℝ)) (ε := ε) (η := η - ε)
      (by positivity) (by linarith) T₀
  obtain ⟨T, Ω, hΩ, w, Z, hTT, hT, hw, hsum, hZ, hzero, hm, hl, hu⟩ :=
    h K p ε T₁ hK hp hε
  letI : Fintype Ω := hΩ
  have hmean : ∀ c ∈ q,
      (∑ ω, w ω * Real.circleAverage (fun ζ => ‖Z ω ζ‖ ^ 2) c r) ≤
        Real.exp (T * (2 * s c.re + 2 * S * r + ε)) := by
    intro c hc
    refine weighted_circleAverage_le w Z hZ c r
      (Real.exp (T * (2 * s c.re + 2 * S * r + ε))) ?_
    intro ζ hζ
    have hζr : ‖ζ - c‖ = r := by
      simpa only [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr] using hζ
    have hreg := hcircle c hc ζ (by
      simpa only [abs_of_pos hr] using hζ)
    have hrate := rate_le_of_norm_sub_le hs hS hζr.le
    calc
      (∑ ω, w ω * ‖Z ω ζ‖ ^ 2) ≤
          Real.exp (T * (2 * s ζ.re + ε)) :=
        hm ζ hreg.1 hreg.2
      _ ≤ Real.exp (T * (2 * s c.re + 2 * S * r + ε)) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hT.le
        nlinarith only [hrate]
  have hratio (c : ℂ) :
      (2 * Real.exp (T * (2 * s c.re + 2 * S * r + ε))) /
          Real.exp (T * (2 * s c.re + 2 * S * r + η)) =
        2 * Real.exp (-(η - ε) * T) := by
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2 <;> ring
  have hgap :
      (∑ c ∈ q,
        (2 * Real.exp (T * (2 * s c.re + 2 * S * r + ε))) /
          Real.exp (T * (2 * s c.re + 2 * S * r + η))) <
        Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) ^ 2 /
          (4 * Real.exp (T * (4 * ∑ x ∈ p, s x + ε))) := by
    calc
      _ = (2 * (q.card : ℝ)) * Real.exp (-(η - ε) * T) := by
        simp only [hratio, Finset.sum_const, nsmul_eq_mul]
        ring
      _ < Real.exp (-(3 * ε) * T) / 4 := hlarge T hTT
      _ = _ := (exponential_threshold_ratio T (∑ x ∈ p, s x) ε).symm
  obtain ⟨ω, _, hprod, hpoint⟩ :=
    finite_circle_threshold_selection q w
      (fun ω => ∏ x ∈ p, ‖Z ω x‖ ^ 2) hw hsum
      (Real.exp_pos (T * (2 * ∑ x ∈ p, s x - ε)))
      (Real.exp_pos (T * (4 * ∑ x ∈ p, s x + ε)))
      hl hu Z hZ (fun c => c) (fun _ => r)
      (fun c => Real.exp (T * (2 * s c.re + 2 * S * r + η)))
      (fun c => Real.exp (T * (2 * s c.re + 2 * S * r + ε)))
      (fun _ _ => hr) (fun _ _ => Real.exp_pos _) hmean hgap
  refine ⟨T, Z ω, hT₀.trans hTT, hT, hZ ω, hzero ω, hprod, ?_⟩
  intro c hc ζ hζ
  have hdist : ‖c - ζ‖ ≤ r / 2 := by
    rw [norm_sub_rev]
    exact hζ
  have hrate := rate_le_of_norm_sub_le hs hS hdist
  apply (hpoint c hc ζ hζ).trans_le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hT.le
  nlinarith only [hrate, hrad]

/-- The compact region used in the moment bound has a finite cover by
closed discs of half any prescribed positive radius. Centers remain in the region. -/
private lemma finite_region_cover (K r : ℝ) (hr : 0 < r) :
    ∃ q : Finset ℂ,
      (∀ c ∈ q, K⁻¹ ≤ c.re ∧ ‖c‖ ≤ K) ∧
      ∀ ζ : ℂ, K⁻¹ ≤ ζ.re → ‖ζ‖ ≤ K →
        ∃ c ∈ q, ‖ζ - c‖ ≤ r / 2 := by
  have hcompact : IsCompact {ζ : ℂ | K⁻¹ ≤ ζ.re ∧ ‖ζ‖ ≤ K} := by
    apply (isCompact_closedBall (0 : ℂ) K).of_isClosed_subset
    · exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const)
    · intro ζ hζ
      simpa only [Metric.mem_closedBall, dist_zero_right] using hζ.2
  obtain ⟨q, hqs, hqfin, hqcover⟩ :=
    hcompact.finite_cover_balls (half_pos hr)
  refine ⟨hqfin.toFinset, ?_, ?_⟩
  · intro c hc
    exact hqs (by simpa only [Set.Finite.mem_toFinset] using hc)
  · intro ζ hζre hζnorm
    obtain ⟨c, hc, hζc⟩ := Set.mem_iUnion₂.mp (hqcover ⟨hζre, hζnorm⟩)
    refine ⟨c, ?_, ?_⟩
    · simpa only [Set.Finite.mem_toFinset] using hc
    · exact (show ‖ζ - c‖ < r / 2 by
        simpa only [Metric.mem_ball, dist_eq_norm] using hζc).le

/-- One sample has the lower product bound and a uniform upper bound
throughout the entire compact region, not just at finitely many points. -/
private lemma moments_compact_sample {S : ℝ} {s : ℝ → ℝ}
    (hs : ∀ x y, |s x - s y| ≤ S * |x - y|) (h : Moments s)
    (K : ℝ) (p : Finset ℝ) (ε η T₀ : ℝ)
    (hK : 1 ≤ K) (hp : ∀ x ∈ p, 0 < x)
    (hε : 0 < ε) (hη : 4 * ε < η) :
    ∃ (T : ℝ) (Z : ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
      Differentiable ℂ Z ∧ (∀ ζ, 0 < ζ.re → Z ζ ≠ 0) ∧
      Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 ≤
        ∏ x ∈ p, ‖Z x‖ ^ 2 ∧
      ∀ ζ : ℂ, K⁻¹ ≤ ζ.re → ‖ζ‖ ≤ K →
        ‖Z ζ‖ ^ 2 < Real.exp (T * (2 * s ζ.re + 2 * η)) := by
  have hS : 0 ≤ S := by
    have h01 : |s 1 - s 0| ≤ S := by
      simpa only [sub_zero, abs_one, mul_one] using hs 1 0
    exact (abs_nonneg _).trans h01
  have hKpos : 0 < K := by linarith
  have hηpos : 0 < η := by linarith
  let r : ℝ := min (min (K⁻¹ / 2) 1) (η / (3 * (S + 1)))
  have hr : 0 < r := by
    dsimp only [r]
    positivity
  have hrK : r ≤ K⁻¹ / 2 :=
    (min_le_left (min (K⁻¹ / 2) 1) _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 :=
    (min_le_left (min (K⁻¹ / 2) 1) _).trans (min_le_right _ _)
  have hrη : r ≤ η / (3 * (S + 1)) := min_le_right _ _
  have hrad : 3 * S * r ≤ η := by
    have hh := (le_div_iff₀ (show 0 < 3 * (S + 1) by positivity)).1 hrη
    nlinarith
  have hinv : (2 * K + 2)⁻¹ ≤ K⁻¹ / 2 := by
    have hh := one_div_le_one_div_of_le
      (show 0 < 2 * K by positivity)
      (show 2 * K ≤ 2 * K + 2 by linarith)
    simpa only [one_div, mul_inv_rev, div_eq_mul_inv, one_mul] using hh
  obtain ⟨q, hq, hcover⟩ := finite_region_cover K r hr
  have hcircle : ∀ c ∈ q, ∀ ζ ∈ Metric.sphere c r,
      (2 * K + 2)⁻¹ ≤ ζ.re ∧ ‖ζ‖ ≤ 2 * K + 2 := by
    intro c hc ζ hζ
    have hcReg := hq c hc
    have hdist : ‖ζ - c‖ = r := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hζ
    have hdre : |ζ.re - c.re| ≤ r := by
      simpa only [Complex.sub_re] using
        (Complex.abs_re_le_norm (ζ - c)).trans hdist.le
    have hrelow := (abs_le.mp hdre).1
    have hnorm : ‖ζ‖ ≤ r + ‖c‖ := by
      calc
        ‖ζ‖ = ‖(ζ - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖ζ - c‖ + ‖c‖ := norm_add_le _ _
        _ = r + ‖c‖ := by rw [hdist]
    constructor
    · linarith [hcReg.1]
    · linarith [hcReg.2]
  obtain ⟨T, Z, hT₀, hT, hZ, hzero, hprod, hbound⟩ :=
    moments_circle_sample hs h (2 * K + 2) p q r ε η T₀
      (by linarith) hp hcircle hr hε hη hrad
  refine ⟨T, Z, hT₀, hT, hZ, hzero, hprod, ?_⟩
  intro ζ hζre hζnorm
  obtain ⟨c, hc, hζc⟩ := hcover ζ hζre hζnorm
  exact hbound c hc ζ hζc

/-- Taking logarithms converts a squared-norm upper bound into a rate bound. -/
private lemma log_div_le_of_sq_lt_exp {u T a η : ℝ}
    (hT : 0 < T) (hu : 0 < u)
    (hbound : u ^ 2 < Real.exp (T * (2 * a + 2 * η))) :
    Real.log u / T ≤ a + η := by
  have hlog := Real.log_le_log (sq_pos_of_pos hu) hbound.le
  simp only [Real.log_pow, Nat.cast_ofNat, Real.log_exp] at hlog
  apply (div_le_iff₀ hT).2
  nlinarith only [hlog]

/-- The lower product bound gives a lower bound for the sum of logarithmic rates. -/
private lemma sample_log_sum_lower {T ε : ℝ} {s : ℝ → ℝ}
    {Z : ℂ → ℂ} (p : Finset ℝ) (hT : 0 < T)
    (hzero : ∀ x ∈ p, Z (x : ℂ) ≠ 0)
    (hprod : Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 ≤
      ∏ x ∈ p, ‖Z (x : ℂ)‖ ^ 2) :
    (∑ x ∈ p, s x) - ε / 2 - Real.log 2 / (2 * T) ≤
      ∑ x ∈ p, Real.log ‖Z (x : ℂ)‖ / T := by
  have hpos : 0 < Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 := by
    positivity
  have hn : ∀ x ∈ p, ‖Z (x : ℂ)‖ ^ 2 ≠ 0 := by
    intro x hx
    exact pow_ne_zero 2 (ne_of_gt (norm_pos_iff.mpr (hzero x hx)))
  have hlog := Real.log_le_log hpos hprod
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by norm_num),
    Real.log_exp, Real.log_prod hn] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [← Finset.mul_sum] at hlog
  rw [← Finset.sum_div]
  apply (le_div_iff₀ hT).2
  have hid :
      ((∑ x ∈ p, s x) - ε / 2 - Real.log 2 / (2 * T)) * T =
        T * (∑ x ∈ p, s x) - T * ε / 2 - Real.log 2 / 2 := by
    field_simp [ne_of_gt hT] <;> ring
  rw [hid]
  nlinarith only [hlog]

/-- The selected sample approximates the rate at every point of its finite set. -/
private lemma sample_log_point_bounds {T ε η : ℝ} {s : ℝ → ℝ}
    {Z : ℂ → ℂ} (p : Finset ℝ) (hT : 0 < T)
    (hη : 0 ≤ η)
    (hzero : ∀ x ∈ p, Z (x : ℂ) ≠ 0)
    (hprod : Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 ≤
      ∏ x ∈ p, ‖Z (x : ℂ)‖ ^ 2)
    (hupper : ∀ x ∈ p,
      ‖Z (x : ℂ)‖ ^ 2 < Real.exp (T * (2 * s x + 2 * η))) :
    ∀ x ∈ p,
      s x - ((p.card : ℝ) * η + ε / 2 + Real.log 2 / (2 * T)) ≤
          Real.log ‖Z (x : ℂ)‖ / T ∧
        Real.log ‖Z (x : ℂ)‖ / T ≤ s x + η := by
  have hu : ∀ x ∈ p, Real.log ‖Z (x : ℂ)‖ / T ≤ s x + η := by
    intro x hx
    exact log_div_le_of_sq_lt_exp hT
      (norm_pos_iff.mpr (hzero x hx)) (hupper x hx)
  have hsum := sample_log_sum_lower p hT hzero hprod
  intro x hx
  have hh : s x + η - Real.log ‖Z (x : ℂ)‖ / T ≤
      ∑ y ∈ p, (s y + η - Real.log ‖Z (y : ℂ)‖ / T) :=
    Finset.single_le_sum (fun y hy => sub_nonneg.mpr (hu y hy)) hx
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at hh
  exact ⟨by linarith only [hh, hsum, hη], hu x hx⟩

/-- The real part of any complex logarithm is determined by the norm. -/
private lemma re_eq_log_norm_of_exp_eq {u v : ℂ}
    (h : Complex.exp u = v) :
    u.re = Real.log ‖v‖ := by
  rw [← h, Complex.norm_exp, Real.log_exp]

/-- A zero-free holomorphic function on the unit disc has a normalized
logarithm, with an explicit formula for its real part. -/
private lemma exists_normalized_disc_log {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧
      L 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (L z) = F z / F 0 ∧
          (L z).re = Real.log ‖F z‖ - Real.log ‖F 0‖ := by
  have hF0 : F 0 ≠ 0 := hne 0 (Metric.mem_ball_self zero_lt_one)
  have hquot : DifferentiableOn ℂ (fun z => F z / F 0)
      (Metric.ball 0 1) :=
    hF.div (differentiableOn_const (F 0)) (fun _ _ => hF0)
  obtain ⟨L, hL, hL0, hexp⟩ :=
    HeisenbergDyson.Disc.exists_log hquot (div_self hF0)
      (fun z hz => div_ne_zero (hne z hz) hF0)
  refine ⟨L, hL, hL0, ?_⟩
  intro z hz
  refine ⟨hexp z hz, ?_⟩
  calc
    (L z).re = Real.log ‖F z / F 0‖ :=
      re_eq_log_norm_of_exp_eq (hexp z hz)
    _ = Real.log ‖F z‖ - Real.log ‖F 0‖ := by
      rw [norm_div, Real.log_div
        (ne_of_gt (norm_pos_iff.mpr (hne z hz)))
        (ne_of_gt (norm_pos_iff.mpr hF0))]

/-- The squared norm of a complex number in terms of its real and imaginary parts. -/
private lemma complex_norm_sq (u : ℂ) : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by
  have hmul : u * starRingEnd ℂ u = ((u.re * u.re + u.im * u.im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hnn : 0 ≤ u.re * u.re + u.im * u.im := by nlinarith
  calc
    ‖u‖ ^ 2 = ‖u‖ * ‖starRingEnd ℂ u‖ := by
      rw [sq, starRingEnd_apply, norm_star]
    _ = ‖u * starRingEnd ℂ u‖ := (norm_mul _ _).symm
    _ = ‖((u.re * u.re + u.im * u.im : ℝ) : ℂ)‖ := by rw [hmul]
    _ = u.re * u.re + u.im * u.im := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]

/-- Real part after dividing a complex number by a real scalar. -/
private lemma div_ofReal_re (u : ℂ) (t : ℝ) : (u / (t : ℂ)).re = u.re / t := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- Complex conjugation on both domain and codomain preserves complex differentiability. -/
private lemma hasDerivAt_conj_comp_conj {L : ℂ → ℂ} {w d : ℂ}
    (hL : HasDerivAt L d (starRingEnd ℂ w)) :
    HasDerivAt (fun z => starRingEnd ℂ (L (starRingEnd ℂ z))) (starRingEnd ℂ d) w := by
  rw [hasDerivAt_iff_tendsto] at hL ⊢
  have hc : Continuous (fun z : ℂ => starRingEnd ℂ z) := by
    simpa only [starRingEnd_apply] using (continuous_star : Continuous (star : ℂ → ℂ))
  have hcomp := hL.comp (hc.tendsto w)
  refine hcomp.congr fun z => ?_
  dsimp only [Function.comp_def]
  have h1 : ‖starRingEnd ℂ z - starRingEnd ℂ w‖ = ‖z - w‖ := by
    rw [← map_sub, starRingEnd_apply, norm_star]
  have h2 :
      ‖L (starRingEnd ℂ z) - L (starRingEnd ℂ w) -
          (starRingEnd ℂ z - starRingEnd ℂ w) • d‖ =
        ‖starRingEnd ℂ (L (starRingEnd ℂ z)) - starRingEnd ℂ (L (starRingEnd ℂ w)) -
          (z - w) • starRingEnd ℂ d‖ := by
    rw [← norm_star, ← starRingEnd_apply]
    congr 1
    simp only [smul_eq_mul, map_sub, map_mul]
    simp only [starRingEnd_apply, star_star]
  rw [h1, h2]

/-- Schwarz reflection of a holomorphic function on the unit disc is holomorphic on the unit disc. -/
private lemma differentiableOn_conj_comp_conj {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 1)) :
    DifferentiableOn ℂ (fun w => starRingEnd ℂ (L (starRingEnd ℂ w))) (Metric.ball 0 1) := by
  intro w hw
  have hwc : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rwa [starRingEnd_apply, norm_star]
  have hdiff : DifferentiableAt ℂ L (starRingEnd ℂ w) :=
    hL.differentiableAt (Metric.isOpen_ball.mem_nhds hwc)
  exact (hasDerivAt_conj_comp_conj hdiff.hasDerivAt).differentiableAt.differentiableWithinAt

/-- Symmetrized holomorphic logarithm on the disc `ball R R` for a zero-free entire function. -/
private lemma exists_symmetric_disc_log {Z : ℂ → ℂ} {T R : ℝ}
    (hZ : Differentiable ℂ Z) (hzero : ∀ ζ, 0 < ζ.re → Z ζ ≠ 0)
    (hT : 0 < T) (hR : 0 < R) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (R : ℂ) R) ∧
      (∀ ζ ∈ Metric.ball (R : ℂ) R,
        (g ζ).re = (Real.log ‖Z ζ‖ + Real.log ‖Z (starRingEnd ℂ ζ)‖) / (2 * T)) ∧
      (∀ x : ℝ, 0 < x → x < 2 * R →
        g (x : ℂ) = ((Real.log ‖Z (x : ℂ)‖ / T : ℝ) : ℂ)) := by
  let φ : ℂ → ℂ := fun w => (R : ℂ) + (R : ℂ) * w
  have hφdiff : Differentiable ℂ φ :=
    (differentiable_const (R : ℂ)).add
      ((differentiable_const (R : ℂ)).mul differentiable_id)
  have hφre (w : ℂ) : (φ w).re = R + R * w.re := by
    simp [φ, Complex.mul_re]
  have hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) right := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hwre : -1 < w.re :=
      (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw1)).1
    change 0 < (φ w).re
    rw [hφre]
    nlinarith
  let F : ℂ → ℂ := fun w => Z (φ w)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (hZ.comp hφdiff).differentiableOn
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w ≠ 0 := by
    intro w hw
    exact hzero (φ w) (hφmaps hw)
  obtain ⟨L, hL, _, hLprop⟩ := exists_normalized_disc_log hF hne
  have hF0 : F 0 = Z (R : ℂ) := by simp [F, φ]
  let h : ℂ → ℂ := fun w => (L w + starRingEnd ℂ (L (starRingEnd ℂ w))) / ((2 : ℝ) : ℂ)
  have h2ne : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hL.add (differentiableOn_conj_comp_conj hL)).div
      (differentiableOn_const _) (fun _ _ => h2ne)
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  let ψ : ℂ → ℂ := fun ζ => (ζ - (R : ℂ)) / (R : ℂ)
  have hψdiff : Differentiable ℂ ψ :=
    (differentiable_id.sub (differentiable_const (R : ℂ))).div
      (differentiable_const (R : ℂ)) (fun _ => hRC)
  have hψmaps : Set.MapsTo ψ (Metric.ball (R : ℂ) R) (Metric.ball 0 1) := by
    intro ζ hζ
    have hζR : ‖ζ - (R : ℂ)‖ < R := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ψ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact (div_lt_one hR).mpr hζR
  have hφψ (ζ : ℂ) : φ (ψ ζ) = ζ := by
    dsimp only [φ, ψ]
    field_simp [hRC]
    ring
  have hφconj (w : ℂ) : φ (starRingEnd ℂ w) = starRingEnd ℂ (φ w) := by
    simp only [φ, map_add, map_mul, Complex.conj_ofReal]
  let g : ℂ → ℂ := fun ζ => (h (ψ ζ) + (Real.log ‖Z (R : ℂ)‖ : ℂ)) / (T : ℂ)
  refine ⟨g, ?_, ?_, ?_⟩
  · exact ((hh.comp hψdiff.differentiableOn hψmaps).add
      (differentiableOn_const _)).div (differentiableOn_const _) (fun _ _ => hTC)
  · intro ζ hζ
    have hw : ψ ζ ∈ Metric.ball (0 : ℂ) 1 := hψmaps hζ
    have hwc : starRingEnd ℂ (ψ ζ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      rwa [starRingEnd_apply, norm_star]
    have h1 : (L (ψ ζ)).re = Real.log ‖Z ζ‖ - Real.log ‖Z (R : ℂ)‖ := by
      have h' := (hLprop (ψ ζ) hw).2
      simpa only [F, hφψ, hF0] using h'
    have h2 : (L (starRingEnd ℂ (ψ ζ))).re =
        Real.log ‖Z (starRingEnd ℂ ζ)‖ - Real.log ‖Z (R : ℂ)‖ := by
      have h' := (hLprop (starRingEnd ℂ (ψ ζ)) hwc).2
      simpa only [F, hφconj, hφψ, hF0] using h'
    dsimp only [g, h]
    rw [div_ofReal_re, Complex.add_re, Complex.ofReal_re, div_ofReal_re,
      Complex.add_re, Complex.conj_re, h1, h2]
    ring
  · intro x hx hxR
    have hxball : (x : ℂ) ∈ Metric.ball (R : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hw : ψ (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hψmaps hxball
    have hψx : ψ (x : ℂ) = (((x - R) / R : ℝ) : ℂ) := by
      dsimp only [ψ]
      push_cast
      rfl
    have hwreal : starRingEnd ℂ (ψ (x : ℂ)) = ψ (x : ℂ) := by
      rw [hψx, Complex.conj_ofReal]
    have hadd : L (ψ (x : ℂ)) + starRingEnd ℂ (L (ψ (x : ℂ))) =
        ((L (ψ (x : ℂ))).re : ℂ) * ((2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.conj_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      · simp only [Complex.add_im, Complex.conj_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
    have hLre : (L (ψ (x : ℂ))).re = Real.log ‖Z (x : ℂ)‖ - Real.log ‖Z (R : ℂ)‖ := by
      have h' := (hLprop (ψ (x : ℂ)) hw).2
      simpa only [F, hφψ, hF0] using h'
    dsimp only [g, h]
    rw [hwreal, hadd, mul_div_cancel_right₀ _ h2ne, hLre]
    push_cast
    ring

/-- A local Borel--Carathéodory Lipschitz bound via the Cayley transform and the
Cauchy integral formula on the circle of radius `4 / 5`. -/
private lemma borel_caratheodory_small {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h0 : f 0 = 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (f z).re ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    ‖f w‖ ≤ 5 * M * ‖w‖ := by
  let h : ℂ → ℂ := fun z => f z / (((2 * M : ℝ) : ℂ) - f z)
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, ((2 * M : ℝ) : ℂ) - f z ≠ 0 := by
    intro z hz heq
    have hre0 : (((2 * M : ℝ) : ℂ) - f z).re = 0 := by rw [heq, Complex.zero_re]
    rw [Complex.sub_re, Complex.ofReal_re] at hre0
    linarith [hre z hz]
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf.div ((differentiableOn_const _).sub hf) hden_ne
  have hh0 : h 0 = 0 := by
    simp only [h, h0, zero_div]
  have hh_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := by
    intro z hz
    have hdenpos : 0 < ‖((2 * M : ℝ) : ℂ) - f z‖ := norm_pos_iff.mpr (hden_ne z hz)
    have hsq : ‖f z‖ ^ 2 ≤ ‖((2 * M : ℝ) : ℂ) - f z‖ ^ 2 := by
      rw [complex_norm_sq, complex_norm_sq, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hre z hz, hM]
    have hle : ‖f z‖ ≤ ‖((2 * M : ℝ) : ℂ) - f z‖ := by
      nlinarith [norm_nonneg (f z), norm_nonneg (((2 * M : ℝ) : ℂ) - f z)]
    dsimp only [h]
    rw [norm_div]
    exact (div_le_one hdenpos).mpr hle
  let r : ℝ := 4 / 5
  have hr : 0 < r := by norm_num [r]
  have hsub_closed : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hr] at hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [r] at hζ
    linarith
  have hsub_sphere : Metric.sphere (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [r] at hζ
    linarith
  have hwball : w ∈ Metric.ball (0 : ℂ) |r| := by
    rw [Metric.mem_ball, dist_zero_right, abs_of_pos hr]
    dsimp only [r]
    linarith
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) |r| := by
    rw [Metric.mem_ball, dist_self, abs_of_pos hr]
    exact hr
  have hh_cont_closed : ContinuousOn h (Metric.closedBall (0 : ℂ) |r|) :=
    hh.continuousOn.mono hsub_closed
  have hh_diff : ∀ ζ ∈ Metric.ball (0 : ℂ) |r| \ (∅ : Set ℂ), DifferentiableAt ℂ h ζ := by
    intro ζ hζ
    exact hh.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub_closed (Metric.ball_subset_closedBall hζ.1)))
  let g₁ : ℂ → ℂ := fun ζ => ((ζ - 0) / (ζ - w)) • h ζ
  let g₂ : ℂ → ℂ := fun ζ => ((ζ - 0) / (ζ - 0)) • h ζ
  have hmean_w : Real.circleAverage g₁ 0 r = h w :=
    circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable
      (s := (∅ : Set ℂ)) Set.countable_empty hh_cont_closed hh_diff hwball
  have hmean_0 : Real.circleAverage g₂ 0 r = h 0 :=
    circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable
      (s := (∅ : Set ℂ)) Set.countable_empty hh_cont_closed hh_diff h0ball
  have hden_w_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ζ - w ≠ 0 := by
    intro ζ hζ
    have hζr : ‖ζ‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
    have htri : ‖ζ‖ ≤ ‖ζ - w‖ + ‖w‖ := by
      calc ‖ζ‖ = ‖(ζ - w) + w‖ := by congr 1; ring
        _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
    dsimp only [r] at hζr
    exact norm_pos_iff.mp (by linarith)
  have hden_0_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ζ - (0 : ℂ) ≠ 0 := by
    intro ζ hζ
    have hζr : ‖ζ‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
    rw [sub_zero]
    exact norm_pos_iff.mp (by linarith)
  have hg₁_cont : ContinuousOn g₁ (Metric.sphere (0 : ℂ) r) :=
    ((continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hden_w_sph).smul
      (hh.continuousOn.mono hsub_sphere)
  have hg₂_cont : ContinuousOn g₂ (Metric.sphere (0 : ℂ) r) :=
    ((continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hden_0_sph).smul
      (hh.continuousOn.mono hsub_sphere)
  have hsub_avg : Real.circleAverage (fun ζ => g₁ ζ - g₂ ζ) 0 r = h w := by
    let F : Fin 2 → ℂ → ℂ := fun i ζ => if i = 0 then g₁ ζ else (-1 : ℝ) • g₂ ζ
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hF0 : F 0 = g₁ := by
      funext ζ
      simp [F]
    have hF1 : F 1 = fun ζ => (-1 : ℝ) • g₂ ζ := by
      funext ζ
      simp [F, h10]
    have hFint : ∀ i ∈ (Finset.univ : Finset (Fin 2)), CircleIntegrable (F i) 0 r := by
      intro i _
      by_cases hi : i = 0
      · rw [hi, hF0]
        exact ContinuousOn.circleIntegrable hr.le hg₁_cont
      · have hi1 : i = 1 := by
          apply Fin.ext
          have hlt := i.isLt
          have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
          change i.val = 1
          omega
        rw [hi1, hF1]
        have hneg : ContinuousOn (fun ζ => (-1 : ℝ) • g₂ ζ) (Metric.sphere (0 : ℂ) r) :=
          (continuous_const : Continuous (fun _ : ℂ => (-1 : ℝ))).continuousOn.smul hg₂_cont
        exact ContinuousOn.circleIntegrable hr.le hneg
    have hsum := Real.circleAverage_fun_sum hFint
    have hlhs : (fun ζ => ∑ i : Fin 2, F i ζ) = fun ζ => g₁ ζ - g₂ ζ := by
      funext ζ
      rw [Fin.sum_univ_two, hF0, hF1]
      simp only [neg_one_smul, sub_eq_add_neg]
    have hrhs : ∑ i : Fin 2, Real.circleAverage (F i) 0 r = h w := by
      rw [Fin.sum_univ_two, hF0, hF1,
        Real.circleAverage_fun_smul (a := (-1 : ℝ)) (f := g₂) (c := 0) (R := r),
        hmean_w, hmean_0, hh0, smul_zero, add_zero]
    rw [hlhs, hrhs] at hsum
    exact hsum
  have hhw_bound : ‖h w‖ ≤ (5 / 3 : ℝ) * ‖w‖ := by
    calc
      ‖h w‖ = ‖Real.circleAverage (fun ζ => g₁ ζ - g₂ ζ) 0 r‖ := by rw [hsub_avg]
      _ ≤ Real.circleAverage (fun ζ => ‖g₁ ζ - g₂ ζ‖) 0 r :=
        Real.norm_circleAverage_le_circleAverage_norm
      _ ≤ Real.circleAverage (fun _ : ℂ => (5 / 3 : ℝ) * ‖w‖) 0 r := by
        apply Real.circleAverage_mono
          (ContinuousOn.circleIntegrable hr.le (hg₁_cont.sub hg₂_cont).norm)
          (circleIntegrable_const _ 0 r)
        intro ζ hζ
        have hζr : ‖ζ‖ = r := by
          simpa only [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hζ
        have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
        have htri : ‖ζ‖ ≤ ‖ζ - w‖ + ‖w‖ := by
          calc ‖ζ‖ = ‖(ζ - w) + w‖ := by congr 1; ring
            _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
        have hζw_ge : (3 / 5 : ℝ) ≤ ‖ζ - w‖ := by
          dsimp only [r] at hζr
          linarith
        have hζw_ne : ζ - w ≠ 0 := norm_pos_iff.mp (by linarith)
        have hdiff_eq : g₁ ζ - g₂ ζ = (w / (ζ - w)) * h ζ := by
          dsimp only [g₁, g₂]
          simp only [sub_zero, smul_eq_mul, div_self hζ_ne, one_mul]
          field_simp [hζw_ne]
          ring
        have hζball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hζr]
          norm_num [r]
        change ‖g₁ ζ - g₂ ζ‖ ≤ (5 / 3 : ℝ) * ‖w‖
        rw [hdiff_eq, norm_mul, norm_div]
        have h1 : ‖w‖ / ‖ζ - w‖ ≤ (5 / 3 : ℝ) * ‖w‖ := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖ζ - w‖)]
          nlinarith [norm_nonneg w, hζw_ge]
        calc
          ‖w‖ / ‖ζ - w‖ * ‖h ζ‖ ≤ ((5 / 3 : ℝ) * ‖w‖) * 1 :=
            mul_le_mul h1 (hh_le_one ζ hζball) (norm_nonneg _) (by positivity)
          _ = (5 / 3 : ℝ) * ‖w‖ := mul_one _
      _ = (5 / 3 : ℝ) * ‖w‖ := by
        simp only [Real.circleAverage_def, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        field_simp [Real.pi_ne_zero] <;> ring
  have hwball1 : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hrel : f w * (1 + h w) = ((2 * M : ℝ) : ℂ) * h w := by
    dsimp only [h]
    have hd := hden_ne w hwball1
    field_simp [hd]
    ring
  have hnorm_eq : ‖f w‖ * ‖1 + h w‖ = (2 * M) * ‖h w‖ := by
    have hcongr := congr_arg norm hrel
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 2 * M by linarith)] at hcongr
    exact hcongr
  have hhw_third : ‖h w‖ ≤ 1 / 3 := by linarith
  have h1hw : (2 / 3 : ℝ) ≤ ‖1 + h w‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + h w‖ + ‖h w‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(1 + h w) - h w‖ := by congr 1; ring
        _ ≤ ‖1 + h w‖ + ‖h w‖ := norm_sub_le _ _
    linarith
  have h1 := mul_le_mul_of_nonneg_left h1hw (norm_nonneg (f w))
  have h2 := mul_le_mul_of_nonneg_left hhw_bound (show (0 : ℝ) ≤ 2 * M by linarith)
  linarith

/-- Convergence on a dense subset of `(0, ∞)` upgrades to convergence at every positive real
number under eventual local upper bounds on the real parts. -/
private lemma tendsto_positive_axis_of_dense {S : ℝ} {s : ℝ → ℝ}
    (hs : ∀ x y, |s x - s y| ≤ S * |x - y|)
    (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ x : ℝ, 0 < x →
      ∀ᶠ N in atTop, DifferentiableOn ℂ (g N) (Metric.ball (x : ℂ) (x / 2)))
    (hre : ∀ x : ℝ, 0 < x →
      ∀ᶠ N in atTop, ∀ ζ ∈ Metric.ball (x : ℂ) (x / 2), (g N ζ).re ≤ s ζ.re + 1)
    (hdense : ∀ x : ℝ, 0 < x → ∀ δ : ℝ, 0 < δ →
      ∃ y : ℝ, 0 < y ∧ |y - x| < δ ∧ Tendsto (fun N => g N (y : ℂ)) atTop (𝓝 (s y : ℂ))) :
    ∀ x : ℝ, 0 < x → Tendsto (fun N => g N (x : ℂ)) atTop (𝓝 (s x : ℂ)) := by
  have hS : 0 ≤ S := by
    have h01 : |s 1 - s 0| ≤ S := by
      simpa only [sub_zero, abs_one, mul_one] using hs 1 0
    exact (abs_nonneg _).trans h01
  intro x hx
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let M : ℝ := 2 * S * x + 3
  have hM : 0 < M := by dsimp only [M]; positivity
  let L : ℝ := 20 * M / x + S
  have hL : 0 < L := by dsimp only [L]; positivity
  let δ : ℝ := min (x / 20) (ε / (3 * L))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨y, _, hy_dist, hy_lim⟩ := hdense x hx δ hδ
  have hy20 : |y - x| < x / 20 := lt_of_lt_of_le hy_dist (min_le_left _ _)
  have hyε : |y - x| < ε / (3 * L) := lt_of_lt_of_le hy_dist (min_le_right _ _)
  let φ : ℂ → ℂ := fun u => (y : ℂ) + ((x / 4 : ℝ) : ℂ) * u
  have hφdiff : Differentiable ℂ φ :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (x : ℂ) (x / 2)) := by
    intro u hu
    have hu1 : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖φ u - (x : ℂ)‖ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖((x / 4 : ℝ) : ℂ) * u‖ := by
      calc
        ‖φ u - (x : ℂ)‖ = ‖((y : ℂ) - (x : ℂ)) + ((x / 4 : ℝ) : ℂ) * u‖ := by
          dsimp only [φ]; congr 1; ring
        _ ≤ ‖(y : ℂ) - (x : ℂ)‖ + ‖((x / 4 : ℝ) : ℂ) * u‖ := norm_add_le _ _
    have hyx : ‖(y : ℂ) - (x : ℂ)‖ = |y - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hxu : ‖((x / 4 : ℝ) : ℂ) * u‖ ≤ x / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x / 4)]
      nlinarith
    linarith
  have hyl : ∀ᶠ N in atTop, ‖g N (y : ℂ) - (s y : ℂ)‖ < min 1 (ε / 3) := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hy_lim (min 1 (ε / 3)) (by positivity)
    exact Filter.eventually_atTop.2
      ⟨N₁, fun N hN => by simpa only [dist_eq_norm] using hN₁ N hN⟩
  have hev : ∀ᶠ N in atTop, ‖g N (x : ℂ) - (s x : ℂ)‖ < ε := by
    filter_upwards [hdiff x hx, hre x hx, hyl] with N hNd hNre hNy
    let f : ℂ → ℂ := fun u => g N (φ u) - g N (y : ℂ)
    have hf : DifferentiableOn ℂ f (Metric.ball 0 1) :=
      (hNd.comp hφdiff.differentiableOn hφmaps).sub (differentiableOn_const _)
    have hf0 : f 0 = 0 := by simp [f, φ]
    have hfre : ∀ u ∈ Metric.ball (0 : ℂ) 1, (f u).re ≤ M := by
      intro u hu
      have hφu : φ u ∈ Metric.ball (x : ℂ) (x / 2) := hφmaps hu
      have hφdist : ‖φ u - (x : ℂ)‖ ≤ x / 2 :=
        (show ‖φ u - (x : ℂ)‖ < x / 2 by
          simpa only [Metric.mem_ball, dist_eq_norm] using hφu).le
      have hsφ : s (φ u).re ≤ s x + S * (x / 2) := by
        simpa only [Complex.ofReal_re] using rate_le_of_norm_sub_le hs hS hφdist
      have hgφ : (g N (φ u)).re ≤ s (φ u).re + 1 := hNre (φ u) hφu
      have hNy1 : ‖g N (y : ℂ) - (s y : ℂ)‖ < 1 := lt_of_lt_of_le hNy (min_le_left _ _)
      have hgy_re : s y - 1 < (g N (y : ℂ)).re := by
        have h1 : |(g N (y : ℂ)).re - s y| < 1 := by
          simpa only [Complex.sub_re, Complex.ofReal_re] using
            (Complex.abs_re_le_norm (g N (y : ℂ) - (s y : ℂ))).trans_lt hNy1
        linarith [(abs_lt.mp h1).1]
      have hsyx : s x - S * x ≤ s y := by
        have h1 : |s y - s x| ≤ S * |y - x| := hs y x
        have h2 : S * |y - x| ≤ S * x :=
          mul_le_mul_of_nonneg_left (by linarith) hS
        linarith [(abs_le.mp (h1.trans h2)).1]
      change (g N (φ u) - g N (y : ℂ)).re ≤ M
      rw [Complex.sub_re]
      dsimp only [M]
      linarith
    let w : ℂ := (((x - y) / (x / 4) : ℝ) : ℂ)
    have hw_norm : ‖w‖ = 4 * |y - x| / x := by
      dsimp only [w]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (show 0 < x / 4 by linarith), abs_sub_comm]
      field_simp [hx.ne']
    have hw_le : ‖w‖ ≤ 1 / 5 := by
      rw [hw_norm, div_le_iff₀ hx]
      linarith
    have hφw_eq : φ w = (x : ℂ) := by
      have he : y + (x / 4) * ((x - y) / (x / 4)) = x := by
        field_simp [hx.ne']
        ring
      dsimp only [φ, w]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, he]
    have hfg : ‖g N (x : ℂ) - g N (y : ℂ)‖ ≤ (20 * M / x) * |y - x| := by
      have hb := borel_caratheodory_small hM hf hf0 hfre hw_le
      have hfw : f w = g N (x : ℂ) - g N (y : ℂ) := by
        dsimp only [f]
        rw [hφw_eq]
      rw [hfw, hw_norm] at hb
      have heq : 5 * M * (4 * |y - x| / x) = (20 * M / x) * |y - x| := by ring
      linarith
    have hNyε : ‖g N (y : ℂ) - (s y : ℂ)‖ < ε / 3 := lt_of_lt_of_le hNy (min_le_right _ _)
    have hs_diff : ‖(s y : ℂ) - (s x : ℂ)‖ ≤ S * |y - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hs y x
    have hLx : L * |y - x| < ε / 3 := by
      have h1 := mul_lt_mul_of_pos_left hyε hL
      have h2 : L * (ε / (3 * L)) = ε / 3 := by field_simp [hL.ne']
      linarith
    have htri : ‖g N (x : ℂ) - (s x : ℂ)‖ ≤
        ‖g N (x : ℂ) - g N (y : ℂ)‖ + ‖g N (y : ℂ) - (s y : ℂ)‖ +
          ‖(s y : ℂ) - (s x : ℂ)‖ := by
      calc
        ‖g N (x : ℂ) - (s x : ℂ)‖ =
            ‖(g N (x : ℂ) - g N (y : ℂ)) + (g N (y : ℂ) - (s y : ℂ)) +
              ((s y : ℂ) - (s x : ℂ))‖ := by
          congr 1; ring
        _ ≤ ‖(g N (x : ℂ) - g N (y : ℂ)) + (g N (y : ℂ) - (s y : ℂ))‖ +
              ‖(s y : ℂ) - (s x : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖g N (x : ℂ) - g N (y : ℂ)‖ + ‖g N (y : ℂ) - (s y : ℂ)‖ +
              ‖(s y : ℂ) - (s x : ℂ)‖ := by
          linarith [norm_add_le (g N (x : ℂ) - g N (y : ℂ)) (g N (y : ℂ) - (s y : ℂ))]
    have hLx' : (20 * M / x) * |y - x| + S * |y - x| = L * |y - x| := by
      dsimp only [L]; ring
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  exact ⟨N₀, fun N hN => by simpa only [dist_eq_norm] using hN₀ N hN⟩

/-- Shifting a natural-number index tends to infinity. -/
private lemma tendsto_shift_atTop (N₀ : ℕ) :
    Tendsto (fun n : ℕ => n + N₀) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  omega

/-- Convergence of a shifted sequence implies convergence of the original sequence. -/
private lemma tendsto_of_tendsto_shift {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {l : α} (N₀ : ℕ)
    (h : Tendsto (fun n => u (n + N₀)) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M + N₀, fun n hn => ?_⟩
  have hsub : n - N₀ + N₀ = n := by omega
  have hge : M ≤ n - N₀ := by omega
  simpa only [hsub] using hM (n - N₀) hge

/-- Every point in the right half-plane lies in a real-centered open disc compactly
contained in the right half-plane. -/
private lemma right_subset_disc {ζ : ℂ} (hζ : ζ ∈ right) :
    ∃ R r : ℝ, 0 < r ∧ r < R ∧ ζ ∈ Metric.ball (R : ℂ) r := by
  have hζre : 0 < ζ.re := hζ
  let δ : ℝ := ζ.re / 2
  let R : ℝ := (‖ζ‖ ^ 2 + 1) / ζ.re + ζ.re
  let r : ℝ := R - δ
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hr0 : 0 < r := by
    dsimp only [r, R, δ]
    have h1 : 0 < (‖ζ‖ ^ 2 + 1) / ζ.re := by positivity
    linarith
  have hrR : r < R := by dsimp only [r]; linarith
  refine ⟨R, r, hr0, hrR, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hRre : R * ζ.re = ‖ζ‖ ^ 2 + 1 + ζ.re ^ 2 := by
    dsimp only [R]
    field_simp [hζre.ne']
  have hsq : ‖ζ - (R : ℂ)‖ ^ 2 < r ^ 2 := by
    have hnormζ := complex_norm_sq ζ
    have hnormdiff := complex_norm_sq (ζ - (R : ℂ))
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hnormdiff
    have h1 : ‖ζ - (R : ℂ)‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * (R * ζ.re) + R ^ 2 := by
      rw [hnormdiff, hnormζ]
      ring
    have h2 : r ^ 2 = R ^ 2 - R * ζ.re + δ ^ 2 := by
      dsimp only [r, δ]
      ring
    rw [h1, h2, hRre]
    linarith [sq_nonneg ζ.re, sq_nonneg δ]
  nlinarith [norm_nonneg (ζ - (R : ℂ))]

/-- Vitali-type convergence on a real-centered disc compactly contained in the right half-plane. -/
private lemma disc_limit_on_compact_subdisc {s : ℝ → ℝ}
    (g : ℕ → ℂ → ℂ) {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (g N) (Metric.ball (R : ℂ) r))
    (hre : ∃ M : ℝ, ∀ᶠ N in atTop, ∀ ζ ∈ Metric.ball (R : ℂ) r, (g N ζ).re ≤ M)
    (haxis : ∀ x : ℝ, 0 < x → Tendsto (fun N => g N (x : ℂ)) atTop (𝓝 (s x : ℂ))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (R : ℂ) r) ∧
      ∀ ζ ∈ Metric.ball (R : ℂ) r, Tendsto (fun N => g N ζ) atTop (𝓝 (G ζ)) := by
  obtain ⟨M₀, hM₀⟩ := hre
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hdiff.and hM₀)
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hbase : Tendsto (fun n => g (n + N₀) (R : ℂ)) atTop (𝓝 (s R : ℂ)) :=
    (haxis R hR0).comp (tendsto_shift_atTop N₀)
  have hbase_re : Tendsto (fun n => (g (n + N₀) (R : ℂ)).re) atTop (𝓝 (s R)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hbase
  obtain ⟨L, hL⟩ := hbase_re.bddBelow_range
  let φ : ℂ → ℂ := fun w => (R : ℂ) + (r : ℂ) * w
  have hφdiff : Differentiable ℂ φ :=
    (differentiable_const (R : ℂ)).add ((differentiable_const (r : ℂ)).mul differentiable_id)
  have hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (R : ℂ) r) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [φ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith
  let f : ℕ → ℂ → ℂ := fun n w => g (n + N₀) (φ w) - g (n + N₀) (R : ℂ)
  have hf : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 1) := by
    intro n
    exact ((hN₀ (n + N₀) (by omega)).1.comp hφdiff.differentiableOn hφmaps).sub
      (differentiableOn_const _)
  have hf0 : ∀ n, f n 0 = 0 := by
    intro n
    simp [f, φ]
  let M : ℝ := |M₀| + |L| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hfre : ∀ n, ∀ w ∈ Metric.ball (0 : ℂ) 1, (f n w).re ≤ M := by
    intro n w hw
    have h1 := (hN₀ (n + N₀) (by omega)).2 (φ w) (hφmaps hw)
    have h2 : L ≤ (g (n + N₀) (R : ℂ)).re := hL (Set.mem_range_self n)
    change (g (n + N₀) (φ w) - g (n + N₀) (R : ℂ)).re ≤ M
    rw [Complex.sub_re]
    dsimp only [M]
    linarith [le_abs_self M₀, neg_le_abs L]
  have hflim : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ l : ℂ, Tendsto (fun n => f n (t : ℂ)) atTop (𝓝 l) := by
    intro t ht _
    have hxt : 0 < R + r * t := by positivity
    refine ⟨(s (R + r * t) : ℂ) - (s R : ℂ), ?_⟩
    have hφt : φ (t : ℂ) = ((R + r * t : ℝ) : ℂ) := by
      simp only [φ, Complex.ofReal_add, Complex.ofReal_mul]
    have hconv := ((haxis (R + r * t) hxt).comp (tendsto_shift_atTop N₀)).sub hbase
    simpa only [f, hφt, Function.comp_def] using hconv
  obtain ⟨F, hF, hFlim⟩ := HeisenbergDyson.Disc.holomorphic_limit hM hf hf0 hfre hflim
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  let ψ : ℂ → ℂ := fun ζ => (ζ - (R : ℂ)) / (r : ℂ)
  have hψdiff : Differentiable ℂ ψ :=
    (differentiable_id.sub (differentiable_const (R : ℂ))).div
      (differentiable_const (r : ℂ)) (fun _ => hrC)
  have hψmaps : Set.MapsTo ψ (Metric.ball (R : ℂ) r) (Metric.ball 0 1) := by
    intro ζ hζ
    have hζr : ‖ζ - (R : ℂ)‖ < r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ψ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact (div_lt_one hr0).mpr hζr
  have hφψ (ζ : ℂ) : φ (ψ ζ) = ζ := by
    dsimp only [φ, ψ]
    field_simp [hrC]
    ring
  let G : ℂ → ℂ := fun ζ => F (ψ ζ) + (s R : ℂ)
  refine ⟨G, (hF.comp hψdiff.differentiableOn hψmaps).add (differentiableOn_const _), ?_⟩
  intro ζ hζ
  apply tendsto_of_tendsto_shift N₀
  have hsum := (hFlim (ψ ζ) (hψmaps hζ)).add hbase
  have hfun : (fun n => f n (ψ ζ) + g (n + N₀) (R : ℂ)) = fun n => g (n + N₀) ζ := by
    funext n
    simp only [f, hφψ, sub_add_cancel]
  simpa only [hfun, G] using hsum

/-- Gluing the local disc limits yields a holomorphic limit on the entire right half-plane. -/
private lemma holomorphic_limit_right_half_plane {s : ℝ → ℝ}
    (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ R r : ℝ, 0 < r → r < R →
      ∀ᶠ N in atTop, DifferentiableOn ℂ (g N) (Metric.ball (R : ℂ) r))
    (hre : ∀ R r : ℝ, 0 < r → r < R →
      ∃ M : ℝ, ∀ᶠ N in atTop, ∀ ζ ∈ Metric.ball (R : ℂ) r, (g N ζ).re ≤ M)
    (haxis : ∀ x : ℝ, 0 < x → Tendsto (fun N => g N (x : ℂ)) atTop (𝓝 (s x : ℂ))) :
    ∃ gLim : ℂ → ℂ, DifferentiableOn ℂ gLim right ∧
      ∀ ζ ∈ right, Tendsto (fun N => g N ζ) atTop (𝓝 (gLim ζ)) := by
  have hlim_ex : ∀ ζ ∈ right, ∃ l : ℂ, Tendsto (fun N => g N ζ) atTop (𝓝 l) := by
    intro ζ hζ
    obtain ⟨R, r, hr0, hrR, hζball⟩ := right_subset_disc hζ
    obtain ⟨G, _, hGlim⟩ :=
      disc_limit_on_compact_subdisc g hr0 hrR (hdiff R r hr0 hrR) (hre R r hr0 hrR) haxis
    exact ⟨G ζ, hGlim ζ hζball⟩
  let gLim : ℂ → ℂ := fun ζ =>
    if h : ζ ∈ right then Classical.choose (hlim_ex ζ h) else 0
  have hgLim_tendsto : ∀ ζ ∈ right, Tendsto (fun N => g N ζ) atTop (𝓝 (gLim ζ)) := by
    intro ζ hζ
    simp only [gLim, dif_pos hζ]
    exact Classical.choose_spec (hlim_ex ζ hζ)
  refine ⟨gLim, ?_, hgLim_tendsto⟩
  intro ζ hζ
  obtain ⟨R, r, hr0, hrR, hζball⟩ := right_subset_disc hζ
  obtain ⟨G, hG, hGlim⟩ :=
    disc_limit_on_compact_subdisc g hr0 hrR (hdiff R r hr0 hrR) (hre R r hr0 hrR) haxis
  have heq : ∀ z ∈ Metric.ball (R : ℂ) r, gLim z = G z := by
    intro z hz
    have hzre : z ∈ right := by
      have hzdist : ‖z - (R : ℂ)‖ < r := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz
      have hdre : |z.re - R| < r := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using
          (Complex.abs_re_le_norm (z - (R : ℂ))).trans_lt hzdist
      change 0 < z.re
      linarith [(abs_lt.mp hdre).1]
    exact tendsto_nhds_unique (hgLim_tendsto z hzre) (hGlim z hz)
  have hG_at : DifferentiableAt ℂ G ζ :=
    hG.differentiableAt (Metric.isOpen_ball.mem_nhds hζball)
  have hev : gLim =ᶠ[𝓝 ζ] G :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hζball) heq
  exact (hG_at.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Integer square-root recovery for our elementary pairing of natural numbers. -/
private lemma sqrt_sq_add {s a : ℕ} (ha : a ≤ s) : Nat.sqrt (s * s + a) = s := by
  set t := Nat.sqrt (s * s + a)
  have h1 : t * t ≤ s * s + a := Nat.sqrt_le (s * s + a)
  have h2 : s * s + a < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (s * s + a)
  have hle : t ≤ s := by
    by_contra h
    have hs1 : s + 1 ≤ t := by omega
    nlinarith
  have hge : s ≤ t := by
    by_contra h
    have ht1 : t + 1 ≤ s := by omega
    nlinarith
  omega

/-- An explicit enumeration of all positive rational numbers. -/
private def posRatEnum (n : ℕ) : ℝ :=
  let s := Nat.sqrt n
  let a := n - s * s
  let b := s - a
  ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)

private lemma posRatEnum_pos (n : ℕ) : 0 < posRatEnum n := by
  dsimp only [posRatEnum]
  positivity

private lemma posRatEnum_le (n : ℕ) : posRatEnum n ≤ (n : ℝ) + 1 := by
  dsimp only [posRatEnum]
  set s := Nat.sqrt n
  set a := n - s * s
  set b := s - a
  have ha : a ≤ n := Nat.sub_le n (s * s)
  have haR : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right ha 1
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le b)
  rw [div_le_iff₀ (show (0 : ℝ) < ((b + 1 : ℕ) : ℝ) by positivity)]
  nlinarith

private lemma posRatEnum_pair (a b : ℕ) :
    posRatEnum ((a + b) * (a + b) + a) = ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := by
  dsimp only [posRatEnum]
  rw [sqrt_sq_add (Nat.le_add_right a b), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- The enumerated positive rationals are dense in `(0, ∞)`. -/
private lemma posRatEnum_dense (x : ℝ) (hx : 0 < x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, |posRatEnum n - x| < δ := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / δ)
  have hbpos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have hb1 : 1 / δ < ((b + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h1 := (div_lt_iff₀ hδ).mp hb1
  let a : ℕ := Nat.floor (x * ((b + 1 : ℕ) : ℝ))
  have ha_le : (a : ℝ) ≤ x * ((b + 1 : ℕ) : ℝ) :=
    Nat.floor_le (by positivity)
  have ha_lt : x * ((b + 1 : ℕ) : ℝ) < (a : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  refine ⟨(a + b) * (a + b) + a, ?_⟩
  rw [posRatEnum_pair]
  have hnum_pos : 0 < ((a + 1 : ℕ) : ℝ) - x * ((b + 1 : ℕ) : ℝ) := by
    push_cast at ha_lt ⊢
    linarith
  have hnum_le : ((a + 1 : ℕ) : ℝ) - x * ((b + 1 : ℕ) : ℝ) ≤ 1 := by
    push_cast at ha_le ⊢
    linarith
  have hsub :
      ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) - x =
        (((a + 1 : ℕ) : ℝ) - x * ((b + 1 : ℕ) : ℝ)) / ((b + 1 : ℕ) : ℝ) := by
    field_simp [hbpos.ne']
  rw [hsub, abs_of_pos (div_pos hnum_pos hbpos), div_lt_iff₀ hbpos]
  linarith

/-- Any compactly contained real-centered subdisc eventually lies inside both
the expanding disc `ball (N + 1) (N + 1)` and the compact region `(N + 1)⁻¹ ≤ Re ζ, ‖ζ‖ ≤ N + 1`. -/
private lemma subdisc_eventually_in_region {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ ζ ∈ Metric.ball (R : ℂ) r,
      ζ ∈ Metric.ball ((((N : ℝ) + 1) : ℝ) : ℂ) ((N : ℝ) + 1) ∧
      ((N : ℝ) + 1)⁻¹ ≤ ζ.re ∧
      ‖ζ‖ ≤ (N : ℝ) + 1 := by
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hRr : 0 < R - r := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (R + r) (R - r)⁻¹)
  refine ⟨N₀, fun N hN ζ hζ => ?_⟩
  have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_sum : R + r < (N : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ (by linarith))
  have hN_inv : (R - r)⁻¹ < (N : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (by linarith))
  have hζr : ‖ζ - (R : ℂ)‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hζ
  have hdist_N : ‖ζ - ((((N : ℝ) + 1) : ℝ) : ℂ)‖ < (N : ℝ) + 1 := by
    have htri : ‖ζ - ((((N : ℝ) + 1) : ℝ) : ℂ)‖ ≤
        ‖ζ - (R : ℂ)‖ + ‖(R : ℂ) - ((((N : ℝ) + 1) : ℝ) : ℂ)‖ := by
      calc
        ‖ζ - ((((N : ℝ) + 1) : ℝ) : ℂ)‖ =
            ‖(ζ - (R : ℂ)) + ((R : ℂ) - ((((N : ℝ) + 1) : ℝ) : ℂ))‖ := by
          congr 1; ring
        _ ≤ ‖ζ - (R : ℂ)‖ + ‖(R : ℂ) - ((((N : ℝ) + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
    have hRN : ‖(R : ℂ) - ((((N : ℝ) + 1) : ℝ) : ℂ)‖ = (N : ℝ) + 1 - R := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    linarith
  have hdre : |ζ.re - R| < r := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (ζ - (R : ℂ))).trans_lt hζr
  have hζre_gt : R - r < ζ.re := by linarith [(abs_lt.mp hdre).1]
  have hinv_le : ((N : ℝ) + 1)⁻¹ ≤ R - r := by
    have h1 := one_div_le_one_div_of_le (show 0 < (R - r)⁻¹ by positivity) hN_inv.le
    simpa only [one_div, inv_inv] using h1
  have hnorm_le : ‖ζ‖ ≤ (N : ℝ) + 1 := by
    have htri : ‖ζ‖ ≤ ‖ζ - (R : ℂ)‖ + ‖(R : ℂ)‖ := by
      calc
        ‖ζ‖ = ‖(ζ - (R : ℂ)) + (R : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ ‖ζ - (R : ℂ)‖ + ‖(R : ℂ)‖ := norm_add_le _ _
    have hRnorm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    linarith
  exact ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hdist_N,
    hinv_le.trans hζre_gt.le, hnorm_le⟩

/-- Constructing the sequence of symmetrized disc logarithms `g N` with uniform upper
real-part bounds on the compact region and `3 / (N + 1)` accuracy on the first `N + 1` rationals. -/
private lemma exists_good_disc_log_seq {s : ℝ → ℝ}
    (hselect : ∀ (K : ℝ) (p : Finset ℝ) (ε η T₀ : ℝ),
      1 ≤ K → (∀ x ∈ p, 0 < x) →
      (∀ x ∈ p, K⁻¹ ≤ x ∧ |x| ≤ K) →
      0 < ε → 4 * ε < η →
        ∃ (T : ℝ) (Z : ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
          Differentiable ℂ Z ∧ (∀ ζ, 0 < ζ.re → Z ζ ≠ 0) ∧
          (∀ ζ : ℂ, K⁻¹ ≤ ζ.re → ‖ζ‖ ≤ K →
            ‖Z ζ‖ ^ 2 < Real.exp (T * (2 * s ζ.re + 2 * η))) ∧
          ∀ x ∈ p,
            s x - ((p.card : ℝ) * η + ε / 2 + Real.log 2 / (2 * T)) ≤
                Real.log ‖Z (x : ℂ)‖ / T ∧
              Real.log ‖Z (x : ℂ)‖ / T ≤ s x + η) :
    ∃ g : ℕ → ℂ → ℂ, ∀ N : ℕ,
      DifferentiableOn ℂ (g N) (Metric.ball ((((N : ℝ) + 1) : ℝ) : ℂ) ((N : ℝ) + 1)) ∧
      (∀ ζ ∈ Metric.ball ((((N : ℝ) + 1) : ℝ) : ℂ) ((N : ℝ) + 1),
        ((N : ℝ) + 1)⁻¹ ≤ ζ.re → ‖ζ‖ ≤ (N : ℝ) + 1 →
        (g N ζ).re ≤ s ζ.re + 1 / (((N : ℝ) + 1) ^ 2)) ∧
      (∀ j ≤ N,
        ‖g N (posRatEnum j : ℂ) - (s (posRatEnum j) : ℂ)‖ ≤ 3 / ((N : ℝ) + 1)) := by
  have hstep : ∀ N : ℕ, ∃ gN : ℂ → ℂ,
      DifferentiableOn ℂ gN (Metric.ball ((((N : ℝ) + 1) : ℝ) : ℂ) ((N : ℝ) + 1)) ∧
      (∀ ζ ∈ Metric.ball ((((N : ℝ) + 1) : ℝ) : ℂ) ((N : ℝ) + 1),
        ((N : ℝ) + 1)⁻¹ ≤ ζ.re → ‖ζ‖ ≤ (N : ℝ) + 1 →
        (gN ζ).re ≤ s ζ.re + 1 / (((N : ℝ) + 1) ^ 2)) ∧
      (∀ j ≤ N,
        ‖gN (posRatEnum j : ℂ) - (s (posRatEnum j) : ℂ)‖ ≤ 3 / ((N : ℝ) + 1)) := by
    intro N
    let n : ℝ := (N : ℝ) + 1
    have hn1 : 1 ≤ n := by dsimp only [n]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hn0 : 0 < n := by linarith
    let p : Finset ℝ := (Finset.range (N + 1)).image posRatEnum
    let K : ℝ := n + ∑ j ∈ Finset.range (N + 1), (posRatEnum j + (posRatEnum j)⁻¹)
    let η : ℝ := 1 / (n ^ 2)
    let ε : ℝ := η / 8
    let T₀ : ℝ := n ^ 2
    have hsum_nn :
        0 ≤ ∑ j ∈ Finset.range (N + 1), (posRatEnum j + (posRatEnum j)⁻¹) :=
      Finset.sum_nonneg fun j _ => by have := posRatEnum_pos j; positivity
    have hK_ge_n : n ≤ K := by dsimp only [K]; linarith
    have hK1 : 1 ≤ K := hn1.trans hK_ge_n
    have hp_pos : ∀ x ∈ p, 0 < x := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact posRatEnum_pos j
    have hp_reg : ∀ x ∈ p, K⁻¹ ≤ x ∧ |x| ≤ K := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hxj : 0 < posRatEnum j := posRatEnum_pos j
      have hterm : ∀ i ∈ Finset.range (N + 1),
          (0 : ℝ) ≤ posRatEnum i + (posRatEnum i)⁻¹ := by
        intro i _
        have hi := posRatEnum_pos i
        positivity
      have hsingle : posRatEnum j + (posRatEnum j)⁻¹ ≤
          ∑ i ∈ Finset.range (N + 1), (posRatEnum i + (posRatEnum i)⁻¹) :=
        Finset.single_le_sum hterm hj
      have hleK : posRatEnum j ≤ K := by
        have : 0 < (posRatEnum j)⁻¹ := by positivity
        dsimp only [K]; linarith
      have hinvK : (posRatEnum j)⁻¹ ≤ K := by
        dsimp only [K]; linarith
      refine ⟨?_, by rwa [abs_of_pos hxj]⟩
      have h1 := one_div_le_one_div_of_le (show 0 < (posRatEnum j)⁻¹ by positivity) hinvK
      simpa only [one_div, inv_inv] using h1
    have hηpos : 0 < η := by dsimp only [η]; positivity
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    have hηε : 4 * ε < η := by dsimp only [ε]; linarith
    obtain ⟨T, Z, hT₀, hT, hZ, hzero, hbound, hpts⟩ :=
      hselect K p ε η T₀ hK1 hp_pos hp_reg hεpos hηε
    obtain ⟨gN, hgdiff, hgre, hgreal⟩ :=
      exists_symmetric_disc_log hZ hzero hT hn0
    refine ⟨gN, hgdiff, ?_, ?_⟩
    · intro ζ hζ hζre_n hζnorm_n
      have hKinv : K⁻¹ ≤ n⁻¹ := by
        have h1 := one_div_le_one_div_of_le hn0 hK_ge_n
        simpa only [one_div] using h1
      have hζre : K⁻¹ ≤ ζ.re := hKinv.trans hζre_n
      have hζnorm : ‖ζ‖ ≤ K := hζnorm_n.trans hK_ge_n
      have hζpos : 0 < ζ.re := lt_of_lt_of_le (by positivity) hζre
      have hb1 : Real.log ‖Z ζ‖ / T ≤ s ζ.re + η :=
        log_div_le_of_sq_lt_exp hT (norm_pos_iff.mpr (hzero ζ hζpos))
          (hbound ζ hζre hζnorm)
      have hconj_re : K⁻¹ ≤ (starRingEnd ℂ ζ).re := by rwa [Complex.conj_re]
      have hconj_norm : ‖starRingEnd ℂ ζ‖ ≤ K := by rwa [starRingEnd_apply, norm_star]
      have hconj_pos : 0 < (starRingEnd ℂ ζ).re := by rwa [Complex.conj_re]
      have hb2 : Real.log ‖Z (starRingEnd ℂ ζ)‖ / T ≤ s ζ.re + η := by
        have h' := log_div_le_of_sq_lt_exp hT
          (norm_pos_iff.mpr (hzero (starRingEnd ℂ ζ) hconj_pos))
          (hbound (starRingEnd ℂ ζ) hconj_re hconj_norm)
        simpa only [Complex.conj_re] using h'
      rw [hgre ζ hζ]
      have hsplit : (Real.log ‖Z ζ‖ + Real.log ‖Z (starRingEnd ℂ ζ)‖) / (2 * T) =
          (Real.log ‖Z ζ‖ / T + Real.log ‖Z (starRingEnd ℂ ζ)‖ / T) / 2 := by
        ring
      rw [hsplit]
      dsimp only [η] at hb1 hb2
      linarith
    · intro j hj
      have hj_range : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hx_mem : posRatEnum j ∈ p := Finset.mem_image.mpr ⟨j, hj_range, rfl⟩
      have hx_pos : 0 < posRatEnum j := posRatEnum_pos j
      have hjN : (j : ℝ) + 1 ≤ n := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hj 1
        simpa only [n, Nat.cast_add, Nat.cast_one] using h1
      have hx_lt : posRatEnum j < 2 * n := by
        have hle := posRatEnum_le j
        linarith
      rw [hgreal (posRatEnum j) hx_pos hx_lt, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      obtain ⟨hlo, hhi⟩ := hpts (posRatEnum j) hx_mem
      have hpcard : (p.card : ℝ) ≤ n := by
        have hc : p.card ≤ N + 1 := Finset.card_image_le.trans (by rw [Finset.card_range])
        have hcR : (p.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hc
        simpa only [n, Nat.cast_add, Nat.cast_one] using hcR
      have hη_le : η ≤ 1 / n := by
        dsimp only [η]
        rw [div_le_iff₀ (by positivity : 0 < n ^ 2)]
        have hmul : (1 / n) * n ^ 2 = n := by field_simp [hn0.ne']
        rw [hmul]
        exact hn1
      have h1 : (p.card : ℝ) * η ≤ 1 / n := by
        dsimp only [η]
        rw [le_div_iff₀ hn0]
        have hmul : (p.card : ℝ) * (1 / n ^ 2) * n = (p.card : ℝ) / n := by
          field_simp [hn0.ne']
        rw [hmul, div_le_iff₀ hn0]
        linarith
      have h2 : ε / 2 ≤ 1 / n := by
        dsimp only [ε, η]
        rw [le_div_iff₀ hn0]
        have hmul : 1 / n ^ 2 / 8 / 2 * n = 1 / (16 * n) := by
          field_simp [hn0.ne']
          ring
        rw [hmul, div_le_iff₀ (by positivity : 0 < 16 * n)]
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa only [Real.log_exp] using Real.log_le_log (by norm_num) h2e
      have h3 : Real.log 2 / (2 * T) ≤ 1 / n := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * T)]
        have hmul : (1 / n) * (2 * T) = 2 * T / n := by ring
        rw [hmul, le_div_iff₀ hn0]
        dsimp only [T₀] at hT₀
        nlinarith [hlog2, hn1, hT₀]
      have hthree : 1 / n + 1 / n + 1 / n = 3 / n := by ring
      constructor <;> linarith
  exact ⟨fun N => Classical.choose (hstep N), fun N => Classical.choose_spec (hstep N)⟩

/-- The analytic step after extracting the individual logarithmic rate bounds.
Only finite sets contained in the compact region are needed. -/
private lemma holomorphic_rate_of_log_samples {S : ℝ} {s : ℝ → ℝ}
    (hs : ∀ x y, |s x - s y| ≤ S * |x - y|)
    (hselect : ∀ (K : ℝ) (p : Finset ℝ) (ε η T₀ : ℝ),
      1 ≤ K → (∀ x ∈ p, 0 < x) →
      (∀ x ∈ p, K⁻¹ ≤ x ∧ |x| ≤ K) →
      0 < ε → 4 * ε < η →
        ∃ (T : ℝ) (Z : ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
          Differentiable ℂ Z ∧ (∀ ζ, 0 < ζ.re → Z ζ ≠ 0) ∧
          (∀ ζ : ℂ, K⁻¹ ≤ ζ.re → ‖ζ‖ ≤ K →
            ‖Z ζ‖ ^ 2 < Real.exp (T * (2 * s ζ.re + 2 * η))) ∧
          ∀ x ∈ p,
            s x - ((p.card : ℝ) * η + ε / 2 + Real.log 2 / (2 * T)) ≤
                Real.log ‖Z (x : ℂ)‖ / T ∧
              Real.log ‖Z (x : ℂ)‖ / T ≤ s x + η) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g right ∧
      (∀ x : ℝ, 0 < x → g x = (s x : ℂ)) ∧
      ∀ ζ ∈ right, (g ζ).re ≤ s ζ.re := by
  have hS : 0 ≤ S := by
    have h01 : |s 1 - s 0| ≤ S := by
      simpa only [sub_zero, abs_one, mul_one] using hs 1 0
    exact (abs_nonneg _).trans h01
  obtain ⟨g, hg⟩ := exists_good_disc_log_seq hselect
  have hdiff_sub : ∀ R r : ℝ, 0 < r → r < R →
      ∀ᶠ N in atTop, DifferentiableOn ℂ (g N) (Metric.ball (R : ℂ) r) := by
    intro R r hr0 hrR
    obtain ⟨N₀, hN₀⟩ := subdisc_eventually_in_region hr0 hrR
    refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
    exact (hg N).1.mono (fun ζ hζ => (hN₀ N hN ζ hζ).1)
  have hre_sub : ∀ R r : ℝ, 0 < r → r < R →
      ∀ᶠ N in atTop, ∀ ζ ∈ Metric.ball (R : ℂ) r,
        (g N ζ).re ≤ s ζ.re + 1 / (((N : ℝ) + 1) ^ 2) := by
    intro R r hr0 hrR
    obtain ⟨N₀, hN₀⟩ := subdisc_eventually_in_region hr0 hrR
    refine Filter.eventually_atTop.2 ⟨N₀, fun N hN ζ hζ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN₀ N hN ζ hζ
    exact (hg N).2.1 ζ h1 h2 h3
  have hre_bound : ∀ R r : ℝ, 0 < r → r < R →
      ∃ M : ℝ, ∀ᶠ N in atTop, ∀ ζ ∈ Metric.ball (R : ℂ) r, (g N ζ).re ≤ M := by
    intro R r hr0 hrR
    refine ⟨s R + S * r + 1, ?_⟩
    filter_upwards [hre_sub R r hr0 hrR] with N hN ζ hζ
    have hζr : ‖ζ - (R : ℂ)‖ ≤ r :=
      (show ‖ζ - (R : ℂ)‖ < r by
        simpa only [Metric.mem_ball, dist_eq_norm] using hζ).le
    have hsζ : s ζ.re ≤ s R + S * r := by
      simpa only [Complex.ofReal_re] using rate_le_of_norm_sub_le hs hS hζr
    have hinv1 : 1 / (((N : ℝ) + 1) ^ 2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [hN ζ hζ]
  have haxis : ∀ x : ℝ, 0 < x →
      Tendsto (fun N => g N (x : ℂ)) atTop (𝓝 (s x : ℂ)) := by
    apply tendsto_positive_axis_of_dense hs g
    · intro x hx
      exact hdiff_sub x (x / 2) (by linarith) (by linarith)
    · intro x hx
      filter_upwards [hre_sub x (x / 2) (by linarith) (by linarith)] with N hN ζ hζ
      have hinv1 : 1 / (((N : ℝ) + 1) ^ 2) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      linarith [hN ζ hζ]
    · intro x hx δ hδ
      obtain ⟨j, hj⟩ := posRatEnum_dense x hx δ hδ
      refine ⟨posRatEnum j, posRatEnum_pos j, hj, Metric.tendsto_atTop.2 ?_⟩
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
      refine ⟨max j M, fun N hN => ?_⟩
      have hle := (hg N).2.2 j (le_trans (le_max_left j M) hN)
      have hNM : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right j M) hN
      have h3 : 3 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hε).mp hM
        nlinarith
      rw [dist_eq_norm]
      exact hle.trans_lt h3
  obtain ⟨gLim, hgLim_diff, hgLim_lim⟩ :=
    holomorphic_limit_right_half_plane g hdiff_sub hre_bound haxis
  refine ⟨gLim, hgLim_diff, ?_, ?_⟩
  · intro x hx
    exact tendsto_nhds_unique
      (hgLim_lim (x : ℂ) (by simpa only [right, Set.mem_setOf_eq, Complex.ofReal_re] using hx))
      (haxis x hx)
  · intro ζ hζ
    obtain ⟨R, r, hr0, hrR, hζball⟩ := right_subset_disc hζ
    have hlim_re : Tendsto (fun N => (g N ζ).re) atTop (𝓝 (gLim ζ).re) :=
      (Complex.continuous_re.tendsto _).comp (hgLim_lim ζ hζ)
    have hev : ∀ᶠ N in atTop, (g N ζ).re ≤ s ζ.re + 1 / (((N : ℝ) + 1) ^ 2) := by
      filter_upwards [hre_sub R r hr0 hrR] with N hN
      exact hN ζ hζball
    by_contra hlt
    push_neg at hlt
    let δ : ℝ := ((gLim ζ).re - s ζ.re) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hgt : ∀ᶠ N in atTop, s ζ.re + δ < (g N ζ).re :=
      (tendsto_order.1 hlim_re).1 (s ζ.re + δ) (by dsimp only [δ]; linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    have hsmall : ∀ᶠ (N : ℕ) in atTop, 1 / (((N : ℝ) + 1) ^ 2) < δ := by
      filter_upwards [eventually_ge_atTop M] with N hN
      have hNM : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hδ).mp hM
      have hsq : (M : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      calc
        (1 : ℝ) < (M : ℝ) * δ := h1
        _ ≤ ((N : ℝ) + 1) ^ 2 * δ := mul_le_mul_of_nonneg_right hsq hδ.le
        _ = δ * ((N : ℝ) + 1) ^ 2 := mul_comm _ _
    rcases ((hgt.and hev).and hsmall).exists with ⟨N, ⟨h1, h2⟩, h3⟩
    linarith

/-- The remaining deterministic analytic step: compactly controlled zero-free
samples with the lower product bounds yield the holomorphic rate. -/
private lemma holomorphic_rate_of_compact_samples {S : ℝ} {s : ℝ → ℝ}
    (hs : ∀ x y, |s x - s y| ≤ S * |x - y|)
    (hselect : ∀ (K : ℝ) (p : Finset ℝ) (ε η T₀ : ℝ),
      1 ≤ K → (∀ x ∈ p, 0 < x) → 0 < ε → 4 * ε < η →
        ∃ (T : ℝ) (Z : ℂ → ℂ), T₀ ≤ T ∧ 0 < T ∧
          Differentiable ℂ Z ∧ (∀ ζ, 0 < ζ.re → Z ζ ≠ 0) ∧
          Real.exp (T * (2 * ∑ x ∈ p, s x - ε)) / 2 ≤
            ∏ x ∈ p, ‖Z x‖ ^ 2 ∧
          ∀ ζ : ℂ, K⁻¹ ≤ ζ.re → ‖ζ‖ ≤ K →
            ‖Z ζ‖ ^ 2 < Real.exp (T * (2 * s ζ.re + 2 * η))) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g right ∧
      (∀ x : ℝ, 0 < x → g x = (s x : ℂ)) ∧
      ∀ ζ ∈ right, (g ζ).re ≤ s ζ.re := by
  apply holomorphic_rate_of_log_samples hs
  intro K p ε η T₀ hK hp hregion hε hη
  obtain ⟨T, Z, hT₀, hT, hZ, hzero, hprod, hbound⟩ :=
    hselect K p ε η T₀ hK hp hε hη
  refine ⟨T, Z, hT₀, hT, hZ, hzero, hbound, ?_⟩
  apply sample_log_point_bounds p hT (by linarith)
  · intro x hx
    exact hzero (x : ℂ) (by simpa only [Complex.ofReal_re] using hp x hx)
  · exact hprod
  · intro x hx
    simpa only [Complex.ofReal_re] using
      hbound (x : ℂ)
        (by simpa only [Complex.ofReal_re] using (hregion x hx).1)
        (by simpa only [Complex.norm_real, Real.norm_eq_abs] using (hregion x hx).2)

/-- **The rate is the restriction of a holomorphic function.** -/
theorem holomorphic_rate {S : ℝ} {s : ℝ → ℝ} (hs : ∀ x y, |s x - s y| ≤ S * |x - y|)
    (h : Moments s) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g right ∧ (∀ x : ℝ, 0 < x → g x = (s x : ℂ)) ∧
      ∀ ζ ∈ right, (g ζ).re ≤ s ζ.re := by
  exact holomorphic_rate_of_compact_samples hs (moments_compact_sample hs h)

/-- A real sequence converges if it eventually lies in every closed interval about its limit. -/
private lemma real_tendsto_of_eventual_bounds {u : ℕ → ℝ} {a : ℝ}
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, a - ε ≤ u b)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, u b ≤ a + ε) :
    Tendsto u atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    filter_upwards [hl ((a - c) / 2) (by linarith)] with b hb
    linarith
  · intro c hc
    filter_upwards [hu ((c - a) / 2) (by linarith)] with b hb
    linarith

/-- Interleaving with the proposed linear limit identifies the limit supplied by the disc theorem.
This avoids a separate application of the analytic identity theorem. -/
private lemma disc_tendsto_linear {f : ℕ → ℂ → ℂ} {M : ℝ}
    (hM : 0 < M)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 1))
    (h0 : ∀ n, f n 0 = 0)
    (hre : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) 1, (f n z).re ≤ M)
    (A : ℂ)
    (hlim : ∀ t : ℝ, 0 < t → t < 1 →
      Tendsto (fun n => f n t) atTop (𝓝 (A * (t : ℂ)))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n => f n z) atTop (𝓝 (A * z)) := by
  let F : ℕ → ℂ → ℂ :=
    fun n z => if n % 2 = 0 then f (n / 2) z else A * z
  have hAhol : Differentiable ℂ (fun z : ℂ => A * z) :=
    (differentiable_const A).mul differentiable_id
  have hF : ∀ n, DifferentiableOn ℂ (F n) (Metric.ball 0 1) := by
    intro n
    by_cases hn : n % 2 = 0
    · simpa only [F, if_pos hn] using hf (n / 2)
    · simpa only [F, if_neg hn] using hAhol.differentiableOn
  have hF0 : ∀ n, F n 0 = 0 := by
    intro n
    simp [F, h0]
  have hFre : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (F n z).re ≤ M + ‖A‖ + 1 := by
    intro n z hz
    dsimp only [F]
    split_ifs with hn
    · exact (hre (n / 2) z hz).trans (by linarith [norm_nonneg A])
    · have hz1 : ‖z‖ < 1 := by simpa using hz
      calc
        (A * z).re ≤ ‖A * z‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ‖A‖ * ‖z‖ := norm_mul _ _
        _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hz1.le (norm_nonneg A)
        _ = ‖A‖ := mul_one _
        _ ≤ M + ‖A‖ + 1 := by linarith
  have hFlim : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ l : ℂ, Tendsto (fun n => F n t) atTop (𝓝 l) := by
    intro t ht ht1
    refine ⟨A * (t : ℂ), Metric.tendsto_atTop.2 ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim t ht ht1) ε hε
    refine ⟨2 * N, ?_⟩
    intro n hn
    by_cases hp : n % 2 = 0
    · have hn' : N ≤ n / 2 := by omega
      simpa only [F, if_pos hp] using hN (n / 2) hn'
    · simpa only [F, if_neg hp, dist_self] using hε
  obtain ⟨G, hG, hGlim⟩ :=
    HeisenbergDyson.Disc.holomorphic_limit
      (show 0 < M + ‖A‖ + 1 by positivity) hF hF0 hFre hFlim
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  intro z hz
  have hoddval (n : ℕ) : F (2 * n + 1) z = A * z := by
    have hp : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [F, if_neg hp]
  have hc := (hGlim z hz).comp ho
  change Tendsto (fun n => F (2 * n + 1) z) atTop (𝓝 (G z)) at hc
  simp only [hoddval] at hc
  have hGz : G z = A * z :=
    tendsto_nhds_unique hc tendsto_const_nhds
  have hevenval (n : ℕ) : F (2 * n) z = f n z := by
    have hp : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp only [F, if_pos hp, hd]
  have hec := (hGlim z hz).comp he
  change Tendsto (fun n => F (2 * n) z) atTop (𝓝 (G z)) at hec
  simpa only [hevenval, hGz] using hec

/-- The remaining analytic continuation step for `single_radius`.

Center at a sufficiently large positive real number and apply the disc theorem.
Interleaving with the affine candidate identifies the limit. -/
private lemma affine_limit_from_tail {S a c : ℝ}
    (s : ℕ → ℝ → ℝ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ b, DifferentiableOn ℂ (g b) right)
    (hgs : ∀ b (x : ℝ), 0 < x → g b x = (s b x : ℂ))
    (hre : ∀ b, ∀ ζ ∈ right, (g b ζ).re ≤ S * ζ.re)
    (htail : ∀ x : ℝ, 0 < x → 2 * S < x →
      Tendsto (fun b => s b x) atTop (𝓝 (x * a - c))) :
    ∀ x : ℝ, 0 < x → Tendsto (fun b => s b x) atTop (𝓝 (x * a - c)) := by
  intro x hx
  let R : ℝ := |2 * S| + |x| + 1
  have hR0 : 0 < R := by
    dsimp only [R]
    positivity
  have hRS : 2 * S < R := by
    dsimp only [R]
    linarith [le_abs_self (2 * S), abs_nonneg x]
  have hxR : x < R := by
    dsimp only [R]
    linarith [le_abs_self x, abs_nonneg (2 * S)]
  have hbase := htail R hR0 hRS
  obtain ⟨L, hL⟩ := hbase.bddBelow_range
  let φ : ℂ → ℂ := fun z => (R : ℂ) + (R : ℂ) * z
  have hφre (z : ℂ) : (φ z).re = R + R * z.re := by
    simp [φ, Complex.mul_re]
  have hφdiff : Differentiable ℂ φ :=
    (differentiable_const (R : ℂ)).add
      ((differentiable_const (R : ℂ)).mul differentiable_id)
  have hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) right := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hzre : -1 < z.re :=
      (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz1)).1
    have hp : 0 < R * (1 + z.re) :=
      mul_pos hR0 (by linarith)
    change 0 < (φ z).re
    rw [hφre]
    nlinarith
  let f : ℕ → ℂ → ℂ :=
    fun b z => g b (φ z) - g b (R : ℂ)
  have hf : ∀ b, DifferentiableOn ℂ (f b) (Metric.ball 0 1) := by
    intro b
    exact ((hg b).comp hφdiff.differentiableOn hφmaps).sub
      (differentiableOn_const (g b (R : ℂ)))
  have hf0 : ∀ b, f b 0 = 0 := by
    intro b
    simp [f, φ]
  let M : ℝ := |S| * (2 * R) + |L| + 1
  have hM : 0 < M := by
    dsimp only [M]
    positivity
  have hfre : ∀ b, ∀ z ∈ Metric.ball (0 : ℂ) 1, (f b z).re ≤ M := by
    intro b z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hzre : z.re < 1 :=
      (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz1)).2
    have hφnonneg : 0 ≤ (φ z).re := (hφmaps hz).le
    have hφupper : (φ z).re ≤ 2 * R := by
      have hh : R * z.re ≤ R * 1 :=
        mul_le_mul_of_nonneg_left hzre.le hR0.le
      rw [hφre]
      linarith
    have hSbound : S * (φ z).re ≤ |S| * (2 * R) :=
      (mul_le_mul_of_nonneg_right (le_abs_self S) hφnonneg).trans
        (mul_le_mul_of_nonneg_left hφupper (abs_nonneg S))
    have hp := hre b (φ z) (hφmaps hz)
    have hl : L ≤ s b R := hL (Set.mem_range_self b)
    have hn : -L ≤ |L| := neg_le_abs L
    change (g b (φ z) - g b (R : ℂ)).re ≤ M
    rw [Complex.sub_re, hgs b R hR0, Complex.ofReal_re]
    change (g b (φ z)).re - s b R ≤ |S| * (2 * R) + |L| + 1
    linarith
  have hbaseC : Tendsto (fun b => (s b R : ℂ)) atTop
      (𝓝 ((R * a - c : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hbase
  have hlim : ∀ t : ℝ, 0 < t → t < 1 →
      Tendsto (fun b => f b t) atTop
        (𝓝 (((R * a : ℝ) : ℂ) * (t : ℂ))) := by
    intro t ht ht1
    have hyt : 0 < R + R * t := by positivity
    have hytS : 2 * S < R + R * t := by
      have hp : 0 < R * t := mul_pos hR0 ht
      linarith
    have hyC : Tendsto (fun b => (s b (R + R * t) : ℂ)) atTop
        (𝓝 (((R + R * t) * a - c : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        (htail (R + R * t) hyt hytS)
    have hd := hyC.sub hbaseC
    have hv :
        (((R + R * t) * a - c : ℝ) : ℂ) - ((R * a - c : ℝ) : ℂ) =
          ((R * a : ℝ) : ℂ) * (t : ℂ) := by
      push_cast <;> ring
    rw [hv] at hd
    have hφt : φ (t : ℂ) = ((R + R * t : ℝ) : ℂ) := by
      simp [φ]
    have heq (b : ℕ) :
        f b (t : ℂ) = (s b (R + R * t) : ℂ) - (s b R : ℂ) := by
      dsimp only [f]
      rw [hφt, hgs b (R + R * t) hyt, hgs b R hR0]
    simpa only [heq] using hd
  have hconv :=
    disc_tendsto_linear hM hf hf0 hfre ((R * a : ℝ) : ℂ) hlim
  let w : ℂ := (((x - R) / R : ℝ) : ℂ)
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    have hw' : |(x - R) / R| < 1 := by
      rw [abs_lt]
      constructor
      · apply (lt_div_iff₀ hR0).2
        linarith
      · apply (div_lt_iff₀ hR0).2
        linarith
    simpa only [w, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs] using hw'
  have hφw : φ w = (x : ℂ) := by
    have he : R + R * ((x - R) / R) = x := by
      field_simp [ne_of_gt hR0] <;> ring
    dsimp only [φ, w]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, he]
  have hvalue :
      ((R * a : ℝ) : ℂ) * w + ((R * a - c : ℝ) : ℂ) =
        ((x * a - c : ℝ) : ℂ) := by
    have he : R * a * ((x - R) / R) + (R * a - c) = x * a - c := by
      field_simp [ne_of_gt hR0] <;> ring
    dsimp only [w]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, he]
  have hfun :
      (fun b => f b w + (s b R : ℂ)) = (fun b => (s b x : ℂ)) := by
    funext b
    simp only [f, hφw, hgs b x hx, hgs b R hR0, sub_add_cancel]
  have hsum := (hconv w hw).add hbaseC
  rw [hfun, hvalue] at hsum
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hsum

/-- **No second radius.** Rates `s b` that come from holomorphic functions cannot lie above the line
`x m' - m' ^ 2` for small `x` and end on the line `x m - m ^ 2`. -/
theorem single_radius {S m m' : ℝ} (hm' : 0 ≤ m') (hlt : m' < m) (s : ℕ → ℝ → ℝ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ b, DifferentiableOn ℂ (g b) right) (hgs : ∀ b (x : ℝ), 0 < x → g b x = (s b x : ℂ))
    (hre : ∀ b, ∀ ζ ∈ right, (g b ζ).re ≤ S * ζ.re)
    (hlow : ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      x * m - m ^ 2 - ε ≤ s b x ∧ x * m' - m' ^ 2 - ε ≤ s b x)
    (hup : ∀ x : ℝ, 2 * S < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, s b x ≤ x * m - m ^ 2 + ε) :
    False := by
  have htail : ∀ x : ℝ, 0 < x → 2 * S < x →
      Tendsto (fun b => s b x) atTop (𝓝 (x * m - m ^ 2)) := by
    intro x hx hxS
    apply real_tendsto_of_eventual_bounds
    · intro ε hε
      filter_upwards [hlow x hx ε hε] with b hb
      exact hb.1
    · exact hup x hxS
  have hconv := affine_limit_from_tail
    (S := S) (a := m) (c := m ^ 2) s g hg hgs hre htail
  let x : ℝ := (m + m') / 2
  have hx : 0 < x := by
    dsimp [x]
    linarith
  let lo : ℝ := x * m - m ^ 2
  let hi : ℝ := x * m' - m' ^ 2
  have hgap : lo < hi := by
    have hprod : 0 < (m - m') * (m + m') :=
      mul_pos (by linarith) (by linarith)
    dsimp [lo, hi, x]
    nlinarith
  have hcx : Tendsto (fun b => s b x) atTop (𝓝 lo) := hconv x hx
  have hupper : ∀ᶠ b in atTop, s b x < (lo + hi) / 2 :=
    (tendsto_order.1 hcx).2 ((lo + hi) / 2) (by linarith)
  have hε : 0 < (hi - lo) / 2 := by
    linarith
  rcases (hupper.and (hlow x hx ((hi - lo) / 2) hε)).exists with ⟨b, hb, hb'⟩
  have hbl : hi - (hi - lo) / 2 ≤ s b x := hb'.2
  linarith

end HeisenbergDyson.Selection
