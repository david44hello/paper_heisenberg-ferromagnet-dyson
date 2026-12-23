-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DynamicsLimit

@[expose] public section

/-!
# The dynamics of a local observable is analytic for small times
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg

namespace HeisenbergDyson

private lemma ascFactorial_add_one (a m : ℕ) :
    a.ascFactorial (m + 1) = a * (a + 1).ascFactorial m := by
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]

private lemma ascFactorial_add_two (a m : ℕ) :
    a.ascFactorial (m + 2) = a * (a + 1) * (a + 2).ascFactorial m := by
  calc
    a.ascFactorial (m + 2) = a * (a + 1).ascFactorial (m + 1) := ascFactorial_add_one a (m + 1)
    _ = a * ((a + 1) * (a + 2).ascFactorial m) := by rw [ascFactorial_add_one]
    _ = a * (a + 1) * (a + 2).ascFactorial m := by ring

private lemma clm_pow_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : E →L[ℂ] E) (A : E) : (D ^ 1) A = D A := by
  rw [pow_one]

private lemma norm_pow_sub_pow_le {r : ℝ} (hr : 0 ≤ r) {z w : ℂ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ∀ n : ℕ, ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) * r ^ n * ‖z - w‖
  | 0 => by simp
  | n + 1 => by
    have ih := norm_pow_sub_pow_le hr hz hw n
    calc
      ‖z ^ (n + 1 + 1) - w ^ (n + 1 + 1)‖
        = ‖z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1)‖ := by
          congr 1
          rw [pow_succ' z (n + 1), pow_succ' w (n + 1)]
          ring
      _ ≤ ‖z * (z ^ (n + 1) - w ^ (n + 1))‖ + ‖(z - w) * w ^ (n + 1)‖ := norm_add_le _ _
      _ = ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ + ‖z - w‖ * ‖w‖ ^ (n + 1) := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ r * (((n + 1 : ℕ) : ℝ) * r ^ n * ‖z - w‖) + ‖z - w‖ * r ^ (n + 1) :=
          add_le_add
            (mul_le_mul hz ih (norm_nonneg _) hr)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw (n + 1))
              (norm_nonneg _))
      _ = ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖z - w‖ := by
          rw [pow_succ' r n]
          push_cast
          ring

private lemma norm_pow_taylor_rem_le {r : ℝ} (hr : 0 ≤ r) {z w : ℂ} (hz : ‖z‖ ≤ r)
    (hw : ‖w‖ ≤ r) :
    ∀ m : ℕ, ‖z ^ (m + 2) - w ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) * (z - w)‖ ≤
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z - w‖ ^ 2
  | 0 => by
    simp only [zero_add, pow_zero, mul_one]
    have hEq : z ^ 2 - w ^ 2 - ((2 : ℕ) : ℂ) * w ^ 1 * (z - w) = (z - w) ^ 2 := by
      push_cast
      ring
    rw [hEq, norm_pow]
    push_cast
    nlinarith [sq_nonneg ‖z - w‖]
  | m + 1 => by
    have ih := norm_pow_taylor_rem_le hr hz hw m
    have h1 : ‖z ^ (m + 2) - w ^ (m + 2)‖ ≤ ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖z - w‖ :=
      norm_pow_sub_pow_le hr hz hw (m + 1)
    have hz3 : z ^ (m + 1 + 2) = z ^ (m + 2) * z := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    have hw3 : w ^ (m + 1 + 2) = w ^ (m + 2) * w := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    have hw2 : w ^ (m + 1 + 1) = w ^ (m + 1) * w := by
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, pow_succ]
    calc
      ‖z ^ (m + 1 + 2) - w ^ (m + 1 + 2) - ((m + 1 + 2 : ℕ) : ℂ) * w ^ (m + 1 + 1) * (z - w)‖
        = ‖w * (z ^ (m + 2) - w ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) * (z - w)) +
            (z - w) * (z ^ (m + 2) - w ^ (m + 2))‖ := by
          congr 1
          rw [hz3, hw3, hw2]
          push_cast
          ring
      _ ≤ ‖w * (z ^ (m + 2) - w ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) * (z - w))‖ +
            ‖(z - w) * (z ^ (m + 2) - w ^ (m + 2))‖ := norm_add_le _ _
      _ = ‖w‖ * ‖z ^ (m + 2) - w ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) * (z - w)‖ +
            ‖z - w‖ * ‖z ^ (m + 2) - w ^ (m + 2)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ r * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z - w‖ ^ 2) +
            ‖z - w‖ * (((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖z - w‖) :=
          add_le_add
            (mul_le_mul hw ih (norm_nonneg _) hr)
            (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ ≤ ((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) * r ^ (m + 1) * ‖z - w‖ ^ 2 := by
          have hnn : 0 ≤ r ^ (m + 1) * ‖z - w‖ ^ 2 :=
            mul_nonneg (pow_nonneg hr _) (sq_nonneg _)
          have hcoef : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) ≤
              ((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) := by
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have hrew : r * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z - w‖ ^ 2) +
              ‖z - w‖ * (((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖z - w‖) =
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ)) *
                (r ^ (m + 1) * ‖z - w‖ ^ 2) := by
            rw [pow_succ' r m]
            ring
          rw [hrew, mul_assoc (((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ))]
          exact mul_le_mul_of_nonneg_right hcoef hnn

private lemma powerSeries_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (B : ℕ → E) {K M₀ r : ℝ} (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) (hr : 0 < r)
    (hq1 : r * K < 1) (k : ℕ)
    (hB : ∀ n : ℕ, ‖B n‖ ≤ K ^ n * ((k + 1).ascFactorial n : ℝ) * M₀)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) r) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * z ^ n) • B n)
      (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z₀ ^ m) • B (m + 1)) z₀ := by
  have hq : 0 ≤ r * K := mul_nonneg hr.le hK
  have hz₀_lt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz₀
  have hz₀_le : ‖z₀‖ ≤ r := hz₀_lt.le
  let f : ℂ → ℕ → E := fun z n => ((n.factorial : ℂ)⁻¹ * z ^ n) • B n
  let g : ℕ → E := fun m => ((m.factorial : ℂ)⁻¹ * z₀ ^ m) • B (m + 1)
  let Φ : ℂ → E := fun z => ∑' n : ℕ, f z n
  let Φ' : E := ∑' m : ℕ, g m
  have hf_sum : ∀ z : ℂ, ‖z‖ ≤ r → Summable (f z) := by
    intro z hz
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((OAI.SpinEvolution.summable_ascFactorial hq hq1 k).mul_right M₀))
    calc
      ‖f z n‖ = ((n.factorial : ℝ)⁻¹ * ‖z‖ ^ n) * ‖B n‖ := by
        simp only [f, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      _ ≤ ((n.factorial : ℝ)⁻¹ * r ^ n) * (K ^ n * ((k + 1).ascFactorial n : ℝ) * M₀) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity))
          (hB n) (norm_nonneg _) (by positivity)
      _ = (r * K) ^ n * ((k + 1).ascFactorial n : ℝ) / n.factorial * M₀ := by
        rw [mul_pow]
        ring
  have hg_sum : Summable g := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((OAI.SpinEvolution.summable_ascFactorial hq hq1 (k + 1)).mul_right
        (K * ((k + 1 : ℕ) : ℝ) * M₀)))
    calc
      ‖g m‖ = ((m.factorial : ℝ)⁻¹ * ‖z₀‖ ^ m) * ‖B (m + 1)‖ := by
        simp only [g, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      _ ≤ ((m.factorial : ℝ)⁻¹ * r ^ m) *
          (K ^ (m + 1) * ((k + 1).ascFactorial (m + 1) : ℝ) * M₀) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₀_le m) (by positivity))
          (hB (m + 1)) (norm_nonneg _) (by positivity)
      _ = (r * K) ^ m * ((k + 1 + 1).ascFactorial m : ℝ) / m.factorial *
          (K * ((k + 1 : ℕ) : ℝ) * M₀) := by
        rw [ascFactorial_add_one, Nat.cast_mul, mul_pow, pow_succ K m]
        ring
  let v : ℕ → ℝ := fun m =>
    (r * K) ^ m * ((k + 2 + 1).ascFactorial m : ℝ) / m.factorial *
      (K ^ 2 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * M₀)
  have hv_sum : Summable v :=
    (OAI.SpinEvolution.summable_ascFactorial hq hq1 (k + 2)).mul_right _
  let M : ℝ := ∑' m : ℕ, v m
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun m => by dsimp [v]; positivity
  let gShift : ℕ → E
    | 0 => 0
    | m + 1 => g m
  have hgShift_zero : gShift 0 = 0 := rfl
  have hgShift_succ : ∀ m : ℕ, gShift (m + 1) = g m := fun _ => rfl
  have hgShift : HasSum gShift Φ' := by
    have h1 := (hasSum_nat_add_iff (f := gShift) 1).mp hg_sum.hasSum
    simpa [hgShift_zero] using h1
  have hquad : ∀ z : ℂ, ‖z‖ ≤ r → ‖Φ z - Φ z₀ - (z - z₀) • Φ'‖ ≤ M * ‖z - z₀‖ ^ 2 := by
    intro z hz
    let R : ℕ → E := fun n => f z n - f z₀ n - (z - z₀) • gShift n
    have hR_hasSum : HasSum R (Φ z - Φ z₀ - (z - z₀) • Φ') :=
      ((hf_sum z hz).hasSum.sub (hf_sum z₀ hz₀_le).hasSum).sub (hgShift.const_smul (z - z₀))
    have hR0 : R 0 = 0 := by
      simp [R, f, hgShift_zero]
    have hR1 : R 1 = 0 := by
      simp only [R, f, hgShift_succ, g, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
        inv_one, pow_one, pow_zero, one_mul, mul_one, one_smul, zero_add]
      rw [← sub_smul, sub_self]
    have hR2 : HasSum (fun m => R (m + 2)) (Φ z - Φ z₀ - (z - z₀) • Φ') := by
      apply (hasSum_nat_add_iff (f := R) 2).mpr
      have h01 : ∑ i ∈ Finset.range 2, R i = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1, add_zero]
      rw [h01, add_zero]
      exact hR_hasSum
    have hR2_le : ∀ m : ℕ, ‖R (m + 2)‖ ≤ v m * ‖z - z₀‖ ^ 2 := by
      intro m
      have hfac : ((m + 1).factorial : ℂ)⁻¹ = ((m + 2).factorial : ℂ)⁻¹ * ((m + 2 : ℕ) : ℂ) := by
        have h2 : ((m + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1 : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        apply mul_left_cancel₀ h2
        rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul, Nat.factorial_succ, Nat.cast_mul,
          mul_assoc, mul_inv_cancel₀ h1, mul_one]
      have hgm : g (m + 1) = (((m + 1).factorial : ℂ)⁻¹ * z₀ ^ (m + 1)) • B (m + 2) := rfl
      have hR_eq : R (m + 2) =
          (((m + 2).factorial : ℂ)⁻¹ *
            (z ^ (m + 2) - z₀ ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z₀ ^ (m + 1) * (z - z₀))) •
            B (m + 2) := by
        simp only [R, f, hgShift_succ, hgm, smul_smul, ← sub_smul]
        congr 1
        rw [hfac]
        ring
      rw [hR_eq]
      have hfacR : ((m + 2).factorial : ℝ)⁻¹ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
          (m.factorial : ℝ)⁻¹ := by
        have h2 : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        apply mul_left_cancel₀ h2
        rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
        have hmul : ((m + 2).factorial : ℝ) =
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
          push_cast
          ring
        rw [hmul, mul_assoc, mul_inv_cancel₀ h0, mul_one]
      calc
        ‖(((m + 2).factorial : ℂ)⁻¹ *
            (z ^ (m + 2) - z₀ ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z₀ ^ (m + 1) * (z - z₀))) •
            B (m + 2)‖
          = ((m + 2).factorial : ℝ)⁻¹ *
              ‖z ^ (m + 2) - z₀ ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z₀ ^ (m + 1) * (z - z₀)‖ *
              ‖B (m + 2)‖ := by
            simp only [norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ ((m + 2).factorial : ℝ)⁻¹ *
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z - z₀‖ ^ 2) *
              (K ^ (m + 2) * ((k + 1).ascFactorial (m + 2) : ℝ) * M₀) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left
                (norm_pow_taylor_rem_le hr.le hz hz₀_le m) (by positivity)
            · exact hB (m + 2)
            · exact norm_nonneg _
            · positivity
        _ = v m * ‖z - z₀‖ ^ 2 := by
            have hasc : ((k + 1).ascFactorial (m + 2) : ℝ) =
                ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 2 + 1).ascFactorial m : ℝ) := by
              have h : (k + 1).ascFactorial (m + 2) =
                  (k + 1) * (k + 2) * (k + 2 + 1).ascFactorial m :=
                ascFactorial_add_two (k + 1) m
              rw [h, Nat.cast_mul, Nat.cast_mul]
            rw [hasc]
            have hstep : ((m + 2).factorial : ℝ)⁻¹ *
                (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z - z₀‖ ^ 2) =
                (m.factorial : ℝ)⁻¹ * r ^ m * ‖z - z₀‖ ^ 2 := by
              rw [← mul_assoc, ← mul_assoc, hfacR]
            rw [hstep]
            dsimp [v]
            rw [mul_pow, pow_add K m 2]
            ring
    exact le_of_tendsto_of_tendsto hR2.norm (hv_sum.hasSum.mul_right (‖z - z₀‖ ^ 2))
      (Eventually.of_forall fun s =>
        (norm_sum_le s _).trans (Finset.sum_le_sum fun m _ => hR2_le m))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min (r - ‖z₀‖) (c / (M + 1))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hz₀_lt) (div_pos hc (by linarith))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun z hz => ?_
  have hzd : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz_le : ‖z‖ ≤ r := by
    have h1 : ‖z - z₀‖ < r - ‖z₀‖ := lt_of_lt_of_le hzd (min_le_left _ _)
    calc
      ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hM_le : M * ‖z - z₀‖ ≤ c := by
    have h2 : ‖z - z₀‖ < c / (M + 1) := lt_of_lt_of_le hzd (min_le_right _ _)
    have hM1 : 0 < M + 1 := by linarith
    have h3 : ‖z - z₀‖ * (M + 1) < c := (lt_div_iff₀ hM1).mp h2
    nlinarith [norm_nonneg (z - z₀)]
  calc
    ‖Φ z - Φ z₀ - (z - z₀) • Φ'‖ ≤ M * ‖z - z₀‖ ^ 2 := hquad z hz_le
    _ = (M * ‖z - z₀‖) * ‖z - z₀‖ := by ring
    _ ≤ c * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- **The dynamics of a local observable extends to a holomorphic function near `0`**, with the
derivative `i [H_Λ, A]` for every volume `Λ` that contains all bonds that meet the support of `A`. -/
theorem dynamics_series {F Λ : Finset (Fin d → ℤ)} (hΛ : interactionNeighborhood C F ⊆ Λ)
    {A : QuasiLocal d C.S_twice} (hA : A ∈ localAlgebra d C.S_twice (F : Set (Fin d → ℤ))) :
    ∃ r > 0, ∃ Φ : ℂ → QuasiLocal d C.S_twice, DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < r → Φ t = dynamics C t A) ∧ HasDerivAt Φ (localGenerator C Λ A) 0 := by
  let K : ℝ := 2 * C.support.card * (C.wSite * bondBound d C.S_twice)
  have hK : 0 ≤ K := (localGenerator_localDecomposition C ∅).nonneg
  let r : ℝ := 1 / (K + 1)
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  have hr : 0 < r := one_div_pos.mpr hK1
  have hrK1 : r * (K + 1) = 1 := one_div_mul_cancel hK1.ne'
  have hq1 : r * K < 1 := by linarith [mul_add r K 1]
  choose B hB using localGenerator_pow_stabilizes C F hA
  have hB_norm : ∀ n : ℕ, ‖B n‖ ≤ K ^ n * ((F.card + 1).ascFactorial n : ℝ) * ‖A‖ := by
    intro n
    obtain ⟨m, hm⟩ := (hB n).exists
    rw [← hm]
    exact (localGenerator_localDecomposition C (cube d m)).power_bound n F.card A
      ⟨F, Nat.le_succ _, hA⟩
  have hB1 : B 1 = localGenerator C Λ A := by
    obtain ⟨m, hm1, hm2⟩ :=
      ((hB 1).and (eventually_subset_box (interactionNeighborhood C F))).exists
    rw [← cube_eq_box] at hm2
    rw [← hm1, clm_pow_one_apply (localGenerator C (cube d m)) A,
      localGenerator_stable C (cube d m) F hm2 hA, ← localGenerator_stable C Λ F hΛ hA]
  let Φ : ℂ → QuasiLocal d C.S_twice :=
    fun z => ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * z ^ n) • B n
  have hderiv : ∀ z₀ ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt Φ (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z₀ ^ m) • B (m + 1)) z₀ :=
    fun z₀ hz₀ => powerSeries_hasDerivAt B hK (norm_nonneg A) hr hq1 F.card hB_norm hz₀
  refine ⟨r, hr, Φ, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    exact (hderiv z₀ hz₀).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_lt : ‖(t : ℂ)‖ * K < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ht.le hK).trans_lt hq1
    have hqt : 0 ≤ ‖(t : ℂ)‖ * K := mul_nonneg (norm_nonneg _) hK
    let b : ℕ → ℝ := fun n =>
      (‖(t : ℂ)‖ * K) ^ n * ((F.card + 1).ascFactorial n : ℝ) / n.factorial * ‖A‖
    have hb : Summable b :=
      (OAI.SpinEvolution.summable_ascFactorial hqt ht_lt F.card).mul_right ‖A‖
    have hterm (m n : ℕ) :
        ‖((n.factorial : ℂ)⁻¹ * (t : ℂ) ^ n) • ((localGenerator C (cube d m)) ^ n) A‖ ≤ b n := by
      calc
        _ = ((n.factorial : ℝ)⁻¹ * ‖(t : ℂ)‖ ^ n) *
            ‖((localGenerator C (cube d m)) ^ n) A‖ := by
          simp only [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        _ ≤ ((n.factorial : ℝ)⁻¹ * ‖(t : ℂ)‖ ^ n) *
            (K ^ n * ((F.card + 1).ascFactorial n : ℝ) * ‖A‖) :=
          mul_le_mul_of_nonneg_left
            ((localGenerator_localDecomposition C (cube d m)).power_bound n F.card A
              ⟨F, Nat.le_succ _, hA⟩)
            (by positivity)
        _ = b n := by dsimp [b]; rw [mul_pow]; ring
    have hΦ_tendsto :
        Tendsto (fun N : ℕ => localDynamics C (cube d N) t A) atTop (𝓝 (Φ t)) := by
      dsimp only [Φ]
      simp_rw [localDynamics_generator, OAI.SpinEvolution.exponential_operator_series]
      apply tendsto_tsum_of_dominated_convergence hb
      · intro n
        apply Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hB n] with m hm
        exact congrArg (fun X => ((n.factorial : ℂ)⁻¹ * (t : ℂ) ^ n) • X) hm.symm
      · exact Eventually.of_forall hterm
    exact tendsto_nhds_unique hΦ_tendsto (localDynamics_tendsto C t A)
  · have h0 : HasDerivAt Φ (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * (0 : ℂ) ^ m) • B (m + 1)) 0 :=
      hderiv 0 (Metric.mem_ball_self hr)
    have hsum0 : (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * (0 : ℂ) ^ m) • B (m + 1)) =
        localGenerator C Λ A := by
      rw [tsum_eq_single 0]
      · simp [hB1]
      · intro m hm
        simp [zero_pow hm]
    rwa [hsum0] at h0

end HeisenbergDyson
