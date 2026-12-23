-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.ErgodicAverage

/-!
# Averages without fluctuations when all components have the same mean

If every decomposition of an invariant state into two invariant states leaves the mean of `A` unchanged,
then the averages of the translates of `A` over large cubes have no fluctuations.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology OAI.Heisenberg

namespace HeisenbergDyson

variable {d ℓ : ℕ}

open private clm_add clm_smul clm_sub clm_sub_apply pos_eq_zero_of_one_eq_zero scaledPosState
  scaledPosState_apply scaled_cancel convex_split scaledPosState_ti limitFunctional
  tendsto_limitFunctional state_boxAverage_eq limitFunctional_one limitFunctional_one_sub
  limitFunctional_translation limitFunctional_positive star_boxAverage norm_boxAverage_le
  stateSemi_boxAverage_cauchy stateSemi state_cauchy_schwarz stateSemi_nonneg
  stateSemi_le_two_mul_norm exists_unitInterval_decomp boxAverage_linear_combo
  state_sq_linear_combo clm_sum card_corner from HeisenbergDyson.ErgodicAverage

/-- Every decomposition of `ω` into two invariant states leaves the mean of `A` unchanged. -/
def SameMean (ω : State d ℓ) (A : QuasiLocal d ℓ) : Prop :=
  ∀ ω₁ ω₂ : State d ℓ, TranslationInvariant ω₁ → TranslationInvariant ω₂ → ∀ s : ℝ, 0 < s → s < 1 →
    ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional →
      ω₁.functional A = ω.functional A

private lemma below_state {ω : State d ℓ} (hω : TranslationInvariant ω) {A : QuasiLocal d ℓ}
    (hA : SameMean ω A) (lam : QuasiLocal d ℓ →L[ℂ] ℂ)
    (hinv : ∀ v X, lam (translation d ℓ v X) = lam X)
    (hpos1 : ∀ Y, (lam (star Y * Y)).im = 0 ∧ 0 ≤ (lam (star Y * Y)).re)
    (hpos2 : ∀ Y, (ω.functional (star Y * Y) - lam (star Y * Y)).im = 0 ∧
      0 ≤ (ω.functional (star Y * Y) - lam (star Y * Y)).re) :
    lam A = lam 1 * ω.functional A := by
  have h1pos : (lam 1).im = 0 ∧ 0 ≤ (lam 1).re := by
    have h := hpos1 1
    rwa [star_one, one_mul] at h
  have h1sub : (1 - lam 1).im = 0 ∧ 0 ≤ (1 - lam 1).re := by
    have h := hpos2 1
    rwa [star_one, one_mul, ω.normalized] at h
  set s : ℝ := (lam 1).re
  have hs_ge : 0 ≤ s := h1pos.2
  have hs_le : s ≤ 1 := by
    have hre : (1 - lam 1).re = 1 - s := by simp only [Complex.sub_re, Complex.one_re, s]
    linarith [h1sub.2]
  have hlam1 : lam 1 = (s : ℂ) :=
    Complex.ext (Complex.ofReal_re s).symm (h1pos.1.trans (Complex.ofReal_im s).symm)
  clear_value s
  let μ : QuasiLocal d ℓ →L[ℂ] ℂ := ω.functional - lam
  have hμpos : ∀ Y, (μ (star Y * Y)).im = 0 ∧ 0 ≤ (μ (star Y * Y)).re := hpos2
  by_cases hs0 : s = 0
  · have h10 : lam 1 = 0 := by rw [hlam1, hs0, Complex.ofReal_zero]
    rw [pos_eq_zero_of_one_eq_zero lam (clm_add lam) (clm_smul lam) hpos1 h10 A, h10, zero_mul]
  · by_cases hs1 : s = 1
    · have h10 : μ 1 = 0 := by
        rw [clm_sub_apply, ω.normalized, hlam1, hs1, Complex.ofReal_one, sub_self]
      have h0 := pos_eq_zero_of_one_eq_zero μ (clm_add μ) (clm_smul μ) hμpos h10 A
      rw [clm_sub_apply] at h0
      rw [hlam1, hs1, Complex.ofReal_one, one_mul]
      exact (sub_eq_zero.mp h0).symm
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_ge (Ne.symm hs0)
      have hs_lt : s < 1 := lt_of_le_of_ne hs_le hs1
      have hμ1 : μ 1 = ((1 - s : ℝ) : ℂ) := by
        rw [clm_sub_apply, ω.normalized, hlam1, Complex.ofReal_sub, Complex.ofReal_one]
      have hμinv : ∀ v Y, μ (translation d ℓ v Y) = μ Y := by
        intro v Y
        rw [clm_sub_apply, clm_sub_apply, hω v Y, hinv v Y]
      have hs1' : 0 < 1 - s := by linarith
      have hX := hA (scaledPosState lam hs_pos hlam1 hpos1) (scaledPosState μ hs1' hμ1 hμpos)
        (scaledPosState_ti lam hs_pos hlam1 hpos1 hinv)
        (scaledPosState_ti μ hs1' hμ1 hμpos hμinv) s hs_pos hs_lt
        (convex_split ω.functional lam hs_pos hs1' hlam1 hpos1 hμ1 hμpos)
      rw [scaledPosState_apply] at hX
      rw [hlam1, ← hX]
      exact (scaled_cancel hs0 (lam A)).symm

private lemma invariant_boxAverage (f : QuasiLocal d ℓ →L[ℂ] ℂ)
    (hinv : ∀ v X, f (translation d ℓ v X) = f X) (k : ℕ) (A : QuasiLocal d ℓ) :
    f (boxAverage k A) = f A := by
  have h0 : (0 : ℝ) < ((k : ℝ) + 1) ^ d := by positivity
  have hne : (((k : ℝ) + 1 : ℂ) ^ d) ≠ 0 := by exact_mod_cast h0.ne'
  have hsum : f (∑ x ∈ corner d k, translation d ℓ x A) = ((k : ℝ) + 1 : ℂ) ^ d * f A := by
    rw [clm_sum, Finset.sum_congr rfl fun x _ => hinv x A, Finset.sum_const, card_corner,
      nsmul_eq_mul]
    push_cast
    ring
  unfold boxAverage
  rw [clm_smul, hsum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma average_of_limits (hd : 1 ≤ d) {ω : State d ℓ} (hω : TranslationInvariant ω)
    {A : QuasiLocal d ℓ} (hAstar : star A = A) {c : ℂ}
    (hlim_k : ∀ k, Tendsto (fun n => ω.functional (boxAverage k A * boxAverage n A)) atTop (𝓝 c)) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 2 * ‖A‖ + 1
  have hM : 0 < M := by linarith [norm_nonneg A]
  obtain ⟨N₀, hN₀⟩ := stateSemi_boxAverage_cauchy hd hω A (ε / (2 * M)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim_k N₀) (ε / 2) (by linarith)
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  rw [dist_eq_norm]
  have hsplit : ω.functional (boxAverage n A * boxAverage n A) - c =
      ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A) +
        (ω.functional (boxAverage N₀ A * boxAverage n A) - c) := by
    rw [sub_mul, clm_sub]
    ring
  rw [hsplit]
  have h1 : ‖ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A)‖ < ε / 2 := by
    have hstar_diff : star (boxAverage n A - boxAverage N₀ A) =
        boxAverage n A - boxAverage N₀ A := by
      rw [star_sub, star_boxAverage, star_boxAverage, hAstar]
    have hcs : ‖ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A)‖ ≤
        stateSemi ω (boxAverage n A - boxAverage N₀ A) * stateSemi ω (boxAverage n A) := by
      conv_lhs => rw [← hstar_diff]
      exact state_cauchy_schwarz ω (boxAverage n A - boxAverage N₀ A) (boxAverage n A)
    have hsemi1 : stateSemi ω (boxAverage n A - boxAverage N₀ A) < ε / (2 * M) :=
      hN₀ n N₀ hn0 le_rfl
    have hsemi2 : stateSemi ω (boxAverage n A) < M := by
      have hle1 := stateSemi_le_two_mul_norm ω (boxAverage n A)
      have hle2 := norm_boxAverage_le n A
      linarith
    have hmul : stateSemi ω (boxAverage n A - boxAverage N₀ A) * stateSemi ω (boxAverage n A) <
        (ε / (2 * M)) * M := by
      have hnn1 := stateSemi_nonneg ω (boxAverage n A - boxAverage N₀ A)
      have hnn2 := stateSemi_nonneg ω (boxAverage n A)
      nlinarith [div_pos hε (by positivity : (0 : ℝ) < 2 * M)]
    have hcancel : (ε / (2 * M)) * M = ε / 2 := by
      have hMne : M ≠ 0 := ne_of_gt hM
      field_simp
    linarith
  have h2 : ‖ω.functional (boxAverage N₀ A * boxAverage n A) - c‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN₁ n hn1
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma limitFunctional_value (hd : 1 ≤ d) {ω : State d ℓ} (hω : TranslationInvariant ω)
    {A B C : QuasiLocal d ℓ} (hA : SameMean ω A) (hB : A = star B * B) (hC : 1 - A = star C * C) :
    limitFunctional hd hω A A = ω.functional A ^ 2 := by
  have hpos2 : ∀ Y, (ω.functional (star Y * Y) - limitFunctional hd hω A (star Y * Y)).im = 0 ∧
      0 ≤ (ω.functional (star Y * Y) - limitFunctional hd hω A (star Y * Y)).re := by
    intro Y
    rw [← limitFunctional_one_sub hd hω A (star Y * Y)]
    exact limitFunctional_positive hd hω hC Y
  have h := below_state hω hA (limitFunctional hd hω A) (limitFunctional_translation hd hω A)
      (limitFunctional_positive hd hω hB) hpos2
  rw [h, limitFunctional_one hd hω A, sq]

private lemma face_average_unitInterval (hd : 1 ≤ d) {ω : State d ℓ} (hω : TranslationInvariant ω)
    {A B C : QuasiLocal d ℓ} (hA : SameMean ω A) (hB : A = star B * B) (hC : 1 - A = star C * C) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (ω.functional A ^ 2)) := by
  refine average_of_limits hd hω (by rw [hB, star_mul, star_star]) fun k => ?_
  have h := tendsto_limitFunctional hd hω A (boxAverage k A)
  rwa [invariant_boxAverage _ (limitFunctional_translation hd hω A) k A,
    limitFunctional_value hd hω hA hB hC] at h

/-- **Averages over large cubes have no fluctuations** if all components of the state have the same mean. -/
theorem face_average (hd : 1 ≤ d) {ω : State d ℓ} (hω : TranslationInvariant ω)
    {A : QuasiLocal d ℓ} (hA : star A = A) (hmean : SameMean ω A) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (ω.functional A ^ 2)) := by
  obtain ⟨a, b, A', B, C, hAeq, hB, hC⟩ := exists_unitInterval_decomp hA
  have hval : ∀ η : State d ℓ, η.functional A = (a : ℂ) * η.functional A' + (b : ℂ) := fun η => by
    conv_lhs => rw [hAeq]
    rw [clm_add, clm_smul, clm_smul, η.normalized, mul_one]
  have hsq (n : ℕ) : ω.functional (boxAverage n A * boxAverage n A) =
      ((a : ℂ) * (a : ℂ)) * ω.functional (boxAverage n A' * boxAverage n A') +
        (2 * (a : ℂ) * (b : ℂ)) * ω.functional A' + ((b : ℂ) * (b : ℂ)) := by
    rw [hAeq, boxAverage_linear_combo, state_sq_linear_combo, state_boxAverage_eq hω n A']
  have htarget : ω.functional A ^ 2 = ((a : ℂ) * (a : ℂ)) * ω.functional A' ^ 2 +
      (2 * (a : ℂ) * (b : ℂ)) * ω.functional A' + ((b : ℂ) * (b : ℂ)) := by
    rw [hval ω]; ring
  simp_rw [hsq]
  rw [htarget]
  by_cases ha : (a : ℂ) = 0
  · simp only [ha, zero_mul, mul_zero]
    exact tendsto_const_nhds
  · have hmean' : SameMean ω A' := fun ω₁ ω₂ h₁ h₂ s h0 h1 hs => by
      have h := hmean ω₁ ω₂ h₁ h₂ s h0 h1 hs
      rw [hval, hval] at h
      exact mul_left_cancel₀ ha (add_right_cancel h)
    exact (((face_average_unitInterval hd hω hmean' hB hC).const_mul _).add
      tendsto_const_nhds).add tendsto_const_nhds

end HeisenbergDyson
