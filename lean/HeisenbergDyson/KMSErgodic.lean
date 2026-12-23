-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.KMSExists
import HeisenbergDyson.OrderMean

/-!
# An ergodic KMS state exists

The translation-invariant KMS states have an extreme point. Averages over large boxes have no
fluctuations in it, because the state, weighted with such an average, is again a translation-invariant
KMS state. A state without these fluctuations is extreme among all translation-invariant states.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg

namespace HeisenbergDyson

open private ql_map_add ql_map_smul ql_map_sub ql_map_sum state_star
  LocalKey keyObs state_ext_of_seq SeqClosed SeqCont SeqAffine
  seqCont_re seqCont_im seqAffine_re seqAffine_im exists_min_on_seqClosed
  from HeisenbergDyson.OrderMean

open private clm_add clm_smul clm_add_apply clm_smul_apply pos_eq_zero_of_one_eq_zero
  stateSemi state_cauchy_schwarz stateSemi_sq stateSemi_nonneg stateSemi_le_two_mul_norm
  stateSemi_boxAverage_cauchy state_sq_linear_combo
  star_boxAverage norm_boxAverage_le limitFunctional tendsto_limitFunctional
  state_boxAverage_eq limitFunctional_one limitFunctional_one_sub
  limitFunctional_translation comm_boxAverage_tendsto_zero limitFunctional_positive
  scaledPosState scaledPosState_apply convex_split scaledPosState_ti
  exists_unitInterval_decomp
  from HeisenbergDyson.ErgodicAverage

/-! ### Strip helpers and locally uniform limits -/

private lemma openStrip_eq (β : ℝ) :
    HeisenbergStrip.openStrip β = {z : ℂ | 0 < z.im ∧ z.im < β} := by
  ext z
  simp [HeisenbergStrip.openStrip]

private lemma closedStrip_eq (β : ℝ) :
    HeisenbergStrip.closedStrip β = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} := by
  ext z
  simp [HeisenbergStrip.closedStrip]

private lemma closure_openStrip_eq {β : ℝ} (hβ : 0 < β) :
    closure (HeisenbergStrip.openStrip β) = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} := by
  rw [HeisenbergStrip.closure_openStrip hβ, closedStrip_eq]

private lemma isKMS_strip {d : ℕ} {C : FiniteRangeCoupling d} {β : ℝ} {ω : State d C.S_twice}
    (hω : IsKMS C β ω) (A B : QuasiLocal d C.S_twice) :
    ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (HeisenbergStrip.openStrip β) ∧
      (∃ M : ℝ, ∀ z ∈ HeisenbergStrip.closedStrip β, ‖F z‖ ≤ M) ∧
      (∀ t : ℝ, F (t : ℂ) = ω.functional (A * dynamics C t B)) ∧
      (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = ω.functional (dynamics C t B * A)) := by
  obtain ⟨F, hcont, hdiff, ⟨M, hM⟩, h0, htop⟩ := hω.2 A B
  refine ⟨F, { differentiableOn := ?_, continuousOn := ?_ }, ⟨M, ?_⟩, h0, htop⟩
  · rwa [openStrip_eq]
  · rwa [closure_openStrip_eq hω.1]
  · intro z hz
    rw [closedStrip_eq] at hz
    exact hM z hz.1 hz.2

private lemma isKMS_of_strip {d : ℕ} {C : FiniteRangeCoupling d} {β : ℝ} (hβ : 0 < β)
    {ω : State d C.S_twice}
    (h : ∀ A B : QuasiLocal d C.S_twice, ∃ F : ℂ → ℂ,
      DiffContOnCl ℂ F (HeisenbergStrip.openStrip β) ∧
      (∃ M : ℝ, ∀ z ∈ HeisenbergStrip.closedStrip β, ‖F z‖ ≤ M) ∧
      (∀ t : ℝ, F (t : ℂ) = ω.functional (A * dynamics C t B)) ∧
      (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = ω.functional (dynamics C t B * A))) :
    IsKMS C β ω := by
  refine ⟨hβ, fun A B => ?_⟩
  obtain ⟨F, hF, ⟨M, hM⟩, h0, htop⟩ := h A B
  refine ⟨F, ?_, ?_, ⟨M, fun z hz0 hzβ => hM z (by rw [closedStrip_eq]; exact ⟨hz0, hzβ⟩)⟩,
    h0, htop⟩
  · have := hF.continuousOn
    rwa [closure_openStrip_eq hβ] at this
  · have := hF.differentiableOn
    rwa [openStrip_eq] at this

private lemma tendstoLocallyUniformly_of_continuous_bound {d ℓ : ℕ}
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {g : ℝ → QuasiLocal d ℓ}
    (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n s t, ‖F n s - F n t‖ ≤ M * ‖g s - g t‖)
    (hconv : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformly F f atTop := by
  intro u hu x
  rcases Metric.mem_uniformity_dist.mp hu with ⟨ε, hε, hsub⟩
  have hM1 : 0 < M + 1 := by linarith
  have hε' : 0 < ε / (4 * (M + 1)) := div_pos hε (by positivity)
  rcases Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / (4 * (M + 1))) hε' with
    ⟨δ, hδ, hδg⟩
  refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ, ?_⟩
  have hevt : ∀ᶠ n in atTop, dist (f x) (F n x) < ε / 4 := by
    have h := Metric.tendsto_nhds.mp (hconv x) (ε / 4) (by linarith)
    filter_upwards [h] with n hn
    rwa [dist_comm]
  filter_upwards [hevt] with n hn y hy
  have hgy : ‖g y - g x‖ < ε / (4 * (M + 1)) := by
    simpa [dist_eq_norm] using hδg (Metric.mem_ball.mp hy)
  have hstep : ∀ k, dist (F k y) (F k x) ≤ ε / 4 := fun k => by
    rw [dist_eq_norm]
    calc ‖F k y - F k x‖ ≤ M * ‖g y - g x‖ := hbound k y x
      _ ≤ (M + 1) * (ε / (4 * (M + 1))) := by nlinarith [norm_nonneg (g y - g x)]
      _ = ε / 4 := by
          have hne : M + 1 ≠ 0 := ne_of_gt hM1
          field_simp
  have hlim : dist (f y) (f x) ≤ ε / 4 :=
    le_of_tendsto ((hconv y).dist (hconv x)) (Eventually.of_forall hstep)
  apply hsub
  have htri : dist (f y) (F n y) ≤
      dist (f y) (f x) + dist (f x) (F n x) + dist (F n x) (F n y) :=
    (dist_triangle (f y) (F n x) (F n y)).trans (by linarith [dist_triangle (f y) (f x) (F n x)])
  have hsym : dist (F n x) (F n y) ≤ ε / 4 := by
    rw [dist_comm]
    exact hstep n
  linarith

/-! ### KMS strip condition for `limitFunctional` and `scaledPosState` -/

private lemma tendsto_comm_boxAverage_state {d ℓ : ℕ} (hd : 1 ≤ d) (ω : State d ℓ)
    (A W X : QuasiLocal d ℓ) :
    Tendsto (fun n => ω.functional (A * (X * boxAverage n W - boxAverage n W * X)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero
    (g := fun n => (‖ω.functional‖ * ‖A‖) * ‖X * boxAverage n W - boxAverage n W * X‖)
    (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · calc ‖ω.functional (A * (X * boxAverage n W - boxAverage n W * X))‖
        ≤ ‖ω.functional‖ * ‖A * (X * boxAverage n W - boxAverage n W * X)‖ :=
          ω.functional.le_opNorm _
      _ ≤ ‖ω.functional‖ * (‖A‖ * ‖X * boxAverage n W - boxAverage n W * X‖) := by
          gcongr
          exact norm_mul_le _ _
      _ = (‖ω.functional‖ * ‖A‖) * ‖X * boxAverage n W - boxAverage n W * X‖ := by ring
  · simpa using (comm_boxAverage_tendsto_zero hd W X).const_mul (‖ω.functional‖ * ‖A‖)

private lemma limitFunctional_kms_strip {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ}
    {ω : State d C.S_twice} (hω_ti : TranslationInvariant ω) (hω_kms : IsKMS C β ω)
    (W A B : QuasiLocal d C.S_twice) :
    ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (HeisenbergStrip.openStrip β) ∧
      (∃ M : ℝ, ∀ z ∈ HeisenbergStrip.closedStrip β, ‖F z‖ ≤ M) ∧
      (∀ t : ℝ, F (t : ℂ) =
        limitFunctional (by have := C.hd; omega) hω_ti W (A * dynamics C t B)) ∧
      (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) =
        limitFunctional (by have := C.hd; omega) hω_ti W (dynamics C t B * A)) := by
  have hd : 1 ≤ d := by have := C.hd; omega
  choose F hFd hFb hF0 hFβ using fun n => isKMS_strip hω_kms (A * boxAverage n W) B
  let K : ℝ := ‖ω.functional‖ * ‖A‖ * ‖W‖ * ‖B‖
  have hK : 0 ≤ K := by positivity
  have hzero : ∀ n (t : ℝ), ‖F n (t : ℂ)‖ ≤ K := fun n t => by
    rw [hF0 n t]
    calc ‖ω.functional (A * boxAverage n W * dynamics C t B)‖
        ≤ ‖ω.functional‖ * ‖A * boxAverage n W * dynamics C t B‖ := ω.functional.le_opNorm _
      _ ≤ ‖ω.functional‖ * (‖A‖ * ‖boxAverage n W‖ * ‖dynamics C t B‖) := by
          gcongr
          calc ‖A * boxAverage n W * dynamics C t B‖
              ≤ ‖A * boxAverage n W‖ * ‖dynamics C t B‖ := norm_mul_le _ _
            _ ≤ ‖A‖ * ‖boxAverage n W‖ * ‖dynamics C t B‖ := by
                gcongr
                exact norm_mul_le _ _
      _ ≤ ‖ω.functional‖ * (‖A‖ * ‖W‖ * ‖B‖) := by
          rw [norm_dynamics]
          gcongr
          exact norm_boxAverage_le n W
      _ = K := by ring
  have htop : ∀ n (t : ℝ), ‖F n ((t : ℂ) + Complex.I * β)‖ ≤ K := fun n t => by
    rw [hFβ n t]
    calc ‖ω.functional (dynamics C t B * (A * boxAverage n W))‖
        ≤ ‖ω.functional‖ * ‖dynamics C t B * (A * boxAverage n W)‖ := ω.functional.le_opNorm _
      _ ≤ ‖ω.functional‖ * (‖dynamics C t B‖ * (‖A‖ * ‖boxAverage n W‖)) := by
          gcongr
          calc ‖dynamics C t B * (A * boxAverage n W)‖
              ≤ ‖dynamics C t B‖ * ‖A * boxAverage n W‖ := norm_mul_le _ _
            _ ≤ ‖dynamics C t B‖ * (‖A‖ * ‖boxAverage n W‖) := by
                gcongr
                exact norm_mul_le _ _
      _ ≤ ‖ω.functional‖ * (‖B‖ * (‖A‖ * ‖W‖)) := by
          rw [norm_dynamics]
          gcongr
          exact norm_boxAverage_le n W
      _ = K := by ring
  let M : ℝ := ‖ω.functional‖ * ‖A‖ * ‖W‖
  have hM : 0 ≤ M := by positivity
  have hconv0_pt : ∀ t : ℝ, Tendsto (fun n => F n (t : ℂ)) atTop
      (𝓝 (limitFunctional hd hω_ti W (A * dynamics C t B))) := fun t => by
    have hsub := (tendsto_limitFunctional hd hω_ti W (A * dynamics C t B)).sub
      (tendsto_comm_boxAverage_state hd ω A W (dynamics C t B))
    rw [sub_zero] at hsub
    refine hsub.congr fun n => ?_
    rw [hF0 n t, ← ql_map_sub]
    congr 1
    simp only [mul_sub, mul_assoc, sub_sub_cancel]
  have hconv0 : TendstoLocallyUniformly (fun n (t : ℝ) => F n (t : ℂ))
      (fun t => limitFunctional hd hω_ti W (A * dynamics C t B)) atTop := by
    refine tendstoLocallyUniformly_of_continuous_bound (dynamics_continuous C B) hM (fun n s t => ?_)
      hconv0_pt
    rw [hF0 n s, hF0 n t, ← ql_map_sub, ← mul_sub]
    calc ‖ω.functional (A * boxAverage n W * (dynamics C s B - dynamics C t B))‖
        ≤ ‖ω.functional‖ * ‖A * boxAverage n W * (dynamics C s B - dynamics C t B)‖ :=
          ω.functional.le_opNorm _
      _ ≤ ‖ω.functional‖ * (‖A‖ * ‖boxAverage n W‖ * ‖dynamics C s B - dynamics C t B‖) := by
          gcongr
          calc ‖A * boxAverage n W * (dynamics C s B - dynamics C t B)‖
              ≤ ‖A * boxAverage n W‖ * ‖dynamics C s B - dynamics C t B‖ := norm_mul_le _ _
            _ ≤ ‖A‖ * ‖boxAverage n W‖ * ‖dynamics C s B - dynamics C t B‖ := by
                gcongr
                exact norm_mul_le _ _
      _ ≤ ‖ω.functional‖ * (‖A‖ * ‖W‖ * ‖dynamics C s B - dynamics C t B‖) := by
          gcongr
          exact norm_boxAverage_le n W
      _ = M * ‖dynamics C s B - dynamics C t B‖ := by ring
  have hconvβ_pt : ∀ t : ℝ, Tendsto (fun n => F n ((t : ℂ) + Complex.I * β)) atTop
      (𝓝 (limitFunctional hd hω_ti W (dynamics C t B * A))) := fun t => by
    refine (tendsto_limitFunctional hd hω_ti W (dynamics C t B * A)).congr fun n => ?_
    rw [hFβ n t, mul_assoc]
  have hconvβ : TendstoLocallyUniformly (fun n (t : ℝ) => F n ((t : ℂ) + Complex.I * β))
      (fun t => limitFunctional hd hω_ti W (dynamics C t B * A)) atTop := by
    refine tendstoLocallyUniformly_of_continuous_bound (dynamics_continuous C B) hM (fun n s t => ?_)
      hconvβ_pt
    rw [hFβ n s, hFβ n t, ← ql_map_sub, ← sub_mul]
    calc ‖ω.functional ((dynamics C s B - dynamics C t B) * (A * boxAverage n W))‖
        ≤ ‖ω.functional‖ * ‖(dynamics C s B - dynamics C t B) * (A * boxAverage n W)‖ :=
          ω.functional.le_opNorm _
      _ ≤ ‖ω.functional‖ * (‖dynamics C s B - dynamics C t B‖ * (‖A‖ * ‖boxAverage n W‖)) := by
          gcongr
          calc ‖(dynamics C s B - dynamics C t B) * (A * boxAverage n W)‖
              ≤ ‖dynamics C s B - dynamics C t B‖ * ‖A * boxAverage n W‖ := norm_mul_le _ _
            _ ≤ ‖dynamics C s B - dynamics C t B‖ * (‖A‖ * ‖boxAverage n W‖) := by
                gcongr
                exact norm_mul_le _ _
      _ ≤ ‖ω.functional‖ * (‖dynamics C s B - dynamics C t B‖ * (‖A‖ * ‖W‖)) := by
          gcongr
          exact norm_boxAverage_le n W
      _ = M * ‖dynamics C s B - dynamics C t B‖ := by ring
  obtain ⟨f, _, hf_diff, hf_bound, hf0, hfβ⟩ :=
    HeisenbergStrip.bounded_strip_limit hω_kms.1 hK hFd hFb hzero htop hconv0 hconvβ
  exact ⟨f, hf_diff, ⟨K, hf_bound⟩, hf0, hfβ⟩

private lemma scaledPosState_isKMS {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    (f : QuasiLocal d C.S_twice →L[ℂ] ℂ) {s : ℝ} (hs : 0 < s)
    (h1 : f 1 = (s : ℂ))
    (hpos : ∀ Y, (f (star Y * Y)).im = 0 ∧ 0 ≤ (f (star Y * Y)).re)
    (hstrip : ∀ A B : QuasiLocal d C.S_twice, ∃ F : ℂ → ℂ,
      DiffContOnCl ℂ F (HeisenbergStrip.openStrip β) ∧
      (∃ M : ℝ, ∀ z ∈ HeisenbergStrip.closedStrip β, ‖F z‖ ≤ M) ∧
      (∀ t : ℝ, F (t : ℂ) = f (A * dynamics C t B)) ∧
      (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = f (dynamics C t B * A))) :
    IsKMS C β (scaledPosState f hs h1 hpos) := by
  apply isKMS_of_strip hβ
  intro A B
  obtain ⟨F, hFd, ⟨M, hM⟩, h0, htop⟩ := hstrip A B
  refine ⟨fun z => ((s⁻¹ : ℝ) : ℂ) * F z,
    { differentiableOn := hFd.differentiableOn.const_mul _,
      continuousOn := continuousOn_const.mul hFd.continuousOn },
    ⟨‖((s⁻¹ : ℝ) : ℂ)‖ * max M 0, ?_⟩, ?_, ?_⟩
  · intro z hz
    rw [norm_mul]
    gcongr
    exact (hM z hz).trans (le_max_left M 0)
  · intro t
    beta_reduce
    rw [h0 t, scaledPosState_apply]
  · intro t
    beta_reduce
    rw [htop t, scaledPosState_apply]

/-! ### Extreme points of the set of translation-invariant KMS states -/

private def KSet {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) : Set (State d C.S_twice) :=
  {ω | TranslationInvariant ω ∧ IsKMS C β ω}

private def IsExtremeKMS {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ)
    (ω : State d C.S_twice) : Prop :=
  TranslationInvariant ω ∧ IsKMS C β ω ∧
    ∀ ω₁ ω₂ : State d C.S_twice,
      TranslationInvariant ω₁ → IsKMS C β ω₁ →
      TranslationInvariant ω₂ → IsKMS C β ω₂ →
      ∀ s : ℝ, 0 < s → s < 1 →
        ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional →
        ω₁.functional = ω.functional ∧ ω₂.functional = ω.functional

private lemma kSet_seqClosed {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    SeqClosed (KSet C β) := by
  intro η η₀ hη hlim
  refine ⟨?_, ?_⟩
  · intro x A
    have h1 := hlim (translation d C.S_twice x A)
    have h2 : Tendsto (fun k => (η k).functional (translation d C.S_twice x A)) atTop
        (𝓝 (η₀.functional A)) :=
      (hlim A).congr fun k => ((hη k).1 x A).symm
    exact tendsto_nhds_unique h1 h2
  · have hbdd : ∃ M : ℝ, ∀ k, ‖(η k).functional‖ ≤ M := by
      refine banach_steinhaus (g := fun k => (η k).functional) fun X => ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim X) 1 zero_lt_one
      refine ⟨(‖η₀.functional X‖ + 1) + ∑ j ∈ Finset.range N, ‖(η j).functional X‖, fun k => ?_⟩
      by_cases hk : k < N
      · have hle : ‖(η k).functional X‖ ≤ ∑ j ∈ Finset.range N, ‖(η j).functional X‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg ((η j).functional X))
            (Finset.mem_range.mpr hk)
        linarith [norm_nonneg (η₀.functional X)]
      · have hge : N ≤ k := Nat.le_of_not_lt hk
        have hd : ‖(η k).functional X - η₀.functional X‖ < 1 := by
          simpa [dist_eq_norm] using hN k hge
        have htri : ‖(η k).functional X‖ ≤
            ‖(η k).functional X - η₀.functional X‖ + ‖η₀.functional X‖ := by
          simpa [sub_add_cancel] using
            norm_add_le ((η k).functional X - η₀.functional X) (η₀.functional X)
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖(η j).functional X‖ :=
          Finset.sum_nonneg fun j _ => norm_nonneg _
        linarith
    obtain ⟨M, hM⟩ := hbdd
    apply isKMS_of_strip hβ
    intro A B
    choose F hFd hFb hF0 hFβ using fun k => isKMS_strip (hη k).2 A B
    let K : ℝ := max M 0 * (‖A‖ * ‖B‖)
    have hK : 0 ≤ K := by positivity
    have hM' : ∀ k, ‖(η k).functional‖ ≤ max M 0 := fun k => (hM k).trans (le_max_left M 0)
    have hzero : ∀ k (t : ℝ), ‖F k (t : ℂ)‖ ≤ K := fun k t => by
      rw [hF0 k t]
      calc ‖(η k).functional (A * dynamics C t B)‖
          ≤ ‖(η k).functional‖ * ‖A * dynamics C t B‖ := (η k).functional.le_opNorm _
        _ ≤ max M 0 * (‖A‖ * ‖dynamics C t B‖) :=
            mul_le_mul (hM' k) (norm_mul_le _ _) (norm_nonneg _) (le_max_right M 0)
        _ = K := by rw [norm_dynamics]
    have htop : ∀ k (t : ℝ), ‖F k ((t : ℂ) + Complex.I * β)‖ ≤ K := fun k t => by
      rw [hFβ k t]
      calc ‖(η k).functional (dynamics C t B * A)‖
          ≤ ‖(η k).functional‖ * ‖dynamics C t B * A‖ := (η k).functional.le_opNorm _
        _ ≤ max M 0 * (‖dynamics C t B‖ * ‖A‖) :=
            mul_le_mul (hM' k) (norm_mul_le _ _) (norm_nonneg _) (le_max_right M 0)
        _ = K := by rw [norm_dynamics]; ring
    have hconv0 : TendstoLocallyUniformly (fun k (t : ℝ) => F k (t : ℂ))
        (fun t => η₀.functional (A * dynamics C t B)) atTop := by
      simpa [hF0] using state_limit_dynamics_locallyUniform C hlim
        (ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice) A) B
    have hconvβ : TendstoLocallyUniformly (fun k (t : ℝ) => F k ((t : ℂ) + Complex.I * β))
        (fun t => η₀.functional (dynamics C t B * A)) atTop := by
      simpa [hFβ] using state_limit_dynamics_locallyUniform C hlim
        ((ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice)).flip A) B
    obtain ⟨f, _, hf_diff, hf_bound, hf0, hfβ⟩ :=
      HeisenbergStrip.bounded_strip_limit hβ hK hFd hFb hzero htop hconv0 hconvβ
    exact ⟨f, hf_diff, ⟨K, hf_bound⟩, hf0, hfβ⟩

private structure IsKMSFace {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ)
    (F : Set (State d C.S_twice)) : Prop where
  nonempty : F.Nonempty
  sub_kms : ∀ ω ∈ F, TranslationInvariant ω ∧ IsKMS C β ω
  seqClosed : SeqClosed F
  face : ∀ ω ω₁ ω₂ : State d C.S_twice, ω ∈ F →
    TranslationInvariant ω₁ → IsKMS C β ω₁ →
    TranslationInvariant ω₂ → IsKMS C β ω₂ →
    ∀ s : ℝ, 0 < s → s < 1 →
      ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional →
      ω₁ ∈ F ∧ ω₂ ∈ F

private lemma kmsFace_zero {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    IsKMSFace C β (KSet C β) where
  nonempty := exists_invariant_kms C hβ
  sub_kms := fun _ h => h
  seqClosed := kSet_seqClosed C hβ
  face := fun _ _ _ _ h1t h1k h2t h2k _ _ _ _ => ⟨⟨h1t, h1k⟩, ⟨h2t, h2k⟩⟩

private lemma kmsFace_slice {d : ℕ} {C : FiniteRangeCoupling d} {β : ℝ}
    {F : Set (State d C.S_twice)} (hF : IsKMSFace C β F)
    {φ : State d C.S_twice → ℝ} (hcont : SeqCont φ) (haff : SeqAffine φ) :
    IsKMSFace C β {ω ∈ F | ∀ ω' ∈ F, φ ω ≤ φ ω'} where
  nonempty := exists_min_on_seqClosed hF.nonempty hF.seqClosed hcont
  sub_kms := fun ω h => hF.sub_kms ω h.1
  seqClosed := fun η η₀ hη hlim =>
    ⟨hF.seqClosed η η₀ (fun k => (hη k).1) hlim, fun ω' hω' =>
      le_of_tendsto (hcont η η₀ hlim) (Eventually.of_forall fun k => (hη k).2 ω' hω')⟩
  face := fun ω ω₁ ω₂ hω h1t h1k h2t h2k s h0 h1 hmix => by
    obtain ⟨h1F, h2F⟩ := hF.face ω ω₁ ω₂ hω.1 h1t h1k h2t h2k s h0 h1 hmix
    have hmin1 : φ ω ≤ φ ω₁ := hω.2 ω₁ h1F
    have hmin2 : φ ω ≤ φ ω₂ := hω.2 ω₂ h2F
    have hlin : φ ω = s * φ ω₁ + (1 - s) * φ ω₂ := haff ω ω₁ ω₂ s hmix
    have hle1 : φ ω₁ ≤ φ ω := by nlinarith
    have hle2 : φ ω₂ ≤ φ ω := by nlinarith
    exact ⟨⟨h1F, fun ω' hω' => le_trans hle1 (hω.2 ω' hω')⟩,
      ⟨h2F, fun ω' hω' => le_trans hle2 (hω.2 ω' hω')⟩⟩

private lemma exists_extreme_kms {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    ∃ ω : State d C.S_twice, IsExtremeKMS C β ω := by
  haveI : Nonempty (LocalKey d C.S_twice) := ⟨⟨∅, fun _ => 0, fun _ => 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (LocalKey d C.S_twice)
  let seq : ℕ → QuasiLocal d C.S_twice := fun n => keyObs (enum n)
  let ψ : ℕ → State d C.S_twice → ℝ := fun n =>
    if n % 2 = 0 then fun η => (η.functional (seq (n / 2))).re
    else fun η => (η.functional (seq (n / 2))).im
  have hψ_cont : ∀ n, SeqCont (ψ n) := fun n => by
    dsimp only [ψ]
    split_ifs
    · exact seqCont_re (seq (n / 2))
    · exact seqCont_im (seq (n / 2))
  have hψ_aff : ∀ n, SeqAffine (ψ n) := fun n => by
    dsimp only [ψ]
    split_ifs
    · exact seqAffine_re (seq (n / 2))
    · exact seqAffine_im (seq (n / 2))
  let F : ℕ → Set (State d C.S_twice) :=
    Nat.rec (KSet C β) (fun n Fn => {ω' ∈ Fn | ∀ ω'' ∈ Fn, ψ n ω' ≤ ψ n ω''})
  have hF_good : ∀ n, IsKMSFace C β (F n) := fun n => by
    induction n with
    | zero => exact kmsFace_zero C hβ
    | succ n ih => exact kmsFace_slice ih (hψ_cont n) (hψ_aff n)
  have hF_anti : ∀ {m n : ℕ}, m ≤ n → F n ⊆ F m := by
    intro m n hmn
    induction hmn with
    | refl => exact subset_rfl
    | step _ ih => exact fun x hx => ih hx.1
  choose η hη using fun n => (hF_good n).nonempty
  obtain ⟨ω_star, κ, hκ, hlim⟩ := state_subsequence η
  have hω_star : ∀ n, ω_star ∈ F n := by
    intro n
    refine (hF_good n).seqClosed (fun k => η (κ (k + n))) ω_star ?_ ?_
    · intro k
      have hle : n ≤ κ (k + n) := le_trans (Nat.le_add_left n k) (hκ.id_le (k + n))
      exact hF_anti hle (hη (κ (k + n)))
    · intro A
      exact (hlim A).comp (tendsto_add_atTop_nat n)
  have hω_star_kms : TranslationInvariant ω_star ∧ IsKMS C β ω_star := hω_star 0
  refine ⟨ω_star, hω_star_kms.1, hω_star_kms.2, fun ω₁ ω₂ h1t h1k h2t h2k s h0 h1 hmix => ?_⟩
  have hmem : ∀ n, ω₁ ∈ F n ∧ ω₂ ∈ F n := fun n =>
    (hF_good n).face ω_star ω₁ ω₂ (hω_star n) h1t h1k h2t h2k s h0 h1 hmix
  have heq_ψ : ∀ n, ψ n ω₁ = ψ n ω_star ∧ ψ n ω₂ = ψ n ω_star := fun n => by
    have h1_in := (hmem (n + 1)).1
    have h2_in := (hmem (n + 1)).2
    have hs_in := hω_star (n + 1)
    exact ⟨le_antisymm (h1_in.2 ω_star (hω_star n)) (hs_in.2 ω₁ (hmem n).1),
      le_antisymm (h2_in.2 ω_star (hω_star n)) (hs_in.2 ω₂ (hmem n).2)⟩
  have hseq_eq : ∀ k,
      ω₁.functional (seq k) = ω_star.functional (seq k) ∧
      ω₂.functional (seq k) = ω_star.functional (seq k) := by
    intro k
    have hre := heq_ψ (2 * k)
    have him := heq_ψ (2 * k + 1)
    have heven : (2 * k) % 2 = 0 := by omega
    have hdiv0 : (2 * k) / 2 = k := by omega
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have h1re : (ω₁.functional (seq k)).re = (ω_star.functional (seq k)).re := by
      simpa [ψ, heven, hdiv0] using hre.1
    have h2re : (ω₂.functional (seq k)).re = (ω_star.functional (seq k)).re := by
      simpa [ψ, heven, hdiv0] using hre.2
    have h1im : (ω₁.functional (seq k)).im = (ω_star.functional (seq k)).im := by
      simpa [ψ, hodd, hdiv1] using him.1
    have h2im : (ω₂.functional (seq k)).im = (ω_star.functional (seq k)).im := by
      simpa [ψ, hodd, hdiv1] using him.2
    exact ⟨Complex.ext h1re h1im, Complex.ext h2re h2im⟩
  exact ⟨state_ext_of_seq henum (fun k => (hseq_eq k).1),
    state_ext_of_seq henum (fun k => (hseq_eq k).2)⟩

/-! ### An extreme translation-invariant KMS state is ergodic -/

private lemma limitFunctional_eq_smul_unitInterval {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ}
    {ω : State d C.S_twice} (hω : IsExtremeKMS C β ω)
    {A B C_obs : QuasiLocal d C.S_twice}
    (hB : A = star B * B) (hC : 1 - A = star C_obs * C_obs)
    (X : QuasiLocal d C.S_twice) :
    limitFunctional (by have := C.hd; omega) hω.1 A X = ω.functional A * ω.functional X := by
  have hd : 1 ≤ d := by have := C.hd; omega
  have hA_pos : (ω.functional A).im = 0 ∧ 0 ≤ (ω.functional A).re := by
    rw [hB]
    exact ω.positive B
  have h1A_pos : (ω.functional (1 - A)).im = 0 ∧ 0 ≤ (ω.functional (1 - A)).re := by
    rw [hC]
    exact ω.positive C_obs
  set s : ℝ := (ω.functional A).re
  have hωA : ω.functional A = (s : ℂ) := by
    apply Complex.ext
    · simp [s]
    · simp [hA_pos.1]
  have hs_nn : 0 ≤ s := hA_pos.2
  have hs_le : s ≤ 1 := by
    have h1 : ω.functional (1 - A) = ((1 - s : ℝ) : ℂ) := by
      rw [ql_map_sub, ω.normalized, hωA]
      push_cast
      ring
    have h2 := h1A_pos.2
    rw [h1, Complex.ofReal_re] at h2
    linarith
  let lam := limitFunctional hd hω.1 A
  have h1 : lam 1 = (s : ℂ) := by rw [limitFunctional_one, hωA]
  have hpos1 : ∀ Y, (lam (star Y * Y)).im = 0 ∧ 0 ≤ (lam (star Y * Y)).re :=
    limitFunctional_positive hd hω.1 hB
  have hsub : ∀ Y, (ω.functional - lam) Y = limitFunctional hd hω.1 (1 - A) Y := fun Y => by
    simp only [lam, ContinuousLinearMap.sub_apply]
    exact (limitFunctional_one_sub hd hω.1 A Y).symm
  have hpos2 : ∀ Y, ((ω.functional - lam) (star Y * Y)).im = 0 ∧
      0 ≤ ((ω.functional - lam) (star Y * Y)).re := fun Y => by
    rw [hsub]
    exact limitFunctional_positive hd hω.1 hC Y
  by_cases hs0 : s = 0
  · have hlam0 : lam X = 0 := pos_eq_zero_of_one_eq_zero lam (clm_add lam) (clm_smul lam) hpos1
      (by rw [h1, hs0, Complex.ofReal_zero]) X
    rw [hωA, hs0, Complex.ofReal_zero, zero_mul]
    exact hlam0
  · by_cases hs1 : s = 1
    · have hg0 : limitFunctional hd hω.1 (1 - A) X = 0 :=
        pos_eq_zero_of_one_eq_zero (limitFunctional hd hω.1 (1 - A))
          (clm_add _) (clm_smul _) (limitFunctional_positive hd hω.1 hC)
          (by rw [limitFunctional_one, ql_map_sub, ω.normalized, hωA, hs1]; simp) X
      rw [limitFunctional_one_sub] at hg0
      rw [hωA, hs1, Complex.ofReal_one, one_mul]
      exact (sub_eq_zero.mp hg0).symm
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have hs_lt : s < 1 := lt_of_le_of_ne hs_le hs1
      have hs1_pos : 0 < 1 - s := by linarith
      have h2 : (ω.functional - lam) 1 = ((1 - s : ℝ) : ℂ) := by
        simp only [ContinuousLinearMap.sub_apply, ω.normalized, h1]
        push_cast
        ring
      let ω₁ := scaledPosState lam hs_pos h1 hpos1
      let ω₂ := scaledPosState (ω.functional - lam) hs1_pos h2 hpos2
      have hω₁_ti : TranslationInvariant ω₁ :=
        scaledPosState_ti lam hs_pos h1 hpos1 (limitFunctional_translation hd hω.1 A)
      have hω₂_ti : TranslationInvariant ω₂ :=
        scaledPosState_ti (ω.functional - lam) hs1_pos h2 hpos2 fun v Y => by
          rw [hsub, hsub]
          exact limitFunctional_translation hd hω.1 (1 - A) v Y
      have hω₁_kms : IsKMS C β ω₁ :=
        scaledPosState_isKMS C hω.2.1.1 lam hs_pos h1 hpos1
          (limitFunctional_kms_strip C hω.1 hω.2.1 A)
      have hω₂_kms : IsKMS C β ω₂ :=
        scaledPosState_isKMS C hω.2.1.1 (ω.functional - lam) hs1_pos h2 hpos2 fun A₁ B₁ => by
          obtain ⟨F, hFd, hFb, hF0, hFβ⟩ :=
            limitFunctional_kms_strip C hω.1 hω.2.1 (1 - A) A₁ B₁
          exact ⟨F, hFd, hFb, fun t => by rw [hF0 t, ← hsub], fun t => by rw [hFβ t, ← hsub]⟩
      have hmix : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional :=
        convex_split ω.functional lam hs_pos hs1_pos h1 hpos1 h2 hpos2
      have hω₁_eq : ω₁.functional = ω.functional :=
        (hω.2.2 ω₁ ω₂ hω₁_ti hω₁_kms hω₂_ti hω₂_kms s hs_pos hs_lt hmix).1
      have hval := congrArg (fun f : QuasiLocal d C.S_twice →L[ℂ] ℂ => f X) hω₁_eq
      dsimp only [ω₁] at hval
      rw [scaledPosState_apply] at hval
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      change lam X = ω.functional A * ω.functional X
      rw [hωA, ← hval, ← mul_assoc]
      have hmul : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast
        exact mul_inv_cancel₀ hsne
      rw [hmul, one_mul]

/-- In a state in which averages over boxes split off, they have no fluctuations. -/
private lemma mean_square_of_product {d ℓ : ℕ} (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) {A : QuasiLocal d ℓ} (hAstar : star A = A)
    (hprod : ∀ X, limitFunctional hd hω A X = ω.functional A * ω.functional X) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (ω.functional A ^ 2)) := by
  have hlim_k (k : ℕ) :
      Tendsto (fun n => ω.functional (boxAverage k A * boxAverage n A)) atTop
        (𝓝 (ω.functional A ^ 2)) := by
    have h := tendsto_limitFunctional hd hω A (boxAverage k A)
    rw [hprod (boxAverage k A), state_boxAverage_eq hω k A, ← sq] at h
    exact h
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
  have hsplit : ω.functional (boxAverage n A * boxAverage n A) - ω.functional A ^ 2 =
      ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A) +
        (ω.functional (boxAverage N₀ A * boxAverage n A) - ω.functional A ^ 2) := by
    rw [sub_mul, ql_map_sub]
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
  have h2 : ‖ω.functional (boxAverage N₀ A * boxAverage n A) - ω.functional A ^ 2‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN₁ n hn1
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A component of a mixture has small averages where the mixture has small mean squares. -/
private lemma mix_square_le {d ℓ : ℕ} {ω ω₁ ω₂ : State d ℓ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hmix : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional)
    (Y : QuasiLocal d ℓ) :
    s * ‖ω₁.functional Y‖ ^ 2 ≤ (ω.functional (star Y * Y)).re := by
  have hcs : ‖ω₁.functional Y‖ ^ 2 ≤ (ω₁.functional (star Y * Y)).re := by
    have h1 : stateSemi ω₁ 1 ^ 2 = 1 := by
      rw [stateSemi_sq, star_one, one_mul, ω₁.normalized, Complex.one_re]
    have h := state_cauchy_schwarz ω₁ 1 Y
    rw [star_one, one_mul] at h
    calc ‖ω₁.functional Y‖ ^ 2 ≤ (stateSemi ω₁ 1 * stateSemi ω₁ Y) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (ω₁.functional (star Y * Y)).re := by rw [mul_pow, h1, one_mul, stateSemi_sq]
  have hval : (ω.functional (star Y * Y)).re =
      s * (ω₁.functional (star Y * Y)).re + (1 - s) * (ω₂.functional (star Y * Y)).re := by
    have h : ω.functional (star Y * Y) = (s : ℂ) * ω₁.functional (star Y * Y) +
        ((1 - s : ℝ) : ℂ) * ω₂.functional (star Y * Y) := by
      rw [hmix, clm_add_apply, clm_smul_apply, clm_smul_apply]
    rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h2 : 0 ≤ (1 - s) * (ω₂.functional (star Y * Y)).re :=
    mul_nonneg (by linarith) (ω₂.positive Y).2
  have h3 := mul_le_mul_of_nonneg_left hcs hs0.le
  linarith

open scoped ComplexStarModule in
private lemma exists_selfAdjoint_decomp {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    [StarModule ℂ E] (A : E) :
    ∃ A₁ A₂ : E, star A₁ = A₁ ∧ star A₂ = A₂ ∧ A = A₁ + Complex.I • A₂ :=
  ⟨(realPart A : E), (imaginaryPart A : E), (realPart A).2, (imaginaryPart A).2,
    (realPart_add_I_smul_imaginaryPart A).symm⟩

private lemma state_eq_of_unitInterval {d ℓ : ℕ} {ω₁ ω : State d ℓ}
    (h : ∀ A B B' : QuasiLocal d ℓ, A = star B * B → 1 - A = star B' * B' →
      ω₁.functional A = ω.functional A) :
    ω₁.functional = ω.functional := by
  have hsa : ∀ A : QuasiLocal d ℓ, star A = A → ω₁.functional A = ω.functional A := by
    intro A hA
    obtain ⟨a, b, A', B, B', hdecomp, hB, hB'⟩ := exists_unitInterval_decomp hA
    have hval : ∀ η : State d ℓ, η.functional A = (a : ℂ) * η.functional A' + (b : ℂ) := by
      intro η
      conv_lhs => rw [hdecomp]
      rw [ql_map_add, ql_map_smul, ql_map_smul, η.normalized, mul_one]
    rw [hval ω₁, hval ω, h A' B B' hB hB']
  refine ContinuousLinearMap.ext fun A => ?_
  obtain ⟨A₁, A₂, h1, h2, hA⟩ := exists_selfAdjoint_decomp A
  have hval : ∀ η : State d ℓ,
      η.functional A = η.functional A₁ + Complex.I * η.functional A₂ := by
    intro η
    conv_lhs => rw [hA]
    rw [ql_map_add, ql_map_smul]
  rw [hval ω₁, hval ω, hsa A₁ h1, hsa A₂ h2]

private lemma isErgodic_of_isExtremeKMS {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ}
    {ω : State d C.S_twice} (hω : IsExtremeKMS C β ω) : IsErgodic ω := by
  have hd : 1 ≤ d := by have := C.hd; omega
  refine ⟨hω.1, fun ω₁ ω₂ hω₁ hω₂ s hs0 hs1 hmix => ?_⟩
  have h1 : ω₁.functional = ω.functional := by
    refine state_eq_of_unitInterval fun A B B' hB hB' => ?_
    have hA : star A = A := by rw [hB, star_mul, star_star]
    have hc : star (ω.functional A) = ω.functional A := by rw [← state_star, hA]
    have hsq := mean_square_of_product hd hω.1 hA (limitFunctional_eq_smul_unitInterval C hω hB hB')
    have hle : ∀ n, s * ‖ω₁.functional A - ω.functional A‖ ^ 2 ≤
        (ω.functional (boxAverage n A * boxAverage n A) - ω.functional A ^ 2).re := by
      intro n
      let Y : QuasiLocal d C.S_twice := (1 : ℂ) • boxAverage n A + (-ω.functional A) • 1
      have hY : star Y = Y := by
        change star ((1 : ℂ) • boxAverage n A + (-ω.functional A) • (1 : QuasiLocal d C.S_twice)) = _
        rw [star_add, star_smul, star_smul, star_one, star_one, star_neg, hc, star_boxAverage, hA]
      have h := mix_square_le hs0 hs1 hmix Y
      have hY1 : ω₁.functional Y = ω₁.functional A - ω.functional A := by
        change ω₁.functional ((1 : ℂ) • boxAverage n A + (-ω.functional A) • 1) = _
        rw [ql_map_add, ql_map_smul, ql_map_smul, state_boxAverage_eq hω₁, ω₁.normalized]
        ring
      have hYY : ω.functional (star Y * Y) =
          ω.functional (boxAverage n A * boxAverage n A) - ω.functional A ^ 2 := by
        rw [hY]
        refine (state_sq_linear_combo ω 1 (-ω.functional A) (boxAverage n A)).trans ?_
        rw [state_boxAverage_eq hω.1]
        ring
      rwa [hY1, hYY] at h
    have hzero : Tendsto (fun n =>
        (ω.functional (boxAverage n A * boxAverage n A) - ω.functional A ^ 2).re) atTop (𝓝 0) := by
      have h := hsq.sub (tendsto_const_nhds (x := ω.functional A ^ 2))
      rw [sub_self] at h
      exact (Complex.continuous_re.tendsto' 0 0 Complex.zero_re).comp h
    have hnonpos : s * ‖ω₁.functional A - ω.functional A‖ ^ 2 ≤ 0 := ge_of_tendsto' hzero hle
    have hnorm : ‖ω₁.functional A - ω.functional A‖ ^ 2 ≤ 0 := by
      by_contra hpos
      exact absurd (mul_pos hs0 (not_le.mp hpos)) (not_lt.mpr hnonpos)
    have h0 : ‖ω₁.functional A - ω.functional A‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hnorm (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  refine ⟨h1, ContinuousLinearMap.ext fun X => ?_⟩
  have h : ω.functional X = (s : ℂ) * ω₁.functional X + ((1 - s : ℝ) : ℂ) * ω₂.functional X := by
    conv_lhs => rw [hmix]
    rw [clm_add_apply, clm_smul_apply, clm_smul_apply]
  rw [h1] at h
  have hne : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine mul_left_cancel₀ hne ?_
  push_cast at h ⊢
  linear_combination -h

/-- For every `β > 0` there is an ergodic KMS state. -/
theorem exists_ergodic_kms {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    ∃ ω : State d C.S_twice, IsErgodic ω ∧ IsKMS C β ω := by
  obtain ⟨ω, hω⟩ := exists_extreme_kms C hβ
  exact ⟨ω, isErgodic_of_isExtremeKMS C hω, hω.2.1⟩

end HeisenbergDyson
