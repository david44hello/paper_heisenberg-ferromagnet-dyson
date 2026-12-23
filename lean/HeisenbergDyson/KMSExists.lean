-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DynamicsLimit
public import OAI.MathematicalPhysics.Heisenberg.SpinAveragedKMS

@[expose] public section

/-!
# A translation-invariant KMS state exists

Take the Gibbs states of the free-boundary Hamiltonians on the cubes `Λ_N` and average each one over
the translations by the sites of its cube. A limit of these averages is translation invariant. It is
a KMS state, because for all but a small part of the sites `x` of `Λ_N` the translated cube
`Λ_N - x` contains a large cube around the origin, and there the dynamics of the finite volume is
close to the dynamics of the infinite volume, uniformly for times in a compact set.

The steps follow the proof for the nearest-neighbor Hamiltonian in OpenAI's files SpinExhaustion,
SpinDeep, SpinAverageBoundary and SpinAveragedKMS (Apache 2.0) in
OAI/MathematicalPhysics/Heisenberg.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section
open scoped Classical BigOperators ComplexConjugate Topology NNReal
open Filter HeisenbergFerromagnet OAI OAI.Heisenberg

namespace HeisenbergDyson

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-! ### The dynamics along any growing sequence of volumes -/

lemma localGenerator_pow_stabilizes_exhausting (Γ : ℕ → Finset (Site d))
    (hΓ : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop, F ⊆ Γ n) (F : Finset (Site d))
    {A : QuasiLocal d C.S_twice} (hA : A ∈ localAlgebra d C.S_twice (F : Set (Site d))) (n : ℕ) :
    ∃ B : QuasiLocal d C.S_twice, ∀ᶠ m : ℕ in atTop, ((localGenerator C (Γ m)) ^ n) A = B := by
  let : Monoid (QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice) := inferInstance
  have hh : ∀ n : ℕ, ∃ (G : Finset (Site d)) (B : QuasiLocal d C.S_twice),
      B ∈ localAlgebra d C.S_twice (G : Set (Site d)) ∧
      ∀ᶠ m : ℕ in atTop, ((localGenerator C (Γ m)) ^ n) A = B := by
    intro n
    induction n with
    | zero => exact ⟨F, A, hA, by simp⟩
    | succ n ih =>
      obtain ⟨G, B, hB, hlim⟩ := ih
      refine ⟨G ∪ interactionNeighborhood C G, localGenerator C (interactionNeighborhood C G) B,
        localGenerator_local C _ G hB, ?_⟩
      filter_upwards [hlim, hΓ (interactionNeighborhood C G)] with m hm hmG
      rw [pow_succ', mul_apply_eq_comp, hm]
      exact localGenerator_stable C _ G hmG hB
  obtain ⟨_, B, _, hlim⟩ := hh n
  exact ⟨B, hlim⟩

lemma localDynamics_exhausting_exists (Γ : ℕ → Finset (Site d))
    (hΓ : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop, F ⊆ Γ n) (t : ℝ)
    (A : QuasiLocal d C.S_twice) :
    ∃ B, Tendsto (fun n => localDynamics C (Γ n) t A) atTop (𝓝 B) := by
  let K : ℝ := 2 * C.support.card * (C.wSite * bondBound d C.S_twice)
  have hK : 0 ≤ K := (localGenerator_localDecomposition C ∅).nonneg
  let δ : ℝ := 1 / (K + 1)
  have hδ : 0 < δ := one_div_pos.mpr (by linarith)
  have hs : ∀ t : ℝ, |t| < δ → ∀ A : QuasiLocal d C.S_twice, ∃ B,
      Tendsto (fun n => localDynamics C (Γ n) t A) atTop (𝓝 B) := by
    intro t ht
    apply IsometricLimits.limit_on_dense (fun n => localDynamics C (Γ n) t)
      (fun n => localDynamics_isometry C _ _) (localCore d C.S_twice)
      (localCore_dense d C.S_twice)
    intro A hA
    obtain ⟨F, hF⟩ := localCore_finite_support hA
    have hz : ‖(t : ℂ)‖ * K < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp ht
      nlinarith [abs_nonneg t]
    have hh := SpinEvolution.local_exponential_converges
      (fun n => localGenerator C (Γ n)) (SupportedOnAtMost d C.S_twice) K
      (fun n => localGenerator_localDecomposition C (Γ n)) F.card A
      ⟨F, Nat.le_succ _, hF⟩ (t : ℂ) hz (localGenerator_pow_stabilizes_exhausting C Γ hΓ F hF)
    simpa only [← localDynamics_generator] using hh
  exact IsometricLimits.all_times (fun n => localDynamics C (Γ n))
    (fun n t => localDynamics_isometry C _ _) (fun n A => localDynamics_zero C _ _)
    (fun n s t A => localDynamics_group C _ _ _ _) δ hδ hs t A

/-- The dynamics of the volumes `Γ n` converges to `dynamics C t` for every sequence of finite sets
that contains each finite set from some index on. -/
theorem localDynamics_tendsto_exhausting (Γ : ℕ → Finset (Site d))
    (hΓ : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop, F ⊆ Γ n) (t : ℝ)
    (A : QuasiLocal d C.S_twice) :
    Tendsto (fun n => localDynamics C (Γ n) t A) atTop (𝓝 (dynamics C t A)) := by
  let Δ : ℕ → Finset (Site d) := fun n => if n % 2 = 0 then cube d (n / 2) else Γ (n / 2)
  have hΔ : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop, F ⊆ Δ n := by
    intro F
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hΓ F)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_subset_box F)
    refine eventually_atTop.mpr ⟨2 * (max N M) + 2, fun n hn => ?_⟩
    dsimp only [Δ]
    split_ifs
    · exact hM _ (by omega)
    · exact hN _ (by omega)
  obtain ⟨B, hB⟩ := localDynamics_exhausting_exists C Δ hΔ t A
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  have he : Tendsto (fun n => localDynamics C (cube d n) t A) atTop (𝓝 B) := by
    convert hB.comp heven using 1
    funext n
    simp [Δ]
  have ho : Tendsto (fun n => localDynamics C (Γ n) t A) atTop (𝓝 B) := by
    convert hB.comp hodd using 1
    funext n
    simp [Δ, Nat.add_div]
  rwa [tendsto_nhds_unique he (localDynamics_tendsto C t A)] at ho

/-! ### Uniform convergence for times in a compact set -/

lemma localDynamics_hasDerivAt (Λ : Finset (Site d)) (A : QuasiLocal d C.S_twice) (t : ℝ) :
    HasDerivAt (fun s : ℝ => localDynamics C Λ s A)
      (localDynamics C Λ t (localGenerator C Λ A)) t := by
  simpa only [← localDynamics_generator] using
    SpinEvolution.exponential_derivative (localGenerator C Λ) A t

lemma localDynamics_local_lipschitz {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localCore d C.S_twice) :
    ∃ M : ℝ≥0, ∀ Λ : Finset (Site d), LipschitzWith M (fun t => localDynamics C Λ t A) := by
  obtain ⟨F, hF⟩ := localCore_finite_support hA
  let K : ℝ := 2 * C.support.card * (C.wSite * bondBound d C.S_twice)
  have hK : 0 ≤ K := (localGenerator_localDecomposition C ∅).nonneg
  let M : ℝ≥0 := ⟨K * (F.card + 1) * ‖A‖, by positivity⟩
  refine ⟨M, fun Λ => lipschitzWith_of_nnnorm_deriv_le
    (fun t => (localDynamics_hasDerivAt C Λ A t).differentiableAt) fun t => ?_⟩
  rw [(localDynamics_hasDerivAt C Λ A t).deriv]
  change ‖localDynamics C Λ t (localGenerator C Λ A)‖ ≤ M
  rw [norm_localDynamics]
  obtain ⟨r, g, hg, _, hbound⟩ := (localGenerator_localDecomposition C Λ).split F.card A
    ⟨F, Nat.le_succ _, hF⟩
  rw [hg]
  exact (norm_sum_le _ _).trans hbound

/-- The functions `t ↦ localDynamics C Λ t A` are equicontinuous, over all finite volumes `Λ`. -/
theorem localDynamics_equicontinuous (A : QuasiLocal d C.S_twice) :
    Equicontinuous (fun Λ : Finset (Site d) => fun t : ℝ => localDynamics C Λ t A) := by
  intro t
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨B, hB, hAB⟩ := (localCore_dense d C.S_twice).exists_dist_lt A
    (show 0 < ε / 8 by positivity)
  obtain ⟨M, hM⟩ := localDynamics_local_lipschitz C hB
  have hp : 0 < (4 : ℝ) * (M + 1) := by positivity
  refine ⟨ε / (4 * (M + 1)), div_pos hε hp, fun s hs Λ => ?_⟩
  have hl := (hM Λ).dist_le_mul t s
  have htime : dist t s < ε / (4 * (M + 1)) := by simpa [dist_comm] using hs
  have ht : (M : ℝ) * dist t s < ε / 4 := by
    have hm : 0 ≤ (M : ℝ) := M.property
    have hh := (lt_div_iff₀ hp).mp htime
    nlinarith [(dist_nonneg : 0 ≤ dist t s)]
  calc
    dist (localDynamics C Λ t A) (localDynamics C Λ s A) ≤
        dist (localDynamics C Λ t A) (localDynamics C Λ t B) +
        dist (localDynamics C Λ t B) (localDynamics C Λ s B) +
        dist (localDynamics C Λ s B) (localDynamics C Λ s A) := dist_triangle4 _ _ _ _
    _ = dist A B + dist (localDynamics C Λ t B) (localDynamics C Λ s B) + dist B A := by
      rw [(localDynamics_isometry C Λ t).dist_eq, (localDynamics_isometry C Λ s).dist_eq]
    _ < ε := by rw [dist_comm B A]; linarith

/-- Convergence along a growing sequence of volumes is uniform for times in a compact set. -/
theorem localDynamics_locallyUniform (Γ : ℕ → Finset (Site d))
    (hΓ : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop, F ⊆ Γ n) (A : QuasiLocal d C.S_twice) :
    TendstoLocallyUniformly (fun n t => localDynamics C (Γ n) t A)
      (fun t => dynamics C t A) atTop := by
  apply EquicontinuousLimits.locallyUniform
  · intro t
    exact (localDynamics_equicontinuous C A t).comp Γ
  · intro t
    exact localDynamics_tendsto_exhausting C Γ hΓ t A

/-- The function `t ↦ dynamics C t A` is norm continuous. -/
theorem dynamics_continuous (A : QuasiLocal d C.S_twice) : Continuous (fun t => dynamics C t A) :=
  (localDynamics_locallyUniform C (cube d) eventually_subset_box A).continuous
    (Eventually.of_forall fun n => (localDynamics_equicontinuous C A).continuous (cube d n)).frequently

/-- Every finite volume that contains a large cube has nearly the dynamics of the infinite volume,
uniformly for times in a compact set. -/
theorem localDynamics_deep_uniform (A : QuasiLocal d C.S_twice) (K : Set ℝ) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ Γ : Finset (Site d), box d r ⊆ Γ →
      ∀ t ∈ K, dist (localDynamics C Γ t A) (dynamics C t A) < ε := by
  by_contra! hn
  choose Γ hΓ t ht he using hn
  have hex : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop, F ⊆ Γ n := by
    intro F
    filter_upwards [eventually_subset_box F] with n hn
    exact hn.trans (hΓ n)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((localDynamics_locallyUniform C Γ hex A).tendstoLocallyUniformlyOn)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) ε hε).exists
  have hh := hn (t n) (ht n)
  rw [dist_comm] at hh
  exact (not_lt_of_ge (he n)) hh

/-! ### Translations -/

lemma translation_localHamiltonian (x : Site d) (Λ : Finset (Site d)) :
    translation d C.S_twice x (localHamiltonian C Λ) =
      localHamiltonian C (Λ.image (fun y => x + y)) := by
  have hsmul (c : ℂ) (B : QuasiLocal d C.S_twice) :
      translation d C.S_twice x (c • B) = c • translation d C.S_twice x B :=
    (translation d C.S_twice x).toAlgHom.toLinearMap.map_smul c B
  rw [localHamiltonian_eq_bond, localHamiltonian_eq_bond, hsmul]
  rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)]
  simp_rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)]
  simp only [map_sum, hsmul, translation_bond, add_sub_add_left_eq_sub]

lemma translation_localDynamics (x : Site d) (Λ : Finset (Site d)) (t : ℝ)
    (A : QuasiLocal d C.S_twice) :
    translation d C.S_twice x (localDynamics C Λ t A) =
      localDynamics C (Λ.image (fun y => x + y)) t (translation d C.S_twice x A) := by
  change translation d C.S_twice x (GibbsStrip.evolve (localHamiltonian C Λ) t A) = _
  rw [translation_evolve, translation_localHamiltonian]
  rfl

/-- The infinite-volume dynamics commutes with the translations. -/
theorem translation_dynamics (x : Site d) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    translation d C.S_twice x (dynamics C t A) =
      dynamics C t (translation d C.S_twice x A) := by
  have h1 := ((translationLinear d C.S_twice x).continuous.tendsto _).comp
    (localDynamics_tendsto C t A)
  have hex : ∀ F : Finset (Site d), ∀ᶠ n : ℕ in atTop,
      F ⊆ (cube d n).image (fun y => x + y) := by
    intro F
    filter_upwards [eventually_subset_box (F.image (fun y => -x + y))] with n hn
    intro y hy
    exact Finset.mem_image.mpr ⟨-x + y, hn (Finset.mem_image_of_mem _ hy), by abel⟩
  refine tendsto_nhds_unique h1 ?_
  refine (localDynamics_tendsto_exhausting C _ hex t (translation d C.S_twice x A)).congr
    fun n => ?_
  exact (translation_localDynamics C x (cube d n) t A).symm

/-! ### Averages over a cube -/

/-- The average over `x ∈ Λ` of the boundary values of the strip functions, moved back by `x`. -/
def averagedBoundary (Λ : Finset (Site d)) (ω : State d C.S_twice)
    (M : QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice) (B : QuasiLocal d C.S_twice)
    (t : ℝ) : ℂ :=
  (Λ.card : ℂ)⁻¹ * ∑ x ∈ Λ, ω.functional (translation d C.S_twice x
    (M (localDynamics C (Λ.image (fun y => -x + y)) t B)))

lemma averagedBoundary_lower (Λ : Finset (Site d)) (ω : State d C.S_twice)
    (A B : QuasiLocal d C.S_twice) (t : ℝ) :
    averagedBoundary C Λ ω (ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice) A) B t =
      (Λ.card : ℂ)⁻¹ * ∑ x ∈ Λ, ω.functional (translation d C.S_twice x A *
        GibbsStrip.evolve (localHamiltonian C Λ) t (translation d C.S_twice x B)) := by
  simp only [averagedBoundary, ContinuousLinearMap.mul_apply', map_mul, translation_localDynamics,
    translated_volume_cancel]
  rfl

lemma averagedBoundary_upper (Λ : Finset (Site d)) (ω : State d C.S_twice)
    (A B : QuasiLocal d C.S_twice) (t : ℝ) :
    averagedBoundary C Λ ω ((ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice)).flip A) B t =
      (Λ.card : ℂ)⁻¹ * ∑ x ∈ Λ, ω.functional
        (GibbsStrip.evolve (localHamiltonian C Λ) t (translation d C.S_twice x B) *
          translation d C.S_twice x A) := by
  simp only [averagedBoundary, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    map_mul, translation_localDynamics, translated_volume_cancel]
  rfl

lemma averagedBoundary_error (N r : ℕ) (hr : r ≤ N) (ω : State d C.S_twice) (t : ℝ)
    (M : QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice) (B : QuasiLocal d C.S_twice)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood : ∀ Γ : Finset (Site d), box d r ⊆ Γ →
      dist (localDynamics C Γ t B) (dynamics C t B) ≤ δ) :
    ‖averagedBoundary C (box d N) ω M B t -
      (cubeAverage (box d N) (box_nonempty d N) ω).functional (M (dynamics C t B))‖ ≤
        4 * ‖M‖ * δ +
          (((box d N \ box d (N - r)).card : ℝ) / (box d N).card) * (8 * ‖M‖ * ‖B‖) := by
  rw [averagedBoundary, cubeAverage_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  apply Average.norm_uniform_bulk_le _ (box d (N - r)) (box_nonempty d N)
    (box_mono (Nat.sub_le N r)) _ (by positivity)
  · intro x hx
    exact (translated_state_difference ω _ M _ _).trans
      (mul_le_mul_of_nonneg_left (hgood _ (box_deep_translate hr hx)) (by positivity))
  · intro x _
    have hb : dist (localDynamics C ((box d N).image (fun y => -x + y)) t B) (dynamics C t B) ≤
        2 * ‖B‖ := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_localDynamics, norm_dynamics]; ring)
    exact (translated_state_difference ω _ M _ _).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * ‖M‖ by positivity)])

lemma state_limit_dynamics_locallyUniform {η : ℕ → State d C.S_twice} {ω : State d C.S_twice}
    (hη : ∀ A, Tendsto (fun n => (η n).functional A) atTop (𝓝 (ω.functional A)))
    (M : QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice) (B : QuasiLocal d C.S_twice) :
    TendstoLocallyUniformly (fun n t => (η n).functional (M (dynamics C t B)))
      (fun t => ω.functional (M (dynamics C t B))) atTop := by
  apply EquicontinuousLimits.locallyUniform
  · apply EquicontinuousLimits.equicontinuous_apply (C := 4) (by norm_num)
      (fun n => state_norm_bound (η n))
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp
      (M.continuous.comp (dynamics_continuous C B)).continuousAt ε hε
    exact ⟨δ, hδ, fun y hy _ => by rw [dist_comm]; exact hh (by simpa only [dist_comm] using hy)⟩
  · intro t
    exact hη _

/-- The averaged boundary values converge, uniformly for times in a compact set. -/
theorem averagedBoundary_locallyUniform (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (η : ℕ → State d C.S_twice) (ω : State d C.S_twice)
    (hω : ∀ A, Tendsto (fun n =>
      (cubeAverage (box d (N n)) (box_nonempty d (N n)) (η n)).functional A) atTop
        (𝓝 (ω.functional A)))
    (M : QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice) (B : QuasiLocal d C.S_twice) :
    TendstoLocallyUniformly (fun n t => averagedBoundary C (box d (N n)) (η n) M B t)
      (fun t => ω.functional (M (dynamics C t B))) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r, hgood⟩ := localDynamics_deep_uniform C B K hK
    (show 0 < ε / (4 * (4 * ‖M‖ + 1)) by positivity)
  have hratio : Tendsto (fun n => (((box d (N n) \ box d (N n - r)).card : ℝ) /
      (box d (N n)).card) * (8 * ‖M‖ * ‖B‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((box_boundary_inner_tendsto d r).comp hN).mul_const (8 * ‖M‖ * ‖B‖)
  have heval := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (state_limit_dynamics_locallyUniform C hω M B) K hK
  filter_upwards [hN.eventually (eventually_ge_atTop r),
    hratio.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by positivity)),
    (Metric.tendstoUniformlyOn_iff.mp heval) (ε / 4) (by positivity)] with n hn hb he
  intro t ht
  have herr := averagedBoundary_error C (N n) r hn (η n) t M B
    (show 0 ≤ ε / (4 * (4 * ‖M‖ + 1)) by positivity) (fun Γ hΓ => (hgood Γ hΓ t ht).le)
  have hpart := scaled_quarter hε (show 0 ≤ 4 * ‖M‖ by positivity)
  have htri := dist_triangle (ω.functional (M (dynamics C t B)))
    ((cubeAverage (box d (N n)) (box_nonempty d (N n)) (η n)).functional (M (dynamics C t B)))
    (averagedBoundary C (box d (N n)) (η n) M B t)
  rw [← dist_eq_norm, dist_comm] at herr
  have hei := he t ht
  linarith

/-! ### The KMS condition of the limit -/

lemma averaged_strip (Λ : Finset (Site d)) (hΛ : Λ.Nonempty) (τ : State d C.S_twice)
    (hτ : ∀ A B, τ.functional (A * B) = τ.functional (B * A)) {β : ℝ} (hβ : 0 < β)
    (A B : QuasiLocal d C.S_twice) :
    ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (HeisenbergStrip.openStrip β) ∧
      (∀ z ∈ HeisenbergStrip.closedStrip β, ‖F z‖ ≤ 4 * ‖A‖ * ‖B‖) ∧
      (∀ t : ℝ, F t = averagedBoundary C Λ (gibbsState τ (localHamiltonian C Λ) β)
        (ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice) A) B t) ∧
      (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) =
        averagedBoundary C Λ (gibbsState τ (localHamiltonian C Λ) β)
          ((ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice)).flip A) B t) := by
  obtain ⟨F, hd, hb, h0, h1⟩ := averaged_gibbs_strip (fun _ : Λ => (Λ.card : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (uniform_mass Λ hΛ) (fun x : Λ => x.val) τ hτ
    (localHamiltonian C Λ) (localHamiltonian_selfAdjoint C Λ) hβ A B
  refine ⟨F, hd, hb, fun t => ?_, fun t => ?_⟩
  · refine (h0 t).trans (Eq.trans ?_ (averagedBoundary_lower C Λ _ A B t).symm)
    exact uniform_sum Λ (fun x => (gibbsState τ (localHamiltonian C Λ) β).functional
      (translation d C.S_twice x A *
        GibbsStrip.evolve (localHamiltonian C Λ) t (translation d C.S_twice x B)))
  · refine (h1 t).trans (Eq.trans ?_ (averagedBoundary_upper C Λ _ A B t).symm)
    exact uniform_sum Λ (fun x => (gibbsState τ (localHamiltonian C Λ) β).functional
      (GibbsStrip.evolve (localHamiltonian C Λ) t (translation d C.S_twice x B) *
        translation d C.S_twice x A))

/-- A limit of the averaged Gibbs states of growing cubes is a KMS state. -/
theorem averaged_limit_isKMS (τ : State d C.S_twice)
    (hτ : ∀ A B, τ.functional (A * B) = τ.functional (B * A)) {β : ℝ} (hβ : 0 < β)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (ω : State d C.S_twice)
    (hω : ∀ A, Tendsto (fun n => (cubeAverage (box d (N n)) (box_nonempty d (N n))
      (gibbsState τ (localHamiltonian C (box d (N n))) β)).functional A) atTop
        (𝓝 (ω.functional A))) : IsKMS C β ω := by
  refine ⟨hβ, fun A B => ?_⟩
  choose F hd hb hzero htop using fun n =>
    averaged_strip C (box d (N n)) (box_nonempty d (N n)) τ hτ hβ A B
  have hl := averagedBoundary_locallyUniform C N hN _ ω hω
    (ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice) A) B
  have hu := averagedBoundary_locallyUniform C N hN _ ω hω
    ((ContinuousLinearMap.mul ℂ (QuasiLocal d C.S_twice)).flip A) B
  have hf0 : TendstoLocallyUniformly (fun n (t : ℝ) => F n t)
      (fun t => ω.functional (A * dynamics C t B)) atTop := by
    simpa only [hzero, ContinuousLinearMap.mul_apply'] using hl
  have hf1 : TendstoLocallyUniformly (fun n (t : ℝ) => F n ((t : ℂ) + Complex.I * β))
      (fun t => ω.functional (dynamics C t B * A)) atTop := by
    simpa only [htop, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using hu
  obtain ⟨f, _, hfd, hfb, hfzero, hftop⟩ := HeisenbergStrip.bounded_strip_limit hβ
    (show 0 ≤ 4 * ‖A‖ * ‖B‖ by positivity) hd (fun n => ⟨4 * ‖A‖ * ‖B‖, hb n⟩)
    (fun n t => hb n t (by constructor <;> simp [hβ.le]))
    (fun n t => hb n ((t : ℂ) + Complex.I * β) (by constructor <;> simp [hβ.le])) hf0 hf1
  refine ⟨f, ?_, hfd.1, ⟨4 * ‖A‖ * ‖B‖, fun z hz0 hz1 => hfb z ⟨hz0, hz1⟩⟩, hfzero, hftop⟩
  apply hfd.2.mono
  intro z hz
  rw [HeisenbergStrip.closure_openStrip hβ]
  exact hz

/-- For every `β > 0` there is a translation-invariant KMS state. -/
theorem exists_invariant_kms {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    ∃ ω : OAI.Heisenberg.State d C.S_twice, OAI.Heisenberg.TranslationInvariant ω ∧ IsKMS C β ω := by
  obtain ⟨τ, hτ⟩ := exists_tracial_state d C.S_twice
  obtain ⟨ω, κ, hκ, hω⟩ := state_subsequence fun n =>
    cubeAverage (box d n) (box_nonempty d n) (gibbsState τ (localHamiltonian C (box d n)) β)
  exact ⟨ω, cubeAverage_limit_TI κ hκ.tendsto_atTop _ ω hω,
    averaged_limit_isKMS C τ hτ hβ κ hκ.tendsto_atTop ω hω⟩

end HeisenbergDyson
