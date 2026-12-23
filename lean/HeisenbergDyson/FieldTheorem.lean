-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FieldSteps
public import HeisenbergDyson.PatternExists

@[expose] public section

/-!
# From the field identity on the mesh to the comparison with the ideal magnon gas

`MeshReturn` is Theorem 6.4 on fine meshes: the probability that a deep slot is `false` is close to
`v_z(i)`. Integrated over the fugacity and summed over the slots it gives `Comparison`.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame HeisenbergDyson.LeeYang HeisenbergDyson.Main

namespace HeisenbergDyson

variable {d : ℕ}

/-- **Theorem 6.4 on fine meshes.** The slot `i` lies at distance more than `depth` from the complement
of the interior `D`. The mesh has `m * n` rounds; `depth` and `m` depend on `β` only. -/
def MeshReturn (C : FiniteRangeCoupling d) : Prop :=
  ∀ m₀ : ℕ, ∃ β₀ K : ℝ, 1 ≤ β₀ ∧ 0 < K ∧ ∀ β : ℝ, β₀ ≤ β → ∃ (depth : ℝ) (m : ℕ), 0 < m ∧
    ∀ z : ℝ, 0 < z → z < 1 →
    ∀ (Λ D : Finset (Fin d → ℤ)) (P : Pattern C (Fin C.S_twice) Λ m₀), D ⊆ Λ →
      (∀ x ∈ D, ∀ v ∈ C.support, x + v ∈ Λ) → ∀ i : Slots (B := Fin C.S_twice) Λ,
      (∀ v, ‖v - st i‖ ≤ depth → v ∈ D) → ∀ᶠ n : ℕ in Filter.atTop,
        |Field.downProbability (P.ma (m * n)) (P.mb (m * n))
          (P.rate (m * n) (C.wSite * β / (m * n : ℕ))) (Pattern.inside (Fin C.S_twice) Λ D) 0 z i -
            Heat.later C β z 0 0 / C.S_twice| ≤
          K * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)

/-! ### One volume: the slots -/

/-- The sum over the slots of `Λ` of a function that vanishes outside `D`. -/
private lemma sum_slots {ℓ : ℕ} {Λ D : Finset (Fin d → ℤ)} (hD : D ⊆ Λ)
    (f : Slots (B := Fin ℓ) Λ → ℝ) (hout : ∀ i, i.1.val ∉ D → f i = 0) :
    ∑ i, f i = ∑ x ∈ D.attach, ∑ b, f (⟨x.1, hD x.2⟩, b) := by
  rw [Fintype.sum_prod_type]
  symm
  have hinj : Set.InjOn (fun x : D => (⟨x.1, hD x.2⟩ : Λ)) (D.attach : Set D) := by
    intro x _ y _ hxy
    exact Subtype.ext (congrArg (fun w : Λ => w.val) hxy)
  rw [← Finset.sum_image (f := fun x : Λ => ∑ b, f (x, b)) hinj]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply Finset.sum_eq_zero
  intro b _
  apply hout
  intro hxD
  exact hx (Finset.mem_image.mpr ⟨⟨x.1, hxD⟩, Finset.mem_attach _ _, rfl⟩)

/-- One slot: a deep slot has the error `κ`, every slot has the error `1 + K`. -/
private lemma slot_le {p u μ κ K : ℝ} {ℓ : ℕ} (hℓ : 0 < ℓ) (hu : 0 < u) (hp : 0 ≤ p ∧ p ≤ u)
    (hμ : 0 ≤ μ ∧ μ ≤ K) : |p / u - μ / ℓ| ≤ 1 + K ∧
      (|p - u * μ / ℓ| ≤ κ * u → |p / u - μ / ℓ| ≤ κ) := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : 0 ≤ p / u := div_nonneg hp.1 hu.le
  have h2 : p / u ≤ 1 := (div_le_one hu).mpr hp.2
  have h3 : 0 ≤ μ / ℓ := div_nonneg hμ.1 (by linarith)
  have h4 : μ / ℓ ≤ K := (div_le_self hμ.1 hℓ1).trans hμ.2
  refine ⟨abs_le.mpr ⟨by linarith, by linarith [hμ.1.trans hμ.2]⟩, fun h => ?_⟩
  have h5 : p / u - μ / ℓ = (p - u * μ / ℓ) / u := by field_simp
  rw [h5, abs_div, abs_of_pos hu]
  exact (div_le_iff₀ hu).mpr h

/-- **The slots of one volume.** The deep sites have the error `κ` in each slot, the other sites the
error `1 + K`. -/
private lemma volume_sum {ℓ : ℕ} (hℓ : 0 < ℓ) {Λ D : Finset (Fin d → ℤ)} (hD : D ⊆ Λ) (r : ℝ)
    (f : Slots (B := Fin ℓ) Λ → ℝ) {u μ κ K : ℝ} (hu : 0 < u) (hκ : 0 ≤ κ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ u) (hout : ∀ i, i.1.val ∉ D → f i = 0) (hμ : 0 ≤ μ ∧ μ ≤ K)
    (hdeep : ∀ i, (∀ v, ‖v - i.1.val‖ ≤ r → v ∈ D) → |f i - u * μ / ℓ| ≤ κ * u) :
    |(∑ i, f i) / u - D.card * μ| ≤ ℓ * D.card * κ +
      ℓ * (D.filter fun x => ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ D).card * (1 + K) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hK : 0 ≤ 1 + K := by linarith [hμ.1.trans hμ.2]
  have h1 : (∑ i, f i) / u - D.card * μ =
      ∑ x ∈ D.attach, ∑ b, (f (⟨x.1, hD x.2⟩, b) / u - μ / ℓ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_attach, nsmul_eq_mul]
    rw [sum_slots hD f hout, mul_div_cancel₀ _ hℓ0, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_div _ _ _
  have h2 : ∀ x ∈ D.attach, |∑ b, (f (⟨x.1, hD x.2⟩, b) / u - μ / ℓ)| ≤
      ℓ * κ + if ¬ ∀ v, ‖v - x.1‖ ≤ r → v ∈ D then ℓ * (1 + K) else 0 := by
    intro x _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    split_ifs with hx
    · refine (Finset.sum_le_sum fun b _ => (slot_le hℓ hu (hf _) hμ).2
        (hdeep (⟨x.1, hD x.2⟩, b) hx)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
    · refine (Finset.sum_le_sum fun b _ => (slot_le (κ := κ) hℓ hu (hf _) hμ).1).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_add_of_nonneg_left (by positivity)
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
  rw [Finset.sum_attach D fun x => (ℓ : ℝ) * κ +
      if ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ D then (ℓ : ℝ) * (1 + K) else 0,
    Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

/-! ### One volume: the mesh -/

private lemma support_nonempty (C : FiniteRangeCoupling d) : C.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have h1 : (fun _ : Fin d => (1 : ℤ)) ∈ AddSubgroup.closure (C.support : Set (Fin d → ℤ)) := by
    rw [C.hJ_gen]
    exact AddSubgroup.mem_top _
  rw [h, Finset.coe_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at h1
  exact one_ne_zero (congrFun h1 ⟨0, by have := C.hd; omega⟩)

/-- The cube that is larger by the range contains the neighbors of the sites of the cube. -/
private lemma add_mem_cube (C : FiniteRangeCoupling d) {N : ℕ} {x v : Fin d → ℤ}
    (hx : x ∈ cube d N) (hv : v ∈ C.support) : x + v ∈ cube d (N + C.range) := by
  rw [Ground.mem_cube] at hx ⊢
  intro i
  have h1 := hx i
  have h2 := abs_le.mp (Ground.abs_le_range C hv i)
  push_cast
  simp only [Pi.add_apply]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma zero_mem_cube (N : ℕ) : (0 : Fin d → ℤ) ∈ cube d N := by
  rw [Ground.mem_cube]
  intro i
  simp

section Mesh
variable {V : Type} [Fintype V] {M : ℕ}

/-- The probability of `false` is a quotient of polynomials in the fugacity. -/
private lemma downProbability_continuousOn (a b : Fin (M + 1) → V) (p : Fin (M + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (M + 1)) (i : V) {x y : ℝ} (hx : 0 < x) :
    ContinuousOn (fun u => Field.downProbability a b p I t₀ u i) (Set.Icc x y) := by
  have hcont : ∀ Q : (Fin (M + 1) × V → Bool) → Prop, Continuous fun u : ℝ =>
      ∑ c, OAI.Heisenberg.Bernoulli.weight p c *
        Field.colorSum (Field.picture a b c) t₀ {x | x.2 ∉ I} u Q := by
    intro Q
    refine continuous_finsetSum _ fun c _ => continuous_const.mul ?_
    unfold Field.colorSum
    refine continuous_finsetSum _ fun σ _ => ?_
    split_ifs
    · exact continuous_pow _
    · exact continuous_const
  unfold Field.downProbability
  refine (hcont _).continuousOn.div (hcont _).continuousOn fun u hu => ?_
  exact (zero_lt_one.trans_le (Field.one_le_pinnedSum a b p hp I t₀ (hx.le.trans hu.1))).ne'

/-- The bound `u` for one slot, with the end `u = 1`. -/
private lemma downProbability_le_one (a b : Fin (M + 1) → V) (hab : ∀ t, a t ≠ b t)
    (p : Fin (M + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (M + 1)) (i : V)
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : Field.downProbability a b p I t₀ u i ≤ u := by
  rcases hu1.lt_or_eq with h | rfl
  · exact Field.downProbability_le a b hab p hp I t₀ hu h i
  · have h1 := downProbability_continuousOn a b p hp I t₀ i (x := 1 / 2) (y := 1) (by norm_num)
    have h2 : Filter.Tendsto (fun u => Field.downProbability a b p I t₀ u i)
        (nhdsWithin 1 (Set.Ioo (1 / 2) 1)) (nhds (Field.downProbability a b p I t₀ 1 i)) :=
      (h1 1 ⟨by norm_num, le_rfl⟩).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have h3 : Filter.Tendsto (fun u : ℝ => u) (nhdsWithin 1 (Set.Ioo (1 / 2) 1)) (nhds 1) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    have : (nhdsWithin (1 : ℝ) (Set.Ioo (1 / 2) 1)).NeBot :=
      right_nhdsWithin_Ioo_neBot (by norm_num)
    refine le_of_tendsto_of_tendsto h2 h3 ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact Field.downProbability_le a b hab p hp I t₀ (by linarith [hw.1]) hw.2 i

end Mesh

/-! ### One volume: the integral over the fugacity -/

section Volume
variable {C : FiniteRangeCoupling d} {m₀ : ℕ} {Λ : Finset (Fin d → ℤ)}

/-- The logarithm of the pinned sum on the mesh with `R` rounds. -/
private def meshLog (P : Pattern C (Fin C.S_twice) Λ m₀) (D : Finset (Fin d → ℤ)) (β : ℝ) (R : ℕ)
    (z : ℝ) : ℝ :=
  Real.log (Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
    (Pattern.inside (Fin C.S_twice) Λ D) 0 z)

/-- The probability that a slot is `false` on the mesh with `R` rounds. -/
private def meshDown (P : Pattern C (Fin C.S_twice) Λ m₀) (D : Finset (Fin d → ℤ)) (β : ℝ) (R : ℕ)
    (z : ℝ) (i : Slots (B := Fin C.S_twice) Λ) : ℝ :=
  Field.downProbability (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
    (Pattern.inside (Fin C.S_twice) Λ D) 0 z i

/-- The logarithmic derivative of the pinned sum minus that of the ideal gas. -/
private def meshErr (P : Pattern C (Fin C.S_twice) Λ m₀) (D : Finset (Fin d → ℤ)) (β : ℝ) (R : ℕ)
    (z : ℝ) : ℝ := (∑ i, meshDown P D β R z i) / z - D.card * magnonRate C β z

private lemma step_small (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ R : ℕ in Filter.atTop, 0 ≤ C.wSite * β / R ∧ C.wSite * β / R ≤ 2 := by
  have h0 : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (C.wSite * β)).eventually_le_const
    (by norm_num : (0 : ℝ) < 2)] with R hR
  exact ⟨by positivity, hR⟩

private lemma mul_atTop {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun n : ℕ => m * n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) Filter.tendsto_id

variable (P : Pattern C (Fin C.S_twice) Λ m₀) (D : Finset (Fin d → ℤ)) {β x y K : ℝ} {R : ℕ}

private lemma meshDown_bounds (hR : 0 ≤ C.wSite * β / R ∧ C.wSite * β / R ≤ 2) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) (i : Slots (B := Fin C.S_twice) Λ) :
    0 ≤ meshDown P D β R u i ∧ meshDown P D β R u i ≤ u :=
  ⟨Field.downProbability_nonneg _ _ _ (P.rate_unit R hR) _ _ hu.le i,
    downProbability_le_one _ _ (fun _ => P.round.ne _) _ (P.rate_unit R hR) _ _ i hu hu1⟩

private lemma meshDown_outside {u : ℝ} (i : Slots (B := Fin C.S_twice) Λ) (hi : i.1.val ∉ D) :
    meshDown P D β R u i = 0 :=
  Field.downProbability_outside _ _ _ _ _ _ hi

private lemma meshErr_continuousOn (hR : 0 ≤ C.wSite * β / R ∧ C.wSite * β / R ≤ 2) (hx : 0 < x)
    (hy : y ≤ 1) (hm : ContinuousOn (magnonRate C β) (Set.Icc 0 1)) :
    ContinuousOn (meshErr P D β R) (Set.Icc x y) := by
  unfold meshErr
  refine ContinuousOn.sub (ContinuousOn.div ?_ continuousOn_id fun u hu => ?_)
    (continuousOn_const.mul (hm.mono (Set.Icc_subset_Icc hx.le hy)))
  · exact continuousOn_finsetSum _ fun i _ =>
      downProbability_continuousOn _ _ _ (P.rate_unit R hR) _ _ i hx
  · exact (hx.trans_le hu.1).ne'

/-- A bound for all fugacities and all fine meshes. -/
private lemma meshErr_le (hD : D ⊆ Λ) (hR : 0 ≤ C.wSite * β / R ∧ C.wSite * β / R ≤ 2) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (r : ℝ) (hμ : 0 ≤ magnonRate C β u ∧ magnonRate C β u ≤ K) :
    |meshErr P D β R u| ≤ C.S_twice * D.card * (1 + K) + C.S_twice *
      (D.filter fun x => ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ D).card * (1 + K) := by
  refine volume_sum C.hS_pos hD r (meshDown P D β R u) hu (by linarith [hμ.1.trans hμ.2])
    (meshDown_bounds P D hR hu hu1) (meshDown_outside P D) hμ fun i _ => ?_
  have h1 := (slot_le (κ := 0) C.hS_pos hu (meshDown_bounds P D hR hu hu1 i) hμ).1
  have h2 : meshDown P D β R u i - u * magnonRate C β u / C.S_twice =
      (meshDown P D β R u i / u - magnonRate C β u / C.S_twice) * u := by field_simp
  rw [h2, abs_mul, abs_of_pos hu]
  exact mul_le_mul_of_nonneg_right h1 hu.le

/-- The deep slots have a smaller error for each fugacity below `1`, eventually. -/
private lemma meshErr_eventually (hD : D ⊆ Λ) (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) {u r κ : ℝ}
    (hκ : 0 ≤ κ) (hu : 0 < u) (hu1 : u ≤ 1) (hμ : 0 ≤ magnonRate C β u ∧ magnonRate C β u ≤ K)
    (h : ∀ i : Slots (B := Fin C.S_twice) Λ, (∀ v, ‖v - st i‖ ≤ r → v ∈ D) →
      ∀ᶠ n : ℕ in Filter.atTop,
        |meshDown P D β (m * n) u i - Heat.later C β u 0 0 / C.S_twice| ≤ κ * u) :
    ∀ᶠ n : ℕ in Filter.atTop, |meshErr P D β (m * n) u| ≤ C.S_twice * D.card * κ +
      C.S_twice * (D.filter fun x => ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ D).card * (1 + K) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Slots (B := Fin C.S_twice) Λ,
      (∀ v, ‖v - st i‖ ≤ r → v ∈ D) →
        |meshDown P D β (m * n) u i - Heat.later C β u 0 0 / C.S_twice| ≤ κ * u := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_imp_distrib_left]
    exact h i
  filter_upwards [h1, (mul_atTop hm).eventually (step_small C hβ)] with n hn hR
  refine volume_sum C.hS_pos hD r (meshDown P D β (m * n) u) hu hκ
    (meshDown_bounds P D hR hu hu1) (meshDown_outside P D) hμ fun i hi => ?_
  rw [← later_origin]
  exact hn i hi

/-- The integral of the error is the error of the logarithms. -/
private lemma integral_meshErr (hR : 0 ≤ C.wSite * β / R ∧ C.wSite * β / R ≤ 2) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1) (hm : ContinuousOn (magnonRate C β) (Set.Icc 0 1)) :
    ∫ u in x..y, meshErr P D β R u =
      meshLog P D β R y - meshLog P D β R x - D.card * ∫ u in x..y, magnonRate C β u := by
  obtain ⟨h1, h2⟩ := Field.log_pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
    (P.rate_unit R hR) (Pattern.inside (Fin C.S_twice) Λ D) 0 hx hxy
  have h3 : IntervalIntegrable (fun u => (D.card : ℝ) * magnonRate C β u)
      MeasureTheory.volume x y :=
    ((hm.mono (Set.Icc_subset_Icc hx.le hy)).intervalIntegrable_of_Icc hxy).const_mul _
  unfold meshErr meshLog
  rw [h2, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_sub h1 h3

/-- **The integral of the error**, on fine meshes. -/
private lemma integral_eventually (hD : D ⊆ Λ) (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) {r κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hcont : ContinuousOn (magnonRate C β) (Set.Icc 0 1))
    (hμ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ magnonRate C β u ∧ magnonRate C β u ≤ K)
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∀ i : Slots (B := Fin C.S_twice) Λ,
      (∀ v, ‖v - st i‖ ≤ r → v ∈ D) → ∀ᶠ n : ℕ in Filter.atTop,
        |meshDown P D β (m * n) u i - Heat.later C β u 0 0 / C.S_twice| ≤ κ * u) :
    ∀ᶠ n : ℕ in Filter.atTop, |∫ u in x..y, meshErr P D β (m * n) u| ≤
      (C.S_twice * D.card * κ + C.S_twice *
        (D.filter fun x => ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ D).card * (1 + K)) * (y - x) + ε := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp ((mul_atTop hm).eventually (step_small C hβ))
  have hsmall : ∀ n, 0 ≤ C.wSite * β / (m * (n + n₀) : ℕ) ∧ C.wSite * β / (m * (n + n₀) : ℕ) ≤ 2 :=
    fun n => hn₀ _ (Nat.le_add_left _ _)
  have h1 := eventually_integral_le hxy (fun n u => |meshErr P D β (m * (n + n₀)) u|)
    (fun n => (meshErr_continuousOn P D (hsmall n) hx hy hcont).abs)
    (fun n u hu => by
      rw [abs_abs]
      exact meshErr_le P D hD (hsmall n) (hx.trans_le hu.1) (hu.2.trans hy) r
        (hμ u ⟨hx.le.trans hu.1, hu.2.trans hy⟩))
    (fun u hu => (Filter.tendsto_add_atTop_nat n₀).eventually
      (meshErr_eventually P D hD hβ hm hκ (hx.trans hu.1) (hu.2.le.trans hy)
        (hμ u ⟨(hx.trans hu.1).le, hu.2.le.trans hy⟩) (h u (hx.trans hu.1) (hu.2.trans_le hy)))) hε
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp h1
  refine Filter.eventually_atTop.mpr ⟨n₁ + n₀, fun n hn => ?_⟩
  have h2 := hn₁ (n - n₀) (by omega)
  simp only [Nat.sub_add_cancel (show n₀ ≤ n by omega)] at h2
  exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans h2

/-- **One volume.** The increment of the logarithm of the partition polynomial of `D`. -/
private lemma volume_bound (hD : D ⊆ Λ) (hβ : 0 < β) {m : ℕ} (hm : 0 < m) {r κ K₃ : ℝ}
    (hκ : 0 ≤ κ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hcont : ContinuousOn (magnonRate C β) (Set.Icc 0 1))
    (hμ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ magnonRate C β u ∧ magnonRate C β u ≤ K)
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∀ i : Slots (B := Fin C.S_twice) Λ,
      (∀ v, ‖v - st i‖ ≤ r → v ∈ D) → ∀ᶠ n : ℕ in Filter.atTop,
        |meshDown P D β (m * n) u i - Heat.later C β u 0 0 / C.S_twice| ≤ κ * u)
    (hlog : ∀ z ε : ℝ, 0 < z → z ≤ 1 → 0 < ε → ∀ᶠ R : ℕ in Filter.atTop,
      meshLog P D β R z ≤ logPoly C.S_twice (pairWeight C β) z D + ε ∧
        logPoly C.S_twice (pairWeight C β) z D - K₃ * β * surface C D - ε ≤ meshLog P D β R z) :
    |logPoly C.S_twice (pairWeight C β) y D - logPoly C.S_twice (pairWeight C β) x D -
        D.card * ∫ u in x..y, magnonRate C β u| ≤
      (C.S_twice * D.card * κ + C.S_twice *
        (D.filter fun x => ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ D).card * (1 + K)) * (y - x) +
          K₃ * β * surface C D := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  have h0 := integral_eventually P D hD hβ.le hm hκ hε3 hx hxy hy hcont hμ h
  obtain ⟨n, h1, h2, h3, h4⟩ := (h0.and
    (((mul_atTop hm).eventually (hlog x _ hx (hxy.trans hy) hε3)).and
      (((mul_atTop hm).eventually (hlog y _ (hx.trans_le hxy) hy hε3)).and
        ((mul_atTop hm).eventually (step_small C hβ.le))))).exists
  rw [integral_meshErr P D h4 hx hxy hy hcont] at h1
  have h5 := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2, h2.1, h2.2, h3.1, h3.2]

end Volume

/-! ### The limit of large cubes -/

/-- The bound for one cube, divided by the number of sites. -/
private lemma density_bound {a b n r s κ K K₃ ℓ I t : ℝ} (hn : 0 < n)
    (h : |a - b - n * I| ≤ (ℓ * n * κ + ℓ * r * (1 + K)) * t + K₃ * s) :
    |a / n - b / n - I| ≤ (ℓ * κ + ℓ * (r / n) * (1 + K)) * t + K₃ * (s / n) := by
  have h1 : a / n - b / n - I = (a - b - n * I) / n := by field_simp
  rw [h1, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h.trans (le_of_eq ?_)
  field_simp

private lemma limit_bound {a b r s : ℕ → ℝ} {A B κ K K₃ ℓ I t : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds A)) (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (h : ∀ N, |a N - b N - I| ≤ (ℓ * κ + ℓ * r N * (1 + K)) * t + K₃ * s N) :
    |A - B - I| ≤ ℓ * κ * t := by
  have h1 := ((ha.sub hb).sub_const I).abs
  have h2 : Filter.Tendsto (fun N => (ℓ * κ + ℓ * r N * (1 + K)) * t + K₃ * s N) Filter.atTop
      (nhds ((ℓ * κ + ℓ * 0 * (1 + K)) * t + K₃ * 0)) :=
    ((((hr.const_mul ℓ).mul_const (1 + K)).const_add (ℓ * κ)).mul_const t).add (hs.const_mul K₃)
  simpa using le_of_tendsto_of_tendsto' h1 h2 h

theorem comparison_of_meshReturn (C : FiniteRangeCoupling d) (h : MeshReturn C) :
    Comparison C := by
  have : Nonempty (Fin C.S_twice) := ⟨⟨0, C.hS_pos⟩⟩
  obtain ⟨m₀, hpat⟩ := exists_pattern C (Fin C.S_twice)
  obtain ⟨β₀, K₁, hβ₀, hK₁, hret⟩ := h m₀
  obtain ⟨K, -, hrate⟩ := magnonRate_bounds C
  obtain ⟨K₃, -, hpress⟩ := mesh_pressure C m₀
  have hℓ : (0 : ℝ) < C.S_twice := by exact_mod_cast C.hS_pos
  refine ⟨β₀, C.S_twice * K₁, hβ₀, by positivity, fun β hβ x y hx hxy hy => ?_⟩
  obtain ⟨depth, m, hm, hdown⟩ := hret β hβ
  have hβ1 : 1 ≤ β := hβ₀.trans hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨hcont, hμ⟩ := hrate β hβ1
  set κ : ℝ := K₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hcube : ∀ N : ℕ, |logPoly C.S_twice (pairWeight C β) y (cube d N) -
      logPoly C.S_twice (pairWeight C β) x (cube d N) -
        (cube d N).card * ∫ u in x..y, magnonRate C β u| ≤
      (C.S_twice * (cube d N).card * κ + C.S_twice * (rim d N depth).card * (1 + K)) * (y - x) +
        K₃ * β * surface C (cube d N) := by
    intro N
    have hD : cube d N ⊆ cube d (N + C.range) := Ground.cube_mono (Nat.le_add_right _ _)
    have hnb : ∀ x ∈ cube d N, ∀ v ∈ C.support, x + v ∈ cube d (N + C.range) :=
      fun x hx v hv => add_mem_cube C hx hv
    obtain ⟨v, hv⟩ := support_nonempty C
    obtain ⟨P⟩ := hpat (cube d (N + C.range))
      ⟨0, zero_mem_cube _, v, hv, hnb 0 (zero_mem_cube _) v hv⟩
    refine volume_bound P (cube d N) hD hβ0 hm hκ hx hxy hy hcont hμ (fun u hu hu1 i hi => ?_)
      fun z ε hz hz1 hε => hpress _ _ P β z ε hD hnb hβ0 hz hz1 hε
    filter_upwards [hdown u hu hu1 _ _ P hD hnb i hi] with n hn
    refine hn.trans (le_of_eq ?_)
    rw [hκdef]
    ring
  have hfin := limit_bound (siteLog_tendsto C β (hx.trans_le hxy) hy)
    (siteLog_tendsto C β hx (hxy.trans hy)) (rim_density (by have := C.hd; omega) depth)
    (surface_density C) fun N =>
      density_bound (by exact_mod_cast Ground.card_cube_pos d N) (hcube N)
  refine hfin.trans (le_of_eq ?_)
  rw [hκdef]
  ring

end HeisenbergDyson
