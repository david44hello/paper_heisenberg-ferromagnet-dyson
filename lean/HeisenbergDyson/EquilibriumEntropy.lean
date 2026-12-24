-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LocalMatrices

@[expose] public section

/-!
# The entropy of a state on finite sets of sites

The entropy is subadditive over disjoint sets and does not change under translations that leave the state
invariant. Tiling a large cube by translates of a fixed cube shows that the entropy per site of a
translation-invariant state converges to the infimum over all cubes.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg Filter Topology HeisenbergDyson.Entropy

namespace HeisenbergDyson

variable {d ℓ : ℕ}

/-! ### Cubes -/

/-- The cube of side `L` with the lowest corner `(c, ..., c)`. -/
def boxAt (d : ℕ) (c : ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico c (c + L)

lemma mem_boxAt {c : ℤ} {L : ℕ} {x : Fin d → ℤ} :
    x ∈ boxAt d c L ↔ ∀ j, c ≤ x j ∧ x j < c + L := by
  simp [boxAt]

lemma card_boxAt (c : ℤ) (L : ℕ) : (boxAt d c L).card = L ^ d := by
  simp [boxAt]

/-! ### Marginals -/

lemma isDensity_reindex {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) {ρ : Matrix m m ℂ}
    (hρ : IsDensity ρ) : IsDensity (Matrix.reindex e e ρ) where
  pos := hρ.pos.submatrix _
  one := by
    rw [← hρ.one]
    exact e.symm.sum_comp fun i => ρ i i

/-- The mean of a local matrix as a linear functional of the matrix. -/
def meanMap (ω : State d ℓ) (Λ : Finset (Fin d → ℤ)) : Observable Λ ℓ →ₗ[ℂ] ℂ :=
  ω.functional.toLinearMap ∘ₗ (loc Λ).toAlgHom.toLinearMap

lemma meanMap_apply (ω : State d ℓ) (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ) :
    meanMap ω Λ A = ω.functional (loc Λ A) := rfl

/-- The density matrix on a subset is the partial trace. -/
lemma density_marginal (ω : State d ℓ) {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') {K : Type} [Fintype K]
    (g : (Λ → Fin (ℓ + 1)) × K ≃ (Λ' → Fin (ℓ + 1)))
    (h1 : ∀ i k (x : Λ), g (i, k) ⟨x.val, h x.property⟩ = i x)
    (h2 : ∀ i j k k', (∀ y : Λ', y.val ∉ Λ → g (i, k) y = g (j, k') y) ↔ k = k')
    (i j : Λ → Fin (ℓ + 1)) :
    density ω Λ i j = ∑ k, density ω Λ' (g (i, k)) (g (j, k)) := by
  simp only [density]
  rw [← loc_widen h]
  simp only [← meanMap_apply]
  rw [← map_sum]
  congr 1
  ext σ τ
  obtain ⟨⟨a, k⟩, rfl⟩ := g.surjective σ
  obtain ⟨⟨b, k'⟩, rfl⟩ := g.surjective τ
  rw [Matrix.sum_apply]
  simp only [widen, h1, h2, Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    rw [Finset.sum_eq_single k (fun c _ hc => by simp [hc]) (by simp)]
    simp
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro c _
    rw [ite_eq_right]
    rintro ⟨⟨-, rfl⟩, -, rfl⟩
    exact hk rfl

/-- Configurations on a disjoint union. -/
def glue {A B : Finset (Fin d → ℤ)} (h : Disjoint A B) :
    (A → Fin (ℓ + 1)) × (B → Fin (ℓ + 1)) ≃ ((A ∪ B : Finset (Fin d → ℤ)) → Fin (ℓ + 1)) where
  toFun p y := if hy : y.val ∈ A then p.1 ⟨y.val, hy⟩ else
    p.2 ⟨y.val, (Finset.mem_union.mp y.property).resolve_left hy⟩
  invFun σ := (fun x => σ ⟨x.val, Finset.mem_union_left _ x.property⟩,
    fun x => σ ⟨x.val, Finset.mem_union_right _ x.property⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext x
      simp
    · funext x
      have hx : x.val ∉ A := fun hA => Finset.disjoint_left.mp h hA x.property
      simp [hx]
  right_inv σ := by
    funext y
    by_cases hy : y.val ∈ A <;> simp [hy]

/-- **Subadditivity** over disjoint sets of sites. -/
theorem entropy_union (ω : State d ℓ) {A B : Finset (Fin d → ℤ)} (h : Disjoint A B) :
    entropy (density ω (A ∪ B)) ≤ entropy (density ω A) + entropy (density ω B) := by
  have hd := isDensity_reindex (glue (ℓ := ℓ) h).symm (density_isDensity ω (A ∪ B))
  rw [← entropy_reindex (glue (ℓ := ℓ) h).symm (density ω (A ∪ B))]
  refine (entropy_subadditive hd).trans (le_of_eq ?_)
  have hB (y : B) : y.val ∉ A := fun hA => Finset.disjoint_left.mp h hA y.property
  congr 2
  · ext i j
    refine (density_marginal ω Finset.subset_union_left (glue h) ?_ ?_ i j).symm
    · intro i k x
      simp [glue]
    · intro i j k k'
      constructor
      · intro hy
        funext y
        have := hy ⟨y.val, Finset.mem_union_right _ y.property⟩ (hB y)
        simpa [glue, hB y] using this
      · rintro rfl y hy
        simp [glue, hy]
  · ext i j
    refine (density_marginal ω Finset.subset_union_right ((Equiv.prodComm _ _).trans (glue h))
      ?_ ?_ i j).symm
    · intro i k x
      simp [glue, hB x]
    · intro i j k k'
      constructor
      · intro hy
        funext y
        have := hy ⟨y.val, Finset.mem_union_left _ y.property⟩
          (fun hyB => Finset.disjoint_left.mp h y.property hyB)
        simpa [glue] using this
      · rintro rfl y hy
        have hyA : y.val ∈ A := (Finset.mem_union.mp y.property).resolve_right hy
        simp [glue, hyA]

theorem entropy_le_card (ω : State d ℓ) (A : Finset (Fin d → ℤ)) :
    entropy (density ω A) ≤ A.card * Real.log (ℓ + 1) := by
  refine (entropy_le_log_card (density_isDensity ω A)).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

/-- The sites of a translated set. -/
def shiftEquiv (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) : Λ ≃ Λ.map (addLeftEmbedding x) :=
  Equiv.ofBijective
    (fun y => ⟨x + y.val, Finset.mem_map_of_mem (addLeftEmbedding x) y.property⟩)
    ⟨fun y y' h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)), fun y => by
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.property
      exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩

/-- The entropy does not change under a translation that leaves the state invariant. -/
theorem entropy_translate (ω : State d ℓ) (x : Fin d → ℤ) {Λ : Finset (Fin d → ℤ)}
    (h : ∀ A : Observable Λ ℓ, ω.functional (translation d ℓ x (loc Λ A)) = ω.functional (loc Λ A)) :
    entropy (density ω (Λ.map (addLeftEmbedding x))) = entropy (density ω Λ) := by
  let e : Λ ≃ Λ.map (addLeftEmbedding x) := shiftEquiv x Λ
  let E : (Λ → Fin (ℓ + 1)) ≃ (Λ.map (addLeftEmbedding x) → Fin (ℓ + 1)) :=
    e.arrowCongr (Equiv.refl _)
  rw [← entropy_reindex E]
  congr 1
  ext σ τ
  change ω.functional (loc _ (Matrix.single τ σ 1)) =
    ω.functional (loc Λ (Matrix.single (E.symm τ) (E.symm σ) 1))
  rw [← h, translation_loc]
  congr 2
  ext a b
  have hE (a σ : Λ.map (addLeftEmbedding x) → Fin (ℓ + 1)) : σ = a ↔
      E.symm σ = fun y : Λ => a ⟨x + y.val, Finset.mem_map_of_mem (addLeftEmbedding x) y.property⟩ := by
    constructor
    · rintro rfl
      rfl
    · intro hs
      funext y
      obtain ⟨y', rfl⟩ := e.surjective y
      exact congrFun hs y'
  simp only [moved, Matrix.single_apply, ← hE]

/-! ### Tiling -/

private lemma biUnion_le {ι : Type} {F : Finset (Fin d → ℤ) → ℝ} {b : ℝ}
    (h1 : ∀ A B, Disjoint A B → F (A ∪ B) ≤ F A + F B) (h0 : ∀ A, F A ≤ A.card * b)
    (T : ι → Finset (Fin d → ℤ)) (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (s : Finset ι) :
    F (s.biUnion T) ≤ ∑ i ∈ s, F (T i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0 ∅
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine (h1 _ _ ?_).trans (by linarith)
    rw [Finset.disjoint_biUnion_right]
    exact fun j hj => hT i j fun hij => hi (hij ▸ hj)

/-- The tile number `z`. -/
private def tile (d : ℕ) (c : ℤ) (m : ℕ) (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (boxAt d 0 m).map (addLeftEmbedding fun j => c + m * z j)

private lemma mem_tile {c : ℤ} {m : ℕ} {z y : Fin d → ℤ} :
    y ∈ tile d c m z ↔ ∀ j, c + m * z j ≤ y j ∧ y j < c + m * z j + m := by
  simp only [tile, Finset.mem_map, mem_boxAt, addLeftEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    have := hx j
    simp only [Pi.add_apply]
    omega
  · intro h
    refine ⟨fun j => y j - (c + m * z j), fun j => ?_, ?_⟩
    · have := h j
      dsimp only
      omega
    · funext j
      simp

private lemma tile_disjoint {c : ℤ} {m : ℕ} {z z' : Fin d → ℤ} (h : z ≠ z') :
    Disjoint (tile d c m z) (tile d c m z') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rw [mem_tile] at hy hy'
  apply h
  funext j
  have h1 := hy j
  have h2 := hy' j
  have hm : (0 : ℤ) < m := by omega
  have h3 : (m : ℤ) * z j < m * (z' j + 1) := by linarith
  have h4 : (m : ℤ) * z' j < m * (z j + 1) := by linarith
  have h5 := lt_of_mul_lt_mul_left h3 hm.le
  have h6 := lt_of_mul_lt_mul_left h4 hm.le
  omega

/-- A subadditive function on a large cube is at most the sum over the tiles and the rest. -/
theorem tile_sum {F : Finset (Fin d → ℤ) → ℝ} {b : ℝ}
    (h1 : ∀ A B, Disjoint A B → F (A ∪ B) ≤ F A + F B) (h0 : ∀ A, F A ≤ A.card * b)
    (c : ℤ) (m L : ℕ) {a : ℝ}
    (ha : ∀ x : Fin d → ℤ, (boxAt d 0 m).map (addLeftEmbedding x) ⊆ boxAt d c L →
      F ((boxAt d 0 m).map (addLeftEmbedding x)) ≤ a) :
    F (boxAt d c L) ≤ ((L / m : ℕ) : ℝ) ^ d * a +
      ((L : ℝ) ^ d - (((L / m : ℕ) : ℝ) * m) ^ d) * b := by
  set s : Finset (Fin d → ℤ) := boxAt d 0 (L / m) with hs
  set U := s.biUnion (tile d c m) with hU
  have hsub (z) (hz : z ∈ s) : tile d c m z ⊆ boxAt d c L := by
    intro y hy
    rw [mem_tile] at hy
    rw [hs, mem_boxAt] at hz
    rw [mem_boxAt]
    intro j
    have h2 := hy j
    have h3 := hz j
    have h4 : (m : ℤ) * (z j + 1) ≤ m * (L / m : ℕ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h5 : (m : ℤ) * (L / m : ℕ) ≤ L := by exact_mod_cast Nat.mul_div_le L m
    have h6 : 0 ≤ (m : ℤ) * z j := mul_nonneg (by omega) h3.1
    constructor <;> linarith
  have hUs : U ⊆ boxAt d c L := Finset.biUnion_subset.mpr hsub
  have hcard : U.card = (L / m) ^ d * m ^ d := by
    rw [hU, Finset.card_biUnion fun z _ z' _ hzz => tile_disjoint hzz]
    simp [tile, card_boxAt, hs]
  have h3 : F U ≤ ((L / m : ℕ) : ℝ) ^ d * a := by
    refine (biUnion_le h1 h0 _ (fun z z' => tile_disjoint) s).trans ?_
    refine (Finset.sum_le_card_nsmul s _ a fun z hz => ha _ (hsub z hz)).trans (le_of_eq ?_)
    rw [hs, card_boxAt, nsmul_eq_mul, Nat.cast_pow]
  have h4 : ((boxAt d c L \ U).card : ℝ) = (L : ℝ) ^ d - (((L / m : ℕ) : ℝ) * m) ^ d := by
    rw [Finset.card_sdiff_of_subset hUs, Nat.cast_sub (Finset.card_le_card hUs), hcard, card_boxAt,
      mul_pow]
    push_cast
    rfl
  have h5 := h1 U (boxAt d c L \ U) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hUs] at h5
  have h6 := h0 (boxAt d c L \ U)
  rw [h4] at h6
  linarith

/-- The part of the cube of side `L` that is filled by tiles of side `m`. -/
def filled (d m L : ℕ) : ℝ := ((((L / m : ℕ) : ℝ) * m) / L) ^ d

lemma filled_nonneg (d m L : ℕ) : 0 ≤ filled d m L := by
  unfold filled
  positivity

lemma filled_tendsto (d : ℕ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun L => filled d m L) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => (((L / m : ℕ) : ℝ) * m) / L) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℕ => 1 - (m : ℝ) / L) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      rw [le_div_iff₀ hL', sub_mul, one_mul, div_mul_cancel₀ _ hL'.ne']
      have h2 : L ≤ L / m * m + m := by
        have := Nat.div_add_mod' L m
        have := Nat.mod_lt L hm
        omega
      have h3 : (L : ℝ) ≤ (L / m : ℕ) * m + m := by exact_mod_cast h2
      linarith
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      rw [div_le_one hL']
      exact_mod_cast Nat.div_mul_le_self L m
  simpa [filled] using h.pow d

/-- The entropy per site of a large cube against the entropy of the tiles. -/
theorem box_entropy_le (ω : State d ℓ) (c : ℤ) {m L : ℕ} (hm : 0 < m) (hL : 0 < L) {a : ℝ}
    (ha : ∀ x : Fin d → ℤ, (boxAt d 0 m).map (addLeftEmbedding x) ⊆ boxAt d c L →
      entropy (density ω ((boxAt d 0 m).map (addLeftEmbedding x))) ≤ a) :
    entropy (density ω (boxAt d c L)) / (L : ℝ) ^ d ≤
      filled d m L * (a / (m : ℝ) ^ d) + (1 - filled d m L) * Real.log (ℓ + 1) := by
  have h := tile_sum (F := fun A => entropy (density ω A)) (fun A B => entropy_union ω)
    (entropy_le_card ω) c m L ha
  have hL' : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hm' : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  rw [div_le_iff₀ hL']
  refine h.trans (le_of_eq ?_)
  have hf : filled d m L * (L : ℝ) ^ d = ((L / m : ℕ) : ℝ) ^ d * (m : ℝ) ^ d := by
    rw [filled, div_pow, div_mul_cancel₀ _ hL'.ne', mul_pow]
  have h2 : filled d m L * (a / (m : ℝ) ^ d) * (L : ℝ) ^ d = ((L / m : ℕ) : ℝ) ^ d * a := by
    rw [mul_right_comm, hf]
    field_simp
  have h3 : (1 - filled d m L) * Real.log (ℓ + 1) * (L : ℝ) ^ d =
      ((L : ℝ) ^ d - ((L / m : ℕ) : ℝ) ^ d * (m : ℝ) ^ d) * Real.log (ℓ + 1) := by
    rw [← hf]
    ring
  rw [add_mul, h2, h3, mul_pow]

lemma entropy_div_bddBelow (ω : State d ℓ) : BddBelow (Set.range fun n : ℕ =>
    entropy (density ω (boxAt d 0 (n + 1))) / ((n : ℝ) + 1) ^ d) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (entropy_nonneg (density_isDensity ω _)) (by positivity)

/-- **The entropy per site** of a translation-invariant state is a limit and an infimum. -/
theorem entropy_box_tendsto {ω : State d ℓ} (hω : TranslationInvariant ω) :
    Tendsto (fun n : ℕ => entropy (density ω (boxAt d 0 (n + 1))) / ((n : ℝ) + 1) ^ d) atTop
      (𝓝 (⨅ n : ℕ, entropy (density ω (boxAt d 0 (n + 1))) / ((n : ℝ) + 1) ^ d)) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (ciInf_le (entropy_div_bddBelow ω) n), fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt ha
  have hf := (filled_tendsto d (Nat.succ_pos k)).comp (tendsto_add_atTop_nat 1)
  have h1 := (hf.mul_const (entropy (density ω (boxAt d 0 (k + 1))) / ((k : ℝ) + 1) ^ d)).add
    ((tendsto_const_nhds (x := (1 : ℝ)).sub hf).mul_const (Real.log (ℓ + 1)))
  rw [one_mul, sub_self, zero_mul, add_zero] at h1
  filter_upwards [(tendsto_order.mp h1).2 a hk] with n hn
  refine lt_of_le_of_lt ?_ hn
  have h2 := box_entropy_le ω 0 (Nat.succ_pos k) (Nat.succ_pos n)
    (a := entropy (density ω (boxAt d 0 (k + 1))))
    fun x _ => (entropy_translate ω x fun A => hω x _).le
  push_cast at h2
  exact h2

end HeisenbergDyson
