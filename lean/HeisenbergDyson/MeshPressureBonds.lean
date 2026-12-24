-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPressureRounds
public import HeisenbergDyson.PressureLimit

@[expose] public section

/-!
# The bonds of one round

Every pair of slots over a bond occurs once in a round. So the generator of the inner bonds is the
exchange operator of the interior, and the number of the crossing bonds is at most the number of the
pairs of slots times the surface of the interior.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast NNReal
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.MeshPair HeisenbergDyson.LeeYang HeisenbergDyson.Main

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance meshBondsDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.Compress

/-! ### Sums over unordered pairs -/

lemma pair_sum {W E : Type} [Fintype W] [AddCommMonoid E] (s : Finset ℕ) (f : ℕ → W × W)
    (g : W × W → E) (hne : ∀ j ∈ s, (f j).1 ≠ (f j).2)
    (hcov : ∀ e, (∀ j ∈ s, ¬ (e = f j ∨ e = (f j).swap)) → g e = 0)
    (hinj : ∀ j ∈ s, ∀ j' ∈ s, (f j' = f j ∨ f j' = (f j).swap) → j' = j) :
    ∑ e, g e = ∑ j ∈ s, (g (f j) + g (f j).swap) := by
  have h1 (j : ℕ) (hj : j ∈ s) :
      g (f j) + g (f j).swap = ∑ e ∈ ({f j, (f j).swap} : Finset (W × W)), g e := by
    rw [Finset.sum_pair]
    exact fun h => hne j hj (congrArg Prod.fst h)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => hcov e fun j hj h => he ?_
    exact Finset.mem_biUnion.mpr ⟨j, hj, by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact h⟩
  · intro j hj j' hj' hjj
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_insert, Finset.mem_singleton] at he he'
    refine hjj (hinj j' hj' j hj ?_)
    rcases he with rfl | rfl <;> rcases he' with h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [← h, Prod.swap_swap])
    · exact Or.inl (Prod.swap_injective h)

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ D : Finset (Fin d → ℤ)} {m₀ : ℕ}

lemma support_neg {v : Fin d → ℤ} (hv : v ∈ C.support) : -v ∈ C.support := by
  rw [C.hJ_support] at hv ⊢
  rwa [C.hJ_symm]

lemma wSite_pos' (P : Pattern C B Λ m₀) : 0 < C.wSite := by
  obtain ⟨hv, -, -⟩ := pattern_bond P P.q_pos
  exact lt_of_lt_of_le ((C.hJ_support _).mp hv)
    (Finset.single_le_sum (fun v _ => C.hJ_nonneg v) hv)

/-- Two bonds of one round with the same slots are equal. -/
lemma pattern_once (P : Pattern C B Λ m₀) {i j : ℕ} (hi : i < P.q) (hj : j < P.q)
    (h : P.a j = P.a i ∧ P.b j = P.b i ∨ P.a j = P.b i ∧ P.b j = P.a i) : j = i :=
  (P.round.once (P.a i) (P.b i) (pattern_bond P hi).1).unique ⟨lt_of_lt_of_le hj P.le, h⟩
    ⟨lt_of_lt_of_le hi P.le, Or.inl ⟨rfl, rfl⟩⟩

/-! ### The crossing bonds -/

/-- The number of the crossing bonds of one round. -/
theorem crossing_card (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) :
    ((Finset.range P.Q).filter fun i => ¬ ((P.a i).1.val ∈ D ↔ (P.b i).1.val ∈ D)).card ≤
      ((D ×ˢ C.support).filter fun e => e.1 + e.2 ∉ D).card * Fintype.card B ^ 2 := by
  have hbond (i : ℕ) (hi : i < P.Q) (h : ¬ ((P.a i).1.val ∈ D ↔ (P.b i).1.val ∈ D)) : i < P.q :=
    (P.first i hi).mpr fun hh => h (by rw [hh])
  let f : ℕ → ((Fin d → ℤ) × (Fin d → ℤ)) × (B × B) := fun i =>
    if (P.a i).1.val ∈ D then (((P.a i).1.val, (P.b i).1.val - (P.a i).1.val), ((P.a i).2, (P.b i).2))
    else (((P.b i).1.val, (P.a i).1.val - (P.b i).1.val), ((P.b i).2, (P.a i).2))
  have hcard : (((D ×ˢ C.support).filter fun e => e.1 + e.2 ∉ D) ×ˢ
      (Finset.univ : Finset (B × B))).card =
        ((D ×ˢ C.support).filter fun e => e.1 + e.2 ∉ D).card * Fintype.card B ^ 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, sq]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    have hv := (pattern_bond P (hbond i hi.1 hi.2)).1
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    by_cases ha : (P.a i).1.val ∈ D
    · have hb : (P.b i).1.val ∉ D := fun hb => hi.2 (iff_of_true ha hb)
      simp only [f, if_pos ha, add_sub_cancel]
      exact ⟨⟨ha, hv⟩, hb⟩
    · have hb : (P.b i).1.val ∈ D := by
        by_contra hb
        exact hi.2 (iff_of_false ha hb)
      simp only [f, if_neg ha, add_sub_cancel]
      refine ⟨⟨hb, ?_⟩, ha⟩
      have := support_neg hv
      rwa [neg_sub] at this
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    refine (pattern_once P (hbond i hi.1 hi.2) (hbond j hj.1 hj.2) ?_).symm
    have key : ∀ (x y x' y' : SpatialFrame.Slots (B := B) Λ),
        ((x.1.val, y.1.val - x.1.val), (x.2, y.2)) = ((x'.1.val, y'.1.val - x'.1.val), (x'.2, y'.2)) →
          x' = x ∧ y' = y := by
      intro x y x' y' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      rw [h1, sub_left_inj] at h2
      exact ⟨Prod.ext (Subtype.ext h1.symm) h3.symm, Prod.ext (Subtype.ext h2.symm) h4.symm⟩
    by_cases ha : (P.a i).1.val ∈ D <;> by_cases ha' : (P.a j).1.val ∈ D <;>
      simp only [f, ha, ha', if_true, if_false] at hij
    · exact Or.inl (key _ _ _ _ hij)
    · exact Or.inr (key _ _ _ _ hij).symm
    · exact Or.inr (key _ _ _ _ hij)
    · exact Or.inl (key _ _ _ _ hij).symm

/-- The number of the crossing layers of the mesh with `R` rounds. -/
theorem crossing_layers (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) {R : ℕ} (hR : 0 < R) :
    (Finset.univ.filter fun t : Fin (P.last R + 1) =>
        ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)).card ≤
      R * (((D ×ˢ C.support).filter fun e => e.1 + e.2 ∉ D).card * Fintype.card B ^ 2) := by
  refine le_trans ?_ (Nat.mul_le_mul_left R (crossing_card P D))
  rw [← Finset.card_range R, ← Finset.card_product, Finset.card_range]
  refine Finset.card_le_card_of_injOn (fun t => (t.val / P.Q, t.val % P.Q)) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    have h1 : t.val < P.Q * R := lt_of_lt_of_eq t.isLt ((P.last_succ hR).trans (mul_comm _ _))
    exact ⟨Nat.div_lt_of_lt_mul h1, Nat.mod_lt _ P.round.pos, ht.2⟩
  · intro t _ t' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    apply Fin.ext
    rw [← Nat.div_add_mod t.val P.Q, ← Nat.div_add_mod t'.val P.Q, h1, h2]

/-! ### The generator of the inner bonds -/

lemma slotExchange_pairs {X : Type} [Fintype X] (ℓ : ℕ) (c : X → X → ℝ≥0) :
    slotExchange ℓ c = ∑ e : (X × Fin ℓ) × (X × Fin ℓ),
      (if e.1.1 = e.2.1 then 0 else (c e.1.1 e.2.1 : ℝ) / 2) •
        (SlotColor.matrix (Equiv.swap e.1 e.2) - 1) := by
  rw [← exchangeList_generator, clocks, exchangeList, List.map_map, clockGenerator_map,
    Finset.sum_map_toList]
  refine Finset.sum_congr (by congr!) fun e _ => ?_
  rw [Surface.color_matrix_permutation]
  simp only [Function.comp]
  congr 1
  split_ifs <;> simp

lemma innerPair_spec {V W : Type} [Fintype V] [Fintype W] {ι : W → V} (w₀ : W) {u v : V}
    (h : u ∈ Set.range ι ∧ v ∈ Set.range ι) :
    ι (innerPair ι w₀ u v).1 = u ∧ ι (innerPair ι w₀ u v).2 = v := by
  rw [innerPair, dif_pos h]
  exact ⟨h.1.choose_spec, h.2.choose_spec⟩

lemma swap_term {W : Type} [Fintype W] (w : W) :
    SlotColor.matrix (Equiv.swap w w) - (1 : Matrix (W → Bool) (W → Bool) ℝ) = 0 := by
  rw [Equiv.swap_self]
  exact sub_eq_zero.mpr SlotColor.matrix_one

/-- **The generator of the inner bonds** is the exchange operator of the interior. -/
theorem inner_generator {ℓ : ℕ} (P : Pattern C (Fin ℓ) Λ m₀) (hD : D ⊆ Λ)
    (w₀ : SpatialFrame.Slots (B := Fin ℓ) D) {β : ℝ} (hβ : 0 < β) :
    β • ∑ j ∈ Finset.range P.q, (C.wSite * P.w j / 2) •
        (SlotColor.matrix (Equiv.swap (innerPair (incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).1
          (innerPair (incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).2) - 1) =
      slotExchange ℓ fun x y : D => pairWeight C β x y := by
  let ι := incl (Fin ℓ) hD
  let f : ℕ → SpatialFrame.Slots (B := Fin ℓ) D × SpatialFrame.Slots (B := Fin ℓ) D :=
    fun j => innerPair ι w₀ (P.a j) (P.b j)
  let s := (Finset.range P.q).filter fun j => P.a j ∈ Set.range ι ∧ P.b j ∈ Set.range ι
  have hs (j : ℕ) (hj : j ∈ s) : j < P.q ∧ ι (f j).1 = P.a j ∧ ι (f j).2 = P.b j := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp h1, innerPair_spec w₀ h2⟩
  have hsite (w : SpatialFrame.Slots (B := Fin ℓ) D) : (ι w).1.val = w.1.val := rfl
  rw [slotExchange_pairs, pair_sum s f]
  · rw [Finset.smul_sum]
    refine (Finset.sum_subset (Finset.filter_subset (fun j => P.a j ∈ Set.range ι ∧
      P.b j ∈ Set.range ι) (Finset.range P.q)) fun j hj hjs => ?_).symm.trans ?_
    · have h1 : ¬ (P.a j ∈ Set.range ι ∧ P.b j ∈ Set.range ι) :=
        fun h => hjs (Finset.mem_filter.mpr ⟨hj, h⟩)
      rw [innerPair_other w₀ h1, swap_term, smul_zero, smul_zero]
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hq, ha, hb⟩ := hs j hj
      obtain ⟨hv, hw, -⟩ := pattern_bond P hq
      have hne : (f j).1.1 ≠ (f j).2.1 := by
        intro h
        apply (P.first j (lt_of_lt_of_le hq P.le)).mp hq
        apply Subtype.ext
        rw [← ha, ← hb, hsite, hsite, h]
      have hJ : (P.b j).1.val - (P.a j).1.val = (f j).2.1.val - (f j).1.1.val := by
        rw [← ha, ← hb, hsite, hsite]
      have hJ' : C.J ((f j).1.1.val - (f j).2.1.val) = C.J ((f j).2.1.val - (f j).1.1.val) := by
        rw [← C.hJ_symm, neg_sub]
      have hw0 := (wSite_pos' P).ne'
      rw [Prod.fst_swap, Prod.snd_swap, if_neg hne, if_neg hne.symm, pairWeight_coe C hβ,
        pairWeight_coe C hβ, hJ', Equiv.swap_comm (f j).2, ← add_smul, smul_smul, hw, hJ]
      congr 1
      field_simp
      ring
  · intro j hj h
    obtain ⟨hq, ha, hb⟩ := hs j hj
    apply (P.first j (lt_of_lt_of_le hq P.le)).mp hq
    rw [← ha, ← hb, h]
  · intro e he
    by_cases h1 : e.1.1 = e.2.1
    · rw [if_pos h1, zero_smul]
    · by_cases h2 : e.2.1.val - e.1.1.val ∈ C.support
      · exfalso
        obtain ⟨j, ⟨hj, hh⟩, -⟩ := P.round.once (ι e.1) (ι e.2) h2
        have hjq : j < P.q := by
          apply (P.first j hj).mpr
          intro h
          rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at h
          · exact h1 (Subtype.ext (congrArg (fun u : Λ => u.val) h))
          · exact h1 (Subtype.ext (congrArg (fun u : Λ => u.val) h).symm)
        have hinj := incl_injective (Fin ℓ) hD
        rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine he j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjq, ?_⟩) (Or.inl ?_)
          · exact ⟨⟨_, h3.symm⟩, ⟨_, h4.symm⟩⟩
          · simp only [f, h3, h4]
            exact (innerPair_inner hinj w₀ e.1 e.2).symm
        · refine he j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjq, ?_⟩) (Or.inr ?_)
          · exact ⟨⟨_, h3.symm⟩, ⟨_, h4.symm⟩⟩
          · simp only [f, h3, h4]
            rw [innerPair_inner hinj w₀ e.2 e.1]
            rfl
      · have h3 : C.J (e.2.1.val - e.1.1.val) = 0 :=
          le_antisymm (not_lt.mp fun h => h2 ((C.hJ_support _).mpr h)) (C.hJ_nonneg _)
        rw [if_neg h1, pairWeight_coe C hβ, h3, mul_zero, zero_div, zero_smul]
  · intro j hj j' hj' h
    obtain ⟨hq, ha, hb⟩ := hs j hj
    obtain ⟨hq', ha', hb'⟩ := hs j' hj'
    refine pattern_once P hq hq' ?_
    rw [← ha, ← hb, ← ha', ← hb']
    rcases h with h | h
    · exact Or.inl ⟨by rw [h], by rw [h]⟩
    · exact Or.inr ⟨by rw [h, Prod.fst_swap], by rw [h, Prod.snd_swap]⟩

end HeisenbergDyson.Compress
