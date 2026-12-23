-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFrame
public import HeisenbergDyson.MeshPressureBonds

@[expose] public section

/-!
# The bonds of the torus, one after the other

On a large torus every pair of slots over a bond occurs once in a list. Its weights belong to the
exchange operator of the torus.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast NNReal
open Filter HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.MeshPair HeisenbergDyson.LeeYang
open HeisenbergDyson.Torus

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance torusBondsDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.TorusBonds

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The side `L` is large enough that different vectors of the support, and the zero vector, never
lead from one site to the same site. -/
def Large (L : ℕ) : Prop :=
  ∀ u ∈ insert (0 : Fin d → ℤ) C.support, ∀ v ∈ insert (0 : Fin d → ℤ) C.support, ‖u - v‖ < (L : ℝ)

theorem eventually_large : ∀ᶠ L : ℕ in atTop, Large C L := by
  have h (u v : Fin d → ℤ) : ∀ᶠ L : ℕ in atTop, ‖u - v‖ < (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  exact (Finset.eventually_all _).mpr fun u _ => (Finset.eventually_all _).mpr fun v _ => h u v

lemma zero_notMem : (0 : Fin d → ℤ) ∉ C.support := by
  rw [C.hJ_support, C.hJ_zero]
  exact lt_irrefl 0

lemma neg_mem {v : Fin d → ℤ} (hv : v ∈ C.support) : -v ∈ C.support := by
  rw [C.hJ_support] at hv ⊢
  rwa [C.hJ_symm]

variable {C} {L : ℕ} [NeZero L]

lemma Large.move_ne (hL : Large C L) (x : TorusSite d L) {u : Fin d → ℤ} (hu : u ∈ C.support) :
    x ≠ move x u := by
  intro h
  have h1 : move x 0 = move x u := by rw [move_zero, ← h]
  have h2 := move_inj x (hL 0 (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu)) h1
  exact zero_notMem C (h2 ▸ hu)

lemma Large.move_eq (hL : Large C L) (x : TorusSite d L) {u v : Fin d → ℤ} (hu : u ∈ C.support)
    (hv : v ∈ C.support) (h : move x u = move x v) : u = v :=
  move_inj x (hL u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)) h

omit [NeZero L] in
lemma move_neg (x y : TorusSite d L) (u : Fin d → ℤ) : y = move x u ↔ x = move y (-u) := by
  constructor <;> rintro rfl <;> rw [move_add]
  · rw [add_neg_cancel, move_zero]
  · rw [neg_add_cancel, move_zero]

variable (C) in
/-- The exchange weight `(β / 2) ∑ J u` over the vectors `u` from `x` to `y`. -/
def siteWeight (β : ℝ) (x y : TorusSite d L) : ℝ≥0 :=
  Real.toNNReal (β / 2 * ∑ u ∈ C.support, if y = move x u then C.J u else 0)

lemma siteWeight_coe {β : ℝ} (hβ : 0 < β) (x y : TorusSite d L) :
    (siteWeight C β x y : ℝ) = β / 2 * ∑ u ∈ C.support, if y = move x u then C.J u else 0 := by
  refine Real.coe_toNNReal _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_))
  split_ifs
  exacts [C.hJ_nonneg u, le_rfl]

lemma siteWeight_bond (hL : Large C L) {β : ℝ} (hβ : 0 < β) (x : TorusSite d L) {u : Fin d → ℤ}
    (hu : u ∈ C.support) : (siteWeight C β x (move x u) : ℝ) = β / 2 * C.J u := by
  rw [siteWeight_coe hβ, Finset.sum_eq_single u, if_pos rfl]
  · intro v hv hvu
    exact if_neg fun h => hvu (hL.move_eq x hu hv h).symm
  · exact fun h => absurd hu h

lemma siteWeight_symm (hL : Large C L) {β : ℝ} (hβ : 0 < β) (x : TorusSite d L) {u : Fin d → ℤ}
    (hu : u ∈ C.support) : (siteWeight C β (move x u) x : ℝ) = β / 2 * C.J u := by
  have h1 : x = move (move x u) (-u) := (move_neg x _ u).mp rfl
  have h2 := siteWeight_bond hL hβ (move x u) (neg_mem C hu)
  rwa [← h1, C.hJ_symm] at h2

lemma siteWeight_other {β : ℝ} (hβ : 0 < β) {x y : TorusSite d L}
    (h : ∀ u ∈ C.support, y ≠ move x u) : (siteWeight C β x y : ℝ) = 0 := by
  rw [siteWeight_coe hβ, Finset.sum_eq_zero fun u hu => if_neg (h u hu), mul_zero]

lemma siteWeight_self (hL : Large C L) (β : ℝ) (x : TorusSite d L) : siteWeight C β x x = 0 := by
  rw [siteWeight, Finset.sum_eq_zero fun u hu => if_neg (hL.move_ne x hu), mul_zero, Real.toNNReal_zero]

/-! ### The list -/

variable (C L) in
/-- The unordered pairs of slots over the bonds. -/
def pairSet (ℓ : ℕ) (ord : TorusSite d L × Fin ℓ → ℕ) :
    Finset ((TorusSite d L × Fin ℓ) × (TorusSite d L × Fin ℓ)) :=
  Finset.univ.filter fun e => ord e.1 < ord e.2 ∧ ∃ u ∈ C.support, e.2.1 = move e.1.1 u

/-- A list of the pairs of slots over the bonds. -/
structure BondList (C : FiniteRangeCoupling d) (L ℓ q : ℕ) (a b : ℕ → TorusSite d L × Fin ℓ)
    (w : ℕ → ℝ) : Prop where
  bond : ∀ j < q, ∃ u ∈ C.support, (b j).1 = move (a j).1 u ∧ w j = C.J u / C.wSite
  once : ∀ x, ∀ u ∈ C.support, ∀ β β' : Fin ℓ, ∃! j, j < q ∧
    (a j = (x, β) ∧ b j = (move x u, β') ∨ a j = (move x u, β') ∧ b j = (x, β))
  degree : ∀ v, ((Finset.range q).filter fun j => a j = v ∨ b j = v).card ≤ 2 * C.support.card * ℓ

private lemma degree_bound {ℓ q : ℕ} {a b : ℕ → TorusSite d L × Fin ℓ}
    (hbond : ∀ j < q, ∃ u ∈ C.support, (b j).1 = move (a j).1 u)
    (hinj : ∀ i < q, ∀ j < q, a i = a j → b i = b j → i = j) (v : TorusSite d L × Fin ℓ) :
    ((Finset.range q).filter fun j => a j = v ∨ b j = v).card ≤ 2 * C.support.card * ℓ := by
  have hside (a b : ℕ → TorusSite d L × Fin ℓ)
      (hbond : ∀ j < q, ∃ u ∈ C.support, (b j).1 = move (a j).1 u)
      (hinj : ∀ i < q, ∀ j < q, a i = a j → b i = b j → i = j) :
      ((Finset.range q).filter fun j => a j = v).card ≤ C.support.card * ℓ := by
    have hcard : ((C.support.image fun u => move v.1 u) ×ˢ (Finset.univ : Finset (Fin ℓ))).card ≤
        C.support.card * ℓ := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right ℓ Finset.card_image_le
    refine (Finset.card_le_card_of_injOn b ?_ ?_).trans hcard
    · intro j hj
      obtain ⟨hj, hv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      obtain ⟨u, hu, h⟩ := hbond j (Finset.mem_range.mp hj)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨u, hu, by rw [h, hv]⟩, Finset.mem_univ _⟩)
    · intro i hi j hj h
      obtain ⟨hi, hiv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      obtain ⟨hj, hjv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (hiv.trans hjv.symm) h
  rw [Finset.filter_or, mul_assoc, two_mul]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (hside a b hbond hinj) ?_)
  refine hside b a (fun j hj => ?_) fun i hi j hj h h' => hinj i hi j hj h' h
  obtain ⟨u, hu, h⟩ := hbond j hj
  exact ⟨-u, neg_mem C hu, (move_neg _ _ u).mp h⟩

/-- **The list of the bonds.** -/
theorem exists_list (hL : Large C L) {ℓ : ℕ} (hℓ : 0 < ℓ) (hC : C.support.Nonempty) :
    ∃ (q : ℕ) (a b : ℕ → TorusSite d L × Fin ℓ) (w : ℕ → ℝ), 0 < q ∧ BondList C L ℓ q a b w := by
  let W := TorusSite d L × Fin ℓ
  let ord : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let E := pairSet C L ℓ fun v => (ord v).val
  have hE (e : W × W) : e ∈ E ↔ (ord e.1).val < (ord e.2).val ∧ ∃ u ∈ C.support, e.2.1 = move e.1.1 u := by
    simp only [E, pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have key (x : TorusSite d L) (u : Fin d → ℤ) (hu : u ∈ C.support) (β β' : Fin ℓ) :
      ∃ e ∈ E, (e = ((x, β), (move x u, β')) ∨ e = ((move x u, β'), (x, β))) ∧
        ∀ e' ∈ E, (e' = ((x, β), (move x u, β')) ∨ e' = ((move x u, β'), (x, β))) → e' = e := by
    have hne : ((x, β) : W) ≠ (move x u, β') := fun h => hL.move_ne x hu (congrArg Prod.fst h)
    have hord : (ord (x, β)).val ≠ (ord (move x u, β')).val :=
      fun h => hne (ord.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hord with h | h
    · refine ⟨((x, β), (move x u, β')), (hE _).mpr ⟨h, u, hu, rfl⟩, Or.inl rfl, ?_⟩
      rintro e' he' (rfl | rfl)
      · rfl
      · exact absurd ((hE _).mp he').1 (Nat.lt_asymm h)
    · refine ⟨((move x u, β'), (x, β)), (hE _).mpr ⟨h, -u, neg_mem C hu, (move_neg _ _ u).mp rfl⟩,
        Or.inr rfl, ?_⟩
      rintro e' he' (rfl | rfl)
      · exact absurd ((hE _).mp he').1 (Nat.lt_asymm h)
      · rfl
  obtain ⟨u₀, hu₀⟩ := hC
  obtain ⟨e₀, he₀, -⟩ := key 0 u₀ hu₀ ⟨0, hℓ⟩ ⟨0, hℓ⟩
  let e : Fin E.card ≃ E := E.equivFin.symm
  let f : ℕ → W × W := fun j => if h : j < E.card then (e ⟨j, h⟩).val else e₀
  have hf (j : ℕ) (hj : j < E.card) : f j = (e ⟨j, hj⟩).val := dif_pos hj
  have hfE (j : ℕ) (hj : j < E.card) : f j ∈ E := by
    rw [hf j hj]
    exact (e ⟨j, hj⟩).2
  have hfinj (i : ℕ) (hi : i < E.card) (j : ℕ) (hj : j < E.card) (h : f i = f j) : i = j := by
    rw [hf i hi, hf j hj] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))
  have hfsurj (g : W × W) (hg : g ∈ E) : ∃ j < E.card, f j = g :=
    ⟨(e.symm ⟨g, hg⟩).val, (e.symm ⟨g, hg⟩).isLt, by
      rw [hf _ (e.symm ⟨g, hg⟩).isLt, Fin.eta, Equiv.apply_symm_apply]⟩
  have hbond (j : ℕ) (hj : j < E.card) : ∃ u ∈ C.support, (f j).2.1 = move (f j).1.1 u :=
    ((hE _).mp (hfE j hj)).2
  choose! u hu hmove using hbond
  refine ⟨E.card, fun j => (f j).1, fun j => (f j).2, fun j => C.J (u j) / C.wSite,
    Finset.card_pos.mpr ⟨e₀, he₀⟩, fun j hj => ⟨u j, hu j hj, hmove j hj, rfl⟩, ?_, ?_⟩
  · intro x v hv β β'
    obtain ⟨g, hg, hor, huniq⟩ := key x v hv β β'
    obtain ⟨j, hj, hjg⟩ := hfsurj g hg
    refine ⟨j, ⟨hj, ?_⟩, ?_⟩
    · beta_reduce
      rw [hjg]
      rcases hor with rfl | rfl
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
    · rintro i ⟨hi, h⟩
      refine hfinj i hi j hj ((huniq _ (hfE i hi) ?_).trans hjg.symm)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl (Prod.ext h1 h2), Or.inr (Prod.ext h1 h2)]
  · exact degree_bound (fun j hj => ⟨u j, hu j hj, hmove j hj⟩)
      fun i hi j hj h1 h2 => hfinj i hi j hj (Prod.ext h1 h2)

/-- **The generator of the list** is the exchange operator of the torus. -/
theorem BondList.generator [Fintype (TorusSite d L)] (hL : Large C L) {ℓ q : ℕ} {a b : ℕ → TorusSite d L × Fin ℓ}
    {w : ℕ → ℝ} (h : BondList C L ℓ q a b w) (hC : 0 < C.wSite) {β : ℝ} (hβ : 0 < β) :
    β • ∑ j ∈ Finset.range q, (C.wSite * w j / 2) •
        (SlotColor.matrix (Equiv.swap (a j) (b j)) - 1) = slotExchange ℓ (siteWeight C β) := by
  have hne (j : ℕ) (hj : j < q) : (a j).1 ≠ (b j).1 := by
    obtain ⟨u, hu, h1, -⟩ := h.bond j hj
    rw [h1]
    exact hL.move_ne _ hu
  rw [Compress.slotExchange_pairs, Compress.pair_sum (Finset.range q) fun j => (a j, b j)]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    obtain ⟨u, hu, h1, h2⟩ := h.bond j hj
    dsimp only [Prod.swap]
    rw [if_neg (hne j hj), if_neg (hne j hj).symm, Equiv.swap_comm (b j) (a j), ← add_smul, smul_smul,
      h1, siteWeight_bond hL hβ _ hu, siteWeight_symm hL hβ _ hu, h2]
    congr 1
    field_simp
    ring
  · exact fun j hj h1 => hne j (Finset.mem_range.mp hj) (congrArg Prod.fst h1)
  · intro e he
    by_cases h1 : e.1.1 = e.2.1
    · rw [if_pos h1, zero_smul]
    · rw [if_neg h1, siteWeight_other hβ, zero_div, zero_smul]
      intro u hu h2
      obtain ⟨j, ⟨hj, hor⟩, -⟩ := h.once e.1.1 u hu e.1.2 e.2.2
      refine he j (Finset.mem_range.mpr hj) ?_
      rw [← h2] at hor
      rcases hor with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (Prod.ext h3.symm h4.symm)
      · exact Or.inr (Prod.ext h4.symm h3.symm)
  · intro j hj j' hj' h1
    have hj := Finset.mem_range.mp hj
    have hj' := Finset.mem_range.mp hj'
    obtain ⟨u, hu, h2, -⟩ := h.bond j hj
    have hb : b j = (move (a j).1 u, (b j).2) := Prod.ext h2 rfl
    refine (h.once (a j).1 u hu (a j).2 (b j).2).unique ⟨hj', ?_⟩ ⟨hj, Or.inl ⟨rfl, hb⟩⟩
    rcases h1 with h1 | h1
    · exact Or.inl ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).trans hb⟩
    · exact Or.inr ⟨(congrArg Prod.fst h1).trans hb, congrArg Prod.snd h1⟩

/-! ### The weights of the bonds -/

variable (C) in
/-- The support is not empty, and the relative weights have a positive lower bound. -/
theorem exists_floor (hd : 0 < d) : C.support.Nonempty ∧ 0 < C.wSite ∧
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ u ∈ C.support, w₀ ≤ C.J u / C.wSite ∧ C.J u / C.wSite ≤ 1 := by
  have hne : C.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := C.hJ_gen
    rw [h, Finset.coe_empty, AddSubgroup.closure_empty] at h1
    have h2 : (fun _ => 1 : Fin d → ℤ) ∈ (⊥ : AddSubgroup (Fin d → ℤ)) := h1 ▸ AddSubgroup.mem_top _
    exact one_ne_zero (congrFun (AddSubgroup.mem_bot.mp h2) ⟨0, hd⟩)
  have hle (u : Fin d → ℤ) (hu : u ∈ C.support) : C.J u ≤ C.wSite :=
    Finset.single_le_sum (fun v _ => C.hJ_nonneg v) hu
  have hpos (u : Fin d → ℤ) (hu : u ∈ C.support) : 0 < C.J u := (C.hJ_support u).mp hu
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image C.support C.J hne
  have hW : 0 < C.wSite := (hpos u₀ hu₀).trans_le (hle u₀ hu₀)
  exact ⟨hne, hW, C.J u₀ / C.wSite, div_pos (hpos u₀ hu₀) hW, fun u hu =>
    ⟨div_le_div_of_nonneg_right (hmin u hu) hW.le, (div_le_one hW).mpr (hle u hu)⟩⟩

end HeisenbergDyson.TorusBonds
