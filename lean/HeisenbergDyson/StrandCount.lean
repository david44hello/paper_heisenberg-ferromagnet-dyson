-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# An isolated free strand against the free walk

A picture is a family of coins: at the time `t` the coin decides whether the two slots `a t` and
`b t` are exchanged. Its weight is the probability of the coins times the number of invariant
colorings that are `true` on the pins. A strand that never meets a pin, and whose possible exchange
partners all lie on strands that meet a pin, follows a given path with at most twice the probability
of the free walk.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Strand

variable {T V : Type} [Fintype T] [Fintype V]

/-- One step of a picture: at the time `t` the coin `c t` exchanges the slots `a t` and `b t`. -/
def step (s : Equiv.Perm T) (a b : T → V) (c : T → Bool) (z : T × V) : T × V :=
  (s z.1, if c z.1 then Equiv.swap (a z.1) (b z.1) z.2 else z.2)

/-- The probability of the coins. -/
def coinWeight (p : T → ℝ) (c : T → Bool) : ℝ := ∏ t, if c t then p t else 1 - p t

/-- The number of colorings that are constant along strands and `true` on the pins `P`. -/
def colorings (s : Equiv.Perm T) (a b : T → V) (P : Set (T × V)) (c : T → Bool) : ℕ :=
  (Finset.univ.filter fun σ : T × V → Bool =>
    (∀ z, σ (step s a b c z) = σ z) ∧ ∀ z ∈ P, σ z = true).card

/-- The strand through `z` never meets a pin. -/
def Free (s : Equiv.Perm T) (a b : T → V) (P : Set (T × V)) (c : T → Bool) (z : T × V) : Prop :=
  ∀ n : ℕ, (step s a b c)^[n] z ∉ P

/-- The positions of the strand that starts at `z`, frozen after `m` steps. -/
def path (s : Equiv.Perm T) (a b : T → V) (c : T → Bool) (z : T × V) (m : ℕ) : ℕ → V :=
  fun j => ((step s a b c)^[min j m] z).2

/-- During the first `m` steps every possible exchange partner of the strand from `z` lies on a
strand that meets a pin. -/
def Alone (s : Equiv.Perm T) (a b : T → V) (P : Set (T × V)) (c : T → Bool) (z : T × V) (m : ℕ) :
    Prop :=
  ∀ j < m, ∀ y : V,
    (((step s a b c)^[j] z).2 = a ((step s a b c)^[j] z).1 ∧ y = b ((step s a b c)^[j] z).1 ∨
      ((step s a b c)^[j] z).2 = b ((step s a b c)^[j] z).1 ∧ y = a ((step s a b c)^[j] z).1) →
    ¬ Free s a b P c (((step s a b c)^[j] z).1, y)

/-! ### One step and the iterates -/

section Steps
omit [Fintype T] [Fintype V]

private lemma step_injective (s : Equiv.Perm T) (a b : T → V) (c : T → Bool) :
    Function.Injective (step s a b c) := by
  rintro ⟨t, x⟩ ⟨t', y⟩ h
  simp only [step, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  by_cases hc : c t
  · simpa [hc] using h
  · simpa [hc] using h

/-- The coin at the time `t` matters only on the two slots `a t` and `b t`. -/
private lemma step_congr {s : Equiv.Perm T} {a b : T → V} {c c' : T → Bool} {w : T × V}
    (h : w.2 = a w.1 ∨ w.2 = b w.1 → c' w.1 = c w.1) : step s a b c' w = step s a b c w := by
  by_cases hw : w.2 = a w.1 ∨ w.2 = b w.1
  · simp only [step, h hw]
  · rw [not_or] at hw
    simp only [step, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2, ite_self]

/-- On the two slots, a step with one coin is a step with the other coin from one of the slots. -/
private lemma step_slot (s : Equiv.Perm T) (a b : T → V) (c c' : T → Bool) {t : T} {y : V}
    (hy : y = a t ∨ y = b t) :
    ∃ y', (y' = a t ∨ y' = b t) ∧ step s a b c' (t, y) = step s a b c (t, y') := by
  by_cases h : c' t = c t
  · exact ⟨y, hy, step_congr fun _ => h⟩
  · refine ⟨Equiv.swap (a t) (b t) y, ?_, ?_⟩
    · rcases hy with rfl | rfl
      · exact Or.inr (Equiv.swap_apply_left _ _)
      · exact Or.inl (Equiv.swap_apply_right _ _)
    · cases hc : c t <;> cases hc' : c' t <;> simp_all [step]

/-- An invariant coloring is constant along the iterates. -/
private lemma color_iterate {s : Equiv.Perm T} {a b : T → V} {c : T → Bool} {σ : T × V → Bool}
    (h : ∀ w, σ (step s a b c w) = σ w) (n : ℕ) (w : T × V) :
    σ ((step s a b c)^[n] w) = σ w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', h, ih]

/-! ### The touched times -/

/-- The times at which the strand from `z` sits, in its first `m` steps, on one of the two slots of
the coin. -/
private def Touched (s : Equiv.Perm T) (a b : T → V) (c : T → Bool) (z : T × V) (m : ℕ) (t : T) :
    Prop :=
  ∃ j < m, ((step s a b c)^[j] z).1 = t ∧
    (((step s a b c)^[j] z).2 = a t ∨ ((step s a b c)^[j] z).2 = b t)

/-- The first `m` steps of the strand depend only on the coins at the touched times. -/
private lemma iterate_congr {s : Equiv.Perm T} {a b : T → V} {c c' : T → Bool} {z : T × V} {m : ℕ}
    (h : ∀ t, Touched s a b c z m t → c' t = c t) :
    ∀ j ≤ m, (step s a b c')^[j] z = (step s a b c)^[j] z := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact step_congr fun hw => h _ ⟨j, by omega, rfl, hw⟩

private lemma touched_congr {s : Equiv.Perm T} {a b : T → V} {c c' : T → Bool} {z : T × V} {m : ℕ}
    (h : ∀ t, Touched s a b c z m t → c' t = c t) (t : T) :
    Touched s a b c' z m t ↔ Touched s a b c z m t := by
  unfold Touched
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [iterate_congr h j hj.le]

private lemma path_congr {s : Equiv.Perm T} {a b : T → V} {c c' : T → Bool} {z : T × V} {m : ℕ}
    (h : ∀ t, Touched s a b c z m t → c' t = c t) : path s a b c' z m = path s a b c z m := by
  funext j
  simp only [path, iterate_congr h _ (min_le_right j m)]

end Steps

/-! ### The factor two -/

/-- The invariant colorings that are `true` on the pins and `false` at `z`. -/
private def falseSet (s : Equiv.Perm T) (a b : T → V) (P : Set (T × V)) (c : T → Bool)
    (z : T × V) : Finset (T × V → Bool) :=
  Finset.univ.filter fun σ =>
    ((∀ w, σ (step s a b c w) = σ w) ∧ ∀ w ∈ P, σ w = true) ∧ σ z = false

/-- A point whose strand joins the strand of a free point is not a pin. -/
private lemma not_pin_of_join {s : Equiv.Perm T} {a b : T → V} {P : Set (T × V)} {c : T → Bool}
    {z w : T × V} (hz : Free s a b P c z)
    (hw : ∃ k l : ℕ, (step s a b c)^[k] w = (step s a b c)^[l] z) : w ∉ P := by
  obtain ⟨k, l, hkl⟩ := hw
  obtain ⟨n, hn, hper⟩ := (step_injective s a b c).mem_periodicPts w
  have hback : (step s a b c)^[n * k] w = w := (hper.mul_const k)
  have hle : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  have hreach : (step s a b c)^[n * k - k + l] z = w := by
    rw [Function.iterate_add_apply, ← hkl, ← Function.iterate_add_apply, Nat.sub_add_cancel hle,
      hback]
  rw [← hreach]
  exact hz _

/-- Flipping the color of a free strand: at least half of the colorings are `false` there. -/
private lemma colorings_le_two_mul {s : Equiv.Perm T} {a b : T → V} {P : Set (T × V)}
    {c : T → Bool} {z : T × V} (hz : Free s a b P c z) :
    colorings s a b P c ≤ 2 * (falseSet s a b P c z).card := by
  set O : T × V → Prop := fun w => ∃ k l : ℕ, (step s a b c)^[k] w = (step s a b c)^[l] z with hO
  have hOstep : ∀ w, O (step s a b c w) ↔ O w := by
    intro w
    constructor
    · rintro ⟨k, l, h⟩
      exact ⟨k + 1, l, by rw [Function.iterate_succ_apply, h]⟩
    · rintro ⟨k, l, h⟩
      refine ⟨k, l + 1, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h,
        Function.iterate_succ_apply']
  have hOz : O z := ⟨0, 0, rfl⟩
  set flip : (T × V → Bool) → T × V → Bool := fun σ w => if O w then !σ w else σ w with hflip
  have hsub : (Finset.univ.filter fun σ : T × V → Bool =>
      (∀ w, σ (step s a b c w) = σ w) ∧ ∀ w ∈ P, σ w = true) ⊆
      falseSet s a b P c z ∪ (falseSet s a b P c z).image flip := by
    intro σ hσ
    obtain ⟨hinv, hpin⟩ := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_union]
    cases hc : σ z with
    | false => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hinv, hpin⟩, hc⟩)
    | true =>
      refine Or.inr (Finset.mem_image.mpr ⟨flip σ, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨fun w => ?_, fun w hw => ?_⟩, ?_⟩, ?_⟩)
      · simp only [hflip, hOstep, hinv]
      · have hnot : ¬ O w := fun h => not_pin_of_join hz h hw
        simp only [hflip, ite_eq_right hnot, hpin w hw]
      · simp only [hflip, ite_eq_left hOz, hc, Bool.not_true]
      · funext w
        by_cases h : O w <;> simp [hflip, h]
  calc colorings s a b P c
      ≤ (falseSet s a b P c z ∪ (falseSet s a b P c z).image flip).card :=
        Finset.card_le_card hsub
    _ ≤ (falseSet s a b P c z).card + ((falseSet s a b P c z).image flip).card :=
        Finset.card_union_le _ _
    _ ≤ 2 * (falseSet s a b P c z).card := by
        have := Finset.card_image_le (s := falseSet s a b P c z) (f := flip)
        omega

/-! ### Recoloring -/

/-- Two colorings that are `false` on an isolated free strand agree on both slots of every touched
time: on the strand they are `false`, on the partner they are `true`. -/
private lemma agree_on_slots {s : Equiv.Perm T} {a b : T → V} {P : Set (T × V)} {c : T → Bool}
    {z : T × V} {m : ℕ} (halone : Alone s a b P c z m) {σ σ' : T × V → Bool}
    (hσ : σ ∈ falseSet s a b P c z) (hσ' : σ' ∈ falseSet s a b P c z) {t : T}
    (ht : Touched s a b c z m t) {y : V} (hy : y = a t ∨ y = b t) : σ (t, y) = σ' (t, y) := by
  obtain ⟨⟨hinv, hpin⟩, hz⟩ := (Finset.mem_filter.mp hσ).2
  obtain ⟨⟨hinv', hpin'⟩, hz'⟩ := (Finset.mem_filter.mp hσ').2
  obtain ⟨j, hj, rfl, hslot⟩ := ht
  by_cases hsame : y = ((step s a b c)^[j] z).2
  · subst hsame
    rw [Prod.mk.eta, color_iterate hinv, color_iterate hinv', hz, hz']
  · have hmeet : ¬ Free s a b P c (((step s a b c)^[j] z).1, y) := by
      refine halone j hj y ?_
      rcases hslot with h | h <;> rcases hy with h' | h'
      · exact absurd (h'.trans h.symm) hsame
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
      · exact absurd (h'.trans h.symm) hsame
    simp only [Free, not_forall, not_not] at hmeet
    obtain ⟨n, hn⟩ := hmeet
    rw [← color_iterate hinv n, ← color_iterate hinv' n, hpin _ hn, hpin' _ hn]

/-- The coins at the touched times can be changed at will: the colorings that are `false` on the
strand inject into the colorings of the changed picture. With one of them, `σ₀`, fixed, `σ` goes to
the coloring that is `true` exactly where `σ` and `σ₀` agree. -/
private lemma card_falseSet_le {s : Equiv.Perm T} {a b : T → V} {P : Set (T × V)}
    {c c' : T → Bool} {z : T × V} {m : ℕ} (halone : Alone s a b P c z m)
    (hc : ∀ t, ¬ Touched s a b c z m t → c' t = c t) :
    (falseSet s a b P c z).card ≤ colorings s a b P c' := by
  rcases (falseSet s a b P c z).eq_empty_or_nonempty with hempty | ⟨σ₀, hσ₀⟩
  · simp [hempty]
  obtain ⟨⟨hinv₀, hpin₀⟩, -⟩ := (Finset.mem_filter.mp hσ₀).2
  refine Finset.card_le_card_of_injOn (fun σ w => σ w == σ₀ w) ?_ ?_
  · intro σ hσ
    have hσ : σ ∈ falseSet s a b P c z := hσ
    obtain ⟨⟨hinv, hpin⟩, -⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · rintro ⟨t, y⟩
      by_cases ht : Touched s a b c z m t ∧ (y = a t ∨ y = b t)
      · obtain ⟨y', hy', hstep⟩ := step_slot s a b c c' ht.2
        simp only [hstep, hinv, hinv₀, agree_on_slots halone hσ hσ₀ ht.1 hy',
          agree_on_slots halone hσ hσ₀ ht.1 ht.2, beq_self_eq_true]
      · have hstep : step s a b c' (t, y) = step s a b c (t, y) :=
          step_congr fun hy => hc t fun h => ht ⟨h, hy⟩
        simp only [hstep, hinv, hinv₀]
    · intro w hw
      simp only [hpin w hw, hpin₀ w hw, beq_self_eq_true]
  · intro σ _ τ _ h
    funext w
    have hw : (σ w == σ₀ w) = (τ w == σ₀ w) := congrFun h w
    revert hw
    cases σ w <;> cases τ w <;> cases σ₀ w <;> simp

/-! ### The average over the coins -/

private lemma coinWeight_nonneg {p : T → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (c : T → Bool) :
    0 ≤ coinWeight p c := by
  refine Finset.prod_nonneg fun t _ => ?_
  split_ifs
  · exact (hp t).1
  · linarith [(hp t).2]

private lemma sum_coinWeight (p : T → ℝ) : ∑ c : T → Bool, coinWeight p c = 1 := by
  have h := Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset Bool))
    (fun t x => if x then p t else 1 - p t)
  rw [Fintype.piFinset_univ] at h
  unfold coinWeight
  rw [← h]
  simp

section Exchange
omit [Fintype T] [Fintype V]

/-- Two independent pictures exchange their coins at all times that the strand of the first one
does not touch. -/
private def exchange (s : Equiv.Perm T) (a b : T → V) (z : T × V) (m : ℕ)
    (q : (T → Bool) × (T → Bool)) : (T → Bool) × (T → Bool) :=
  (fun t => if Touched s a b q.1 z m t then q.1 t else q.2 t,
    fun t => if Touched s a b q.1 z m t then q.2 t else q.1 t)

private lemma exchange_fst {s : Equiv.Perm T} {a b : T → V} {z : T × V} {m : ℕ}
    (q : (T → Bool) × (T → Bool)) (t : T) (ht : Touched s a b q.1 z m t) :
    (exchange s a b z m q).1 t = q.1 t := ite_eq_left ht

private lemma exchange_snd {s : Equiv.Perm T} {a b : T → V} {z : T × V} {m : ℕ}
    (q : (T → Bool) × (T → Bool)) (t : T) (ht : ¬ Touched s a b q.1 z m t) :
    (exchange s a b z m q).2 t = q.1 t := ite_eq_right ht

private lemma exchange_involutive (s : Equiv.Perm T) (a b : T → V) (z : T × V) (m : ℕ) :
    Function.Involutive (exchange s a b z m) := by
  intro q
  have h := touched_congr (exchange_fst (s := s) (a := a) (b := b) (z := z) (m := m) q)
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · change (if Touched s a b (exchange s a b z m q).1 z m t then _ else _) = _
    by_cases ht : Touched s a b q.1 z m t
    · rw [ite_eq_left ((h t).mpr ht), exchange_fst q t ht]
    · rw [ite_eq_right (mt (h t).mp ht), exchange_snd q t ht]
  · change (if Touched s a b (exchange s a b z m q).1 z m t then _ else _) = _
    by_cases ht : Touched s a b q.1 z m t
    · rw [ite_eq_left ((h t).mpr ht)]
      exact ite_eq_left ht
    · rw [ite_eq_right (mt (h t).mp ht)]
      exact ite_eq_right ht

end Exchange

omit [Fintype V] in
private lemma exchange_weight (s : Equiv.Perm T) (a b : T → V) (z : T × V) (m : ℕ) (p : T → ℝ)
    (q : (T → Bool) × (T → Bool)) :
    coinWeight p (exchange s a b z m q).1 * coinWeight p (exchange s a b z m q).2 =
      coinWeight p q.1 * coinWeight p q.2 := by
  unfold coinWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : Touched s a b q.1 z m t
  · simp only [exchange, ite_eq_left ht]
  · simp only [exchange, ite_eq_right ht]
    exact mul_comm _ _

/-! ### The theorem -/

/-- **An isolated free strand is dominated by the free walk.** -/
theorem strand_le_walk (s : Equiv.Perm T) (a b : T → V) (hab : ∀ t, a t ≠ b t) (p : T → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (P : Set (T × V)) (z : T × V) (m : ℕ)
    (hm : Set.InjOn (fun j : ℕ => (s ^ j) z.1) (Set.Iio m)) (A : Set (ℕ → V)) :
    (∑ c : T → Bool, coinWeight p c * colorings s a b P c *
        if Free s a b P c z ∧ Alone s a b P c z m ∧ path s a b c z m ∈ A then 1 else 0) ≤
      2 * (∑ c : T → Bool, coinWeight p c * if path s a b c z m ∈ A then 1 else 0) *
        ∑ c : T → Bool, coinWeight p c * colorings s a b P c := by
  set G : (T → Bool) → Prop := fun c =>
    Free s a b P c z ∧ Alone s a b P c z m ∧ path s a b c z m ∈ A with hG
  set N : (T → Bool) → ℝ := fun c => ((falseSet s a b P c z).card : ℝ) with hN
  have hhalf : ∀ c, coinWeight p c * colorings s a b P c * (if G c then (1 : ℝ) else 0) ≤
      2 * (coinWeight p c * (N c * if G c then (1 : ℝ) else 0)) := by
    intro c
    by_cases h : G c
    · have hle : (colorings s a b P c : ℝ) ≤ 2 * N c := by
        simp only [hN]
        exact_mod_cast colorings_le_two_mul h.1
      rw [ite_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left hle (coinWeight_nonneg hp c)]
    · simp [h]
  have hpair : ∀ q : (T → Bool) × (T → Bool),
      coinWeight p q.1 * coinWeight p q.2 * (N q.1 * if G q.1 then (1 : ℝ) else 0) ≤
        coinWeight p (exchange s a b z m q).1 * coinWeight p (exchange s a b z m q).2 *
          ((if path s a b (exchange s a b z m q).1 z m ∈ A then (1 : ℝ) else 0) *
            colorings s a b P (exchange s a b z m q).2) := by
    intro q
    rw [exchange_weight, path_congr (exchange_fst q)]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (coinWeight_nonneg hp _) (coinWeight_nonneg hp _))
    by_cases h : G q.1
    · have hle : N q.1 ≤ colorings s a b P (exchange s a b z m q).2 := by
        simp only [hN]
        exact_mod_cast card_falseSet_le h.2.1 (exchange_snd q)
      rw [ite_eq_left h, ite_eq_left h.2.2, mul_one, one_mul]
      exact hle
    · rw [ite_eq_right h, mul_zero]
      split_ifs <;> positivity
  calc (∑ c : T → Bool, coinWeight p c * colorings s a b P c * if G c then (1 : ℝ) else 0)
      ≤ ∑ c : T → Bool, 2 * (coinWeight p c * (N c * if G c then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun c _ => hhalf c
    _ = 2 * ∑ q : (T → Bool) × (T → Bool),
          coinWeight p q.1 * coinWeight p q.2 * (N q.1 * if G q.1 then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        change _ = ∑ d : T → Bool,
          coinWeight p c * coinWeight p d * (N c * if G c then (1 : ℝ) else 0)
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_coinWeight, mul_one]
    _ ≤ 2 * ∑ q : (T → Bool) × (T → Bool),
          coinWeight p (exchange s a b z m q).1 * coinWeight p (exchange s a b z m q).2 *
            ((if path s a b (exchange s a b z m q).1 z m ∈ A then (1 : ℝ) else 0) *
              colorings s a b P (exchange s a b z m q).2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hpair q) zero_le_two
    _ = 2 * ∑ q : (T → Bool) × (T → Bool), coinWeight p q.1 * coinWeight p q.2 *
          ((if path s a b q.1 z m ∈ A then (1 : ℝ) else 0) * colorings s a b P q.2) := by
        congr 1
        exact Equiv.sum_comp (exchange_involutive s a b z m).toPerm
          fun q : (T → Bool) × (T → Bool) => coinWeight p q.1 * coinWeight p q.2 *
            ((if path s a b q.1 z m ∈ A then (1 : ℝ) else 0) * colorings s a b P q.2)
    _ = 2 * (∑ c : T → Bool, coinWeight p c * if path s a b c z m ∈ A then 1 else 0) *
          ∑ c : T → Bool, coinWeight p c * colorings s a b P c := by
        rw [mul_assoc, Finset.sum_mul_sum, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        dsimp only
        ring

end HeisenbergDyson.Strand
