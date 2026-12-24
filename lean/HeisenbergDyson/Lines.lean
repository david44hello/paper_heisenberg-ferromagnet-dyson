-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Env

@[expose] public section

/-!
# The lines of the holes

The line of a hole follows the layers that also touch an exposed strand, there the motion is prescribed,
and stays where it is in the free layers. The hole walk follows a line with a probability that is not
small, and it changes from one line to another one where both lines meet in a free layer.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson.Env

variable {V : Type} [Fintype V] (E : Env V)

/-- The line of the hole `i` before the layer `l`. -/
def line (i : V) : ℕ → V
  | 0 => i
  | l + 1 => if E.Mixed l then E.move l (line i l) else line i l

/-- The lines of `i` and `j` meet in the layer `l`, which joins two holes. -/
def Contact (i j : V) (l : ℕ) : Prop :=
  (E.a l = E.line i l ∧ E.b l = E.line j l ∨ E.a l = E.line j l ∧ E.b l = E.line i l) ∧
    i ∈ E.H 0 ∧ j ∈ E.H 0

/-- The rates of the free layers that touch the line of `i` before the layer `n`. -/
def lineRate (i : V) (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range n, if ¬ E.Mixed l ∧ (E.line i l = E.a l ∨ E.line i l = E.b l) then E.p l else 0

omit [Fintype V] in
private lemma mem_H_succ_of_not_mixed {l : ℕ} (h : ¬ E.Mixed l) (x : V) :
    x ∈ E.H (l + 1) ↔ x ∈ E.H l := by
  have hm : E.a l ∈ E.H l ↔ E.b l ∈ E.H l := by
    unfold Mixed at h
    exact not_not.mp h
  rw [E.mem_next]
  unfold move
  split_ifs
  · by_cases ha : x = E.a l
    · subst ha
      rw [Equiv.swap_apply_left]
      exact hm.symm
    · by_cases hb : x = E.b l
      · subst hb
        rw [Equiv.swap_apply_right]
        exact hm
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  · rfl

omit [Fintype V] in
private lemma move_eq_self_of_not_mixed_revealed {l : ℕ} (hm : ¬ E.Mixed l)
    (hr : E.a l ∉ E.H l ∨ E.b l ∉ E.H l) {x : V} (hx : x ∈ E.H l) :
    E.move l x = x := by
  have hiff : E.a l ∈ E.H l ↔ E.b l ∈ E.H l := by
    unfold Mixed at hm
    exact not_not.mp hm
  have ha : E.a l ∉ E.H l := hr.elim id (fun hb ha' => hb (hiff.mp ha'))
  have hb : E.b l ∉ E.H l := hr.elim (fun ha' hb' => ha' (hiff.mpr hb')) id
  have hxa : x ≠ E.a l := fun h => ha (h ▸ hx)
  have hxb : x ≠ E.b l := fun h => hb (h ▸ hx)
  unfold move
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne hxa hxb
  · rfl

private lemma ite_congr_iff {α : Type*} {p q : Prop} {d₁ : Decidable p} {d₂ : Decidable q}
    {a b : α} (h : p ↔ q) :
    @ite α p d₁ a b = @ite α q d₂ a b := by
  cases d₁ with
  | isTrue hp =>
    cases d₂ with
    | isTrue _ => rfl
    | isFalse hq => exact absurd (h.mp hp) hq
  | isFalse hp =>
    cases d₂ with
    | isTrue hq => exact absurd (h.mpr hq) hp
    | isFalse _ => rfl

private lemma add_mul_ite_congr {a b c d : ℝ} {p₁ q₁ p₂ q₂ : Prop}
    {d₁ : Decidable p₁} {d₂ : Decidable q₁} {d₃ : Decidable p₂} {d₄ : Decidable q₂}
    (h₁ : p₁ ↔ q₁) (h₂ : p₂ ↔ q₂) :
    a * (@ite ℝ p₁ d₁ c d) + b * (@ite ℝ p₂ d₃ c d) =
    a * (@ite ℝ q₁ d₂ c d) + b * (@ite ℝ q₂ d₄ c d) := by
  rw [ite_congr_iff (a := c) (b := d) (d₁ := d₁) (d₂ := d₂) h₁,
    ite_congr_iff (a := c) (b := d) (d₁ := d₃) (d₂ := d₄) h₂]

private lemma K_apply_revealed {l : ℕ} (hr : E.a l ∉ E.H l ∨ E.b l ∉ E.H l) (y x : V) :
    E.K l y x = if x ∈ E.H l ∩ E.I ∧ y ∈ E.H (l + 1) ∩ E.I ∧ y = E.move l x then 1 else 0 := by
  simp only [K, residualBetween, if_pos hr, killedBetween]
  refine ite_congr_iff ?_
  unfold move
  cases E.coin l <;> simp

private lemma K_apply_free {l : ℕ} (hf : E.a l ∈ E.H l ∧ E.b l ∈ E.H l) (y x : V) :
    E.K l y x =
      (1 - E.p l) * (if x ∈ E.H l ∩ E.I ∧ y ∈ E.H (l + 1) ∩ E.I ∧ y = x then 1 else 0) +
      E.p l * (if x ∈ E.H l ∩ E.I ∧ y ∈ E.H (l + 1) ∩ E.I ∧ y = Equiv.swap (E.a l) (E.b l) x then 1 else 0) := by
  have hr : ¬ (E.a l ∉ E.H l ∨ E.b l ∉ E.H l) := fun h => h.elim (· hf.1) (· hf.2)
  simp only [K, residualBetween, if_neg hr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    killedBetween]
  refine add_mul_ite_congr ?_ ?_
  · rw [Equiv.Perm.one_apply]
  · rfl

private lemma K_eq_zero_of_not_mem {l : ℕ} {y x : V} (hx : x ∉ E.H l ∩ E.I) :
    E.K l y x = 0 := by
  by_cases hr : E.a l ∉ E.H l ∨ E.b l ∉ E.H l
  · rw [E.K_apply_revealed hr]
    simp [hx]
  · have hf : E.a l ∈ E.H l ∧ E.b l ∈ E.H l :=
      ⟨not_not.mp (not_or.mp hr).1, not_not.mp (not_or.mp hr).2⟩
    rw [E.K_apply_free hf]
    simp [hx]

/-- A line runs through holes. -/
theorem line_mem {i : V} (hi : i ∈ E.H 0) (l : ℕ) : E.line i l ∈ E.H l := by
  induction l with
  | zero => exact hi
  | succ l ih =>
    by_cases hm : E.Mixed l
    · simp only [line, if_pos hm]
      rw [E.mem_next, E.move_move]
      exact ih
    · simp only [line, if_neg hm]
      exact (E.mem_H_succ_of_not_mixed hm _).mpr ih

/-- Different holes have different lines. -/
theorem line_injective (l : ℕ) : Function.Injective fun i => E.line i l := by
  induction l with
  | zero =>
    intro i j h
    exact h
  | succ l ih =>
    intro i j h
    by_cases hm : E.Mixed l
    · simp only [line, if_pos hm] at h
      exact ih ((E.move l).injective h)
    · simp only [line, if_neg hm] at h
      exact ih h

/-- Every hole lies on a line. -/
theorem exists_line {l : ℕ} {x : V} (hx : x ∈ E.H l) : ∃ i ∈ E.H 0, E.line i l = x := by
  induction l generalizing x with
  | zero => exact ⟨x, hx, rfl⟩
  | succ l ih =>
    by_cases hm : E.Mixed l
    · obtain ⟨i, hi, hli⟩ := ih ((E.mem_next l x).mp hx)
      refine ⟨i, hi, ?_⟩
      simp only [line, if_pos hm, hli, E.move_move]
    · obtain ⟨i, hi, hli⟩ := ih ((E.mem_H_succ_of_not_mixed hm x).mp hx)
      refine ⟨i, hi, ?_⟩
      simp only [line, if_neg hm, hli]

private lemma contact_slots_mem {i j : V} {l : ℕ} (h : E.Contact i j l) :
    E.a l ∈ E.H l ∧ E.b l ∈ E.H l := by
  rcases h with ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hi, hj⟩
  · exact ⟨by rw [ha]; exact E.line_mem hi l, by rw [hb]; exact E.line_mem hj l⟩
  · exact ⟨by rw [ha]; exact E.line_mem hj l, by rw [hb]; exact E.line_mem hi l⟩

/-- A contact joins two holes. -/
theorem Contact.not_mixed {i j : V} {l : ℕ} (h : E.Contact i j l) : ¬ E.Mixed l := by
  have ⟨ha, hb⟩ := E.contact_slots_mem h
  intro hm
  exact hm ⟨fun _ => hb, fun _ => ha⟩

private def lineStep (i : V) (l : ℕ) : ℝ :=
  if ¬ E.Mixed l ∧ (E.line i l = E.a l ∨ E.line i l = E.b l) then E.p l else 0

private lemma lineRate_succ (i : V) (n : ℕ) :
    E.lineRate i (n + 1) = E.lineRate i n + E.lineStep i n := by
  unfold lineRate lineStep
  exact Finset.sum_range_succ _ n

private lemma lineStep_nonneg (i : V) (l : ℕ) : 0 ≤ E.lineStep i l := by
  unfold lineStep
  split_ifs
  · exact (E.unit l).1
  · exact le_rfl

private lemma lineStep_le_p (i : V) (l : ℕ) : E.lineStep i l ≤ E.p l := by
  unfold lineStep
  split_ifs
  · exact le_rfl
  · exact (E.unit l).1

private lemma lineRate_nonneg (i : V) (n : ℕ) : 0 ≤ E.lineRate i n :=
  Finset.sum_nonneg fun l _ => E.lineStep_nonneg i l

private lemma exp_neg_two_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-(2 * t)) ≤ 1 - t := by
  have h1 : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp (2 * t)
  have h2 : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    calc (1 : ℝ) ≤ (1 - t) * (2 * t + 1) := by nlinarith
      _ ≤ (1 - t) * Real.exp (2 * t) := mul_le_mul_of_nonneg_left h1 (by linarith)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (2 * t))
  rw [← Real.exp_add]
  simpa using h2

private lemma K_line_step {i : V} {l : ℕ} (hi : i ∈ E.H 0)
    (hI : E.line i l ∈ E.I) (hI' : E.line i (l + 1) ∈ E.I) :
    1 - E.lineStep i l ≤ E.K l (E.line i (l + 1)) (E.line i l) := by
  have hxH : E.line i l ∈ E.H l := E.line_mem hi l
  have hxH' : E.line i (l + 1) ∈ E.H (l + 1) := E.line_mem hi (l + 1)
  have hx : E.line i l ∈ E.H l ∩ E.I := ⟨hxH, hI⟩
  have hx' : E.line i (l + 1) ∈ E.H (l + 1) ∩ E.I := ⟨hxH', hI'⟩
  by_cases hm : E.Mixed l
  · have hr : E.a l ∉ E.H l ∨ E.b l ∉ E.H l := by
      by_contra h
      have hf : E.a l ∈ E.H l ∧ E.b l ∈ E.H l :=
        ⟨not_not.mp (not_or.mp h).1, not_not.mp (not_or.mp h).2⟩
      exact hm ⟨fun _ => hf.2, fun _ => hf.1⟩
    have hstep : E.lineStep i l = 0 := by simp [lineStep, hm]
    have hnext : E.line i (l + 1) = E.move l (E.line i l) := by simp only [line, if_pos hm]
    rw [E.K_apply_revealed hr, hstep, if_pos ⟨hx, hx', hnext⟩]
    linarith
  · have hnext : E.line i (l + 1) = E.line i l := by simp only [line, if_neg hm]
    by_cases hr : E.a l ∉ E.H l ∨ E.b l ∉ E.H l
    · have hmv : E.move l (E.line i l) = E.line i l :=
        E.move_eq_self_of_not_mixed_revealed hm hr hxH
      rw [E.K_apply_revealed hr, if_pos ⟨hx, hx', hnext.trans hmv.symm⟩]
      linarith [E.lineStep_nonneg i l]
    · have hf : E.a l ∈ E.H l ∧ E.b l ∈ E.H l :=
        ⟨not_not.mp (not_or.mp hr).1, not_not.mp (not_or.mp hr).2⟩
      rw [E.K_apply_free hf, if_pos ⟨hx, hx', hnext⟩, mul_one]
      by_cases ht : E.line i l = E.a l ∨ E.line i l = E.b l
      · have hstep : E.lineStep i l = E.p l := by simp [lineStep, hm, ht]
        rw [hstep]
        have h2 : 0 ≤ E.p l * (if E.line i l ∈ E.H l ∩ E.I ∧ E.line i (l + 1) ∈ E.H (l + 1) ∩ E.I ∧
            E.line i (l + 1) = Equiv.swap (E.a l) (E.b l) (E.line i l) then (1 : ℝ) else 0) :=
          mul_nonneg (E.unit l).1 (by split_ifs <;> norm_num)
        linarith
      · have hstep : E.lineStep i l = 0 := by simp [lineStep, hm, ht]
        have hna : E.line i l ≠ E.a l := fun h => ht (Or.inl h)
        have hnb : E.line i l ≠ E.b l := fun h => ht (Or.inr h)
        have hsw : Equiv.swap (E.a l) (E.b l) (E.line i l) = E.line i l :=
          Equiv.swap_apply_of_ne_of_ne hna hnb
        rw [hstep, if_pos ⟨hx, hx', hnext.trans hsw.symm⟩, mul_one]
        linarith

/-- **The walk follows its line.** -/
theorem line_lower {n : ℕ} {i : V} (hi : i ∈ E.H 0) (hI : ∀ l ≤ n, E.line i l ∈ E.I)
    (hp : ∀ l < n, E.p l ≤ 1 / 2) :
    Real.exp (-(2 * E.lineRate i n)) ≤ E.T 0 n (E.line i n) i := by
  induction n with
  | zero =>
    simp [lineRate, T_zero, line, Matrix.one_apply_eq]
  | succ n ih =>
    have ihn : Real.exp (-(2 * E.lineRate i n)) ≤ E.T 0 n (E.line i n) i :=
      ih (fun l hl => hI l (Nat.le_succ_of_le hl)) (fun l hl => hp l (Nat.lt_succ_of_lt hl))
    have hK : 1 - E.lineStep i n ≤ E.K n (E.line i (n + 1)) (E.line i n) :=
      E.K_line_step hi (hI n (Nat.le_succ n)) (hI (n + 1) le_rfl)
    have hexp : Real.exp (-(2 * E.lineStep i n)) ≤ 1 - E.lineStep i n :=
      exp_neg_two_mul_le (E.lineStep_nonneg i n)
        ((E.lineStep_le_p i n).trans (hp n (Nat.lt_succ_self n)))
    rw [E.T_succ, Nat.zero_add, Matrix.mul_apply]
    have hterm_nonneg : ∀ y : V, 0 ≤ E.K n (E.line i (n + 1)) y * E.T 0 n y i :=
      fun y => mul_nonneg ((E.K_sub n).nonneg _ _) ((E.T_sub 0 n).nonneg _ _)
    calc Real.exp (-(2 * E.lineRate i (n + 1)))
        = Real.exp (-(2 * E.lineStep i n)) * Real.exp (-(2 * E.lineRate i n)) := by
            rw [E.lineRate_succ i n, ← Real.exp_add]
            congr 1
            ring
      _ ≤ E.K n (E.line i (n + 1)) (E.line i n) * E.T 0 n (E.line i n) i :=
            mul_le_mul (hexp.trans hK) ihn (Real.exp_pos _).le ((E.K_sub n).nonneg _ _)
      _ ≤ ∑ y, E.K n (E.line i (n + 1)) y * E.T 0 n y i :=
            Finset.single_le_sum (fun y _ => hterm_nonneg y) (Finset.mem_univ (E.line i n))

private lemma lineStep_of_contact {i j : V} {l : ℕ} (hcon : E.Contact i j l) :
    E.lineStep i l = E.p l ∧ E.lineStep j l = E.p l := by
  have hnm : ¬ E.Mixed l := Contact.not_mixed E hcon
  rcases hcon.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hi : ¬ E.Mixed l ∧ (E.line i l = E.a l ∨ E.line i l = E.b l) := ⟨hnm, Or.inl ha.symm⟩
    have hj : ¬ E.Mixed l ∧ (E.line j l = E.a l ∨ E.line j l = E.b l) := ⟨hnm, Or.inr hb.symm⟩
    exact ⟨by simp only [lineStep, if_pos hi], by simp only [lineStep, if_pos hj]⟩
  · have hi : ¬ E.Mixed l ∧ (E.line i l = E.a l ∨ E.line i l = E.b l) := ⟨hnm, Or.inr hb.symm⟩
    have hj : ¬ E.Mixed l ∧ (E.line j l = E.a l ∨ E.line j l = E.b l) := ⟨hnm, Or.inl ha.symm⟩
    exact ⟨by simp only [lineStep, if_pos hi], by simp only [lineStep, if_pos hj]⟩

private lemma K_contact_swap {i j : V} {l : ℕ} (hij : i ≠ j) (hcon : E.Contact i j l)
    (hiI : E.line i l ∈ E.I) (hjI' : E.line j (l + 1) ∈ E.I) :
    E.K l (E.line j (l + 1)) (E.line i l) = E.p l := by
  have hnm : ¬ E.Mixed l := Contact.not_mixed E hcon
  have hf : E.a l ∈ E.H l ∧ E.b l ∈ E.H l := E.contact_slots_mem hcon
  have hjl : E.line j (l + 1) = E.line j l := by simp only [line, if_neg hnm]
  have hne : E.line j (l + 1) ≠ E.line i l := by
    rw [hjl]
    exact fun h => hij (E.line_injective l h).symm
  have hswap : Equiv.swap (E.a l) (E.b l) (E.line i l) = E.line j l := by
    rcases hcon.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, Equiv.swap_apply_left]
    · rw [ha, hb, Equiv.swap_apply_right]
  have hxi : E.line i l ∈ E.H l ∩ E.I := ⟨E.line_mem hcon.2.1 l, hiI⟩
  have hxj' : E.line j (l + 1) ∈ E.H (l + 1) ∩ E.I := ⟨E.line_mem hcon.2.2 (l + 1), hjI'⟩
  rw [E.K_apply_free hf, if_neg (fun h => hne h.2.2), if_pos ⟨hxi, hxj', hjl.trans hswap.symm⟩]
  ring

private lemma contact_lower_aux {n : ℕ} {i j : V} (hij : i ≠ j) (hi : i ∈ E.H 0) (hj : j ∈ E.H 0)
    (hI : ∀ l ≤ n, E.line i l ∈ E.I ∧ E.line j l ∈ E.I) (hp : ∀ l < n, E.p l ≤ 1 / 2)
    (J : Finset ℕ) (hJ : ∀ l ∈ J, l < n → E.Contact i j l) :
    Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) *
        (∑ l ∈ Finset.range n, if l ∈ J then E.p l else 0) ≤
      E.T 0 n (E.line j n) i := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact (E.T_sub 0 0).nonneg _ _
  | succ n ih =>
    have ihn : Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) *
        (∑ l ∈ Finset.range n, if l ∈ J then E.p l else 0) ≤
      E.T 0 n (E.line j n) i :=
      ih (fun l hl => hI l (Nat.le_succ_of_le hl)) (fun l hl => hp l (Nat.lt_succ_of_lt hl))
        (fun l hl hlt => hJ l hl (Nat.lt_succ_of_lt hlt))
    rw [E.T_succ, Nat.zero_add, Matrix.mul_apply, Finset.sum_range_succ]
    set s : ℝ := ∑ l ∈ Finset.range n, if l ∈ J then E.p l else 0
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact (E.unit l).1
      · exact le_rfl
    have hterm_nonneg : ∀ y : V, 0 ≤ E.K n (E.line j (n + 1)) y * E.T 0 n y i :=
      fun y => mul_nonneg ((E.K_sub n).nonneg _ _) ((E.T_sub 0 n).nonneg _ _)
    by_cases hnJ : n ∈ J
    · rw [if_pos hnJ]
      have hcon : E.Contact i j n := hJ n hnJ (Nat.lt_succ_self n)
      have ⟨hstep_i, hstep_j⟩ := E.lineStep_of_contact hcon
      have hne : E.line j n ≠ E.line i n := fun h => hij (E.line_injective n h).symm
      have hKjj : 1 - E.p n ≤ E.K n (E.line j (n + 1)) (E.line j n) := by
        rw [← hstep_j]
        exact E.K_line_step hj (hI n (Nat.le_succ n)).2 (hI (n + 1) le_rfl).2
      have hKji : E.K n (E.line j (n + 1)) (E.line i n) = E.p n :=
        E.K_contact_swap hij hcon (hI n (Nat.le_succ n)).1 (hI (n + 1) le_rfl).2
      have htwo : E.K n (E.line j (n + 1)) (E.line j n) * E.T 0 n (E.line j n) i +
          E.K n (E.line j (n + 1)) (E.line i n) * E.T 0 n (E.line i n) i ≤
          ∑ y, E.K n (E.line j (n + 1)) y * E.T 0 n y i := by
        calc _ = ∑ y ∈ ({E.line j n, E.line i n} : Finset V),
                  E.K n (E.line j (n + 1)) y * E.T 0 n y i := (Finset.sum_pair hne).symm
          _ ≤ ∑ y, E.K n (E.line j (n + 1)) y * E.T 0 n y i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun y _ _ => hterm_nonneg y)
      have hX : Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) ≤ E.T 0 n (E.line i n) i :=
        (Real.exp_le_exp.mpr (by linarith [E.lineRate_nonneg j n])).trans
          (E.line_lower hi (fun l hl => (hI l (Nat.le_succ_of_le hl)).1)
            (fun l hl => hp l (Nat.lt_succ_of_lt hl)))
      have hp0 : 0 ≤ E.p n := (E.unit n).1
      have hp1 : E.p n ≤ 1 / 2 := hp n (Nat.lt_succ_self n)
      have hexp4 : Real.exp (-(4 * E.p n)) ≤ 1 - E.p n :=
        (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_two_mul_le hp0 hp1)
      have hA : 2 * E.lineRate i (n + 1) + 2 * E.lineRate j (n + 1) =
          (2 * E.lineRate i n + 2 * E.lineRate j n) + 4 * E.p n := by
        rw [E.lineRate_succ i n, E.lineRate_succ j n, hstep_i, hstep_j]
        ring
      calc Real.exp (-(2 * E.lineRate i (n + 1) + 2 * E.lineRate j (n + 1))) * (s + E.p n)
          = Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) *
              (Real.exp (-(4 * E.p n)) * (s + E.p n)) := by
              rw [hA, neg_add, Real.exp_add, mul_assoc]
        _ ≤ Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) *
              ((1 - E.p n) * (s + E.p n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp4 (by linarith))
                (Real.exp_pos _).le
        _ ≤ Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) *
              ((1 - E.p n) * s + E.p n) :=
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (E.p n)]) (Real.exp_pos _).le
        _ = (1 - E.p n) * (Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) * s) +
              E.p n * Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) := by ring
        _ ≤ E.K n (E.line j (n + 1)) (E.line j n) * E.T 0 n (E.line j n) i +
              E.K n (E.line j (n + 1)) (E.line i n) * E.T 0 n (E.line i n) i := by
              apply add_le_add
              · exact mul_le_mul hKjj ihn (mul_nonneg (Real.exp_pos _).le hs0)
                  ((E.K_sub n).nonneg _ _)
              · rw [hKji]
                exact mul_le_mul_of_nonneg_left hX hp0
        _ ≤ ∑ y, E.K n (E.line j (n + 1)) y * E.T 0 n y i := htwo
    · rw [if_neg hnJ, add_zero]
      have hK : 1 - E.lineStep j n ≤ E.K n (E.line j (n + 1)) (E.line j n) :=
        E.K_line_step hj (hI n (Nat.le_succ n)).2 (hI (n + 1) le_rfl).2
      have hexp : Real.exp (-(2 * E.lineStep j n)) ≤ 1 - E.lineStep j n :=
        exp_neg_two_mul_le (E.lineStep_nonneg j n)
          ((E.lineStep_le_p j n).trans (hp n (Nat.lt_succ_self n)))
      calc Real.exp (-(2 * E.lineRate i (n + 1) + 2 * E.lineRate j (n + 1))) * s
          ≤ Real.exp (-(2 * E.lineStep j n)) *
              (Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) * s) := by
              rw [← mul_assoc, ← Real.exp_add]
              apply mul_le_mul_of_nonneg_right _ hs0
              apply Real.exp_le_exp.mpr
              rw [E.lineRate_succ i n, E.lineRate_succ j n]
              linarith [E.lineStep_nonneg i n]
        _ ≤ E.K n (E.line j (n + 1)) (E.line j n) * E.T 0 n (E.line j n) i :=
              mul_le_mul (hexp.trans hK) ihn (mul_nonneg (Real.exp_pos _).le hs0)
                ((E.K_sub n).nonneg _ _)
        _ ≤ ∑ y, E.K n (E.line j (n + 1)) y * E.T 0 n y i :=
              Finset.single_le_sum (fun y _ => hterm_nonneg y) (Finset.mem_univ (E.line j n))

/-- **The walk changes the line at a contact.** -/
theorem contact_lower {n : ℕ} {i j : V} (hij : i ≠ j) (hi : i ∈ E.H 0) (hj : j ∈ E.H 0)
    (hI : ∀ l ≤ n, E.line i l ∈ E.I ∧ E.line j l ∈ E.I) (hp : ∀ l < n, E.p l ≤ 1 / 2)
    (J : Finset ℕ) (hJ : ∀ l ∈ J, l < n ∧ E.Contact i j l) :
    Real.exp (-(2 * E.lineRate i n + 2 * E.lineRate j n)) * ∑ l ∈ J, E.p l ≤
      E.T 0 n (E.line j n) i := by
  have hflt : (Finset.range n).filter (· ∈ J) = J := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨(hJ l h).1, h⟩⟩
  have hsum : ∑ l ∈ Finset.range n, (if l ∈ J then E.p l else 0) = ∑ l ∈ J, E.p l := by
    rw [← Finset.sum_filter, hflt]
  rw [← hsum]
  exact E.contact_lower_aux hij hi hj hI hp J (fun l hl _ => (hJ l hl).2)

/-- **A set of holes that is closed under contacts** in layers of positive rate is not left: the walk is on a line of the set. -/
theorem line_closed {n : ℕ} (S : Set V) (hS : ∀ i ∈ S, i ∈ E.H 0)
    (hc : ∀ i ∈ S, ∀ j ∈ E.H 0, i ≠ j → ∀ l < n, E.Contact i j l → E.p l ≠ 0 → j ∈ S) {i x : V} (hi : i ∈ S)
    (hx : E.T 0 n x i ≠ 0) : ∃ j ∈ S, x = E.line j n := by
  induction n generalizing x with
  | zero =>
    rw [E.T_zero, Matrix.one_apply] at hx
    split_ifs at hx with hxi
    · exact ⟨i, hi, hxi⟩
    · exact (hx rfl).elim
  | succ n ih =>
    rw [E.T_succ, Nat.zero_add, Matrix.mul_apply] at hx
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hK : E.K n x y ≠ 0 := left_ne_zero_of_mul hy
    have hT : E.T 0 n y i ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨j, hjS, hyj⟩ :=
      ih (fun a ha b hb hab l hl => hc a ha b hb hab l (Nat.lt_succ_of_lt hl)) hT
    have hyHI : y ∈ E.H n ∩ E.I := by
      by_contra h
      exact hK (E.K_eq_zero_of_not_mem h)
    by_cases hr : E.a n ∉ E.H n ∨ E.b n ∉ E.H n
    · rw [E.K_apply_revealed hr] at hK
      have hcond : y ∈ E.H n ∩ E.I ∧ x ∈ E.H (n + 1) ∩ E.I ∧ x = E.move n y := by
        by_contra h
        rw [if_neg h] at hK
        exact hK rfl
      refine ⟨j, hjS, ?_⟩
      by_cases hm : E.Mixed n
      · simp only [line, if_pos hm, ← hyj, hcond.2.2]
      · simp only [line, if_neg hm, ← hyj, hcond.2.2,
          E.move_eq_self_of_not_mixed_revealed hm hr hyHI.1]
    · have hf : E.a n ∈ E.H n ∧ E.b n ∈ E.H n :=
        ⟨not_not.mp (not_or.mp hr).1, not_not.mp (not_or.mp hr).2⟩
      have hnm : ¬ E.Mixed n := fun hm => hm ⟨fun _ => hf.2, fun _ => hf.1⟩
      by_cases hxy : x = y
      · refine ⟨j, hjS, ?_⟩
        simp only [line, if_neg hnm, ← hyj, hxy]
      · rw [E.K_apply_free hf] at hK
        have h1 : ¬ (y ∈ E.H n ∩ E.I ∧ x ∈ E.H (n + 1) ∩ E.I ∧ x = y) := fun h => hxy h.2.2
        rw [if_neg h1, mul_zero, zero_add] at hK
        have hp0 : E.p n ≠ 0 := left_ne_zero_of_mul hK
        have hcond : y ∈ E.H n ∩ E.I ∧ x ∈ E.H (n + 1) ∩ E.I ∧
            x = Equiv.swap (E.a n) (E.b n) y := by
          by_contra h
          rw [if_neg h, mul_zero] at hK
          exact hK rfl
        have hxH : x ∈ E.H n := (E.mem_H_succ_of_not_mixed hnm x).mp hcond.2.1.1
        obtain ⟨j', hj'H0, hxj'⟩ := E.exists_line hxH
        have hjj' : j ≠ j' := fun h => hxy (by rw [hyj, ← hxj', h])
        have hyab : y = E.a n ∨ y = E.b n := by
          by_contra h
          have hna : y ≠ E.a n := fun h' => h (Or.inl h')
          have hnb : y ≠ E.b n := fun h' => h (Or.inr h')
          exact hxy (hcond.2.2.trans (Equiv.swap_apply_of_ne_of_ne hna hnb))
        have hcon : E.Contact j j' n := by
          refine ⟨?_, hS j hjS, hj'H0⟩
          rcases hyab with hya | hyb
          · left
            refine ⟨hya.symm.trans hyj, ?_⟩
            have hxb : x = E.b n := by rw [hcond.2.2, hya, Equiv.swap_apply_left]
            exact hxb.symm.trans hxj'.symm
          · right
            refine ⟨?_, hyb.symm.trans hyj⟩
            have hxa : x = E.a n := by rw [hcond.2.2, hyb, Equiv.swap_apply_right]
            exact hxa.symm.trans hxj'.symm
        have hj'S : j' ∈ S := hc j hjS j' hj'H0 hjj' n (Nat.lt_succ_self n) hcon hp0
        refine ⟨j', hj'S, ?_⟩
        simp only [line, if_neg hnm, hxj']

end HeisenbergDyson.Env
