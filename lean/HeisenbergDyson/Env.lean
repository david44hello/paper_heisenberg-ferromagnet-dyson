-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LayerSource
public import OAI.MathematicalPhysics.Heisenberg.RoundEnergy

@[expose] public section

/-!
# The hole walk in a fixed picture

One picture with exposed strands is a sequence of layers. The layer `l` joins the slots `a l`, `b l`.
Between two holes it exchanges them with the probability `p l`; if one of the slots lies on an exposed
strand, it exchanges them exactly if `coin l`. `H l` are the holes before the layer `l`, and the walk
is killed outside `I`.

A free profile `φ`, carried by the free layers up to a defect, is compared with the true evolution.
The difference is the sum of the sources of the exposed strands and of the defects, each carried to
the end by the true evolution. The total source of a strand telescopes along the strand.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

/-- A sequence of layers with exposed strands. -/
structure Env (V : Type) where
  a : ℕ → V
  b : ℕ → V
  coin : ℕ → Bool
  p : ℕ → ℝ
  H : ℕ → Set V
  I : Set V
  ne : ∀ l, a l ≠ b l
  unit : ∀ l, 0 ≤ p l ∧ p l ≤ 1
  next : ∀ l x, x ∈ H (l + 1) ↔ (if coin l then Equiv.swap (a l) (b l) else 1 : Equiv.Perm V) x ∈ H l

namespace Env

variable {V : Type} [Fintype V] (E : Env V)

/-- What the layer `l` does to the exposed strands. -/
def move (l : ℕ) : Equiv.Perm V := if E.coin l then Equiv.swap (E.a l) (E.b l) else 1

/-- The transition matrix of the layer `l`. -/
def K (l : ℕ) : Matrix V V ℝ :=
  residualBetween (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) (E.a l ∉ E.H l ∨ E.b l ∉ E.H l) (E.coin l)
    (E.a l) (E.b l) (E.p l)

/-- The transition matrix of the `n` layers that follow the cut `j`. -/
def T (j n : ℕ) : Matrix V V ℝ := prefixMatrix (fun i => E.K (j + i)) n

lemma K_sub (l : ℕ) : DoublySubstochastic (E.K l) :=
  residualBetween_substochastic _ _ _ _ _ _ _ (E.unit l).1 (E.unit l).2

lemma T_sub (j n : ℕ) : DoublySubstochastic (E.T j n) :=
  prefix_substochastic _ _ fun _ _ => E.K_sub _

lemma T_zero (j : ℕ) : E.T j 0 = 1 := rfl

lemma T_succ (j n : ℕ) : E.T j (n + 1) = E.K (j + n) * E.T j n := rfl

lemma T_add (j m n : ℕ) : E.T j (m + n) = E.T (j + m) n * E.T j m := by
  unfold T
  rw [prefix_add]
  simp only [add_assoc]

omit [Fintype V] in
lemma move_move (l : ℕ) (x : V) : E.move l (E.move l x) = x := by
  unfold move
  cases E.coin l
  · rfl
  · exact Equiv.swap_apply_self _ _ _

omit [Fintype V] in
lemma mem_next (l : ℕ) (x : V) : x ∈ E.H (l + 1) ↔ E.move l x ∈ E.H l := E.next l x

/-! ### One layer -/

/-- The layer `l` joins a hole and an exposed strand. -/
def Mixed (l : ℕ) : Prop := ¬ (E.a l ∈ E.H l ↔ E.b l ∈ E.H l)

/-- The source of the layer `l` at the slot `x`. -/
def source (φ : ℕ → V → ℝ) (l : ℕ) (x : V) : ℝ :=
  if x ∈ E.H (l + 1) ∩ E.I ∧ E.Mixed l then
    (E.p l - Source.coin (E.coin l)) * (φ l x - φ l (Equiv.swap (E.a l) (E.b l) x)) else 0

/-- The defect of the profile in the layer `l`. -/
def defect (φ : ℕ → V → ℝ) (l : ℕ) (x : V) : ℝ :=
  Source.freeLayer (E.p l) (E.a l) (E.b l) (φ l) x - φ (l + 1) x

/-- A function on the slots, restricted to the holes before the layer `l`. -/
def cut (l : ℕ) (f : V → ℝ) (x : V) : ℝ := if x ∈ E.H l ∩ E.I then f x else 0

/-- **One layer.** The true layer carries the profile to the next profile, up to the source and the
defect. -/
theorem layer_step (φ : ℕ → V → ℝ) (l : ℕ) (hφ : ∀ x, x ∉ E.I → φ l x = 0) :
    E.K l *ᵥ E.cut l (φ l) = E.cut (l + 1) (φ (l + 1)) + E.source φ l +
      E.cut (l + 1) (E.defect φ l) := by
  funext x
  set H := E.H l with hH
  set H' := E.H (l + 1) with hH'
  have hnext := E.mem_next l
  rw [← hH, ← hH'] at hnext
  have hkill (σ : Equiv.Perm V) (hσ : ∀ y ∈ H', σ.symm y ∈ H) :
      ∑ j, killedBetween (H ∩ E.I) (H' ∩ E.I) σ x j * (if j ∈ H ∩ E.I then φ l j else 0) =
        if x ∈ H' ∩ E.I then φ l (σ.symm x) else 0 := by
    rw [Source.killed_apply]
    by_cases hx : x ∈ H' ∩ E.I
    · have h1 := hσ x hx.1
      rw [if_pos hx]
      by_cases h2 : σ.symm x ∈ H ∩ E.I
      · rw [if_pos ⟨hx, h2⟩, if_pos h2]
      · rw [if_neg fun h => h2 h.2]
        exact (hφ _ fun hI => h2 ⟨h1, hI⟩).symm
    · rw [if_neg fun h => hx h.1, if_neg hx]
  have hswap (y : V) (h1 : E.a l ∈ H) (h2 : E.b l ∈ H) (hy : y ∈ H) :
      Equiv.swap (E.a l) (E.b l) y ∈ H := by
    by_cases hya : y = E.a l
    · rw [hya, Equiv.swap_apply_left]; exact h2
    · by_cases hyb : y = E.b l
      · rw [hyb, Equiv.swap_apply_right]; exact h1
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hy
  have hcut : E.cut (l + 1) (φ (l + 1)) x + E.source φ l x + E.cut (l + 1) (E.defect φ l) x =
      (if x ∈ H' ∩ E.I then Source.freeLayer (E.p l) (E.a l) (E.b l) (φ l) x else 0) +
        E.source φ l x := by
    unfold cut defect
    rw [← hH']
    split_ifs <;> ring
  change ∑ j, E.K l x j * E.cut l (φ l) j = E.cut (l + 1) (φ (l + 1)) x + E.source φ l x +
    E.cut (l + 1) (E.defect φ l) x
  rw [hcut]
  unfold K cut source
  rw [← hH', ← hH, residualBetween]
  by_cases hr : E.a l ∉ H ∨ E.b l ∉ H
  · rw [if_pos hr]
    have hσ : ∀ y ∈ H', (if E.coin l then Equiv.swap (E.a l) (E.b l) else 1 : Equiv.Perm V).symm y
        ∈ H := by
      intro y hy
      rw [Source.layer_symm]
      exact (hnext y).mp hy
    rw [hkill _ hσ, Source.layer_symm]
    by_cases hx : x ∈ H' ∩ E.I
    · rw [if_pos hx, if_pos hx]
      by_cases hxab : Equiv.swap (E.a l) (E.b l) x = x
      · have h0 : (if E.coin l then Equiv.swap (E.a l) (E.b l) else 1 : Equiv.Perm V) x = x := by
          cases E.coin l
          · rfl
          · exact hxab
        rw [h0, Source.freeLayer, hxab]
        simp
      · have hmem := (hnext x).mp hx.1
        have hmixed : E.Mixed l := by
          unfold Mixed
          rw [← hH]
          intro hiff
          have hnone : E.a l ∉ H ∧ E.b l ∉ H := by
            rcases hr with h | h
            · exact ⟨h, fun hb => h (hiff.mpr hb)⟩
            · exact ⟨fun ha => h (hiff.mp ha), h⟩
          have hx2 : x = E.a l ∨ x = E.b l := by
            by_contra! hne
            exact hxab (Equiv.swap_apply_of_ne_of_ne hne.1 hne.2)
          unfold move at hmem
          cases hc : E.coin l
          · rw [hc] at hmem
            rcases hx2 with h | h
            · exact hnone.1 (by simpa [h] using hmem)
            · exact hnone.2 (by simpa [h] using hmem)
          · rw [hc] at hmem
            rcases hx2 with h | h
            · exact hnone.2 (by simpa [h] using hmem)
            · exact hnone.1 (by simpa [h] using hmem)
        have hsrc : (if x ∈ H' ∩ E.I ∧ E.Mixed l then (E.p l - Source.coin (E.coin l)) *
            (φ l x - φ l (Equiv.swap (E.a l) (E.b l) x)) else 0) =
              (E.p l - Source.coin (E.coin l)) * (φ l x - φ l (Equiv.swap (E.a l) (E.b l) x)) :=
          if_pos ⟨hx, hmixed⟩
        rw [hsrc, Source.freeLayer]
        cases hc : E.coin l
        · simp only [Source.coin, Bool.false_eq_true, if_false, Equiv.Perm.one_apply]
          ring
        · simp only [Source.coin, if_true]
          ring
    · rw [if_neg hx, if_neg hx, if_neg fun h => hx h.1, add_zero]
  · rw [if_neg hr]
    push Not at hr
    have hsame : ∀ y, y ∈ H' ↔ y ∈ H := by
      intro y
      rw [hnext]
      unfold move
      cases E.coin l
      · rfl
      · constructor
        · intro h
          have := hswap _ hr.1 hr.2 h
          simpa using this
        · exact hswap y hr.1 hr.2
    have hnot : ¬ E.Mixed l := by
      unfold Mixed
      rw [← hH]
      exact not_not.mpr ⟨fun _ => hr.2, fun _ => hr.1⟩
    have h1 := hkill 1 (fun y hy => (hsame y).mp hy)
    have h2 := hkill (Equiv.swap (E.a l) (E.b l)) (fun y hy => by
      rw [Equiv.symm_swap]
      exact hswap y hr.1 hr.2 ((hsame y).mp hy))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    have hsrc : (if x ∈ H' ∩ E.I ∧ E.Mixed l then (E.p l - Source.coin (E.coin l)) *
        (φ l x - φ l (Equiv.swap (E.a l) (E.b l) x)) else 0) = 0 := if_neg fun h => hnot h.2
    rw [hsrc, add_zero, Equiv.symm_swap]
    split_ifs
    · rw [Source.freeLayer]
      change (1 - E.p l) * φ l x + _ = _
      ring
    · ring

/-! ### Many layers -/

/-- What the exposed strands and the defects do to the profile in the `n` layers after the cut `j`. -/
def dev (φ : ℕ → V → ℝ) (j n : ℕ) : V → ℝ := E.T j n *ᵥ E.cut j (φ j) - E.cut (j + n) (φ (j + n))

lemma dev_zero (φ : ℕ → V → ℝ) (j : ℕ) : E.dev φ j 0 = 0 := by
  unfold dev
  rw [T_zero, Matrix.one_mulVec, add_zero, sub_self]

lemma dev_succ (φ : ℕ → V → ℝ) (hφ : ∀ l x, x ∉ E.I → φ l x = 0) (j n : ℕ) :
    E.dev φ j (n + 1) = E.K (j + n) *ᵥ E.dev φ j n + E.source φ (j + n) +
      E.cut (j + n + 1) (E.defect φ (j + n)) := by
  unfold dev
  rw [T_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, E.layer_step φ (j + n) (hφ (j + n)),
    ← add_assoc j n 1]
  abel

/-- **Duhamel's formula.** -/
theorem dev_eq (φ : ℕ → V → ℝ) (hφ : ∀ l x, x ∉ E.I → φ l x = 0) (j n : ℕ) :
    E.dev φ j n = ∑ i ∈ Finset.range n, E.T (j + i + 1) (n - (i + 1)) *ᵥ
      (E.source φ (j + i) + E.cut (j + i + 1) (E.defect φ (j + i))) := by
  induction n with
  | zero => rw [dev_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [E.dev_succ φ hφ, ih, Finset.sum_range_succ, Nat.sub_self, T_zero, Matrix.one_mulVec,
      Matrix.mulVec_sum, add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [Matrix.mulVec_mulVec, show n + 1 - (i + 1) = (n - (i + 1)) + 1 by omega, T_succ]
    congr 3
    omega

/-- **Splitting an interval.** -/
theorem dev_add (φ : ℕ → V → ℝ) (j m n : ℕ) :
    E.dev φ j (m + n) = E.T (j + m) n *ᵥ E.dev φ j m + E.dev φ (j + m) n := by
  unfold dev
  rw [T_add, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, add_assoc]
  abel

/-! ### The exposed strands -/

/-- The slot at the cut `j + n` of the strand that is at `x` at the cut `j`. -/
def pos (j : ℕ) : ℕ → Equiv.Perm V
  | 0 => 1
  | n + 1 => E.move (j + n) * pos j n

omit [Fintype V] in
lemma pos_succ (j n : ℕ) (x : V) : E.pos j (n + 1) x = E.move (j + n) (E.pos j n x) := rfl

omit [Fintype V] in
lemma pos_mem (j n : ℕ) (x : V) : E.pos j n x ∈ E.H (j + n) ↔ x ∈ E.H j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, mem_next, pos_succ, move_move, ih]

omit [Fintype V] in
lemma pos_add (j m n : ℕ) (x : V) : E.pos j (m + n) x = E.pos (j + m) n (E.pos j m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, pos_succ, ih, pos_succ, add_assoc]

/-- The layer `j + i` moves or tests the strand that starts at `α`. -/
def Touch (j i : ℕ) (α : V) : Prop :=
  E.pos j i α = E.a (j + i) ∨ E.pos j i α = E.b (j + i)

/-- The part of the source of the layer `j + i` that belongs to the strand of `α`. -/
def strandSource (φ : ℕ → V → ℝ) (j i : ℕ) (α x : V) : ℝ :=
  if α ∉ E.H j ∧ E.Touch j i α then E.source φ (j + i) x else 0

/-- Every source belongs to exactly one strand. -/
theorem sum_strandSource (φ : ℕ → V → ℝ) (j i : ℕ) (x : V) :
    ∑ α, E.strandSource φ j i α x = E.source φ (j + i) x := by
  by_cases hm : E.Mixed (j + i)
  · -- the one slot of the layer that is not a hole
    obtain ⟨o, ho, hoab, huniq⟩ : ∃ o, o ∉ E.H (j + i) ∧ (o = E.a (j + i) ∨ o = E.b (j + i)) ∧
        ∀ y, y ∉ E.H (j + i) → (y = E.a (j + i) ∨ y = E.b (j + i)) → y = o := by
      unfold Mixed at hm
      by_cases ha : E.a (j + i) ∈ E.H (j + i)
      · have hb : E.b (j + i) ∉ E.H (j + i) := fun hb => hm ⟨fun _ => hb, fun _ => ha⟩
        refine ⟨_, hb, Or.inr rfl, ?_⟩
        rintro y hy (h | h)
        · exact absurd (h ▸ ha) hy
        · exact h
      · have hb : E.b (j + i) ∈ E.H (j + i) := by
          by_contra hb
          exact hm ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        refine ⟨_, ha, Or.inl rfl, ?_⟩
        rintro y hy (h | h)
        · exact h
        · exact absurd (h ▸ hb) hy
    rw [Finset.sum_eq_single ((E.pos j i).symm o)]
    · unfold strandSource Touch
      rw [Equiv.apply_symm_apply, if_pos]
      refine ⟨?_, hoab⟩
      rw [← E.pos_mem j i, Equiv.apply_symm_apply]
      exact ho
    · intro α _ hα
      unfold strandSource
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hα
      rw [Equiv.eq_symm_apply]
      exact huniq _ (by rw [E.pos_mem]; exact h1) h2
    · simp
  · have h0 : E.source φ (j + i) x = 0 := by
      unfold source
      exact if_neg fun h => hm h.2
    rw [h0]
    apply Finset.sum_eq_zero
    intro α _
    unfold strandSource
    rw [h0]
    split_ifs <;> rfl

/-- The support of the source of one layer: the slot of the hole after the layer. -/
lemma source_eq (φ : ℕ → V → ℝ) (j i : ℕ) (α : V) (hα : α ∉ E.H j) (ht : E.Touch j i α) (x : V) :
    E.source φ (j + i) x =
      if E.Mixed (j + i) ∧ x = Equiv.swap (E.a (j + i)) (E.b (j + i)) (E.pos j (i + 1) α) ∧ x ∈ E.I
      then (E.p (j + i) - Source.coin (E.coin (j + i))) *
        (φ (j + i) x - φ (j + i) (E.pos j (i + 1) α)) else 0 := by
  set l := j + i with hl
  set o' := E.pos j (i + 1) α with ho'
  set τ := Equiv.swap (E.a l) (E.b l) with hτ
  have ho'H : o' ∉ E.H (l + 1) := by
    rw [ho', hl, add_assoc, E.pos_mem]
    exact hα
  have ho'ab : o' = E.a l ∨ o' = E.b l := by
    have h1 : o' = E.move l (E.pos j i α) := rfl
    rw [h1]
    unfold move
    cases E.coin l
    · exact ht
    · rcases ht with h | h
      · right
        change Equiv.swap (E.a l) (E.b l) (E.pos j i α) = _
        rw [h, ← hl, Equiv.swap_apply_left]
      · left
        change Equiv.swap (E.a l) (E.b l) (E.pos j i α) = _
        rw [h, ← hl, Equiv.swap_apply_right]
  by_cases hm : E.Mixed l
  · by_cases hx : x = τ o'
    · have hxo : τ x = o' := by rw [hx, hτ, Equiv.swap_apply_self]
      have hxH : x ∈ E.H (l + 1) := by
        -- of the two slots exactly one is a hole after the layer
        have h2 : E.move l o' ∉ E.H l := by rw [← E.mem_next]; exact ho'H
        rw [E.mem_next]
        unfold Mixed at hm
        unfold move at h2 ⊢
        rw [hx]
        cases hc : E.coin l
        · rw [hc] at h2
          change o' ∉ E.H l at h2
          change τ o' ∈ E.H l
          rcases ho'ab with h | h
          · rw [h, hτ, Equiv.swap_apply_left]
            rw [h] at h2
            by_contra h3
            exact hm ⟨fun h4 => absurd h4 h2, fun h4 => absurd h4 h3⟩
          · rw [h, hτ, Equiv.swap_apply_right]
            rw [h] at h2
            by_contra h3
            exact hm ⟨fun h4 => absurd h4 h3, fun h4 => absurd h4 h2⟩
        · rw [hc] at h2
          change τ o' ∉ E.H l at h2
          change τ (τ o') ∈ E.H l
          rw [hτ, Equiv.swap_apply_self]
          rcases ho'ab with h | h
          · rw [h, hτ, Equiv.swap_apply_left] at h2
            rw [h]
            by_contra h3
            exact hm ⟨fun h4 => absurd h4 h3, fun h4 => absurd h4 h2⟩
          · rw [h, hτ, Equiv.swap_apply_right] at h2
            rw [h]
            by_contra h3
            exact hm ⟨fun h4 => absurd h4 h2, fun h4 => absurd h4 h3⟩
      unfold source
      rw [← hτ, hxo]
      by_cases hI : x ∈ E.I
      · rw [if_pos ⟨⟨hxH, hI⟩, hm⟩, if_pos ⟨hm, hx, hI⟩]
      · rw [if_neg fun h => hI h.1.2, if_neg fun h => hI h.2.2]
    · rw [if_neg fun h => hx h.2.1]
      unfold source
      split_ifs with h
      · -- the layer does not touch `x`
        have h3 : x ≠ E.a l ∧ x ≠ E.b l := by
          constructor
          · intro hxa
            rcases ho'ab with h4 | h4
            · exact ho'H (by rw [h4, ← hxa]; exact h.1.1)
            · exact hx (by rw [h4, hτ, Equiv.swap_apply_right]; exact hxa)
          · intro hxb
            rcases ho'ab with h4 | h4
            · exact hx (by rw [h4, hτ, Equiv.swap_apply_left]; exact hxb)
            · exact ho'H (by rw [h4, ← hxb]; exact h.1.1)
        rw [Equiv.swap_apply_of_ne_of_ne h3.1 h3.2, sub_self, mul_zero]
      · rfl
  · rw [if_neg fun h => hm h.1]
    unfold source
    exact if_neg fun h => hm h.2

/-- **The size of the source of one strand in one layer.** -/
theorem strandSource_abs (φ : ℕ → V → ℝ) (j i : ℕ) (α : V) :
    ∑ x, |E.strandSource φ j i α x| ≤
      if E.Touch j i α then |E.p (j + i) - Source.coin (E.coin (j + i))| *
        |φ (j + i) (E.a (j + i)) - φ (j + i) (E.b (j + i))| else 0 := by
  by_cases h : α ∉ E.H j ∧ E.Touch j i α
  · rw [if_pos h.2]
    have h1 : ∀ x, E.strandSource φ j i α x = E.source φ (j + i) x := fun x => if_pos h
    simp only [h1, E.source_eq φ j i α h.1 h.2]
    set o' := E.pos j (i + 1) α with ho'
    rw [Finset.sum_eq_single (Equiv.swap (E.a (j + i)) (E.b (j + i)) o')]
    · split_ifs with h2
      · rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have ho'ab : o' = E.a (j + i) ∨ o' = E.b (j + i) := by
          have h3 : o' = E.move (j + i) (E.pos j i α) := rfl
          rw [h3]
          unfold move
          cases E.coin (j + i)
          · exact h.2
          · rcases h.2 with h4 | h4
            · right
              change Equiv.swap (E.a (j + i)) (E.b (j + i)) (E.pos j i α) = _
              rw [h4, Equiv.swap_apply_left]
            · left
              change Equiv.swap (E.a (j + i)) (E.b (j + i)) (E.pos j i α) = _
              rw [h4, Equiv.swap_apply_right]
        rcases ho'ab with h4 | h4
        · rw [h4, Equiv.swap_apply_left, abs_sub_comm]
        · rw [h4, Equiv.swap_apply_right]
      · rw [abs_zero]
        positivity
    · intro x _ hx
      rw [if_neg fun h2 => hx h2.2.1, abs_zero]
    · simp
  · have h1 : ∀ x, E.strandSource φ j i α x = 0 := fun x => if_neg h
    simp only [h1, abs_zero, Finset.sum_const_zero]
    split_ifs
    · positivity
    · exact le_rfl

/-- **The net source of one strand in one layer** is the change of the profile along the strand. The
last term counts the layers in which the strand meets another exposed strand. -/
theorem strandSource_sum (φ : ℕ → V → ℝ) (j i : ℕ) (α : V) (hα : α ∉ E.H j)
    (hI : φ (j + i) (E.a (j + i)) ≠ φ (j + i) (E.b (j + i)) → E.a (j + i) ∈ E.I ∧ E.b (j + i) ∈ E.I) :
    ∑ x, E.strandSource φ j i α x = φ (j + i + 1) (E.pos j (i + 1) α) - φ (j + i) (E.pos j i α) +
      E.defect φ (j + i) (E.pos j (i + 1) α) -
      if E.Touch j i α ∧ ¬ E.Mixed (j + i) then
        (E.p (j + i) - Source.coin (E.coin (j + i))) *
          (φ (j + i) (Equiv.swap (E.a (j + i)) (E.b (j + i)) (E.pos j (i + 1) α)) -
            φ (j + i) (E.pos j (i + 1) α)) else 0 := by
  set l := j + i with hl
  set o' := E.pos j (i + 1) α with ho'
  set τ := Equiv.swap (E.a l) (E.b l) with hτ
  have hmove : (if E.coin l then Equiv.swap (E.a l) (E.b l) else 1 : Equiv.Perm V) (E.pos j i α) =
      o' := rfl
  have hchange := Source.strand_change (fun _ : Unit => E.a l) (fun _ => E.b l) (fun _ => E.coin l)
    (fun _ => E.p l) () (φ l) (E.pos j i α)
  simp only at hchange
  rw [hmove] at hchange
  have hrhs : φ (l + 1) o' - φ l (E.pos j i α) + E.defect φ l o' =
      (E.p l - Source.coin (E.coin l)) * (φ l (τ o') - φ l o') := by
    rw [← hchange]
    unfold defect
    ring
  rw [hrhs]
  by_cases ht : E.Touch j i α
  · have h1 : ∀ x, E.strandSource φ j i α x = E.source φ l x := fun x => if_pos ⟨hα, ht⟩
    simp only [h1, hl, E.source_eq φ j i α hα ht]
    simp only [← hl, ← ho', ← hτ]
    by_cases hm : E.Mixed l
    · rw [if_neg fun h => h.2 hm, sub_zero, Finset.sum_eq_single (τ o')]
      · split_ifs with h2
        · rfl
        · have h3 : φ l (E.a l) = φ l (E.b l) := by
            by_contra hne
            obtain ⟨h4, h5⟩ := hI hne
            apply h2
            refine ⟨hm, rfl, ?_⟩
            rw [hτ, Equiv.swap_apply_def]
            split_ifs with h6 h7
            · exact h5
            · exact h4
            · exfalso
              have h3 : o' = E.move l (E.pos j i α) := rfl
              unfold move at h3
              rcases ht with h8 | h8 <;> rw [h8, ← hl] at h3 <;> cases hc : E.coin l <;>
                rw [hc] at h3
              · exact h6 h3
              · exact h7 (by rw [h3]; exact Equiv.swap_apply_left _ _)
              · exact h7 h3
              · exact h6 (by rw [h3]; exact Equiv.swap_apply_right _ _)
          have h9 : φ l (τ o') = φ l o' := by
            rw [hτ, Equiv.swap_apply_def]
            split_ifs with h6 h7
            · rw [h6, h3]
            · rw [h7, h3]
            · rfl
          rw [h9, sub_self, mul_zero]
      · intro x _ hx
        exact if_neg fun h => hx h.2.1
      · simp
    · rw [if_pos ⟨ht, hm⟩, sub_self]
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg fun h => hm h.1
  · have h1 : ∀ x, E.strandSource φ j i α x = 0 := fun x => if_neg fun h => ht h.2
    simp only [h1, Finset.sum_const_zero]
    rw [if_neg fun h => ht h.1, sub_zero]
    have h2 : E.pos j i α ≠ E.a l ∧ E.pos j i α ≠ E.b l := by
      unfold Touch at ht
      push Not at ht
      exact ht
    have h3 : o' = E.pos j i α := by
      rw [← hmove]
      cases E.coin l
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne h2.1 h2.2
    rw [h3, hτ, Equiv.swap_apply_of_ne_of_ne h2.1 h2.2, sub_self, mul_zero]

end Env

end HeisenbergDyson
