-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Env

@[expose] public section

/-!
# The sources of one block

The sources of the `m` layers after the cut `c` are read `n ≥ m` layers after this cut. They are the
sum of one mass for each exposed strand and of the defects of the profile. For each strand: the total
variation, the net mass, and the mass that is found far away.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

section Matrix
variable {V : Type} [Fintype V] {A : Matrix V V ℝ}

lemma l1_mulVec (hA : DoublySubstochastic A) (f : V → ℝ) : ∑ x, |(A *ᵥ f) x| ≤ ∑ y, |f y| := by
  calc ∑ x, |(A *ᵥ f) x| ≤ ∑ x, ∑ y, A x y * |f y| := by
        apply Finset.sum_le_sum
        intro x _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hA.nonneg x y)]
    _ = ∑ y, (∑ x, A x y) * |f y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ ≤ ∑ y, |f y| := Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_left (abs_nonneg _) (hA.col y)

lemma sup_mulVec (hA : DoublySubstochastic A) {f : V → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ y, |f y| ≤ s) (x : V) : |(A *ᵥ f) x| ≤ s := by
  calc |(A *ᵥ f) x| ≤ ∑ y, A x y * |f y| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hA.nonneg x y)]
    _ ≤ ∑ y, A x y * s := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hf y) (hA.nonneg x y)
    _ = (∑ y, A x y) * s := by rw [Finset.sum_mul]
    _ ≤ s := mul_le_of_le_one_left hs (hA.row x)

/-- The mass that a matrix carries into a set, summed over the start. -/
lemma part_mulVec (hA : DoublySubstochastic A) (Q : V → Prop) (f : V → ℝ) :
    (∑ x, if Q x then |(A *ᵥ f) x| else 0) ≤ ∑ y, (∑ x, if Q x then A x y else 0) * |f y| := by
  calc (∑ x, if Q x then |(A *ᵥ f) x| else 0) ≤ ∑ x, ∑ y, (if Q x then A x y else 0) * |f y| := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hA.nonneg x y)]
        · simp
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]

lemma total_mulVec (f : V → ℝ) : ∑ x, (A *ᵥ f) x = ∑ y, (∑ x, A x y) * f y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]

end Matrix

namespace Env

variable {V : Type} [Fintype V] (E : Env V) (φ : ℕ → V → ℝ)

/-- The sources of the strand of `α` in the `m` layers after the cut `c`, read at the cut `c + n`. -/
def mass (c m n : ℕ) (α : V) : V → ℝ :=
  ∑ i ∈ Finset.range m, E.T (c + i + 1) (n - (i + 1)) *ᵥ E.strandSource φ c i α

/-- The defects of the `m` layers after the cut `c`, read at the cut `c + n`. -/
def rest (c m n : ℕ) : V → ℝ :=
  ∑ i ∈ Finset.range m, E.T (c + i + 1) (n - (i + 1)) *ᵥ E.cut (c + i + 1) (E.defect φ (c + i))

/-- **The sources of a block are the sources of its strands and the defects.** -/
theorem carried_dev (hφ : ∀ l x, x ∉ E.I → φ l x = 0) (c : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    E.T (c + m) (n - m) *ᵥ E.dev φ c m = ∑ α, E.mass φ c m n α + E.rest φ c m n := by
  rw [E.dev_eq φ hφ, Matrix.mulVec_sum]
  unfold mass rest
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have him := Finset.mem_range.mp hi
  have hT : E.T (c + m) (n - m) * E.T (c + i + 1) (m - (i + 1)) =
      E.T (c + i + 1) (n - (i + 1)) := by
    have h1 : n - (i + 1) = (m - (i + 1)) + (n - m) := by omega
    rw [h1, T_add]
    congr 2
    omega
  have hsum : E.source φ (c + i) = ∑ α, E.strandSource φ c i α := by
    funext x
    rw [Finset.sum_apply, E.sum_strandSource]
  rw [Matrix.mulVec_mulVec, hT, Matrix.mulVec_add, hsum, Matrix.mulVec_sum]

/-- How often the strand of `α` is moved or tested in the `m` layers after the cut `c`: the free
rates of its layers plus the number of its exchanges. -/
def activity (c m : ℕ) (α : V) : ℝ :=
  ∑ i ∈ Finset.range m, if E.Touch c i α then |E.p (c + i) - Source.coin (E.coin (c + i))| else 0

lemma activity_nonneg (c m : ℕ) (α : V) : 0 ≤ E.activity c m α := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  exacts [abs_nonneg _, le_rfl]

variable {φ}

/-- The profile changes by at most `g` in the layers that touch the strand. -/
def StepBound (φ : ℕ → V → ℝ) (c m : ℕ) (α : V) (g : ℝ) : Prop :=
  ∀ i < m, E.Touch c i α → |φ (c + i) (E.a (c + i)) - φ (c + i) (E.b (c + i))| ≤ g

lemma sum_strandSource_abs {c m : ℕ} {α : V} {g : ℝ} (hg : E.StepBound φ c m α g) :
    ∑ i ∈ Finset.range m, ∑ x, |E.strandSource φ c i α x| ≤ E.activity c m α * g := by
  rw [activity, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  refine (E.strandSource_abs φ c i α).trans ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hg i (Finset.mem_range.mp hi) h) (abs_nonneg _)
  · simp

/-- **Total variation** of the sources of one strand. -/
theorem mass_abs {c m : ℕ} (n : ℕ) {α : V} {g : ℝ} (hg : E.StepBound φ c m α g) :
    ∑ x, |E.mass φ c m n α x| ≤ E.activity c m α * g := by
  refine le_trans ?_ (E.sum_strandSource_abs hg)
  calc ∑ x, |E.mass φ c m n α x|
      ≤ ∑ x, ∑ i ∈ Finset.range m, |(E.T (c + i + 1) (n - (i + 1)) *ᵥ E.strandSource φ c i α) x| := by
        apply Finset.sum_le_sum
        intro x _
        rw [mass, Finset.sum_apply]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range m, ∑ x, |(E.T (c + i + 1) (n - (i + 1)) *ᵥ E.strandSource φ c i α) x| :=
        Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => l1_mulVec (E.T_sub _ _) _

/-- From the sources of the strand of `α` at most the part `τ` of the mass gets into `Q` or is lost,
until the cut `c + n`. -/
def Stays (φ : ℕ → V → ℝ) (c m n : ℕ) (α : V) (Q : V → Prop) (τ : ℝ) : Prop :=
  ∀ i < m, ∀ y, E.strandSource φ c i α y ≠ 0 →
    (∑ x, if Q x then E.T (c + i + 1) (n - (i + 1)) x y else 0) +
      (1 - ∑ x, E.T (c + i + 1) (n - (i + 1)) x y) ≤ τ

/-- **The mass far away.** -/
theorem mass_far {c m n : ℕ} {α : V} {g τ : ℝ} (hτ : 0 ≤ τ) (hg : E.StepBound φ c m α g)
    {Q : V → Prop} (hQ : E.Stays φ c m n α Q τ) :
    (∑ x, if Q x then |E.mass φ c m n α x| else 0) ≤ τ * (E.activity c m α * g) := by
  calc (∑ x, if Q x then |E.mass φ c m n α x| else 0)
      ≤ ∑ x, ∑ i ∈ Finset.range m,
          (if Q x then |(E.T (c + i + 1) (n - (i + 1)) *ᵥ E.strandSource φ c i α) x| else 0) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · rw [mass, Finset.sum_apply]
          exact Finset.abs_sum_le_sum_abs _ _
        · simp
    _ = ∑ i ∈ Finset.range m, ∑ x,
          (if Q x then |(E.T (c + i + 1) (n - (i + 1)) *ᵥ E.strandSource φ c i α) x| else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range m, ∑ y, τ * |E.strandSource φ c i α y| := by
        apply Finset.sum_le_sum
        intro i hi
        refine (part_mulVec (E.T_sub _ _) Q _).trans (Finset.sum_le_sum fun y _ => ?_)
        by_cases hy : E.strandSource φ c i α y = 0
        · rw [hy, abs_zero, mul_zero, mul_zero]
        · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have h1 := hQ i (Finset.mem_range.mp hi) y hy
          have h2 := (E.T_sub (c + i + 1) (n - (i + 1))).col y
          linarith
    _ = τ * ∑ i ∈ Finset.range m, ∑ y, |E.strandSource φ c i α y| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (E.sum_strandSource_abs hg) hτ

/-- The layers in which the strand of `α` meets another exposed strand, with their rates. -/
def meetings (c m : ℕ) (α : V) : ℝ :=
  ∑ i ∈ Finset.range m, if E.Touch c i α ∧ ¬ E.Mixed (c + i) then
    |E.p (c + i) - Source.coin (E.coin (c + i))| else 0

/-- The change of the profile along the strand over the whole block. -/
lemma strand_total {c m : ℕ} {α : V} (hα : α ∉ E.H c)
    (hI : ∀ l, φ l (E.a l) ≠ φ l (E.b l) → E.a l ∈ E.I ∧ E.b l ∈ E.I) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : E.StepBound φ c m α g) :
    |∑ i ∈ Finset.range m, ∑ x, E.strandSource φ c i α x| ≤
      |φ (c + m) (E.pos c m α) - φ c α| +
        ∑ i ∈ Finset.range m, |E.defect φ (c + i) (E.pos c (i + 1) α)| + E.meetings c m α * g := by
  have h1 : ∑ i ∈ Finset.range m, ∑ x, E.strandSource φ c i α x =
      (φ (c + m) (E.pos c m α) - φ c α) +
        ∑ i ∈ Finset.range m, E.defect φ (c + i) (E.pos c (i + 1) α) -
        ∑ i ∈ Finset.range m, (if E.Touch c i α ∧ ¬ E.Mixed (c + i) then
          (E.p (c + i) - Source.coin (E.coin (c + i))) *
            (φ (c + i) (Equiv.swap (E.a (c + i)) (E.b (c + i)) (E.pos c (i + 1) α)) -
              φ (c + i) (E.pos c (i + 1) α)) else 0) := by
    rw [Finset.sum_congr rfl fun i _ => E.strandSource_sum φ c i α hα (hI (c + i)),
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 2
    have h2 := Finset.sum_range_sub (fun i => φ (c + i) (E.pos c i α)) m
    simp only [add_zero] at h2
    exact h2
  rw [h1]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [meetings, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with h
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h3 := hg i (Finset.mem_range.mp hi) h.1
    set o' := E.pos c (i + 1) α with ho'
    by_cases h4 : o' = E.a (c + i)
    · rw [h4, Equiv.swap_apply_left, abs_sub_comm]
      exact h3
    · by_cases h5 : o' = E.b (c + i)
      · rw [h5, Equiv.swap_apply_right]
        exact h3
      · rw [Equiv.swap_apply_of_ne_of_ne h4 h5, sub_self, abs_zero]
        exact hg0
  · simp

/-- **The net mass** of one strand. -/
theorem mass_net {c m n : ℕ} {α : V} (hα : α ∉ E.H c)
    (hI : ∀ l, φ l (E.a l) ≠ φ l (E.b l) → E.a l ∈ E.I ∧ E.b l ∈ E.I) {g τ : ℝ} (hg0 : 0 ≤ g)
    (hτ : 0 ≤ τ) (hg : E.StepBound φ c m α g) {Q : V → Prop} (hQ : E.Stays φ c m n α Q τ) :
    |∑ x, E.mass φ c m n α x| ≤ |φ (c + m) (E.pos c m α) - φ c α| +
      ∑ i ∈ Finset.range m, |E.defect φ (c + i) (E.pos c (i + 1) α)| + E.meetings c m α * g +
        τ * (E.activity c m α * g) := by
  have h1 : ∑ x, E.mass φ c m n α x = ∑ i ∈ Finset.range m, ∑ x, E.strandSource φ c i α x -
      ∑ i ∈ Finset.range m, ∑ y, (1 - ∑ x, E.T (c + i + 1) (n - (i + 1)) x y) *
        E.strandSource φ c i α y := by
    simp only [mass, Finset.sum_apply]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [total_mulVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  refine (abs_sub _ _).trans (add_le_add (E.strand_total hα hI hg0 hg) ?_)
  calc |∑ i ∈ Finset.range m, ∑ y, (1 - ∑ x, E.T (c + i + 1) (n - (i + 1)) x y) *
        E.strandSource φ c i α y|
      ≤ ∑ i ∈ Finset.range m, ∑ y, τ * |E.strandSource φ c i α y| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        by_cases hy : E.strandSource φ c i α y = 0
        · rw [hy, mul_zero, abs_zero, mul_zero]
        · have h2 := (E.T_sub (c + i + 1) (n - (i + 1))).col y
          rw [abs_mul, abs_of_nonneg (by linarith)]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have h3 := hQ i (Finset.mem_range.mp hi) y hy
          have h4 : 0 ≤ ∑ x, if Q x then E.T (c + i + 1) (n - (i + 1)) x y else 0 :=
            Finset.sum_nonneg fun x _ => by
              split_ifs
              exacts [(E.T_sub _ _).nonneg _ _, le_rfl]
          linarith
    _ = τ * ∑ i ∈ Finset.range m, ∑ y, |E.strandSource φ c i α y| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (E.sum_strandSource_abs hg) hτ

/-! ### Supports and the diffuse part -/

lemma K_support {l : ℕ} {x y : V} (hx : x ∉ E.H (l + 1) ∩ E.I) : E.K l x y = 0 := by
  have h (σ : Equiv.Perm V) : killedBetween (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) σ x y = 0 := by
    rw [killedBetween, if_neg]
    exact fun h => hx h.2.1
  unfold K residualBetween
  split_ifs
  · exact h _
  · exact h _
  · simp [Matrix.add_apply, h]

/-- What the true evolution carries lies on the holes inside `I`. -/
lemma T_support (j n : ℕ) {f : V → ℝ} (hf : ∀ x, x ∉ E.H j ∩ E.I → f x = 0) {x : V}
    (hx : x ∉ E.H (j + n) ∩ E.I) : (E.T j n *ᵥ f) x = 0 := by
  cases n with
  | zero => rw [T_zero, Matrix.one_mulVec]; exact hf x hx
  | succ n =>
    have h0 : ∀ y, E.K (j + n) x y = 0 := fun y => E.K_support (by rwa [add_assoc])
    rw [T_succ, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun y _ => by rw [h0, zero_mul]

lemma source_support (l : ℕ) {x : V} (hx : x ∉ E.H (l + 1) ∩ E.I) : E.source φ l x = 0 :=
  if_neg fun h => hx h.1

lemma mass_support {c m n : ℕ} (hmn : m ≤ n) {α x : V} (hx : x ∉ E.H (c + n) ∩ E.I) :
    E.mass φ c m n α x = 0 := by
  rw [mass, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have him := Finset.mem_range.mp hi
  apply E.T_support
  · intro y hy
    unfold strandSource
    rw [E.source_support _ hy]
    split_ifs <;> rfl
  · rwa [show c + i + 1 + (n - (i + 1)) = c + n by omega]

lemma rest_support {c m n : ℕ} (hmn : m ≤ n) {x : V} (hx : x ∉ E.H (c + n) ∩ E.I) :
    E.rest φ c m n x = 0 := by
  rw [rest, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have him := Finset.mem_range.mp hi
  apply E.T_support
  · intro y hy
    exact if_neg hy
  · rwa [show c + i + 1 + (n - (i + 1)) = c + n by omega]

lemma cut_abs_le (l : ℕ) (f : V → ℝ) (x : V) : |E.cut l f x| ≤ |f x| := by
  unfold cut
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem rest_abs (c m n : ℕ) :
    ∑ x, |E.rest φ c m n x| ≤ ∑ i ∈ Finset.range m, ∑ x, |E.defect φ (c + i) x| := by
  calc ∑ x, |E.rest φ c m n x| ≤ ∑ x, ∑ i ∈ Finset.range m,
        |(E.T (c + i + 1) (n - (i + 1)) *ᵥ E.cut (c + i + 1) (E.defect φ (c + i))) x| := by
        apply Finset.sum_le_sum
        intro x _
        rw [rest, Finset.sum_apply]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range m, ∑ x,
        |(E.T (c + i + 1) (n - (i + 1)) *ᵥ E.cut (c + i + 1) (E.defect φ (c + i))) x| :=
        Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => (l1_mulVec (E.T_sub _ _) _).trans
        (Finset.sum_le_sum fun x _ => E.cut_abs_le _ _ x)

theorem rest_sup (c m n : ℕ) (s : ℕ → ℝ) (hs : ∀ i < m, ∀ x, |E.defect φ (c + i) x| ≤ s i) (x : V) :
    |E.rest φ c m n x| ≤ ∑ i ∈ Finset.range m, s i := by
  rw [rest, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have him := Finset.mem_range.mp hi
  exact sup_mulVec (E.T_sub _ _) ((abs_nonneg _).trans (hs i him x))
    (fun y => (E.cut_abs_le _ _ y).trans (hs i him y)) x

end Env

end HeisenbergDyson
