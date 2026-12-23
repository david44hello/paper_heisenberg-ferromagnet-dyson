-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PartitionPoly
public import HeisenbergDyson.Fekete

@[expose] public section

/-!
# The logarithm of the partition polynomial as a function of the set of sites

For one family of exchange weights on a set `S` of sites, `logPoly` is the logarithm of the partition
polynomial of a finite subset, at a fugacity in `(0, 1]`. It is nonnegative, subadditive for disjoint
unions, at most `log (ℓ + 1)` per site, and invariant under maps that preserve the weights.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal Topology
open Filter
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor
attribute [-instance] instDecidableEqSum

namespace HeisenbergDyson.LeeYang

section Bound
variable {X : Type} [Fintype X]

lemma spinExchange_zero (ℓ : ℕ) : spinExchange ℓ (fun _ _ : X => (0 : ℝ≥0)) = 0 := by
  unfold spinExchange
  apply Finset.sum_eq_zero
  intro e _
  simp

theorem realPoly_le (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    realPoly ℓ c z ≤ ((ℓ : ℝ) + 1) ^ Fintype.card X := by
  refine (realPoly_anti ℓ (c := fun _ _ => 0) (fun _ _ => zero_le) hz).trans ?_
  unfold realPoly
  rw [spinExchange_zero, NormedSpace.exp_zero]
  calc ∑ k : X → Fin (ℓ + 1),
        (1 : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) k k * z ^ deviations ℓ k
      ≤ ∑ _k : X → Fin (ℓ + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [Matrix.one_apply_eq, one_mul]
        exact pow_le_one₀ hz.le hz1
    _ = _ := by simp

lemma realPoly_pos (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℝ} (hz : 0 ≤ z) : 0 < realPoly ℓ c z :=
  zero_lt_one.trans_le (one_le_realPoly ℓ c hz)

end Bound

variable {S : Type}

/-- The logarithm of the partition polynomial of the finite set `Λ`. -/
def logPoly (ℓ : ℕ) (c : S → S → ℝ≥0) (z : ℝ) (Λ : Finset S) : ℝ :=
  Real.log (realPoly ℓ (fun x y : Λ => c x y) z)

lemma logPoly_nonneg (ℓ : ℕ) (c : S → S → ℝ≥0) {z : ℝ} (hz : 0 ≤ z) (Λ : Finset S) :
    0 ≤ logPoly ℓ c z Λ :=
  Real.log_nonneg (one_le_realPoly ℓ _ hz)

lemma logPoly_le (ℓ : ℕ) (c : S → S → ℝ≥0) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (Λ : Finset S) :
    logPoly ℓ c z Λ ≤ Λ.card * Real.log ((ℓ : ℝ) + 1) := by
  have h := Real.log_le_log (realPoly_pos ℓ (fun x y : Λ => c x y) hz.le)
    (realPoly_le ℓ (fun x y : Λ => c x y) hz hz1)
  rwa [Real.log_pow, Fintype.card_coe] at h

lemma logPoly_equiv (ℓ : ℕ) (c : S → S → ℝ≥0) (z : ℝ) {A B : Finset S} (e : A ≃ B)
    (he : ∀ x y : A, c (e x) (e y) = c x y) : logPoly ℓ c z B = logPoly ℓ c z A := by
  unfold logPoly
  rw [realPoly_rename ℓ e]
  simp only [he]

lemma logPoly_union [inst : DecidableEq S] (ℓ : ℕ) (c : S → S → ℝ≥0) {z : ℝ} (hz : 0 < z)
    {A B : Finset S} (h : Disjoint A B) :
    logPoly ℓ c z (A ∪ B) ≤ logPoly ℓ c z A + logPoly ℓ c z B := by
  unfold logPoly
  rw [← Real.log_mul (realPoly_pos ℓ _ hz.le).ne' (realPoly_pos ℓ _ hz.le).ne', ← realPoly_join,
    realPoly_rename ℓ (Equiv.Finset.union A B h)]
  apply Real.log_le_log (realPoly_pos ℓ _ hz.le)
  apply realPoly_anti ℓ _ hz
  rintro (x | x) (y | y)
  · exact le_rfl
  · exact zero_le
  · exact zero_le
  · exact le_rfl

/-- The hypotheses of the limit theorem along cubes, for translation-invariant weights. -/
theorem logPoly_subadditive {d : ℕ} (ℓ : ℕ) (c : (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0)
    (hc : ∀ x y v, c (x + v) (y + v) = c x y) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    Fekete.Subadditive (logPoly ℓ c z) (Real.log ((ℓ : ℝ) + 1)) where
  nonneg := logPoly_nonneg ℓ c hz.le
  empty := le_antisymm (by simpa using logPoly_le ℓ c hz hz1 ∅) (logPoly_nonneg ℓ c hz.le ∅)
  union A B h := logPoly_union ℓ c hz h
  shift A v := by
    have hinj : Function.Injective fun x : Fin d → ℤ => x + v := add_left_injective v
    let e : A ≃ (A.image fun x => x + v : Finset (Fin d → ℤ)) :=
      Equiv.ofBijective (fun x => ⟨x.val + v, Finset.mem_image_of_mem _ x.2⟩) (by
        constructor
        · intro x y hxy
          exact Subtype.ext (hinj (congrArg Subtype.val hxy))
        · rintro ⟨y, hy⟩
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨⟨x, hx⟩, rfl⟩)
    exact logPoly_equiv ℓ c z e fun x y => hc x y v
  single x := by simpa using logPoly_le ℓ c hz hz1 {x}

end HeisenbergDyson.LeeYang
