-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DiscStable
public import OAI.MathematicalPhysics.Heisenberg.SymmetrizedSurface

@[expose] public section

/-!
# Averaging over the slots of a site keeps the symbol free of zeros

The average over all permutations of `n + 1` slots is a lazy transposition between two averages
over `n` slots. So left multiplication by the site symmetrizer keeps `DiscStable`.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg
attribute [-instance] instDecidableEqFin instDecidableEqProd

namespace HeisenbergDyson.LeeYang

variable {V : Type*} [Fintype V]

local notation "M" => SlotColor.matrix

/-- Left multiplication by `B` keeps the symbol free of zeros. -/
def Keeps (B : Matrix (V → Bool) (V → Bool) ℝ) : Prop :=
  ∀ A, DiscStable A → DiscStable (B * A)

lemma keeps_one : Keeps (1 : Matrix (V → Bool) (V → Bool) ℝ) := by
  intro A hA; rwa [Matrix.one_mul]

lemma Keeps.mul {B C : Matrix (V → Bool) (V → Bool) ℝ} (hB : Keeps B) (hC : Keeps C) :
    Keeps (B * C) := by
  intro A hA; rw [Matrix.mul_assoc]; exact hB _ (hC _ hA)

lemma Keeps.pow {B : Matrix (V → Bool) (V → Bool) ℝ} (hB : Keeps B) (n : ℕ) : Keeps (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact keeps_one
  | succ n ih => rw [pow_succ]; exact ih.mul hB

lemma keeps_lazy (i j : V) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Keeps ((1 - p) • 1 + p • M (Equiv.swap i j)) := fun _ hA => hA.lazy i j h0 h1

/-- The average over the permutations of the slots `f 0, …, f (n - 1)`. -/
def slotAverage {n : ℕ} (f : Fin n ↪ V) : Matrix (V → Bool) (V → Bool) ℝ :=
  ((Nat.factorial n : ℝ))⁻¹ • ∑ e : Equiv.Perm (Fin n), M (e.viaEmbedding f)

lemma viaEmbedding_mul {n : ℕ} (f : Fin n ↪ V) (e g : Equiv.Perm (Fin n)) :
    (e * g).viaEmbedding f = e.viaEmbedding f * g.viaEmbedding f :=
  (Equiv.Perm.viaEmbeddingHom f).map_mul e g

lemma viaEmbedding_swap {n : ℕ} (f : Fin n ↪ V) (p q : Fin n) :
    (Equiv.swap p q).viaEmbedding f = Equiv.swap (f p) (f q) := by
  ext x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply]
    exact (f.injective.swap_apply p q y).symm
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx, Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; exact hx ⟨p, rfl⟩
    · rintro rfl; exact hx ⟨q, rfl⟩

lemma perm_mul_slotAverage {n : ℕ} (f : Fin n ↪ V) (g : Equiv.Perm (Fin n)) :
    M (g.viaEmbedding f) * slotAverage f = slotAverage f := by
  unfold slotAverage
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp only [← SlotColor.matrix_mul, ← viaEmbedding_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun e : Equiv.Perm (Fin n) => M (e.viaEmbedding f))

lemma slotAverage_mul_perm {n : ℕ} (f : Fin n ↪ V) (g : Equiv.Perm (Fin n)) :
    slotAverage f * M (g.viaEmbedding f) = slotAverage f := by
  unfold slotAverage
  rw [Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  simp only [← SlotColor.matrix_mul, ← viaEmbedding_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun e : Equiv.Perm (Fin n) => M (e.viaEmbedding f))

/-- The slots without the first one. -/
def tailSlots {n : ℕ} (f : Fin (n + 1) ↪ V) : Fin n ↪ V := (Fin.succEmb n).trans f

lemma viaEmbedding_decompose {n : ℕ} (f : Fin (n + 1) ↪ V) (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) :
    (Equiv.Perm.decomposeFin.symm (p, e)).viaEmbedding f =
      Equiv.swap (f 0) (f p) * e.viaEmbedding (tailSlots f) := by
  ext x
  rw [Equiv.Perm.mul_apply]
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply]
    refine Fin.cases ?_ (fun y => ?_) y
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.viaEmbedding_apply_of_notMem]
      · simp
      · rintro ⟨q, hq⟩
        exact Fin.succ_ne_zero q (f.injective hq)
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ]
      have : f y.succ = tailSlots f y := rfl
      rw [this, Equiv.Perm.viaEmbedding_apply]
      exact (f.injective.swap_apply 0 p (e y).succ).symm
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx, Equiv.Perm.viaEmbedding_apply_of_notMem,
      Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; exact hx ⟨0, rfl⟩
    · rintro rfl; exact hx ⟨p, rfl⟩
    · rintro ⟨q, hq⟩; exact hx ⟨q.succ, hq⟩

lemma slotAverage_succ {n : ℕ} (f : Fin (n + 1) ↪ V) :
    slotAverage f = ((n + 1 : ℝ))⁻¹ • ∑ p : Fin (n + 1),
      M (Equiv.swap (f 0) (f p)) * slotAverage (tailSlots f) := by
  unfold slotAverage
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  simp only [viaEmbedding_decompose, SlotColor.matrix_mul, Matrix.mul_smul, ← Matrix.mul_sum]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  rw [mul_inv]

lemma tail_mul_slotAverage {n : ℕ} (f : Fin (n + 1) ↪ V) :
    slotAverage (tailSlots f) * slotAverage f = slotAverage f := by
  have h (e : Equiv.Perm (Fin n)) : M (e.viaEmbedding (tailSlots f)) * slotAverage f =
      slotAverage f := by
    have h1 := viaEmbedding_decompose f 0 e
    rw [Equiv.swap_self] at h1
    have h2 : e.viaEmbedding (tailSlots f) =
        (Equiv.Perm.decomposeFin.symm (0, e)).viaEmbedding f := by
      rw [h1]; ext x; simp
    rw [h2, perm_mul_slotAverage]
  conv_lhs => rw [slotAverage]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma middle_swap {n : ℕ} (f : Fin (n + 1) ↪ V) (p q : Fin n) :
    slotAverage (tailSlots f) * M (Equiv.swap (f 0) (tailSlots f p)) * slotAverage (tailSlots f) =
      slotAverage (tailSlots f) * M (Equiv.swap (f 0) (tailSlots f q)) *
        slotAverage (tailSlots f) := by
  set g := tailSlots f with hg
  have h0 : f 0 ∉ Set.range g := by
    rintro ⟨r, hr⟩
    exact Fin.succ_ne_zero r (f.injective hr)
  have hconj : Equiv.swap (f 0) (g p) =
      (Equiv.swap p q).viaEmbedding g * Equiv.swap (f 0) (g q) *
        (Equiv.swap p q).viaEmbedding g := by
    have h1 := Equiv.swap_mul_swap_mul_swap (x := g p) (y := g q) (z := f 0)
    rw [viaEmbedding_swap]
    ext x
    have hp0 : g p ≠ f 0 := fun h => h0 ⟨p, h⟩
    have hq0 : g q ≠ f 0 := fun h => h0 ⟨q, h⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [hconj, SlotColor.matrix_mul, SlotColor.matrix_mul]
  simp only [← Matrix.mul_assoc]
  rw [slotAverage_mul_perm, Matrix.mul_assoc _ (M _) (slotAverage g), perm_mul_slotAverage]

lemma slotAverage_recursion {n : ℕ} (f : Fin (n + 2) ↪ V) :
    slotAverage f = slotAverage (tailSlots f) *
      ((1 - ((n + 1 : ℝ) / (n + 2))) • 1 + ((n + 1 : ℝ) / (n + 2)) •
        M (Equiv.swap (f 0) (tailSlots f 0))) * slotAverage (tailSlots f) := by
  conv_lhs => rw [← tail_mul_slotAverage f, slotAverage_succ f]
  rw [Fin.sum_univ_succ, Equiv.swap_self]
  have h1 : M (Equiv.refl V) = 1 := SlotColor.matrix_one
  rw [h1, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sum]
  have h2 (p : Fin (n + 1)) : slotAverage (tailSlots f) *
      (M (Equiv.swap (f 0) (f p.succ)) * slotAverage (tailSlots f)) =
      slotAverage (tailSlots f) * M (Equiv.swap (f 0) (tailSlots f 0)) *
        slotAverage (tailSlots f) := by
    rw [← Matrix.mul_assoc]
    exact middle_swap f p 0
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  congr 2
  · push_cast; field_simp; ring
  · push_cast; field_simp; ring

lemma slotAverage_zero (f : Fin 0 ↪ V) : slotAverage f = 1 := by
  have : (1 : Equiv.Perm (Fin 0)).viaEmbedding f = 1 := (Equiv.Perm.viaEmbeddingHom f).map_one
  unfold slotAverage
  rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 0)) = 1 from Subsingleton.elim _ _, this,
    SlotColor.matrix_one]
  simp

lemma slotAverage_one (f : Fin 1 ↪ V) : slotAverage f = 1 := by
  have : (1 : Equiv.Perm (Fin 1)).viaEmbedding f = 1 := (Equiv.Perm.viaEmbeddingHom f).map_one
  unfold slotAverage
  rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _, this,
    SlotColor.matrix_one]
  simp

theorem keeps_slotAverage : ∀ {n : ℕ} (f : Fin n ↪ V), Keeps (slotAverage f)
  | 0, f => by rw [slotAverage_zero]; exact keeps_one
  | 1, f => by rw [slotAverage_one]; exact keeps_one
  | n + 2, f => by
    rw [slotAverage_recursion]
    have ih := keeps_slotAverage (tailSlots f)
    refine (ih.mul (keeps_lazy _ _ (by positivity) ?_)).mul ih
    rw [div_le_one (by positivity)]
    linarith

/-! ### All sites together -/

variable {X : Type} [Fintype X]

def siteSlots (ℓ : ℕ) (x : X) : Fin ℓ ↪ X × Fin ℓ := ⟨fun a => (x, a), fun a b h => by simpa using h⟩

omit [Fintype X] in
@[simp] lemma siteSlots_apply (ℓ : ℕ) (x : X) (a : Fin ℓ) : siteSlots ℓ x a = (x, a) := rfl

/-- The average over the slot permutations at the sites of `s`. -/
def partSymmetrizer (ℓ : ℕ) (s : Finset X) :
    Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℝ :=
  (Fintype.card (X → Equiv.Perm (Fin ℓ)) : ℝ)⁻¹ • ∑ κ : X → Equiv.Perm (Fin ℓ),
    M (SlotTensor.fiberPerm (fun x => if x ∈ s then κ x else 1))

lemma sum_split {G : Type*} [Fintype G] {R : Type*} [Ring R] (x : X) (P : G → R)
    (Q : (X → G) → R) (hQ : ∀ κ g, Q (Function.update κ x g) = Q κ) :
    (Fintype.card G : R) * ∑ κ : X → G, P (κ x) * Q κ = (∑ g, P g) * ∑ κ, Q κ := by
  let e : (G × (X → G)) ≃ (G × (X → G)) :=
    { toFun := fun q => (q.2 x, Function.update q.2 x q.1)
      invFun := fun q => (q.2 x, Function.update q.2 x q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : ∑ q : G × (X → G), P q.1 * Q q.2 = (∑ g, P g) * ∑ κ, Q κ := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [← h1, ← e.sum_comp, Fintype.sum_prod_type]
  simp [e, hQ]

lemma partSymmetrizer_insert (ℓ : ℕ) (s : Finset X) (x : X) (hx : x ∉ s) :
    partSymmetrizer ℓ (insert x s) = slotAverage (siteSlots ℓ x) * partSymmetrizer ℓ s := by
  have hfac (κ : X → Equiv.Perm (Fin ℓ)) :
      SlotTensor.fiberPerm (fun y => if y ∈ insert x s then κ y else 1) =
        (κ x).viaEmbedding (siteSlots ℓ x) *
          SlotTensor.fiberPerm (fun y => if y ∈ s then κ y else 1) := by
    ext1 ⟨y, a⟩
    rw [Equiv.Perm.mul_apply]
    by_cases hy : y = x
    · subst hy
      have h1 : SlotTensor.fiberPerm (fun y => if y ∈ s then κ y else 1) (y, a) =
          siteSlots ℓ y a := by
        simp [SlotTensor.fiberPerm, hx]
      rw [h1, Equiv.Perm.viaEmbedding_apply]
      simp [SlotTensor.fiberPerm]
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem]
      · simp [SlotTensor.fiberPerm, hy]
      · rintro ⟨b, hb⟩
        exact hy (congrArg Prod.fst hb).symm
  have hsplit := sum_split x (fun g : Equiv.Perm (Fin ℓ) => M (g.viaEmbedding (siteSlots ℓ x)))
    (fun κ => M (SlotTensor.fiberPerm (fun y => if y ∈ s then κ y else 1))) (by
      intro κ g
      congr 2
      funext y
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [Function.update_of_ne hy])
  unfold partSymmetrizer slotAverage
  simp only [hfac, SlotColor.matrix_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← hsplit, smul_comm]
  congr 1
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_perm, Fintype.card_fin,
    inv_mul_cancel₀ (by positivity), one_smul]

lemma partSymmetrizer_empty (ℓ : ℕ) :
    partSymmetrizer ℓ (∅ : Finset X) = 1 := by
  have h1 : SlotTensor.fiberPerm (fun _ : X => (1 : Equiv.Perm (Fin ℓ))) = 1 := by
    ext1 ⟨y, a⟩; simp [SlotTensor.fiberPerm]
  unfold partSymmetrizer
  simp only [Finset.notMem_empty, if_false, h1, SlotColor.matrix_one, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X → Equiv.Perm (Fin ℓ)))

theorem keeps_partSymmetrizer (ℓ : ℕ) (s : Finset X) : Keeps (partSymmetrizer ℓ s) := by
  induction s using Finset.induction_on with
  | empty => rw [partSymmetrizer_empty]; exact keeps_one
  | insert x s hx ih =>
    rw [partSymmetrizer_insert ℓ s x hx]
    exact Keeps.mul (keeps_slotAverage (siteSlots ℓ x)) ih

/-- The symmetrizer over all sites keeps the symbol free of zeros. -/
theorem keeps_colorSymmetrizer (ℓ : ℕ) : Keeps (Surface.colorSymmetrizer X ℓ) := by
  have h : Surface.colorSymmetrizer X ℓ = partSymmetrizer ℓ Finset.univ := by
    unfold Surface.colorSymmetrizer partSymmetrizer
    simp only [Finset.mem_univ, if_true]
    congr!
  rw [h]
  exact keeps_partSymmetrizer ℓ _

end HeisenbergDyson.LeeYang
