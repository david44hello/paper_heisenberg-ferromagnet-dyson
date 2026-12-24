-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinZeros
public import OAI.MathematicalPhysics.Heisenberg.SpinMatrixConservation

@[expose] public section

/-!
# Single exchange bonds of the spin system

For two different sites the bond `S_x · S_y` is symmetric, commutes with the magnetization and is at
most `S ^ 2`. All three facts are inherited from the exchanges of slots.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor

namespace HeisenbergDyson.LeeYang

variable {X : Type} [Fintype X]

lemma permute_form_le {V : Type} [Fintype V] (π : Equiv.Perm V) (v : (V → Bool) → ℝ) :
    v ⬝ᵥ (SlotColor.matrix π *ᵥ v) ≤ v ⬝ᵥ v := by
  have h1 : SlotColor.matrix π *ᵥ v = fun a => v ((SlotColor.permute π).symm a) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, SlotColor.matrix, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ((SlotColor.permute π).symm a)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb ((Equiv.eq_symm_apply _).mpr h)
    · simp
  rw [h1]
  simp only [dotProduct]
  have h2 : ∑ a, v ((SlotColor.permute π).symm a) * v ((SlotColor.permute π).symm a) =
      ∑ a, v a * v a := (SlotColor.permute π).symm.sum_comp fun a => v a * v a
  have h3 : ∑ a, v a * v ((SlotColor.permute π).symm a) ≤
      ∑ a, (v a * v a + v ((SlotColor.permute π).symm a) * v ((SlotColor.permute π).symm a)) / 2 :=
    Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (v a - v ((SlotColor.permute π).symm a))]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h2] at h3
  linarith

section General
variable {V α : Type} [Fintype V] [Fintype α]

/-- Half the sum of a family of exchanges, minus a constant. -/
def halfSum (π : α → α → Equiv.Perm V) (r : ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  (1 / 2 : ℝ) • (∑ a, ∑ b, SlotColor.matrix (π a b)) - r • 1

lemma halfSum_form_le (π : α → α → Equiv.Perm V) (r : ℝ) (v : (V → Bool) → ℝ) :
    v ⬝ᵥ (halfSum π r *ᵥ v) ≤ ((Fintype.card α : ℝ) ^ 2 / 2 - r) * (v ⬝ᵥ v) := by
  have h1 : v ⬝ᵥ (halfSum π r *ᵥ v) =
      1 / 2 * ∑ a, ∑ b, v ⬝ᵥ (SlotColor.matrix (π a b) *ᵥ v) - r * (v ⬝ᵥ v) := by
    simp only [halfSum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  have h2 : ∑ a, ∑ b, v ⬝ᵥ (SlotColor.matrix (π a b) *ᵥ v) ≤ ∑ _a : α, ∑ _b : α, v ⬝ᵥ v :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => permute_form_le _ v
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [h1]
  nlinarith

lemma halfSum_mag (π : α → α → Equiv.Perm V) (r : ℝ) :
    Commute (halfSum π r) (Matrix.diagonal (SlotColor.magnetization (V := V))) := by
  unfold halfSum
  apply Commute.sub_left
  · apply Commute.smul_left
    exact Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
      SlotColor.matrix_mag_commute _
  · exact (Commute.one_left _).smul_left _

lemma halfSum_transpose [DecidableEq V] (p q : α → V) (r : ℝ) :
    (halfSum (fun a b => Equiv.swap (p a) (q b)) r)ᵀ =
      halfSum (fun a b => Equiv.swap (p a) (q b)) r := by
  simp only [halfSum, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum,
    SlotColor.matrix_swap_transpose, Matrix.transpose_one]

/-- The form bound for an arbitrary decidable equality on the slots. -/
lemma halfSum_form_le' [inst : DecidableEq V] (π : α → α → Equiv.Perm V) (r : ℝ)
    (v : (V → Bool) → ℝ) :
    v ⬝ᵥ (halfSum π r *ᵥ v) ≤ ((Fintype.card α : ℝ) ^ 2 / 2 - r) * (v ⬝ᵥ v) := by
  have h : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst h
  exact halfSum_form_le π r v

/-- The conservation law for an arbitrary decidable equality on the slots. -/
lemma halfSum_mag' [inst : DecidableEq V] (π : α → α → Equiv.Perm V) (r : ℝ) :
    Commute (halfSum π r) (Matrix.diagonal (SlotColor.magnetization (V := V))) := by
  have h : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst h
  exact halfSum_mag π r

end General

lemma slotBond_eq (ℓ : ℕ) (x y : X) : slotBond ℓ x y =
    halfSum (fun a b : Fin ℓ => Equiv.swap (x, a) (y, b)) ((ℓ : ℝ) ^ 2 / 4) := rfl

lemma slotBond_form_le (ℓ : ℕ) (x y : X) (v : ((X × Fin ℓ) → Bool) → ℝ) :
    v ⬝ᵥ (slotBond ℓ x y *ᵥ v) ≤ (ℓ : ℝ) ^ 2 / 4 * (v ⬝ᵥ v) := by
  have h := halfSum_form_le' (fun a b : Fin ℓ => Equiv.swap (x, a) (y, b)) ((ℓ : ℝ) ^ 2 / 4) v
  rw [Fintype.card_fin] at h
  rw [slotBond_eq]
  refine h.trans (le_of_eq ?_)
  ring

lemma slotBond_transpose (ℓ : ℕ) (x y : X) : (slotBond ℓ x y)ᵀ = slotBond ℓ x y :=
  halfSum_transpose (fun a : Fin ℓ => (x, a)) (fun b : Fin ℓ => (y, b)) _

lemma slotBond_mag (ℓ : ℕ) (x y : X) :
    Commute (slotBond ℓ x y) (Matrix.diagonal (SlotColor.magnetization (V := X × Fin ℓ))) :=
  halfSum_mag' (fun a b : Fin ℓ => Equiv.swap (x, a) (y, b)) _

theorem spinBond_transpose (ℓ : ℕ) {x y : X} (hxy : x ≠ y) :
    (spinBond ℓ x y)ᵀ = spinBond ℓ x y := by
  apply compress_symmetric _ _ (tensor (fun _ : X => basis ℓ)) (basis_orthonormal ℓ)
    (bond_intertwines ℓ hxy)
  change Matrix.reindex _ _ ((slotBond ℓ x y)ᵀ) = _
  rw [slotBond_transpose]

theorem spinBond_mag (ℓ : ℕ) {x y : X} (hxy : x ≠ y) :
    Commute (spinBond ℓ x y) (Matrix.diagonal (physicalMagnetization (X := X) ℓ)) := by
  apply compress_commute _ (Matrix.diagonal (configMagnetization (X := X) ℓ)) _ _
    (tensor (fun _ : X => basis ℓ)) (basis_orthonormal ℓ) (bond_intertwines ℓ hxy)
    (total_diagonal_intertwines ℓ)
  have hh := (slotBond_mag ℓ x y).map (Matrix.reindexAlgEquiv ℝ ℝ (configEquiv (X := X) ℓ))
  change Commute (Matrix.reindex _ _ _) (Matrix.reindex _ _ _) at hh
  rw [show Matrix.diagonal (SlotColor.magnetization (V := X × Fin ℓ)) =
      Matrix.diagonal (fun c => id (SlotColor.magnetization c)) from rfl,
    reindex_spectral ℓ id] at hh
  exact hh

theorem spinBond_form_le (ℓ : ℕ) {x y : X} (hxy : x ≠ y) (v : (X → SpinSlots.Level ℓ) → ℝ) :
    v ⬝ᵥ (spinBond ℓ x y *ᵥ v) ≤ (ℓ : ℝ) ^ 2 / 4 * (v ⬝ᵥ v) := by
  set W := tensor (fun _ : X => basis ℓ) with hW
  have hWW : Wᵀ * W = 1 := basis_orthonormal ℓ
  have hB := compress_eq _ _ W hWW (bond_intertwines ℓ hxy)
  have hnorm : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hWW,
      Matrix.one_mulVec]
  have hform : v ⬝ᵥ (spinBond ℓ x y *ᵥ v) =
      (W *ᵥ v) ⬝ᵥ (Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotBond ℓ x y) *ᵥ
        (W *ᵥ v)) := by
    rw [← hB, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  let u : ((X × Fin ℓ) → Bool) → ℝ := fun c => (W *ᵥ v) (configEquiv ℓ c)
  have hu1 : u ⬝ᵥ u = (W *ᵥ v) ⬝ᵥ (W *ᵥ v) :=
    (configEquiv (X := X) ℓ).sum_comp fun c => (W *ᵥ v) c * (W *ᵥ v) c
  have hu2 : u ⬝ᵥ (slotBond ℓ x y *ᵥ u) =
      (W *ᵥ v) ⬝ᵥ (Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotBond ℓ x y) *ᵥ
        (W *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← (configEquiv (X := X) ℓ).sum_comp]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    rw [← (configEquiv (X := X) ℓ).sum_comp]
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [hform, ← hu2, ← hnorm, ← hu1]
  exact slotBond_form_le ℓ x y u

end HeisenbergDyson.LeeYang
