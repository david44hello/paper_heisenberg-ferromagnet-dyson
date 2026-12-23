-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PartitionBridge

@[expose] public section

/-!
# The global spin flip

Reversing the levels `k ↦ ℓ - k` on every site is the rotation by `π` about the first spin axis. It
fixes every `S_x · S_y` and changes the sign of the total third component. So the partition function
of an isotropic Hamiltonian is even in the field.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator

namespace HeisenbergDyson

variable {X : Type} [Fintype X]

/-- Reversing the levels on every site. -/
def flip (X : Type) (ℓ : ℕ) : (X → Fin (ℓ + 1)) ≃ (X → Fin (ℓ + 1)) :=
  Equiv.piCongrRight fun _ => Fin.revPerm

lemma flip_apply (ℓ : ℕ) (σ : X → Fin (ℓ + 1)) (x : X) : flip X ℓ σ x = (σ x).rev := rfl

lemma atSite_flip {ℓ : ℕ} (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    (atSite x A).submatrix (flip X ℓ) (flip X ℓ) =
      atSite x (A.submatrix Fin.rev Fin.rev) := by
  ext σ τ
  rw [Matrix.submatrix_apply, atSite, atSite]
  simp only [flip_apply, Fin.rev_inj, Matrix.submatrix_apply]

lemma spinRaise_flip (ℓ : ℕ) : (spinRaise ℓ).submatrix Fin.rev Fin.rev = (spinRaise ℓ)ᴴ := by
  ext m k
  rw [Matrix.submatrix_apply, Matrix.conjTranspose_apply, spinRaise, spinRaise]
  have hm := m.isLt
  have hk := k.isLt
  have h1 : (m.rev.val = k.rev.val + 1) ↔ (k.val = m.val + 1) := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  simp only [h1]
  split_ifs with h
  · have h2 : ((k.rev.val : ℕ) : ℝ) = ℓ - k.val := by
      have : k.rev.val + k.val = ℓ := by rw [Fin.val_rev]; omega
      have h3 : ((k.rev.val : ℕ) : ℝ) + k.val = ℓ := by exact_mod_cast this
      linarith
    have h4 : ((k.val : ℕ) : ℝ) = m.val + 1 := by exact_mod_cast h
    rw [h2, h4, Complex.star_def, Complex.conj_ofReal]
    congr 2
    ring
  · simp

lemma spin3_flip (ℓ : ℕ) : (spin3 ℓ).submatrix Fin.rev Fin.rev = -spin3 ℓ := by
  ext m k
  rw [Matrix.submatrix_apply, Matrix.neg_apply, spin3, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [Fin.rev_inj]
  split_ifs with h
  · have : m.rev.val + m.val = ℓ := by
      have := m.isLt
      rw [Fin.val_rev]
      omega
    have h3 : ((m.rev.val : ℕ) : ℂ) + m.val = ℓ := by exact_mod_cast this
    linear_combination h3
  · simp

/-- The signs of the three components under the flip. -/
def flipSign : Fin 3 → ℂ := ![1, -1, -1]

lemma flipSign_mul (a : Fin 3) : flipSign a * flipSign a = 1 := by
  fin_cases a <;> simp [flipSign]

lemma spinMatrix_flip (ℓ : ℕ) (a : Fin 3) :
    (spinMatrix ℓ a).submatrix Fin.rev Fin.rev = flipSign a • spinMatrix ℓ a := by
  have h1 := spinRaise_flip ℓ
  have h2 : ((spinRaise ℓ)ᴴ).submatrix Fin.rev Fin.rev = spinRaise ℓ := by
    rw [← h1]
    ext m k
    simp
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)).submatrix Fin.rev Fin.rev =
      (1 : ℂ) • ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))
    change (1 / 2 : ℂ) • ((spinRaise ℓ).submatrix Fin.rev Fin.rev +
      ((spinRaise ℓ)ᴴ).submatrix Fin.rev Fin.rev) = _
    rw [h1, h2, one_smul, add_comm ((spinRaise ℓ)ᴴ)]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)).submatrix Fin.rev Fin.rev =
      (-1 : ℂ) • ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))
    change (1 / (2 * Complex.I) : ℂ) • ((spinRaise ℓ).submatrix Fin.rev Fin.rev -
      ((spinRaise ℓ)ᴴ).submatrix Fin.rev Fin.rev) = _
    rw [h1, h2]
    module
  · change (spin3 ℓ).submatrix Fin.rev Fin.rev = (-1 : ℂ) • spin3 ℓ
    rw [spin3_flip, neg_one_smul]

theorem spinDot_flip (ℓ : ℕ) (x y : X) :
    (spinDot ℓ x y).submatrix (flip X ℓ) (flip X ℓ) = spinDot ℓ x y := by
  have h1 : (spinDot ℓ x y).submatrix (flip X ℓ) (flip X ℓ) = ∑ a : Fin 3,
      (atSite x (spinMatrix ℓ a) * atSite y (spinMatrix ℓ a)).submatrix (flip X ℓ) (flip X ℓ) := by
    ext σ τ
    simp only [spinDot, Matrix.submatrix_apply, Matrix.sum_apply]
  rw [h1, spinDot]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Matrix.submatrix_mul_equiv _ _ _ (flip X ℓ), atSite_flip, atSite_flip, spinMatrix_flip,
    LeeYang.atSite_smul, LeeYang.atSite_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    flipSign_mul, one_smul]

theorem totalSpin_flip (ℓ : ℕ) :
    (totalSpin ℓ 2 : Observable X ℓ).submatrix (flip X ℓ) (flip X ℓ) = -totalSpin ℓ 2 := by
  have h1 : (totalSpin ℓ 2 : Observable X ℓ).submatrix (flip X ℓ) (flip X ℓ) =
      ∑ x : X, (atSite x (spinMatrix ℓ 2)).submatrix (flip X ℓ) (flip X ℓ) := by
    ext σ τ
    simp only [totalSpin, Matrix.submatrix_apply, Matrix.sum_apply]
  have h2 : flipSign 2 = -1 := rfl
  rw [h1, totalSpin, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [atSite_flip, spinMatrix_flip, LeeYang.atSite_smul, h2, neg_one_smul]

/-- **Evenness in the field.** -/
theorem partitionFunction_neg {ℓ : ℕ} (H : Observable X ℓ)
    (hH : H.submatrix (flip X ℓ) (flip X ℓ) = H) (β : ℝ) (h : ℂ) :
    partitionFunction H β (-h) = partitionFunction H β h := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (flip X ℓ).symm
  have hφ (A : Observable X ℓ) : φ A = A.submatrix (flip X ℓ) (flip X ℓ) := rfl
  have hcont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have h1 : φ (-(β : ℂ) • (H - h • totalSpin ℓ 2)) = -(β : ℂ) • (H - (-h) • totalSpin ℓ 2) := by
    rw [map_smul, map_sub, map_smul, hφ, hφ, hH, totalSpin_flip, smul_neg, neg_smul h]
  have h2 : φ (NormedSpace.exp (-(β : ℂ) • (H - h • totalSpin ℓ 2))) =
      NormedSpace.exp (φ (-(β : ℂ) • (H - h • totalSpin ℓ 2))) := NormedSpace.map_exp φ hcont _
  unfold partitionFunction
  rw [← h1, ← h2, hφ]
  generalize NormedSpace.exp (-(β : ℂ) • (H - h • totalSpin ℓ 2)) = E
  exact (flip X ℓ).sum_comp fun k => E k k

end HeisenbergDyson
