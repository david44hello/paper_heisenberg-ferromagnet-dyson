-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TiltGibbs

/-!
# The law of a Hermitian matrix in a state

A positive matrix `A` and a Hermitian matrix `D` give a probability on the eigenvalues of `D`. The mean of
`exp (z D)` in the state of `A` is the exponential sum of this probability.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder

namespace HeisenbergDyson.Tilt

open private exp_conj_unitary from HeisenbergDyson.SpinRotation

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The exponential of a matrix in its eigenbasis. -/
lemma exp_smul_spectral {D U : Matrix I I ℂ} {lam : I → ℝ} (hUU : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1)
    (hD : D = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) (z : ℂ) :
    NormedSpace.exp (z • D) = U * Matrix.diagonal (fun i => Complex.exp ((lam i : ℂ) * z)) * Uᴴ := by
  have harg : z • D = U * Matrix.diagonal (fun i => (lam i : ℂ) * z) * Uᴴ := by
    rw [hD, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
    funext i
    simp [mul_comm]
  rw [harg, ← exp_conj_unitary hUU hU'U, exp_diagonal]

/-- The square of a matrix in its eigenbasis. -/
lemma sq_spectral {D U : Matrix I I ℂ} {lam : I → ℝ} (hU'U : Uᴴ * U = 1)
    (hD : D = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) :
    D * D = U * Matrix.diagonal (fun i => (lam i : ℂ) * lam i) * Uᴴ := by
  rw [← Matrix.diagonal_mul_diagonal]
  calc D * D = U * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
        conv_lhs => rw [hD]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU'U, mul_one]; simp only [Matrix.mul_assoc]

/-- The trace of a function of `D` against `A`, in the eigenbasis of `D`. -/
lemma trace_spectral (A U : Matrix I I ℂ) (g : I → ℂ) :
    (U * Matrix.diagonal g * Uᴴ * A).trace = ∑ i, g i * (Uᴴ * A * U) i i := by
  rw [trace_conj_mul]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- **The law of `D` in the state of `A`.** -/
theorem exists_law {A D : Matrix I I ℂ} (hA : A.PosSemidef) (hZ : 0 < A.trace.re)
    (hD : D.IsHermitian) {B : ℝ}
    (hquad : ∀ w : I → ℂ, |(star w ⬝ᵥ (D *ᵥ w)).re| ≤ B * (star w ⬝ᵥ w).re) :
    ∃ p lam : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, |lam i| ≤ B) ∧
      (∀ z : ℂ, (NormedSpace.exp (z • D) * A).trace =
        A.trace * ∑ i, (p i : ℂ) * Complex.exp ((lam i : ℂ) * z)) ∧
      (D * D * A).trace = A.trace * ((∑ i, p i * lam i ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U, lam, hUU, hU'U, hspec⟩ := hermitian_spectral hD
  have hW : (Uᴴ * A * U).PosSemidef := posSemidef_conj hA
  have hZre : A.trace = (A.trace.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hermitian_trace_im hA.1)
  have hZne : (A.trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ.ne'
  have hWi : ∀ i, (Uᴴ * A * U) i i = A.trace * (((Uᴴ * A * U) i i).re / A.trace.re : ℝ) := by
    intro i
    rw [hZre, Complex.ofReal_div, Complex.ofReal_re, mul_div_cancel₀ _ hZne]
    exact Complex.ext rfl (by
      rw [Complex.ofReal_im]; exact (posSemidef_diag_re_nonneg_and_im_zero hW i).2)
  have hsum : ∑ i, ((Uᴴ * A * U) i i).re = A.trace.re := by
    have h := congrArg Complex.re (trace_spectral A U (fun _ => 1))
    rw [Matrix.diagonal_one, mul_one, hUU, one_mul] at h
    simpa using h.symm
  refine ⟨fun i => ((Uᴴ * A * U) i i).re / A.trace.re, lam, fun i => ?_, ?_,
    eigenvalue_abs_le_of_quad_bound hU'U hspec hquad, fun z => ?_, ?_⟩
  · exact div_nonneg (posSemidef_diag_re_nonneg_and_im_zero hW i).1 hZ.le
  · rw [← Finset.sum_div, hsum, div_self hZ.ne']
  · rw [exp_smul_spectral hUU hU'U hspec, trace_spectral, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hWi i]
    ring
  · rw [sq_spectral hU'U hspec, trace_spectral, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hWi i]
    push_cast
    ring

end HeisenbergDyson.Tilt
