-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The trace of the exponential is monotone in the Loewner order

For real symmetric matrices `A ≤ B` one has `tr (exp A) ≤ tr (exp B)`. In the eigenbases of the two
matrices the squared overlaps are doubly stochastic, and Jensen's inequality for `exp` does the rest.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator

namespace HeisenbergDyson.TraceExp

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An orthogonal diagonalization of a real symmetric matrix. -/
lemma exists_diagonalization {A : Matrix I I ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix I I ℝ) (a : I → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      A = U * Matrix.diagonal a * Uᵀ := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  refine ⟨(hH.eigenvectorUnitary : Matrix I I ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    conv_lhs => rw [this]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl

lemma exp_diagonalized {U : Matrix I I ℝ} (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) (a : I → ℝ) :
    NormedSpace.exp (U * Matrix.diagonal a * Uᵀ) =
      U * Matrix.diagonal (fun i => Real.exp (a i)) * Uᵀ := by
  let u : (Matrix I I ℝ)ˣ := ⟨U, Uᵀ, hU, hU'⟩
  have h := Matrix.exp_units_conj u (Matrix.diagonal a)
  rw [Matrix.exp_diagonal] at h
  change NormedSpace.exp (U * Matrix.diagonal a * Uᵀ) = _ at h
  rw [h]
  change U * Matrix.diagonal (NormedSpace.exp a) * Uᵀ = _
  congr 3
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

lemma trace_exp_eq {U : Matrix I I ℝ} (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) (a : I → ℝ) :
    (NormedSpace.exp (U * Matrix.diagonal a * Uᵀ)).trace = ∑ i, Real.exp (a i) := by
  rw [exp_diagonalized hU hU', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **Monotonicity of `tr exp`.** -/
theorem trace_exp_mono {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hAB : ∀ v : I → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) :
    (NormedSpace.exp A).trace ≤ (NormedSpace.exp B).trace := by
  obtain ⟨U, a, hU, hU', rfl⟩ := exists_diagonalization hA
  obtain ⟨V, b, hV, hV', rfl⟩ := exists_diagonalization hB
  rw [trace_exp_eq hU hU', trace_exp_eq hV hV']
  let O : Matrix I I ℝ := Uᵀ * V
  have hO : O * Oᵀ = 1 := by
    calc O * Oᵀ = Uᵀ * (V * Vᵀ) * U := by
          simp only [O, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU']
  have hO' : Oᵀ * O = 1 := by
    calc Oᵀ * O = Vᵀ * (U * Uᵀ) * V := by
          simp only [O, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hV']
  have hrow (i : I) : ∑ j, O i j ^ 2 = 1 := by
    have := congrFun (congrFun hO i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, sq]
  have hcol (j : I) : ∑ i, O i j ^ 2 = 1 := by
    have := congrFun (congrFun hO' j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
  -- the quadratic forms on the column `i` of `U`
  have hform (W : Matrix I I ℝ) (w : I → ℝ) (i : I) :
      (fun x => U x i) ⬝ᵥ ((W * Matrix.diagonal w * Wᵀ) *ᵥ fun x => U x i) =
        ∑ j, (Uᵀ * W) i j ^ 2 * w j := by
    have h1 : (fun x => U x i) ⬝ᵥ ((W * Matrix.diagonal w * Wᵀ) *ᵥ fun x => U x i) =
        (Uᵀ * (W * Matrix.diagonal w * Wᵀ) * U) i i := by
      rw [Matrix.mul_assoc Uᵀ _ U, Matrix.mul_apply]
      rfl
    have h2 : Uᵀ * (W * Matrix.diagonal w * Wᵀ) * U =
        (Uᵀ * W) * Matrix.diagonal w * (Uᵀ * W)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hle (i : I) : a i ≤ ∑ j, O i j ^ 2 * b j := by
    have h := hAB fun x => U x i
    rw [hform U a i, hform V b i, hU'] at h
    have h1 : ∑ j, (1 : Matrix I I ℝ) i j ^ 2 * a j = a i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
      · simp
    rwa [h1] at h
  have hjensen (i : I) : Real.exp (a i) ≤ ∑ j, O i j ^ 2 * Real.exp (b j) := by
    refine (Real.exp_le_exp.mpr (hle i)).trans ?_
    have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun j => O i j ^ 2) (p := b)
      (fun j _ => sq_nonneg _) (hrow i) (fun j _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using h
  refine (Finset.sum_le_sum fun i _ => hjensen i).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, hcol, one_mul]

end HeisenbergDyson.TraceExp
