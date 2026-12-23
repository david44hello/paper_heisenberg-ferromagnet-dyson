-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.GoldenThompson

/-!
# The trace of the exponential of a matrix with an imaginary part

For Hermitian matrices `A` and `B` the trace of `exp (A + i B)` is at most the trace of `exp A` in
absolute value.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter Topology

namespace HeisenbergDyson

open private norm_trace_pow_two_mul_le tendsto_re_trace_exp_div_mul_exp_div_pow_two from
  HeisenbergDyson.GoldenThompson

/-- One step: the `2 m`-th power of `exp (Q / m)` against the `m`-th power of the product. -/
private lemma trace_exp_step {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ} (h : Qᴴ = P) (k : ℕ) :
    ‖(NormedSpace.exp ((2 : ℝ) • Q)).trace‖ ≤
      (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • P) *
        NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • Q)) ^ (2 ^ k)).trace).re := by
  have h1 := norm_trace_pow_two_mul_le (NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • Q))
    (m := 2 ^ k) (by positivity)
  have h2 : (NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • Q)) ^ (2 * 2 ^ k) =
      NormedSpace.exp ((2 : ℝ) • Q) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have h3 : (NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • Q))ᴴ = NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • P) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, h, star_trivial]
  rw [h2, h3] at h1
  exact h1

/-- **An imaginary part lowers the trace of the exponential.** -/
theorem trace_exp_imaginary {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖(NormedSpace.exp (A + Complex.I • B)).trace‖ ≤ (NormedSpace.exp A).trace.re := by
  set P : Matrix ι ι ℂ := (2 : ℝ)⁻¹ • (A - Complex.I • B) with hP
  set Q : Matrix ι ι ℂ := (2 : ℝ)⁻¹ • (A + Complex.I • B) with hQ
  have h1 : Qᴴ = P := by
    rw [hQ, hP, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hA.eq, hB.eq, star_trivial, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have h2 : (2 : ℝ) • Q = A + Complex.I • B := by
    rw [hQ, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have h3 : P + Q = A := by
    rw [hP, hQ, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul]
    push_cast
    ring
  have h4 := tendsto_re_trace_exp_div_mul_exp_div_pow_two P Q
  rw [h3] at h4
  refine ge_of_tendsto' h4 fun k => ?_
  have h5 := trace_exp_step h1 k
  rwa [h2] at h5

/-- A multiple of the identity in the exponent. -/
theorem trace_exp_add_const {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (r : ℝ) :
    (NormedSpace.exp (A + (r : ℂ) • 1)).trace = (Real.exp r : ℂ) * (NormedSpace.exp A).trace := by
  have h1 : Commute A ((r : ℂ) • 1) := (Commute.one_right A).smul_right _
  have h2 : NormedSpace.exp ((r : ℂ) • (1 : Matrix ι ι ℂ)) = (Real.exp r : ℂ) • 1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    rw [Pi.coe_exp]
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [Matrix.exp_add_of_commute _ _ h1, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul]

end HeisenbergDyson
