-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SlotTrace

@[expose] public section

/-!
# The outcomes of the commuting spins in one direction

In a state with a positive density the components `S_x^i`, `x ∈ X`, for a fixed `i` commute; their
joint outcomes have a probability distribution on the configurations.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg

namespace HeisenbergDyson

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- The third spin component of the configuration `k` at the site `x`. -/
def level (k : X → Fin (ℓ + 1)) (x : X) : ℝ := ((k x).val : ℝ) - (ℓ : ℝ) / 2

lemma abs_level_le (k : X → Fin (ℓ + 1)) (x : X) : |level k x| ≤ (ℓ : ℝ) / 2 := by
  have h2 : ((k x).val : ℝ) ≤ ℓ := by exact_mod_cast Nat.lt_succ_iff.1 (k x).isLt
  have h3 : (0 : ℝ) ≤ (k x).val := Nat.cast_nonneg _
  rw [level, abs_le]
  constructor <;> linarith

private lemma atSite_three (x : X) :
    atSite x (spinMatrix ℓ 2) = Matrix.diagonal fun k : X → Fin (ℓ + 1) => (level k x : ℂ) := by
  ext σ τ
  change atSite x (spin3 ℓ) σ τ = _
  rw [atSite, Matrix.diagonal_apply, spin3, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h
    simp [level]
  · rw [if_neg h]
    by_cases h1 : ∀ y, y ≠ x → σ y = τ y
    · rw [if_pos h1, if_neg]
      intro h2
      refine h (funext fun y => ?_)
      by_cases hy : y = x
      · rw [hy, h2]
      · exact h1 y hy
    · rw [if_neg h1]

/-- The components `i` of all spins are diagonal in one orthonormal basis. -/
private lemma exists_diagonal (i : Fin 3) : ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    ∀ x : X, U * atSite x (spinMatrix ℓ i) * Uᴴ =
      Matrix.diagonal fun k : X → Fin (ℓ + 1) => (level k x : ℂ) := by
  obtain ⟨U, h1, h2, h3, -⟩ := exists_axes X ℓ
  have h0 (x : X) : U * atSite x (spinMatrix ℓ 0) * Uᴴ = atSite x (spinMatrix ℓ 2) := h3 x 2
  have h4 (x : X) : U * atSite x (spinMatrix ℓ 1) * Uᴴ = atSite x (spinMatrix ℓ 0) := h3 x 0
  fin_cases i
  · exact ⟨U, h1, h2, fun x => (h0 x).trans (atSite_three x)⟩
  · refine ⟨U * U, ?_, ?_, fun x => ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, h1, Matrix.one_mul, h1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, h2, Matrix.one_mul, h2]
    · refine Eq.trans ?_ ((h0 x).trans (atSite_three x))
      rw [← h4 x, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rfl
  · exact ⟨1, by simp, by simp, fun x => by simpa using atSite_three x⟩

/-- The trace of a function of the components against a density, in the basis of the outcomes. -/
private lemma mean_diagonal {G O U : Observable X ℓ} (hG : G.PosSemidef) (h2 : Uᴴ * U = 1)
    {F : (X → Fin (ℓ + 1)) → ℝ} (hO : U * O * Uᴴ = Matrix.diagonal fun k => (F k : ℂ)) :
    spinMean G O = ∑ k, ((U * G * Uᴴ) k k).re / G.trace.re * F k := by
  have h3 : G.trace = (G.trace.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.le_def.1 hG.trace_nonneg).2.symm)
  have h4 : (O * G).trace = ((Matrix.diagonal fun k => (F k : ℂ)) * (U * G * Uᴴ)).trace := by
    rw [← hO]
    calc (O * G).trace = (Uᴴ * U * O * (Uᴴ * U) * G).trace := by
          rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = (Uᴴ * (U * O * Uᴴ * (U * G))).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [spinMean, h3, Complex.div_ofReal_re, h4, Matrix.trace, Complex.re_sum, Finset.sum_div,
    Complex.ofReal_re]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  ring

/-- A linear combination of the components in the basis of the outcomes. -/
private lemma conj_sum {U : Observable X ℓ} {i : Fin 3}
    (hU : ∀ x : X, U * atSite x (spinMatrix ℓ i) * Uᴴ =
      Matrix.diagonal fun k : X → Fin (ℓ + 1) => (level k x : ℂ)) (A : Finset X) (f : X → ℝ) :
    U * (∑ x ∈ A, (f x : ℂ) • atSite x (spinMatrix ℓ i)) * Uᴴ =
      Matrix.diagonal fun k => ((∑ x ∈ A, f x * level k x : ℝ) : ℂ) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hU]
  ext σ τ
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h
    simp [Matrix.smul_apply]
  · simp [Matrix.smul_apply, h]

/-- **The joint law of the components `i` of all spins** in a state with a positive density. -/
theorem outcomes {G : Observable X ℓ} (hG : G.PosSemidef) (h0 : 0 < G.trace.re) (i : Fin 3) :
    ∃ p : (X → Fin (ℓ + 1)) → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      (∀ A : Finset X, spinMean G ((∑ x ∈ A, atSite x (spinMatrix ℓ i)) ^ 2) =
        ∑ k, p k * (∑ x ∈ A, level k x) ^ 2) ∧
      ∀ (f : X → ℝ) (s : ℝ), spinMean G
        (NormedSpace.exp ((s : ℂ) • ∑ x, (f x : ℂ) • atSite x (spinMatrix ℓ i))) =
          ∑ k, p k * Real.exp (s * ∑ x, f x * level k x) := by
  obtain ⟨U, h1, h2, hU⟩ := exists_diagonal (X := X) (ℓ := ℓ) i
  let Q : (Observable X ℓ)ˣ := ⟨U, Uᴴ, h1, h2⟩
  have hQ (A : Observable X ℓ) : (Q : Observable X ℓ) * A * ((Q⁻¹ : (Observable X ℓ)ˣ) :
      Observable X ℓ) = U * A * Uᴴ := rfl
  have hG' : (U * G * Uᴴ).PosSemidef := hG.mul_mul_conjTranspose_same U
  have htr : (U * G * Uᴴ).trace = G.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨fun k => ((U * G * Uᴴ) k k).re / G.trace.re, fun k => ?_, ?_, fun A => ?_, fun f s => ?_⟩
  · exact div_nonneg (Complex.le_def.1 (hG'.diag_nonneg (i := k))).1 h0.le
  · rw [← Finset.sum_div, ← Complex.re_sum]
    change (U * G * Uᴴ).trace.re / _ = 1
    rw [htr, div_self h0.ne']
  · refine mean_diagonal hG h2 (F := fun k => (∑ x ∈ A, level k x) ^ 2) ?_
    have h3 := conj_sum hU A (fun _ => 1)
    simp only [Complex.ofReal_one, one_smul, one_mul] at h3
    rw [← hQ, ← Units.conj_pow, hQ, h3, Matrix.diagonal_pow]
    congr 1
    funext k
    simp
  · refine mean_diagonal hG h2 (F := fun k => Real.exp (s * ∑ x, f x * level k x)) ?_
    rw [← hQ, ← Matrix.exp_units_conj, hQ, Matrix.mul_smul, Matrix.smul_mul, conj_sum hU,
      ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext k
    rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.exp_eq_exp_ℂ,
      Complex.ofReal_exp]

end HeisenbergDyson
