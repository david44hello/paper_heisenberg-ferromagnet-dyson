-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinZeros

@[expose] public section

/-!
# Traces of products of matrices with exponentials of a parameter

Such a trace is an entire function of the parameter, and complex conjugation acts on every factor.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator

namespace HeisenbergDyson.LeeYang

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma differentiable_field (a : ℂ) (B N : Matrix n n ℂ) :
    Differentiable ℂ fun ζ : ℂ => B * NormedSpace.exp ((a * ζ) • N) := by
  have h : Differentiable ℂ fun s : ℂ => NormedSpace.exp (s • N) :=
    fun s => (hasDerivAt_exp_smul_const (𝕂 := ℂ) N s).differentiableAt
  exact (h.comp (differentiable_id.const_mul a)).const_mul B

lemma differentiable_prod : ∀ {k : ℕ} (F : Fin k → ℂ → Matrix n n ℂ),
    (∀ u, Differentiable ℂ (F u)) → Differentiable ℂ fun ζ => (List.ofFn fun u => F u ζ).prod
  | 0, F, _ => by simp
  | k + 1, F, hF => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hF 0).mul (differentiable_prod (fun u => F u.succ) fun u => hF u.succ)

theorem differentiable_trace_prod {k : ℕ} (a : ℂ) (B : Fin k → Matrix n n ℂ) (N : Matrix n n ℂ) :
    Differentiable ℂ fun ζ : ℂ =>
      (List.ofFn fun u => B u * NormedSpace.exp ((a * ζ) • N)).prod.trace := by
  have h := differentiable_prod (fun u ζ => B u * NormedSpace.exp ((a * ζ) • N))
    fun u => differentiable_field a (B u) N
  exact (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)).differentiable.comp h

/-- Complex conjugation of the entries. -/
def conjEntries : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix

lemma continuous_conjEntries : Continuous (conjEntries : Matrix n n ℂ →+* Matrix n n ℂ) :=
  continuous_matrix fun i j => by
    change Continuous fun A : Matrix n n ℂ => (starRingEnd ℂ) (A i j)
    exact Complex.continuous_conj.comp (continuous_id.matrix_elem i j)

lemma conjEntries_exp (A : Matrix n n ℂ) :
    conjEntries (NormedSpace.exp A) = NormedSpace.exp (conjEntries A) :=
  NormedSpace.map_exp conjEntries continuous_conjEntries A

lemma conjEntries_ofReal (A : Matrix n n ℝ) :
    conjEntries (A.map Complex.ofReal) = A.map Complex.ofReal := by
  ext i j
  exact Complex.conj_ofReal (A i j)

theorem star_trace_prod {k : ℕ} {F G : Fin k → Matrix n n ℂ} (h : ∀ u, conjEntries (F u) = G u) :
    star (List.ofFn F).prod.trace = (List.ofFn G).prod.trace := by
  have h1 : conjEntries (List.ofFn F).prod = (List.ofFn G).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 2
    funext u
    exact h u
  rw [← h1]
  simp only [Matrix.trace, Matrix.diag_apply, star_sum]
  rfl

end HeisenbergDyson.LeeYang
