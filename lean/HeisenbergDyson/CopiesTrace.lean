-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Equilibrium

@[expose] public section

/-!
# The trace on independent copies

Matrices that act on different copies of the sites commute, and the trace of the exponential of their sum
is the product of the traces.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergDyson.Entropy

namespace HeisenbergDyson

open HeisenbergDyson.Entropy (trace_exp_isHermitian_pos trace_exp_isHermitian)

variable {X : Type} [Fintype X] {ℓ j : ℕ}

/-- A configuration on `j` copies is one configuration for each copy. -/
def copyConf (X : Type) (ℓ j : ℕ) : (X × Fin j → Fin (ℓ + 1)) ≃ (Fin j → X → Fin (ℓ + 1)) where
  toFun σ a x := σ (x, a)
  invFun σ p := σ p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of one matrix in each copy. -/
def copyProd (E : Fin j → Observable X ℓ) : Observable (X × Fin j) ℓ :=
  fun σ τ => ∏ a, E a (copyConf X ℓ j σ a) (copyConf X ℓ j τ a)

lemma copyProd_mul (E F : Fin j → Observable X ℓ) :
    copyProd E * copyProd F = copyProd fun a => E a * F a := by
  ext σ τ
  simp only [copyProd, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rw [← (copyConf X ℓ j).sum_comp]
  exact Finset.sum_congr rfl fun ρ _ => (Finset.prod_mul_distrib).symm

lemma copyProd_trace (E : Fin j → Observable X ℓ) : (copyProd E).trace = ∏ a, (E a).trace := by
  simp only [Matrix.trace, Matrix.diag, copyProd]
  rw [Fintype.prod_sum, ← (copyConf X ℓ j).sum_comp]

lemma copyProd_one : copyProd (fun _ => 1 : Fin j → Observable X ℓ) = 1 := by
  ext σ τ
  simp only [copyProd, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ p.2) (if_neg fun h' => hp (congrFun h' p.1))

lemma placed_eq_copyProd (a : Fin j) (A : Observable X ℓ) :
    placed (fun x => (x, a)) A = copyProd (Function.update (fun _ => 1) a A) := by
  ext σ τ
  rw [copyProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
  have h1 : ∀ b ∈ Finset.univ.erase a, Function.update (fun _ => (1 : Observable X ℓ)) a A b
      (copyConf X ℓ j σ b) (copyConf X ℓ j τ b) =
        if copyConf X ℓ j σ b = copyConf X ℓ j τ b then 1 else 0 := fun b hb => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb), Matrix.one_apply]
  rw [Finset.prod_congr rfl h1, placed]
  by_cases h : ∀ p : X × Fin j, p ∉ Set.range (fun x : X => (x, a)) → σ p = τ p
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    · rfl
    · intro b hb
      refine if_pos (funext fun x => h (x, b) ?_)
      rintro ⟨y, hy⟩
      exact Finset.ne_of_mem_erase hb (congrArg Prod.snd hy).symm
  · rw [if_neg h]
    push_neg at h
    obtain ⟨⟨x, b⟩, hb, hne⟩ := h
    have hba : b ≠ a := fun e => hb ⟨x, by rw [e]⟩
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩)
      (if_neg fun e => hne (congrFun e x)), mul_zero]

/-- The matrices of one copy, as an algebra homomorphism. -/
def copyHom (a : Fin j) : Observable X ℓ →ₐ[ℂ] Observable (X × Fin j) ℓ :=
  AlgHom.ofLinearMap
    { toFun := placed fun x => (x, a)
      map_add' := fun A B => by
        ext σ τ
        simp only [placed, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun c A => by
        ext σ τ
        simp only [placed, Matrix.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    (by
      change placed (fun x => (x, a)) (1 : Observable X ℓ) = 1
      rw [placed_eq_copyProd, Function.update_eq_self_iff.2 rfl, copyProd_one])
    (fun A B => by
      change placed (fun x => (x, a)) (A * B) = placed _ A * placed _ B
      rw [placed_eq_copyProd, placed_eq_copyProd, placed_eq_copyProd, copyProd_mul]
      congr 1
      funext b
      by_cases h : b = a
      · subst h; simp only [Function.update_self]
      · simp only [Function.update_of_ne h, mul_one])

lemma copyHom_apply (a : Fin j) (A : Observable X ℓ) :
    copyHom a A = placed (fun x => (x, a)) A := rfl

open scoped Matrix.Norms.Operator in
lemma placed_exp (a : Fin j) (A : Observable X ℓ) :
    NormedSpace.exp (placed (fun x => (x, a)) A) =
      placed (fun x => (x, a)) (NormedSpace.exp A) := by
  have h : Continuous (copyHom (X := X) (ℓ := ℓ) a) :=
    LinearMap.continuous_of_finiteDimensional (copyHom a).toLinearMap
  exact (NormedSpace.map_exp (copyHom a) h A).symm

lemma placed_commute {a b : Fin j} (h : a ≠ b) (A B : Observable X ℓ) :
    Commute (placed (fun x => (x, a)) A) (placed (fun x => (x, b)) B) := by
  change _ * _ = _ * _
  rw [placed_eq_copyProd, placed_eq_copyProd, copyProd_mul, copyProd_mul]
  congr 1
  funext c
  by_cases hc : c = a
  · subst hc; simp only [Function.update_of_ne h, mul_one, one_mul]
  · simp only [Function.update_of_ne hc, mul_one, one_mul]

lemma exp_copies (B : Fin j → Observable X ℓ) :
    NormedSpace.exp (∑ a, placed (fun x => (x, a)) (B a)) =
      copyProd fun a => NormedSpace.exp (B a) := by
  have h : ∀ s : Finset (Fin j), NormedSpace.exp (∑ a ∈ s, placed (fun x => (x, a)) (B a)) =
      copyProd fun a => if a ∈ s then NormedSpace.exp (B a) else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false,
        copyProd_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.exp_add_of_commute _ _ (Commute.sum_right _ _ _ fun b hb =>
        placed_commute (fun e => ha (by rw [e]; exact hb)) _ _), ih, placed_exp,
        placed_eq_copyProd, copyProd_mul]
      congr 1
      funext b
      by_cases hb : b = a
      · subst hb; simp only [Function.update_self, if_neg ha, mul_one, Finset.mem_insert_self, if_true]
      · simp only [Function.update_of_ne hb, one_mul, Finset.mem_insert, hb, false_or]
  simpa using h Finset.univ

lemma trace_exp_pos {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : 0 < (NormedSpace.exp A).trace.re ∧ (NormedSpace.exp A).trace.im = 0 :=
  ⟨trace_exp_isHermitian_pos hA, by
    rw [trace_exp_isHermitian hA, ← Complex.ofReal_sum]
    exact Complex.ofReal_im _⟩

lemma logTr_eq {ι : Type} [Fintype ι] [inst : DecidableEq ι] (A : Matrix ι ι ℂ) :
    logTr A = Real.log (NormedSpace.exp A).trace.re := by
  unfold logTr
  congr!

/-- **The logarithm of the trace is additive over independent copies.** -/
theorem logTr_copies [Nonempty (X → Fin (ℓ + 1))] (B : Fin j → Observable X ℓ)
    (hB : ∀ a, (B a).IsHermitian) :
    logTr (∑ a, placed (fun x => (x, a)) (B a)) = ∑ a, logTr (B a) := by
  have h1 : ∀ a, (NormedSpace.exp (B a)).trace = (((NormedSpace.exp (B a)).trace.re : ℝ) : ℂ) :=
    fun a => Complex.ext rfl (trace_exp_pos (hB a)).2
  rw [logTr_eq, Finset.sum_congr rfl fun a _ => logTr_eq (B a)]
  rw [exp_copies, copyProd_trace, Finset.prod_congr rfl fun a _ => h1 a, ← Complex.ofReal_prod,
    Complex.ofReal_re, Real.log_prod fun a _ => (trace_exp_pos (hB a)).1.ne']

end HeisenbergDyson
