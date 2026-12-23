-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PulseZerosTensor

@[expose] public section

/-!
# Independent copies

A coloring of `W ≃ V × J` is a family of colorings of `V`, one for each copy in `J`. The product of one
matrix in each copy is a matrix on the colorings of `W`; products, traces and exponentials are taken copy
by copy. A sum over all choices of a product with one factor for each index is the product of the sums.
-/

noncomputable section
open scoped BigOperators Matrix
open OAI.Heisenberg.TensorMatrix

namespace HeisenbergDyson.Replica

variable {J V W α β R : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype W]
  [DecidableEq W] [Fintype α] [DecidableEq α] [CommSemiring R]

/-- A configuration on all copies is one configuration for each copy. -/
def curry (e : V × J ≃ W) (α : Type*) : (W → α) ≃ (J → V → α) where
  toFun σ a v := σ (e (v, a))
  invFun p w := p (e.symm w).2 (e.symm w).1
  left_inv σ := by funext w; simp
  right_inv p := by funext a v; simp

/-- The product of one matrix in each copy. -/
def spread (e : V × J ≃ W) (M : J → Matrix (V → α) (V → α) R) : Matrix (W → α) (W → α) R :=
  (tensor M).submatrix (curry e α) (curry e α)

/-- The matrix `A` in the copy `a`. -/
def place (e : V × J ≃ W) (a : J) (A : Matrix (V → α) (V → α) R) : Matrix (W → α) (W → α) R :=
  (onsite a A).submatrix (curry e α) (curry e α)

omit [DecidableEq J] [DecidableEq V] [DecidableEq W] [Fintype α] [DecidableEq α] in
/-- A product over all sites, copy by copy. -/
lemma tensor_curry (e : V × J ≃ W) (F : W → Matrix α β R) :
    tensor F = (tensor fun a : J => tensor fun v : V => F (e (v, a))).submatrix
      (curry e α) (curry e β) := by
  ext σ τ
  simp only [tensor, Matrix.submatrix_apply, curry, Equiv.coe_fn_mk]
  rw [← e.prod_comp, Fintype.prod_prod_type_right]

lemma spread_mul (e : V × J ≃ W) (M N : J → Matrix (V → α) (V → α) R) :
    spread e M * spread e N = spread e fun a => M a * N a := by
  rw [spread, spread, Matrix.submatrix_mul_equiv, tensor_mul, spread]

omit [Fintype α] [DecidableEq J] in
lemma spread_one (e : V × J ≃ W) :
    spread e (fun _ => (1 : Matrix (V → α) (V → α) R)) = 1 := by
  rw [spread, tensor_one, Matrix.submatrix_one_equiv]

omit [DecidableEq α] in
lemma spread_trace (e : V × J ≃ W) (M : J → Matrix (V → α) (V → α) R) :
    (spread e M).trace = ∏ a, (M a).trace := by
  rw [← tensor_trace]
  simp only [Matrix.trace, Matrix.diag, spread, Matrix.submatrix_apply]
  exact (curry e α).sum_comp fun p => tensor M p p

/-- Ordered products are taken copy by copy. -/
lemma spread_ofFn (e : V × J ≃ W) {k : ℕ} (M : Fin k → J → Matrix (V → α) (V → α) R) :
    (List.ofFn fun u => spread e (M u)).prod = spread e fun a => (List.ofFn fun u => M u a).prod := by
  induction k with
  | zero => simp [spread_one]
  | succ k ih => simp only [List.ofFn_succ, List.prod_cons, ih, spread_mul]

omit [Fintype α] in
lemma place_eq (e : V × J ≃ W) (a : J) (A : Matrix (V → α) (V → α) R) :
    place e a A = spread e (Function.update (fun _ => 1) a A) := rfl

omit [Fintype α] in
/-- One site of one copy. -/
lemma place_onsite (e : V × J ≃ W) (a : J) (v : V) (M : Matrix α α R) :
    place e a (onsite v M) = onsite (e (v, a)) M := by
  rw [place_eq, spread, onsite, onsite, tensor_curry e]
  congr 2
  funext b
  by_cases hb : b = a
  · subst hb
    rw [Function.update_self]
    congr 1
    funext u
    by_cases hu : u = v
    · subst hu; simp only [Function.update_self]
    · have h : e (u, b) ≠ e (v, b) := fun h => hu (congrArg Prod.fst (e.injective h))
      rw [Function.update_of_ne hu, Function.update_of_ne h]
  · rw [Function.update_of_ne hb, ← tensor_one]
    congr 1
    funext u
    have h : e (u, b) ≠ e (v, a) := fun h => hb (congrArg Prod.snd (e.injective h))
    rw [Function.update_of_ne h]

/-- The matrices of one copy, as an algebra homomorphism. -/
def placeHom (e : V × J ≃ W) (a : J) :
    Matrix (V → α) (V → α) R →ₐ[R] Matrix (W → α) (W → α) R :=
  AlgHom.ofLinearMap
    { toFun := place e a
      map_add' := fun A B => by rw [place, local_add]; rfl
      map_smul' := fun c A => by rw [place, local_smul]; rfl }
    (by
      change place e a 1 = 1
      rw [place, local_one, Matrix.submatrix_one_equiv])
    (fun A B => by
      change place e a (A * B) = place e a A * place e a B
      rw [place, place, place, Matrix.submatrix_mul_equiv, local_mul])

lemma placeHom_apply (e : V × J ≃ W) (a : J) (A : Matrix (V → α) (V → α) R) :
    placeHom e a A = place e a A := rfl

lemma place_mul_spread (e : V × J ≃ W) (a : J) (A : Matrix (V → α) (V → α) R)
    (B : J → Matrix (V → α) (V → α) R) (hB : B a = 1) :
    place e a A * spread e B = spread e (Function.update B a A) := by
  rw [place_eq, spread_mul]
  congr 1
  funext b
  by_cases h : b = a
  · subst h; simp [hB]
  · simp [h]

lemma place_commute (e : V × J ≃ W) {a b : J} (h : a ≠ b) (A B : Matrix (V → α) (V → α) R) :
    Commute (place e a A) (place e b B) := by
  change _ * _ = _ * _
  rw [place, place, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    (local_commute h A B).eq]

/-! ### Exponentials -/

open scoped Matrix.Norms.Operator in
lemma place_exp (e : V × J ≃ W) (a : J) (A : Matrix (V → α) (V → α) ℂ) :
    NormedSpace.exp (place e a A) = place e a (NormedSpace.exp A) := by
  have h : Continuous (placeHom (α := α) (R := ℂ) e a) :=
    LinearMap.continuous_of_finiteDimensional (placeHom (α := α) (R := ℂ) e a).toLinearMap
  exact (NormedSpace.map_exp (placeHom e a) h A).symm

lemma exp_sum_place_finset (e : V × J ≃ W) (A : J → Matrix (V → α) (V → α) ℂ) (s : Finset J) :
    NormedSpace.exp (∑ a ∈ s, place e a (A a)) =
      spread e fun a => if a ∈ s then NormedSpace.exp (A a) else 1 := by
  induction s using Finset.induction_on with
  | empty => simp [spread_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.exp_add_of_commute, ih, place_exp,
      place_mul_spread _ _ _ _ (by simp [ha])]
    · congr 1
      funext b
      by_cases h : b = a
      · subst h; simp
      · simp [h]
    · refine Commute.sum_right _ _ _ fun b hb => place_commute e ?_ _ _
      rintro rfl
      exact ha hb

/-- **The exponential of a sum over the copies** is the product of the exponentials. -/
theorem exp_sum_place (e : V × J ≃ W) (A : J → Matrix (V → α) (V → α) ℂ) :
    NormedSpace.exp (∑ a, place e a (A a)) = spread e fun a => NormedSpace.exp (A a) := by
  rw [exp_sum_place_finset]
  simp

/-! ### Sums over all choices -/

/-- The sum over all choices of an ordered product. -/
lemma sum_ofFn_prod {S γ : Type*} [Semiring S] [Fintype γ] {k : ℕ} (A : Fin k → γ → S) :
    ∑ σ : Fin k → γ, (List.ofFn fun u => A u (σ u)).prod = (List.ofFn fun u => ∑ s, A u s).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => γ).sum_comp, Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [ih fun u => A u.succ]

lemma ofFn_prod_const {S : Type*} [Monoid S] (k : ℕ) (A : S) :
    (List.ofFn fun _ : Fin k => A).prod = A ^ k := by
  rw [List.ofFn_const, List.prod_replicate]

lemma ofFn_prod_smul {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S] {k : ℕ} (c : K)
    (F : Fin k → S) : (List.ofFn fun u => c • F u).prod = c ^ k • (List.ofFn F).prod := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.ofFn_succ, List.prod_cons, ih, pow_succ', smul_mul_smul_comm]

/-- **The mean over all choices** of an ordered product of independent factors. -/
theorem mean_ofFn_prod {S γ : Type*} [Ring S] [Algebra ℂ S] [Fintype γ] {k : ℕ}
    (A : Fin k → γ → S) :
    ((Fintype.card (Fin k → γ) : ℂ))⁻¹ • ∑ σ : Fin k → γ, (List.ofFn fun u => A u (σ u)).prod =
      (List.ofFn fun u => ((Fintype.card γ : ℂ))⁻¹ • ∑ s, A u s).prod := by
  rw [sum_ofFn_prod, ofFn_prod_smul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

end HeisenbergDyson.Replica
