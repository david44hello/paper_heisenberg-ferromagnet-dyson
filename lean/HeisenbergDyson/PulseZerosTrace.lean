-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PulseZerosTensor

@[expose] public section

/-!
# The trace of a matrix that keeps the cone, against a field

In the basis of eigenvectors of the second spin matrix the symbol of a matrix that keeps the cone has no
zero in the open unit polydisc. By Asano contraction its trace against `z ^ (number of down spins)` has
no zero for `‖z‖ < 1`, and this is the trace against a field with positive real part.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix

namespace HeisenbergDyson.LeeYang

section Symbol
variable {V : Type*} [Fintype V]

/-! ### Complex matrices with a symbol free of zeros, as for real ones in `DiscStable` -/

def complexSymbol (A : Matrix (V → Bool) (V → Bool) ℂ) (u w : V → ℂ) : ℂ :=
  ∑ σ, ∑ τ, A σ τ * (mono u σ * mono w τ)

/-- The symbol has no zero in the open unit polydisc. -/
def ComplexDiscStable (A : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∀ u w : V → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖w i‖ < 1) → complexSymbol A u w ≠ 0

/-- The trace of `A` against `z ^ (number of down spins)`. -/
def complexTrace (A : Matrix (V → Bool) (V → Bool) ℂ) (z : ℂ) : ℂ :=
  ∑ σ, A σ σ * z ^ down σ

lemma affine2_complexSymbol (A : Matrix (V → Bool) (V → Bool) ℂ) (u w : V → ℂ) (i : V) :
    Affine2 (fun x y => complexSymbol A (Function.update u i x) (Function.update w i y)) := by
  unfold complexSymbol
  apply Affine2.sum
  intro σ
  apply Affine2.sum
  intro τ
  apply Affine2.const_mul
  convert affine2_factors (σ i) (τ i) ((∏ j ∈ Finset.univ.erase i, if σ j then 1 else u j) *
    ∏ j ∈ Finset.univ.erase i, if τ j then 1 else w j) using 3 with x y
  rw [mono_update, mono_update]
  ring

lemma sum_signs_complexSymbol (A : Matrix (V → Bool) (V → Bool) ℂ) (s : ℂ) :
    ∑ ε : V → Bool, complexSymbol A (fun i => sg (ε i) * s) (fun i => sg (ε i) * s) =
      2 ^ Fintype.card V * complexTrace A (s ^ 2) := by
  unfold complexSymbol complexTrace
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_signs]
  rw [Finset.sum_eq_single σ]
  · simp; ring
  · intro τ _ hτ
    simp [Ne.symm hτ]
  · simp

lemma complex_mixed_ne_zero {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : ComplexDiscStable A) {s : ℂ}
    (hs : ‖s‖ < 1) (U : Finset V) :
    ∀ u w : V → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖w i‖ < 1) →
      ∑ ε : V → Bool, complexSymbol A (mix U ε s u) (mix U ε s w) ≠ 0 := by
  induction U using Finset.induction_on with
  | empty =>
    intro u w hu hw
    have : ∀ ε : V → Bool, ∀ v : V → ℂ, mix ∅ ε s v = v := by
      intro ε v; funext k; simp [mix]
    simp only [this, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by simp) (hA u w hu hw)
  | insert i U hi ih =>
    intro u w hu hw
    have hupd (v : V → ℂ) (hv : ∀ i, ‖v i‖ < 1) (x : ℂ) (hx : ‖x‖ < 1) :
        ∀ k, ‖Function.update v i x k‖ < 1 := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa using hx
      · simpa [Function.update_of_ne hk] using hv k
    obtain ⟨a, b, c, d, h⟩ : Affine2 (fun x y => ∑ ε : V → Bool,
        complexSymbol A (mix U ε s (Function.update u i x)) (mix U ε s (Function.update w i y))) := by
      apply Affine2.sum
      intro ε
      simp only [← update_mix U i hi]
      exact affine2_complexSymbol A _ _ i
    have hne : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b * x + c * y + d * (x * y) ≠ 0 := by
      intro x y hx hy
      rw [← h]
      exact ih _ _ (hupd u hu x hx) (hupd w hw y hy)
    have hsum := sum_flip i (fun b ε =>
      complexSymbol A (mix U ε s (Function.update u i (sg b * s)))
        (mix U ε s (Function.update w i (sg b * s))))
      (by intro b ε c; simp only [mix_update U i hi])
    simp only [mix_insert, update_mix U i hi]
    rw [hsum]
    have e1 := h (sg true * s) (sg true * s)
    have e2 := h (sg false * s) (sg false * s)
    simp only at e1 e2
    rw [e1, e2]
    have hs2 : ‖s ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero
    have := asano hne hs2
    intro hz
    apply this
    simp only [sg, if_true, Bool.false_eq_true, if_false] at hz
    linear_combination hz

/-- If the symbol has no zero in the polydisc, the trace has no zero in the disc. -/
theorem ComplexDiscStable.trace_ne_zero {A : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : ComplexDiscStable A) {z : ℂ} (hz : ‖z‖ < 1) : complexTrace A z ≠ 0 := by
  obtain ⟨s, hs⟩ := IsSquare.exists_sq z (IsAlgClosed.isSquare z)
  have hs1 : ‖s‖ < 1 := by
    by_contra hc
    push Not at hc
    rw [hs, norm_pow] at hz
    exact absurd hz (not_lt.mpr (one_le_pow₀ hc))
  have h := complex_mixed_ne_zero hA hs1 Finset.univ 0 0 (by simp) (by simp)
  have hm : ∀ ε : V → Bool, mix Finset.univ ε s 0 = fun i => sg (ε i) * s := by
    intro ε; funext k; simp [mix]
  simp only [hm, sum_signs_complexSymbol, ← hs] at h
  exact right_ne_zero_of_mul h

end Symbol

/-! ### The trace against a field -/

variable {V : Type} [Fintype V]

/-- The product vector of the points `(1, u i)`. -/
def factors (u : V → ℂ) : V → Bool → ℂ := fun i s => if s then 1 else u i

lemma pv_factors (u : V → ℂ) : pv (factors u) = mono u := rfl

lemma complexSymbol_eq (A : Matrix (V → Bool) (V → Bool) ℂ) (u w : V → ℂ) :
    complexSymbol A u w = mono u ⬝ᵥ (A *ᵥ mono w) := by
  simp only [complexSymbol, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

lemma factors_rows (u : V → ℂ) (i : V) : factors u i ᵥ* eigenRows = point 1 (u i) := by
  funext s
  cases s <;>
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_bool, factors, eigenRows, point, if_true,
      Bool.false_eq_true, if_false] <;> ring

/-- The product of eigenvectors with weights in the disc has no zeros on the cone. -/
lemma coneStable_columns {w : V → ℂ} (hw : ∀ i, ‖w i‖ < 1) :
    ConeStable (pv fun i => eigenColumns *ᵥ factors w i) := by
  intro p hp
  rw [pv_dotProduct]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have h : p i ⬝ᵥ (eigenColumns *ᵥ factors w i) =
      (p i true + Complex.I * p i false) + (p i true - Complex.I * p i false) * w i := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, factors, eigenColumns, if_true,
      Bool.false_eq_true, if_false]
    ring
  rw [h]
  intro h0
  have h1 : ‖p i true + Complex.I * p i false‖ = ‖(p i true - Complex.I * p i false) * w i‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  have h2 : ‖(p i true - Complex.I * p i false) * w i‖ ≤ ‖p i true - Complex.I * p i false‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw i).le
  exact absurd (hp i) (not_lt.mpr (h1.trans_le h2))

lemma discStable_of_preserves {B : Matrix (V → Bool) (V → Bool) ℂ} (hB : Preserves B) :
    ComplexDiscStable (tensor (fun _ : V => eigenRows) * B * tensor (fun _ : V => eigenColumns)) := by
  intro u w hu hw
  rw [complexSymbol_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← pv_factors w,
    tensor_mulVec_pv, Matrix.dotProduct_mulVec, ← pv_factors u, pv_vecMul_tensor]
  refine hB _ (coneStable_columns hw) _ fun i => ?_
  rw [factors_rows, cone_point]
  simpa using hu i

lemma tensor_eigen (θ : ℂ) : tensor (fun _ : V => Matrix.diagonal (eigen θ)) =
    Matrix.diagonal fun σ : V → Bool =>
      Complex.exp (θ / 2) ^ Fintype.card V * Complex.exp (-θ) ^ down σ := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    have h1 (s : Bool) : eigen θ s =
        Complex.exp (θ / 2) * if s = false then Complex.exp (-θ) else 1 := by
      cases s
      · simp only [eigen, Bool.false_eq_true, if_false, if_true]
        rw [← Complex.exp_add]
        congr 1
        ring
      · simp [eigen]
    simp only [tensor, Matrix.diagonal_apply_eq, h1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    rw [Finset.prod_ite]
    simp [down]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h, tensor]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

lemma trace_field (B : Matrix (V → Bool) (V → Bool) ℂ) (θ : ℂ) :
    (B * tensor fun _ : V => NormedSpace.exp (θ • rot)).trace =
      Complex.exp (θ / 2) ^ Fintype.card V * complexTrace
        (tensor (fun _ : V => eigenRows) * B * tensor (fun _ : V => eigenColumns))
        (Complex.exp (-θ)) := by
  simp only [exp_rot, ← tensor_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, tensor_eigen]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, complexTrace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **The trace of a matrix that keeps the cone, against a field with positive real part.** -/
theorem trace_field_ne_zero {B : Matrix (V → Bool) (V → Bool) ℂ} (hB : Preserves B) {θ : ℂ}
    (hθ : 0 < θ.re) : (B * tensor fun _ : V => NormedSpace.exp (θ • rot)).trace ≠ 0 := by
  rw [trace_field]
  refine mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
    ((discStable_of_preserves hB).trace_ne_zero ?_)
  rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]
  linarith

end HeisenbergDyson.LeeYang
