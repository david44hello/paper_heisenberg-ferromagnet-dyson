-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PartitionBridge
public import HeisenbergDyson.TopEntry
public import HeisenbergDyson.TraceMonotone
public import OAI.MathematicalPhysics.Heisenberg.SpinField

@[expose] public section

/-!
# The partition polynomial at real fugacity

For `z > 0` the partition polynomial is at least one, it decreases when exchange weights are added,
it does not depend on the names of the sites, and it is a product over parts without a common bond.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal Kronecker
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor
attribute [-instance] instDecidableEqSum

namespace HeisenbergDyson.LeeYang

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The partition polynomial at a real fugacity. -/
def realPoly (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℝ) : ℝ :=
  ∑ k : X → Fin (ℓ + 1), (NormedSpace.exp (spinExchange ℓ c)) k k * z ^ deviations ℓ k

lemma partitionPoly_ofReal (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℝ) :
    partitionPoly ℓ c (z : ℂ) = (realPoly ℓ c z : ℂ) := by
  simp [partitionPoly, realPoly]

lemma spinExchange_transpose (ℓ : ℕ) (c : X → X → ℝ≥0) :
    (spinExchange ℓ c)ᵀ = spinExchange ℓ c := by
  unfold spinExchange
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with h
  · simp
  · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      spinBond_transpose ℓ h]

lemma diag_exp_pos (ℓ : ℕ) (c : X → X → ℝ≥0) (k : X → Fin (ℓ + 1)) :
    0 < (NormedSpace.exp (spinExchange ℓ c)) k k :=
  Selection.exp_diagonal_pos _ (spinExchange_transpose ℓ c) k

theorem partitionPoly_zero (ℓ : ℕ) (c : X → X → ℝ≥0) : partitionPoly ℓ c 0 = 1 := by
  have h := spin_partition_zero ℓ c
  unfold partitionPoly
  convert h using 1

theorem one_le_realPoly (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℝ} (hz : 0 ≤ z) : 1 ≤ realPoly ℓ c z := by
  have h0 : realPoly ℓ c 0 = 1 := by
    have := partitionPoly_ofReal ℓ c 0
    rw [Complex.ofReal_zero, partitionPoly_zero] at this
    exact_mod_cast this.symm
  rw [← h0]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (diag_exp_pos ℓ c k).le
  exact pow_le_pow_left₀ le_rfl hz _

/-! ### Monotonicity -/

lemma deviations_commute (ℓ : ℕ) (c : X → X → ℝ≥0) :
    Commute (spinExchange ℓ c) (Matrix.diagonal fun k => (deviations ℓ k : ℝ)) := by
  have h1 : (Matrix.diagonal fun k : X → Fin (ℓ + 1) => (deviations ℓ k : ℝ)) =
      ((Fintype.card X * ℓ : ℝ) / 2) • (1 : Matrix _ _ ℝ) -
        Matrix.diagonal (physicalMagnetization (X := X) ℓ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    congr 1
    funext k
    simp [physicalMagnetization_eq]
  rw [h1]
  exact ((Commute.one_right _).smul_right _).sub_right (spinExchange_mag ℓ c)

lemma realPoly_eq_trace (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℝ} (hz : 0 < z) :
    realPoly ℓ c z = (NormedSpace.exp (spinExchange ℓ c +
      Real.log z • Matrix.diagonal fun k => (deviations ℓ k : ℝ))).trace := by
  rw [Selection.exp_tilt _ _ _ (deviations_commute ℓ c)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, realPoly]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (Real.log z), Real.exp_nat_mul, Real.exp_log hz]

/-- More exchange lowers the partition polynomial. -/
theorem realPoly_anti (ℓ : ℕ) {c c' : X → X → ℝ≥0} (hc : ∀ x y, c x y ≤ c' x y) {z : ℝ}
    (hz : 0 < z) : realPoly ℓ c' z ≤ realPoly ℓ c z := by
  rw [realPoly_eq_trace ℓ c hz, realPoly_eq_trace ℓ c' hz]
  have hsymm (w : X → X → ℝ≥0) : (spinExchange ℓ w +
      Real.log z • Matrix.diagonal fun k => (deviations ℓ k : ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.diagonal_transpose,
      spinExchange_transpose]
  apply TraceExp.trace_exp_mono (hsymm c') (hsymm c)
  intro v
  rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  apply add_le_add _ le_rfl
  have hform (w : X → X → ℝ≥0) : v ⬝ᵥ (spinExchange ℓ w *ᵥ v) = ∑ e : X × X,
      if e.1 = e.2 then 0 else
        (w e.1 e.2 : ℝ) * (v ⬝ᵥ (spinBond ℓ e.1 e.2 *ᵥ v) - (ℓ : ℝ) ^ 2 / 4 * (v ⬝ᵥ v)) := by
    unfold spinExchange
    rw [Matrix.sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs
    · simp
    · simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul,
        dotProduct_sub, smul_eq_mul]
  rw [hform, hform]
  apply Finset.sum_le_sum
  intro e _
  split_ifs with h
  · exact le_rfl
  · have h1 := spinBond_form_le ℓ h v
    have h2 : (c e.1 e.2 : ℝ) ≤ c' e.1 e.2 := NNReal.coe_le_coe.mpr (hc _ _)
    exact mul_le_mul_of_nonpos_right h2 (by linarith)

/-! ### Renaming the sites -/

/-- Renaming the sites of a configuration. -/
def rename (ℓ : ℕ) (e : X ≃ Y) : (Y → Fin (ℓ + 1)) ≃ (X → Fin (ℓ + 1)) where
  toFun k := fun x => k (e x)
  invFun k := fun y => k (e.symm y)
  left_inv k := by funext y; simp
  right_inv k := by funext x; simp

lemma onsite_rename (ℓ : ℕ) (e : X ≃ Y) (x : X)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) :
    onsite (e x) A = (onsite x A).submatrix (rename ℓ e) (rename ℓ e) := by
  ext σ τ
  rw [Matrix.submatrix_apply, onsite_apply, onsite_apply]
  have h : (∀ y, y ≠ e x → σ y = τ y) ↔
      ∀ u, u ≠ x → rename ℓ e σ u = rename ℓ e τ u := by
    constructor
    · intro h u hu
      exact h (e u) (fun h' => hu (e.injective h'))
    · intro h y hy
      have := h (e.symm y) (fun h' => hy (by rw [← h', Equiv.apply_symm_apply]))
      simpa [rename] using this
  simp only [h]
  rfl

lemma spinBond_rename (ℓ : ℕ) (e : X ≃ Y) (x y : X) :
    spinBond ℓ (e x) (e y) = (spinBond ℓ x y).submatrix (rename ℓ e) (rename ℓ e) := by
  simp only [spinBond, onsite_rename, Matrix.submatrix_mul_equiv]
  rfl

lemma spinExchange_rename (ℓ : ℕ) (e : X ≃ Y) (c : Y → Y → ℝ≥0) :
    spinExchange ℓ c = Matrix.reindex (rename ℓ e).symm (rename ℓ e).symm
      (spinExchange ℓ fun x y => c (e x) (e y)) := by
  unfold spinExchange
  rw [← (Equiv.prodCongr e e).sum_comp]
  ext σ τ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, e.injective.eq_iff,
    Equiv.symm_symm]
  split_ifs
  · rfl
  · rw [spinBond_rename]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
      (rename ℓ e).injective.eq_iff]

theorem realPoly_rename (ℓ : ℕ) (e : X ≃ Y) (c : Y → Y → ℝ≥0) (z : ℝ) :
    realPoly ℓ c z = realPoly ℓ (fun x y => c (e x) (e y)) z := by
  unfold realPoly
  rw [spinExchange_rename ℓ e c, ← reindex_exp, ← (rename ℓ e).sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  have h : deviations ℓ (rename ℓ e k) = deviations ℓ k :=
    e.sum_comp fun y => ℓ - (k y).val
  rw [h]
  rfl

/-! ### Parts without a common bond -/

/-- A configuration on two parts as a pair of configurations. -/
def split (ℓ : ℕ) : (X ⊕ Y → Fin (ℓ + 1)) ≃ (X → Fin (ℓ + 1)) × (Y → Fin (ℓ + 1)) :=
  Equiv.sumArrowEquivProdArrow X Y (Fin (ℓ + 1))

lemma onsite_inl (ℓ : ℕ) (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) :
    onsite (Sum.inl x : X ⊕ Y) A =
      (onsite x A ⊗ₖ (1 : Matrix (Y → Fin (ℓ + 1)) (Y → Fin (ℓ + 1)) ℝ)).submatrix
        (split ℓ) (split ℓ) := by
  ext σ τ
  rw [Matrix.submatrix_apply, Matrix.kronecker_apply, onsite_apply, onsite_apply, Matrix.one_apply]
  have h : (∀ y, y ≠ (Sum.inl x : X ⊕ Y) → σ y = τ y) ↔
      (∀ u, u ≠ x → (split ℓ σ).1 u = (split ℓ τ).1 u) ∧ (split ℓ σ).2 = (split ℓ τ).2 := by
    constructor
    · intro h
      exact ⟨fun u hu => h (Sum.inl u) (fun h' => hu (Sum.inl_injective h')),
        funext fun y => h (Sum.inr y) (by simp)⟩
    · rintro ⟨h1, h2⟩ (u | y) hu
      · exact h1 u (fun h' => hu (by rw [h']))
      · exact congrFun h2 y
  by_cases h1 : ∀ u, u ≠ x → (split ℓ σ).1 u = (split ℓ τ).1 u <;>
    by_cases h2 : (split ℓ σ).2 = (split ℓ τ).2 <;>
    simp only [h, h1, h2, implies_true, and_true, and_false, if_true, if_false, mul_one,
      mul_zero, zero_mul, and_self] <;> rfl

lemma onsite_inr (ℓ : ℕ) (y : Y) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) :
    onsite (Sum.inr y : X ⊕ Y) A =
      ((1 : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) ⊗ₖ onsite y A).submatrix
        (split ℓ) (split ℓ) := by
  ext σ τ
  rw [Matrix.submatrix_apply, Matrix.kronecker_apply, onsite_apply, onsite_apply, Matrix.one_apply]
  have h : (∀ u, u ≠ (Sum.inr y : X ⊕ Y) → σ u = τ u) ↔
      (split ℓ σ).1 = (split ℓ τ).1 ∧ ∀ u, u ≠ y → (split ℓ σ).2 u = (split ℓ τ).2 u := by
    constructor
    · intro h
      exact ⟨funext fun u => h (Sum.inl u) (by simp),
        fun u hu => h (Sum.inr u) (fun h' => hu (Sum.inr_injective h'))⟩
    · rintro ⟨h1, h2⟩ (u | u) hu
      · exact congrFun h1 u
      · exact h2 u (fun h' => hu (by rw [h']))
  by_cases h1 : (split ℓ σ).1 = (split ℓ τ).1 <;>
    by_cases h2 : ∀ u, u ≠ y → (split ℓ σ).2 u = (split ℓ τ).2 u <;>
    simp only [h, h1, h2, implies_true, and_true, and_false, if_true, if_false, one_mul,
      mul_zero, zero_mul, and_self, false_and, true_and] <;> rfl

lemma spinBond_inl (ℓ : ℕ) (x y : X) :
    spinBond ℓ (Sum.inl x : X ⊕ Y) (Sum.inl y) =
      (spinBond ℓ x y ⊗ₖ (1 : Matrix (Y → Fin (ℓ + 1)) (Y → Fin (ℓ + 1)) ℝ)).submatrix
        (split ℓ) (split ℓ) := by
  simp only [spinBond, onsite_inl, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.add_kronecker, Matrix.smul_kronecker]
  rfl

lemma spinBond_inr (ℓ : ℕ) (x y : Y) :
    spinBond ℓ (Sum.inr x : X ⊕ Y) (Sum.inr y) =
      ((1 : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) ⊗ₖ spinBond ℓ x y).submatrix
        (split ℓ) (split ℓ) := by
  simp only [spinBond, onsite_inr, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.kronecker_add, Matrix.kronecker_smul]
  rfl

lemma kron_apply {m n : Type} (A : Matrix m m ℝ) (B : Matrix n n ℝ) (p q : m × n) :
    (A ⊗ₖ B) p q = A p.1 q.1 * B p.2 q.2 := rfl

/-- The exchange weights of two parts without a common bond. -/
def joinWeights (c : X → X → ℝ≥0) (c' : Y → Y → ℝ≥0) : X ⊕ Y → X ⊕ Y → ℝ≥0
  | Sum.inl x, Sum.inl y => c x y
  | Sum.inr x, Sum.inr y => c' x y
  | _, _ => 0

lemma spinExchange_join (ℓ : ℕ) (c : X → X → ℝ≥0) (c' : Y → Y → ℝ≥0) :
    spinExchange ℓ (joinWeights c c') = Matrix.reindex (split ℓ).symm (split ℓ).symm
      (spinExchange ℓ c ⊗ₖ (1 : Matrix (Y → Fin (ℓ + 1)) (Y → Fin (ℓ + 1)) ℝ) +
        (1 : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) ⊗ₖ spinExchange ℓ c') := by
  change spinExchange ℓ (joinWeights c c') = Matrix.submatrix
    (spinExchange ℓ c ⊗ₖ (1 : Matrix (Y → Fin (ℓ + 1)) (Y → Fin (ℓ + 1)) ℝ) +
      (1 : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) ⊗ₖ spinExchange ℓ c') (split ℓ) (split ℓ)
  ext σ τ
  rw [Matrix.submatrix_apply, Matrix.add_apply, kron_apply, kron_apply]
  simp only [spinExchange, Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    joinWeights, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, NNReal.coe_zero, zero_smul,
    Matrix.zero_apply, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_mul, Finset.mul_sum]
  have hone : (1 : Matrix (X ⊕ Y → Fin (ℓ + 1)) (X ⊕ Y → Fin (ℓ + 1)) ℝ) σ τ =
      (1 : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) (split ℓ σ).1 (split ℓ τ).1 *
        (1 : Matrix (Y → Fin (ℓ + 1)) (Y → Fin (ℓ + 1)) ℝ) (split ℓ σ).2 (split ℓ τ).2 := by
    have := congrFun (congrFun (Matrix.one_kronecker_one (α := ℝ)
      (m := X → Fin (ℓ + 1)) (n := Y → Fin (ℓ + 1))) (split ℓ σ)) (split ℓ τ)
    rw [Matrix.kronecker_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp only [(split ℓ).injective.eq_iff]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs
    · simp
    · rw [spinBond_inl]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply,
        kron_apply, hone, smul_eq_mul]
      ring
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs
    · simp
    · rw [spinBond_inr]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply,
        kron_apply, hone, smul_eq_mul]
      ring

lemma exp_kronecker_sum {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  let f : Matrix m m ℝ →+* Matrix (m × n) (m × n) ℝ :=
    { toFun := fun M => M ⊗ₖ (1 : Matrix n n ℝ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun M N => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun M N => Matrix.add_kronecker _ _ _ }
  let g : Matrix n n ℝ →+* Matrix (m × n) (m × n) ℝ :=
    { toFun := fun M => (1 : Matrix m m ℝ) ⊗ₖ M
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun M N => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun M N => Matrix.kronecker_add _ _ _ }
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact (continuous_id.matrix_elem i.1 j.1).mul continuous_const
  have hg : Continuous g := by
    apply continuous_matrix
    intro i j
    exact continuous_const.mul (continuous_id.matrix_elem i.2 j.2)
  have hcomm : Commute (f A) (g B) := by
    change A ⊗ₖ (1 : Matrix n n ℝ) * (1 : Matrix m m ℝ) ⊗ₖ B =
      (1 : Matrix m m ℝ) ⊗ₖ B * A ⊗ₖ (1 : Matrix n n ℝ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  change NormedSpace.exp (f A + g B) = _
  have h1 : NormedSpace.exp (f A) = f (NormedSpace.exp A) := (NormedSpace.map_exp f hf A).symm
  have h2 : NormedSpace.exp (g B) = g (NormedSpace.exp B) := (NormedSpace.map_exp g hg B).symm
  calc NormedSpace.exp (f A + g B) = NormedSpace.exp (f A) * NormedSpace.exp (g B) :=
        Matrix.exp_add_of_commute _ _ hcomm
    _ = f (NormedSpace.exp A) * g (NormedSpace.exp B) := by rw [h1, h2]
    _ = (NormedSpace.exp A * 1) ⊗ₖ (1 * NormedSpace.exp B) := (Matrix.mul_kronecker_mul ..).symm
    _ = _ := by rw [Matrix.mul_one, Matrix.one_mul]

/-- The partition polynomial of two parts without a common bond is a product. -/
theorem realPoly_join (ℓ : ℕ) (c : X → X → ℝ≥0) (c' : Y → Y → ℝ≥0) (z : ℝ) :
    realPoly ℓ (joinWeights c c') z = realPoly ℓ c z * realPoly ℓ c' z := by
  unfold realPoly
  rw [spinExchange_join, ← reindex_exp, exp_kronecker_sum, ← (split (X := X) (Y := Y) ℓ).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h : deviations ℓ ((split (X := X) (Y := Y) ℓ).symm (a, b)) =
      deviations ℓ a + deviations ℓ b := by
    unfold deviations
    rw [Fintype.sum_sum_type]
    rfl
  rw [h, pow_add, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Matrix.kronecker_apply]
  ring

end HeisenbergDyson.LeeYang
