-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PartitionPoly
public import HeisenbergDyson.PartitionBridge
public import HeisenbergDyson.TorusMeshTrace

@[expose] public section

/-!
# Spin operators as sums over slots

The components one and three of the spin at a site are sums over the slots of this site. So a trace
over the colorings of the slots with the symmetrizer, the exchange semigroup, the field and an
insertion is the trace over the spin configurations with the same insertion.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor HeisenbergDyson.LeeYang HeisenbergDyson.TorusTrace

namespace HeisenbergDyson.TorusSpin

variable {X : Type} [Fintype X]

/-! ### The Gibbs matrix -/

/-- The diagonal matrix of the field on the configurations. -/
def spinField (ℓ : ℕ) (z : ℝ) : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ :=
  Matrix.diagonal fun k => z ^ deviations ℓ k

/-- The Gibbs matrix up to a constant factor. -/
def spinGibbs (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℝ) : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ :=
  NormedSpace.exp (spinExchange ℓ c) * spinField ℓ z

private lemma field_function (ℓ : ℕ) (z : ℝ) (k : X → Fin (ℓ + 1)) :
    z ^ deviations ℓ k =
      (fun m : ℝ => z ^ ((Fintype.card X * ℓ : ℝ) / 2 - m)) (physicalMagnetization ℓ k) := by
  beta_reduce
  rw [physicalMagnetization_eq, sub_sub_cancel, Real.rpow_natCast]

lemma field_commute (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℝ) :
    NormedSpace.exp (spinExchange ℓ c) * spinField ℓ z =
      spinField ℓ z * NormedSpace.exp (spinExchange ℓ c) := by
  refine exp_intertwines _ _ _ ?_
  have h := diagonal_function_intertwines _ _ _ (spinExchange_mag ℓ c).eq.symm
    fun m : ℝ => z ^ ((Fintype.card X * ℓ : ℝ) / 2 - m)
  unfold spinField
  simp only [field_function]
  exact h.symm

lemma complex_mul {n : Type} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma complex_exp {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) :
    NormedSpace.exp (K.map Complex.ofReal) = (NormedSpace.exp K).map Complex.ofReal := by
  have hcont : Continuous (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* _) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  exact (NormedSpace.map_exp _ hcont K).symm

/-- The Gibbs matrix in the field `h`. -/
theorem gibbs_matrix (ℓ : ℕ) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) (β : ℝ) (H : Observable X ℓ)
    (hH : -(β : ℂ) • H = ∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) (h : ℝ) :
    NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2)) =
      Complex.exp (groundWeight ℓ c + β * h * (Fintype.card X * ℓ / 2)) •
        (spinGibbs ℓ c (Real.exp (-β * h))).map Complex.ofReal := by
  have hexpand : -(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2) = (spinExchange ℓ c).map Complex.ofReal +
      Matrix.diagonal fun k => (groundWeight ℓ c + β * h * physicalMagnetization ℓ k : ℂ) := by
    rw [smul_sub, hH, sum_spinDot ℓ c hc, totalSpin_eq, ← Matrix.diagonal_one]
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hcomm : Commute ((spinExchange ℓ c).map Complex.ofReal)
      (Matrix.diagonal fun k => (groundWeight ℓ c + β * h * physicalMagnetization ℓ k : ℂ)) := by
    have h1 := (spinExchange_mag ℓ c).eq
    change (spinExchange ℓ c).map Complex.ofReal * _ = _ * (spinExchange ℓ c).map Complex.ofReal
    ext σ τ
    have h2 := congrFun (congrFun h1 σ) τ
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h2 ⊢
    rw [Matrix.map_apply]
    have h3 : ((spinExchange ℓ c σ τ : ℝ) : ℂ) * (physicalMagnetization ℓ τ : ℂ) =
        (physicalMagnetization ℓ σ : ℂ) * (spinExchange ℓ c σ τ : ℝ) := by exact_mod_cast h2
    linear_combination (β * h : ℂ) * h3
  rw [hexpand, Matrix.exp_add_of_commute _ _ hcomm, complex_exp, Matrix.exp_diagonal]
  ext σ τ
  rw [Matrix.mul_diagonal, Matrix.map_apply, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Matrix.smul_apply,
    Matrix.map_apply, spinGibbs, spinField, Matrix.mul_diagonal, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul, smul_eq_mul, mul_left_comm,
    ← Complex.exp_add, physicalMagnetization_eq]
  congr 2
  push_cast
  ring

/-- **The Gibbs expectation of a real matrix.** -/
theorem gibbs_real (ℓ : ℕ) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) (β : ℝ) (H : Observable X ℓ)
    (hH : -(β : ℂ) • H = ∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) (h : ℝ)
    (S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) :
    gibbsExpectation H β h (S.map Complex.ofReal) =
      (S * spinGibbs ℓ c (Real.exp (-β * h))).trace / (spinGibbs ℓ c (Real.exp (-β * h))).trace := by
  have htr (A : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) :
      (A.map Complex.ofReal).trace = ((A.trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]
  rw [gibbsExpectation, partitionFunction, gibbs_matrix ℓ c hc β H hH h, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, ← complex_mul, htr, htr, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _), ← Complex.ofReal_div, Complex.ofReal_re]

/-! ### The compression of slot operators -/

/-- The slot matrix `M` acts as the spin matrix `S` on the symmetric subspace. -/
def ActsAs (ℓ : ℕ) (M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ)
    (S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) : Prop :=
  Matrix.reindexAlgEquiv ℝ ℝ (configEquiv (X := X) ℓ) M * tensor (fun _ : X => basis ℓ) =
    tensor (fun _ : X => basis ℓ) * S

variable {ℓ : ℕ}

lemma actsAs_iff {M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} :
    ActsAs ℓ M S ↔ Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) M * tensor (fun _ : X => basis ℓ) =
      tensor (fun _ : X => basis ℓ) * S := Iff.rfl

lemma ActsAs.mul {M M' : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S S' : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (h : ActsAs ℓ M S) (h' : ActsAs ℓ M' S') :
    ActsAs ℓ (M * M') (S * S') := by
  unfold ActsAs at *
  rw [_root_.map_mul, Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma actsAs_one : ActsAs (X := X) ℓ 1 1 := by
  unfold ActsAs
  rw [map_one, Matrix.one_mul, Matrix.mul_one]

lemma ActsAs.smul {M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (r : ℝ) (h : ActsAs ℓ M S) :
    ActsAs ℓ (r • M) (r • S) := by
  unfold ActsAs at *
  rw [map_smul, Matrix.smul_mul, h, Matrix.mul_smul]

lemma ActsAs.add {M M' : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S S' : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (h : ActsAs ℓ M S) (h' : ActsAs ℓ M' S') :
    ActsAs ℓ (M + M') (S + S') := by
  unfold ActsAs at *
  rw [map_add, Matrix.add_mul, h, h', Matrix.mul_add]

lemma ActsAs.sum {ι : Type} (s : Finset ι) {M : ι → Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S : ι → Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (h : ∀ i ∈ s, ActsAs ℓ (M i) (S i)) :
    ActsAs ℓ (∑ i ∈ s, M i) (∑ i ∈ s, S i) := by
  unfold ActsAs at *
  rw [map_sum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl h

lemma actsAs_exp (c : X → X → ℝ≥0) :
    ActsAs ℓ (NormedSpace.exp (slotExchange ℓ c)) (NormedSpace.exp (spinExchange ℓ c)) := by
  unfold ActsAs
  have h1 : Matrix.reindexAlgEquiv ℝ ℝ (configEquiv (X := X) ℓ) (NormedSpace.exp (slotExchange ℓ c)) =
      NormedSpace.exp (Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotExchange ℓ c)) :=
    reindex_exp (configEquiv (X := X) ℓ) (slotExchange ℓ c)
  rw [h1]
  exact exp_intertwines _ _ _ (slotExchange_intertwines ℓ c)

/-- The diagonal matrix of the field on the colorings of the slots. -/
def slotField (ℓ : ℕ) (z : ℝ) : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ :=
  Matrix.diagonal fun s => z ^ (Finset.univ.filter fun w => s w = false).card

lemma actsAs_field (z : ℝ) : ActsAs (X := X) ℓ (slotField ℓ z) (spinField ℓ z) := by
  let f : ℝ → ℝ := fun m => z ^ ((Fintype.card X * ℓ : ℝ) / 2 - m)
  have h1 : (slotField ℓ z : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ) =
      Matrix.diagonal fun s => f (SlotColor.magnetization s) := by
    unfold slotField
    congr 1
    funext s
    simp only [f]
    rw [magnetization_eq, sub_sub_cancel, Real.rpow_natCast]
    unfold down
    congr!
  have h2 := reindex_spectral (X := X) ℓ f
  rw [h1]
  refine actsAs_iff.mpr ?_
  rw [h2]
  unfold spinField
  simp only [field_function]
  exact diagonal_function_intertwines _ _ _ (total_diagonal_intertwines (X := X) ℓ) f

/-- **The trace over the colorings is a trace over the spin configurations.** -/
theorem slot_trace (c : X → X → ℝ≥0) (z : ℝ) {M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (h : ActsAs ℓ M S) :
    (slotField ℓ z * Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c) * M).trace =
      (S * spinGibbs ℓ c z).trace := by
  have h1 := ((actsAs_exp (ℓ := ℓ) c).mul h).mul (actsAs_field z)
  set A := NormedSpace.exp (slotExchange ℓ c) * M * slotField ℓ z with hA
  have h2 : (slotField ℓ z * Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c) * M).trace =
      (Surface.colorSymmetrizer X ℓ * A).trace := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : Matrix.reindexAlgEquiv ℝ ℝ (configEquiv (X := X) ℓ) (Surface.colorSymmetrizer X ℓ) =
      tensor (fun _ : X => basis ℓ) * (tensor (fun _ : X => basis ℓ)).transpose :=
    Surface.colorSymmetrizer_reindex X ℓ
  have h4 : (Surface.colorSymmetrizer X ℓ * A).trace =
      (Matrix.reindexAlgEquiv ℝ ℝ (configEquiv (X := X) ℓ) (Surface.colorSymmetrizer X ℓ * A)).trace :=
    (trace_reindex_eq _ _).symm
  have h5 := basis_orthonormal (X := X) ℓ
  unfold ActsAs at h1
  rw [h2, h4, _root_.map_mul, h3, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1,
    ← Matrix.mul_assoc, h5, Matrix.one_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, spinGibbs,
    field_commute, Matrix.mul_assoc]

/-! ### The components one and three -/

/-- `∑ f_x S_x³` as a real matrix. -/
def spinThree (ℓ : ℕ) (f : X → ℝ) : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ :=
  ∑ x, f x • onsite x (physicalZ ℓ)

/-- `∑ f_x S_x¹` as a real matrix. -/
def spinOne (ℓ : ℕ) (f : X → ℝ) : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ :=
  ∑ x, (f x / 2) • (onsite x (physicalPlus ℓ) + onsite x (physicalPlus ℓ)ᵀ)

/-- `∑ f_x s³` over the slots. -/
def slotThree (ℓ : ℕ) (f : X → ℝ) : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ :=
  Matrix.diagonal fun s => ∑ w, f w.1 * if s w then (1 : ℝ) / 2 else -1 / 2

/-- `∑ f_x s¹` over the slots. -/
def slotOne (ℓ : ℕ) (f : X → ℝ) : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ :=
  ∑ w, (f w.1 / 2) • flipMatrix w

lemma actsAs_three (f : X → ℝ) : ActsAs ℓ (slotThree ℓ f) (spinThree ℓ f) := by
  have h1 : slotThree ℓ f = ∑ x, f x • ∑ i : Fin ℓ, SlotHalf.z (x, i) := by
    unfold slotThree SlotHalf.z
    ext s s'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    split_ifs
    · simp only [Finset.mul_sum]
    · simp only [Finset.sum_const_zero, mul_zero]
  rw [h1]
  refine ActsAs.sum _ fun x _ => ActsAs.smul _ ?_
  refine actsAs_iff.mpr ?_
  rw [slot_z]
  exact diagonal_intertwines ℓ x

lemma flip_change (w : X × Fin ℓ) : flipMatrix w = SlotHalf.change w true + SlotHalf.change w false := by
  ext s s'
  rw [Matrix.add_apply]
  simp only [flipMatrix, flipAt, SlotHalf.change]
  by_cases h : s' w = true
  · simp [h]
    congr!
  · simp [h]
    congr!

lemma actsAs_one' (f : X → ℝ) : ActsAs ℓ (slotOne ℓ f) (spinOne ℓ f) := by
  have h1 : slotOne ℓ f = ∑ x, (f x / 2) •
      ((∑ i : Fin ℓ, SlotHalf.change (x, i) true) + ∑ i : Fin ℓ, SlotHalf.change (x, i) false) := by
    unfold slotOne
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [flip_change]
  rw [h1]
  refine ActsAs.sum _ fun x _ => ActsAs.smul _ (ActsAs.add ?_ ?_)
  · refine actsAs_iff.mpr ?_
    rw [slot_raising]
    exact raising_intertwines ℓ x
  · refine actsAs_iff.mpr ?_
    rw [slot_lowering]
    exact lowering_intertwines ℓ x

lemma complex_three (f : X → ℝ) :
    ∑ x, (f x : ℂ) • atSite x (spinMatrix ℓ 2) = (spinThree ℓ f).map Complex.ofReal := by
  have h3 (u : X) : atSite u (spinMatrix ℓ 2) = (onsite u (physicalZ ℓ)).map Complex.ofReal := by
    change atSite u (spin3 ℓ) = _
    rw [spin3_eq, atSite_map]
  ext σ τ
  simp only [h3, spinThree, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

lemma complex_one (f : X → ℝ) :
    ∑ x, (f x : ℂ) • atSite x (spinMatrix ℓ 0) = (spinOne ℓ f).map Complex.ofReal := by
  have h1 (u : X) : atSite u (spinMatrix ℓ 0) = (1 / 2 : ℂ) •
      ((onsite u (physicalPlus ℓ)).map Complex.ofReal +
        (onsite u (physicalPlus ℓ)ᵀ).map Complex.ofReal) := by
    change atSite u ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) = _
    rw [atSite_smul, atSite_add, spinRaise_star, spinRaise_eq, atSite_map, atSite_map]
  ext σ τ
  simp only [h1, spinOne, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- **Squares in the Gibbs state are slot traces.** -/
theorem gibbs_square (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) (β : ℝ) (H : Observable X ℓ)
    (hH : -(β : ℂ) • H = ∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) (h : ℝ)
    {M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (hM : ActsAs ℓ M S) :
    gibbsExpectation H β h ((S * S).map Complex.ofReal) =
      (slotField ℓ (Real.exp (-β * h)) * Surface.colorSymmetrizer X ℓ *
          NormedSpace.exp (slotExchange ℓ c) * (M * M)).trace /
        (slotField ℓ (Real.exp (-β * h)) * Surface.colorSymmetrizer X ℓ *
          NormedSpace.exp (slotExchange ℓ c)).trace := by
  have h1 := slot_trace c (Real.exp (-β * h)) (actsAs_one (X := X) (ℓ := ℓ))
  rw [Matrix.mul_one, Matrix.one_mul] at h1
  rw [gibbs_real ℓ c hc β H hH h, slot_trace c _ (hM.mul hM), h1]

end HeisenbergDyson.TorusSpin
