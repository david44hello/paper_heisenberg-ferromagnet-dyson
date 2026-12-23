-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PulseZerosCone

@[expose] public section

/-!
# Products of one-slot matrices

The exponential of a sum of one-slot matrices is a product of one-slot exponentials. A real one-slot
exponential has positive determinant and maps the cone `|p₊ - i p₋| < |p₊ + i p₋|`, which is
`Im (p₊ conj p₋) > 0`, into itself; so does the exponential of `θ s²` for `Re θ ≥ 0`.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix

namespace HeisenbergDyson.LeeYang

variable {V : Type} [Fintype V]

/-! ### Product matrices and product vectors -/

lemma pv_vecMul_tensor (p : V → Bool → ℂ) (g : V → Matrix Bool Bool ℂ) :
    pv p ᵥ* tensor g = pv fun i => p i ᵥ* g i := by
  funext τ
  simp only [Matrix.vecMul, dotProduct, pv, tensor, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i s => p i s * g i s (τ i)).symm

lemma tensor_mulVec_pv (g : V → Matrix Bool Bool ℂ) (q : V → Bool → ℂ) :
    tensor g *ᵥ pv q = pv fun i => g i *ᵥ q i := by
  funext σ
  simp only [Matrix.mulVec, dotProduct, pv, tensor, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i s => g i (σ i) s * q i s).symm

lemma pv_dotProduct (p q : V → Bool → ℂ) : pv p ⬝ᵥ pv q = ∏ i, p i ⬝ᵥ q i := by
  simp only [dotProduct, pv, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i s => p i s * q i s).symm

theorem preserves_tensor {g : V → Matrix Bool Bool ℂ}
    (hg : ∀ i p, Cone p → Cone (p ᵥ* g i)) : Preserves (tensor g) := by
  intro f hf p hp
  rw [Matrix.dotProduct_mulVec, pv_vecMul_tensor]
  exact hf _ fun i => hg i _ (hp i)

/-! ### Exponentials of sums of one-slot matrices -/

lemma onsite_mul_tensor (i : V) (A : Matrix Bool Bool ℂ) (B : V → Matrix Bool Bool ℂ)
    (hB : B i = 1) : onsite i A * tensor B = tensor (Function.update B i A) := by
  rw [onsite, tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [hB]
  · simp [h]

lemma tensor_mul_onsite (i : V) (A : Matrix Bool Bool ℂ) (B : V → Matrix Bool Bool ℂ)
    (hB : B i = 1) : tensor B * onsite i A = tensor (Function.update B i A) := by
  rw [onsite, tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [hB]
  · simp [h]

/-- One-slot matrices at the slot `i` as a ring homomorphism. -/
def onsiteHom (i : V) : Matrix Bool Bool ℂ →+* Matrix (V → Bool) (V → Bool) ℂ where
  toFun := onsite i
  map_one' := local_one i
  map_mul' A B := (local_mul i A B).symm
  map_zero' := by ext σ τ; simp [local_entry]
  map_add' A B := by ext σ τ; simp [local_entry, add_mul]

lemma continuous_onsite (i : V) : Continuous (onsiteHom i) := by
  refine continuous_matrix fun σ τ => ?_
  have : (fun A => onsiteHom i A σ τ) = fun A : Matrix Bool Bool ℂ =>
      A (σ i) (τ i) * ∏ y ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (σ y) (τ y) := by
    funext A; exact local_entry i A σ τ
  rw [this]
  fun_prop

lemma exp_onsite (i : V) (A : Matrix Bool Bool ℂ) :
    NormedSpace.exp (onsite i A) = onsite i (NormedSpace.exp A) :=
  (NormedSpace.map_exp (onsiteHom i) (continuous_onsite i) A).symm

lemma commute_onsite {i j : V} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (onsite i A) (onsite j B) := by
  have h1 : (Function.update (fun _ : V => (1 : Matrix Bool Bool ℂ)) j B) i = 1 := by simp [h]
  change onsite i A * tensor _ = tensor _ * onsite i A
  rw [onsite_mul_tensor _ _ _ h1, tensor_mul_onsite _ _ _ h1]

lemma exp_sum_onsite_finset (A : V → Matrix Bool Bool ℂ) (s : Finset V) :
    NormedSpace.exp (∑ i ∈ s, onsite i (A i)) =
      tensor fun i => if i ∈ s then NormedSpace.exp (A i) else 1 := by
  induction s using Finset.induction_on with
  | empty => simp [tensor_one]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Matrix.exp_add_of_commute, ih, exp_onsite,
      onsite_mul_tensor _ _ _ (by simp [hi])]
    · congr 1
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    · refine Commute.sum_right _ _ _ fun j hj => commute_onsite ?_ _ _
      rintro rfl
      exact hi hj

/-- The exponential of a sum of one-slot matrices. -/
theorem exp_sum_onsite (A : V → Matrix Bool Bool ℂ) :
    NormedSpace.exp (∑ i, onsite i (A i)) = tensor fun i => NormedSpace.exp (A i) := by
  rw [exp_sum_onsite_finset]
  simp

/-! ### Real one-slot exponentials -/

lemma cone_iff_im (p : Bool → ℂ) : Cone p ↔ 0 < (p true * star (p false)).im := by
  rw [Cone, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> nlinarith

lemma continuous_ofReal_map {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) :=
  continuous_matrix fun i j => by
    change Continuous fun A : Matrix n n ℝ => (A i j : ℂ)
    fun_prop

lemma exp_ofReal_map {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    NormedSpace.exp (A.map Complex.ofReal) = (NormedSpace.exp A).map Complex.ofReal :=
  (NormedSpace.map_exp (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ)
    continuous_ofReal_map A).symm

/-- The determinant of a real exponential is the square of a number different from zero. -/
lemma det_exp_pos (A : Matrix Bool Bool ℝ) : 0 < (NormedSpace.exp A).det := by
  have h1 : NormedSpace.exp A =
      NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have h2 := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ((1 / 2 : ℝ) • A))
  rw [h1, Matrix.det_mul]
  exact mul_self_pos.mpr h2.ne_zero

lemma det_bool (g : Matrix Bool Bool ℝ) :
    g.det = g true true * g false false - g true false * g false true := by
  have h := Matrix.det_submatrix_equiv_self finTwoEquiv g
  rw [Matrix.det_fin_two] at h
  change g false false * g true true - g false true * g true false = g.det at h
  rw [← h]
  ring

/-- A real matrix of positive determinant maps the cone into itself. -/
lemma cone_real {g : Matrix Bool Bool ℝ} (hg : 0 < g.det) {p : Bool → ℂ} (hp : Cone p) :
    Cone (p ᵥ* g.map Complex.ofReal) := by
  rw [cone_iff_im] at hp ⊢
  rw [det_bool] at hg
  have h : ((p ᵥ* g.map Complex.ofReal) true * star ((p ᵥ* g.map Complex.ofReal) false)).im =
      (g true true * g false false - g true false * g false true) *
        (p true * star (p false)).im := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_bool, Matrix.map_apply, Complex.star_def,
      map_add, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  exact mul_pos hg hp

theorem cone_exp_real (A : Matrix Bool Bool ℝ) {p : Bool → ℂ} (hp : Cone p) :
    Cone (p ᵥ* NormedSpace.exp (A.map Complex.ofReal)) := by
  rw [exp_ofReal_map]
  exact cone_real (det_exp_pos A) hp

/-! ### The field in the second direction -/

/-- The second spin matrix. -/
def rot : Matrix Bool Bool ℂ :=
  fun s t => if s = t then 0 else if s then -(Complex.I / 2) else Complex.I / 2

/-- Its eigenvectors `(1, i)` and `(1, -i)` as columns. -/
def eigenColumns : Matrix Bool Bool ℂ :=
  fun s t => if s then 1 else if t then Complex.I else -Complex.I

def eigenRows : Matrix Bool Bool ℂ :=
  fun s t => if t then 1 / 2 else if s then -(Complex.I / 2) else Complex.I / 2

lemma columns_mul_rows : eigenColumns * eigenRows = 1 := by
  have h := Complex.I_mul_I
  ext s t
  cases s <;> cases t <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, eigenColumns, eigenRows, Matrix.one_apply,
      if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
  · linear_combination -h
  · ring
  · ring
  · ring

lemma rows_mul_columns : eigenRows * eigenColumns = 1 := by
  have h := Complex.I_mul_I
  ext s t
  cases s <;> cases t <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, eigenColumns, eigenRows, Matrix.one_apply,
      if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
  · linear_combination (-1 / 2 : ℂ) * h
  · linear_combination (1 / 2 : ℂ) * h
  · linear_combination (1 / 2 : ℂ) * h
  · linear_combination (-1 / 2 : ℂ) * h

/-- The eigenvalues of the exponential of `θ s²`. -/
def eigen (θ : ℂ) : Bool → ℂ := fun s => Complex.exp (if s then θ / 2 else -(θ / 2))

theorem exp_rot (θ : ℂ) : NormedSpace.exp (θ • rot) =
    eigenColumns * Matrix.diagonal (eigen θ) * eigenRows := by
  let W : (Matrix Bool Bool ℂ)ˣ := ⟨eigenColumns, eigenRows, columns_mul_rows, rows_mul_columns⟩
  have h1 : θ • rot = (W : Matrix Bool Bool ℂ) *
      Matrix.diagonal (fun s : Bool => if s then θ / 2 else -(θ / 2)) * (W⁻¹ : (Matrix Bool Bool ℂ)ˣ) := by
    change _ = eigenColumns * _ * eigenRows
    have h := Complex.I_mul_I
    ext s t
    cases s <;> cases t <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply, eigenColumns, eigenRows,
        rot, Matrix.smul_apply, smul_eq_mul, if_true, Bool.false_eq_true, Bool.true_eq_false,
        if_false] <;> ring
  rw [h1, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have h2 : NormedSpace.exp (fun s : Bool => if s then θ / 2 else -(θ / 2)) = eigen θ := by
    funext s
    rw [Pi.coe_exp, eigen, Complex.exp_eq_exp_ℂ]
  rw [h2]
  rfl

/-- The field with nonnegative real part maps the cone into itself. -/
theorem cone_exp_rot {θ : ℂ} (hθ : 0 ≤ θ.re) {p : Bool → ℂ} (hp : Cone p) :
    Cone (p ᵥ* NormedSpace.exp (θ • rot)) := by
  have h : p ᵥ* NormedSpace.exp (θ • rot) =
      point (Complex.exp (θ / 2) * (p true + Complex.I * p false))
        (Complex.exp (-(θ / 2)) * (p true - Complex.I * p false)) := by
    rw [exp_rot]
    funext s
    cases s <;>
      simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_bool,
        Matrix.diagonal_apply, eigenColumns, eigenRows, eigen, point, if_true, Bool.false_eq_true,
        Bool.true_eq_false, if_false] <;> ring
  rw [h, cone_point, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (-(θ / 2)).re ≤ (θ / 2).re := by
    simp only [Complex.neg_re, Complex.div_ofNat_re]
    linarith
  exact mul_lt_mul' (Real.exp_le_exp.mpr h1) hp (norm_nonneg _) (Real.exp_pos _)

end HeisenbergDyson.LeeYang
