-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.AnalyticPressure
public import HeisenbergDyson.OneMagnon
public import HeisenbergFerromagnet.Analyticity.CauchyChebyshev

@[expose] public section

/-!
# The torus has the same pressure, and the one-magnon coefficient

The partition function of the even torus is an explicit exponential times a partition polynomial.
The logarithm of this polynomial per site has the same limit as on the free cubes. Its linear
coefficient per site tends to the return probability of the one-magnon walk, so this is the
derivative at `z = 0` of the holomorphic limit.
-/

noncomputable section
open scoped Classical BigOperators NNReal Topology Matrix Matrix.Norms.Operator
open Filter HeisenbergFerromagnet Metric

namespace HeisenbergDyson.LeeYang

open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor

/-! ### A lower bound for one bond -/

private lemma permute_form_ge {V : Type} [Fintype V] (π : Equiv.Perm V) (v : (V → Bool) → ℝ) :
    -(v ⬝ᵥ v) ≤ v ⬝ᵥ (SlotColor.matrix π *ᵥ v) := by
  have h1 : SlotColor.matrix π *ᵥ v = fun a => v ((SlotColor.permute π).symm a) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, SlotColor.matrix, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ((SlotColor.permute π).symm a)]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb ((Equiv.eq_symm_apply _).mpr h)
    · simp
  rw [h1]
  simp only [dotProduct]
  have h2 : ∑ a, v ((SlotColor.permute π).symm a) * v ((SlotColor.permute π).symm a) =
      ∑ a, v a * v a := (SlotColor.permute π).symm.sum_comp fun a => v a * v a
  have h3 : 0 ≤ ∑ a, (v a + v ((SlotColor.permute π).symm a)) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have h4 : ∑ a, (v a + v ((SlotColor.permute π).symm a)) ^ 2 = ∑ a, v a * v a +
      2 * ∑ a, v a * v ((SlotColor.permute π).symm a) +
        ∑ a, v ((SlotColor.permute π).symm a) * v ((SlotColor.permute π).symm a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4, h2] at h3
  linarith

private lemma halfSum_form_ge {V α : Type} [Fintype V] [Fintype α] [inst : DecidableEq V]
    (π : α → α → Equiv.Perm V) (r : ℝ) (v : (V → Bool) → ℝ) :
    -((Fintype.card α : ℝ) ^ 2 / 2 + r) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (halfSum π r *ᵥ v) := by
  have h : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst h
  have h1 : v ⬝ᵥ (halfSum π r *ᵥ v) =
      1 / 2 * ∑ a, ∑ b, v ⬝ᵥ (SlotColor.matrix (π a b) *ᵥ v) - r * (v ⬝ᵥ v) := by
    simp only [halfSum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  have h2 : ∑ _a : α, ∑ _b : α, -(v ⬝ᵥ v) ≤ ∑ a, ∑ b, v ⬝ᵥ (SlotColor.matrix (π a b) *ᵥ v) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => permute_form_ge _ v
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [h1]
  nlinarith

variable {X : Type} [Fintype X]

private lemma slotBond_form_ge (ℓ : ℕ) (x y : X) (v : ((X × Fin ℓ) → Bool) → ℝ) :
    -(3 / 4 * (ℓ : ℝ) ^ 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (slotBond ℓ x y *ᵥ v) := by
  have h := halfSum_form_ge (fun a b : Fin ℓ => Equiv.swap (x, a) (y, b)) ((ℓ : ℝ) ^ 2 / 4) v
  rw [Fintype.card_fin] at h
  rw [slotBond_eq]
  refine (le_of_eq ?_).trans h
  ring

/-- `S_x · S_y ≥ -(3 / 4) ℓ ^ 2`. -/
private lemma spinBond_form_ge (ℓ : ℕ) {x y : X} (hxy : x ≠ y)
    (v : (X → SpinSlots.Level ℓ) → ℝ) :
    -(3 / 4 * (ℓ : ℝ) ^ 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spinBond ℓ x y *ᵥ v) := by
  set W := tensor (fun _ : X => basis ℓ) with hW
  have hWW : Wᵀ * W = 1 := basis_orthonormal ℓ
  have hB := compress_eq _ _ W hWW (bond_intertwines ℓ hxy)
  have hnorm : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hWW,
      Matrix.one_mulVec]
  have hform : v ⬝ᵥ (spinBond ℓ x y *ᵥ v) =
      (W *ᵥ v) ⬝ᵥ (Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotBond ℓ x y) *ᵥ
        (W *ᵥ v)) := by
    rw [← hB, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  let u : ((X × Fin ℓ) → Bool) → ℝ := fun c => (W *ᵥ v) (configEquiv ℓ c)
  have hu1 : u ⬝ᵥ u = (W *ᵥ v) ⬝ᵥ (W *ᵥ v) :=
    (configEquiv (X := X) ℓ).sum_comp fun c => (W *ᵥ v) c * (W *ᵥ v) c
  have hu2 : u ⬝ᵥ (slotBond ℓ x y *ᵥ u) =
      (W *ᵥ v) ⬝ᵥ (Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotBond ℓ x y) *ᵥ
        (W *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← (configEquiv (X := X) ℓ).sum_comp]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    rw [← (configEquiv (X := X) ℓ).sum_comp]
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [hform, ← hu2, ← hnorm, ← hu1]
  exact slotBond_form_ge ℓ x y u

/-! ### Additional weights cost at most their sum -/

private lemma trace_exp_add_smul {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (r : ℝ) :
    (NormedSpace.exp (A + r • (1 : Matrix I I ℝ))).trace =
      Real.exp r * (NormedSpace.exp A).trace := by
  have h1 : r • (1 : Matrix I I ℝ) = Matrix.diagonal fun _ => r := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right r), h1, Matrix.exp_diagonal,
    Matrix.trace, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ, mul_comm]
  rfl

/-- The quadratic form of the exchange matrix. -/
private lemma exchange_form (ℓ : ℕ) (w : X → X → ℝ≥0) (v : (X → Fin (ℓ + 1)) → ℝ) :
    v ⬝ᵥ (spinExchange ℓ w *ᵥ v) = ∑ e : X × X, if e.1 = e.2 then 0 else
      (w e.1 e.2 : ℝ) * (v ⬝ᵥ (spinBond ℓ e.1 e.2 *ᵥ v) - (ℓ : ℝ) ^ 2 / 4 * (v ⬝ᵥ v)) := by
  unfold spinExchange
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · simp
  · simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_sub, smul_eq_mul]

/-- Additional exchange weights lower the logarithm of the partition polynomial by at most `ℓ ^ 2`
times their sum. -/
private lemma realPoly_le_exp_mul (ℓ : ℕ) {c c' : X → X → ℝ≥0} (hc : ∀ x y, c x y ≤ c' x y) {z : ℝ}
    (hz : 0 < z) : realPoly ℓ c z ≤
      Real.exp (4 * (groundWeight ℓ c' - groundWeight ℓ c)) * realPoly ℓ c' z := by
  rw [realPoly_eq_trace ℓ c hz, realPoly_eq_trace ℓ c' hz, ← trace_exp_add_smul]
  have hsymm (w : X → X → ℝ≥0) : (spinExchange ℓ w +
      Real.log z • Matrix.diagonal fun k => (deviations ℓ k : ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.diagonal_transpose,
      spinExchange_transpose]
  apply TraceExp.trace_exp_mono (hsymm c)
  · rw [Matrix.IsSymm, Matrix.transpose_add, hsymm c', Matrix.transpose_smul, Matrix.transpose_one]
  intro v
  have hN : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg (v k)
  have hsum : 4 * (groundWeight ℓ c' - groundWeight ℓ c) * (v ⬝ᵥ v) =
      ∑ e : X × X, ((c' e.1 e.2 : ℝ) - c e.1 e.2) * ((ℓ : ℝ) ^ 2 * (v ⬝ᵥ v)) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    unfold groundWeight
    ring
  have hmain : v ⬝ᵥ (spinExchange ℓ c *ᵥ v) ≤ v ⬝ᵥ (spinExchange ℓ c' *ᵥ v) +
      4 * (groundWeight ℓ c' - groundWeight ℓ c) * (v ⬝ᵥ v) := by
    rw [exchange_form, exchange_form, hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have h2 : 0 ≤ (c' e.1 e.2 : ℝ) - c e.1 e.2 := sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hc _ _))
    split_ifs with h
    · have : 0 ≤ (ℓ : ℝ) ^ 2 * (v ⬝ᵥ v) := by positivity
      rw [zero_add]
      exact mul_nonneg h2 this
    · have h1 := spinBond_form_ge ℓ h v
      have h3 := mul_nonneg h2 (by linarith :
        0 ≤ v ⬝ᵥ (spinBond ℓ e.1 e.2 *ᵥ v) + 3 / 4 * (ℓ : ℝ) ^ 2 * (v ⬝ᵥ v))
      linarith
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hmain ⊢
  linarith

/-- The partition polynomial of a set of sites compared with the one of a subset with smaller
weights. -/
private lemma realPoly_embed {Y : Type} [Fintype Y] (ℓ : ℕ) {f : Y → X}
    (hf : Function.Injective f) {b : Y → Y → ℝ≥0} {c : X → X → ℝ≥0}
    (hbc : ∀ x y, b x y ≤ c (f x) (f y)) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    realPoly ℓ c z ≤ realPoly ℓ b z * ((ℓ : ℝ) + 1) ^ (Fintype.card X - Fintype.card Y) ∧
      realPoly ℓ b z ≤ Real.exp (4 * (groundWeight ℓ c - groundWeight ℓ b)) * realPoly ℓ c z := by
  let e : Y ⊕ ((Set.range f)ᶜ : Set X) ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  let r : ((Set.range f)ᶜ : Set X) → ((Set.range f)ᶜ : Set X) → ℝ≥0 := fun _ _ => 0
  have hcard : Fintype.card ((Set.range f)ᶜ : Set X) = Fintype.card X - Fintype.card Y := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum] at h
    omega
  have hle : ∀ x y, joinWeights b r x y ≤ c (e x) (e y) := by
    rintro (x | x) (y | y)
    · exact hbc x y
    · exact zero_le
    · exact zero_le
    · exact zero_le
  have hground : groundWeight ℓ (joinWeights b r) = groundWeight ℓ b := by
    simp [groundWeight, joinWeights, Fintype.sum_sum_type, r]
  have hground' : groundWeight ℓ (fun x y => c (e x) (e y)) = groundWeight ℓ c := by
    unfold groundWeight
    rw [← e.sum_comp]
    congr 1
    exact Finset.sum_congr rfl fun x _ => e.sum_comp fun y => (c (e x) y : ℝ)
  rw [realPoly_rename ℓ e c z]
  constructor
  · refine (realPoly_anti ℓ hle hz).trans ?_
    rw [realPoly_join, ← hcard]
    exact mul_le_mul_of_nonneg_left (realPoly_le ℓ r hz hz1) (realPoly_pos ℓ b hz.le).le
  · have h := realPoly_le_exp_mul ℓ hle hz
    rw [hground, hground', realPoly_join] at h
    refine le_trans ?_ h
    exact le_mul_of_one_le_right (realPoly_pos ℓ b hz.le).le (one_le_realPoly ℓ r hz.le)

end HeisenbergDyson.LeeYang

namespace HeisenbergDyson.Main

open HeisenbergDyson.LeeYang HeisenbergDyson.Ground

variable {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ}

/-- The exchange weight of an ordered pair of sites of the torus of side `L`. -/
def torusWeight (β : ℝ) (L : ℕ) (x y : TorusSite d L) : ℝ≥0 :=
  Real.toNNReal (β / 2 * ∑ v ∈ C.support, if x + (fun j => (v j : ZMod L)) = y then C.J v else 0)

/-! ### The weights of the torus -/

private lemma torusWeight_coe (hβ : 0 < β) (L : ℕ) (x y : TorusSite d L) :
    (torusWeight C β L x y : ℝ) =
      β / 2 * ∑ v ∈ C.support, if x + (fun j => (v j : ZMod L)) = y then C.J v else 0 := by
  refine Real.coe_toNNReal _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => ?_))
  split_ifs
  exacts [C.hJ_nonneg v, le_rfl]

omit C in
/-- Two lattice vectors at distance less than `L` with the same residues are equal. -/
lemma eq_of_residues {L : ℕ} {u v : Fin d → ℤ} (h : ∀ i, |u i - v i| < L)
    (he : (fun j => (u j : ZMod L)) = fun j => (v j : ZMod L)) : u = v := by
  funext i
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun he i)
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_sub_comm]; exact h i)
  omega

lemma torusWeight_self {L : ℕ} (hL : C.range < L) (x : TorusSite d L) :
    torusWeight C β L x x = 0 := by
  have h : ∑ v ∈ C.support, (if x + (fun j => (v j : ZMod L)) = x then C.J v else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    split_ifs with hx
    · have h0 : v = 0 := by
        apply eq_of_residues (L := L)
        · intro i
          rw [Pi.zero_apply, sub_zero]
          exact (abs_le_range C hv i).trans_lt (by exact_mod_cast hL)
        · rw [add_eq_left] at hx
          rw [hx]
          funext j
          simp
      rw [h0, C.hJ_zero]
    · rfl
  rw [torusWeight, h, mul_zero, Real.toNNReal_zero]

/-- A sum over the sites against the weights of the torus is a sum over the support. -/
private lemma torusWeight_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (hβ : 0 < β) (L : ℕ)
    [NeZero L] (x : TorusSite d L) (g : TorusSite d L → E) :
    ∑ y, (torusWeight C β L x y : ℝ) • g y =
      ∑ v ∈ C.support, (β / 2 * C.J v) • g (x + fun j => (v j : ZMod L)) := by
  have h1 (y : TorusSite d L) : (torusWeight C β L x y : ℝ) • g y =
      ∑ v ∈ C.support, if x + (fun j => (v j : ZMod L)) = y then (β / 2 * C.J v) • g y else 0 := by
    rw [torusWeight_coe C hβ, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

lemma torusHamiltonian_eq (hβ : 0 < β) (L : ℕ) [NeZero L] :
    -(β : ℂ) • torusHamiltonian C L = ∑ x : TorusSite d L, ∑ y : TorusSite d L,
      ((torusWeight C β L x y : ℝ) : ℂ) • spinDot C.S_twice x y := by
  rw [torusHamiltonian, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := torusWeight_sum C hβ L x fun y => spinDot C.S_twice x y
  have h2 (r : ℝ) (A : Observable (TorusSite d L) C.S_twice) : (r : ℂ) • A = r • A := by
    ext σ τ
    simp
  simp only [h2, h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← h2, ← h2, smul_smul]
  congr 1
  push_cast
  ring

private lemma torus_card (n : ℕ) :
    (Fintype.card (TorusSite d (evenSide n)) : ℝ) = evenVolume d n := by
  simp [evenVolume, ZMod.card]

private lemma torus_groundWeight (hβ : 0 < β) (n : ℕ) :
    groundWeight C.S_twice (torusWeight C β (evenSide n)) = -β * C.e₀ * evenVolume d n := by
  have h1 (x : TorusSite d (evenSide n)) :
      ∑ y, (torusWeight C β (evenSide n) x y : ℝ) = β / 2 * C.wSite := by
    have h := torusWeight_sum C hβ (evenSide n) x fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, ← Finset.mul_sum]
    rfl
  unfold groundWeight
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torus_card]
  rw [FiniteRangeCoupling.e₀, FiniteRangeCoupling.spin]
  ring

/-- The Gibbs trace of the torus in terms of its partition polynomial, for complex fields. -/
theorem torusPartition_eq (hβ : 0 < β) (n : ℕ) (hn : C.range < evenSide n) (h : ℂ) :
    torusPartition C n β h =
      Complex.exp (-(β : ℂ) * C.e₀ * evenVolume d n + β * h * (evenVolume d n * C.spin)) *
        partitionPoly C.S_twice (torusWeight C β (evenSide n)) (Complex.exp (-β * h)) := by
  have hcard : ((Fintype.card (TorusSite d (evenSide n)) : ℕ) : ℂ) = (evenVolume d n : ℂ) := by
    rw [← torus_card]
    norm_cast
  rw [torusPartition, partitionFunction_eq C.S_twice (torusWeight C β (evenSide n))
    (torusWeight_self C hn) β _ (torusHamiltonian_eq C hβ _) h, torus_groundWeight C hβ, hcard,
    FiniteRangeCoupling.spin]
  congr 2
  push_cast
  ring

/-! ### Comparison with the cube -/

/-- The reduction of the cube modulo the side of the torus. -/
private def cubeToTorus (n : ℕ) (x : cube d n) : TorusSite d (evenSide n) :=
  fun j => (x.val j : ZMod (evenSide n))

private lemma cubeToTorus_injective (n : ℕ) : Function.Injective (cubeToTorus (d := d) n) := by
  intro x y h
  refine Subtype.ext (eq_of_residues (fun i => ?_) h)
  have h1 := mem_cube.mp x.2 i
  have h2 := mem_cube.mp y.2 i
  rw [abs_lt]
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma pairWeight_le (hβ : 0 < β) (n : ℕ) (x y : cube d n) :
    pairWeight C β x y ≤ torusWeight C β (evenSide n) (cubeToTorus n x) (cubeToTorus n y) := by
  rw [← NNReal.coe_le_coe, pairWeight_coe C hβ, torusWeight_coe C hβ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 : ∀ v ∈ C.support, 0 ≤ if cubeToTorus n x + (fun j => (v j : ZMod (evenSide n))) =
      cubeToTorus n y then C.J v else 0 := by
    intro v _
    split_ifs
    exacts [C.hJ_nonneg v, le_rfl]
  by_cases hv : y.val - x.val ∈ C.support
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 hv)
    rw [ite_eq_left]
    funext j
    simp [cubeToTorus]
  · rw [J_eq_zero C hv]
    exact Finset.sum_nonneg h0

omit C in
private lemma evenSide_tendsto : Tendsto evenSide atTop atTop :=
  tendsto_atTop_mono (fun n => (by unfold evenSide; omega : n ≤ evenSide n)) tendsto_id

omit C in
private lemma evenVolume_pos (d n : ℕ) : 0 < evenVolume d n := by
  unfold evenVolume
  positivity

omit C in
private lemma volume_ratio (d : ℕ) :
    Tendsto (fun n : ℕ => ((cube d n).card : ℝ) / evenVolume d n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((evenSide n : ℕ) : ℝ)) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp evenSide_tendsto).const_sub 1
      |>.pow d
  refine h1.congr fun n => ?_
  rw [card_cube, evenVolume, Nat.cast_pow, ← div_pow]
  congr 1
  have h2 : ((evenSide n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
  push_cast
  ring

/-- The logarithm on the torus between the one on the cube with two corrections of lower order. -/
private lemma torus_log_bounds (hβ : 0 < β) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (n : ℕ) :
    logPoly C.S_twice (pairWeight C β) z (cube d n) -
        β * (C.S_twice : ℝ) ^ 2 / 2 * (C.wSite * evenVolume d n - pairSum C (cube d n)) ≤
      Real.log (realPoly C.S_twice (torusWeight C β (evenSide n)) z) ∧
    Real.log (realPoly C.S_twice (torusWeight C β (evenSide n)) z) ≤
      logPoly C.S_twice (pairWeight C β) z (cube d n) +
        (evenVolume d n - (cube d n).card) * Real.log ((C.S_twice : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := realPoly_embed C.S_twice (cubeToTorus_injective (d := d) n)
    (fun x y => pairWeight_le C hβ n x y) hz hz1
  have hT := realPoly_pos C.S_twice (torusWeight C β (evenSide n)) hz.le
  have hA := realPoly_pos C.S_twice (fun x y : cube d n => pairWeight C β x y) hz.le
  have hcard : Fintype.card (cube d n) ≤ Fintype.card (TorusSite d (evenSide n)) :=
    Fintype.card_le_of_injective _ (cubeToTorus_injective n)
  constructor
  · have h3 := Real.log_le_log hA h2
    rw [Real.log_mul (Real.exp_pos _).ne' hT.ne', Real.log_exp, torus_groundWeight C hβ,
      groundWeight_eq C hβ, FiniteRangeCoupling.e₀, FiniteRangeCoupling.spin] at h3
    unfold logPoly
    linarith
  · have h3 := Real.log_le_log hT h1
    rw [Real.log_mul hA.ne' (by positivity), Real.log_pow, Nat.cast_sub hcard, torus_card,
      Fintype.card_coe] at h3
    exact h3

/-- The torus and the free cubes have the same limit per site. -/
theorem torus_siteLog_tendsto (hβ : 0 < β) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    Tendsto (fun n : ℕ => (evenVolume d n)⁻¹ *
      Real.log (realPoly C.S_twice (torusWeight C β (evenSide n)) z)) atTop
      (𝓝 (siteLog C β z)) := by
  have hρ := volume_ratio d
  have ha := siteLog_tendsto C β hz hz1
  have hw := pairSum_tendsto C
  have hlow : Tendsto (fun n : ℕ => (cube d n).card / evenVolume d n *
      (logPoly C.S_twice (pairWeight C β) z (cube d n) / (cube d n).card) -
        β * (C.S_twice : ℝ) ^ 2 / 2 * (C.wSite - (cube d n).card / evenVolume d n *
          (pairSum C (cube d n) / (cube d n).card))) atTop (𝓝 (siteLog C β z)) := by
    simpa using (hρ.mul ha).sub (((hρ.mul hw).const_sub C.wSite).const_mul
      (β * (C.S_twice : ℝ) ^ 2 / 2))
  have hupp : Tendsto (fun n : ℕ => (cube d n).card / evenVolume d n *
      (logPoly C.S_twice (pairWeight C β) z (cube d n) / (cube d n).card) +
        (1 - (cube d n).card / evenVolume d n) * Real.log ((C.S_twice : ℝ) + 1)) atTop
      (𝓝 (siteLog C β z)) := by
    simpa using (hρ.mul ha).add ((hρ.const_sub 1).mul_const (Real.log ((C.S_twice : ℝ) + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun n => ?_) fun n => ?_
  all_goals
    have hV := evenVolume_pos d n
    have hN : ((cube d n).card : ℝ) ≠ 0 := by exact_mod_cast (card_cube_pos d n).ne'
    have hb := torus_log_bounds C hβ hz hz1 n
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr hV).le)
    field_simp
  · refine (mul_le_mul_of_nonneg_left hb.2 (inv_pos.mpr hV).le).trans (le_of_eq ?_)
    field_simp

/-! ### The plane waves -/

section Waves
omit C

lemma complex_exp_intertwines {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m ℂ) (D : n → ℂ) (P : Matrix m n ℂ)
    (h : A * P = P * Matrix.diagonal D) :
    NormedSpace.exp A * P = P * Matrix.diagonal fun k => Complex.exp (D k) := by
  have hpow (k : ℕ) : A ^ k * P = P * Matrix.diagonal D ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
        ← pow_succ']
  let L := mulRightLinearMap m ℂ P
  let R := mulLeftLinearMap n ℂ P
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map L.toAddMonoidHom
    L.continuous_of_finiteDimensional
  have hb := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Matrix.diagonal D)).map
    R.toAddMonoidHom R.continuous_of_finiteDimensional
  have he : (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • A ^ k)) =
      fun k : ℕ => R ((k.factorial : ℂ)⁻¹ • Matrix.diagonal D ^ k) := by
    funext k
    change ((k.factorial : ℂ)⁻¹ • A ^ k) * P = P * ((k.factorial : ℂ)⁻¹ • Matrix.diagonal D ^ k)
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow]
  change HasSum (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • A ^ k)) (NormedSpace.exp A * P) at ha
  change HasSum (fun k : ℕ => R ((k.factorial : ℂ)⁻¹ • Matrix.diagonal D ^ k))
    (P * NormedSpace.exp (Matrix.diagonal D)) at hb
  rw [he] at ha
  rw [ha.unique hb, Matrix.exp_diagonal]
  congr 2
  funext k
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- The trace of the exponential of a matrix with a complete orthogonal system of eigenvectors of
constant modulus. -/
private lemma trace_exp_of_waves {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m ℂ) (D : n → ℂ) (P : Matrix m n ℂ)
    (h : A * P = P * Matrix.diagonal D) (hP : ∀ x k, P x k * star (P x k) = 1)
    (hcard : (Fintype.card m : ℂ) ≠ 0) (horth : P * Pᴴ = (Fintype.card m : ℂ) • 1) :
    (NormedSpace.exp A).trace = ∑ k, Complex.exp (D k) := by
  apply mul_left_cancel₀ hcard
  calc (Fintype.card m : ℂ) * (NormedSpace.exp A).trace
      = (NormedSpace.exp A * (P * Pᴴ)).trace := by
        rw [horth, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = ((P * Matrix.diagonal fun k => Complex.exp (D k)) * Pᴴ).trace := by
        rw [← Matrix.mul_assoc, complex_exp_intertwines A D P h]
    _ = ∑ x, ∑ k, P x k * Complex.exp (D k) * star (P x k) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (N := Pᴴ),
          Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    _ = ∑ _x : m, ∑ k, Complex.exp (D k) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_right_comm, hP, one_mul]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The ratio of a plane wave at the residues `a` and `b`. -/
private def waveRatio (L : ℕ) (a b : ZMod L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℂ) - b.val) / L))

private lemma waveRatio_pow (L : ℕ) [NeZero L] (a b : ZMod L) : waveRatio L a b ^ L = 1 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [waveRatio, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨(a.val : ℤ) - b.val, ?_⟩
  push_cast
  field_simp

private lemma waveRatio_ne_one (L : ℕ) [NeZero L] {a b : ZMod L} (h : a ≠ b) :
    waveRatio L a b ≠ 1 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  intro h1
  rw [waveRatio, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  rw [mul_comm (m : ℂ)] at hm
  have h2 := mul_left_cancel₀ Complex.two_pi_I_ne_zero hm
  rw [div_eq_iff hL] at h2
  have h3 : (a.val : ℤ) - b.val = m * L := by
    exact_mod_cast h2
  have h4 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left m h3.symm)
    (by have := a.val_lt; have := b.val_lt; rw [abs_lt]; constructor <;> omega)
  exact h (ZMod.val_injective L (by omega))

private lemma waveRatio_sum (L : ℕ) [NeZero L] (a b : ZMod L) :
    ∑ m : Fin L, waveRatio L a b ^ (m : ℕ) = if a = b then (L : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun m => waveRatio L a b ^ m]
  split_ifs with h
  · subst h
    simp [waveRatio]
  · rw [geom_sum_eq (waveRatio_ne_one L h), waveRatio_pow, sub_self, zero_div]

/-- The product of a plane wave and the conjugate one at two sites. -/
private lemma wave_mul_star (L : ℕ) (k : Fin d → Fin L) (x y : TorusSite d L) :
    torusPlaneWave L k x * star (torusPlaneWave L k y) =
      ∏ j, waveRatio L (x j) (y j) ^ (k j : ℕ) := by
  have h1 : star (torusPlaneWave L k y) = Complex.exp (-(Complex.I * ∑ j : Fin d,
      ((2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) * ((y j).val : ℝ) : ℂ))) := by
    rw [torusPlaneWave, Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_I, map_sum, neg_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_ofNat]
  simp only [waveRatio, ← Complex.exp_nat_mul]
  rw [h1, torusPlaneWave, ← Complex.exp_add, ← Complex.exp_sum, ← sub_eq_add_neg, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The matrix whose columns are the plane waves. -/
private def waves (d L : ℕ) : Matrix (TorusSite d L) (Fin d → Fin L) ℂ :=
  Matrix.of fun x k => torusPlaneWave L k x

private lemma waves_orthogonal (d L : ℕ) [NeZero L] :
    waves d L * (waves d L)ᴴ = (Fintype.card (TorusSite d L) : ℂ) • 1 := by
  ext x y
  have h1 : (waves d L * (waves d L)ᴴ) x y =
      ∑ k : Fin d → Fin L, ∏ j, waveRatio L (x j) (y j) ^ (k j : ℕ) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => wave_mul_star L k x y
  have h2 := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin L)))
    fun j m => waveRatio L (x j) (y j) ^ (m : ℕ)
  rw [Fintype.piFinset_univ] at h2
  rw [h1, ← h2]
  simp only [waveRatio_sum, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    simp [ZMod.card]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private lemma waves_unit (d L : ℕ) (x : TorusSite d L) (k : Fin d → Fin L) :
    waves d L x k * star (waves d L x k) = 1 := by
  refine (wave_mul_star L k x x).trans (Finset.prod_eq_one fun j _ => ?_)
  simp [waveRatio]

end Waves

/-! ### The linear coefficient -/

/-- The generator of the walk of one deviation, acting on a complex function. -/
private lemma generator_apply {X : Type} [Fintype X] (ℓ : ℕ) {c : X → X → ℝ≥0}
    (hc : ∀ x y, c y x = c x y) (ψ : X → ℂ) (x : X) :
    ∑ y, ((magnonGenerator ℓ c x y : ℝ) : ℂ) * ψ y =
      (ℓ : ℂ) * ∑ y, (c x y : ℝ) • (ψ y - ψ x) := by
  have h1 (y : X) : ((magnonGenerator ℓ c x y : ℝ) : ℂ) * ψ y = (ℓ : ℂ) * ((c x y : ℝ) * ψ y) -
      if x = y then (∑ y, (ℓ : ℂ) * (c x y : ℝ)) * ψ x else 0 := by
    rw [magnonGenerator, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
    simp only [hc x]
    split_ifs with h
    · subst h
      push_cast
      rw [sub_mul]
      congr 1
      · ring
      · congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
    · push_cast
      ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Complex.real_smul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

private lemma torusWeight_symm (L : ℕ) (x y : TorusSite d L) :
    torusWeight C β L y x = torusWeight C β L x y := by
  unfold torusWeight
  congr 2
  have hmem (v : Fin d → ℤ) : v ∈ C.support ↔ (Equiv.neg _) v ∈ C.support := by
    rw [Equiv.neg_apply, C.hJ_support, C.hJ_support, C.hJ_symm]
  refine Finset.sum_equiv (Equiv.neg _) hmem fun v _ => ?_
  rw [Equiv.neg_apply, C.hJ_symm]
  have h1 : (fun j => (((-v) j : ℤ) : ZMod L)) = -fun j => (v j : ZMod L) := by
    funext j
    simp
  have h2 : y + (fun j => (v j : ZMod L)) = x ↔ x + (fun j => (((-v) j : ℤ) : ZMod L)) = y := by
    rw [h1, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact eq_comm
  simp only [h2]

/-- The plane waves diagonalize the generator on the torus. -/
private lemma generator_waves (hβ : 0 < β) (L : ℕ) [NeZero L] (hL : 2 * C.range < L) :
    (magnonGenerator C.S_twice (torusWeight C β L)).map Complex.ofReal * waves d L =
      waves d L * Matrix.diagonal fun k : Fin d → Fin L =>
        ((-β * C.dispersion fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) := by
  ext x k
  have h1 := congrFun
    ((t06_lee_yang_cauchy_chebyshev_and_quadratic_fugacity.2.1 d C).1 L hL k) x
  have h2 := generator_apply C.S_twice (torusWeight_symm C (β := β) L) (torusPlaneWave L k) x
  have h3 := torusWeight_sum C hβ L x fun y => torusPlaneWave L k y - torusPlaneWave L k x
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  refine h2.trans ?_
  rw [h3]
  have h4 : (C.S_twice : ℂ) * ∑ v ∈ C.support, (β / 2 * C.J v) •
      (torusPlaneWave L k (x + fun j => (v j : ZMod L)) - torusPlaneWave L k x) =
        -(β : ℂ) * oneMagnonOp C L (torusPlaneWave L k) x := by
    rw [oneMagnonOp, FiniteRangeCoupling.spin, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.real_smul]
    change _ * (_ * (torusPlaneWave L k (fun j => x j + (v j : ZMod L)) - _)) = _
    push_cast
    ring
  rw [h4, h1]
  change _ = torusPlaneWave L k x * _
  push_cast
  ring

/-- The linear coefficient of a partition polynomial whose generator has a complete orthogonal
system of eigenvectors of constant modulus. -/
private lemma deriv_of_waves {X n : Type} [Fintype X] [inst : DecidableEq X] [Fintype n]
    [DecidableEq n] {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0) (D : n → ℝ) (P : Matrix X n ℂ)
    (h : (magnonGenerator ℓ c).map Complex.ofReal * P = P * Matrix.diagonal fun k => (D k : ℂ))
    (hP : ∀ x k, P x k * star (P x k) = 1) (hcard : (Fintype.card X : ℂ) ≠ 0)
    (horth : P * Pᴴ = (Fintype.card X : ℂ) • 1) :
    deriv (partitionPoly ℓ c) 0 = ((∑ k, Real.exp (D k) : ℝ) : ℂ) := by
  have hi : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hi
  have hcont : Continuous (Complex.ofRealHom.mapMatrix : Matrix X X ℝ →+* _) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have h1 : (NormedSpace.exp (magnonGenerator ℓ c)).map Complex.ofReal =
      NormedSpace.exp ((magnonGenerator ℓ c).map Complex.ofReal) :=
    NormedSpace.map_exp _ hcont (magnonGenerator ℓ c)
  have h2 : ((NormedSpace.exp (magnonGenerator ℓ c)).trace : ℂ) =
      ((NormedSpace.exp (magnonGenerator ℓ c)).map Complex.ofReal).trace := by
    simp [Matrix.trace]
  rw [partitionPoly_deriv_zero hℓ, h2, h1, trace_exp_of_waves _ _ P h hP hcard horth]
  simp only [Complex.ofReal_sum, Complex.ofReal_exp]

/-- The linear coefficient of the torus polynomial is the sum over the momenta. -/
private lemma torus_deriv_eq (hβ : 0 < β) (L : ℕ) [NeZero L] (hL : 2 * C.range < L) :
    deriv (partitionPoly C.S_twice (torusWeight C β L)) 0 =
      ((∑ k : Fin d → Fin L, Real.exp (-β * C.dispersion fun j =>
        2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) : ℝ) : ℂ) :=
  deriv_of_waves C.hS_pos _ _ _ (generator_waves C hβ L hL) (waves_unit d L)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (waves_orthogonal d L)

/-- The linear coefficient of the torus polynomial per site. -/
theorem torus_linear_coefficient (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (evenVolume d n)⁻¹ *
      (deriv (partitionPoly C.S_twice (torusWeight C β (evenSide n))) 0).re) atTop
      (𝓝 (C.heatKernelOrigin β)) := by
  have h1 := ((t06_lee_yang_cauchy_chebyshev_and_quadratic_fugacity.2.1 d C).2 β hβ).comp
    evenSide_tendsto
  refine h1.congr' ?_
  filter_upwards [evenSide_tendsto.eventually_gt_atTop (2 * C.range)] with n hn
  rw [torus_deriv_eq C hβ (evenSide n) hn, Complex.ofReal_re]
  rfl

/-! ### The derivative of the limit at zero -/

section Quotient
omit C

/-- The difference quotient at `0` of a holomorphic function with bounded real part. -/
lemma quotient_bound {f : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ≤ M) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1 / 2) :
    ‖f z / z - deriv f 0‖ ≤ 16 * M * ‖z‖ := by
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hf' := hf.mono hsub
  have hmaps : Set.MapsTo f (ball 0 (1 / 2)) (closedBall (f 0) (2 * M)) := by
    intro w hw
    have h1 := Complex.borelCaratheodory_zero hM hf (fun u hu => hre u hu) one_pos (hsub hw) h0
    rw [mem_ball_zero_iff] at hw
    rw [h0, mem_closedBall_zero_iff]
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hz' : z ∈ ball (0 : ℂ) (1 / 2) := mem_ball_zero_iff.mpr hz1
  have hslope : ∀ w ∈ ball (0 : ℂ) (1 / 2), ‖dslope f 0 w‖ ≤ 4 * M := fun w hw =>
    (Complex.norm_dslope_le_div_of_mapsTo_ball hf' hmaps hw).trans (le_of_eq (by ring))
  have hdiff : DifferentiableOn ℂ (dslope f 0) (ball 0 (1 / 2)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num))).mpr hf'
  have hmaps' : Set.MapsTo (dslope f 0) (ball 0 (1 / 2)) (closedBall (dslope f 0 0) (8 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [hslope w hw, hslope 0 (mem_ball_self (by norm_num))]
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps' hz'
  rw [dslope_same, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero, dist_eq_norm,
    dist_zero_right] at h2
  exact h2.trans (le_of_eq (by ring))

/-- The logarithm of the partition polynomial has the derivative of the polynomial at zero. -/
private lemma log_deriv_zero {X : Type} [Fintype X] (ℓ : ℕ) (c : X → X → ℝ≥0) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hreal : ∀ x : ℝ, 0 ≤ x → x < 1 → g x = (Real.log (realPoly ℓ c x) : ℂ)) :
    deriv g 0 = deriv (partitionPoly ℓ c) 0 := by
  have h1 : HasDerivAt g (deriv g 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact ((hg 0 (mem_ball_self one_pos)).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h2 : HasDerivAt (partitionPoly ℓ c) (deriv (partitionPoly ℓ c) 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (partitionPoly_differentiable ℓ c 0).hasDerivAt
  have h3 := h1.cexp.comp_ofReal
  rw [Complex.ofReal_zero, h0, Complex.exp_zero, one_mul] at h3
  have h4 : (fun x : ℝ => Complex.exp (g x)) =ᶠ[𝓝[Set.Ici 0] 0]
      fun x : ℝ => partitionPoly ℓ c x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with x hx hx1
    rw [hreal x hx hx1, ← Complex.ofReal_exp, Real.exp_log (realPoly_pos ℓ c hx),
      partitionPoly_ofReal]
  have h5 := h2.comp_ofReal.hasDerivWithinAt.congr_of_eventuallyEq h4
    (h4.eq_of_nhdsWithin Set.self_mem_Ici)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h3.hasDerivWithinAt h5

/-- The difference quotient of the logarithm per site is close to the linear coefficient. -/
private lemma site_quotient_bound {X : Type} [Fintype X] {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0)
    (hX : 0 < (Fintype.card X : ℝ)) {x : ℝ} (hx : 0 < x) (hx1 : x < 1 / 2) :
    |(Fintype.card X : ℝ)⁻¹ * Real.log (realPoly ℓ c x) / x -
      (Fintype.card X : ℝ)⁻¹ * (deriv (partitionPoly ℓ c) 0).re| ≤
        16 * Real.log ((ℓ : ℝ) + 1) * x := by
  obtain ⟨g, hg, hg0, hre, hreal⟩ := poly_log ℓ c
  have hM : 0 < Real.log ((ℓ : ℝ) + 1) := by
    apply Real.log_pos
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    linarith
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h1 := quotient_bound (f := fun z => (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) * g z) hM
    (hg.const_mul _) (by simp [hg0]) (fun z hz => by
      rw [Complex.re_ofReal_mul, inv_mul_le_iff₀ hX]
      exact hre z hz) (z := (x : ℂ)) (by exact_mod_cast hx.ne') (by rw [hxn]; exact hx1)
  have h2 : deriv (partitionPoly ℓ c) 0 = ((deriv (partitionPoly ℓ c) 0).re : ℂ) := by
    rw [partitionPoly_deriv_zero hℓ, Complex.ofReal_re]
  rw [deriv_const_mul_field, log_deriv_zero ℓ c hg hg0 hreal, hreal x hx.le (by linarith), hxn,
    h2] at h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine le_trans (le_of_eq ?_) h1
  push_cast
  rfl

end Quotient

private lemma siteLog_quotient_bound (hβ : 0 < β) {x : ℝ} (hx : 0 < x) (hx1 : x < 1 / 2) :
    |siteLog C β x / x - C.heatKernelOrigin β| ≤ 16 * Real.log ((C.S_twice : ℝ) + 1) * x := by
  have h1 := (((torus_siteLog_tendsto C hβ hx (by linarith)).div_const x).sub
    (torus_linear_coefficient C hβ)).abs
  refine le_of_tendsto' h1 fun n => ?_
  have h2 := site_quotient_bound C.hS_pos (torusWeight C β (evenSide n))
    (by rw [torus_card]; exact evenVolume_pos d n) hx hx1
  rwa [torus_card] at h2

private lemma siteLog_quotient_tendsto (hβ : 0 < β) :
    Tendsto (fun x : ℝ => siteLog C β x / x) (𝓝[>] 0) (𝓝 (C.heatKernelOrigin β)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x : ℝ => 16 * Real.log ((C.S_twice : ℝ) + 1) * x) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 16 * Real.log ((C.S_twice : ℝ) + 1) * x) (𝓝 0)
        (𝓝 (16 * Real.log ((C.S_twice : ℝ) + 1) * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hx1
  exact siteLog_quotient_bound C hβ hx hx1

/-- **The one-magnon coefficient (8.7).** -/
theorem siteLog_deriv_zero (hβ : 0 < β) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) :
    deriv G 0 = (C.heatKernelOrigin β : ℂ) := by
  have hd : HasDerivAt G (deriv G 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact ((hG 0 (mem_ball_self one_pos)).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hd' := hd.comp_ofReal
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with x hx hx1 using ⟨hx, hx1⟩
  have hq := siteLog_quotient_tendsto C hβ
  have hG0 : G 0 = 0 := by
    have h1 : Tendsto (fun x : ℝ => G x) (𝓝[>] 0) (𝓝 (G 0)) := by
      have := hd'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have h2 : Tendsto (fun x : ℝ => ((siteLog C β x / x * x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h3 := hq.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      rw [mul_zero] at h3
      have h4 := (Complex.continuous_ofReal.tendsto 0).comp h3
      rwa [Complex.ofReal_zero] at h4
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hev] with x hx
    rw [hreal x hx.1 hx.2, div_mul_cancel₀ _ hx.1.ne']
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi (a := (0 : ℝ)))).mp
    (hd'.hasDerivWithinAt (s := Set.Ioi 0))
  refine tendsto_nhds_unique h1 (((Complex.continuous_ofReal.tendsto _).comp hq).congr' ?_)
  filter_upwards [hev] with x hx
  rw [Function.comp_apply, slope_def_module, Complex.ofReal_zero, hG0, sub_zero, sub_zero,
    hreal x hx.1 hx.2, Complex.real_smul]
  push_cast
  rw [div_eq_inv_mul]

end HeisenbergDyson.Main
