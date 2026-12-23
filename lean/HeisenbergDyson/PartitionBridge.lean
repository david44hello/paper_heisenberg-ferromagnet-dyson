-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import HeisenbergDyson.SpinBonds

@[expose] public section

/-!
# The Gibbs trace and the partition polynomial

For a Hamiltonian with nonnegative exchange weights the trace `tr exp (-β (H - h M³))` is an explicit
exponential factor times the polynomial `∑ (exp K) k k z ^ (deviations)` at `z = exp (-β h)`.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor

namespace HeisenbergDyson.LeeYang

variable {X : Type} [Fintype X]

/-! ### One-site operators -/

lemma onsite_apply {R : Type*} [CommSemiring R] {ℓ : ℕ} (x : X)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) R) (σ τ : X → Fin (ℓ + 1)) :
    onsite x A σ τ = if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0 := by
  rw [local_entry]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro y hy
    rw [h y (Finset.ne_of_mem_erase hy), Matrix.one_apply_eq]
  · push Not at h
    obtain ⟨y, hyx, hy⟩ := h
    have h0 : ∏ y ∈ Finset.univ.erase x,
        (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) R) (σ y) (τ y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩) (Matrix.one_apply_ne hy)
    rw [h0, mul_zero]

lemma atSite_map {ℓ : ℕ} (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) :
    atSite x (A.map Complex.ofReal) = (onsite x A).map Complex.ofReal := by
  ext σ τ
  rw [Matrix.map_apply, onsite_apply, atSite]
  split_ifs <;> simp

lemma atSite_add {ℓ : ℕ} (x : X) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (A + B) = atSite x A + atSite x B := by
  ext σ τ
  simp only [atSite, Matrix.add_apply]
  split_ifs <;> simp

lemma atSite_sub {ℓ : ℕ} (x : X) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (A - B) = atSite x A - atSite x B := by
  ext σ τ
  simp only [atSite, Matrix.sub_apply]
  split_ifs <;> simp

lemma atSite_smul {ℓ : ℕ} (x : X) (c : ℂ) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (c • A) = c • atSite x A := by
  ext σ τ
  simp only [atSite, Matrix.smul_apply]
  split_ifs <;> simp

lemma spinRaise_eq (ℓ : ℕ) : spinRaise ℓ = (physicalPlus ℓ).map Complex.ofReal := by
  ext m k
  rw [Matrix.map_apply, spinRaise, physicalPlus]
  split_ifs with h
  · have hk : k.val ≤ ℓ := by have := m.isLt; omega
    rw [Nat.cast_sub hk]
  · simp

lemma spinRaise_star (ℓ : ℕ) : (spinRaise ℓ)ᴴ = ((physicalPlus ℓ)ᵀ).map Complex.ofReal := by
  rw [spinRaise_eq]
  ext m k
  simp [Matrix.conjTranspose_apply]

lemma spin3_eq (ℓ : ℕ) : spin3 ℓ = (physicalZ ℓ).map Complex.ofReal := by
  ext m k
  rw [Matrix.map_apply, spin3, physicalZ, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem spinDot_eq (ℓ : ℕ) (x y : X) : spinDot ℓ x y = (spinBond ℓ x y).map Complex.ofReal := by
  have hI : (1 / (2 * Complex.I) : ℂ) * (1 / (2 * Complex.I)) = -(1 / 4) := by
    rw [one_div, mul_inv, Complex.inv_I]
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hmul (A B : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) :
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  set Px : Observable X ℓ := (onsite x (physicalPlus ℓ)).map Complex.ofReal
  set Mx : Observable X ℓ := (onsite x (physicalPlus ℓ)ᵀ).map Complex.ofReal
  set Py : Observable X ℓ := (onsite y (physicalPlus ℓ)).map Complex.ofReal
  set My : Observable X ℓ := (onsite y (physicalPlus ℓ)ᵀ).map Complex.ofReal
  have hrhs : (spinBond ℓ x y).map Complex.ofReal = (1 / 2 : ℂ) • (Px * My + Mx * Py) +
      (onsite x (physicalZ ℓ)).map Complex.ofReal * (onsite y (physicalZ ℓ)).map Complex.ofReal := by
    simp only [Px, Mx, Py, My, ← hmul]
    ext σ τ
    simp only [spinBond, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h1 (u : X) : atSite u (spinMatrix ℓ 0) = (1 / 2 : ℂ) •
      ((onsite u (physicalPlus ℓ)).map Complex.ofReal +
        (onsite u (physicalPlus ℓ)ᵀ).map Complex.ofReal) := by
    change atSite u ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) = _
    rw [atSite_smul, atSite_add, spinRaise_star, spinRaise_eq, atSite_map, atSite_map]
  have h2 (u : X) : atSite u (spinMatrix ℓ 1) = (1 / (2 * Complex.I) : ℂ) •
      ((onsite u (physicalPlus ℓ)).map Complex.ofReal -
        (onsite u (physicalPlus ℓ)ᵀ).map Complex.ofReal) := by
    change atSite u ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) = _
    rw [atSite_smul, atSite_sub, spinRaise_star, spinRaise_eq, atSite_map, atSite_map]
  have h3 (u : X) : atSite u (spinMatrix ℓ 2) = (onsite u (physicalZ ℓ)).map Complex.ofReal := by
    change atSite u (spin3 ℓ) = _
    rw [spin3_eq, atSite_map]
  rw [spinDot, Fin.sum_univ_three, h1, h1, h2, h2, h3, h3, hrhs]
  change ((1 / 2 : ℂ) • (Px + Mx)) * ((1 / 2 : ℂ) • (Py + My)) +
    ((1 / (2 * Complex.I) : ℂ) • (Px - Mx)) * ((1 / (2 * Complex.I) : ℂ) • (Py - My)) + _ = _
  have e2 : ((1 / (2 * Complex.I) : ℂ) • (Px - Mx)) * ((1 / (2 * Complex.I) : ℂ) • (Py - My)) =
      (-(1 / 4) : ℂ) • ((Px - Mx) * (Py - My)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI]
  rw [e2]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_sub, sub_mul]
  module

theorem totalSpin_eq (ℓ : ℕ) : (totalSpin ℓ 2 : Observable X ℓ) =
    Matrix.diagonal fun k => (physicalMagnetization ℓ k : ℂ) := by
  ext σ τ
  rw [totalSpin, Matrix.sum_apply, Matrix.diagonal_apply]
  change ∑ x, atSite x (spin3 ℓ) σ τ = _
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, physicalMagnetization]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    simp [atSite, spin3]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    rw [atSite]
    split_ifs with hx
    · rw [spin3, Matrix.diagonal_apply_ne]
      intro hxx
      apply h
      funext y
      by_cases hy : y = x
      · rw [hy, hxx]
      · exact hx y hy
    · rfl

/-! ### The partition polynomial -/

/-- The polynomial `∑ (exp K) k k z ^ (deviations of k)` for the exchange weights `c`. -/
def partitionPoly (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℂ) : ℂ :=
  ∑ k : X → Fin (ℓ + 1), ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * z ^ deviations ℓ k

theorem partitionPoly_ne_zero (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℂ} (hz : ‖z‖ < 1) :
    partitionPoly ℓ c z ≠ 0 := by
  have h := spin_partition_ne_zero ℓ c hz
  unfold partitionPoly
  convert h using 1

/-- `S ^ 2` times the sum of all exchange weights. -/
def groundWeight (ℓ : ℕ) (c : X → X → ℝ≥0) : ℝ := (ℓ : ℝ) ^ 2 / 4 * ∑ x, ∑ y, (c x y : ℝ)

lemma spinExchange_mag (ℓ : ℕ) (c : X → X → ℝ≥0) :
    Commute (spinExchange ℓ c) (Matrix.diagonal (physicalMagnetization (X := X) ℓ)) := by
  unfold spinExchange
  apply Commute.sum_left
  intro e _
  split_ifs with h
  · exact Commute.zero_left _
  · apply Commute.smul_left
    apply Commute.sub_left
    · convert spinBond_mag ℓ h using 1
    · exact (Commute.one_left _).smul_left _

lemma sum_spinDot (ℓ : ℕ) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) :
    ∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y =
      (spinExchange ℓ c).map Complex.ofReal + (groundWeight ℓ c : ℂ) • 1 := by
  have h1 : (spinExchange ℓ c).map Complex.ofReal = ∑ e : X × X,
      ((c e.1 e.2 : ℝ) : ℂ) • (spinDot ℓ e.1 e.2 - ((ℓ : ℂ) ^ 2 / 4) • 1) := by
    have hmap : (spinExchange ℓ c).map Complex.ofReal =
        Complex.ofRealHom.mapMatrix (spinExchange ℓ c) := rfl
    rw [hmap, spinExchange, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs with he
    · rw [he, hc]; simp
    · rw [spinDot_eq]
      ext σ τ
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, Matrix.one_apply, Complex.ofRealHom_eq_coe]
      split_ifs <;> push_cast <;> ring
  rw [h1, Fintype.sum_prod_type]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
  rw [groundWeight]
  push_cast
  simp only [← Finset.sum_smul, ← Finset.sum_mul]
  rw [mul_comm ((ℓ : ℂ) ^ 2 / 4)]
  abel

/-- **The Gibbs trace in terms of the partition polynomial.** -/
theorem partitionFunction_eq (ℓ : ℕ) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) (β : ℝ)
    (H : Observable X ℓ)
    (hH : -(β : ℂ) • H = ∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) (h : ℂ) :
    partitionFunction H β h =
      Complex.exp (groundWeight ℓ c + β * h * (Fintype.card X * ℓ / 2)) *
        partitionPoly ℓ c (Complex.exp (-β * h)) := by
  set K := spinExchange ℓ c with hK
  set m : (X → Fin (ℓ + 1)) → ℝ := physicalMagnetization ℓ with hm
  have hexpand : -(β : ℂ) • (H - h • totalSpin ℓ 2) =
      K.map Complex.ofReal + Matrix.diagonal fun k => (groundWeight ℓ c + β * h * m k : ℂ) := by
    rw [smul_sub, hH, sum_spinDot ℓ c hc, totalSpin_eq, ← Matrix.diagonal_one, ← hK]
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hcomm : Commute (K.map Complex.ofReal)
      (Matrix.diagonal fun k => (groundWeight ℓ c + β * h * m k : ℂ)) := by
    have h1 := (spinExchange_mag ℓ c).eq
    change K.map Complex.ofReal * _ = _ * K.map Complex.ofReal
    ext σ τ
    have h2 := congrFun (congrFun h1 σ) τ
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h2 ⊢
    rw [Matrix.map_apply]
    have h3 : ((K σ τ : ℝ) : ℂ) * (m τ : ℂ) = (m σ : ℂ) * (K σ τ : ℝ) := by exact_mod_cast h2
    linear_combination (β * h : ℂ) * h3
  have hexpK : NormedSpace.exp (K.map Complex.ofReal) =
      (NormedSpace.exp K).map Complex.ofReal := by
    have hcont : Continuous (Complex.ofRealHom.mapMatrix :
        Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ →+* _) :=
      continuous_id.matrix_map Complex.continuous_ofReal
    exact (NormedSpace.map_exp _ hcont K).symm
  rw [partitionFunction, hexpand, Matrix.exp_add_of_commute _ _ hcomm, hexpK, Matrix.exp_diagonal,
    Matrix.trace, partitionPoly, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.map_apply, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ,
    ← Complex.exp_nat_mul]
  have hmk : (m k : ℂ) = Fintype.card X * ℓ / 2 - deviations ℓ k := by
    have := physicalMagnetization_eq ℓ k
    rw [hm, this]
    push_cast
    ring
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [hmk]
  ring

end HeisenbergDyson.LeeYang
