-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects

@[expose] public section

/-!
# The spin matrices satisfy the relations of Section 1.1

`[S¹, S²] = i S³` with its cyclic images, and `S · S = S (S + 1)` for `S = ℓ / 2`.
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson

variable (ℓ : ℕ)

/-- The square of the matrix element between the levels `k` and `k + 1`. -/
def raiseSq (k : ℕ) : ℂ := ((ℓ : ℂ) - k) * (k + 1)

lemma raise_mul_conj (k : ℕ) (hk : k ≤ ℓ) :
    (Real.sqrt (((ℓ : ℝ) - k) * (k + 1)) : ℂ) * (Real.sqrt (((ℓ : ℝ) - k) * (k + 1)) : ℂ) =
      raiseSq ℓ k := by
  have h : (0 : ℝ) ≤ ((ℓ : ℝ) - k) * (k + 1) := by
    have : (k : ℝ) ≤ ℓ := by exact_mod_cast hk
    exact mul_nonneg (by linarith) (by positivity)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h, raiseSq]
  push_cast
  ring

lemma raise_star_apply (m k : Fin (ℓ + 1)) :
    (spinRaise ℓ)ᴴ m k =
      if k.val = m.val + 1 then (Real.sqrt (((ℓ : ℝ) - m.val) * (m.val + 1)) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, spinRaise]
  split_ifs <;> simp

/-- `S⁺ S⁻` is diagonal with the entries `(ℓ - k + 1) k`. -/
lemma raise_mul_star :
    spinRaise ℓ * (spinRaise ℓ)ᴴ =
      Matrix.diagonal fun k : Fin (ℓ + 1) => ((ℓ : ℂ) - k.val + 1) * k.val := by
  ext m k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [raise_star_apply]
  by_cases hm : m.val = 0
  · have h0 : ∀ j : Fin (ℓ + 1), spinRaise ℓ m j = 0 := by
      intro j
      rw [spinRaise, if_neg (by omega)]
    simp only [h0, zero_mul, Finset.sum_const_zero]
    split_ifs
    · simp [hm]
    · rfl
  · let p : Fin (ℓ + 1) := ⟨m.val - 1, by omega⟩
    rw [Finset.sum_eq_single p]
    · have hp : m.val = p.val + 1 := by simp only [p]; omega
      rw [spinRaise, if_pos hp]
      by_cases hk : m = k
      · subst hk
        rw [if_pos hp, if_pos rfl, raise_mul_conj ℓ p.val (by simp only [p]; omega), raiseSq, hp]
        push_cast
        ring
      · rw [if_neg (fun h => hk (Fin.ext (by omega))), if_neg hk, mul_zero]
    · intro j _ hj
      rw [spinRaise, if_neg (fun h => hj (Fin.ext (by simp only [p]; omega))), zero_mul]
    · simp

/-- `S⁻ S⁺` is diagonal with the entries `(ℓ - k) (k + 1)`. -/
lemma star_mul_raise :
    (spinRaise ℓ)ᴴ * spinRaise ℓ =
      Matrix.diagonal fun k : Fin (ℓ + 1) => ((ℓ : ℂ) - k.val) * (k.val + 1) := by
  ext m k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [raise_star_apply]
  by_cases hm : m.val = ℓ
  · have h0 : ∀ j : Fin (ℓ + 1), ¬ j.val = m.val + 1 := by
      intro j
      have := j.isLt
      omega
    simp only [h0, if_false, zero_mul, Finset.sum_const_zero]
    split_ifs
    · simp [hm]
    · rfl
  · have hm' := m.isLt
    let p : Fin (ℓ + 1) := ⟨m.val + 1, by omega⟩
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl, spinRaise]
      by_cases hk : m = k
      · subst hk
        rw [if_pos rfl, if_pos rfl, raise_mul_conj ℓ m.val (by omega), raiseSq]
      · rw [if_neg (fun h => hk (Fin.ext (by simp only [p] at h; omega))), if_neg hk, mul_zero]
    · intro j _ hj
      rw [if_neg (fun h => hj (Fin.ext (by simp only [p]; omega))), zero_mul]
    · simp

lemma spin3_mul_raise : spin3 ℓ * spinRaise ℓ - spinRaise ℓ * spin3 ℓ = spinRaise ℓ := by
  ext m k
  rw [Matrix.sub_apply, spin3, Matrix.diagonal_mul, Matrix.mul_diagonal, spinRaise]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · ring

lemma spin3_mul_lower :
    spin3 ℓ * (spinRaise ℓ)ᴴ - (spinRaise ℓ)ᴴ * spin3 ℓ = -(spinRaise ℓ)ᴴ := by
  have h := congrArg Matrix.conjTranspose (spin3_mul_raise ℓ)
  have h3 : (spin3 ℓ)ᴴ = spin3 ℓ := by
    rw [spin3, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h3] at h
  rw [← neg_sub, h]

lemma raise_commutator :
    spinRaise ℓ * (spinRaise ℓ)ᴴ - (spinRaise ℓ)ᴴ * spinRaise ℓ = (2 : ℂ) • spin3 ℓ := by
  rw [raise_mul_star, star_mul_raise, spin3, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `[S¹, S²] = i S³`. -/
theorem spin_commutator_12 :
    spinMatrix ℓ 0 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 0 =
      Complex.I • spinMatrix ℓ 2 := by
  have h := raise_commutator ℓ
  change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) *
      ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) -
    ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) *
      ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) = Complex.I • spin3 ℓ
  have e : ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) *
      ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) -
    ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) *
      ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) =
      (-(1 / (2 * Complex.I)) : ℂ) •
        (spinRaise ℓ * (spinRaise ℓ)ᴴ - (spinRaise ℓ)ᴴ * spinRaise ℓ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, add_mul, mul_sub, sub_mul]
    module
  rw [e, h, smul_smul]
  congr 1
  field_simp
  simp

/-- `[S³, S¹] = i S²`. -/
theorem spin_commutator_31 :
    spinMatrix ℓ 2 * spinMatrix ℓ 0 - spinMatrix ℓ 0 * spinMatrix ℓ 2 =
      Complex.I • spinMatrix ℓ 1 := by
  have h1 := spin3_mul_raise ℓ
  have h2 := spin3_mul_lower ℓ
  change spin3 ℓ * ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) -
    ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) * spin3 ℓ =
      Complex.I • ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))
  have e : spin3 ℓ * ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) -
      ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) * spin3 ℓ =
      (1 / 2 : ℂ) • ((spin3 ℓ * spinRaise ℓ - spinRaise ℓ * spin3 ℓ) +
        (spin3 ℓ * (spinRaise ℓ)ᴴ - (spinRaise ℓ)ᴴ * spin3 ℓ)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul]
    module
  rw [e, h1, h2, smul_smul, ← sub_eq_add_neg]
  congr 1
  field_simp

/-- `[S², S³] = i S¹`. -/
theorem spin_commutator_23 :
    spinMatrix ℓ 1 * spinMatrix ℓ 2 - spinMatrix ℓ 2 * spinMatrix ℓ 1 =
      Complex.I • spinMatrix ℓ 0 := by
  have h1 := spin3_mul_raise ℓ
  have h2 := spin3_mul_lower ℓ
  change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) * spin3 ℓ -
    spin3 ℓ * ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) =
      Complex.I • ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))
  have e : ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) * spin3 ℓ -
      spin3 ℓ * ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) =
      (-(1 / (2 * Complex.I)) : ℂ) • ((spin3 ℓ * spinRaise ℓ - spinRaise ℓ * spin3 ℓ) -
        (spin3 ℓ * (spinRaise ℓ)ᴴ - (spinRaise ℓ)ᴴ * spin3 ℓ)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul]
    module
  rw [e, h1, h2, smul_smul, sub_neg_eq_add]
  congr 1
  field_simp
  simp

/-- `S · S = S (S + 1)` for `S = ℓ / 2`. -/
theorem spin_casimir :
    ∑ a : Fin 3, spinMatrix ℓ a * spinMatrix ℓ a =
      ((ℓ : ℂ) / 2 * ((ℓ : ℂ) / 2 + 1)) • (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) := by
  rw [Fin.sum_univ_three]
  change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) *
      ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) +
    ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) *
      ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) + spin3 ℓ * spin3 ℓ = _
  have hI : (1 / (2 * Complex.I) : ℂ) * (1 / (2 * Complex.I)) = -(1 / 4) := by
    rw [one_div, mul_inv, Complex.inv_I]
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have e1 : ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) *
      ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) =
      (-(1 / 4) : ℂ) • ((spinRaise ℓ - (spinRaise ℓ)ᴴ) * (spinRaise ℓ - (spinRaise ℓ)ᴴ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI]
  have e : ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) *
      ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) +
    ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) *
      ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) =
      (1 / 2 : ℂ) • (spinRaise ℓ * (spinRaise ℓ)ᴴ + (spinRaise ℓ)ᴴ * spinRaise ℓ) := by
    rw [e1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, add_mul, mul_sub, sub_mul]
    module
  rw [e, raise_mul_star, star_mul_raise, spin3, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add, ← Matrix.diagonal_smul, Matrix.diagonal_add, ← Matrix.diagonal_one,
    ← Matrix.diagonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end HeisenbergDyson
