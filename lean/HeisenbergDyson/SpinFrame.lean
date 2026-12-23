-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.SpinRotation

/-!
# Turning a vector into the second direction

For every vector `v` there is an orthogonal change of the three spin components that turns `v` into
`‖v‖` times the second unit vector. On every finite set of sites one unitary matrix carries it, and it
commutes with everything that commutes with the total spin.
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson

variable {ℓ : ℕ}

open private atSite_sub atSite_smul atSite_mul atSite_commute totalSpin_isHermitian
  exp_unitary_conjTranspose exp_unitary_mul_conjTranspose exp_unitary_conjTranspose_mul
  exp_conj_rot exp_conj_rot_other from HeisenbergDyson.SpinRotation

private lemma atSite_add' {X : Type} [Fintype X] (x : X) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (A + B) = atSite (X := X) x A + atSite x B := by
  ext σ τ
  simp only [atSite, Matrix.add_apply]
  split_ifs <;> simp

/-- The total spin acts on the spin at one site by the commutator of the matrices of one site. -/
private lemma total_commutator {X : Type} [Fintype X] (x : X) (a b : Fin 3) :
    totalSpin ℓ a * atSite x (spinMatrix ℓ b) - atSite x (spinMatrix ℓ b) * totalSpin ℓ a =
      atSite x (spinMatrix ℓ a * spinMatrix ℓ b - spinMatrix ℓ b * spinMatrix ℓ a) := by
  unfold totalSpin
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · rw [atSite_mul, atSite_mul, atSite_sub]
  · intro y _ hy
    exact sub_eq_zero.2 (atSite_commute hy _ _).eq
  · exact fun h => (h (Finset.mem_univ x)).elim

/-- Rotation about the axis `a`, on one site. -/
private lemma plane_turn {X : Type} [Fintype X] {a b c : Fin 3}
    (h1 : spinMatrix ℓ a * spinMatrix ℓ b - spinMatrix ℓ b * spinMatrix ℓ a =
      Complex.I • spinMatrix ℓ c)
    (h2 : spinMatrix ℓ a * spinMatrix ℓ c - spinMatrix ℓ c * spinMatrix ℓ a =
      -(Complex.I • spinMatrix ℓ b)) (θ : ℝ) :
    ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ x, U * atSite x (spinMatrix ℓ a) * Uᴴ = atSite x (spinMatrix ℓ a)) ∧
      (∀ x, U * atSite x (spinMatrix ℓ b) * Uᴴ =
        (Real.cos θ : ℂ) • atSite x (spinMatrix ℓ b) - (Real.sin θ : ℂ) • atSite x (spinMatrix ℓ c)) ∧
      (∀ x, U * atSite x (spinMatrix ℓ c) * Uᴴ =
        (Real.sin θ : ℂ) • atSite x (spinMatrix ℓ b) + (Real.cos θ : ℂ) • atSite x (spinMatrix ℓ c)) ∧
      ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U := by
  have hM := totalSpin_isHermitian (X := X) (ℓ := ℓ) a
  have k1 : ∀ x : X, totalSpin ℓ a * atSite x (spinMatrix ℓ b) -
      atSite x (spinMatrix ℓ b) * totalSpin ℓ a = Complex.I • atSite x (spinMatrix ℓ c) := fun x => by
    rw [total_commutator, h1, atSite_smul]
  have k2 : ∀ x : X, totalSpin ℓ a * atSite x (spinMatrix ℓ c) -
      atSite x (spinMatrix ℓ c) * totalSpin ℓ a = -(Complex.I • atSite x (spinMatrix ℓ b)) := fun x => by
    rw [total_commutator, h2, ← neg_smul, atSite_smul, neg_smul]
  have k3 : ∀ x : X, Commute (totalSpin ℓ a) (atSite x (spinMatrix ℓ a)) := fun x => by
    refine sub_eq_zero.1 ?_
    rw [total_commutator, sub_self]
    ext σ τ
    simp [atSite]
  refine ⟨NormedSpace.exp (θ • (Complex.I • totalSpin ℓ a)), exp_unitary_mul_conjTranspose hM θ,
    exp_unitary_conjTranspose_mul hM θ, fun x => ?_, fun x => ?_, fun x => ?_, fun G hG => ?_⟩
  · have h3 : Commute (NormedSpace.exp (θ • (Complex.I • totalSpin ℓ a)))
        (atSite x (spinMatrix ℓ a)) :=
      ((((k3 x).smul_left Complex.I).smul_left θ).symm.exp_right).symm
    rw [h3.eq, mul_assoc, exp_unitary_mul_conjTranspose hM θ, mul_one]
  · rw [exp_unitary_conjTranspose hM θ]
    exact exp_conj_rot (k1 x) (k2 x) θ
  · rw [exp_unitary_conjTranspose hM θ]
    exact exp_conj_rot_other (k1 x) (k2 x) θ
  · exact (((hG a).smul_right Complex.I).smul_right θ).exp_right

/-- The mixture of the spin components with the coefficients `r`. -/
def mixSpin (ℓ : ℕ) (r : Fin 3 → ℝ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ :=
  ∑ c, (r c : ℂ) • spinMatrix ℓ c

private lemma polar (x y : ℝ) : ∃ θ r : ℝ, 0 ≤ r ∧ r ^ 2 = x ^ 2 + y ^ 2 ∧ r * Real.cos θ = x ∧
    r * Real.sin θ = y := by
  refine ⟨Complex.arg ⟨x, y⟩, ‖(⟨x, y⟩ : ℂ)‖, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_mk]; ring
  · exact Complex.norm_mul_cos_arg _
  · exact Complex.norm_mul_sin_arg _

/-- **A frame with a given second direction.** The matrix `R` does not depend on the set of sites. -/
theorem exists_frame (ℓ : ℕ) (v : Fin 3 → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hv : m ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) : ∃ R : Fin 3 → Fin 3 → ℝ,
    (∀ a, ∑ c, R a c * v c = if a = 1 then m else 0) ∧
    ∀ (X : Type) [Fintype X], ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ x a, U * atSite x (spinMatrix ℓ a) * Uᴴ = atSite x (mixSpin ℓ (R a))) ∧
      ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U := by
  obtain ⟨φ, ρ, hρ, hρ2, h1, h0⟩ := polar (v 1) (v 0)
  obtain ⟨α, r, hr, hr2, hc, hs⟩ := polar ρ (-(v 2))
  have hrm : r = m := by
    refine (pow_left_inj₀ hr hm two_ne_zero).1 ?_
    rw [hr2, hρ2, hv]; ring
  subst hrm
  let R : Fin 3 → Fin 3 → ℝ := ![![Real.cos φ, -Real.sin φ, 0],
    ![Real.cos α * Real.sin φ, Real.cos α * Real.cos φ, -Real.sin α],
    ![Real.sin α * Real.sin φ, Real.sin α * Real.cos φ, Real.cos α]]
  have e1 : Real.sin φ * v 0 + Real.cos φ * v 1 = ρ := by
    rw [← h0, ← h1]
    linear_combination ρ * Real.sin_sq_add_cos_sq φ
  have e0 : Real.cos φ * v 0 - Real.sin φ * v 1 = 0 := by rw [← h0, ← h1]; ring
  have e2 : v 2 = -(r * Real.sin α) := by rw [hs]; ring
  refine ⟨R, fun a => ?_, fun X _ => ?_⟩
  · fin_cases a
    · simp only [R, Fin.sum_univ_three]
      simp
      linarith
    · simp only [R, Fin.sum_univ_three]
      simp
      have : Real.cos α * Real.sin φ * v 0 + Real.cos α * Real.cos φ * v 1 + -(Real.sin α * v 2) =
          Real.cos α * ρ - Real.sin α * v 2 := by rw [← e1]; ring
      rw [this, ← hc, e2]
      linear_combination r * Real.sin_sq_add_cos_sq α
    · simp only [R, Fin.sum_univ_three]
      simp
      have : Real.sin α * Real.sin φ * v 0 + Real.sin α * Real.cos φ * v 1 + Real.cos α * v 2 =
          Real.sin α * ρ + Real.cos α * v 2 := by rw [← e1]; ring
      rw [this, ← hc, e2]
      ring
  · have c12 := spin_commutator_12 (ℓ := ℓ)
    have c23 := spin_commutator_23 (ℓ := ℓ)
    have c31 := spin_commutator_31 (ℓ := ℓ)
    have c02' : spinMatrix ℓ 0 * spinMatrix ℓ 2 - spinMatrix ℓ 2 * spinMatrix ℓ 0 =
        -(Complex.I • spinMatrix ℓ 1) := by rw [← c31]; abel
    have c21' : spinMatrix ℓ 2 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 2 =
        -(Complex.I • spinMatrix ℓ 0) := by rw [← c23]; abel
    obtain ⟨A, hA1, hA2, hAa, hAb, hAc, hAG⟩ := plane_turn (X := X) (a := 0) (b := 1) (c := 2) c12 c02' α
    obtain ⟨B, hB1, hB2, hBa, hBb, hBc, hBG⟩ := plane_turn (X := X) (a := 2) (b := 0) (c := 1) c31 c21' φ
    have hmix : ∀ (x : X) (q : Fin 3 → ℝ), atSite x (mixSpin ℓ q) =
        (q 0 : ℂ) • atSite x (spinMatrix ℓ 0) + (q 1 : ℂ) • atSite x (spinMatrix ℓ 1) +
          (q 2 : ℂ) • atSite x (spinMatrix ℓ 2) := fun x q => by
      rw [mixSpin, Fin.sum_univ_three, atSite_add', atSite_add', atSite_smul, atSite_smul, atSite_smul]
    have hconj : ∀ M : Observable X ℓ, (B * A) * M * (B * A)ᴴ = B * (A * M * Aᴴ) * Bᴴ := fun M => by
      rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
    refine ⟨B * A, ?_, ?_, fun x a => ?_, fun G hG => (hBG G hG).mul_right (hAG G hG)⟩
    · have := hconj 1
      rw [mul_one] at this
      rw [this, mul_one, hA1, mul_one, hB1]
    · rw [Matrix.conjTranspose_mul]
      calc Aᴴ * Bᴴ * (B * A) = Aᴴ * (Bᴴ * B) * A := by simp only [mul_assoc]
        _ = 1 := by rw [hB2, mul_one, hA2]
    · rw [hconj, hmix]
      fin_cases a
      · change B * (A * atSite x (spinMatrix ℓ 0) * Aᴴ) * Bᴴ = _
        rw [hAa, hBb]
        simp [R, sub_eq_add_neg]
      · change B * (A * atSite x (spinMatrix ℓ 1) * Aᴴ) * Bᴴ = _
        rw [hAb, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          hBc, hBa]
        simp [R, sub_eq_add_neg, smul_add, smul_smul]
      · change B * (A * atSite x (spinMatrix ℓ 2) * Aᴴ) * Bᴴ = _
        rw [hAc, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          hBc, hBa]
        simp [R, smul_add, smul_smul]

end HeisenbergDyson
