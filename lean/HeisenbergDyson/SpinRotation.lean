-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinLevels

@[expose] public section

/-!
# Rotations of all spins

A matrix that commutes with the total spin gives the same moments to all components of the total spin.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg

namespace HeisenbergDyson

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- `v · M` for the total spin `M`. -/
def spinAlong (X : Type) [Fintype X] (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin 3)) : Observable X ℓ :=
  ∑ a : Fin 3, (v a : ℂ) • totalSpin ℓ a

/-! ### One-site matrix algebra and Hermiticity -/

private lemma atSite_zero (x : X) : atSite (X := X) (ℓ := ℓ) x 0 = 0 := by
  ext σ τ; simp [atSite]

lemma atSite_neg (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x (-A) = -atSite x A := by
  ext σ τ; simp only [atSite, Matrix.neg_apply]; split_ifs <;> simp

lemma atSite_sub_spinRotation (x : X) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x (A - B) = atSite x A - atSite x B := by
  ext σ τ; simp only [atSite, Matrix.sub_apply]; split_ifs <;> simp

lemma atSite_smul_spinRotation (x : X) (c : ℂ) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x (c • A) = c • atSite x A := by
  ext σ τ; simp only [atSite, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma atSite_sum_spinRotation {ι : Type*} (x : X) (s : Finset ι)
    (f : ι → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x (∑ i ∈ s, f i) = ∑ i ∈ s, atSite x (f i) := by
  ext σ τ; simp only [atSite, Matrix.sum_apply]; split_ifs <;> simp

private lemma atSite_one (x : X) :
    atSite (X := X) (ℓ := ℓ) x 1 = 1 := by
  ext σ τ
  simp only [atSite, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; funext y
      by_cases hy : y = x
      · rw [hy]; exact h2
      · exact h1 y hy
    · rfl
    · rfl

lemma atSite_conjTranspose_spinRotation (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    (atSite (X := X) x A)ᴴ = atSite x Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, atSite]
  by_cases h : ∀ y, y ≠ x → τ y = σ y
  · have h' : ∀ y, y ≠ x → σ y = τ y := fun y hy => (h y hy).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬∀ y, y ≠ x → σ y = τ y := fun h1 => h (fun y hy => (h1 y hy).symm)
    rw [if_neg h, if_neg h']
    simp

lemma atSite_mul (x : X) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x A * atSite x B = atSite x (A * B) := by
  ext σ τ
  simp only [Matrix.mul_apply, atSite]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos h]
    have hinj : Function.Injective (Function.update σ x) := fun a b hab => by
      have := congr_fun hab x
      simpa [Function.update_apply] using this
    have hsub : ∑ ρ : X → Fin (ℓ + 1),
        (if ∀ y, y ≠ x → σ y = ρ y then A (σ x) (ρ x) else 0) *
          (if ∀ y, y ≠ x → ρ y = τ y then B (ρ x) (τ x) else 0) =
        ∑ ρ ∈ Finset.univ.image (Function.update σ x),
          (if ∀ y, y ≠ x → σ y = ρ y then A (σ x) (ρ x) else 0) *
            (if ∀ y, y ≠ x → ρ y = τ y then B (ρ x) (τ x) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ => ?_
      have hne : ¬∀ y, y ≠ x → σ y = ρ y := by
        intro h1
        apply hρ
        refine Finset.mem_image.mpr ⟨ρ x, Finset.mem_univ _, ?_⟩
        funext y
        by_cases hy : y = x
        · rw [hy]; simp [Function.update_apply]
        · simp [Function.update_apply, hy, h1 y hy]
      rw [if_neg hne, zero_mul]
    rw [hsub, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ y, y ≠ x → σ y = Function.update σ x k y := fun y hy => by
      simp [Function.update_apply, hy]
    have h2 : ∀ y, y ≠ x → Function.update σ x k y = τ y := fun y hy => by
      simp [Function.update_apply, hy, h y hy]
    rw [if_pos h1, if_pos h2]
    simp [Function.update_apply]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ y, y ≠ x → σ y = ρ y
    · have h2 : ¬∀ y, y ≠ x → ρ y = τ y := fun h2 => h fun y hy => (h1 y hy).trans (h2 y hy)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma atSite_mul_of_ne {x y : X} (hxy : x ≠ y)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) (σ τ : X → Fin (ℓ + 1)) :
    (atSite (X := X) x A * atSite y B) σ τ =
      if ∀ z, z ≠ x → z ≠ y → σ z = τ z then A (σ x) (τ x) * B (σ y) (τ y) else 0 := by
  simp only [Matrix.mul_apply, atSite]
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · rw [if_pos h]
    rw [Finset.sum_eq_single (Function.update σ x (τ x))]
    · have h1 : ∀ z, z ≠ x → σ z = Function.update σ x (τ x) z := fun z hz => by
        simp [Function.update_apply, hz]
      have h2 : ∀ z, z ≠ y → Function.update σ x (τ x) z = τ z := fun z hz => by
        by_cases hzx : z = x
        · rw [hzx]; simp [Function.update_apply]
        · simp [Function.update_apply, hzx, h z hzx hz]
      rw [if_pos h1, if_pos h2]
      simp [Function.update_apply, hxy.symm]
    · intro ρ _ hρ
      by_cases h1 : ∀ z, z ≠ x → σ z = ρ z
      · have h2 : ¬∀ z, z ≠ y → ρ z = τ z := by
          intro h2
          apply hρ
          funext z
          by_cases hzx : z = x
          · rw [hzx]; simp [Function.update_apply, h2 x hxy]
          · simp [Function.update_apply, hzx, (h1 z hzx).symm]
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ z, z ≠ x → σ z = ρ z
    · have h2 : ¬∀ z, z ≠ y → ρ z = τ z := fun h2 =>
        h fun z hzx hzy => (h1 z hzx).trans (h2 z hzy)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma atSite_commute {x y : X} (hxy : x ≠ y)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    Commute (atSite (X := X) x A) (atSite y B) := by
  rw [Commute, SemiconjBy]
  ext σ τ
  rw [atSite_mul_of_ne hxy, atSite_mul_of_ne hxy.symm]
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · have h' : ∀ z, z ≠ y → z ≠ x → σ z = τ z := fun z hzy hzx => h z hzx hzy
    rw [if_pos h, if_pos h', mul_comm]
  · have h' : ¬∀ z, z ≠ y → z ≠ x → σ z = τ z := fun h1 => h fun z hzx hzy => h1 z hzy hzx
    rw [if_neg h, if_neg h']

lemma spinMatrix_isHermitian_spinRotation (a : Fin 3) : (spinMatrix ℓ a).IsHermitian := by
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm (spinRaise ℓ)ᴴ (spinRaise ℓ)]
    congr 1
    simp [Complex.star_def]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hI : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I,
        mul_neg, div_neg]
    rw [hI, neg_smul, ← smul_neg, neg_sub]
  · change (spin3 ℓ)ᴴ = spin3 ℓ
    ext i j
    simp only [spin3, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp [Complex.star_def]
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']

lemma totalSpin_isHermitian (a : Fin 3) : (totalSpin (X := X) ℓ a).IsHermitian := by
  rw [Matrix.IsHermitian, totalSpin, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [atSite_conjTranspose_spinRotation, (spinMatrix_isHermitian_spinRotation a).eq]

private lemma totalSpin_commutator (a b : Fin 3) :
    (totalSpin ℓ a * totalSpin ℓ b - totalSpin ℓ b * totalSpin ℓ a : Observable X ℓ) =
      ∑ x : X, atSite x (spinMatrix ℓ a * spinMatrix ℓ b - spinMatrix ℓ b * spinMatrix ℓ a) := by
  have h1 : (totalSpin ℓ a * totalSpin ℓ b : Observable X ℓ) =
      ∑ x : X, ∑ y : X, atSite x (spinMatrix ℓ a) * atSite y (spinMatrix ℓ b) := by
    unfold totalSpin
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  have h2 : (totalSpin ℓ b * totalSpin ℓ a : Observable X ℓ) =
      ∑ x : X, ∑ y : X, atSite y (spinMatrix ℓ b) * atSite x (spinMatrix ℓ a) := by
    unfold totalSpin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · rw [atSite_mul, atSite_mul, atSite_sub_spinRotation]
  · intro y _ hyx
    rw [(atSite_commute hyx.symm (spinMatrix ℓ a) (spinMatrix ℓ b)).eq, sub_self]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- `[M^a, M^b] = i ∑_c ε_abc M^c`, in three lines. -/
theorem totalSpin_commutators :
    totalSpin ℓ 0 * totalSpin ℓ 1 - totalSpin ℓ 1 * totalSpin ℓ 0 =
        Complex.I • (totalSpin ℓ 2 : Observable X ℓ) ∧
      totalSpin ℓ 1 * totalSpin ℓ 2 - totalSpin ℓ 2 * totalSpin ℓ 1 =
        Complex.I • (totalSpin ℓ 0 : Observable X ℓ) ∧
      totalSpin ℓ 2 * totalSpin ℓ 0 - totalSpin ℓ 0 * totalSpin ℓ 2 =
        Complex.I • (totalSpin ℓ 1 : Observable X ℓ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [totalSpin_commutator, spin_commutator_12]
    simp only [atSite_smul_spinRotation, ← Finset.smul_sum, totalSpin]
  · rw [totalSpin_commutator, spin_commutator_23]
    simp only [atSite_smul_spinRotation, ← Finset.smul_sum, totalSpin]
  · rw [totalSpin_commutator, spin_commutator_31]
    simp only [atSite_smul_spinRotation, ← Finset.smul_sum, totalSpin]

/-! ### Polar form, matrix exponentials, and unitary rotations -/

private lemma exists_polar (x y : ℝ) :
    ∃ θ : ℝ, x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos θ ∧
      y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin θ := by
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · have hxy : x ^ 2 + y ^ 2 = 0 := by rw [hr] at hr_sq; linarith
    have hx : x = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hy : y = 0 := sq_eq_zero_iff.mp (by nlinarith)
    exact ⟨0, by simp [hr, hx], by simp [hr, hy]⟩
  · have hunit : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr)]
    have hc_le : (x / r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y / r)]
    have hc1 : -1 ≤ x / r := by by_contra h; push_neg at h; nlinarith
    have hc2 : x / r ≤ 1 := by by_contra h; push_neg at h; nlinarith
    have hsin : Real.sin (Real.arccos (x / r)) = |y / r| := by
      rw [Real.sin_arccos]
      have h1 : 1 - (x / r) ^ 2 = (y / r) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ y / r
    · refine ⟨Real.arccos (x / r), ?_, ?_⟩
      · rw [Real.cos_arccos hc1 hc2, mul_div_cancel₀ _ hr]
      · rw [hsin, abs_of_nonneg hy, mul_div_cancel₀ _ hr]
    · refine ⟨-Real.arccos (x / r), ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos hc1 hc2, mul_div_cancel₀ _ hr]
      · rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hy), neg_neg, mul_div_cancel₀ _ hr]

private lemma norm_euclidean_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = Real.sqrt (v 2 ^ 2 + Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = v 2 ^ 2 + (v 0 ^ 2 + v 1 ^ 2)
  ring

lemma trace_conjTranspose_mul_self_pos {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {E F : Matrix I I ℂ} (hEF : E * F = 1) :
    0 < (Eᴴ * E).trace.re := by
  have hsum : (Eᴴ * E).trace.re =
      ∑ σ : I, ∑ τ : I, ((E τ σ).re ^ 2 + (E τ σ).im ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [hsum]
  obtain ⟨σ₀⟩ := ‹Nonempty I›
  have h1 : (E * F) σ₀ σ₀ = 1 := by rw [hEF]; simp
  have hex : ∃ τ₀ : I, E σ₀ τ₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : (E * F) σ₀ σ₀ = 0 := by
      simp only [Matrix.mul_apply, hall, zero_mul, Finset.sum_const_zero]
    rw [this] at h1
    exact zero_ne_one h1
  obtain ⟨τ₀, hτ₀⟩ := hex
  refine Finset.sum_pos' (fun σ _ => Finset.sum_nonneg fun τ _ => by positivity) ?_
  refine ⟨τ₀, Finset.mem_univ τ₀, ?_⟩
  refine Finset.sum_pos' (fun τ _ => by positivity) ?_
  refine ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
  have hne : (E σ₀ τ₀).re ≠ 0 ∨ (E σ₀ τ₀).im ≠ 0 := by
    by_contra h
    push_neg at h
    exact hτ₀ (Complex.ext h.1 h.2)
  rcases hne with hr | hi
  · positivity
  · positivity

section ExpHelpers
open scoped Matrix.Norms.Operator

lemma matrix_commute_exp_left {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : Commute A B) : Commute (NormedSpace.exp A) B :=
  h.exp_left

lemma matrix_commute_exp_right {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : Commute A B) : Commute A (NormedSpace.exp B) :=
  h.exp_right

lemma hasDerivAt_matrix_exp_smul_right {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (NormedSpace.exp (t • A) * A) t :=
  hasDerivAt_exp_smul_const A t

lemma hasDerivAt_matrix_exp_smul_left {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t := by
  refine (hasDerivAt_matrix_exp_smul_right A t).congr_deriv ?_
  refine Commute.eq (Commute.exp_left ?_)
  show (t • A) * A = A * (t • A)
  simp only [smul_mul_assoc, mul_smul_comm]

lemma exp_mul_exp_neg {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  let f : ℝ → Matrix I I ℂ := fun t => NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))
  have hf : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 := hasDerivAt_matrix_exp_smul_right A t
    have h2 := hasDerivAt_matrix_exp_smul_left (-A) t
    refine (h1.mul h2).congr_deriv ?_
    change NormedSpace.exp (t • A) * A * NormedSpace.exp (t • (-A)) +
      NormedSpace.exp (t • A) * ((-A) * NormedSpace.exp (t • (-A))) = 0
    simp only [mul_assoc, neg_mul, mul_neg, add_neg_cancel]
  have hconst : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  have hf0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
  rw [hf0] at hconst
  simpa [f] using hconst

lemma exp_neg_mul_exp {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  simpa [neg_neg] using exp_mul_exp_neg (-A)

lemma exp_add_self {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ) :
    NormedSpace.exp (B + B) = NormedSpace.exp B * NormedSpace.exp B := by
  let f : ℝ → Matrix I I ℂ := fun t =>
    NormedSpace.exp (t • (-(B + B))) * (NormedSpace.exp (t • B) * NormedSpace.exp (t • B))
  have hf : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h0 := hasDerivAt_matrix_exp_smul_right (-(B + B)) t
    have h1 := hasDerivAt_matrix_exp_smul_left B t
    refine (h0.mul (h1.mul h1)).congr_deriv ?_
    change NormedSpace.exp (t • (-(B + B))) * (-(B + B)) *
        (NormedSpace.exp (t • B) * NormedSpace.exp (t • B)) +
      NormedSpace.exp (t • (-(B + B))) *
        (B * NormedSpace.exp (t • B) * NormedSpace.exp (t • B) +
          NormedSpace.exp (t • B) * (B * NormedSpace.exp (t • B))) = 0
    have hcomm : NormedSpace.exp (t • B) * B = B * NormedSpace.exp (t • B) := by
      refine Commute.eq (Commute.exp_left ?_)
      show (t • B) * B = B * (t • B)
      simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc (NormedSpace.exp (t • B)) B (NormedSpace.exp (t • B)), hcomm]
    simp only [neg_add, add_mul, mul_add, neg_mul, mul_neg, mul_assoc]
    abel
  have hconst : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  have hf0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
  have hf1 : NormedSpace.exp (-(B + B)) * (NormedSpace.exp B * NormedSpace.exp B) = 1 := by
    rw [hf0] at hconst
    simpa [f] using hconst
  calc NormedSpace.exp (B + B)
      = NormedSpace.exp (B + B) *
          (NormedSpace.exp (-(B + B)) * (NormedSpace.exp B * NormedSpace.exp B)) := by
          rw [hf1, mul_one]
    _ = (NormedSpace.exp (B + B) * NormedSpace.exp (-(B + B))) *
          (NormedSpace.exp B * NormedSpace.exp B) := by simp only [mul_assoc]
    _ = NormedSpace.exp B * NormedSpace.exp B := by rw [exp_mul_exp_neg, one_mul]

lemma exp_unitary_conjTranspose {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • (Complex.I • M)))ᴴ = NormedSpace.exp (θ • (-(Complex.I • M))) := by
  have hstar : (θ • (Complex.I • M))ᴴ = θ • (-(Complex.I • M)) := by
    rw [← Complex.coe_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hM.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg,
      Complex.coe_smul]
  rw [← hstar]
  simp only [Matrix.exp_conjTranspose]

lemma exp_unitary_mul_conjTranspose {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (θ • (Complex.I • M)) * (NormedSpace.exp (θ • (Complex.I • M)))ᴴ = 1 := by
  rw [exp_unitary_conjTranspose hM θ, smul_neg]
  exact exp_mul_exp_neg _

lemma exp_unitary_conjTranspose_mul {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • (Complex.I • M)))ᴴ * NormedSpace.exp (θ • (Complex.I • M)) = 1 := by
  rw [exp_unitary_conjTranspose hM θ, smul_neg]
  exact exp_neg_mul_exp _

private lemma exp_conj_self {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (θ : ℝ) :
    NormedSpace.exp (θ • (Complex.I • A)) * A * NormedSpace.exp (θ • (-(Complex.I • A))) = A := by
  have hcomm : Commute A (NormedSpace.exp (θ • (-(Complex.I • A)))) := by
    refine Commute.exp_right ?_
    show A * (θ • (-(Complex.I • A))) = (θ • (-(Complex.I • A))) * A
    simp only [smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg]
  rw [mul_assoc, hcomm.eq, ← mul_assoc, smul_neg, exp_mul_exp_neg, one_mul]

lemma exp_conj_rot {I : Type} [Fintype I] [DecidableEq I]
    {A B C : Matrix I I ℂ}
    (hAB : A * B - B * A = Complex.I • C)
    (hAC : A * C - C * A = -(Complex.I • B)) (θ : ℝ) :
    NormedSpace.exp (θ • (Complex.I • A)) * B * NormedSpace.exp (θ • (-(Complex.I • A))) =
      (Real.cos θ : ℂ) • B - (Real.sin θ : ℂ) • C := by
  rw [Complex.coe_smul, Complex.coe_smul]
  let X : Matrix I I ℂ := Complex.I • A
  have hXB : X * B - B * X = -C := by
    dsimp only [X]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hAB, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hXC : X * C - C * X = B := by
    dsimp only [X]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hAC, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg]
  let f : ℝ → Matrix I I ℂ := fun t =>
    NormedSpace.exp (t • (-X)) * (Real.cos t • B - Real.sin t • C) *
      NormedSpace.exp (t • X)
  have hf : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 := hasDerivAt_matrix_exp_smul_right (-X) t
    have h2 : HasDerivAt (fun s : ℝ => Real.cos s • B - Real.sin s • C)
        ((-Real.sin t) • B - Real.cos t • C) t :=
      ((Real.hasDerivAt_cos t).smul_const B).sub ((Real.hasDerivAt_sin t).smul_const C)
    have h3 := hasDerivAt_matrix_exp_smul_left X t
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    change (NormedSpace.exp (t • (-X)) * (-X) * (Real.cos t • B - Real.sin t • C) +
        NormedSpace.exp (t • (-X)) * ((-Real.sin t) • B - Real.cos t • C)) *
        NormedSpace.exp (t • X) +
      NormedSpace.exp (t • (-X)) * (Real.cos t • B - Real.sin t • C) *
        (X * NormedSpace.exp (t • X)) = 0
    have hmid :
        (-X) * (Real.cos t • B - Real.sin t • C) + ((-Real.sin t) • B - Real.cos t • C) +
          (Real.cos t • B - Real.sin t • C) * X = 0 := by
      have h1' : (-X) * (Real.cos t • B - Real.sin t • C) +
          (Real.cos t • B - Real.sin t • C) * X =
          Real.cos t • (B * X - X * B) - Real.sin t • (C * X - X * C) := by
        simp only [mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_neg]
        abel
      have hBX : B * X - X * B = C := by rw [← neg_sub, hXB, neg_neg]
      have hCX : C * X - X * C = -B := by rw [← neg_sub, hXC]
      calc (-X) * (Real.cos t • B - Real.sin t • C) + ((-Real.sin t) • B - Real.cos t • C) +
            (Real.cos t • B - Real.sin t • C) * X
          = ((-X) * (Real.cos t • B - Real.sin t • C) +
              (Real.cos t • B - Real.sin t • C) * X) +
            ((-Real.sin t) • B - Real.cos t • C) := by abel
        _ = (Real.cos t • C - Real.sin t • (-B)) + ((-Real.sin t) • B - Real.cos t • C) := by
            rw [h1', hBX, hCX]
        _ = 0 := by simp only [smul_neg, neg_smul, sub_neg_eq_add]; abel
    calc (NormedSpace.exp (t • (-X)) * (-X) * (Real.cos t • B - Real.sin t • C) +
            NormedSpace.exp (t • (-X)) * ((-Real.sin t) • B - Real.cos t • C)) *
            NormedSpace.exp (t • X) +
          NormedSpace.exp (t • (-X)) * (Real.cos t • B - Real.sin t • C) *
            (X * NormedSpace.exp (t • X))
        = NormedSpace.exp (t • (-X)) *
            ((-X) * (Real.cos t • B - Real.sin t • C) +
              ((-Real.sin t) • B - Real.cos t • C) +
              (Real.cos t • B - Real.sin t • C) * X) *
            NormedSpace.exp (t • X) := by
            simp only [mul_add, add_mul, mul_assoc]
      _ = 0 := by rw [hmid, mul_zero, zero_mul]
  have hconst : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) θ 0
  have hf0 : f 0 = B := by simp [f, NormedSpace.exp_zero]
  have hE1 : NormedSpace.exp (θ • X) * NormedSpace.exp (θ • (-X)) = 1 := by
    rw [smul_neg]
    exact exp_mul_exp_neg _
  have hEq : NormedSpace.exp (θ • (-X)) * (Real.cos θ • B - Real.sin θ • C) *
      NormedSpace.exp (θ • X) = B := by
    rw [hf0] at hconst
    exact hconst
  calc NormedSpace.exp (θ • X) * B * NormedSpace.exp (θ • (-X))
      = NormedSpace.exp (θ • X) *
          (NormedSpace.exp (θ • (-X)) * (Real.cos θ • B - Real.sin θ • C) *
            NormedSpace.exp (θ • X)) *
          NormedSpace.exp (θ • (-X)) := by rw [hEq]
    _ = (NormedSpace.exp (θ • X) * NormedSpace.exp (θ • (-X))) *
          (Real.cos θ • B - Real.sin θ • C) *
          (NormedSpace.exp (θ • X) * NormedSpace.exp (θ • (-X))) := by
          simp only [mul_assoc]
    _ = Real.cos θ • B - Real.sin θ • C := by rw [hE1, one_mul, mul_one]

lemma exp_conj_rot_other {I : Type} [Fintype I] [DecidableEq I]
    {A B C : Matrix I I ℂ}
    (hAB : A * B - B * A = Complex.I • C)
    (hAC : A * C - C * A = -(Complex.I • B)) (θ : ℝ) :
    NormedSpace.exp (θ • (Complex.I • A)) * C * NormedSpace.exp (θ • (-(Complex.I • A))) =
      (Real.sin θ : ℂ) • B + (Real.cos θ : ℂ) • C := by
  have h1 : A * C - C * A = Complex.I • (-B) := by
    rw [smul_neg, hAC]
  have h2 : A * (-B) - (-B) * A = -(Complex.I • C) := by
    rw [← hAB]
    simp only [mul_neg, neg_mul]
    abel
  rw [exp_conj_rot h1 h2 θ, smul_neg, sub_neg_eq_add, add_comm]

private lemma rotate_plane {I : Type} [Fintype I] [DecidableEq I]
    {A B C : Matrix I I ℂ} (hA : A.IsHermitian)
    (hAB : A * B - B * A = Complex.I • C)
    (hAC : A * C - C * A = -(Complex.I • B))
    (x y : ℝ) :
    ∃ θ : ℝ,
      NormedSpace.exp (θ • (Complex.I • A)) * ((x : ℂ) • B + (y : ℂ) • C) *
        (NormedSpace.exp (θ • (Complex.I • A)))ᴴ =
        (Real.sqrt (x ^ 2 + y ^ 2) : ℂ) • B := by
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  obtain ⟨θ, hx, hy⟩ := exists_polar x y
  change x = r * Real.cos θ at hx
  change y = r * Real.sin θ at hy
  refine ⟨θ, ?_⟩
  set U := NormedSpace.exp (θ • (Complex.I • A))
  have hUh : Uᴴ = NormedSpace.exp (θ • (-(Complex.I • A))) :=
    exp_unitary_conjTranspose hA θ
  have hUB : U * B * Uᴴ = (Real.cos θ : ℂ) • B - (Real.sin θ : ℂ) • C := by
    rw [hUh]; exact exp_conj_rot hAB hAC θ
  have hUC : U * C * Uᴴ = (Real.sin θ : ℂ) • B + (Real.cos θ : ℂ) • C := by
    rw [hUh]; exact exp_conj_rot_other hAB hAC θ
  have hcB : (x : ℂ) * (Real.cos θ : ℂ) + (y : ℂ) * (Real.sin θ : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    calc x * Real.cos θ + y * Real.sin θ
        = r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hx, hy]; ring
      _ = r := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hcC : (y : ℂ) * (Real.cos θ : ℂ) - (x : ℂ) * (Real.sin θ : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_zero]
    congr 1
    rw [hx, hy]; ring
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [hUB, hUC]
  simp only [smul_sub, smul_add, smul_smul]
  calc ((x : ℂ) * (Real.cos θ : ℂ)) • B - ((x : ℂ) * (Real.sin θ : ℂ)) • C +
        (((y : ℂ) * (Real.sin θ : ℂ)) • B + ((y : ℂ) * (Real.cos θ : ℂ)) • C)
      = ((x : ℂ) * (Real.cos θ : ℂ) + (y : ℂ) * (Real.sin θ : ℂ)) • B +
        ((y : ℂ) * (Real.cos θ : ℂ) - (x : ℂ) * (Real.sin θ : ℂ)) • C := by
        simp only [add_smul, sub_smul]; abel
    _ = (r : ℂ) • B := by rw [hcB, hcC, zero_smul, add_zero]

lemma exp_conj_unitary {I : Type} [Fintype I] [DecidableEq I]
    {U A : Matrix I I ℂ} (hUU : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1) :
    U * NormedSpace.exp A * Uᴴ = NormedSpace.exp (U * A * Uᴴ) := by
  let B : Matrix I I ℂ := U * A * Uᴴ
  let f : ℝ → Matrix I I ℂ := fun t =>
    NormedSpace.exp (t • (-B)) * (U * NormedSpace.exp (t • A) * Uᴴ)
  have hf : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 := hasDerivAt_matrix_exp_smul_right (-B) t
    have h2 := ((hasDerivAt_matrix_exp_smul_left A t).const_mul U).mul_const Uᴴ
    refine (h1.mul h2).congr_deriv ?_
    change NormedSpace.exp (t • (-B)) * (-B) * (U * NormedSpace.exp (t • A) * Uᴴ) +
      NormedSpace.exp (t • (-B)) * (U * (A * NormedSpace.exp (t • A)) * Uᴴ) = 0
    have hstep : U * (A * NormedSpace.exp (t • A)) * Uᴴ =
        B * (U * NormedSpace.exp (t • A) * Uᴴ) := by
      dsimp only [B]
      calc U * (A * NormedSpace.exp (t • A)) * Uᴴ
          = U * A * NormedSpace.exp (t • A) * Uᴴ := by simp only [mul_assoc]
        _ = U * A * (Uᴴ * U) * NormedSpace.exp (t • A) * Uᴴ := by rw [hU'U, mul_one]
        _ = U * A * Uᴴ * (U * NormedSpace.exp (t • A) * Uᴴ) := by simp only [mul_assoc]
    rw [hstep]
    simp only [mul_assoc, neg_mul, mul_neg, neg_add_cancel]
  have hconst : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  have hf0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero, hUU]
  have hf1 : NormedSpace.exp (-B) * (U * NormedSpace.exp A * Uᴴ) = 1 := by
    rw [hf0] at hconst
    simpa [f] using hconst
  have hEB : NormedSpace.exp B * NormedSpace.exp (-B) = 1 := exp_mul_exp_neg B
  calc U * NormedSpace.exp A * Uᴴ
      = (NormedSpace.exp B * NormedSpace.exp (-B)) * (U * NormedSpace.exp A * Uᴴ) := by
        rw [hEB, one_mul]
    _ = NormedSpace.exp B * (NormedSpace.exp (-B) * (U * NormedSpace.exp A * Uᴴ)) := by
        rw [mul_assoc]
    _ = NormedSpace.exp B := by rw [hf1, mul_one]

lemma exp_isHermitian_posSemidef_and_trace_pos {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosSemidef ∧ 0 < (NormedSpace.exp A).trace.re := by
  let B : Matrix I I ℂ := (1 / 2 : ℂ) • A
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
    congr 1
    simp [Complex.star_def]
  have hBB : B + B = A := by
    dsimp only [B]
    rw [← add_smul]
    norm_num
  have hEA : NormedSpace.exp A = (NormedSpace.exp B)ᴴ * NormedSpace.exp B := by
    rw [hB.exp.eq, ← exp_add_self B, hBB]
  have hinv : NormedSpace.exp B * NormedSpace.exp (-B) = 1 := exp_mul_exp_neg B
  refine ⟨?_, ?_⟩
  · rw [hEA]
    exact Matrix.posSemidef_conjTranspose_mul_self (NormedSpace.exp B)
  · rw [hEA]
    exact trace_conjTranspose_mul_self_pos hinv

end ExpHelpers

/-- **A rotation to the third axis**: a unitary matrix that commutes with everything that commutes with
the total spin. -/
theorem exists_rotation (v : EuclideanSpace ℝ (Fin 3)) : ∃ U : Observable X ℓ,
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ U * spinAlong X ℓ v * Uᴴ = (‖v‖ : ℂ) • totalSpin ℓ 2 ∧
      ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U := by
  obtain ⟨h01, h12, h20⟩ := totalSpin_commutators (X := X) (ℓ := ℓ)
  have h21 : (totalSpin ℓ 2 * totalSpin ℓ 1 - totalSpin ℓ 1 * totalSpin ℓ 2 : Observable X ℓ) =
      -(Complex.I • totalSpin ℓ 0) := by rw [← neg_sub, h12]
  have h10 : (totalSpin ℓ 1 * totalSpin ℓ 0 - totalSpin ℓ 0 * totalSpin ℓ 1 : Observable X ℓ) =
      -(Complex.I • totalSpin ℓ 2) := by rw [← neg_sub, h01]
  set ρ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  obtain ⟨φ, hrot1⟩ :=
    rotate_plane (totalSpin_isHermitian (X := X) (ℓ := ℓ) 2) h20 h21 (v 0) (v 1)
  obtain ⟨α, hrot2⟩ :=
    rotate_plane (totalSpin_isHermitian (X := X) (ℓ := ℓ) 1) h12 h10 (v 2) ρ
  set U₁ : Observable X ℓ := NormedSpace.exp (φ • (Complex.I • totalSpin ℓ 2))
  set U₂ : Observable X ℓ := NormedSpace.exp (α • (Complex.I • totalSpin ℓ 1))
  change U₁ * ((v 0 : ℂ) • totalSpin ℓ 0 + (v 1 : ℂ) • totalSpin ℓ 1) * U₁ᴴ =
    (ρ : ℂ) • totalSpin ℓ 0 at hrot1
  have hU₁_h : U₁ᴴ = NormedSpace.exp (φ • (-(Complex.I • totalSpin ℓ 2))) :=
    exp_unitary_conjTranspose (totalSpin_isHermitian 2) φ
  have hU₁_r : U₁ * U₁ᴴ = 1 := exp_unitary_mul_conjTranspose (totalSpin_isHermitian 2) φ
  have hU₁_l : U₁ᴴ * U₁ = 1 := exp_unitary_conjTranspose_mul (totalSpin_isHermitian 2) φ
  have hU₂_r : U₂ * U₂ᴴ = 1 := exp_unitary_mul_conjTranspose (totalSpin_isHermitian 1) α
  have hU₂_l : U₂ᴴ * U₂ = 1 := exp_unitary_conjTranspose_mul (totalSpin_isHermitian 1) α
  have hU₁2 : U₁ * totalSpin ℓ 2 * U₁ᴴ = totalSpin ℓ 2 := by
    rw [hU₁_h]; exact exp_conj_self (totalSpin ℓ 2) φ
  have hstep1 : U₁ * spinAlong X ℓ v * U₁ᴴ =
      (v 2 : ℂ) • totalSpin ℓ 2 + (ρ : ℂ) • totalSpin ℓ 0 := by
    rw [spinAlong, Fin.sum_univ_three]
    calc U₁ * ((v 0 : ℂ) • totalSpin ℓ 0 + (v 1 : ℂ) • totalSpin ℓ 1 +
          (v 2 : ℂ) • totalSpin ℓ 2) * U₁ᴴ
        = U₁ * ((v 0 : ℂ) • totalSpin ℓ 0 + (v 1 : ℂ) • totalSpin ℓ 1) * U₁ᴴ +
          (v 2 : ℂ) • (U₁ * totalSpin ℓ 2 * U₁ᴴ) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = (ρ : ℂ) • totalSpin ℓ 0 + (v 2 : ℂ) • totalSpin ℓ 2 := by
          rw [hrot1, hU₁2]
      _ = (v 2 : ℂ) • totalSpin ℓ 2 + (ρ : ℂ) • totalSpin ℓ 0 := add_comm _ _
  have hstep2 : U₂ * ((v 2 : ℂ) • totalSpin ℓ 2 + (ρ : ℂ) • totalSpin ℓ 0) * U₂ᴴ =
      (‖v‖ : ℂ) • totalSpin ℓ 2 := by
    rw [hrot2]
    congr 1
    exact congrArg Complex.ofReal (norm_euclidean_fin3 v).symm
  refine ⟨U₂ * U₁, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc U₂ * U₁ * (U₁ᴴ * U₂ᴴ) = U₂ * (U₁ * U₁ᴴ) * U₂ᴴ := by simp only [mul_assoc]
      _ = 1 := by rw [hU₁_r, mul_one, hU₂_r]
  · rw [Matrix.conjTranspose_mul]
    calc U₁ᴴ * U₂ᴴ * (U₂ * U₁) = U₁ᴴ * (U₂ᴴ * U₂) * U₁ := by simp only [mul_assoc]
      _ = 1 := by rw [hU₂_l, mul_one, hU₁_l]
  · rw [Matrix.conjTranspose_mul]
    calc U₂ * U₁ * spinAlong X ℓ v * (U₁ᴴ * U₂ᴴ)
        = U₂ * (U₁ * spinAlong X ℓ v * U₁ᴴ) * U₂ᴴ := by simp only [mul_assoc]
      _ = (‖v‖ : ℂ) • totalSpin ℓ 2 := by rw [hstep1, hstep2]
  · intro G hG
    have hGU₁ : Commute G U₁ := by
      refine matrix_commute_exp_right ?_
      show G * (φ • (Complex.I • totalSpin ℓ 2)) = (φ • (Complex.I • totalSpin ℓ 2)) * G
      simp only [mul_smul_comm, smul_mul_assoc, (hG 2).eq]
    have hGU₂ : Commute G U₂ := by
      refine matrix_commute_exp_right ?_
      show G * (α • (Complex.I • totalSpin ℓ 1)) = (α • (Complex.I • totalSpin ℓ 1)) * G
      simp only [mul_smul_comm, smul_mul_assoc, (hG 1).eq]
    exact hGU₂.mul_right hGU₁

/-! ### Rotational invariance of moments, exponentials, and the Casimir -/

private lemma conj_pow {I : Type} [Fintype I] [DecidableEq I]
    {U A : Matrix I I ℂ} (hUU : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1) (k : ℕ) :
    U * A ^ k * Uᴴ = (U * A * Uᴴ) ^ k := by
  induction k with
  | zero => simp [hUU]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc U * (A ^ k * A) * Uᴴ
        = U * A ^ k * (Uᴴ * U) * A * Uᴴ := by rw [hU'U, mul_one]; simp only [mul_assoc]
      _ = U * A ^ k * Uᴴ * (U * A * Uᴴ) := by simp only [mul_assoc]

lemma trace_conj_comm {I : Type} [Fintype I] [DecidableEq I]
    {U A G : Matrix I I ℂ} (hU'U : Uᴴ * U = 1) (hG : Commute G U) :
    (U * A * Uᴴ * G).trace = (A * G).trace := by
  calc (U * A * Uᴴ * G).trace
      = (U * (A * Uᴴ * G)).trace := by simp only [mul_assoc]
    _ = (A * Uᴴ * G * U).trace := Matrix.trace_mul_comm _ _
    _ = (A * Uᴴ * (G * U)).trace := by simp only [mul_assoc]
    _ = (A * Uᴴ * (U * G)).trace := by rw [hG.eq]
    _ = (A * (Uᴴ * U) * G).trace := by simp only [mul_assoc]
    _ = (A * G).trace := by rw [hU'U, mul_one]

/-- **All components have the same moments.** -/
theorem moment_rotation {G : Observable X ℓ} (h : SpinInvariant G) (v : EuclideanSpace ℝ (Fin 3))
    (k : ℕ) : spinMean G (spinAlong X ℓ v ^ k) = ‖v‖ ^ k * spinMean G (totalSpin ℓ 2 ^ k) := by
  obtain ⟨U, hUU, hU'U, hrot, hcomm⟩ := exists_rotation (X := X) (ℓ := ℓ) v
  have htr : (spinAlong X ℓ v ^ k * G).trace =
      ((‖v‖ ^ k : ℝ) : ℂ) * (totalSpin ℓ 2 ^ k * G).trace := by
    calc (spinAlong X ℓ v ^ k * G).trace
        = (U * spinAlong X ℓ v ^ k * Uᴴ * G).trace :=
          (trace_conj_comm hU'U (hcomm G h.comm)).symm
      _ = ((U * spinAlong X ℓ v * Uᴴ) ^ k * G).trace := by rw [conj_pow hUU hU'U k]
      _ = (((‖v‖ : ℂ) • totalSpin ℓ 2) ^ k * G).trace := by rw [hrot]
      _ = (((‖v‖ : ℂ) ^ k • totalSpin ℓ 2 ^ k) * G).trace := by rw [smul_pow]
      _ = ((‖v‖ : ℂ) ^ k • (totalSpin ℓ 2 ^ k * G)).trace := by rw [smul_mul_assoc]
      _ = (‖v‖ : ℂ) ^ k * (totalSpin ℓ 2 ^ k * G).trace := by
          rw [Matrix.trace_smul, smul_eq_mul]
      _ = ((‖v‖ ^ k : ℝ) : ℂ) * (totalSpin ℓ 2 ^ k * G).trace := by
          rw [Complex.ofReal_pow]
    refine congrArg (fun M : Observable X ℓ => ((‖v‖ ^ k : ℝ) : ℂ) * (M * G).trace) ?_
    induction k with
    | zero =>
      simp only [pow_zero]
    | succ _ _ =>
      simp only [pow_succ]
  rw [spinMean, spinMean, htr, mul_div_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private def matrixExpClassical {I : Type} [Fintype I] (A : Matrix I I ℂ) : Matrix I I ℂ :=
  NormedSpace.exp A

private lemma matrix_exp_eq_classical {I : Type} [Fintype I] [instD : DecidableEq I]
    (A : Matrix I I ℂ) :
    NormedSpace.exp A = matrixExpClassical A := by
  have hD : instD = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hD
  rfl

theorem exp_rotation {G : Observable X ℓ} (h : SpinInvariant G) (v : EuclideanSpace ℝ (Fin 3)) :
    spinMean G (NormedSpace.exp (spinAlong X ℓ v)) =
      spinMean G (NormedSpace.exp ((‖v‖ : ℂ) • totalSpin ℓ 2)) := by
  obtain ⟨U, hUU, hU'U, hrot, hcomm⟩ := exists_rotation (X := X) (ℓ := ℓ) v
  have htr : (NormedSpace.exp (spinAlong X ℓ v) * G).trace =
      (NormedSpace.exp ((‖v‖ : ℂ) • totalSpin ℓ 2) * G).trace := by
    calc (NormedSpace.exp (spinAlong X ℓ v) * G).trace
        = (U * NormedSpace.exp (spinAlong X ℓ v) * Uᴴ * G).trace :=
          (trace_conj_comm hU'U (hcomm G h.comm)).symm
      _ = (NormedSpace.exp (U * spinAlong X ℓ v * Uᴴ) * G).trace := by
          rw [exp_conj_unitary hUU hU'U]
      _ = (NormedSpace.exp ((‖v‖ : ℂ) • totalSpin ℓ 2) * G).trace := by rw [hrot]
    refine congrArg (fun M : Observable X ℓ => (M * G).trace) ?_
    exact Eq.trans (@matrix_exp_eq_classical _ _ _ _) (Eq.symm (@matrix_exp_eq_classical _ _ _ _))
  simp only [spinMean, htr]

private lemma spinMean_add (G A B : Observable X ℓ) :
    spinMean G (A + B) = spinMean G A + spinMean G B := by
  simp only [spinMean, add_mul, Matrix.trace_add, add_div, Complex.add_re]

/-- The mean of the square of the total spin. -/
theorem casimir_mean {G : Observable X ℓ} (h : SpinInvariant G) :
    spinMean G (casimir X ℓ) = 3 * spinMean G (totalSpin ℓ 2 * totalSpin ℓ 2) := by
  have hcomp : ∀ a : Fin 3,
      spinMean G (totalSpin ℓ a * totalSpin ℓ a) =
        spinMean G (totalSpin ℓ 2 * totalSpin ℓ 2) := by
    intro a
    let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun b : Fin 3 => if b = a then (1 : ℝ) else 0
    have he : ∀ b : Fin 3, e b = if b = a then 1 else 0 := fun _ => rfl
    have hspin : spinAlong X ℓ e = totalSpin ℓ a := by
      rw [spinAlong, Finset.sum_eq_single a]
      · simp [he]
      · intro b _ hba; simp [he, hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hnorm : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single a]
      · simp [he]
      · intro b _ hba; simp [he, hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hm := moment_rotation h e 2
    simp only [hspin, hnorm, one_pow, one_mul, sq] at hm
    exact hm
  rw [casimir, Fin.sum_univ_three, spinMean_add, spinMean_add, hcomp 0, hcomp 1, hcomp 2]
  ring

/-! ### Gibbs states and the torus Hamiltonian -/

lemma commute_smul_left {I : Type} [Fintype I] (c : ℂ) {A B : Matrix I I ℂ}
    (h : Commute A B) : Commute (c • A) B := by
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, h.eq]

private lemma commute_sum_left {ι R : Type*} [NonUnitalNonAssocSemiring R]
    {s : Finset ι} {f : ι → R} {b : R} (h : ∀ i ∈ s, Commute (f i) b) :
    Commute (∑ i ∈ s, f i) b := by
  rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

/-- The Gibbs matrix of a Hamiltonian that commutes with the total spin. -/
theorem gibbs_invariant [Nonempty X] {H : Observable X ℓ} (hH : H.IsHermitian)
    (hc : ∀ a, Commute H (totalSpin ℓ a)) (β : ℝ) :
    SpinInvariant (NormedSpace.exp (-(β : ℂ) • H)) := by
  have hA : (-(β : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp [Complex.star_def]
  haveI : Nonempty (X → Fin (ℓ + 1)) := ⟨fun _ => 0⟩
  obtain ⟨hpos, htr⟩ := exp_isHermitian_posSemidef_and_trace_pos hA
  exact ⟨hpos, fun a => matrix_commute_exp_left (commute_smul_left _ (hc a)), htr⟩

private lemma spinDot_isHermitian (x y : X) : (spinDot (X := X) ℓ x y).IsHermitian := by
  rw [Matrix.IsHermitian, spinDot, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, atSite_conjTranspose_spinRotation, atSite_conjTranspose_spinRotation,
    (spinMatrix_isHermitian_spinRotation a).eq]
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact (atSite_commute hxy _ _).eq.symm

private lemma atSite_comm_left {x y : X} (hxy : x ≠ y)
    (A B C : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x A * atSite y B * atSite x C - atSite x C * (atSite x A * atSite y B) =
      atSite x (A * C - C * A) * atSite y B := by
  have hBC : atSite (X := X) y B * atSite x C = atSite x C * atSite y B :=
    (atSite_commute hxy.symm B C).eq
  calc atSite x A * atSite y B * atSite x C - atSite x C * (atSite x A * atSite y B)
      = atSite x A * (atSite y B * atSite x C) - (atSite x C * atSite x A) * atSite y B := by
        simp only [mul_assoc]
    _ = atSite x A * (atSite x C * atSite y B) - (atSite x C * atSite x A) * atSite y B := by
        rw [hBC]
    _ = (atSite x A * atSite x C - atSite x C * atSite x A) * atSite y B := by
        simp only [mul_assoc, sub_mul]
    _ = atSite x (A * C - C * A) * atSite y B := by
        rw [atSite_mul, atSite_mul, atSite_sub_spinRotation]

private lemma atSite_comm_right {x y : X} (hxy : x ≠ y)
    (A B C : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x A * atSite y B * atSite y C - atSite y C * (atSite x A * atSite y B) =
      atSite x A * atSite y (B * C - C * B) := by
  have hCA : atSite (X := X) y C * atSite x A = atSite x A * atSite y C :=
    (atSite_commute hxy.symm C A).eq
  calc atSite x A * atSite y B * atSite y C - atSite y C * (atSite x A * atSite y B)
      = atSite x A * (atSite y B * atSite y C) - (atSite y C * atSite x A) * atSite y B := by
        simp only [mul_assoc]
    _ = atSite x A * (atSite y B * atSite y C) - (atSite x A * atSite y C) * atSite y B := by
        rw [hCA]
    _ = atSite x A * (atSite y B * atSite y C - atSite y C * atSite y B) := by
        simp only [mul_assoc, mul_sub]
    _ = atSite x A * atSite y (B * C - C * B) := by
        rw [atSite_mul, atSite_mul, atSite_sub_spinRotation]

private lemma spinDot_commute_pair {x y : X} (hxy : x ≠ y) (a : Fin 3) :
    (spinDot (X := X) ℓ x y * atSite x (spinMatrix ℓ a) -
        atSite x (spinMatrix ℓ a) * spinDot ℓ x y) +
      (spinDot ℓ x y * atSite y (spinMatrix ℓ a) -
        atSite y (spinMatrix ℓ a) * spinDot ℓ x y) = 0 := by
  have h1 : spinDot (X := X) ℓ x y * atSite x (spinMatrix ℓ a) -
      atSite x (spinMatrix ℓ a) * spinDot ℓ x y =
      ∑ b : Fin 3, atSite x (spinMatrix ℓ b * spinMatrix ℓ a -
        spinMatrix ℓ a * spinMatrix ℓ b) * atSite y (spinMatrix ℓ b) := by
    simp only [spinDot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => atSite_comm_left hxy _ _ _
  have h2 : spinDot (X := X) ℓ x y * atSite y (spinMatrix ℓ a) -
      atSite y (spinMatrix ℓ a) * spinDot ℓ x y =
      ∑ b : Fin 3, atSite x (spinMatrix ℓ b) *
        atSite y (spinMatrix ℓ b * spinMatrix ℓ a - spinMatrix ℓ a * spinMatrix ℓ b) := by
    simp only [spinDot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => atSite_comm_right hxy _ _ _
  rw [h1, h2, Fin.sum_univ_three, Fin.sum_univ_three]
  have hc10 : spinMatrix ℓ 1 * spinMatrix ℓ 0 - spinMatrix ℓ 0 * spinMatrix ℓ 1 =
      -(Complex.I • spinMatrix ℓ 2) := by rw [← neg_sub, spin_commutator_12]
  have hc21 : spinMatrix ℓ 2 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 2 =
      -(Complex.I • spinMatrix ℓ 0) := by rw [← neg_sub, spin_commutator_23]
  have hc02 : spinMatrix ℓ 0 * spinMatrix ℓ 2 - spinMatrix ℓ 2 * spinMatrix ℓ 0 =
      -(Complex.I • spinMatrix ℓ 1) := by rw [← neg_sub, spin_commutator_31]
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · simp only [sub_self, hc10, spin_commutator_31, atSite_zero, atSite_neg, atSite_smul_spinRotation,
      zero_mul, mul_zero, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    abel
  · simp only [sub_self, spin_commutator_12, hc21, atSite_zero, atSite_neg, atSite_smul_spinRotation,
      zero_mul, mul_zero, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    abel
  · simp only [sub_self, hc02, spin_commutator_23, atSite_zero, atSite_neg, atSite_smul_spinRotation,
      zero_mul, mul_zero, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    abel

private lemma spinDot_commute_totalSpin (x y : X) (a : Fin 3) :
    Commute (spinDot (X := X) ℓ x y) (totalSpin ℓ a) := by
  by_cases hxy : x = y
  · subst hxy
    have hdot : spinDot (X := X) ℓ x x =
        (((ℓ : ℂ) / 2 * ((ℓ : ℂ) / 2 + 1)) : ℂ) • (1 : Observable X ℓ) := by
      rw [spinDot]
      simp_rw [atSite_mul]
      rw [← atSite_sum_spinRotation, spin_casimir, atSite_smul_spinRotation, atSite_one]
    rw [hdot]
    exact commute_smul_left _ (Commute.one_left _)
  · rw [Commute, SemiconjBy, ← sub_eq_zero]
    rw [totalSpin, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hsub : ∑ z : X, (spinDot (X := X) ℓ x y * atSite z (spinMatrix ℓ a) -
        atSite z (spinMatrix ℓ a) * spinDot ℓ x y) =
      ∑ z ∈ ({x, y} : Finset X), (spinDot (X := X) ℓ x y * atSite z (spinMatrix ℓ a) -
        atSite z (spinMatrix ℓ a) * spinDot ℓ x y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hcomm : Commute (spinDot (X := X) ℓ x y) (atSite z (spinMatrix ℓ a)) := by
        rw [spinDot]
        refine commute_sum_left fun b _ => ?_
        exact (atSite_commute (Ne.symm hz.1) _ _).mul_left (atSite_commute (Ne.symm hz.2) _ _)
      rw [hcomm.eq, sub_self]
    rw [hsub, Finset.sum_pair hxy]
    exact spinDot_commute_pair hxy a

private lemma spinDot_commute_totalSpin' [instD : DecidableEq X] (x y : X) (a : Fin 3) :
    Commute (spinDot (X := X) ℓ x y) (totalSpin ℓ a) := by
  have h := spinDot_commute_totalSpin (X := X) (ℓ := ℓ) x y a
  have hD : instD = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hD
  exact h

/-- The Hamiltonian of the torus is Hermitian and commutes with the total spin. -/
theorem torus_invariant {d : ℕ} (C : HeisenbergFerromagnet.FiniteRangeCoupling d) (L : ℕ) [NeZero L] :
    (torusHamiltonian C L).IsHermitian ∧
      ∀ a, Commute (torusHamiltonian C L) (totalSpin C.S_twice a) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, torusHamiltonian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum]
    congr 1
    · simp [Complex.star_def]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.conjTranspose_smul, (spinDot_isHermitian x _).eq]
      congr 1
      simp [Complex.star_def]
  · intro a
    rw [torusHamiltonian]
    exact commute_smul_left _ <| commute_sum_left fun x _ =>
      commute_sum_left fun v _ =>
        commute_smul_left _ (spinDot_commute_totalSpin' x _ a)

end HeisenbergDyson
