-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalModelState
public import HeisenbergFerromagnet.Spherical.SinhSincAndDuhamel

@[expose] public section

/-!
# The moments and the exponential moments of the tilted state

The moments of `u · M / V` are compared with those of `m u₃` by the mean square of
`u · M / V - m u₃`, which the square of the total spin bounds, (10.13) to (10.15). The mean of
`exp (t u · M / V)` is a quotient of two partition ratios up to a commutator, (10.6) to (10.8).
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg

namespace HeisenbergDyson.Spherical

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-! ### The moments -/

lemma spinMatrix_hermitian (ℓ : ℕ) (a : Fin 3) : (spinMatrix ℓ a).IsHermitian := by
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have ht : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    simp
  unfold Matrix.IsHermitian
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, hs,
      add_comm (spinRaise ℓ)ᴴ]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, ht]
    module
  · change (spin3 ℓ)ᴴ = spin3 ℓ
    rw [spin3, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp

lemma totalSpin_hermitian (a : Fin 3) : (totalSpin ℓ a : Observable X ℓ).IsHermitian := by
  have h1 (x : X) : (atSite x (spinMatrix ℓ a))ᴴ = atSite x (spinMatrix ℓ a) := by
    ext σ τ
    rw [Matrix.conjTranspose_apply, atSite, atSite]
    have h2 : (∀ y, y ≠ x → τ y = σ y) ↔ ∀ y, y ≠ x → σ y = τ y :=
      forall₂_congr fun _ _ => eq_comm
    rw [apply_ite star, star_zero]
    refine if_congr h2 ?_ rfl
    rw [← Matrix.conjTranspose_apply, (spinMatrix_hermitian ℓ a).eq]
  rw [Matrix.IsHermitian, totalSpin, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => h1 x

/-- The sum of the squares of three matrices against the square of a component. -/
lemma three_squares (D₀ D₁ D₂ : Observable X ℓ) {a b c : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    D₀ * D₀ + D₁ * D₁ + D₂ * D₂ =
      (a • D₀ + b • D₁ + c • D₂) * (a • D₀ + b • D₁ + c • D₂) +
        ((a • D₁ - b • D₀) * (a • D₁ - b • D₀) + (a • D₂ - c • D₀) * (a • D₂ - c • D₀) +
          (b • D₂ - c • D₁) * (b • D₂ - c • D₁)) := by
  have h1 : D₀ * D₀ + D₁ * D₁ + D₂ * D₂ =
      (a ^ 2 + b ^ 2 + c ^ 2) • (D₀ * D₀ + D₁ * D₁ + D₂ * D₂) := by rw [h, one_smul]
  rw [h1]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

lemma smul_hermitian {D : Observable X ℓ} (h : D.IsHermitian) (r : ℝ) :
    ((r : ℂ) • D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

variable [Nonempty X] {G : Observable X ℓ} {W : ℕ → ℝ}

/-- `|u| = 1` in coordinates. -/
lemma unit_coords {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at h
  linarith

/-- The mean square of `u · M / V - m u₃`, (10.14). -/
lemma mean_square_le (h : SpinInvariant G) (hW : LevelLaw G W) (ξ m : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    spinMean (tilted G ξ) ((meanSpin ℓ u - ((m * u 2 : ℝ) : ℂ) • 1) *
        (meanSpin ℓ u - ((m * u 2 : ℝ) : ℂ) • 1)) ≤
      ∑ i : Level (top X ℓ), tilt (top X ℓ) W (vol X) ξ i *
        (rad (vol X) i ^ 2 + rad (vol X) i / vol X - 2 * m * comp (vol X) i + m ^ 2) := by
  have hpos := tilted_pos h ξ
  have h0 := tilted_trace_pos h hW ξ
  have hV : vol X ≠ 0 := vol_pos.ne'
  let D₀ : Observable X ℓ := (((vol X)⁻¹ : ℝ) : ℂ) • totalSpin ℓ 0
  let D₁ : Observable X ℓ := (((vol X)⁻¹ : ℝ) : ℂ) • totalSpin ℓ 1
  let D₂ : Observable X ℓ := (((vol X)⁻¹ : ℝ) : ℂ) • totalSpin ℓ 2 - (m : ℂ) • 1
  have hD₀ : D₀.IsHermitian := smul_hermitian (totalSpin_hermitian 0) _
  have hD₁ : D₁.IsHermitian := smul_hermitian (totalSpin_hermitian 1) _
  have hD₂ : D₂.IsHermitian :=
    (smul_hermitian (totalSpin_hermitian 2) _).sub (smul_hermitian Matrix.isHermitian_one m)
  have hu2 : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by
    have h := congrArg Complex.ofReal (unit_coords hu)
    push_cast at h
    exact h
  have h1 : (meanSpin ℓ u - ((m * u 2 : ℝ) : ℂ) • 1 : Observable X ℓ) =
      (u 0 : ℂ) • D₀ + (u 1 : ℂ) • D₁ + (u 2 : ℂ) • D₂ := by
    rw [meanSpin_eq, spinAlong, Fin.sum_univ_three]
    simp only [D₀, D₁, D₂, Complex.ofReal_mul]
    module
  have h2 : D₀ * D₀ + D₁ * D₁ + D₂ * D₂ =
      (((vol X)⁻¹ ^ 2 : ℝ) : ℂ) • casimir X ℓ -
        ((2 * m * (vol X)⁻¹ : ℝ) : ℂ) • levelFn X ℓ (fun x => x) + ((m ^ 2 : ℝ) : ℂ) • 1 := by
    have h3 : (totalSpin ℓ 2 : Observable X ℓ) = levelFn X ℓ fun x => x := totalSpin_diag
    rw [← h3, casimir, Fin.sum_univ_three]
    simp only [D₀, D₁, D₂, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one]
    push_cast
    module
  have h4 := three_squares D₀ D₁ D₂ hu2
  have hsq (a b : Fin 3) {A B : Observable X ℓ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
      0 ≤ spinMean (tilted G ξ) (((u a : ℂ) • B - (u b : ℂ) • A) * ((u a : ℂ) • B - (u b : ℂ) • A)) :=
    spinMean_sq_nonneg hpos h0 ((smul_hermitian hB _).sub (smul_hermitian hA _))
  have h5 : spinMean (tilted G ξ) (D₀ * D₀ + D₁ * D₁ + D₂ * D₂) =
      ∑ i : Level (top X ℓ), tilt (top X ℓ) W (vol X) ξ i *
        (rad (vol X) i ^ 2 + rad (vol X) i / vol X - 2 * m * comp (vol X) i + m ^ 2) := by
    have h6 : spinMean (tilted G ξ) 1 = ∑ i : Level (top X ℓ), tilt (top X ℓ) W (vol X) ξ i := by
      rw [spinMean_one h0, tilt_total hW.law]
    rw [h2, spinMean_add, spinMean_sub, spinMean_smul, spinMean_smul, spinMean_smul,
      tilted_casimir h hW, tilted_level h hW, h6, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [← h5, h4, h1, spinMean_add, spinMean_add, spinMean_add]
  have h7 := hsq 0 1 hD₀ hD₁
  have h8 := hsq 0 2 hD₀ hD₂
  have h9 := hsq 1 2 hD₁ hD₂
  linarith

/-- **The moments of the tilted state**, (10.15). -/
theorem moment_lipschitz (h : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hmS : m ≤ (ℓ : ℝ) / 2) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (n : ℕ) :
    |spinMean (tilted G ξ) (meanSpin ℓ u ^ n) - (m * u 2) ^ n| ≤
      (n : ℝ) * ((ℓ : ℝ) / 2) ^ (n - 1) *
        √(∑ i : Level (top X ℓ), tilt (top X ℓ) W (vol X) ξ i *
          (rad (vol X) i ^ 2 + rad (vol X) i / vol X - 2 * m * comp (vol X) i + m ^ 2)) := by
  have hpos := tilted_pos h ξ
  have h0 := tilted_trace_pos h hW ξ
  obtain ⟨q, lam, hq, hq1, hlam, hpow, _⟩ := mean_law hpos h0 hu
  set c := m * u 2 with hc
  have hu2 : |u 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [unit_coords hu, sq_nonneg (u 0), sq_nonneg (u 1)]
  have hcS : |c| ≤ (ℓ : ℝ) / 2 := by
    rw [hc, abs_mul, abs_of_nonneg hm]
    exact (mul_le_of_le_one_right hm hu2).trans hmS
  have hS : (0 : ℝ) ≤ (ℓ : ℝ) / 2 := by positivity
  have h1 : ∑ k, q k * (lam k - c) ^ 2 ≤ ∑ i : Level (top X ℓ), tilt (top X ℓ) W (vol X) ξ i *
      (rad (vol X) i ^ 2 + rad (vol X) i / vol X - 2 * m * comp (vol X) i + m ^ 2) := by
    refine le_trans (le_of_eq ?_) (mean_square_le h hW ξ m hu)
    have h2 : (meanSpin ℓ u - (c : ℂ) • 1) * (meanSpin ℓ u - (c : ℂ) • 1) =
        (meanSpin ℓ u ^ 2 - ((2 * c : ℝ) : ℂ) • meanSpin ℓ u ^ 1 +
          ((c ^ 2 : ℝ) : ℂ) • meanSpin ℓ u ^ 0 : Observable X ℓ) := by
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
        pow_two, pow_one, pow_zero]
      push_cast
      module
    rw [h2, spinMean_add, spinMean_sub, spinMean_smul, spinMean_smul, hpow, hpow, hpow,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 : ∑ k, q k * |lam k - c| ≤ √(∑ k, q k * (lam k - c) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => √(q k))
      (fun k => √(q k) * |lam k - c|)
    have h5 : ∀ k, √(q k) * (√(q k) * |lam k - c|) = q k * |lam k - c| := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hq k)]
    have h6 : ∀ k, (√(q k) * |lam k - c|) ^ 2 = q k * (lam k - c) ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hq k), sq_abs]
    simp only [h5, h6, Real.sq_sqrt (hq _), hq1, one_mul] at h4
    exact h4
  calc _ = |∑ k, q k * (lam k ^ n - c ^ n)| := by
        rw [hpow]
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
    _ ≤ ∑ k, q k * ((n : ℝ) * ((ℓ : ℝ) / 2) ^ (n - 1) * |lam k - c|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (hq k)]
        exact mul_le_mul_of_nonneg_left (pow_lipschitz hS n _ _ (hlam k) hcS) (hq k)
    _ = (n : ℝ) * ((ℓ : ℝ) / 2) ^ (n - 1) * ∑ k, q k * |lam k - c| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (h3.trans (Real.sqrt_le_sqrt h1)) (by positivity)

/-! ### The exponential moments -/

section Norm
open scoped Matrix.Norms.L2Operator MatrixOrder
open HeisenbergFerromagnet

omit [Nonempty X] in
lemma entry_bound (O B : Observable X ℓ) (k : X → Fin (ℓ + 1)) :
    ‖(B * O * Bᴴ) k k‖ ≤ ‖O‖ * ∑ j, ‖B k j‖ ^ 2 := by
  let x : EuclideanSpace ℂ (X → Fin (ℓ + 1)) := WithLp.toLp 2 fun j => star (B k j)
  have h1 : (B * O * Bᴴ) k k =
      inner ℂ x ((EuclideanSpace.equiv (X → Fin (ℓ + 1)) ℂ).symm (O *ᵥ x.ofLp)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change _ = (O *ᵥ fun j => star (B k j)) i * star (star (B k i))
    rw [star_star, mul_comm]
    rfl
  have h2 : ‖x‖ ^ 2 = ∑ j, ‖B k j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [x]
  rw [h1, ← h2]
  refine (norm_inner_le_norm _ _).trans ?_
  have h3 := Matrix.l2_opNorm_mulVec O x
  calc _ ≤ ‖x‖ * (‖O‖ * ‖x‖) := by gcongr
    _ = _ := by ring

omit [Nonempty X] in
/-- A mean is at most the operator norm. -/
lemma abs_spinMean_le (hG : G.PosSemidef) (h0 : 0 < G.trace.re) (O : Observable X ℓ) :
    |spinMean G O| ≤ ‖O‖ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hG)
  rw [Matrix.star_eq_conjTranspose] at hB
  have h1 : (O * G).trace = ∑ k, (B * O * Bᴴ) k k := by
    rw [hB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rfl
  have h2 : G.trace.re = ∑ k, ∑ j, ‖B k j‖ ^ 2 := by
    rw [hB, Matrix.trace_mul_comm, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [spinMean_eq hG, abs_div, abs_of_pos h0, div_le_iff₀ h0, h1]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => entry_bound O B k

omit [Nonempty X] in
/-- The norm of `v · M`. -/
lemma norm_spinAlong_le (v : EuclideanSpace ℝ (Fin 3)) :
    ‖spinAlong X ℓ v‖ ≤ ‖v‖ * ((ℓ : ℝ) / 2 * vol X) := by
  obtain ⟨U, h1, h2, h3, _⟩ := exists_rotation (X := X) (ℓ := ℓ) v
  have hunit (P : Observable X ℓ) (hP : Pᴴ * P = 1) : ‖P‖ ≤ 1 := by
    have h4 := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hP, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal] at h4
    have h5 : ‖(fun _ => 1 : (X → Fin (ℓ + 1)) → ℂ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
    nlinarith [norm_nonneg P]
  have h4 : ‖(totalSpin ℓ 2 : Observable X ℓ)‖ ≤ (ℓ : ℝ) / 2 * vol X := by
    rw [totalSpin_diag, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Complex.norm_real]
    exact abs_mag_le k
  have h5 : spinAlong X ℓ v = Uᴴ * ((‖v‖ : ℂ) • totalSpin ℓ 2) * U := by
    rw [← h3]
    calc spinAlong X ℓ v = (Uᴴ * U) * spinAlong X ℓ v * (Uᴴ * U) := by
          rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hU := hunit U h2
  have hU' : ‖Uᴴ‖ ≤ 1 := hunit Uᴴ (by rw [Matrix.conjTranspose_conjTranspose, h1])
  rw [h5]
  calc _ ≤ ‖Uᴴ‖ * ‖(‖v‖ : ℂ) • (totalSpin ℓ 2 : Observable X ℓ)‖ * ‖U‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖(‖v‖ : ℂ) • (totalSpin ℓ 2 : Observable X ℓ)‖ * 1 := by gcongr
    _ = ‖v‖ * ‖(totalSpin ℓ 2 : Observable X ℓ)‖ := by
        rw [one_mul, mul_one, norm_smul, Complex.norm_real, norm_norm]
    _ ≤ _ := by gcongr

omit [Nonempty X] in
/-- The commutator of `v · M` with the third component, (10.6). -/
lemma commutator_norm_le (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    ‖spinAlong X ℓ v * ((s : ℂ) • totalSpin ℓ 2) - ((s : ℂ) • totalSpin ℓ 2) * spinAlong X ℓ v‖ ≤
      |s| * (‖v‖ * ((ℓ : ℝ) / 2 * vol X)) := by
  obtain ⟨-, h1, h2⟩ := totalSpin_commutators (X := X) (ℓ := ℓ)
  let w : EuclideanSpace ℝ (Fin 3) := !₂[v 1, -v 0, 0]
  have h3 : spinAlong X ℓ v * ((s : ℂ) • totalSpin ℓ 2) - ((s : ℂ) • totalSpin ℓ 2) *
      spinAlong X ℓ v = ((s : ℂ) * Complex.I) • spinAlong X ℓ w := by
    have h4 : spinAlong X ℓ w = (v 1 : ℂ) • totalSpin ℓ 0 - (v 0 : ℂ) • totalSpin ℓ 1 := by
      rw [spinAlong, Fin.sum_univ_three]
      simp [w]
      module
    have h5 : spinAlong X ℓ v * ((s : ℂ) • totalSpin ℓ 2) - ((s : ℂ) • totalSpin ℓ 2) *
        spinAlong X ℓ v = (s : ℂ) • ((v 1 : ℂ) • (totalSpin ℓ 1 * totalSpin ℓ 2 -
          totalSpin ℓ 2 * totalSpin ℓ 1) - (v 0 : ℂ) • (totalSpin ℓ 2 * totalSpin ℓ 0 -
          totalSpin ℓ 0 * totalSpin ℓ 2)) := by
      rw [spinAlong, Fin.sum_univ_three]
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    rw [h5, h1, h2, h4]
    module
  have h6 : ‖w‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [w, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (v 2)]
  rw [h3, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (norm_spinAlong_le w).trans (by gcongr)

omit [Nonempty X] in
/-- The error of the product of the exponentials, (10.7). -/
lemma exp_product_le (A B : Observable X ℓ) :
    ‖NormedSpace.exp A * NormedSpace.exp B - NormedSpace.exp (A + B)‖ ≤
      1 / 2 * Real.exp (‖A‖ + ‖B‖) * ‖A * B - B * A‖ :=
  t09_part2_duhamel_commutator (Observable X ℓ) A B

omit [Nonempty X] in
lemma mean_product_le (hG : G.PosSemidef) (h0 : 0 < G.trace.re) (A B : Observable X ℓ)
    {a b c : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hc : ‖A * B - B * A‖ ≤ c) :
    |spinMean G (NormedSpace.exp A * NormedSpace.exp B) - spinMean G (NormedSpace.exp (A + B))| ≤
      1 / 2 * Real.exp (a + b) * c := by
  rw [← spinMean_sub]
  refine (abs_spinMean_le hG h0 _).trans ((exp_product_le A B).trans ?_)
  gcongr

omit [Nonempty X] in
lemma mean_component_product_le (hG : G.PosSemidef) (h0 : 0 < G.trace.re)
    (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    |spinMean G (NormedSpace.exp (spinAlong X ℓ v) *
        NormedSpace.exp ((s : ℂ) • totalSpin ℓ 2)) -
      spinMean G (NormedSpace.exp (spinAlong X ℓ v + (s : ℂ) • totalSpin ℓ 2))| ≤
      1 / 2 * Real.exp (‖v‖ * ((ℓ : ℝ) / 2 * vol X) + |s| * ((ℓ : ℝ) / 2 * vol X)) *
        (|s| * (‖v‖ * ((ℓ : ℝ) / 2 * vol X))) := by
  refine mean_product_le hG h0 _ _ (norm_spinAlong_le v) ?_ (commutator_norm_le v s)
  have h1 := norm_spinAlong_le (X := X) (ℓ := ℓ) (s • EuclideanSpace.single 2 1)
  have h2 : spinAlong X ℓ (s • EuclideanSpace.single 2 1) = (s : ℂ) • totalSpin ℓ 2 := by
    rw [spinAlong, Fin.sum_univ_three]
    simp
  have h3 : ‖s • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = |s| := by
    rw [norm_smul, Real.norm_eq_abs]
    simp
  rwa [h2, h3] at h1

end Norm

/-- The length of `ξ e₃ + t u`. -/
abbrev tiltLength (ξ t : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  √((t * u 0) ^ 2 + (t * u 1) ^ 2 + (ξ + t * u 2) ^ 2)

/-- **The exponential moments of the tilted state**, (10.8). -/
theorem exp_moment_bound (h : SpinInvariant G) (hW : LevelLaw G W) (ξ t : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    |spinMean (tilted G ξ) (NormedSpace.exp ((t : ℂ) • meanSpin ℓ u)) -
      rphi (top X ℓ) W (vol X) (tiltLength ξ t u) / rphi (top X ℓ) W (vol X) ξ| ≤
      (ℓ : ℝ) / 4 * |ξ * t| * Real.exp ((ℓ : ℝ) / 2 * (|ξ| + |t|)) / vol X := by
  have hV := vol_pos (X := X)
  let v : EuclideanSpace ℝ (Fin 3) := (t / vol X) • u
  let e : EuclideanSpace ℝ (Fin 3) := (ξ / vol X) • EuclideanSpace.single 2 1
  have hY : ((t : ℂ) • meanSpin ℓ u : Observable X ℓ) = spinAlong X ℓ v := by
    rw [meanSpin_eq, spinAlong, spinAlong, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]
    congr 1
    simp only [v, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hX : (((ξ / vol X : ℝ) : ℂ) • totalSpin ℓ 2 : Observable X ℓ) = spinAlong X ℓ e := by
    rw [spinAlong, Fin.sum_univ_three]
    simp [e]
  have hadd : spinAlong X ℓ v + spinAlong X ℓ e = spinAlong X ℓ (v + e) := by
    rw [spinAlong, spinAlong, spinAlong, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PiLp.add_apply, Complex.ofReal_add, add_smul]
  have hlen : ‖v + e‖ * vol X = tiltLength ξ t u := by
    rw [tiltLength, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 := EuclideanSpace.real_norm_sq_eq (v + e)
    rw [Fin.sum_univ_three] at h1
    have h2 : ‖v + e‖ * vol X * (‖v + e‖ * vol X) = ‖v + e‖ ^ 2 * vol X ^ 2 := by ring
    rw [h2, h1]
    simp [v, e]
    field_simp
    ring
  have hsum : spinMean G (NormedSpace.exp (spinAlong X ℓ (v + e))) =
      rphi (top X ℓ) W (vol X) (tiltLength ξ t u) := by
    rw [exp_rotation h, levelFn_exp, mean_exp hW, hlen]
  have hnv : ‖v‖ = |t| / vol X := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hV]
  have h1 : 1 ≤ rphi (top X ℓ) W (vol X) ξ := one_le_rphi hW.law _ _
  have h2 : |spinMean G (NormedSpace.exp (spinAlong X ℓ v) * NormedSpace.exp (spinAlong X ℓ e)) -
      spinMean G (NormedSpace.exp (spinAlong X ℓ (v + e)))| ≤
      (ℓ : ℝ) / 4 * |ξ * t| * Real.exp ((ℓ : ℝ) / 2 * (|ξ| + |t|)) / vol X := by
    have h3 := mean_component_product_le h.pos h.trace_pos v (ξ / vol X)
    rw [hX, hadd, hnv, abs_div, abs_of_pos hV] at h3
    refine h3.trans (le_of_eq ?_)
    have h6 : |t| / vol X * ((ℓ : ℝ) / 2 * vol X) = (ℓ : ℝ) / 2 * |t| := by field_simp
    have h7 : |ξ| / vol X * ((ℓ : ℝ) / 2 * vol X) = (ℓ : ℝ) / 2 * |ξ| := by field_simp
    rw [h6, h7, abs_mul, ← mul_add, add_comm |t|]
    ring
  rw [tilted_mean h hW, hY, ← levelFn_exp, hX, ← hsum, ← sub_div, abs_div,
    abs_of_pos (one_pos.trans_le h1)]
  exact (div_le_self (abs_nonneg _) h1).trans h2

end HeisenbergDyson.Spherical
