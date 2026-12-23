-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MainStatements
public import HeisenbergDyson.LogPoly
public import HeisenbergDyson.LogSumExp
public import HeisenbergDyson.GroundLimit
public import HeisenbergDyson.Flip

@[expose] public section

/-!
# The thermodynamic pressure

The limit (1.4) exists for every `β > 0` and every real field. The pressure is even, convex and
`S`-Lipschitz in the field and has a right derivative at `h = 0`. For `h ≥ 0` it equals
`-e₀ + S h + β⁻¹ L(exp (-β h))`, where `L` is the limit per site of the logarithm of the partition
polynomial.
-/

noncomputable section
open scoped Classical BigOperators NNReal Topology
open Filter HeisenbergFerromagnet
open HeisenbergDyson.LeeYang HeisenbergDyson.LogSum HeisenbergDyson.Ground

namespace HeisenbergDyson.LeeYang

open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor in
/-- The partition polynomial with the factor of the fully polarized state is a sum of exponentials
in the field. -/
lemma realPoly_tilt_sum {X : Type} [Fintype X] (ℓ : ℕ) (c : X → X → ℝ≥0) :
    ∃ w m : (X → Fin (ℓ + 1)) → ℝ, (∀ k, 0 < w k) ∧
      (∀ k, |m k| ≤ (ℓ : ℝ) / 2 * Fintype.card X) ∧
      ∀ y : ℝ, Real.exp (y * (Fintype.card X * ℓ / 2)) * realPoly ℓ c (Real.exp (-y)) =
        ∑ k, w k * Real.exp (m k * y) := by
  refine ⟨fun k => (NormedSpace.exp (spinExchange ℓ c)) k k, physicalMagnetization ℓ,
    diag_exp_pos ℓ c, fun k => ?_, fun y => ?_⟩
  · have h1 := physicalMagnetization_bounds ℓ k
    rw [abs_le]
    constructor
    · refine le_trans (le_of_eq ?_) h1.1
      ring
    · refine h1.2.trans (le_of_eq ?_)
      ring
  · rw [realPoly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, physicalMagnetization_eq]
    congr 2
    ring

end HeisenbergDyson.LeeYang

namespace HeisenbergDyson.Main

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The exchange weight `β J(y - x) / 2` of an ordered pair of sites. -/
def pairWeight (β : ℝ) (x y : Fin d → ℤ) : ℝ≥0 := Real.toNNReal (β / 2 * C.J (y - x))

variable {β : ℝ}

lemma pairWeight_coe (hβ : 0 < β) (x y : Fin d → ℤ) :
    (pairWeight C β x y : ℝ) = β / 2 * C.J (y - x) :=
  Real.coe_toNNReal _ (mul_nonneg (by positivity) (C.hJ_nonneg _))

lemma pairWeight_self (x : Fin d → ℤ) : pairWeight C β x x = 0 := by
  simp [pairWeight, C.hJ_zero]

lemma pairWeight_shift (x y v : Fin d → ℤ) :
    pairWeight C β (x + v) (y + v) = pairWeight C β x y := by
  rw [pairWeight, pairWeight, add_sub_add_right_eq_sub]

lemma cubeHamiltonian_eq (hβ : 0 < β) (Λ : Finset (Fin d → ℤ)) :
    -(β : ℂ) • cubeHamiltonian C Λ = ∑ x : Λ, ∑ y : Λ,
      ((pairWeight C β x y : ℝ) : ℂ) • spinDot C.S_twice x y := by
  rw [cubeHamiltonian, smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_smul, pairWeight_coe C hβ]
  congr 1
  push_cast
  ring

lemma groundWeight_eq (hβ : 0 < β) (Λ : Finset (Fin d → ℤ)) :
    groundWeight C.S_twice (fun x y : Λ => pairWeight C β x y) =
      β * ((C.S_twice : ℝ) ^ 2 / 8) * pairSum C Λ := by
  unfold groundWeight pairSum
  simp only [pairWeight_coe C hβ, ← Finset.mul_sum]
  have h1 : ∑ x : Λ, ∑ y : Λ, C.J (y.val - x.val) = ∑ x ∈ Λ, ∑ y ∈ Λ, C.J (y - x) := by
    rw [← Finset.sum_coe_sort Λ fun x => ∑ y ∈ Λ, C.J (y - x)]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_coe_sort Λ fun y => C.J (y - x.val)
  rw [h1]
  ring

/-- The partition function of a finite set is the exponential of explicit terms times the partition
polynomial at `z = exp (-β h)`. -/
lemma partition_real (hβ : 0 < β) (Λ : Finset (Fin d → ℤ)) (h : ℝ) :
    (partitionFunction (cubeHamiltonian C Λ) β h).re =
      Real.exp (β * ((C.S_twice : ℝ) ^ 2 / 8) * pairSum C Λ + β * h * (Λ.card * C.S_twice / 2)) *
        realPoly C.S_twice (fun x y : Λ => pairWeight C β x y) (Real.exp (-β * h)) := by
  have h1 := partitionFunction_eq C.S_twice (fun x y : Λ => pairWeight C β x y)
    (fun x => pairWeight_self C x.val) β (cubeHamiltonian C Λ) (cubeHamiltonian_eq C hβ Λ) (h : ℂ)
  have h2 : Complex.exp (-(β : ℂ) * h) = ((Real.exp (-β * h) : ℝ) : ℂ) := by push_cast; rfl
  have h3 : Complex.exp ((groundWeight C.S_twice (fun x y : Λ => pairWeight C β x y) : ℂ) +
      β * h * (Fintype.card Λ * C.S_twice / 2)) = ((Real.exp (β * ((C.S_twice : ℝ) ^ 2 / 8) *
        pairSum C Λ + β * h * (Λ.card * C.S_twice / 2)) : ℝ) : ℂ) := by
    rw [groundWeight_eq C hβ, Fintype.card_coe]
    push_cast
    rfl
  rw [h1, h2, h3, partitionPoly_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### The limit for nonnegative fields -/

lemma log_partition (hβ : 0 < β) (Λ : Finset (Fin d → ℤ)) (h : ℝ) :
    Real.log (partitionFunction (cubeHamiltonian C Λ) β h).re =
      β * ((C.S_twice : ℝ) ^ 2 / 8) * pairSum C Λ + β * h * (Λ.card * C.S_twice / 2) +
        logPoly C.S_twice (pairWeight C β) (Real.exp (-β * h)) Λ := by
  rw [partition_real C hβ, Real.log_mul (Real.exp_pos _).ne'
    (realPoly_pos _ _ (Real.exp_pos _).le).ne', Real.log_exp]
  rfl

lemma finitePressure_eq (hβ : 0 < β) (N : ℕ) (h : ℝ) :
    finitePressure C N β h = (C.S_twice : ℝ) ^ 2 / 8 * (pairSum C (cube d N) / (cube d N).card) +
      C.spin * h + β⁻¹ * (logPoly C.S_twice (pairWeight C β) (Real.exp (-β * h)) (cube d N) /
        (cube d N).card) := by
  have h1 : ((cube d N).card : ℝ) ≠ 0 := by exact_mod_cast (card_cube_pos d N).ne'
  rw [finitePressure, log_partition C hβ, FiniteRangeCoupling.spin]
  field_simp

/-- The limit per site of the logarithm of the partition polynomial. -/
def siteLog (β z : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ => logPoly C.S_twice (pairWeight C β) z (cube d N) / (cube d N).card

theorem siteLog_tendsto (β : ℝ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    Tendsto (fun N : ℕ => logPoly C.S_twice (pairWeight C β) z (cube d N) / (cube d N).card) atTop
      (𝓝 (siteLog C β z)) := by
  obtain ⟨L, _, hL⟩ := (logPoly_subadditive C.S_twice (pairWeight C β)
    (fun x y v => pairWeight_shift C x y v) hz hz1).tendsto_cube
  exact tendsto_nhds_limUnder ⟨L, hL⟩

theorem finitePressure_tendsto_nonneg (hβ : 0 < β) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ => finitePressure C N β h) atTop
      (𝓝 (-C.e₀ + C.spin * h + β⁻¹ * siteLog C β (fugacity β h))) := by
  have hz1 : Real.exp (-β * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := ((pairSum_tendsto C).const_mul ((C.S_twice : ℝ) ^ 2 / 8)).add_const (C.spin * h)
  have h2 := (siteLog_tendsto C β (Real.exp_pos (-β * h)) hz1).const_mul β⁻¹
  have h3 : (C.S_twice : ℝ) ^ 2 / 8 * C.wSite = -C.e₀ := by
    rw [FiniteRangeCoupling.e₀, FiniteRangeCoupling.spin]
    ring
  rw [h3] at h1
  exact (h1.add h2).congr fun N => (finitePressure_eq C hβ N h).symm

/-! ### Evenness, and the limit for all fields -/

lemma cubeHamiltonian_flip (Λ : Finset (Fin d → ℤ)) :
    (cubeHamiltonian C Λ).submatrix (flip Λ C.S_twice) (flip Λ C.S_twice) =
      cubeHamiltonian C Λ := by
  ext σ τ
  have h1 : ∀ x y : Λ, spinDot C.S_twice x y (flip Λ C.S_twice σ) (flip Λ C.S_twice τ) =
      spinDot C.S_twice x y σ τ := fun x y =>
    congrFun (congrFun (spinDot_flip C.S_twice x y) σ) τ
  simp only [cubeHamiltonian, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, h1]

lemma finitePressure_neg (N : ℕ) (β h : ℝ) :
    finitePressure C N β (-h) = finitePressure C N β h := by
  unfold finitePressure
  rw [Complex.ofReal_neg, partitionFunction_neg _ (cubeHamiltonian_flip C _)]

theorem finitePressure_tendsto (hβ : 0 < β) (h : ℝ) :
    Tendsto (fun N : ℕ => finitePressure C N β h) atTop (𝓝 (pressure C β h)) := by
  apply tendsto_nhds_limUnder
  rcases le_total 0 h with hh | hh
  · exact ⟨_, finitePressure_tendsto_nonneg C hβ hh⟩
  · refine ⟨_, (finitePressure_tendsto_nonneg C hβ (neg_nonneg.mpr hh)).congr fun N => ?_⟩
    exact finitePressure_neg C N β h

theorem pressure_neg (β h : ℝ) : pressure C β (-h) = pressure C β h := by
  unfold pressure
  simp only [finitePressure_neg]

/-- The pressure in nonnegative fields. -/
theorem pressure_eq (hβ : 0 < β) {h : ℝ} (hh : 0 ≤ h) :
    pressure C β h = -C.e₀ + C.spin * h + β⁻¹ * siteLog C β (fugacity β h) :=
  tendsto_nhds_unique (finitePressure_tendsto C hβ h) (finitePressure_tendsto_nonneg C hβ hh)

/-! ### Convexity and the Lipschitz bound -/

/-- The partition function as a sum of exponentials in the field. -/
lemma log_partition_sum (hβ : 0 < β) (Λ : Finset (Fin d → ℤ)) :
    ∃ (w a : (Λ → Fin (C.S_twice + 1)) → ℝ) (r : ℝ), (∀ k, 0 < w k) ∧
      (∀ k, |a k| ≤ β * (C.spin * Λ.card)) ∧
      ∀ h : ℝ, Real.log (partitionFunction (cubeHamiltonian C Λ) β h).re = r + logSum w a h := by
  obtain ⟨w, m, hw, hm, hsum⟩ :=
    realPoly_tilt_sum C.S_twice (fun x y : Λ => pairWeight C β x y)
  rw [Fintype.card_coe] at hm hsum
  refine ⟨w, fun k => m k * β, β * ((C.S_twice : ℝ) ^ 2 / 8) * pairSum C Λ, hw, ?_, ?_⟩
  · intro k
    rw [abs_mul, abs_of_pos hβ, mul_comm]
    exact mul_le_mul_of_nonneg_left (hm k) hβ.le
  · intro h
    rw [partition_real C hβ, Real.exp_add, mul_assoc, Real.log_mul (Real.exp_pos _).ne'
      (mul_pos (Real.exp_pos _) (realPoly_pos _ _ (Real.exp_pos _).le)).ne', Real.log_exp,
      neg_mul, hsum]
    unfold logSum
    simp only [mul_assoc]
    congr!

lemma finitePressure_convex (hβ : 0 < β) (N : ℕ) :
    ConvexOn ℝ Set.univ (finitePressure C N β) := by
  obtain ⟨w, a, r, hw, _, hr⟩ := log_partition_sum C hβ (cube d N)
  have h1 : finitePressure C N β =
      fun h => (β * (cube d N).card)⁻¹ • (r + logSum w a h) := by
    funext h
    rw [finitePressure, hr, smul_eq_mul]
  rw [h1]
  exact ((convexOn_const r convex_univ).add (logSum_convex hw a)).smul (by positivity)

lemma finitePressure_lipschitz (hβ : 0 < β) (N : ℕ) (x y : ℝ) :
    |finitePressure C N β x - finitePressure C N β y| ≤ C.spin * |x - y| := by
  obtain ⟨w, a, r, hw, ha, hr⟩ := log_partition_sum C hβ (cube d N)
  have hcard : (0 : ℝ) < (cube d N).card := by exact_mod_cast card_cube_pos d N
  have h1 := logSum_lipschitz hw ha x y
  have h2 : finitePressure C N β x - finitePressure C N β y =
      (β * (cube d N).card)⁻¹ * (logSum w a x - logSum w a y) := by
    rw [finitePressure, finitePressure, hr, hr]
    ring
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < (β * ((cube d N).card : ℝ))⁻¹)]
  calc (β * ((cube d N).card : ℝ))⁻¹ * |logSum w a x - logSum w a y|
      ≤ (β * ((cube d N).card : ℝ))⁻¹ * (β * (C.spin * (cube d N).card) * |x - y|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C.spin * |x - y| := by field_simp

/-- **The facts on the pressure stated after (1.4) and (1.5).** -/
theorem pressureBasics : PressureBasics C := by
  intro β hβ
  have hconv := convexOn_of_tendsto (finitePressure_convex C hβ) (finitePressure_tendsto C hβ)
  exact ⟨finitePressure_tendsto C hβ, pressure_neg C β, hconv,
    lipschitz_of_tendsto (finitePressure_lipschitz C hβ) (finitePressure_tendsto C hβ),
    right_differentiable hconv 0⟩

end HeisenbergDyson.Main
