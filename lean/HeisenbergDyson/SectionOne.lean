-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Specializations
import HeisenbergDyson.FromComparison
import HeisenbergDyson.Results

/-!
# Remarks of Section 1

The one-sided derivatives of the pressure in the field, the constants for nearest neighbors in three
dimensions, both terms of the susceptibility in dimensions three and four, and the convexity in the
inverse temperature.
-/

noncomputable section
open scoped Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson.Main

open private pressure_convex_beta from HeisenbergDyson.FromComparison
open private one_sub_exp_bounds from HeisenbergDyson.Specializations

variable {d : ℕ}

/-- An even function has the left derivative `-m` at `-x` if it has the right derivative `m` at `x`. -/
private lemma left_of_right {p : ℝ → ℝ} (heven : ∀ h, p (-h) = p h) {m x : ℝ}
    (h : HasDerivWithinAt p m (Set.Ici x) x) : HasDerivWithinAt p (-m) (Set.Iic (-x)) (-x) := by
  have hmaps : Set.MapsTo (fun y : ℝ => -y) (Set.Iic (-x)) (Set.Ici x) := fun y hy => by
    have hy' : y ≤ -x := hy
    exact Set.mem_Ici.mpr (by linarith)
  have h' : HasDerivWithinAt p m (Set.Ici x) (-(-x)) := by rwa [neg_neg]
  have hcomp := h'.scomp (-x) ((hasDerivAt_neg (-x)).hasDerivWithinAt) hmaps
  have hfun : p ∘ (fun y : ℝ => -y) = p := funext heven
  rw [hfun] at hcomp
  simpa using hcomp

/-- The one-sided derivatives of the pressure in the field exist everywhere. At `h = 0` they are `m`
and `-m`. -/
theorem one_sided_derivatives (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    (∀ h, DifferentiableWithinAt ℝ (pressure C β) (Set.Ici h) h ∧
      DifferentiableWithinAt ℝ (pressure C β) (Set.Iic h) h) ∧
    HasDerivWithinAt (pressure C β) (magnetization C β 0) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (pressure C β) (-magnetization C β 0) (Set.Iic 0) 0 := by
  obtain ⟨-, heven, hconv, -, h0⟩ := pressureBasics C β hβ
  have hright : HasDerivWithinAt (pressure C β) (magnetization C β 0) (Set.Ici 0) 0 := by
    have h := h0.hasDerivWithinAt
    rwa [magnetization, if_pos rfl]
  have hleft := left_of_right heven hright
  rw [neg_zero] at hleft
  refine ⟨fun h => ⟨LogSum.right_differentiable hconv h, ?_⟩, hright, hleft⟩
  have h1 := left_of_right heven (LogSum.right_differentiable hconv (-h)).hasDerivWithinAt
  rw [neg_neg] at h1
  exact h1.differentiableWithinAt

/-- The constants for nearest neighbors in three dimensions with `J(±e_j) = 1` and `S = ℓ / 2`. -/
theorem nn3D_constants (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (nn3D ℓ hℓ).e₀ = -3 * ((ℓ : ℝ) / 2) ^ 2 ∧
    (nn3D ℓ hℓ).stiffnessMatrix = ((ℓ : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (nn3D ℓ hℓ).kappa = (4 * Real.pi * ((ℓ : ℝ) / 2)) ^ (-(3 / 2) : ℝ) ∧
    (nn3D ℓ hℓ).kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (3 / 2 : ℝ))⁻¹ ∧
    (nn3D ℓ hℓ).quarticConst = 3 / (16 * ((ℓ : ℝ) / 2)) := by
  obtain ⟨he, hD, -, hkappa, hgamma, -⟩ := nn3D_dyson_constants ℓ hℓ
  have hspin : (nn3D ℓ hℓ).spin = (ℓ : ℝ) / 2 := rfl
  rw [hspin] at he hD hkappa hgamma
  refine ⟨he, hD, ?_, hkappa, hgamma⟩
  have hS : (0 : ℝ) ≤ (ℓ : ℝ) / 2 := by positivity
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hkappa, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hS,
    Real.mul_rpow (by norm_num) Real.pi_pos.le, h4]

/-- For `β h` in `[β^{-a}, 1]` with `a < σ` the remainder of (1.19) is `o(β^{-d/2})`: the second clause
of the expansion applies with an exponent between `a` and `σ`. -/
private lemma small_remainder (C : FiniteRangeCoupling d) {a : ℝ} (ha : 0 < a)
    (haσ : a < sigmaExp d) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h → β ^ (-a) ≤ β * h → β * h ≤ 1 →
      |susceptibility C β h - susceptibilityTerms C β h| ≤ ε * β ^ (-(d : ℝ) / 2) := by
  obtain ⟨b, hab, hbσ⟩ := exists_between haσ
  obtain ⟨β₁, hβ₁⟩ := (susceptibility_expansion C).2 b (ha.trans hab) hbσ ε hε
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max 1 (max β₁ β₂), le_max_left _ _, fun β h hβ hh hlow hup => ?_⟩
  have hβpos : 0 < β := one_pos.trans_le ((le_max_left _ _).trans hβ)
  have hsmall : β ^ (-(b - a)) ≤ 1 / 2 :=
    hβ₂ β ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hfug : fugacity β h = Real.exp (-(β * h)) := by rw [fugacity, neg_mul]
  have hfug1 : fugacity β h ≤ 1 := by
    rw [hfug]; exact Real.exp_le_one_iff.mpr (by linarith [mul_pos hβpos hh])
  have hgap : β ^ (-b) ≤ 1 - fugacity β h := by
    calc β ^ (-b) = β ^ (-a) * β ^ (-(b - a)) := by rw [← Real.rpow_add hβpos]; ring_nf
      _ ≤ (β * h) * (1 / 2) :=
          mul_le_mul hlow hsmall (Real.rpow_nonneg hβpos.le _) (mul_pos hβpos hh).le
      _ ≤ 1 - fugacity β h := by
          rw [hfug]; linarith [(one_sub_exp_bounds (mul_pos hβpos hh).le hup).1]
  refine (hβ₁ β h ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)) hh hgap).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Real.rpow_nonneg hβpos.le _) hfug1) hε.le

/-- Both terms of (1.19) in dimension three. -/
theorem two_terms_three (C : FiniteRangeCoupling 3) (a : ℝ) (ha : 0 < a) (haσ : a < sigmaExp 3)
    (ε : ℝ) (hε : 0 < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h -
            (C.kappa * β ^ (-(1 / 2) : ℝ) * polylog (1 / 2) (Real.exp (-β * h)) +
              C.kappa * C.quarticConst * β ^ (-(3 / 2) : ℝ) *
                polylog (3 / 2) (Real.exp (-β * h)))| ≤ ε * β ^ (-(3 / 2) : ℝ) := by
  obtain ⟨β₁, hβ₁, hrem⟩ := small_remainder C ha haσ hε
  refine ⟨β₁, by linarith, fun β h hβ hh hlow hup => ?_⟩
  have hβpos : 0 < β := by linarith
  have hpow : β ^ (-(3 / 2) : ℝ) = β ^ (-(1 / 2) : ℝ) * β⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hβpos]; norm_num
  have hterms : susceptibilityTerms C β h =
      C.kappa * β ^ (-(1 / 2) : ℝ) * polylog (1 / 2) (Real.exp (-β * h)) +
        C.kappa * C.quarticConst * β ^ (-(3 / 2) : ℝ) * polylog (3 / 2) (Real.exp (-β * h)) := by
    have e1 : 1 - ((3 : ℕ) : ℝ) / 2 = -(1 / 2) := by norm_num
    have e2 : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
    have e3 : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
    rw [susceptibilityTerms, e1, e2, e3, fugacity, hpow]
    ring
  have h1 := hrem β h hβ hh hlow hup
  have e4 : -((3 : ℕ) : ℝ) / 2 = -(3 / 2) := by norm_num
  rwa [hterms, e4] at h1

/-- Both terms of (1.19) in dimension four. -/
theorem two_terms_four (C : FiniteRangeCoupling 4) (a : ℝ) (ha : 0 < a) (haσ : a < sigmaExp 4)
    (ε : ℝ) (hε : 0 < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h -
            (C.kappa * β ^ (-1 : ℝ) * -Real.log (1 - Real.exp (-β * h)) +
              C.kappa * C.quarticConst * β ^ (-2 : ℝ) * polylog 2 (Real.exp (-β * h)))| ≤
          ε * β ^ (-2 : ℝ) := by
  obtain ⟨β₁, hβ₁, hrem⟩ := small_remainder C ha haσ hε
  refine ⟨β₁, by linarith, fun β h hβ hh hlow hup => ?_⟩
  have hβpos : 0 < β := by linarith
  have hz1 : Real.exp (-β * h) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [mul_pos hβpos hh, neg_mul β h])
  have hpow : β ^ (-2 : ℝ) = β ^ (-1 : ℝ) * β⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hβpos]; norm_num
  have hterms : susceptibilityTerms C β h =
      C.kappa * β ^ (-1 : ℝ) * -Real.log (1 - Real.exp (-β * h)) +
        C.kappa * C.quarticConst * β ^ (-2 : ℝ) * polylog 2 (Real.exp (-β * h)) := by
    have e1 : 1 - ((4 : ℕ) : ℝ) / 2 = -1 := by norm_num
    have e2 : (((4 : ℕ) : ℝ) - 2) / 2 = 1 := by norm_num
    have e3 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [susceptibilityTerms, e1, e2, e3, fugacity, hpow,
      t04_gaussian_dispersion_and_ideal_magnon_asymptotics.2.2 _ ⟨(Real.exp_pos _).le, hz1⟩]
    ring
  have h1 := hrem β h hβ hh hlow hup
  have e4 : -((4 : ℕ) : ℝ) / 2 = -2 := by norm_num
  rwa [hterms, e4] at h1

/-- `β ↦ -β f(β, 0)` is convex on `(0, ∞)`. -/
theorem convex_in_beta (C : FiniteRangeCoupling d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun β => -β * freeEnergy C β 0 :=
  (pressure_convex_beta C).congr fun β _ => by simp only [freeEnergy]; ring

end HeisenbergDyson.Main
