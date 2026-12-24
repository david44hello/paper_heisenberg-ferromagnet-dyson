-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Definitions
public import HeisenbergDyson.Objects

@[expose] public section

/-!
# The main results as statements

Each definition below is the exact statement of one printed result for one coupling `C` in dimension
`d ≥ 3`. Nothing is proved in this file. Throughout, `z = exp (-β h)`, `σ = 1 / (800 d)`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson.Main

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The fugacity `z = exp (-β h)`. -/
def fugacity (β h : ℝ) : ℝ := Real.exp (-β * h)

/-- `κ [Li_{a} (z) β^{-a} + γ Li_{a+1} (z) β^{-(a+1)}]`. -/
def twoTerm (a β z : ℝ) : ℝ :=
  C.kappa * (polylog a z * β ^ (-a) + C.quarticConst * polylog (a + 1) z * β ^ (-(a + 1)))

/-- The facts stated after (1.4) and (1.5): the limit that defines the pressure exists for every
`β > 0` and every real `h`; the pressure is even, convex and `S`-Lipschitz in `h`; it has a right
derivative at `h = 0`. -/
def PressureBasics : Prop :=
  ∀ β : ℝ, 0 < β →
    (∀ h, Tendsto (fun N : ℕ => finitePressure C N β h) atTop (𝓝 (pressure C β h))) ∧
    (∀ h, pressure C β (-h) = pressure C β h) ∧
    ConvexOn ℝ Set.univ (pressure C β) ∧
    (∀ h h', |pressure C β h - pressure C β h'| ≤ C.spin * |h - h'|) ∧
    DifferentiableWithinAt ℝ (pressure C β) (Set.Ici 0) 0

/-- **Theorem 1.1.** The first clause is (1.12), the second (1.13), the third (1.14). -/
def FreeEnergyExpansion : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d → ∃ K : ℝ,
    (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |freeEnergy C β h - C.idealFreeEnergy β h| ≤
        K * fugacity β h ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ')) ∧
    (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |freeEnergy C β h -
          (C.e₀ - C.spin * h - twoTerm C (((d : ℝ) + 2) / 2) β (fugacity β h))| ≤
        K * fugacity β h * β ^ (-((d : ℝ) + 4) / 2 - σ')) ∧
    ∀ β : ℝ, β₀ ≤ β →
      |freeEnergy C β 0 - (C.e₀ - C.kappa *
          (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
            C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)))| ≤
        K * β ^ (-((d : ℝ) + 4) / 2 - σ')

/-- **Corollary 1.2**, (1.15): both one-sided derivatives of `β f(β, 0)` exist and satisfy the
expansion of the internal energy. -/
def InternalEnergy : Prop :=
  ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ up um : ℝ,
    HasDerivWithinAt (fun b => b * freeEnergy C b 0) up (Set.Ici β) β ∧
    HasDerivWithinAt (fun b => b * freeEnergy C b 0) um (Set.Iic β) β ∧
    ∀ u ∈ ({up, um} : Set ℝ),
      |u - C.e₀ - (d : ℝ) / 2 * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
        K * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)

/-- **Theorem 1.3 (1).** The pressure is real-analytic in positive fields, and its derivative, as a
function of `z`, extends holomorphically to the open unit disc. -/
def Analyticity : Prop :=
  ∀ β : ℝ, 0 < β →
    AnalyticOnNhd ℝ (pressure C β) (Set.Ioi 0) ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      ∀ h : ℝ, 0 < h → g (fugacity β h : ℂ) = ((deriv (pressure C β) h : ℝ) : ℂ)

/-- **Theorem 1.3 (2).** The three clauses are (1.16), (1.17) and (1.18). -/
def MagnetizationExpansion : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d → ∃ K : ℝ,
    (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |C.spin - magnetization C β h - C.idealMagnonDensity β h| ≤
        K * fugacity β h ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
    (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |C.spin - magnetization C β h - twoTerm C ((d : ℝ) / 2) β (fugacity β h)| ≤
        K * fugacity β h * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
    ∀ β : ℝ, β₀ ≤ β →
      |C.spin - magnetization C β 0 - C.kappa *
          (zetaReal ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
            C.quarticConst * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2))| ≤
        K * β ^ (-((d : ℝ) + 2) / 2 - σ')

/-- The two displayed terms of (1.19). -/
def susceptibilityTerms (β h : ℝ) : ℝ :=
  C.kappa * β ^ (1 - (d : ℝ) / 2) * (polylog (((d : ℝ) - 2) / 2) (fugacity β h) +
    C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) (fugacity β h))

/-- **Theorem 1.3 (3).** The first clause is (1.19); the second says that for `0 < a < σ` the
remainder is `o(z β^{-d/2})` uniformly over all `h > 0` with `1 - exp (-β h) ≥ β^{-a}`. -/
def SusceptibilityExpansion : Prop :=
  (∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 < h →
    |susceptibility C β h - susceptibilityTerms C β h| ≤
      K * (fugacity β h * β ^ (-(d : ℝ) / 2 - 1) +
        fugacity β h ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - fugacity β h) *
          (1 + Real.log (β / (1 - fugacity β h))) ^ 3)) ∧
  ∀ a : ℝ, 0 < a → a < sigmaExp d → ∀ ε : ℝ, 0 < ε → ∃ β₁ : ℝ, ∀ β h : ℝ, β₁ ≤ β → 0 < h →
    β ^ (-a) ≤ 1 - fugacity β h →
      |susceptibility C β h - susceptibilityTerms C β h| ≤
        ε * (fugacity β h * β ^ (-(d : ℝ) / 2))

/-- **Theorem 1.4 and Corollary 1.5** share one threshold `β₀`. -/
def SphericalResults : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    SphericalLaw C β ∧ ErgodicRadius C β ∧ ScaledZeros C β ∧ LangevinCrossover C β

/-- **Dyson's correction in three dimensions** (display after (1.14)): nearest neighbors with
`J(±e_j) = 1` and spin `S = ℓ / 2`. -/
def DysonThreeDimensions (ℓ : ℕ) (hℓ : 0 < ℓ) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp 3 → ∃ K : ℝ, ∀ β : ℝ, β₀ ≤ β →
    |freeEnergy (nn3D ℓ hℓ) β 0 -
        (-3 * ((ℓ : ℝ) / 2) ^ 2 -
          zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (3 / 2 : ℝ)) *
            β ^ (-(5 / 2) : ℝ) -
          3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (5 / 2 : ℝ)) *
            β ^ (-(7 / 2) : ℝ))| ≤
      K * β ^ (-(7 / 2) - σ')

/-- **The divergence of the susceptibility in dimension 3** (text after (1.19)):
`χ = κ √π / (β √h) + O(β^{-1/2})` for `u = β h` in `[β^{-a}, 1]` and `0 < a < σ`. -/
def SusceptibilityDivergenceThree (C : FiniteRangeCoupling 3) : Prop :=
  ∀ a : ℝ, 0 < a → a < sigmaExp 3 → ∃ β₁ K : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
    β ^ (-a) ≤ β * h → β * h ≤ 1 →
      |susceptibility C β h - C.kappa * Real.sqrt Real.pi / (β * Real.sqrt h)| ≤
        K * β ^ (-(1 / 2) : ℝ)

/-- **The divergence of the susceptibility in dimension 4** (abstract and text after (1.19)):
`χ = κ β⁻¹ log (1 / u) + O(β⁻¹)` for `u = β h` in `[β^{-a}, 1]` and `0 < a < σ`. -/
def SusceptibilityDivergenceFour (C : FiniteRangeCoupling 4) : Prop :=
  ∀ a : ℝ, 0 < a → a < sigmaExp 4 → ∃ β₁ K : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
    β ^ (-a) ≤ β * h → β * h ≤ 1 →
      |susceptibility C β h - C.kappa * β⁻¹ * Real.log (1 / (β * h))| ≤ K * β⁻¹

/-- The integrals (1.8) and (1.9) converge for every `β > 0` and `h ≥ 0`, also at `h = 0`. -/
def IdealIntegralsConverge : Prop :=
  ∀ β h : ℝ, 0 < β → 0 ≤ h →
    MeasureTheory.IntegrableOn
      (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹) (brillouinZone d) ∧
    MeasureTheory.IntegrableOn
      (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h)))) (brillouinZone d)

/-- All printed main results, for every dimension `d ≥ 3` and every coupling. -/
def MainResults : Prop :=
  (∀ (d : ℕ) (C : FiniteRangeCoupling d), PressureBasics C ∧ IdealIntegralsConverge C ∧
    FreeEnergyExpansion C ∧ InternalEnergy C ∧ Analyticity C ∧ MagnetizationExpansion C ∧
    SusceptibilityExpansion C ∧ SphericalResults C) ∧
  (∀ (ℓ : ℕ) (hℓ : 0 < ℓ), DysonThreeDimensions ℓ hℓ) ∧
  (∀ C : FiniteRangeCoupling 3, SusceptibilityDivergenceThree C) ∧
  ∀ C : FiniteRangeCoupling 4, SusceptibilityDivergenceFour C

end HeisenbergDyson.Main
