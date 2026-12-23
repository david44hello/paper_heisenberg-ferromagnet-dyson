-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalFinal
public import HeisenbergDyson.SigmaExpansion
public import HeisenbergDyson.Specializations
public import HeisenbergDyson.ObjectChecks
public import HeisenbergDyson.KMSErgodic
public import HeisenbergDyson.SectionOne

@[expose] public section

/-!
# The theorems of the paper with their formulas

One theorem for each printed result. `C` is a coupling `J` with finite range that generates `ℤ^d`,
`d ≥ 3`, with a spin `S = C.spin`. Everywhere `z = exp (-β h)` and `σ = sigmaExp d = 1 / (800 d)`,
`κ = C.kappa`, `γ = C.quarticConst`, `e₀ = C.e₀`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **The spin matrices** (before (1.2)): `[S¹, S²] = i S³` and its cyclic versions, and
`S · S = S (S + 1)` for the spin `S = ℓ / 2`. -/
theorem spin_relations (ℓ : ℕ) :
    spinMatrix ℓ 0 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 0 =
      Complex.I • spinMatrix ℓ 2 ∧
    spinMatrix ℓ 1 * spinMatrix ℓ 2 - spinMatrix ℓ 2 * spinMatrix ℓ 1 =
      Complex.I • spinMatrix ℓ 0 ∧
    spinMatrix ℓ 2 * spinMatrix ℓ 0 - spinMatrix ℓ 0 * spinMatrix ℓ 2 =
      Complex.I • spinMatrix ℓ 1 ∧
    ∑ a : Fin 3, spinMatrix ℓ a * spinMatrix ℓ a =
      ((ℓ : ℂ) / 2 * ((ℓ : ℂ) / 2 + 1)) • (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :=
  ⟨spin_commutator_12 ℓ, spin_commutator_23 ℓ, spin_commutator_31 ℓ, spin_casimir ℓ⟩

/-- **The pressure** (after (1.4) and (1.5)): the limit over the cubes exists for all `β > 0` and all
real `h`; the pressure is even, convex and Lipschitz in `h` with the constant `S`, and it has a right
derivative at `h = 0`. -/
theorem pressure_exists (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    (∀ h, Tendsto (fun N : ℕ => finitePressure C N β h) atTop (𝓝 (pressure C β h))) ∧
    (∀ h, pressure C β (-h) = pressure C β h) ∧
    ConvexOn ℝ Set.univ (pressure C β) ∧
    (∀ h h', |pressure C β h - pressure C β h'| ≤ C.spin * |h - h'|) ∧
    DifferentiableWithinAt ℝ (pressure C β) (Set.Ici 0) 0 :=
  Main.pressureBasics C β hβ

/-- **The one-sided derivatives** of the pressure in the field (around (1.5)) exist for `β > 0` at every `h`.
At `h = 0` the right derivative is `m(β)` and the left derivative is `-m(β)`. -/
theorem one_sided_derivatives (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    (∀ h, DifferentiableWithinAt ℝ (pressure C β) (Set.Ici h) h ∧
      DifferentiableWithinAt ℝ (pressure C β) (Set.Iic h) h) ∧
    HasDerivWithinAt (pressure C β) (magnetization C β 0) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (pressure C β) (-magnetization C β 0) (Set.Iic 0) 0 :=
  Main.one_sided_derivatives C β hβ

/-- **Convexity in `β`** (before Corollary 1.2): `β ↦ -β f(β, 0)` is convex on `(0, ∞)`. -/
theorem convex_in_beta (C : FiniteRangeCoupling d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun β => -β * freeEnergy C β 0 :=
  Main.convex_in_beta C

/-- **The constants**, (1.7): the matrix `D` is positive definite, `γ` and `κ` are positive. -/
theorem constants_positive (C : FiniteRangeCoupling d) :
    C.stiffnessMatrix.PosDef ∧ 0 < C.quarticConst ∧ 0 < C.kappa :=
  Main.constants_positive C

/-- **The constants for nearest neighbors in three dimensions** (after (1.14)) with `J(±e_j) = 1` and
the spin `S = ℓ / 2`: `e₀ = -3 S²`, `D = S I`, `κ = (4 π S)^{-3/2} = (8 π^{3/2} S^{3/2})⁻¹` and
`γ = 3 / (16 S)`. -/
theorem nearest_neighbor_constants (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (nn3D ℓ hℓ).e₀ = -3 * ((ℓ : ℝ) / 2) ^ 2 ∧
    (nn3D ℓ hℓ).stiffnessMatrix = ((ℓ : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (nn3D ℓ hℓ).kappa = (4 * Real.pi * ((ℓ : ℝ) / 2)) ^ (-(3 / 2) : ℝ) ∧
    (nn3D ℓ hℓ).kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (3 / 2 : ℝ))⁻¹ ∧
    (nn3D ℓ hℓ).quarticConst = 3 / (16 * ((ℓ : ℝ) / 2)) :=
  Main.nn3D_constants ℓ hℓ

/-- **The polylogarithm** (before (1.10)): its series converges for `0 ≤ z < 1`, and at `z = 1` for
`s > 1`. There its value is `ζ(s)`, and `zetaReal` is Riemann's zeta function. -/
theorem polylog_and_zeta :
    (∀ s z : ℝ, 0 ≤ z → (z < 1 ∨ z = 1 ∧ 1 < s) →
      Summable fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) ∧
    ∀ s : ℝ, 1 < s → ((zetaReal s : ℝ) : ℂ) = riemannZeta s ∧ polylog s 1 = zetaReal s :=
  ⟨fun _ _ hz h => Main.polylog_summable hz h, fun _ hs => Main.zetaReal_eq hs⟩

/-- **The ideal magnon gas** (after (1.9)): the integrals (1.8) and (1.9) converge for `β > 0` and
`h ≥ 0`, also at `h = 0`. -/
theorem ideal_integrals_converge (C : FiniteRangeCoupling d) (β h : ℝ) (hβ : 0 < β) (hh : 0 ≤ h) :
    MeasureTheory.IntegrableOn
      (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹) (brillouinZone d) ∧
    MeasureTheory.IntegrableOn
      (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h)))) (brillouinZone d) :=
  Main.idealIntegralsConverge C β h hβ hh

/-- **Theorem 1.1**, (1.12), (1.13) and (1.14), for `0 < σ' < σ` and all large `β`; the first two for all `h ≥ 0`. -/
theorem theorem_1_1_free_energy (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d → ∃ K : ℝ,
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |freeEnergy C β h - C.idealFreeEnergy β h| ≤
          K * Real.exp (-β * h) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ')) ∧
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |freeEnergy C β h - (C.e₀ - C.spin * h - C.kappa *
            (polylog (((d : ℝ) + 2) / 2) (Real.exp (-β * h)) * β ^ (-(((d : ℝ) + 2) / 2)) +
              C.quarticConst * polylog (((d : ℝ) + 2) / 2 + 1) (Real.exp (-β * h)) *
                β ^ (-(((d : ℝ) + 2) / 2 + 1))))| ≤
          K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 4) / 2 - σ')) ∧
      ∀ β : ℝ, β₀ ≤ β →
        |freeEnergy C β 0 - (C.e₀ - C.kappa *
            (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)))| ≤
          K * β ^ (-((d : ℝ) + 4) / 2 - σ') :=
  Main.free_energy_expansion C

/-- **(1.13) at the exponent `σ` itself** (remark after Theorem 1.1), for all large `β` and all `h ≥ 0`. -/
theorem free_energy_at_sigma (C : FiniteRangeCoupling d) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |freeEnergy C β h - (C.e₀ - C.spin * h - C.kappa *
          (polylog (((d : ℝ) + 2) / 2) (Real.exp (-β * h)) * β ^ (-(((d : ℝ) + 2) / 2)) +
            C.quarticConst * polylog (((d : ℝ) + 2) / 2 + 1) (Real.exp (-β * h)) *
              β ^ (-(((d : ℝ) + 2) / 2 + 1))))| ≤
        K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) :=
  Main.free_energy_two_terms_sigma C

/-- **Dyson's correction in three dimensions** (display after (1.14)), for nearest neighbors with
`J(±e_j) = 1` and the spin `S = ℓ / 2`, for `0 < σ' < σ = 1 / 2400` and all large `β`. -/
theorem dyson_correction (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp 3 → ∃ K : ℝ, ∀ β : ℝ, β₀ ≤ β →
      |freeEnergy (nn3D ℓ hℓ) β 0 -
          (-3 * ((ℓ : ℝ) / 2) ^ 2 -
            zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (3 / 2 : ℝ)) *
              β ^ (-(5 / 2) : ℝ) -
            3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (5 / 2 : ℝ)) *
              β ^ (-(7 / 2) : ℝ))| ≤
        K * β ^ (-(7 / 2) - σ') :=
  Main.dyson_three_dimensions ℓ hℓ

/-- **Corollary 1.2**, (1.15): for all large `β` the one-sided derivatives of `β ↦ β f(β, 0)` exist and
have the expansion of the internal energy. -/
theorem corollary_1_2_internal_energy (C : FiniteRangeCoupling d) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ up um : ℝ,
      HasDerivWithinAt (fun b => b * freeEnergy C b 0) up (Set.Ici β) β ∧
      HasDerivWithinAt (fun b => b * freeEnergy C b 0) um (Set.Iic β) β ∧
      ∀ u ∈ ({up, um} : Set ℝ),
        |u - C.e₀ -
            (d : ℝ) / 2 * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
          K * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) :=
  Main.internal_energy C

/-- **Theorem 1.3 (1).** For every `β > 0` the pressure is real-analytic in positive fields. Its derivative in the
field, as a function of `z = exp (-β h)`, extends holomorphically to the open unit disc. -/
theorem theorem_1_3_analyticity (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    AnalyticOnNhd ℝ (pressure C β) (Set.Ioi 0) ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      ∀ h : ℝ, 0 < h → g (Real.exp (-β * h) : ℂ) = ((deriv (pressure C β) h : ℝ) : ℂ) := by
  have h := Main.analyticity_in_field C β hβ
  simpa only [Main.fugacity] using h

/-- **Theorem 1.3 (2)**, (1.16), (1.17) and (1.18), for `0 < σ' < σ` and all large `β`; the first two for all `h ≥ 0`. -/
theorem theorem_1_3_magnetization (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d → ∃ K : ℝ,
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |C.spin - magnetization C β h - C.idealMagnonDensity β h| ≤
          K * Real.exp (-β * h) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |C.spin - magnetization C β h - C.kappa *
            (polylog ((d : ℝ) / 2) (Real.exp (-β * h)) * β ^ (-((d : ℝ) / 2)) +
              C.quarticConst * polylog ((d : ℝ) / 2 + 1) (Real.exp (-β * h)) *
                β ^ (-((d : ℝ) / 2 + 1)))| ≤
          K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
      ∀ β : ℝ, β₀ ≤ β →
        |C.spin - magnetization C β 0 - C.kappa *
            (zetaReal ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
              C.quarticConst * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2))| ≤
          K * β ^ (-((d : ℝ) + 2) / 2 - σ') :=
  Main.magnetization_expansion C

/-- **(1.17) at the exponent `σ` itself** (remark after Theorem 1.1), for all large `β` and all `h ≥ 0`. -/
theorem magnetization_at_sigma (C : FiniteRangeCoupling d) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |C.spin - magnetization C β h - C.kappa *
          (polylog ((d : ℝ) / 2) (Real.exp (-β * h)) * β ^ (-((d : ℝ) / 2)) +
            C.quarticConst * polylog ((d : ℝ) / 2 + 1) (Real.exp (-β * h)) *
              β ^ (-((d : ℝ) / 2 + 1)))| ≤
        K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) :=
  Main.magnetization_two_terms_sigma C

/-- **Theorem 1.3 (3)**, (1.19), for all large `β` and all `h > 0`, and the remainder `o(z β^{-d/2})` as `β → ∞`,
uniformly for `1 - exp (-β h) ≥ β^{-a}`, `0 < a < σ`. -/
theorem theorem_1_3_susceptibility (C : FiniteRangeCoupling d) :
    (∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 < h →
      |susceptibility C β h - C.kappa * β ^ (1 - (d : ℝ) / 2) *
          (polylog (((d : ℝ) - 2) / 2) (Real.exp (-β * h)) +
            C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) (Real.exp (-β * h)))| ≤
        K * (Real.exp (-β * h) * β ^ (-(d : ℝ) / 2 - 1) +
          Real.exp (-β * h) ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - Real.exp (-β * h)) *
            (1 + Real.log (β / (1 - Real.exp (-β * h)))) ^ 3)) ∧
    ∀ a : ℝ, 0 < a → a < sigmaExp d → ∀ ε : ℝ, 0 < ε → ∃ β₁ : ℝ, ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ 1 - Real.exp (-β * h) →
        |susceptibility C β h - C.kappa * β ^ (1 - (d : ℝ) / 2) *
            (polylog (((d : ℝ) - 2) / 2) (Real.exp (-β * h)) +
              C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) (Real.exp (-β * h)))| ≤
          ε * (Real.exp (-β * h) * β ^ (-(d : ℝ) / 2)) :=
  Main.susceptibility_expansion C

/-- **Dimension 3** (text after (1.19)): `χ = κ √π / (β √h) + O(β^{-1/2})` for `0 < a < σ`, all large
`β` and `β^{-a} ≤ β h ≤ 1`. -/
theorem susceptibility_dimension_three (C : FiniteRangeCoupling 3) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 3) : ∃ β₁ K : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h - C.kappa * Real.sqrt Real.pi / (β * Real.sqrt h)| ≤
          K * β ^ (-(1 / 2) : ℝ) :=
  Main.susceptibility_divergence_three C a h0 h1

/-- **Dimension 4** (abstract and text after (1.19)): `χ = κ β⁻¹ log (1 / (β h)) + O(β⁻¹)` for
`0 < a < σ`, all large `β` and `β^{-a} ≤ β h ≤ 1`. -/
theorem susceptibility_dimension_four (C : FiniteRangeCoupling 4) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 4) : ∃ β₁ K : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h - C.kappa * β⁻¹ * Real.log (1 / (β * h))| ≤ K * β⁻¹ :=
  Main.susceptibility_divergence_four C a h0 h1

/-- **Both terms in dimension 3** (text after (1.19)): for `0 < a < σ` and `β^{-a} ≤ β h ≤ 1` the
susceptibility is `κ β^{-1/2} Li_{1/2}(z) + κ γ β^{-3/2} Li_{3/2}(z) + o(β^{-3/2})` as `β → ∞`, uniformly in `h`. -/
theorem susceptibility_two_terms_three (C : FiniteRangeCoupling 3) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 3) (ε : ℝ) (hε : 0 < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h -
            (C.kappa * β ^ (-(1 / 2) : ℝ) * polylog (1 / 2) (Real.exp (-β * h)) +
              C.kappa * C.quarticConst * β ^ (-(3 / 2) : ℝ) *
                polylog (3 / 2) (Real.exp (-β * h)))| ≤ ε * β ^ (-(3 / 2) : ℝ) :=
  Main.two_terms_three C a h0 h1 ε hε

/-- **Both terms in dimension 4** (text after (1.19)): for `0 < a < σ` and `β^{-a} ≤ β h ≤ 1` the
susceptibility is `-κ β^{-1} log (1 - z) + κ γ β^{-2} Li_2(z) + o(β^{-2})` as `β → ∞`, uniformly in `h`. -/
theorem susceptibility_two_terms_four (C : FiniteRangeCoupling 4) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 4) (ε : ℝ) (hε : 0 < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h -
            (C.kappa * β ^ (-1 : ℝ) * -Real.log (1 - Real.exp (-β * h)) +
              C.kappa * C.quarticConst * β ^ (-2 : ℝ) * polylog 2 (Real.exp (-β * h)))| ≤
          ε * β ^ (-2 : ℝ) :=
  Main.two_terms_four C a h0 h1 ε hε

/-- **Theorem 1.4 and Corollary 1.5** hold for all `β` from one threshold on. The parts are written
out in `theorem_1_4_spherical_law`, `theorem_1_4_ergodic_radius`, `corollary_1_5_zeros` and
`corollary_1_5_langevin`. -/
theorem theorem_1_4_and_corollary_1_5 (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      Main.SphericalLaw C β ∧ Main.ErgodicRadius C β ∧ Main.ScaledZeros C β ∧
        Main.LangevinCrossover C β :=
  spherical_results C

/-- **Theorem 1.4 (1)**, (1.20), for all large `β`: `m = m(β)` is positive, and at zero field on even tori every
moment of the mean spin in the direction of a unit vector `u` converges to that of the sphere of radius `m`. -/
theorem theorem_1_4_spherical_law (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < magnetization C β 0 ∧
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
        Tendsto (fun n : ℕ => torusExpectation C n β 0 (meanSpin C.S_twice u ^ k)) atTop
          (𝓝 (magnetization C β 0 ^ k * sphereAverage fun v => inner ℝ u v ^ k)) := by
  obtain ⟨β₀, h0, h⟩ := spherical_results C
  exact ⟨β₀, h0, fun β hβ => (h β hβ).1⟩

/-- **Theorem 1.4 (2)**, (1.21): the dynamics exists, and for all large `β` every ergodic KMS state at
zero field has a mean spin of length `m(β)`. -/
theorem theorem_1_4_ergodic_radius (C : FiniteRangeCoupling d) :
    (∀ (t : ℝ) (A : OAI.Heisenberg.QuasiLocal d C.S_twice),
      Tendsto (fun N : ℕ => localDynamics C (cube d N) t A) atTop (𝓝 (dynamics C t A))) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ ω : OAI.Heisenberg.State d C.S_twice,
      IsErgodic ω → IsKMS C β ω → ‖stateSpin ω‖ = magnetization C β 0 := by
  obtain ⟨β₀, h0, h⟩ := spherical_results C
  exact ⟨(h β₀ le_rfl).2.1.1, β₀, h0, fun β hβ => (h β hβ).2.1.2⟩

/-- **Ergodic equilibrium states exist**: for every `β > 0` there is an ergodic KMS state at zero field.
(The paper does not state this. It shows that Theorem 1.4 (2) speaks about states that exist.) -/
theorem ergodic_kms_state_exists (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    ∃ ω : OAI.Heisenberg.State d C.S_twice, IsErgodic ω ∧ IsKMS C β ω :=
  exists_ergodic_kms C hβ

/-- **Corollary 1.5 (1)**, (1.22), for all large `β`: `m = m(β)` is positive, and the scaled partition
ratio converges to `sinh (m t) / (m t)` locally uniformly on `ℂ`. For every `K` and all large even `L`
the zeros closest to the origin are the `K` pairs `± i y_j` with `j = 0, …, K - 1`, they are simple, and
`β V y_j → π (j + 1) / m`. -/
theorem corollary_1_5_zeros (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < magnetization C β 0 ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (t : ℂ) =>
          torusPartition C n β (t / (β * evenVolume d n)) / torusPartition C n β 0)
        (sinhSinc (magnetization C β 0)) atTop ∧
      ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ y : ℕ → ℝ, 0 < y 0 ∧ StrictMono y ∧
        (∀ j < K, ∀ s ∈ ({1, -1} : Set ℂ),
          torusPartition C n β (s * Complex.I * y j) = 0 ∧
          deriv (torusPartition C n β) (s * Complex.I * y j) ≠ 0) ∧
        (∀ j < K, |β * evenVolume d n * y j - Real.pi * (j + 1) / magnetization C β 0| ≤ ε) ∧
        ∀ h : ℂ, torusPartition C n β h = 0 →
          (∃ j < K, h = Complex.I * y j ∨ h = -(Complex.I * y j)) ∨ ∀ j < K, y j < ‖h‖ := by
  obtain ⟨β₀, h0, h⟩ := spherical_results C
  exact ⟨β₀, h0, fun β hβ => ⟨(h β hβ).1.1, (h β hβ).2.2.1⟩⟩

/-- **Corollary 1.5 (2)**, (1.23), for all large `β`: `m = m(β)` is positive; the mean magnetization
and its derivative at the scale `1 / (β V)`, the tilted moments, and the concentration at `m e₃` for
fields `h_L ↓ 0` with `β V h_L → ∞`. The moments are those in the direction of a unit vector `u`. -/
theorem corollary_1_5_langevin (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < magnetization C β 0 ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (ξ : ℝ) => (evenVolume d n)⁻¹ *
          torusExpectation C n β (ξ / (β * evenVolume d n)) (totalSpin C.S_twice 2))
        (langevinMag (magnetization C β 0)) atTop ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (ξ : ℝ) => (β * evenVolume d n)⁻¹ *
          deriv (fun h => (evenVolume d n)⁻¹ * torusExpectation C n β h (totalSpin C.S_twice 2))
            (ξ / (β * evenVolume d n)))
        (langevinSusc (magnetization C β 0)) atTop ∧
      (∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
        TendstoLocallyUniformly
          (fun (n : ℕ) (ξ : ℝ) =>
            torusExpectation C n β (ξ / (β * evenVolume d n)) (meanSpin C.S_twice u ^ k))
          (fun ξ => magnetization C β 0 ^ k *
            ((sphereAverage fun v => inner ℝ u v ^ k * Real.exp (ξ * magnetization C β 0 * v 2)) /
              sphereAverage fun v => Real.exp (ξ * magnetization C β 0 * v 2))) atTop) ∧
      ∀ field : ℕ → ℝ, (∀ n, 0 < field n) → Tendsto field atTop (𝓝 0) →
        Tendsto (fun n => β * evenVolume d n * field n) atTop atTop →
        ∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
          Tendsto (fun n : ℕ => torusExpectation C n β (field n) (meanSpin C.S_twice u ^ k)) atTop
            (𝓝 ((magnetization C β 0 * u 2) ^ k)) := by
  obtain ⟨β₀, h0, h⟩ := spherical_results C
  exact ⟨β₀, h0, fun β hβ => ⟨(h β hβ).1.1, (h β hβ).2.2.2⟩⟩

end HeisenbergDyson
