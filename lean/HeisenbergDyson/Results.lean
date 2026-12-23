-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshReturn
public import HeisenbergDyson.Reduced
public import HeisenbergDyson.Specializations
public import HeisenbergDyson.AnalyticPressure

@[expose] public section

/-!
# The theorems on the free energy and the magnetization

Theorem 1.1, Corollary 1.2 and Theorem 1.3, with the special cases of dimensions 3 and 4.
-/

noncomputable section
open HeisenbergFerromagnet

namespace HeisenbergDyson.Main

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- **Theorem 1.1.** -/
theorem free_energy_expansion : FreeEnergyExpansion C :=
  (expansions_of_comparison C (HeisenbergDyson.comparison C)).1

/-- **Corollary 1.2.** -/
theorem internal_energy : InternalEnergy C :=
  (expansions_of_comparison C (HeisenbergDyson.comparison C)).2.1

/-- **Theorem 1.3 (1).** -/
theorem analyticity_in_field : Analyticity C := analyticity C

/-- **Theorem 1.3 (2).** -/
theorem magnetization_expansion : MagnetizationExpansion C :=
  (expansions_of_comparison C (HeisenbergDyson.comparison C)).2.2.1

/-- **Theorem 1.3 (3).** -/
theorem susceptibility_expansion : SusceptibilityExpansion C :=
  (expansions_of_comparison C (HeisenbergDyson.comparison C)).2.2.2

/-- **Dyson's correction** in three dimensions, nearest neighbors. -/
theorem dyson_three_dimensions (ℓ : ℕ) (hℓ : 0 < ℓ) : DysonThreeDimensions ℓ hℓ :=
  dysonThreeDimensions ℓ hℓ (free_energy_expansion _)

/-- The divergence of the susceptibility in dimension 3. -/
theorem susceptibility_divergence_three (C : FiniteRangeCoupling 3) :
    SusceptibilityDivergenceThree C :=
  susceptibilityDivergenceThree C (susceptibility_expansion C)

/-- The divergence of the susceptibility in dimension 4. -/
theorem susceptibility_divergence_four (C : FiniteRangeCoupling 4) :
    SusceptibilityDivergenceFour C :=
  susceptibilityDivergenceFour C (susceptibility_expansion C)

end HeisenbergDyson.Main
