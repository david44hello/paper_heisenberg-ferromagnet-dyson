-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FromComparison
public import HeisenbergDyson.TorusLimit

@[expose] public section

/-!
# The main expansions from the comparison with the ideal gas

The one-magnon coefficient is known, so the expansions of the free energy, the internal energy, the
magnetization and the susceptibility follow from the comparison of the finite-volume deficit with the
ideal magnon gas alone.
-/

namespace HeisenbergDyson.Main
open HeisenbergFerromagnet

variable {d : ℕ} (C : FiniteRangeCoupling d)

theorem oneMagnonCoefficient : OneMagnonCoefficient C :=
  fun _ hβ _ hG hreal => siteLog_deriv_zero C hβ hG hreal

theorem expansions_of_comparison (h : Comparison C) :
    FreeEnergyExpansion C ∧ InternalEnergy C ∧ MagnetizationExpansion C ∧
      SusceptibilityExpansion C :=
  ⟨freeEnergyExpansion C h (oneMagnonCoefficient C), internalEnergy C h (oneMagnonCoefficient C),
    magnetizationExpansion C h (oneMagnonCoefficient C),
    susceptibilityExpansion C h (oneMagnonCoefficient C)⟩

end HeisenbergDyson.Main
