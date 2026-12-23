-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SiteEnergy
public import HeisenbergDyson.Equilibrium
public import HeisenbergDyson.Selection
public import HeisenbergDyson.MainStatements

@[expose] public section

/-!
# The rate function of the squares of block averages: definitions

`rateObs` is minus the square of the mean of the second spin component over a small cube, minus a
multiple of the squares of the means of the other two components over a large cube, plus a field `x` in
the second direction. The rate function is the largest mean of this observable in an equilibrium state.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg

namespace HeisenbergDyson

variable {d : ℕ}

/-- The component `a` of the total spin of the cube `{0, ..., n}^d`, as a matrix on a larger cube. -/
def coreSum (ℓ n W : ℕ) (a : Fin 3) : Observable (corner d W) ℓ :=
  ∑ x : corner d W, if x.1 ∈ corner d n then atSite x (spinMatrix ℓ a) else 0

/-- **The observable of the rate function.** -/
def rateObs (d ℓ b W : ℕ) (D x : ℝ) : Observable (corner d W) ℓ :=
  ((-((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℝ) : ℂ) • coreSum ℓ b W 1 ^ 2 -
    ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (coreSum ℓ W W 0 ^ 2 + coreSum ℓ W W 2 ^ 2) +
      (x : ℂ) • coreSum ℓ 0 W 1

/-- `s x` is the largest mean of `rateObs` in an equilibrium state. -/
def IsRate (C : FiniteRangeCoupling d) (β : ℝ) (b W : ℕ) (D : ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, (∃ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω ∧
      energy (rateObs d C.S_twice b W D x) ω = s x) ∧
    ∀ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω →
      energy (rateObs d C.S_twice b W D x) ω ≤ s x

/-- The rates come from random functions without zeros. `D` depends on the small cube only. -/
def RateMoments (C : FiniteRangeCoupling d) (β : ℝ) : Prop :=
  ∀ b : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → b ≤ W → ∀ s : ℝ → ℝ, IsRate C β b W D s →
    Selection.Moments s

/-- All ergodic equilibrium states have the same length of the mean spin. -/
def OneRadius (C : FiniteRangeCoupling d) (β : ℝ) : Prop :=
  ∀ ω : State d C.S_twice, IsErgodic ω → IsEquilibrium (siteEnergy C β) ω →
    ‖stateSpin ω‖ = magnetization C β 0

end HeisenbergDyson
