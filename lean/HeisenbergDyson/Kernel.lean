-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The energy kernel of the lattice

`kern u v = (1 + ‖u - v‖) ^ (2 - d)`. A Dirichlet form has the charge bound with the constant `K` if
charges at free slots are paired with a function at the price of the form times the energy of the
charges for this kernel.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson

variable {d : ℕ}

/-- The kernel `(1 + ‖u - v‖) ^ (2 - d)`. -/
def kern (u v : Fin d → ℤ) : ℝ := (1 + ‖u - v‖) ^ (2 - (d : ℝ))

lemma kern_pos (u v : Fin d → ℤ) : 0 < kern u v := by unfold kern; positivity

lemma kern_comm (u v : Fin d → ℤ) : kern u v = kern v u := by unfold kern; rw [norm_sub_rev]

/-- The charge bound for charges in the set `free` and functions that vanish outside `I`. -/
def ChargeBound {V : Type} [Fintype V] (site : V → Fin d → ℤ) (I free : Set V)
    (form : (V → ℝ) → ℝ) (K : ℝ) : Prop :=
  ∀ q Y : V → ℝ, (∀ i, q i ≠ 0 → i ∈ free) → (∀ i, i ∉ I → Y i = 0) →
    (∑ i, q i * Y i) ^ 2 ≤ K * form Y * ∑ i, ∑ j, |q i| * |q j| * kern (site i) (site j)

end HeisenbergDyson
