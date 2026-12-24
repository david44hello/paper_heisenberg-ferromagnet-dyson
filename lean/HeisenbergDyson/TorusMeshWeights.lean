-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import HeisenbergDyson.TorusMeshBonds

@[expose] public section

/-!
# The Hamiltonian of the torus in terms of the weights of the pairs of sites
-/

noncomputable section
open scoped Classical BigOperators NNReal
open HeisenbergFerromagnet HeisenbergDyson.Torus

namespace HeisenbergDyson.TorusBonds

variable {d : ℕ} {C : FiniteRangeCoupling d} {L : ℕ} [NeZero L]

/-- The Hamiltonian of the torus in terms of the weights of the pairs of sites. -/
theorem hamiltonian_eq {β : ℝ} (hβ : 0 < β) :
    -(β : ℂ) • torusHamiltonian C L =
      ∑ x, ∑ y, ((siteWeight C β x y : ℝ) : ℂ) • spinDot C.S_twice x y := by
  rw [torusHamiltonian, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 (y : TorusSite d L) : ((siteWeight C β x y : ℝ) : ℂ) • spinDot C.S_twice x y =
      ∑ u ∈ C.support, if y = move x u then ((β / 2 * C.J u : ℝ) : ℂ) • spinDot C.S_twice x y
        else 0 := by
    rw [siteWeight_coe hβ, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · rfl
    · rw [mul_zero, Complex.ofReal_zero, zero_smul]
  simp only [h1]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), smul_smul]
  refine congrArg₂ (fun (r : ℂ) A => r • A) ?_ rfl
  push_cast
  ring

end HeisenbergDyson.TorusBonds
