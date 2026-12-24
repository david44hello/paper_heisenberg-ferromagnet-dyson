-- From OpenAI's library openai/math (https://github.com/openai/math), commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
-- licensed under the Apache License 2.0; see LICENSE and NOTICE. Changed here: most definitions moved to HeisenbergDyson/Definitions.lean.
module

public import HeisenbergDyson.Definitions
public import Mathlib

@[expose] public section

namespace OAI

universe u v


noncomputable section
open scoped ComplexConjugate ENNReal Classical

namespace Heisenberg

def NearestNeighbor {d : ℕ} (x y : Site d) : Prop :=
  ∑ i : Fin d, |x i - y i| = (1 : ℤ)

def volumeEdges {d : ℕ} (Λ : Finset (Site d)) : Finset (Site d × Site d) :=
  (Λ ×ˢ Λ).filter fun p => NearestNeighbor p.1 p.2 ∧ WellOrderingRel p.1 p.2

def hamiltonian (d ℓ : ℕ) (Λ : Finset (Site d)) : QuasiLocal d ℓ :=
  -∑ e ∈ volumeEdges Λ,
    (spinX d ℓ e.1 * spinX d ℓ e.2 + spinY d ℓ e.1 * spinY d ℓ e.2 +
      spinZ d ℓ e.1 * spinZ d ℓ e.2)

def box (d n : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

def finiteDynamics (d ℓ : ℕ) (Λ : Finset (Site d)) (t : ℝ)
    (A : QuasiLocal d ℓ) : QuasiLocal d ℓ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • hamiltonian d ℓ Λ) * A *
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamiltonian d ℓ Λ)

def dynamics (d ℓ : ℕ) (t : ℝ) (A : QuasiLocal d ℓ) : QuasiLocal d ℓ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => finiteDynamics d ℓ (box d n) t A)

def DynamicsConverges (d ℓ : ℕ) : Prop :=
  ∀ (t : ℝ) (A : QuasiLocal d ℓ),
    Filter.Tendsto (fun n : ℕ => finiteDynamics d ℓ (box d n) t A)
      Filter.atTop (nhds (dynamics d ℓ t A))

def IsKMS {d ℓ : ℕ} (β : ℝ) (ω : State d ℓ) : Prop :=
  0 < β ∧ ∀ A B : QuasiLocal d ℓ, ∃ F : ℂ → ℂ,
    ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β} ∧
    DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β} ∧
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C) ∧
    (∀ t : ℝ, F t = ω.functional (A * dynamics d ℓ t B)) ∧
    (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = ω.functional (dynamics d ℓ t B * A))

end Heisenberg
end

end OAI
