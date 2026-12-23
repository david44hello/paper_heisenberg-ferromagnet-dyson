-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Dir

@[expose] public section

/-!
# The smooth part in the square norm
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **The smooth part, square norm** over the blocks `j, ..., j + k`. -/
theorem dir_smooth (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      ∀ j k : ℕ, j + k < u.m →
        ∑ ω, μ ω * sqn ((E ω).dev (φ ω) (j * u.n * u.Q) ((k + 1) * (u.n * u.Q))) ≤
          c' * ((k + 1) * small d β T) := by
  obtain ⟨c₁, h1, hb⟩ := budget_smooth C B c
  refine ⟨max 1 (8 * c * c₁), le_max_left _ _, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h j k hjk
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos
  have hs := h.small_nonneg
  refine (h.interval_le (χ := φ) (g := fun _ => slopeS c β x₀) (c₁ := c₁) (by linarith) hs h.smooth
    (fun _ v => h.slopeS_nonneg v) (by positivity) (mul_nonneg hc.le h.tiny_nonneg) hjk fun i _ =>
      hb Λ x₀ u lam Kc β T c _ _ h.scale hc.le le_rfl (by positivity) le_rfl
        (mul_nonneg hc.le h.tiny_nonneg) le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end HeisenbergDyson
