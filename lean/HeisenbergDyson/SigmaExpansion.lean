-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.MeshReturn
import HeisenbergDyson.Reduced

/-!
# The two-term expansions at the exponent `σ`

The expansions (1.13) and (1.17) hold with `σ = 1 / (800 d)` itself in the place of `σ' < σ`: the
comparison with the ideal magnon gas has the error `O(z β^{-(d+4)/2-σ})` for the free energy and
`O(z β^{-(d+2)/2-σ})` for the magnetization, and the two-term expansions of the ideal gas have the
smaller errors `O(z β^{-(d+6)/2})` and `O(z β^{-(d+4)/2})`.
-/

noncomputable section
open HeisenbergFerromagnet

namespace HeisenbergDyson.Main

open private exists_model model_freeEnergy magnetization_comparison from HeisenbergDyson.FromComparison

variable {d : ℕ} (C : FiniteRangeCoupling d)

private lemma sigmaExp_le_one (d : ℕ) : sigmaExp d ≤ 1 := by
  unfold sigmaExp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by positivity)]
    linarith

/-- An error with one more power of `β⁻¹` is absorbed by the error with the exponent `σ`. -/
private lemma add_errors {A B D a b K₁ K₂ z β : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hK₂ : 0 ≤ K₂)
    (hab : b ≤ a) (h1 : |A - B| ≤ K₁ * z * β ^ a) (h2 : |B - D| ≤ K₂ * z * β ^ b) :
    |A - D| ≤ (K₁ + K₂) * z * β ^ a := by
  have h3 : K₂ * z * β ^ b ≤ K₂ * z * β ^ a :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ hab) (mul_nonneg hK₂ hz)
  calc |A - D| ≤ |A - B| + |B - D| := abs_sub_le _ _ _
    _ ≤ K₁ * z * β ^ a + K₂ * z * β ^ a := add_le_add h1 (h2.trans h3)
    _ = (K₁ + K₂) * z * β ^ a := by ring

/-- The free energy against that of the ideal magnon gas, with the exponent `σ`. -/
theorem freeEnergy_sub_ideal_sigma : ∃ β₀ K : ℝ, 1 ≤ β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
    |freeEnergy C β h - C.idealFreeEnergy β h| ≤
      K * fugacity β h * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by
  obtain ⟨M, hM⟩ := exists_model C (HeisenbergDyson.comparison C) (oneMagnonCoefficient C)
  obtain ⟨K, -, hK⟩ := (t05_thermodynamic_integration_and_internal_energy.2.2 d C M).1
  refine ⟨M.β₀, K, by linarith [M.hβ₀_pos], fun β h hβ hh => ?_⟩
  have h1 := (hK β hβ).2.2 h hh
  rw [model_freeEnergy C hM] at h1
  exact h1

/-- The magnetization against the ideal magnon density, with the exponent `σ`. -/
theorem magnetization_sub_ideal_sigma : ∃ β₀ K : ℝ, 1 ≤ β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
    |C.spin - magnetization C β h - C.idealMagnonDensity β h| ≤
      K * fugacity β h * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
  obtain ⟨β₀, K, hβ₀, hK, hcmp⟩ := HeisenbergDyson.comparison C
  refine ⟨β₀, K, hβ₀, fun β h hβ hh => ?_⟩
  have hβ' : 0 < β := by linarith
  refine (magnetization_comparison C hβ' (by positivity) (hcmp β hβ) hh).trans (le_of_eq ?_)
  ring

/-- **(1.13) with `σ' = σ`**: the two-term expansion of the free energy. -/
theorem free_energy_two_terms_sigma : ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
    |freeEnergy C β h -
        (C.e₀ - C.spin * h - Main.twoTerm C (((d : ℝ) + 2) / 2) β (Main.fugacity β h))| ≤
      K * Main.fugacity β h * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by
  obtain ⟨β₀, K₁, hβ₀, h1⟩ := freeEnergy_sub_ideal_sigma C
  obtain ⟨_, K₂, -, hK₂, h2⟩ := (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.2
  refine ⟨β₀, K₁ + K₂, by linarith, fun β h hβ hh => ?_⟩
  have hs : ((d : ℝ) + 2) / 2 + 1 = ((d : ℝ) + 4) / 2 := by ring
  have h3 := (h2 β h (hβ₀.trans hβ) hh).2
  refine add_errors (hβ₀.trans hβ) (Real.exp_pos _).le hK₂.le ?_ (h1 β h hβ hh)
    (b := -((d : ℝ) + 6) / 2) ?_
  · linarith [sigmaExp_le_one d]
  · rw [twoTerm, hs, ← neg_div, ← neg_div]
    exact h3

/-- **(1.17) with `σ' = σ`**: the two-term expansion of the magnetization. -/
theorem magnetization_two_terms_sigma : ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
    |C.spin - magnetization C β h - Main.twoTerm C ((d : ℝ) / 2) β (Main.fugacity β h)| ≤
      K * Main.fugacity β h * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
  obtain ⟨β₀, K₁, hβ₀, h1⟩ := magnetization_sub_ideal_sigma C
  obtain ⟨K₂, _, hK₂, -, h2⟩ := (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.2
  refine ⟨β₀, K₁ + K₂, by linarith, fun β h hβ hh => ?_⟩
  have hs : (d : ℝ) / 2 + 1 = ((d : ℝ) + 2) / 2 := by ring
  have h3 := (h2 β h (hβ₀.trans hβ) hh).1
  refine add_errors (hβ₀.trans hβ) (Real.exp_pos _).le hK₂.le ?_ (h1 β h hβ hh)
    (b := -((d : ℝ) + 4) / 2) ?_
  · linarith [sigmaExp_le_one d]
  · rw [twoTerm, hs, ← neg_div, ← neg_div]
    exact h3

end HeisenbergDyson.Main
