-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Order
public import HeisenbergDyson.ReplicaMoments
public import HeisenbergDyson.KMSEquilibrium
public import HeisenbergDyson.DynamicsLimit
public import HeisenbergDyson.Results

@[expose] public section

/-!
# Theorem 1.4 and Corollary 1.5
-/

noncomputable section
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson

/-- **Theorem 1.4 (2)** from one radius: a translation-invariant KMS state is an equilibrium state. -/
theorem ergodicRadius_of {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (h : OneRadius C β) :
    Main.ErgodicRadius C β :=
  ⟨fun t A => localDynamics_tendsto C t A, fun ω he hk => h ω he (kms_equilibrium hk he.1)⟩

/-- The magnetization is positive at low temperature. -/
theorem magnetization_pos {d : ℕ} (C : FiniteRangeCoupling d) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, β₁ ≤ β → 0 < magnetization C β 0 := by
  obtain ⟨β₀, hβ₀, h⟩ := Main.magnetization_expansion C
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast C.hd
  have hσ : 0 < sigmaExp d := by
    unfold sigmaExp
    positivity
  obtain ⟨K, -, -, h3⟩ := h (sigmaExp d / 2) (by linarith) (by linarith)
  have hS : 0 < C.spin := by
    unfold FiniteRangeCoupling.spin
    have := C.hS_pos
    positivity
  have hp : ∀ e : ℝ, e < 0 → Tendsto (fun β : ℝ => β ^ e) atTop (𝓝 0) := fun e he => by
    have h1 := tendsto_rpow_neg_atTop (y := -e) (by linarith)
    simpa using h1
  have hlim : Tendsto (fun β : ℝ => C.kappa * (zetaReal ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
      C.quarticConst * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)) +
      K * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d / 2)) atTop (𝓝 0) := by
    have h1 := (hp (-(d : ℝ) / 2) (by linarith)).const_mul (zetaReal ((d : ℝ) / 2))
    have h2 := (hp (-((d : ℝ) + 2) / 2) (by linarith)).const_mul
      (C.quarticConst * zetaReal (((d : ℝ) + 2) / 2))
    have h4 := (hp (-((d : ℝ) + 2) / 2 - sigmaExp d / 2) (by linarith)).const_mul K
    simpa using ((h1.add h2).const_mul C.kappa).add h4
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hS))
  refine ⟨max β₀ β₂, lt_max_of_lt_left hβ₀, fun β hβ => ?_⟩
  have h5 := (abs_le.1 (h3 β ((le_max_left _ _).trans hβ))).2
  have h6 := hβ₂ β ((le_max_right _ _).trans hβ)
  linarith

/-- **Theorem 1.4 and Corollary 1.5.** -/
theorem spherical_results {d : ℕ} (C : FiniteRangeCoupling d) : Main.SphericalResults C := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := C.hd; omega⟩
  have hk : 2 ≤ k := by have := C.hd; omega
  obtain ⟨b₁, h₁, hmom⟩ := rate_moments hk C
  obtain ⟨b₂, h₂, hord⟩ := order_of_radius hk C
  obtain ⟨b₃, h₃, hpos⟩ := magnetization_pos C
  refine ⟨max b₁ (max b₂ b₃), lt_max_of_lt_left h₁, fun β hβ => ?_⟩
  have e₁ : b₁ ≤ β := (le_max_left _ _).trans hβ
  have e₂ : b₂ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have e₃ : b₃ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hβ0 : 0 < β := h₁.trans_le e₁
  have hrad : OneRadius C β := radius_of_moments C hβ0 (hmom β e₁)
  obtain ⟨hs, hz, hl⟩ := spherical_of_order C hβ0 (hpos β e₃) (hord β e₂ hrad)
  exact ⟨hs, ergodicRadius_of C hrad, hz, hl⟩

end HeisenbergDyson
