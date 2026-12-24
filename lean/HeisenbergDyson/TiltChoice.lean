-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The choice of the numbers for the exponential moments
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Tilt

lemma theta_b_bounds {R : ℕ} (hR : 2 ≤ R) :
    let θ := (R : ℝ) ^ (-(5 / 2 : ℝ))
    let b := -Real.log (1 - θ)
    0 < θ ∧ θ ≤ 1 / 2 ∧ θ ≤ b ∧ b ≤ 2 * θ ∧ 0 < b ∧ b ≤ 1 := by
  intro θ b
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hRpos _
  have hθ_le_half : θ ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ≤ (R : ℝ) ^ (5 / 2 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (R : ℝ) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hR2 (by norm_num)
    have hneg : θ = ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹ := Real.rpow_neg (le_of_lt hRpos) (5 / 2 : ℝ)
    rw [hneg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hpow
    linarith
  have h1mθ_ge : 1 / 2 ≤ 1 - θ := by linarith
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hθ_le_b : θ ≤ b := by
    have := Real.log_le_sub_one_of_pos h1mθ_pos
    linarith
  have hb_le_2θ : b ≤ 2 * θ := by
    have hinv : b = Real.log (1 - θ)⁻¹ := by rw [Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mθ_pos)
    have hmul : ((1 - θ)⁻¹ - 1) * (1 - θ) = θ := by
      rw [sub_mul, inv_mul_cancel₀ (ne_of_gt h1mθ_pos), one_mul]
      ring
    have hge0 : 0 ≤ (1 - θ)⁻¹ - 1 := by nlinarith
    have hfrac : (1 - θ)⁻¹ - 1 ≤ 2 * θ := by nlinarith
    linarith
  exact ⟨hθ_pos, hθ_le_half, hθ_le_b, hb_le_2θ, lt_of_lt_of_le hθ_pos hθ_le_b, by linarith⟩

lemma growth_factor_le_one {c K₁ : ℝ} (hc : 0 < c) (hK₁ : 1 ≤ K₁) :
    ∃ R₂ : ℕ, 2 ≤ R₂ ∧ ∀ R : ℕ, R₂ ≤ R → ∀ x : ℝ,
      |x| ≤ (1 / (160 * c)) * Real.log R →
      x ^ 2 * Real.exp (c * (1 + |x|)) * (2 * K₁ * (R : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 1 := by
  let κ : ℝ := 1 / (160 * c)
  have hκ_pos : 0 < κ := by positivity
  let C₀ : ℝ := κ ^ 2 * 320 ^ 2 * Real.exp c * (2 * K₁)
  have hC₀_pos : 0 < C₀ := by positivity
  let R₂ : ℕ := max 2 (Nat.ceil ((max 1 C₀) ^ (80 : ℕ)))
  refine ⟨R₂, le_max_left _ _, fun R hR x hx => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hlog_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hx_sq : x ^ 2 ≤ κ ^ 2 * (Real.log R) ^ 2 := by
    have h1 : |x| ^ 2 ≤ (κ * Real.log R) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa [sq_abs, mul_pow] using h1
  have hexp_bound : Real.exp (c * (1 + |x|)) ≤ Real.exp c * (R : ℝ) ^ (1 / 160 : ℝ) := by
    have hcκ : c * κ = 1 / 160 := by
      have hc_ne : c ≠ 0 := ne_of_gt hc
      simp only [κ]
      field_simp
    have harg : c * (1 + |x|) ≤ c + (1 / 160 : ℝ) * Real.log R := by
      have := mul_le_mul_of_nonneg_left hx (le_of_lt hc)
      nlinarith
    calc Real.exp (c * (1 + |x|))
        ≤ Real.exp (c + (1 / 160 : ℝ) * Real.log R) := Real.exp_le_exp.mpr harg
      _ = Real.exp c * Real.exp ((1 / 160 : ℝ) * Real.log R) := Real.exp_add _ _
      _ = Real.exp c * (R : ℝ) ^ (1 / 160 : ℝ) := by
            rw [Real.rpow_def_of_pos hRpos, mul_comm (Real.log R)]
  have hlog_bound : Real.log R ≤ 320 * (R : ℝ) ^ (1 / 320 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hRpos (1 / 320 : ℝ))
    rw [Real.log_rpow hRpos] at h
    linarith
  have hlog_sq : (Real.log R) ^ 2 ≤ 320 ^ 2 * (R : ℝ) ^ (1 / 160 : ℝ) := by
    have h1 : (Real.log R) ^ 2 ≤ (320 * (R : ℝ) ^ (1 / 320 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nonneg hlog_bound 2
    have h2 : ((R : ℝ) ^ (1 / 320 : ℝ)) ^ 2 = (R : ℝ) ^ (1 / 160 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRpos)]
      congr 1; norm_num
    rwa [mul_pow, h2] at h1
  have hpow_comb : (R : ℝ) ^ (1 / 160 : ℝ) * (R : ℝ) ^ (1 / 160 : ℝ) *
      (R : ℝ) ^ (-(1 / 40 : ℝ)) = (R : ℝ) ^ (-(1 / 80 : ℝ)) := by
    rw [← Real.rpow_add hRpos, ← Real.rpow_add hRpos]
    congr 1; norm_num
  have hC₀_le : C₀ ≤ (R : ℝ) ^ (1 / 80 : ℝ) := by
    have hRceil : ((max 1 C₀) ^ (80 : ℕ) : ℝ) ≤ (R : ℝ) := by
      have hnat : Nat.ceil ((max 1 C₀) ^ (80 : ℕ)) ≤ R := le_trans (le_max_right _ _) hR
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have hmax_pos : 0 < max 1 C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
    have hpow_eq : ((max 1 C₀) ^ (80 : ℕ)) ^ (1 / 80 : ℝ) = max 1 C₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hmax_pos)]
      have h1 : ((80 : ℕ) : ℝ) * (1 / 80 : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
    calc C₀ ≤ max 1 C₀ := le_max_right 1 C₀
      _ = ((max 1 C₀) ^ (80 : ℕ)) ^ (1 / 80 : ℝ) := hpow_eq.symm
      _ ≤ (R : ℝ) ^ (1 / 80 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg (le_of_lt hmax_pos) 80) hRceil (by norm_num)
  have hterm_nonneg : 0 ≤ 2 * K₁ * (R : ℝ) ^ (-(1 / 40 : ℝ)) := by positivity
  calc x ^ 2 * Real.exp (c * (1 + |x|)) * (2 * K₁ * (R : ℝ) ^ (-(1 / 40 : ℝ)))
      ≤ (κ ^ 2 * (320 ^ 2 * (R : ℝ) ^ (1 / 160 : ℝ))) *
          (Real.exp c * (R : ℝ) ^ (1 / 160 : ℝ)) * (2 * K₁ * (R : ℝ) ^ (-(1 / 40 : ℝ))) := by
            have h1 : x ^ 2 ≤ κ ^ 2 * (320 ^ 2 * (R : ℝ) ^ (1 / 160 : ℝ)) :=
              le_trans hx_sq (mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg κ))
            have h2 := mul_le_mul h1 hexp_bound (le_of_lt (Real.exp_pos _)) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 hterm_nonneg
    _ = C₀ * ((R : ℝ) ^ (1 / 160 : ℝ) * (R : ℝ) ^ (1 / 160 : ℝ) *
          (R : ℝ) ^ (-(1 / 40 : ℝ))) := by simp only [C₀]; ring
    _ = C₀ * (R : ℝ) ^ (-(1 / 80 : ℝ)) := by rw [hpow_comb]
    _ ≤ (R : ℝ) ^ (1 / 80 : ℝ) * (R : ℝ) ^ (-(1 / 80 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC₀_le (le_of_lt (Real.rpow_pos_of_pos hRpos _))
    _ = 1 := by
          rw [← Real.rpow_add hRpos]
          have h0 : (1 / 80 : ℝ) + -(1 / 80 : ℝ) = 0 := by norm_num
          rw [h0, Real.rpow_zero]

end HeisenbergDyson.Tilt
