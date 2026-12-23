-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The scales of the refinement

The scale after `R` is `r = ⌈R ^ (9 / 10)⌉`. The errors `D / log R` form a geometric series.
-/

noncomputable section

namespace HeisenbergDyson.Refine

private lemma rpow_bound {R : ℝ} (hR : 2 ^ 20 ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ) ^ (20 * t) ≤ R ^ t := by
  have h1 : (2 : ℝ) ^ (20 * t) = (2 ^ 20 : ℝ) ^ t := by
    rw [Real.rpow_mul two_pos.le]
    norm_num
  rw [h1]
  exact Real.rpow_le_rpow (by positivity) hR ht

/-- **The next scale.** -/
theorem exists_scale {R : ℕ} (hR : 2 ^ 20 ≤ R) : ∃ r : ℕ, (R : ℝ) ^ (9 / 10 : ℝ) ≤ r ∧
    1 ≤ r ∧ 2 * r ≤ R ∧ Real.log r ≤ 19 / 20 * Real.log R := by
  have hR' : (2 : ℝ) ^ 20 ≤ R := by exact_mod_cast hR
  have h0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR'
  have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : (⌈(R : ℝ) ^ (9 / 10 : ℝ)⌉₊ : ℝ) ≤ 2 * (R : ℝ) ^ (9 / 10 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]
  have h3 : (4 : ℝ) ≤ (R : ℝ) ^ (1 / 10 : ℝ) := by
    refine le_trans (le_of_eq ?_) (rpow_bound hR' (by norm_num : (0 : ℝ) ≤ 1 / 10))
    norm_num
  have h4 : (2 : ℝ) ≤ (R : ℝ) ^ (1 / 20 : ℝ) := by
    refine le_trans (le_of_eq ?_) (rpow_bound hR' (by norm_num : (0 : ℝ) ≤ 1 / 20))
    norm_num
  have h5 : (R : ℝ) ^ (1 / 10 : ℝ) * (R : ℝ) ^ (9 / 10 : ℝ) = R := by
    rw [← Real.rpow_add h0]
    norm_num
  have h6 : (R : ℝ) ^ (1 / 20 : ℝ) * (R : ℝ) ^ (9 / 10 : ℝ) = (R : ℝ) ^ (19 / 20 : ℝ) := by
    rw [← Real.rpow_add h0]
    norm_num
  have h7 : 1 ≤ ⌈(R : ℝ) ^ (9 / 10 : ℝ)⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  refine ⟨_, Nat.le_ceil _, h7, ?_, ?_⟩
  · have h8 : 2 * (⌈(R : ℝ) ^ (9 / 10 : ℝ)⌉₊ : ℝ) ≤ R := by nlinarith
    exact_mod_cast h8
  · rw [← Real.log_rpow h0]
    refine Real.log_le_log (by exact_mod_cast h7) (h2.trans ?_)
    rw [← h6]
    exact mul_le_mul_of_nonneg_right h4 (by linarith)

/-- **The sum over the scales.** `Good R` says that there is a partition with the scale `R` and an
error of at most `19 D / log R`. -/
theorem exists_good {R₁ : ℕ} (h1 : 2 ^ 20 ≤ R₁) {Good : ℕ → Prop}
    (hstep : ∀ R r : ℕ, R₁ ≤ R → (R : ℝ) ^ (9 / 10 : ℝ) ≤ r → 1 ≤ r → 2 * r ≤ R →
      Real.log r ≤ 19 / 20 * Real.log R → Good R → Good r) (L : ℕ) (hL : R₁ ≤ L) (h : Good L) :
    ∃ R, R₁ ≤ R ∧ R ≤ R₁ ^ 2 ∧ Good R := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases h2 : L ≤ R₁ ^ 2
    · exact ⟨L, hL, h2, h⟩
    · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_scale (h1.trans hL)
      refine ih r (by omega) ?_ (hstep L r hL hr1 hr2 hr3 hr4 h)
      have h3 : ((R₁ : ℝ) ^ 2) ≤ L := by exact_mod_cast (not_le.1 h2).le
      have h4 : (1 : ℝ) ≤ R₁ := by exact_mod_cast (by omega : 1 ≤ R₁)
      have h5 : (R₁ : ℝ) ≤ (L : ℝ) ^ (9 / 10 : ℝ) := by
        calc (R₁ : ℝ) ≤ (R₁ : ℝ) ^ (2 * (9 / 10) : ℝ) := by
              conv_lhs => rw [← Real.rpow_one (R₁ : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
          _ = ((R₁ : ℝ) ^ 2) ^ (9 / 10 : ℝ) := by
              rw [Real.rpow_mul (by linarith), Real.rpow_two]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      exact_mod_cast h5.trans hr1

/-- The number of cells with the scale `r` against the scale `R` of the exponential moments. -/
theorem scale_volume {k : ℕ} (hk : 2 ≤ k) {R r : ℕ} (hR : 1 ≤ R)
    (h : (R : ℝ) ^ (9 / 10 : ℝ) ≤ r) : (R : ℝ) ^ (5 / 2 : ℝ) ≤ (r : ℝ) ^ (k + 1) := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  calc (R : ℝ) ^ (5 / 2 : ℝ) ≤ (R : ℝ) ^ (9 / 10 * (3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = ((R : ℝ) ^ (9 / 10 : ℝ)) ^ 3 := Real.rpow_mul_natCast (by linarith) _ _
    _ ≤ (r : ℝ) ^ 3 := by gcongr
    _ ≤ (r : ℝ) ^ (k + 1) := pow_le_pow_right₀ (h2.trans h) (by omega)

end HeisenbergDyson.Refine
