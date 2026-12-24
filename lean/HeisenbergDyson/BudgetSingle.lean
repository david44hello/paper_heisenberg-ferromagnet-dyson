-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Budget

@[expose] public section

/-!
# The size of the single block terms

The mean of the pairing of the block `j` with the reversed profile, summed over the blocks of a
period. In each block the one or the other profile is late, so its point part is not larger than the
part of the later periods. The largest term carries the factor of the net masses, which beats the
logarithm.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The mean of one block against a function with the values `fv` and the slopes `fs`. -/
def singleMean (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ) (g fv fs : (Fin d → ℤ) → ℝ) : ℝ :=
  (u.η * lam + Kc * lam ^ 2) * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) * fv (st α) +
    lam * (1 + C.range * u.M) * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) * fs (st α) +
      2 * u.lk d * (lam * reg1 C B Λ x₀ u g)

/-- The slope of the whole profile in the block that starts at the time `s`. -/
def slopeT (K β ρ : ℝ) (x₀ : Fin d → ℤ) (s : ℝ) (v : Fin d → ℤ) : ℝ :=
  slopeS K β x₀ v + slopeP K ρ x₀ s v

/-- The size of the whole profile in the block that starts at the time `s`. -/
def valueT (K β ρ : ℝ) (x₀ : Fin d → ℤ) (s : ℝ) (v : Fin d → ℤ) : ℝ :=
  K * Sums.smoothG β (v - x₀) + K * pointValue d ρ s (v - x₀)

private lemma dim_ge_three (C : FiniteRangeCoupling d) : 3 ≤ d :=
  C.hd

private lemma deltaExp_eq (d : ℕ) : deltaExp d = 1 / (100 * (d : ℝ)) :=
  rfl

private lemma deltaExp_pos (hd : 3 ≤ d) : 0 < deltaExp d := by
  rw [deltaExp_eq]
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  positivity

private lemma deltaExp_le (hd : 3 ≤ d) : deltaExp d ≤ 1 / (100 * (d : ℝ)) := by
  rw [deltaExp_eq]

private lemma deltaExp_le_div300 (hd : 3 ≤ d) : deltaExp d ≤ 1 / 300 := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc
    deltaExp d ≤ 1 / (100 * (d : ℝ)) := deltaExp_le hd
    _ ≤ 1 / 300 := one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma rpow_le_of_le_of_nonpos {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Real.log_le_log hx hxy) hp)

private lemma rpow_mul_le {β e₁ e₂ e₃ : ℝ} (hβ : 1 ≤ β) (he : e₁ + e₂ ≤ e₃) :
    β ^ e₁ * β ^ e₂ ≤ β ^ e₃ := by
  have hβ0 : 0 < β := by linarith
  rw [← Real.rpow_add hβ0]
  exact Real.rpow_le_rpow_of_exponent_le hβ he

private lemma one_le_T (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) : 1 ≤ T := by
  calc
    (1 : ℝ) = β ^ (0 : ℝ) := (Real.rpow_zero β).symm
    _ ≤ β ^ deltaExp d := Real.rpow_le_rpow_of_exponent_le hS.β_ge (deltaExp_pos hd).le
    _ ≤ T := hS.T_ge

private lemma smoothG_nonneg {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    0 ≤ Sums.smoothG β y := by
  unfold Sums.smoothG
  have hβ0 : 0 < β := by linarith
  have hbase : 0 ≤ Real.sqrt β + ‖y‖ := by positivity
  exact mul_nonneg (inv_nonneg.mpr hβ0.le) (Real.rpow_nonneg hbase _)

private lemma smoothW_nonneg {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    0 ≤ Sums.smoothW β y := by
  unfold Sums.smoothW
  have hβ0 : 0 < β := by linarith
  have hbase : 0 ≤ Real.sqrt β + ‖y‖ := by positivity
  exact mul_nonneg (inv_nonneg.mpr hβ0.le) (Real.rpow_nonneg hbase _)

private lemma smoothG_le (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    Sums.smoothG β y ≤ β ^ (-(d : ℝ) / 2) := by
  unfold Sums.smoothG
  have hβ0 : 0 < β := by linarith
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) ≤ (Real.sqrt β) ^ (2 - (d : ℝ)) :=
    rpow_le_of_le_of_nonpos hsq (by linarith [norm_nonneg y]) (by linarith)
  calc
    β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))
      ≤ β⁻¹ * (Real.sqrt β) ^ (2 - (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ0.le)
    _ = β ^ (-1 : ℝ) * (β ^ (1 / 2 : ℝ)) ^ (2 - (d : ℝ)) := by
        rw [Real.rpow_neg hβ0.le, Real.rpow_one, Real.sqrt_eq_rpow]
    _ = β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]
        congr 1; ring

private lemma smoothW_le (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    Sums.smoothW β y ≤ β ^ (-((d : ℝ) + 1) / 2) := by
  unfold Sums.smoothW
  have hβ0 : 0 < β := by linarith
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) ≤ (Real.sqrt β) ^ (1 - (d : ℝ)) :=
    rpow_le_of_le_of_nonpos hsq (by linarith [norm_nonneg y]) (by linarith)
  calc
    β⁻¹ * (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ))
      ≤ β⁻¹ * (Real.sqrt β) ^ (1 - (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ0.le)
    _ = β ^ (-1 : ℝ) * (β ^ (1 / 2 : ℝ)) ^ (1 - (d : ℝ)) := by
        rw [Real.rpow_neg hβ0.le, Real.rpow_one, Real.sqrt_eq_rpow]
    _ = β ^ (-((d : ℝ) + 1) / 2) := by
        rw [← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]
        congr 1; ring

private lemma one_add_log_S_le (hd : 3 ≤ d) {β S c : ℝ} (hβ : 1 ≤ β) (hc : 1 ≤ c)
    (hS1 : 1 ≤ S) (hS2 : S ≤ c * cutR d β) :
    1 + Real.log S ≤ (2 + c) * (1 + Real.log β) := by
  have hβ0 : 0 < β := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < cutR d β := Real.rpow_pos_of_pos hβ0 _
  have hε_le : deltaExp d ≤ 1 / 300 := deltaExp_le_div300 hd
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hlogc : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc0
  have hlogS : Real.log S ≤ Real.log c + (3 / 2 + deltaExp d / 4) * Real.log β := by
    calc
      Real.log S ≤ Real.log (c * cutR d β) := Real.log_le_log hS0 hS2
      _ = Real.log c + Real.log (cutR d β) := Real.log_mul hc0.ne' hR0.ne'
      _ = Real.log c + (3 / 2 + deltaExp d / 4) * Real.log β := by
          unfold cutR
          rw [Real.log_rpow hβ0]
  nlinarith

private lemma one_add_log_le_rpow {β α : ℝ} (hβ : 1 ≤ β) (hα : 0 < α) :
    1 + Real.log β ≤ (1 + α⁻¹) * β ^ α := by
  have hβ0 : 0 < β := by linarith
  have hexp : Real.log β * α + 1 ≤ β ^ α := by
    rw [Real.rpow_def_of_pos hβ0]
    exact Real.add_one_le_exp (Real.log β * α)
  have h1 : (1 : ℝ) ≤ β ^ α := by
    calc
      (1 : ℝ) = β ^ (0 : ℝ) := (Real.rpow_zero β).symm
      _ ≤ β ^ α := Real.rpow_le_rpow_of_exponent_le hβ hα.le
  have h2 : Real.log β ≤ α⁻¹ * β ^ α := by
    have hmul : α * Real.log β ≤ β ^ α := by linarith
    calc
      Real.log β = α⁻¹ * (α * Real.log β) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * β ^ α := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
  calc
    1 + Real.log β ≤ β ^ α + α⁻¹ * β ^ α := add_le_add h1 h2
    _ = (1 + α⁻¹) * β ^ α := by ring

private lemma prefactor1_le (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ}
    {Kc : ℕ} {β T c : ℝ} (hS : Scale C u lam Kc β T c) :
    u.η * lam + (Kc : ℝ) * lam ^ 2 ≤
      (c ^ 2 + c ^ 3 * 2 ^ d) * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) := by
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT1 : 1 ≤ T := one_le_T hd hS
  have hT0 : 0 < T := by linarith
  have hβe0 : 0 < β ^ deltaExp d := Real.rpow_pos_of_pos hβ0 _
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hε1 : deltaExp d ≤ 1 / (100 * (d : ℝ)) := deltaExp_le hd
  have hε300 : deltaExp d ≤ 1 / 300 := deltaExp_le_div300 hd
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hTneg : T ^ (-(1 / 4 : ℝ)) ≤ β ^ (-(deltaExp d / 4)) := by
    calc
      T ^ (-(1 / 4 : ℝ)) ≤ (β ^ deltaExp d) ^ (-(1 / 4 : ℝ)) :=
        rpow_le_of_le_of_nonpos hβe0 hS.T_ge (by norm_num)
      _ = β ^ (deltaExp d * -(1 / 4 : ℝ)) := (Real.rpow_mul hβ0.le _ _).symm
      _ = β ^ (-(deltaExp d / 4)) := by congr 1; ring
  have h1 : u.η * lam ≤ c ^ 2 * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) := by
    calc
      u.η * lam ≤ (c * T ^ (-(1 / 4 : ℝ))) * (c * β ^ (-(d : ℝ) / 2)) :=
        mul_le_mul hS.η.2 hS.lam.2 hS.lam.1 (by positivity)
      _ ≤ (c * β ^ (-(deltaExp d / 4))) * (c * β ^ (-(d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTneg hc0) (by positivity)
      _ = c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(deltaExp d / 4))) := by ring
      _ ≤ c ^ 2 * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) :=
        mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (by positivity)
  have hTd : T ^ d ≤ 2 ^ d * β ^ ((d : ℝ) * deltaExp d) := by
    calc
      T ^ d ≤ (2 * β ^ deltaExp d) ^ d := by
        have := hS.T_le
        gcongr
      _ = 2 ^ d * (β ^ deltaExp d) ^ d := mul_pow _ _ _
      _ = 2 ^ d * (β ^ deltaExp d) ^ (d : ℝ) := by rw [Real.rpow_natCast]
      _ = 2 ^ d * β ^ (deltaExp d * (d : ℝ)) := by rw [← Real.rpow_mul hβ0.le]
      _ = 2 ^ d * β ^ ((d : ℝ) * deltaExp d) := by rw [mul_comm (deltaExp d) (d : ℝ)]
  have hlam2 : lam ^ 2 ≤ c ^ 2 * β ^ (-(d : ℝ)) := by
    calc
      lam ^ 2 ≤ (c * β ^ (-(d : ℝ) / 2)) ^ 2 := by
        have := hS.lam.1
        have := hS.lam.2
        gcongr
      _ = c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
      _ ≤ c ^ 2 * β ^ (-(d : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (by positivity)
  have hexp : (d : ℝ) * deltaExp d + -(d : ℝ) ≤ -(d : ℝ) / 2 - deltaExp d / 4 := by
    have hdε : (d : ℝ) * deltaExp d ≤ 1 / 100 := by
      calc
        (d : ℝ) * deltaExp d ≤ (d : ℝ) * (1 / (100 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hε1 (by linarith)
        _ = 1 / 100 := by field_simp [show (d : ℝ) ≠ 0 by linarith]
    linarith
  have h2 : (Kc : ℝ) * lam ^ 2 ≤ c ^ 3 * 2 ^ d * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) := by
    calc
      (Kc : ℝ) * lam ^ 2 ≤ (c * T ^ d) * (c ^ 2 * β ^ (-(d : ℝ))) :=
        mul_le_mul hS.Kc hlam2 (sq_nonneg _) (by positivity)
      _ ≤ (c * (2 ^ d * β ^ ((d : ℝ) * deltaExp d))) * (c ^ 2 * β ^ (-(d : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTd hc0) (by positivity)
      _ = c ^ 3 * 2 ^ d * (β ^ ((d : ℝ) * deltaExp d) * β ^ (-(d : ℝ))) := by ring
      _ ≤ c ^ 3 * 2 ^ d * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) :=
        mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge hexp) (by positivity)
  calc
    u.η * lam + (Kc : ℝ) * lam ^ 2
      ≤ c ^ 2 * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) +
          c ^ 3 * 2 ^ d * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) := add_le_add h1 h2
    _ = (c ^ 2 + c ^ 3 * 2 ^ d) * β ^ (-(d : ℝ) / 2 - deltaExp d / 4) := by ring

private lemma prefactor2_le (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ}
    {Kc : ℕ} {β T c : ℝ} (hS : Scale C u lam Kc β T c) (hM : (C.range : ℝ) * u.M ≤ c * T) :
    lam * (1 + (C.range : ℝ) * u.M) ≤ 4 * c ^ 2 * β ^ (-(d : ℝ) / 2 + deltaExp d) := by
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT1 : 1 ≤ T := one_le_T hd hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have h1M : 1 + (C.range : ℝ) * u.M ≤ 4 * c * β ^ deltaExp d := by
    have h1cT : (1 : ℝ) ≤ c * T := by nlinarith [hS.c_ge, hT1]
    have h2 : 1 + (C.range : ℝ) * u.M ≤ 2 * c * T := by linarith
    calc
      1 + (C.range : ℝ) * u.M ≤ 2 * c * T := h2
      _ ≤ 2 * c * (2 * β ^ deltaExp d) := mul_le_mul_of_nonneg_left hS.T_le (by linarith)
      _ = 4 * c * β ^ deltaExp d := by ring
  calc
    lam * (1 + (C.range : ℝ) * u.M)
      ≤ (c * β ^ (-(d : ℝ) / 2)) * (4 * c * β ^ deltaExp d) :=
        mul_le_mul hS.lam.2 h1M (by positivity) (by positivity)
    _ = 4 * c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ deltaExp d) := by ring
    _ ≤ 4 * c ^ 2 * β ^ (-(d : ℝ) / 2 + deltaExp d) :=
        mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge le_rfl) (by positivity)

private def pTerm (d : ℕ) (ρ s : ℝ) : ℝ :=
  (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide ρ s)⁻¹

private def vTerm (d : ℕ) (ρ s : ℝ) : ℝ :=
  (wide ρ s / Real.sqrt (1 + s)) ^ d

private lemma wide_pos {ρ s : ℝ} (hρ : 1 ≤ ρ) : 0 < wide ρ s := by
  unfold wide
  linarith [le_max_right (Real.sqrt (1 + s)) ρ]

private lemma wide_mono {ρ₁ ρ₂ s : ℝ} (h : ρ₁ ≤ ρ₂) : wide ρ₁ s ≤ wide ρ₂ s :=
  max_le_max_left _ h

private lemma pTerm_mono {ρ₁ ρ₂ s : ℝ} (hρ₁ : 1 ≤ ρ₁) (h : ρ₁ ≤ ρ₂) (hs : 0 ≤ s) :
    pTerm d ρ₁ s ≤ pTerm d ρ₂ s := by
  unfold pTerm
  have hb₁ : 0 < wide ρ₁ s := wide_pos hρ₁
  have hb₂ : 0 < wide ρ₂ s := lt_of_lt_of_le hb₁ (wide_mono h)
  have ha : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  have hrew : ∀ b : ℝ, 0 < b →
      (b / Real.sqrt (1 + s)) ^ (d + 2) * b⁻¹ = b ^ (d + 1) / (Real.sqrt (1 + s)) ^ (d + 2) := by
    intro b hb
    have hp : b ^ (d + 2) = b ^ (d + 1) * b := pow_succ b (d + 1)
    rw [div_pow, hp]
    field_simp [hb.ne', ha.ne']
  rw [hrew _ hb₁, hrew _ hb₂]
  have hpow : (wide ρ₁ s) ^ (d + 1) ≤ (wide ρ₂ s) ^ (d + 1) := by
    have := wide_mono (s := s) h
    gcongr
  exact div_le_div_of_nonneg_right hpow (by positivity)

private lemma vTerm_mono {ρ₁ ρ₂ s : ℝ} (hρ₁ : 1 ≤ ρ₁) (h : ρ₁ ≤ ρ₂) (hs : 0 ≤ s) :
    vTerm d ρ₁ s ≤ vTerm d ρ₂ s := by
  unfold vTerm
  have hb₁ : 0 < wide ρ₁ s := wide_pos hρ₁
  have ha : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  have hdiv : wide ρ₁ s / Real.sqrt (1 + s) ≤ wide ρ₂ s / Real.sqrt (1 + s) :=
    div_le_div_of_nonneg_right (wide_mono h) ha.le
  have h0 : 0 ≤ wide ρ₁ s / Real.sqrt (1 + s) := div_nonneg hb₁.le ha.le
  gcongr

private lemma block_sums_bound (hd : 3 ≤ d) (c : ℝ) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ (C : FiniteRangeCoupling d) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T : ℝ) (m : ℕ), Scale C u lam Kc β T c → (m : ℝ) * T = β →
      ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T) ≤ Kb * β ^ (1 / 2 : ℝ) ∧
      ∑ j ∈ Finset.range m, T * vTerm d u.ρ ((j : ℝ) * T) ≤ Kb * β := by
  obtain ⟨K, hK1, hK⟩ := block_sums hd
  let c₀ := max c 1
  have hc₀1 : 1 ≤ c₀ := le_max_right c 1
  refine ⟨K * (1 + (2 * c₀) ^ (d + 4)), by positivity, ?_⟩
  intro C u lam Kc β T m hS hmT
  have hc₀_eq : c₀ = c := max_eq_left hS.c_ge
  rw [hc₀_eq]
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT1 : 1 ≤ T := one_le_T hd hS
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  let ρ' := max u.ρ T
  have hρ'1 : 1 ≤ ρ' := le_trans hS.ρ.1 (le_max_left _ _)
  have hTρ' : T ≤ ρ' := le_max_right _ _
  have hρ'cT : ρ' ≤ c * T := max_le hS.ρ.2 (by nlinarith [hS.c_ge, hT1])
  have hρ'β : ρ' ≤ 2 * c * β ^ deltaExp d := by
    calc
      ρ' ≤ c * T := hρ'cT
      _ ≤ c * (2 * β ^ deltaExp d) := mul_le_mul_of_nonneg_left hS.T_le hc0
      _ = 2 * c * β ^ deltaExp d := by ring
  have hblk := hK ρ' T m hT1 hTρ'
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow_le : ∀ (k : ℕ) (e : ℝ), (k : ℝ) ≤ 3 * (d : ℝ) → (3 : ℝ) / 100 ≤ e →
      ρ' ^ k ≤ (2 * c) ^ k * β ^ e := by
    intro k e hk he
    have hρ'0 : 0 ≤ ρ' := by linarith
    have hkε : (k : ℝ) * deltaExp d ≤ e := by
      have hε0 : 0 ≤ deltaExp d := (deltaExp_pos hd).le
      have hε1 : deltaExp d ≤ 1 / (100 * (d : ℝ)) := deltaExp_le hd
      calc
        (k : ℝ) * deltaExp d ≤ (3 * (d : ℝ)) * (1 / (100 * (d : ℝ))) :=
          mul_le_mul hk hε1 hε0 (by linarith)
        _ = 3 / 100 := by field_simp [show (d : ℝ) ≠ 0 by linarith]
        _ ≤ e := he
    calc
      ρ' ^ k ≤ (2 * c * β ^ deltaExp d) ^ k := by gcongr
      _ = (2 * c) ^ k * (β ^ deltaExp d) ^ k := mul_pow _ _ _
      _ = (2 * c) ^ k * (β ^ deltaExp d) ^ (k : ℝ) := by rw [Real.rpow_natCast]
      _ = (2 * c) ^ k * β ^ (deltaExp d * (k : ℝ)) := by rw [← Real.rpow_mul hβ0.le]
      _ = (2 * c) ^ k * β ^ ((k : ℝ) * deltaExp d) := by rw [mul_comm (deltaExp d) (k : ℝ)]
      _ ≤ (2 * c) ^ k * β ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS.β_ge hkε) (by positivity)
  constructor
  · have hmono : ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T) ≤
        ∑ j ∈ Finset.range m, T * pTerm d ρ' ((j : ℝ) * T) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (pTerm_mono hS.ρ.1 (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg j) hT0.le)) hT0.le
    have hp4 : ρ' ^ (d + 4) ≤ (2 * c) ^ (d + 4) * β ^ (1 / 2 : ℝ) :=
      hpow_le (d + 4) (1 / 2) (by push_cast; linarith) (by norm_num)
    calc
      ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T)
        ≤ ∑ j ∈ Finset.range m, T * pTerm d ρ' ((j : ℝ) * T) := hmono
      _ ≤ K * (Real.sqrt ((m : ℝ) * T) + ρ' ^ (d + 4)) := hblk.1
      _ = K * (β ^ (1 / 2 : ℝ) + ρ' ^ (d + 4)) := by rw [hmT, Real.sqrt_eq_rpow]
      _ ≤ K * (β ^ (1 / 2 : ℝ) + (2 * c) ^ (d + 4) * β ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hp4) (by linarith)
      _ = K * (1 + (2 * c) ^ (d + 4)) * β ^ (1 / 2 : ℝ) := by ring
  · have hmono : ∑ j ∈ Finset.range m, T * vTerm d u.ρ ((j : ℝ) * T) ≤
        ∑ j ∈ Finset.range m, T * vTerm d ρ' ((j : ℝ) * T) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (vTerm_mono hS.ρ.1 (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg j) hT0.le)) hT0.le
    have hp3 : ρ' ^ (d + 3) ≤ (2 * c) ^ (d + 3) * β := by
      simpa [Real.rpow_one] using hpow_le (d + 3) 1 (by push_cast; linarith) (by norm_num)
    have h2c : (2 * c) ^ (d + 3) ≤ (2 * c) ^ (d + 4) := by
      have hpow0 : 0 ≤ (2 * c) ^ (d + 3) := by positivity
      have hsucc : (2 * c) ^ (d + 4) = (2 * c) ^ (d + 3) * (2 * c) := pow_succ (2 * c) (d + 3)
      nlinarith [hS.c_ge]
    calc
      ∑ j ∈ Finset.range m, T * vTerm d u.ρ ((j : ℝ) * T)
        ≤ ∑ j ∈ Finset.range m, T * vTerm d ρ' ((j : ℝ) * T) := hmono
      _ ≤ K * ((m : ℝ) * T + ρ' ^ (d + 3)) := hblk.2.1
      _ = K * (β + ρ' ^ (d + 3)) := by rw [hmT]
      _ ≤ K * (β + (2 * c) ^ (d + 4) * β) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : (2 * c) ^ (d + 3) * β ≤ (2 * c) ^ (d + 4) * β :=
            mul_le_mul_of_nonneg_right h2c hβ0.le
          linarith
      _ = K * (1 + (2 * c) ^ (d + 4)) * β := by ring

private lemma late_or_late {m j : ℕ} {β T : ℝ} (hm8 : 8 ≤ m) (hj : j < m) (hT : 0 ≤ T)
    (hmT : (m : ℝ) * T = β) :
    β / 8 ≤ (j : ℝ) * T ∨ β / 8 ≤ ((m - 1 - j : ℕ) : ℝ) * T := by
  have hsum : (j : ℝ) + ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have hnat : j + (m - 1 - j) = m - 1 := by omega
    have hm1 : 1 ≤ m := by omega
    have h1 : ((j + (m - 1 - j) : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by rw [hnat]
    rw [Nat.cast_add, Nat.cast_sub hm1, Nat.cast_one] at h1
    exact h1
  have hm8' : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  by_cases h : (m : ℝ) / 8 ≤ (j : ℝ)
  · left
    rw [← hmT]
    have := mul_le_mul_of_nonneg_right h hT
    linarith
  · right
    push_neg at h
    have h' : (m : ℝ) / 8 ≤ ((m - 1 - j : ℕ) : ℝ) := by linarith
    rw [← hmT]
    have := mul_le_mul_of_nonneg_right h' hT
    linarith

private lemma sum_inRegion_shift (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (S : ℝ) (F : (Fin d → ℤ) → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ α ∈ inRegion B Λ x₀ S, F (st α - x₀) ≤
      (Fintype.card B : ℝ) *
        ∑ y ∈ (Λ.filter fun v => ‖v - x₀‖ ≤ S).image (fun v => v - x₀), F y := by
  calc
    ∑ α ∈ inRegion B Λ x₀ S, F (st α - x₀)
      ≤ (Fintype.card B : ℝ) *
          ∑ v ∈ Λ.filter fun v => ‖v - x₀‖ ≤ S, F (v - x₀) :=
        sum_inRegion x₀ S (fun v => F (v - x₀)) (fun v => hF (v - x₀))
    _ = (Fintype.card B : ℝ) *
          ∑ y ∈ (Λ.filter fun v => ‖v - x₀‖ ≤ S).image (fun v => v - x₀), F y := by
        congr 1
        symm
        exact Finset.sum_image (f := F) (g := fun v => v - x₀)
          (fun a _ b _ hab => by simpa using congrArg (· + x₀) hab)

private lemma norm_le_of_mem_shift {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {S : ℝ}
    {y : Fin d → ℤ}
    (hy : y ∈ (Λ.filter fun v => ‖v - x₀‖ ≤ S).image (fun v => v - x₀)) : ‖y‖ ≤ S := by
  rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
  exact (Finset.mem_filter.mp hv).2

private lemma tvb_slopeT_le (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ}
    {Kc : ℕ} {β T c K s : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs : 0 ≤ s) (x₀ v : Fin d → ℤ) :
    0 ≤ tvb C.range u.A (slopeT K β u.ρ x₀ s) v ∧
      tvb C.range u.A (slopeT K β u.ρ x₀ s) v ≤
        c ^ 2 * T * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)) := by
  have hW : 0 ≤ Sums.smoothW β (v - x₀) := smoothW_nonneg hS.β_ge _
  have hP : 0 ≤ pointSlope d u.ρ s (v - x₀) := (pointSlope_le hd hS.ρ.1 hs _).1
  have hWP : 0 ≤ Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀) := add_nonneg hW hP
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hslope_eq : slopeT K β u.ρ x₀ s v =
      K * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)) := by
    unfold slopeT slopeS slopeP
    ring
  have htvb_eq : tvb C.range u.A (slopeT K β u.ρ x₀ s) v =
      ((u.A : ℝ) * (1 + (C.range : ℝ))) *
        (K * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀))) := by
    unfold tvb
    rw [hslope_eq]
  constructor
  · rw [htvb_eq]
    positivity
  · rw [htvb_eq]
    have h1 : (u.A : ℝ) * (1 + (C.range : ℝ)) ≤ c * T := by simpa using hS.steps
    have h2 : (u.A : ℝ) * (1 + (C.range : ℝ)) * K ≤ c ^ 2 * T := by
      calc
        (u.A : ℝ) * (1 + (C.range : ℝ)) * K ≤ (c * T) * c :=
          mul_le_mul h1 hKc hK0 (by positivity)
        _ = c ^ 2 * T := by ring
    calc
      ((u.A : ℝ) * (1 + (C.range : ℝ))) *
          (K * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)))
        = ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) *
            (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)) := by ring
      _ ≤ (c ^ 2 * T) * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)) :=
          mul_le_mul_of_nonneg_right h2 hWP

private lemma valueT_bounds (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ}
    {Kc : ℕ} {β T c K s : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs : 0 ≤ s) (x₀ v : Fin d → ℤ) :
    0 ≤ valueT K β u.ρ x₀ s v ∧
      valueT K β u.ρ x₀ s v ≤
        c * (Sums.smoothG β (v - x₀) + pointValue d u.ρ s (v - x₀)) := by
  have hG : 0 ≤ Sums.smoothG β (v - x₀) := smoothG_nonneg hS.β_ge _
  have hV : 0 ≤ pointValue d u.ρ s (v - x₀) := (pointSlope_le hd hS.ρ.1 hs _).2.2.1
  have hGV : 0 ≤ Sums.smoothG β (v - x₀) + pointValue d u.ρ s (v - x₀) := add_nonneg hG hV
  have heq : valueT K β u.ρ x₀ s v =
      K * (Sums.smoothG β (v - x₀) + pointValue d u.ρ s (v - x₀)) := by
    unfold valueT
    ring
  rw [heq]
  exact ⟨mul_nonneg hK0 hGV, mul_le_mul_of_nonneg_right hKc hGV⟩

private lemma slopeT_bounds (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ}
    {Kc : ℕ} {β T c K s : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs : 0 ≤ s) (x₀ v : Fin d → ℤ) :
    0 ≤ slopeT K β u.ρ x₀ s v ∧
      slopeT K β u.ρ x₀ s v ≤
        c * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)) := by
  have hW : 0 ≤ Sums.smoothW β (v - x₀) := smoothW_nonneg hS.β_ge _
  have hP : 0 ≤ pointSlope d u.ρ s (v - x₀) := (pointSlope_le hd hS.ρ.1 hs _).1
  have hWP : 0 ≤ Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀) := add_nonneg hW hP
  have heq : slopeT K β u.ρ x₀ s v =
      K * (Sums.smoothW β (v - x₀) + pointSlope d u.ρ s (v - x₀)) := by
    unfold slopeT slopeS slopeP
    ring
  rw [heq]
  exact ⟨mul_nonneg hK0 hWP, mul_le_mul_of_nonneg_right hKc hWP⟩

private lemma pointwise_part1 (hd : 3 ≤ d) {β ρ s s' K_late : ℝ} (hβ : 1 ≤ β) (hρ : 1 ≤ ρ)
    (hρβ : ρ ^ 2 ≤ β) (hs0 : 0 ≤ s) (hsβ : s ≤ β) (hs'0 : 0 ≤ s') (hs'β : s' ≤ β)
    (hlate : β / 8 ≤ s ∨ β / 8 ≤ s') (hK_late1 : 1 ≤ K_late)
    (hK_late : ∀ (β ρ s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 1 ≤ ρ → ρ ^ 2 ≤ β → β / 8 ≤ s → s ≤ β →
      pointSlope d ρ s y ≤ K_late * Sums.smoothW β y ∧
        pointValue d ρ s y ≤ K_late * Sums.smoothG β y) (y : Fin d → ℤ) :
    (Sums.smoothW β y + pointSlope d ρ s y) * (Sums.smoothG β y + pointValue d ρ s' y) ≤
      (1 + K_late) * (Sums.smoothW β y * Sums.smoothG β y +
        β ^ (-(d : ℝ) / 2) * pointSlope d ρ s y +
        β ^ (-((d : ℝ) + 1) / 2) * pointValue d ρ s' y) := by
  have hW0 : 0 ≤ Sums.smoothW β y := smoothW_nonneg hβ y
  have hG0 : 0 ≤ Sums.smoothG β y := smoothG_nonneg hβ y
  have hP0 : 0 ≤ pointSlope d ρ s y := (pointSlope_le hd hρ hs0 y).1
  have hV0 : 0 ≤ pointValue d ρ s' y := (pointSlope_le hd hρ hs'0 y).2.2.1
  have hG_le : Sums.smoothG β y ≤ β ^ (-(d : ℝ) / 2) := smoothG_le hd hβ y
  have hW_le : Sums.smoothW β y ≤ β ^ (-((d : ℝ) + 1) / 2) := smoothW_le hd hβ y
  have hPV : pointSlope d ρ s y * pointValue d ρ s' y ≤
      K_late * (pointSlope d ρ s y * Sums.smoothG β y +
        Sums.smoothW β y * pointValue d ρ s' y) := by
    rcases hlate with hl | hl
    · have hPs := (hK_late β ρ s y hβ hρ hρβ hl hsβ).1
      nlinarith [mul_nonneg hP0 hG0]
    · have hVs' := (hK_late β ρ s' y hβ hρ hρβ hl hs'β).2
      nlinarith [mul_nonneg hW0 hV0]
  have hPG : pointSlope d ρ s y * Sums.smoothG β y ≤
      β ^ (-(d : ℝ) / 2) * pointSlope d ρ s y := by nlinarith
  have hWV : Sums.smoothW β y * pointValue d ρ s' y ≤
      β ^ (-((d : ℝ) + 1) / 2) * pointValue d ρ s' y := by nlinarith
  have hWG0 : 0 ≤ Sums.smoothW β y * Sums.smoothG β y := mul_nonneg hW0 hG0
  calc
    (Sums.smoothW β y + pointSlope d ρ s y) * (Sums.smoothG β y + pointValue d ρ s' y)
      = Sums.smoothW β y * Sums.smoothG β y +
          pointSlope d ρ s y * Sums.smoothG β y +
          Sums.smoothW β y * pointValue d ρ s' y +
          pointSlope d ρ s y * pointValue d ρ s' y := by ring
    _ ≤ (1 + K_late) * (Sums.smoothW β y * Sums.smoothG β y +
          pointSlope d ρ s y * Sums.smoothG β y +
          Sums.smoothW β y * pointValue d ρ s' y) := by nlinarith
    _ ≤ (1 + K_late) * (Sums.smoothW β y * Sums.smoothG β y +
          β ^ (-(d : ℝ) / 2) * pointSlope d ρ s y +
          β ^ (-((d : ℝ) + 1) / 2) * pointValue d ρ s' y) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith

private lemma pointwise_part2 (hd : 3 ≤ d) {β ρ s s' K_late : ℝ} (hβ : 1 ≤ β) (hρ : 1 ≤ ρ)
    (hρβ : ρ ^ 2 ≤ β) (hs0 : 0 ≤ s) (hsβ : s ≤ β) (hs'0 : 0 ≤ s') (hs'β : s' ≤ β)
    (hlate : β / 8 ≤ s ∨ β / 8 ≤ s') (hK_late1 : 1 ≤ K_late)
    (hK_late : ∀ (β ρ s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 1 ≤ ρ → ρ ^ 2 ≤ β → β / 8 ≤ s → s ≤ β →
      pointSlope d ρ s y ≤ K_late * Sums.smoothW β y ∧
        pointValue d ρ s y ≤ K_late * Sums.smoothG β y) (y : Fin d → ℤ) :
    (Sums.smoothW β y + pointSlope d ρ s y) * (Sums.smoothW β y + pointSlope d ρ s' y) ≤
      (1 + K_late) * (Sums.smoothW β y ^ 2 +
        β ^ (-((d : ℝ) + 1) / 2) * pointSlope d ρ s y +
        β ^ (-((d : ℝ) + 1) / 2) * pointSlope d ρ s' y) := by
  have hW0 : 0 ≤ Sums.smoothW β y := smoothW_nonneg hβ y
  have hP0 : 0 ≤ pointSlope d ρ s y := (pointSlope_le hd hρ hs0 y).1
  have hP'0 : 0 ≤ pointSlope d ρ s' y := (pointSlope_le hd hρ hs'0 y).1
  have hW_le : Sums.smoothW β y ≤ β ^ (-((d : ℝ) + 1) / 2) := smoothW_le hd hβ y
  have hPP : pointSlope d ρ s y * pointSlope d ρ s' y ≤
      K_late * (pointSlope d ρ s y * Sums.smoothW β y +
        Sums.smoothW β y * pointSlope d ρ s' y) := by
    rcases hlate with hl | hl
    · have hPs := (hK_late β ρ s y hβ hρ hρβ hl hsβ).1
      nlinarith [mul_nonneg hP0 hW0]
    · have hPs' := (hK_late β ρ s' y hβ hρ hρβ hl hs'β).1
      nlinarith [mul_nonneg hW0 hP'0]
  have hPW : pointSlope d ρ s y * Sums.smoothW β y ≤
      β ^ (-((d : ℝ) + 1) / 2) * pointSlope d ρ s y := by nlinarith
  have hWP' : Sums.smoothW β y * pointSlope d ρ s' y ≤
      β ^ (-((d : ℝ) + 1) / 2) * pointSlope d ρ s' y := by nlinarith
  calc
    (Sums.smoothW β y + pointSlope d ρ s y) * (Sums.smoothW β y + pointSlope d ρ s' y)
      = Sums.smoothW β y ^ 2 +
          pointSlope d ρ s y * Sums.smoothW β y +
          Sums.smoothW β y * pointSlope d ρ s' y +
          pointSlope d ρ s y * pointSlope d ρ s' y := by ring
    _ ≤ (1 + K_late) * (Sums.smoothW β y ^ 2 +
          pointSlope d ρ s y * Sums.smoothW β y +
          Sums.smoothW β y * pointSlope d ρ s' y) := by
        nlinarith [sq_nonneg (Sums.smoothW β y)]
    _ ≤ (1 + K_late) * (Sums.smoothW β y ^ 2 +
          β ^ (-((d : ℝ) + 1) / 2) * pointSlope d ρ s y +
          β ^ (-((d : ℝ) + 1) / 2) * pointSlope d ρ s' y) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith

private lemma part1_block (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K K_late K_wg K_pt : ℝ} {m j : ℕ}
    (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c) (hm8 : 8 ≤ m)
    (hmT : (m : ℝ) * T = β) (hρβ : u.ρ ^ 2 ≤ β) (hj : j < m)
    (hK_late1 : 1 ≤ K_late)
    (hK_late : ∀ (β ρ s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 1 ≤ ρ → ρ ^ 2 ≤ β → β / 8 ≤ s → s ≤ β →
      pointSlope d ρ s y ≤ K_late * Sums.smoothW β y ∧
        pointValue d ρ s y ≤ K_late * Sums.smoothG β y)
    (hK_wg0 : 0 < K_wg)
    (hK_wg : ∀ (β : ℝ) (X : Finset (Fin d → ℤ)) (R : ℝ), 1 ≤ β → 1 ≤ R → (∀ y ∈ X, ‖y‖ ≤ R) →
      ∑ y ∈ X, Sums.smoothW β y * Sums.smoothG β y ≤
        K_wg * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log R))
    (hK_pt : ∀ (ρ s : ℝ) (X : Finset (Fin d → ℤ)), 1 ≤ ρ → 0 ≤ s →
      ∑ y ∈ X, pointSlope d ρ s y ≤ K_pt * (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide ρ s)⁻¹ ∧
      ∑ y ∈ X, pointValue d ρ s y ≤ K_pt * (wide ρ s / Real.sqrt (1 + s)) ^ d ∧
      ∑ y ∈ X, pointSlope d ρ s y ^ 2 ≤ K_pt * ρ ^ (d + 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2) ∧
      ∑ y ∈ X, ∑ y' ∈ X, pointSlope d ρ s y * pointSlope d ρ s y' * kern y y' ≤
        K_pt * ρ ^ (d + 4) * (1 + s) ^ (-(d : ℝ) / 2)) :
    ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
          valueT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α) ≤
      (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) *
        (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) * T +
          K_pt * β ^ (-(d : ℝ) / 2) * (T * pTerm d u.ρ ((j : ℝ) * T)) +
          K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * vTerm d u.ρ (((m - 1 - j : ℕ) : ℝ) * T))) := by
  set s := (j : ℝ) * T
  set s' := ((m - 1 - j : ℕ) : ℝ) * T
  set X := (Λ.filter fun v => ‖v - x₀‖ ≤ u.S).image (fun v => v - x₀)
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hT0
  have hs'0 : 0 ≤ s' := mul_nonneg (Nat.cast_nonneg _) hT0
  have hsβ : s ≤ β := by
    rw [← hmT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hT0
  have hs'β : s' ≤ β := by
    rw [← hmT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hT0
  have hlate : β / 8 ≤ s ∨ β / 8 ≤ s' := late_or_late hm8 hj hT0 hmT
  have hα : ∑ α ∈ inRegion B Λ x₀ u.S,
      tvb C.range u.A (slopeT K β u.ρ x₀ s) (st α) * valueT K β u.ρ x₀ s' (st α) ≤
      c ^ 3 * T * ∑ α ∈ inRegion B Λ x₀ u.S,
        (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀)) *
          (Sums.smoothG β (st α - x₀) + pointValue d u.ρ s' (st α - x₀)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have h1 := tvb_slopeT_le hd hS hK0 hKc hs0 x₀ (st α)
    have h2 := valueT_bounds hd hS hK0 hKc hs'0 x₀ (st α)
    calc
      tvb C.range u.A (slopeT K β u.ρ x₀ s) (st α) * valueT K β u.ρ x₀ s' (st α)
        ≤ (c ^ 2 * T * (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀))) *
            (c * (Sums.smoothG β (st α - x₀) + pointValue d u.ρ s' (st α - x₀))) :=
          mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
      _ = c ^ 3 * T * ((Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀)) *
            (Sums.smoothG β (st α - x₀) + pointValue d u.ρ s' (st α - x₀))) := by ring
  have hshift := sum_inRegion_shift B Λ x₀ u.S
    (fun y => (Sums.smoothW β y + pointSlope d u.ρ s y) *
      (Sums.smoothG β y + pointValue d u.ρ s' y))
    (fun y => mul_nonneg (add_nonneg (smoothW_nonneg hS.β_ge y) (pointSlope_le hd hS.ρ.1 hs0 y).1)
      (add_nonneg (smoothG_nonneg hS.β_ge y) (pointSlope_le hd hS.ρ.1 hs'0 y).2.2.1))
  have hX : ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) *
        (Sums.smoothG β y + pointValue d u.ρ s' y) ≤
      (1 + K_late) * (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) +
        K_pt * β ^ (-(d : ℝ) / 2) * pTerm d u.ρ s +
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * vTerm d u.ρ s') := by
    calc
      ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) *
          (Sums.smoothG β y + pointValue d u.ρ s' y)
        ≤ ∑ y ∈ X, (1 + K_late) * (Sums.smoothW β y * Sums.smoothG β y +
            β ^ (-(d : ℝ) / 2) * pointSlope d u.ρ s y +
            β ^ (-((d : ℝ) + 1) / 2) * pointValue d u.ρ s' y) :=
          Finset.sum_le_sum fun y _ =>
            pointwise_part1 hd hS.β_ge hS.ρ.1 hρβ hs0 hsβ hs'0 hs'β hlate hK_late1 hK_late y
      _ = (1 + K_late) * ((∑ y ∈ X, Sums.smoothW β y * Sums.smoothG β y) +
            β ^ (-(d : ℝ) / 2) * (∑ y ∈ X, pointSlope d u.ρ s y) +
            β ^ (-((d : ℝ) + 1) / 2) * (∑ y ∈ X, pointValue d u.ρ s' y)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 + K_late) * (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) +
            β ^ (-(d : ℝ) / 2) * (K_pt * pTerm d u.ρ s) +
            β ^ (-((d : ℝ) + 1) / 2) * (K_pt * vTerm d u.ρ s')) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have h1 : ∑ y ∈ X, Sums.smoothW β y * Sums.smoothG β y ≤
              K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) := by
            have hw := hK_wg β X u.S hS.β_ge hS.S.1 (fun y hy => norm_le_of_mem_shift hy)
            have hl := one_add_log_S_le hd hS.β_ge hS.c_ge hS.S.1 hS.S.2
            calc
              ∑ y ∈ X, Sums.smoothW β y * Sums.smoothG β y
                ≤ K_wg * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log u.S) := hw
              _ ≤ K_wg * β ^ (-((d : ℝ) + 1) / 2) * ((2 + c) * (1 + Real.log β)) :=
                  mul_le_mul_of_nonneg_left hl (by positivity)
              _ = K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) := by ring
          have h2 : ∑ y ∈ X, pointSlope d u.ρ s y ≤ K_pt * pTerm d u.ρ s := by
            simpa [pTerm, mul_assoc] using (hK_pt u.ρ s X hS.ρ.1 hs0).1
          have h3 : ∑ y ∈ X, pointValue d u.ρ s' y ≤ K_pt * vTerm d u.ρ s' :=
            (hK_pt u.ρ s' X hS.ρ.1 hs'0).2.1
          have h2' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hβ0.le (-(d : ℝ) / 2))
          have h3' := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hβ0.le (-((d : ℝ) + 1) / 2))
          linarith
      _ = (1 + K_late) * (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) +
            K_pt * β ^ (-(d : ℝ) / 2) * pTerm d u.ρ s +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * vTerm d u.ρ s') := by ring
  calc
    ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A (slopeT K β u.ρ x₀ s) (st α) * valueT K β u.ρ x₀ s' (st α)
      ≤ c ^ 3 * T * ((Fintype.card B : ℝ) *
          ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) *
            (Sums.smoothG β y + pointValue d u.ρ s' y)) :=
        hα.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
    _ ≤ c ^ 3 * T * ((Fintype.card B : ℝ) *
          ((1 + K_late) * (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) +
            K_pt * β ^ (-(d : ℝ) / 2) * pTerm d u.ρ s +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * vTerm d u.ρ s'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)) (by positivity)
    _ = (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) *
          (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) * T +
            K_pt * β ^ (-(d : ℝ) / 2) * (T * pTerm d u.ρ s) +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * vTerm d u.ρ s')) := by ring

private lemma part2_block (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K K_late K_w2 K_pt : ℝ} {m j : ℕ}
    (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c) (hm8 : 8 ≤ m)
    (hmT : (m : ℝ) * T = β) (hρβ : u.ρ ^ 2 ≤ β) (hj : j < m)
    (hK_late1 : 1 ≤ K_late)
    (hK_late : ∀ (β ρ s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 1 ≤ ρ → ρ ^ 2 ≤ β → β / 8 ≤ s → s ≤ β →
      pointSlope d ρ s y ≤ K_late * Sums.smoothW β y ∧
        pointValue d ρ s y ≤ K_late * Sums.smoothG β y)
    (hK_w2 : ∀ β : ℝ, 1 ≤ β →
      Summable (fun y : Fin d → ℤ => Sums.smoothW β y ^ 2) ∧
        ∑' y : Fin d → ℤ, Sums.smoothW β y ^ 2 ≤ K_w2 * β ^ (-1 - (d : ℝ) / 2))
    (hK_pt : ∀ (ρ s : ℝ) (X : Finset (Fin d → ℤ)), 1 ≤ ρ → 0 ≤ s →
      ∑ y ∈ X, pointSlope d ρ s y ≤ K_pt * (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide ρ s)⁻¹ ∧
      ∑ y ∈ X, pointValue d ρ s y ≤ K_pt * (wide ρ s / Real.sqrt (1 + s)) ^ d ∧
      ∑ y ∈ X, pointSlope d ρ s y ^ 2 ≤ K_pt * ρ ^ (d + 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2) ∧
      ∑ y ∈ X, ∑ y' ∈ X, pointSlope d ρ s y * pointSlope d ρ s y' * kern y y' ≤
        K_pt * ρ ^ (d + 4) * (1 + s) ^ (-(d : ℝ) / 2)) :
    ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
          slopeT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α) ≤
      (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) *
        (K_w2 * β ^ (-1 - (d : ℝ) / 2) * T +
          K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * pTerm d u.ρ ((j : ℝ) * T)) +
          K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * pTerm d u.ρ (((m - 1 - j : ℕ) : ℝ) * T))) := by
  set s := (j : ℝ) * T
  set s' := ((m - 1 - j : ℕ) : ℝ) * T
  set X := (Λ.filter fun v => ‖v - x₀‖ ≤ u.S).image (fun v => v - x₀)
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hT0
  have hs'0 : 0 ≤ s' := mul_nonneg (Nat.cast_nonneg _) hT0
  have hsβ : s ≤ β := by
    rw [← hmT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hT0
  have hs'β : s' ≤ β := by
    rw [← hmT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hT0
  have hlate : β / 8 ≤ s ∨ β / 8 ≤ s' := late_or_late hm8 hj hT0 hmT
  have hα : ∑ α ∈ inRegion B Λ x₀ u.S,
      tvb C.range u.A (slopeT K β u.ρ x₀ s) (st α) * slopeT K β u.ρ x₀ s' (st α) ≤
      c ^ 3 * T * ∑ α ∈ inRegion B Λ x₀ u.S,
        (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀)) *
          (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s' (st α - x₀)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have h1 := tvb_slopeT_le hd hS hK0 hKc hs0 x₀ (st α)
    have h2 := slopeT_bounds hd hS hK0 hKc hs'0 x₀ (st α)
    calc
      tvb C.range u.A (slopeT K β u.ρ x₀ s) (st α) * slopeT K β u.ρ x₀ s' (st α)
        ≤ (c ^ 2 * T * (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀))) *
            (c * (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s' (st α - x₀))) :=
          mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
      _ = c ^ 3 * T * ((Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀)) *
            (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s' (st α - x₀))) := by ring
  have hshift := sum_inRegion_shift B Λ x₀ u.S
    (fun y => (Sums.smoothW β y + pointSlope d u.ρ s y) *
      (Sums.smoothW β y + pointSlope d u.ρ s' y))
    (fun y => mul_nonneg (add_nonneg (smoothW_nonneg hS.β_ge y) (pointSlope_le hd hS.ρ.1 hs0 y).1)
      (add_nonneg (smoothW_nonneg hS.β_ge y) (pointSlope_le hd hS.ρ.1 hs'0 y).1))
  have hX : ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) *
        (Sums.smoothW β y + pointSlope d u.ρ s' y) ≤
      (1 + K_late) * (K_w2 * β ^ (-1 - (d : ℝ) / 2) +
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * pTerm d u.ρ s +
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * pTerm d u.ρ s') := by
    calc
      ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) *
          (Sums.smoothW β y + pointSlope d u.ρ s' y)
        ≤ ∑ y ∈ X, (1 + K_late) * (Sums.smoothW β y ^ 2 +
            β ^ (-((d : ℝ) + 1) / 2) * pointSlope d u.ρ s y +
            β ^ (-((d : ℝ) + 1) / 2) * pointSlope d u.ρ s' y) :=
          Finset.sum_le_sum fun y _ =>
            pointwise_part2 hd hS.β_ge hS.ρ.1 hρβ hs0 hsβ hs'0 hs'β hlate hK_late1 hK_late y
      _ = (1 + K_late) * ((∑ y ∈ X, Sums.smoothW β y ^ 2) +
            β ^ (-((d : ℝ) + 1) / 2) * (∑ y ∈ X, pointSlope d u.ρ s y) +
            β ^ (-((d : ℝ) + 1) / 2) * (∑ y ∈ X, pointSlope d u.ρ s' y)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 + K_late) * (K_w2 * β ^ (-1 - (d : ℝ) / 2) +
            β ^ (-((d : ℝ) + 1) / 2) * (K_pt * pTerm d u.ρ s) +
            β ^ (-((d : ℝ) + 1) / 2) * (K_pt * pTerm d u.ρ s')) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have h1 : ∑ y ∈ X, Sums.smoothW β y ^ 2 ≤ K_w2 * β ^ (-1 - (d : ℝ) / 2) := by
            have ⟨hsumm, htsum⟩ := hK_w2 β hS.β_ge
            exact (hsumm.sum_le_tsum X fun _ _ => sq_nonneg _).trans htsum
          have h2 : ∑ y ∈ X, pointSlope d u.ρ s y ≤ K_pt * pTerm d u.ρ s := by
            simpa [pTerm, mul_assoc] using (hK_pt u.ρ s X hS.ρ.1 hs0).1
          have h3 : ∑ y ∈ X, pointSlope d u.ρ s' y ≤ K_pt * pTerm d u.ρ s' := by
            simpa [pTerm, mul_assoc] using (hK_pt u.ρ s' X hS.ρ.1 hs'0).1
          have h2' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hβ0.le (-((d : ℝ) + 1) / 2))
          have h3' := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hβ0.le (-((d : ℝ) + 1) / 2))
          linarith
      _ = (1 + K_late) * (K_w2 * β ^ (-1 - (d : ℝ) / 2) +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * pTerm d u.ρ s +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * pTerm d u.ρ s') := by ring
  calc
    ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A (slopeT K β u.ρ x₀ s) (st α) * slopeT K β u.ρ x₀ s' (st α)
      ≤ c ^ 3 * T * ((Fintype.card B : ℝ) *
          ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) *
            (Sums.smoothW β y + pointSlope d u.ρ s' y)) :=
        hα.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
    _ ≤ c ^ 3 * T * ((Fintype.card B : ℝ) *
          ((1 + K_late) * (K_w2 * β ^ (-1 - (d : ℝ) / 2) +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * pTerm d u.ρ s +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * pTerm d u.ρ s'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)) (by positivity)
    _ = (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) *
          (K_w2 * β ^ (-1 - (d : ℝ) / 2) * T +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * pTerm d u.ρ s) +
            K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * pTerm d u.ρ s')) := by ring

private lemma part3_block (hd : 3 ≤ d) {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K K_w1 K_pt : ℝ} {j : ℕ}
    (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hK_w1 : ∀ (β : ℝ) (X : Finset (Fin d → ℤ)) (R : ℝ), 1 ≤ β → 1 ≤ R → (∀ y ∈ X, ‖y‖ ≤ R) →
      ∑ y ∈ X, Sums.smoothW β y ≤ K_w1 * β⁻¹ * R)
    (hK_pt : ∀ (ρ s : ℝ) (X : Finset (Fin d → ℤ)), 1 ≤ ρ → 0 ≤ s →
      ∑ y ∈ X, pointSlope d ρ s y ≤ K_pt * (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide ρ s)⁻¹ ∧
      ∑ y ∈ X, pointValue d ρ s y ≤ K_pt * (wide ρ s / Real.sqrt (1 + s)) ^ d ∧
      ∑ y ∈ X, pointSlope d ρ s y ^ 2 ≤ K_pt * ρ ^ (d + 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2) ∧
      ∑ y ∈ X, ∑ y' ∈ X, pointSlope d ρ s y * pointSlope d ρ s y' * kern y y' ≤
        K_pt * ρ ^ (d + 4) * (1 + s) ^ (-(d : ℝ) / 2)) :
    reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T)) ≤
      (Fintype.card B : ℝ) * c ^ 2 *
        (K_w1 * β⁻¹ * u.S * T + K_pt * (T * pTerm d u.ρ ((j : ℝ) * T))) := by
  set s := (j : ℝ) * T
  set X := (Λ.filter fun v => ‖v - x₀‖ ≤ u.S).image (fun v => v - x₀)
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hT0
  have hα : reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ s) ≤
      c ^ 2 * T * ∑ α ∈ inRegion B Λ x₀ u.S,
        (Sums.smoothW β (st α - x₀) + pointSlope d u.ρ s (st α - x₀)) := by
    unfold reg1
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => (tvb_slopeT_le hd hS hK0 hKc hs0 x₀ (st α)).2
  have hshift := sum_inRegion_shift B Λ x₀ u.S
    (fun y => Sums.smoothW β y + pointSlope d u.ρ s y)
    (fun y => add_nonneg (smoothW_nonneg hS.β_ge y) (pointSlope_le hd hS.ρ.1 hs0 y).1)
  have hX : ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y) ≤
      K_w1 * β⁻¹ * u.S + K_pt * pTerm d u.ρ s := by
    rw [Finset.sum_add_distrib]
    have h1 := hK_w1 β X u.S hS.β_ge hS.S.1 (fun y hy => norm_le_of_mem_shift hy)
    have h2 : ∑ y ∈ X, pointSlope d u.ρ s y ≤ K_pt * pTerm d u.ρ s := by
      simpa [pTerm, mul_assoc] using (hK_pt u.ρ s X hS.ρ.1 hs0).1
    linarith
  calc
    reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ s)
      ≤ c ^ 2 * T * ((Fintype.card B : ℝ) *
          ∑ y ∈ X, (Sums.smoothW β y + pointSlope d u.ρ s y)) :=
        hα.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
    _ ≤ c ^ 2 * T * ((Fintype.card B : ℝ) * (K_w1 * β⁻¹ * u.S + K_pt * pTerm d u.ρ s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)) (by positivity)
    _ = (Fintype.card B : ℝ) * c ^ 2 * (K_w1 * β⁻¹ * u.S * T + K_pt * (T * pTerm d u.ρ s)) := by
        ring

private lemma part1_bound (hd : 3 ≤ d) (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (c : ℝ) :
    ∃ C₁ : ℝ, ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T K : ℝ) (m : ℕ), Scale C u lam Kc β T c → 0 ≤ K → K ≤ c →
      8 ≤ m → (m : ℝ) * T = β → u.ρ ^ 2 ≤ β →
        ∑ j ∈ Finset.range m, (u.η * lam + Kc * lam ^ 2) *
          ∑ α ∈ inRegion B Λ x₀ u.S,
            tvb C.range u.A (slopeT K β u.ρ x₀ (j * T)) (st α) *
              valueT K β u.ρ x₀ ((m - 1 - j : ℕ) * T) (st α) ≤
          C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
  obtain ⟨K_late, hK_late1, hK_late⟩ := point_late hd
  obtain ⟨K_wg, hK_wg0, hK_wg⟩ := Sums.smoothW_mul_G hd
  obtain ⟨K_pt, hK_pt1, hK_pt⟩ := point_sums hd
  obtain ⟨K_blk, hK_blk0, hK_blk⟩ := block_sums_bound hd c
  let c₀ := max c 1
  let C_pre := c₀ ^ 2 + c₀ ^ 3 * 2 ^ d
  let C_sum := (Fintype.card B : ℝ) * c₀ ^ 3 * (1 + K_late) *
    (K_wg * (2 + c₀) + 2 * K_pt * K_blk)
  let C_log := 1 + (deltaExp d / 8)⁻¹
  refine ⟨C_pre * C_sum * C_log, ?_⟩
  intro Λ x₀ u lam Kc β T K m hS hK0 hKc hm8 hmT hρβ
  have hc₀_eq : c₀ = c := max_eq_left hS.c_ge
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hlogβ0 : 0 ≤ Real.log β := Real.log_nonneg hS.β_ge
  have h1log : 1 ≤ 1 + Real.log β := by linarith
  have hblk := hK_blk C u lam Kc β T m hS hmT
  have hsum : ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
          valueT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α) ≤
      (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk) *
        β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range m) =>
      part1_block (B := B) (Λ := Λ) (x₀ := x₀) hd hS hK0 hKc hm8 hmT hρβ (Finset.mem_range.mp hj)
        hK_late1 hK_late hK_wg0 hK_wg hK_pt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hT1 : ∑ _j ∈ Finset.range m,
        K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) * T =
        K_wg * (2 + c) * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        (m : ℝ) * (K_wg * (2 + c) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log β) * T)
          = K_wg * (2 + c) * (β ^ (-((d : ℝ) + 1) / 2) * ((m : ℝ) * T)) * (1 + Real.log β) := by
              ring
        _ = K_wg * (2 + c) * (β ^ (-((d : ℝ) + 1) / 2) * β ^ (1 : ℝ)) * (1 + Real.log β) := by
              rw [hmT, Real.rpow_one]
        _ = K_wg * (2 + c) * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) := by
              rw [← Real.rpow_add hβ0,
                show -((d : ℝ) + 1) / 2 + 1 = (1 - (d : ℝ)) / 2 by ring]
    have hT2 : ∑ j ∈ Finset.range m,
        K_pt * β ^ (-(d : ℝ) / 2) * (T * pTerm d u.ρ ((j : ℝ) * T)) ≤
        K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) := by
      rw [← Finset.mul_sum]
      calc
        K_pt * β ^ (-(d : ℝ) / 2) * ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T)
          ≤ K_pt * β ^ (-(d : ℝ) / 2) * (K_blk * β ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ = K_pt * K_blk * (β ^ (-(d : ℝ) / 2) * β ^ (1 / 2 : ℝ)) := by ring
        _ = K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) := by
            rw [← Real.rpow_add hβ0,
              show -(d : ℝ) / 2 + 1 / 2 = (1 - (d : ℝ)) / 2 by ring]
        _ ≤ K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) :=
            le_mul_of_one_le_right (by positivity) h1log
    have hT3 : ∑ j ∈ Finset.range m,
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * vTerm d u.ρ (((m - 1 - j : ℕ) : ℝ) * T)) ≤
        K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) := by
      rw [← Finset.mul_sum,
        Finset.sum_range_reflect (fun k => T * vTerm d u.ρ ((k : ℝ) * T)) m]
      calc
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * ∑ j ∈ Finset.range m, T * vTerm d u.ρ ((j : ℝ) * T)
          ≤ K_pt * β ^ (-((d : ℝ) + 1) / 2) * (K_blk * β) :=
            mul_le_mul_of_nonneg_left hblk.2 (by positivity)
        _ = K_pt * K_blk * (β ^ (-((d : ℝ) + 1) / 2) * β ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) := by
            rw [← Real.rpow_add hβ0,
              show -((d : ℝ) + 1) / 2 + 1 = (1 - (d : ℝ)) / 2 by ring]
        _ ≤ K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) :=
            le_mul_of_one_le_right (by positivity) h1log
    calc
      ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
          tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
            valueT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α)
        ≤ (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) *
            (K_wg * (2 + c) * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) +
              K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) +
              K_pt * K_blk * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith [hT1, hT2, hT3]
      _ = (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk) *
            β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β) := by ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
      tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
        valueT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun α _ =>
      mul_nonneg (tvb_slopeT_le hd hS hK0 hKc (mul_nonneg (Nat.cast_nonneg _) hT0) x₀ (st α)).1
        (valueT_bounds hd hS hK0 hKc (mul_nonneg (Nat.cast_nonneg _) hT0) x₀ (st α)).1
  have hpre := prefactor1_le hd hS
  have hlog : 1 + Real.log β ≤ C_log * β ^ (deltaExp d / 8) :=
    one_add_log_le_rpow hS.β_ge (by linarith [deltaExp_pos hd])
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβpow : β ^ (-(d : ℝ) / 2 - deltaExp d / 4) *
      (β ^ ((1 - (d : ℝ)) / 2) * β ^ (deltaExp d / 8)) ≤
      β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
    rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hS.β_ge (by linarith)
  rw [← Finset.mul_sum]
  dsimp only [C_pre, C_sum]
  rw [hc₀_eq]
  have hcoef0 : 0 ≤ (c ^ 2 + c ^ 3 * 2 ^ d) *
      ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk)) := by
    positivity
  have hClog0 : 0 ≤ C_log := by
    dsimp only [C_log]
    have := deltaExp_pos hd
    positivity
  calc
    (u.η * lam + (Kc : ℝ) * lam ^ 2) *
        ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
          tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
            valueT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α)
      ≤ ((c ^ 2 + c ^ 3 * 2 ^ d) * β ^ (-(d : ℝ) / 2 - deltaExp d / 4)) *
          ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk) *
            β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β)) :=
        mul_le_mul hpre hsum hsum0 (by positivity)
    _ = ((c ^ 2 + c ^ 3 * 2 ^ d) *
          ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk))) *
          (β ^ (-(d : ℝ) / 2 - deltaExp d / 4) * β ^ ((1 - (d : ℝ)) / 2) * (1 + Real.log β)) := by
        ring
    _ ≤ ((c ^ 2 + c ^ 3 * 2 ^ d) *
          ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk))) *
          (β ^ (-(d : ℝ) / 2 - deltaExp d / 4) * β ^ ((1 - (d : ℝ)) / 2) *
            (C_log * β ^ (deltaExp d / 8))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hcoef0
    _ = (c ^ 2 + c ^ 3 * 2 ^ d) *
          ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk)) *
          C_log * (β ^ (-(d : ℝ) / 2 - deltaExp d / 4) *
            (β ^ ((1 - (d : ℝ)) / 2) * β ^ (deltaExp d / 8))) := by ring
    _ ≤ (c ^ 2 + c ^ 3 * 2 ^ d) *
          ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_wg * (2 + c) + 2 * K_pt * K_blk)) *
          C_log * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
        mul_le_mul_of_nonneg_left hβpow (mul_nonneg hcoef0 hClog0)

private lemma part2_bound (hd : 3 ≤ d) (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (c : ℝ) :
    ∃ C₂ : ℝ, ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T K : ℝ) (m : ℕ), Scale C u lam Kc β T c → (C.range : ℝ) * u.M ≤ c * T →
      0 ≤ K → K ≤ c → 8 ≤ m → (m : ℝ) * T = β → u.ρ ^ 2 ≤ β →
        ∑ j ∈ Finset.range m, lam * (1 + C.range * u.M) *
          ∑ α ∈ inRegion B Λ x₀ u.S,
            tvb C.range u.A (slopeT K β u.ρ x₀ (j * T)) (st α) *
              slopeT K β u.ρ x₀ ((m - 1 - j : ℕ) * T) (st α) ≤
          C₂ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
  obtain ⟨K_late, hK_late1, hK_late⟩ := point_late hd
  obtain ⟨K_w2, hK_w20, hK_w2⟩ := Sums.smoothW_sq hd
  obtain ⟨K_pt, hK_pt1, hK_pt⟩ := point_sums hd
  obtain ⟨K_blk, hK_blk0, hK_blk⟩ := block_sums_bound hd c
  let c₀ := max c 1
  let C_sum := (Fintype.card B : ℝ) * c₀ ^ 3 * (1 + K_late) * (K_w2 + 2 * K_pt * K_blk)
  refine ⟨4 * c₀ ^ 2 * C_sum, ?_⟩
  intro Λ x₀ u lam Kc β T K m hS hM hK0 hKc hm8 hmT hρβ
  have hc₀_eq : c₀ = c := max_eq_left hS.c_ge
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hblk := hK_blk C u lam Kc β T m hS hmT
  have hsum : ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
          slopeT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α) ≤
      (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_w2 + 2 * K_pt * K_blk) *
        β ^ (-(d : ℝ) / 2) := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range m) =>
      part2_block (B := B) (Λ := Λ) (x₀ := x₀) hd hS hK0 hKc hm8 hmT hρβ (Finset.mem_range.mp hj)
        hK_late1 hK_late hK_w2 hK_pt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hT1 : ∑ _j ∈ Finset.range m, K_w2 * β ^ (-1 - (d : ℝ) / 2) * T =
        K_w2 * β ^ (-(d : ℝ) / 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        (m : ℝ) * (K_w2 * β ^ (-1 - (d : ℝ) / 2) * T)
          = K_w2 * (β ^ (-1 - (d : ℝ) / 2) * ((m : ℝ) * T)) := by ring
        _ = K_w2 * (β ^ (-1 - (d : ℝ) / 2) * β ^ (1 : ℝ)) := by rw [hmT, Real.rpow_one]
        _ = K_w2 * β ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_add hβ0,
              show -1 - (d : ℝ) / 2 + 1 = -(d : ℝ) / 2 by ring]
    have hT2 : ∑ j ∈ Finset.range m,
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * pTerm d u.ρ ((j : ℝ) * T)) ≤
        K_pt * K_blk * β ^ (-(d : ℝ) / 2) := by
      rw [← Finset.mul_sum]
      calc
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T)
          ≤ K_pt * β ^ (-((d : ℝ) + 1) / 2) * (K_blk * β ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ = K_pt * K_blk * (β ^ (-((d : ℝ) + 1) / 2) * β ^ (1 / 2 : ℝ)) := by ring
        _ = K_pt * K_blk * β ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_add hβ0,
              show -((d : ℝ) + 1) / 2 + 1 / 2 = -(d : ℝ) / 2 by ring]
    have hT3 : ∑ j ∈ Finset.range m,
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * (T * pTerm d u.ρ (((m - 1 - j : ℕ) : ℝ) * T)) ≤
        K_pt * K_blk * β ^ (-(d : ℝ) / 2) := by
      rw [← Finset.mul_sum,
        Finset.sum_range_reflect (fun k => T * pTerm d u.ρ ((k : ℝ) * T)) m]
      calc
        K_pt * β ^ (-((d : ℝ) + 1) / 2) * ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T)
          ≤ K_pt * β ^ (-((d : ℝ) + 1) / 2) * (K_blk * β ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ = K_pt * K_blk * (β ^ (-((d : ℝ) + 1) / 2) * β ^ (1 / 2 : ℝ)) := by ring
        _ = K_pt * K_blk * β ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_add hβ0,
              show -((d : ℝ) + 1) / 2 + 1 / 2 = -(d : ℝ) / 2 by ring]
    calc
      ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
          tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
            slopeT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α)
        ≤ (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) *
            (K_w2 * β ^ (-(d : ℝ) / 2) + K_pt * K_blk * β ^ (-(d : ℝ) / 2) +
              K_pt * K_blk * β ^ (-(d : ℝ) / 2)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith [hT1, hT2, hT3]
      _ = (Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_w2 + 2 * K_pt * K_blk) *
            β ^ (-(d : ℝ) / 2) := by ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
      tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
        slopeT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun α _ =>
      mul_nonneg (tvb_slopeT_le hd hS hK0 hKc (mul_nonneg (Nat.cast_nonneg _) hT0) x₀ (st α)).1
        (slopeT_bounds hd hS hK0 hKc (mul_nonneg (Nat.cast_nonneg _) hT0) x₀ (st α)).1
  have hpre : lam * (1 + C.range * u.M) ≤ 4 * c ^ 2 * β ^ (-(d : ℝ) / 2 + deltaExp d) := by
    simpa [Nat.cast_mul] using prefactor2_le hd hS hM
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε300 : deltaExp d ≤ 1 / 300 := deltaExp_le_div300 hd
  rw [← Finset.mul_sum]
  dsimp only [C_sum]
  rw [hc₀_eq]
  calc
    lam * (1 + C.range * u.M) *
        ∑ j ∈ Finset.range m, ∑ α ∈ inRegion B Λ x₀ u.S,
          tvb C.range u.A (slopeT K β u.ρ x₀ ((j : ℝ) * T)) (st α) *
            slopeT K β u.ρ x₀ (((m - 1 - j : ℕ) : ℝ) * T) (st α)
      ≤ (4 * c ^ 2 * β ^ (-(d : ℝ) / 2 + deltaExp d)) *
          ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_w2 + 2 * K_pt * K_blk) *
            β ^ (-(d : ℝ) / 2)) :=
        mul_le_mul hpre hsum hsum0 (by positivity)
    _ = 4 * c ^ 2 * ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_w2 + 2 * K_pt * K_blk)) *
          (β ^ (-(d : ℝ) / 2 + deltaExp d) * β ^ (-(d : ℝ) / 2)) := by ring
    _ ≤ 4 * c ^ 2 * ((Fintype.card B : ℝ) * c ^ 3 * (1 + K_late) * (K_w2 + 2 * K_pt * K_blk)) *
          β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
        mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (by positivity)

private lemma part3_bound (hd : 3 ≤ d) (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (c : ℝ) :
    ∃ C₃ : ℝ, ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T K : ℝ) (m : ℕ), Scale C u lam Kc β T c → 0 ≤ K → K ≤ c → (m : ℝ) * T = β →
        ∑ j ∈ Finset.range m,
          2 * u.lk d * (lam * reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ (j * T))) ≤
          C₃ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
  obtain ⟨K_w1, hK_w10, hK_w1⟩ := Sums.smoothW_sum hd
  obtain ⟨K_pt, hK_pt1, hK_pt⟩ := point_sums hd
  obtain ⟨K_blk, hK_blk0, hK_blk⟩ := block_sums_bound hd c
  let c₀ := max c 1
  let C_sum := (Fintype.card B : ℝ) * c₀ ^ 2 * (K_w1 * c₀ + K_pt * K_blk)
  refine ⟨2 * c₀ * C_sum, ?_⟩
  intro Λ x₀ u lam Kc β T K m hS hK0 hKc hmT
  have hc₀_eq : c₀ = c := max_eq_left hS.c_ge
  have hβ0 : 0 < β := by linarith [hS.β_ge]
  have hT0 : 0 ≤ T := by linarith [one_le_T hd hS]
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hblk := hK_blk C u lam Kc β T m hS hmT
  have hrew :
      (∑ j ∈ Finset.range m,
          2 * u.lk d * (lam * reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T)))) =
        (2 * u.lk d * lam) *
          ∑ j ∈ Finset.range m, reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ j ∈ Finset.range m, reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T)) ≤
      (Fintype.card B : ℝ) * c ^ 2 * (K_w1 * c + K_pt * K_blk) *
        β ^ (3 / 2 + deltaExp d / 4) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) =>
      part3_block (B := B) (Λ := Λ) (x₀ := x₀) (j := j) hd hS hK0 hKc hK_w1 hK_pt
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have hT1 : ∑ _j ∈ Finset.range m, K_w1 * β⁻¹ * u.S * T ≤
        K_w1 * c * β ^ (3 / 2 + deltaExp d / 4) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        (m : ℝ) * (K_w1 * β⁻¹ * u.S * T)
          = K_w1 * (β⁻¹ * ((m : ℝ) * T)) * u.S := by ring
        _ = K_w1 * (β⁻¹ * β) * u.S := by rw [hmT]
        _ = K_w1 * u.S := by rw [inv_mul_cancel₀ hβ0.ne', mul_one]
        _ ≤ K_w1 * (c * cutR d β) := mul_le_mul_of_nonneg_left hS.S.2 hK_w10.le
        _ = K_w1 * c * β ^ (3 / 2 + deltaExp d / 4) := by unfold cutR; ring
    have hT2 : ∑ j ∈ Finset.range m, K_pt * (T * pTerm d u.ρ ((j : ℝ) * T)) ≤
        K_pt * K_blk * β ^ (3 / 2 + deltaExp d / 4) := by
      rw [← Finset.mul_sum]
      calc
        K_pt * ∑ j ∈ Finset.range m, T * pTerm d u.ρ ((j : ℝ) * T)
          ≤ K_pt * (K_blk * β ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hblk.1 (by linarith)
        _ ≤ K_pt * (K_blk * β ^ (3 / 2 + deltaExp d / 4)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            apply mul_le_mul_of_nonneg_left _ hK_blk0
            exact Real.rpow_le_rpow_of_exponent_le hS.β_ge (by linarith [deltaExp_pos hd])
        _ = K_pt * K_blk * β ^ (3 / 2 + deltaExp d / 4) := by ring
    calc
      ∑ j ∈ Finset.range m, reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T))
        ≤ (Fintype.card B : ℝ) * c ^ 2 *
            (K_w1 * c * β ^ (3 / 2 + deltaExp d / 4) +
              K_pt * K_blk * β ^ (3 / 2 + deltaExp d / 4)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith [hT1, hT2]
      _ = (Fintype.card B : ℝ) * c ^ 2 * (K_w1 * c + K_pt * K_blk) *
            β ^ (3 / 2 + deltaExp d / 4) := by ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range m, reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T)) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun α _ =>
      (tvb_slopeT_le hd hS hK0 hKc (mul_nonneg (Nat.cast_nonneg _) hT0) x₀ (st α)).1
  have hpre : 2 * u.lk d * lam ≤ 2 * c * β ^ (-(10 * (d : ℝ)) - (d : ℝ) / 2) := by
    calc
      2 * u.lk d * lam
        ≤ 2 * β ^ (-(10 * (d : ℝ))) * (c * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS.lk (by norm_num)) hS.lam.2 hS.lam.1
            (by positivity)
      _ = 2 * c * (β ^ (-(10 * (d : ℝ))) * β ^ (-(d : ℝ) / 2)) := by ring
      _ ≤ 2 * c * β ^ (-(10 * (d : ℝ)) - (d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (by positivity)
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε300 : deltaExp d ≤ 1 / 300 := deltaExp_le_div300 hd
  rw [hrew]
  dsimp only [C_sum]
  rw [hc₀_eq]
  calc
    (2 * u.lk d * lam) *
        ∑ j ∈ Finset.range m, reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ ((j : ℝ) * T))
      ≤ (2 * c * β ^ (-(10 * (d : ℝ)) - (d : ℝ) / 2)) *
          ((Fintype.card B : ℝ) * c ^ 2 * (K_w1 * c + K_pt * K_blk) *
            β ^ (3 / 2 + deltaExp d / 4)) :=
        mul_le_mul hpre hsum hsum0 (by positivity)
    _ = 2 * c * ((Fintype.card B : ℝ) * c ^ 2 * (K_w1 * c + K_pt * K_blk)) *
          (β ^ (-(10 * (d : ℝ)) - (d : ℝ) / 2) * β ^ (3 / 2 + deltaExp d / 4)) := by ring
    _ ≤ 2 * c * ((Fintype.card B : ℝ) * c ^ 2 * (K_w1 * c + K_pt * K_blk)) *
          β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
        mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (by positivity)

/-- **All single blocks together.** -/
theorem budget_single (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (c : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T K : ℝ) (m : ℕ), Scale C u lam Kc β T c → (C.range : ℝ) * u.M ≤ c * T → 0 ≤ K → K ≤ c →
      8 ≤ m → m * T = β → u.ρ ^ 2 ≤ β →
        ∑ j ∈ Finset.range m, singleMean C B Λ x₀ u lam Kc (slopeT K β u.ρ x₀ (j * T))
          (valueT K β u.ρ x₀ ((m - 1 - j : ℕ) * T)) (slopeT K β u.ρ x₀ ((m - 1 - j : ℕ) * T)) ≤
            c' * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
  have hd : 3 ≤ d := dim_ge_three C
  obtain ⟨C₁, hC₁⟩ := part1_bound hd C B c
  obtain ⟨C₂, hC₂⟩ := part2_bound hd C B c
  obtain ⟨C₃, hC₃⟩ := part3_bound hd C B c
  refine ⟨max 1 (C₁ + C₂ + C₃), le_max_left _ _, ?_⟩
  intro Λ x₀ u lam Kc β T K m hS hM hK0 hKc hm8 hmT hρβ
  have h1 := hC₁ Λ x₀ u lam Kc β T K m hS hK0 hKc hm8 hmT hρβ
  have h2 := hC₂ Λ x₀ u lam Kc β T K m hS hM hK0 hKc hm8 hmT hρβ
  have h3 := hC₃ Λ x₀ u lam Kc β T K m hS hK0 hKc hmT
  have hsplit :
      ∑ j ∈ Finset.range m, singleMean C B Λ x₀ u lam Kc (slopeT K β u.ρ x₀ (j * T))
          (valueT K β u.ρ x₀ ((m - 1 - j : ℕ) * T)) (slopeT K β u.ρ x₀ ((m - 1 - j : ℕ) * T)) =
        (∑ j ∈ Finset.range m, (u.η * lam + Kc * lam ^ 2) *
          ∑ α ∈ inRegion B Λ x₀ u.S,
            tvb C.range u.A (slopeT K β u.ρ x₀ (j * T)) (st α) *
              valueT K β u.ρ x₀ ((m - 1 - j : ℕ) * T) (st α)) +
        (∑ j ∈ Finset.range m, lam * (1 + C.range * u.M) *
          ∑ α ∈ inRegion B Λ x₀ u.S,
            tvb C.range u.A (slopeT K β u.ρ x₀ (j * T)) (st α) *
              slopeT K β u.ρ x₀ ((m - 1 - j : ℕ) * T) (st α)) +
        (∑ j ∈ Finset.range m, 2 * u.lk d *
          (lam * reg1 C B Λ x₀ u (slopeT K β u.ρ x₀ (j * T)))) := by
    simp only [singleMean, Finset.sum_add_distrib]
  rw [hsplit]
  have hβpos : 0 ≤ β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
    Real.rpow_nonneg (by linarith [hS.β_ge]) _
  calc
    _ ≤ C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) +
        C₂ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) +
        C₃ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (C₁ + C₂ + C₃) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by ring
    _ ≤ max 1 (C₁ + C₂ + C₃) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos

end HeisenbergDyson
