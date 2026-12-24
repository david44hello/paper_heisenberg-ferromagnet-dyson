-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Dir

@[expose] public section

/-!
# The total mass of the point part, second moment
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The square roots of the sizes of the blocks have a finite sum. -/
theorem sum_quarter (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ,
    ∑ i ∈ Finset.range n, (1 + i * T) ^ (-((d : ℝ) + 2) / 4) ≤ K := by
  have hs : Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  have h0 : ∀ i : ℕ, 0 ≤ ((i + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := fun i => by positivity
  refine ⟨∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg h0) one_pos,
    fun T hT n => ?_⟩
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    ((hs.sum_le_tsum (Finset.range n) fun i _ => h0 i).trans (by linarith))
  have h1 : ((i + 1 : ℕ) : ℝ) ≤ 1 + i * T := by
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h2 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  calc (1 + i * T) ^ (-((d : ℝ) + 2) / 4) ≤ ((i + 1 : ℕ) : ℝ) ^ (-((d : ℝ) + 2) / 4) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2 (by linarith)

/-- **The total mass of the point part**, second moment. -/
theorem dir_mass (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      ∀ k ≤ u.m, ∑ ω, μ ω * (∑ i ∈ Finset.range k,
        (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T)) ^ 2 ≤
          c' * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2)) := by
  obtain ⟨c₁, h1, hb⟩ := budget_point C B c
  obtain ⟨K, hK, hsum⟩ := sum_quarter C.hd
  have hd2 : (0 : ℝ) < 2 ^ (((d : ℝ) + 2) / 2) := by positivity
  refine ⟨max 1 ((2 * c₁ + 2 * (c ^ 2 * 2 ^ (((d : ℝ) + 2) / 2))) * K ^ 2), le_max_left _ _, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h k hk
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos
  set c₂ := 2 * c₁ + 2 * (c ^ 2 * 2 ^ (((d : ℝ) + 2) / 2)) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hX : ∀ (i : ℕ) (ω : Ω), 0 ≤ sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T := fun i ω =>
    add_nonneg (Finset.sum_nonneg fun α _ =>
      tvb_nonneg (fun v => h.slopeP_nonneg (h.time_nonneg i) v) _) (mul_nonneg hc.le h.tiny_nonneg)
  have hsq : ∀ i < k, ∑ ω, μ ω *
      (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T) ^ 2 ≤
        Real.sqrt (c₂ * pointSize d β T (i * T)) ^ 2 := by
    intro i hi
    have hi0 := h.time_nonneg i
    have hiβ := h.time_le (hi.le.trans hk)
    rw [Real.sq_sqrt (mul_nonneg hc₂0 (h.pointSize_nonneg hi0))]
    have h2 := (mean_sums C E x₀ u (slopeP c u.ρ x₀ (i * T)) i μ lam Kc h.fam.weight
      h.fam.lam_nonneg h.fam.η_unit h.fam.R₁_nonneg (fun v => h.slopeP_nonneg hi0 v)
      (h.fam.sparse _) h.fam.near).2.2.1
    have h3 := (hb Λ x₀ u lam Kc β T c (c * tiny d β T) 0 (i * T) h.scale hc.le le_rfl hi0 hiβ
      (mul_nonneg hc.le h.tiny_nonneg) le_rfl le_rfl (mul_nonneg hc.le h.tiny₂_nonneg)).2.2.2.2
    have h4 := h.tiny_sq_le hi0 hiβ
    calc _ ≤ ∑ ω, (2 * (μ ω * sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i ^ 2) +
          μ ω * (2 * (c * tiny d β T) ^ 2)) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have := h.fam.weight ω
          have h5 := add_sq_le (a := sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i)
            (b := c * tiny d β T)
          calc _ ≤ μ ω * (2 * (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i ^ 2 +
              (c * tiny d β T) ^ 2)) := mul_le_mul_of_nonneg_left h5 this
            _ = _ := by ring
      _ = 2 * ∑ ω, μ ω * sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i ^ 2 +
          ∑ ω, μ ω * (2 * (c * tiny d β T) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (c₁ * pointSize d β T (i * T)) + 2 * (c * tiny d β T) ^ 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num))
            (h.fam.const (by positivity))
      _ ≤ 2 * (c₁ * pointSize d β T (i * T)) +
          2 * (c ^ 2 * (2 ^ (((d : ℝ) + 2) / 2) * pointSize d β T (i * T))) := by
          rw [mul_pow]; gcongr
      _ = _ := by rw [hc₂]; ring
  refine (Moments.second_moment_sum h.fam.weight k
    (fun i ω => sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T) hX
    (fun i => Real.sqrt (c₂ * pointSize d β T (i * T))) (fun i => Real.sqrt_nonneg _) hsq).trans ?_
  have h6 : ∀ i : ℕ, Real.sqrt (c₂ * pointSize d β T (i * T)) =
      Real.sqrt (c₂ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2))) *
        (1 + i * T) ^ (-((d : ℝ) + 2) / 4) := by
    intro i
    have hi0 := h.time_nonneg i
    unfold pointSize
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  simp_rw [h6]
  rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by positivity)]
  have h7 : 0 ≤ ∑ i ∈ Finset.range k, (1 + i * T) ^ (-((d : ℝ) + 2) / 4) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by linarith [h.time_nonneg i]) _
  calc _ ≤ c₂ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2)) * K ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 (hsum T h.T_ge_one k) 2)
          (by positivity)
    _ = c₂ * K ^ 2 * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end HeisenbergDyson
