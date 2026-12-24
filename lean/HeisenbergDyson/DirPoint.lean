-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DirDecay

@[expose] public section

/-!
# The point part in the square norm
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **The point part, square norm** over the blocks `j, ..., j + k`, `j ≥ 1`. -/
theorem dir_point_late (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      ∀ j k : ℕ, 1 ≤ j → j + k < u.m →
        ∑ ω, μ ω * sqn ((E ω).dev (ψ ω) (j * u.n * u.Q) ((k + 1) * (u.n * u.Q))) ≤
          c' * ((k + 1) * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) *
            (j * T) ^ (-((d : ℝ) + 2) / 2))) := by
  obtain ⟨c₁, h1, hb⟩ := budget_point C B c
  refine ⟨max 1 (8 * c * c₁), le_max_left _ _, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h j k hj hjk
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos; have hT1 := h.T_ge_one
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set P := T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (j * T) ^ (-((d : ℝ) + 2) / 2) with hP
  have hP0 : 0 ≤ P := by positivity
  refine (h.interval_le (χ := ψ) (g := fun i => slopeP c u.ρ x₀ (i * T)) (c₁ := c₁) (P := P)
    (by linarith) hP0 h.point (fun i v => h.slopeP_nonneg (h.time_nonneg i) v)
    (mul_nonneg hc.le h.tiny_nonneg) (mul_nonneg hc.le h.tiny₂_nonneg) hjk fun i hi => ?_).trans ?_
  · have hs := h.time_nonneg (j + i)
    have hsβ := h.time_le (i := j + i) (by omega)
    obtain ⟨b1, b2, b3, -, -⟩ := hb Λ x₀ u lam Kc β T c (c * tiny d β T) (c * tiny₂ d β T)
      ((j + i : ℕ) * T) h.scale hc.le le_rfl hs hsβ (mul_nonneg hc.le h.tiny_nonneg) le_rfl
      (mul_nonneg hc.le h.tiny₂_nonneg) le_rfl
    have h2 : (1 + (j + i : ℕ) * T) ^ (-((d : ℝ) + 2) / 2) ≤ (j * T) ^ (-((d : ℝ) + 2) / 2) := by
      refine Real.rpow_le_rpow_of_nonpos (mul_pos hj0 hT) ?_ (by linarith [h.d_ge])
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hT.le]
    have h3 : c₁ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) *
        (1 + (j + i : ℕ) * T) ^ (-((d : ℝ) + 2) / 2)) ≤ c₁ * P :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by linarith)
    refine ⟨(b1.trans h3).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP0 hT1)
      (by linarith)), b2.trans h3, b3.trans h3⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The point part, square norm** over the blocks `0, ..., 2 k - 1`. -/
theorem dir_point_early (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B]
    (c KC : ℝ) (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ → c' ≤ β →
      ∀ k : ℕ, 1 ≤ k → 2 * k ≤ u.m →
        ∑ ω, μ ω * sqn ((E ω).dev (ψ ω) 0 (2 * k * (u.n * u.Q))) ≤
          c' * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (k * T) ^ (-(d : ℝ) / 2)) := by
  obtain ⟨c₁, h1, hdec⟩ := dir_decay C B c KC hKC
  obtain ⟨c₂, h2, hmass⟩ := dir_mass C B c KC
  obtain ⟨c₃, h3, hlate⟩ := dir_point_late C B c KC
  refine ⟨2 * (c₁ * (c₂ + 1)) + 2 * c₃, by nlinarith, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h hlarge k hk hkm
  have hT := h.T_pos; have hβ := h.β_pos; have hT1 := h.T_ge_one; have hβ1 := h.scale.β_ge
  have hd := h.d_ge
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkT : 0 < k * T := mul_pos hk0 hT
  have hkβ : k * T ≤ β := h.time_le (by omega)
  have hw := h.fam.weight
  set A := T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set M : Ω → ℝ := fun ω => ∑ i ∈ Finset.range k,
    (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T) with hM
  have hsplit : ∀ ω, μ ω ≠ 0 → sqn ((E ω).dev (ψ ω) 0 (2 * k * (u.n * u.Q))) ≤
      2 * (c₁ * ((k * T) ^ (-(d : ℝ) / 2) * M ω ^ 2 + β ^ (-(2 * (d : ℝ))))) +
        2 * sqn ((E ω).dev (ψ ω) (k * u.n * u.Q) ((k - 1 + 1 : ℕ) * (u.n * u.Q))) := by
    intro ω hω
    have h4 := hdec Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h (by nlinarith) ω hω k k hk (by omega)
    have h5 : (E ω).dev (ψ ω) 0 (2 * k * (u.n * u.Q)) =
        (E ω).T (k * u.n * u.Q) (k * u.n * u.Q) *ᵥ (E ω).dev (ψ ω) (0 * u.n * u.Q) (k * (u.n * u.Q)) +
          (E ω).dev (ψ ω) (k * u.n * u.Q) ((k - 1 + 1 : ℕ) * (u.n * u.Q)) := by
      have h6 := (E ω).dev_add (ψ ω) 0 (k * u.n * u.Q) (k * u.n * u.Q)
      rw [zero_add] at h6
      rw [show 2 * k * (u.n * u.Q) = k * u.n * u.Q + k * u.n * u.Q by ring, h6,
        Nat.sub_add_cancel hk, show k * (u.n * u.Q) = k * u.n * u.Q by ring, zero_mul, zero_mul]
    rw [h5]
    exact (sqn_add_le _ _).trans (add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num)) le_rfl)
  have h7 := hmass Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h k (by omega)
  have h8 := hlate Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h k (k - 1) hk (by omega)
  have h9 : β ^ (-(2 * (d : ℝ))) ≤ A * (k * T) ^ (-(d : ℝ) / 2) := by
    have h10 : β ^ (-(d : ℝ) / 2) ≤ (k * T) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hkT hkβ (by linarith)
    calc _ ≤ β ^ (-(d : ℝ) / 2 + -(d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      _ = 1 * β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by rw [Real.rpow_add hβ, one_mul]
      _ ≤ _ := by
          rw [hA]
          gcongr
          exact one_le_pow₀ hT1
  have h11 : ((k - 1 : ℕ) : ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
  have h12 : (k : ℝ) * (A * (k * T) ^ (-((d : ℝ) + 2) / 2)) ≤ A * (k * T) ^ (-(d : ℝ) / 2) := by
    have h13 : (k * T) ^ (-((d : ℝ) + 2) / 2) = (k * T) ^ (-(d : ℝ) / 2) * (k * T)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hkT]; congr 1; ring
    calc _ = A * (k * T) ^ (-(d : ℝ) / 2) * T⁻¹ := by rw [h13]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hT1)
  calc _ ≤ ∑ ω, μ ω * (2 * (c₁ * ((k * T) ^ (-(d : ℝ) / 2) * M ω ^ 2 + β ^ (-(2 * (d : ℝ))))) +
        2 * sqn ((E ω).dev (ψ ω) (k * u.n * u.Q) ((k - 1 + 1 : ℕ) * (u.n * u.Q)))) :=
        h.fam.mono hsplit
    _ = 2 * c₁ * (k * T) ^ (-(d : ℝ) / 2) * ∑ ω, μ ω * M ω ^ 2 +
        ∑ ω, μ ω * (2 * c₁ * β ^ (-(2 * (d : ℝ)))) +
        2 * ∑ ω, μ ω * sqn ((E ω).dev (ψ ω) (k * u.n * u.Q) ((k - 1 + 1 : ℕ) * (u.n * u.Q))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ 2 * c₁ * (k * T) ^ (-(d : ℝ) / 2) * (c₂ * A) + 2 * c₁ * (A * (k * T) ^ (-(d : ℝ) / 2)) +
        2 * (c₃ * (A * (k * T) ^ (-(d : ℝ) / 2))) := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left h7 (by positivity)) ?_) ?_
        · exact (h.fam.const (by positivity)).trans (mul_le_mul_of_nonneg_left h9 (by positivity))
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine h8.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
          rw [h11]
          exact h12
    _ = _ := by ring

end HeisenbergDyson
