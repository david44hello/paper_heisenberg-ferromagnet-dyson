-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DirMass

@[expose] public section

/-!
# The point part after some more blocks
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The number of slots in a ball. -/
theorem slots_card (d : ℕ) (B : Type) [Fintype B] : ∃ K : ℝ, 0 < K ∧ ∀ (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (r : ℝ), 1 ≤ r → ((inRegion B Λ x₀ r).card : ℝ) ≤ K * r ^ d := by
  obtain ⟨K, hK, h⟩ := ball_card d
  refine ⟨(Fintype.card B + 1) * K, by positivity, fun Λ x₀ r hr => ?_⟩
  have h1 := sum_inRegion (B := B) (Λ := Λ) x₀ r (fun _ => 1) fun _ => zero_le_one
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := h (Λ.filter fun v => ‖v - x₀‖ ≤ r) x₀ r hr fun v hv => (Finset.mem_filter.1 hv).2
  have h3 : 0 ≤ K * r ^ d := by positivity
  calc _ ≤ (Fintype.card B : ℝ) * (K * r ^ d) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ ≤ _ := by nlinarith

/-- The sum of a function with values in `[0, 1]` and support in a ball. -/
lemma sum_le_slots {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} (f : Slots (B := B) Λ → ℝ)
    (x₀ : Fin d → ℤ) (r : ℝ) (h1 : ∀ x, f x ≤ 1) (hs : ∀ x, f x ≠ 0 → ‖st x - x₀‖ ≤ r) :
    ∑ x, f x ≤ (inRegion B Λ x₀ r).card := by
  rw [← Finset.sum_subset (Finset.subset_univ (inRegion B Λ x₀ r)) fun x _ hx => by
    by_contra h0
    exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs x h0⟩)]
  exact (Finset.sum_le_sum fun x _ => h1 x).trans (by simp)

namespace Dir
variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type}
  [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ}
  {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ} {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ}
  {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
  (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ)
include h

lemma d_ge : (3 : ℝ) ≤ d := by exact_mod_cast C.hd

lemma m_le : (u.m : ℝ) ≤ β := by
  rw [← h.length]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h.T_ge_one

lemma cutR_pow_le : cutR d β ^ d ≤ β ^ (2 * (d : ℝ)) := by
  have h1 : cutR d β ≤ β ^ (2 : ℝ) := by
    unfold cutR
    refine Real.rpow_le_rpow_of_exponent_le h.scale.β_ge ?_
    have h2 : deltaExp d ≤ 1 := by
      unfold deltaExp
      rw [div_le_one (by have := h.d_ge; positivity)]
      linarith [h.d_ge]
    linarith
  calc _ ≤ (β ^ (2 : ℝ)) ^ d := pow_le_pow_left₀ h.cutR_pos.le h1 d
    _ = _ := by rw [← Real.rpow_mul_natCast h.β_pos.le]

lemma lk_nonneg : 0 ≤ u.lk d := leak_nonneg _ _ _ _ _

/-- What leaves the region is negligible. -/
lemma tail_le {K : ℝ} (hK : 0 ≤ K) :
    2 * ((u.m + 1) * u.lk d * (K * (2 * cutR d β) ^ d)) ≤ 4 * K * 2 ^ d * β ^ (-(d : ℝ)) := by
  have hβ := h.β_pos; have hβ1 := h.scale.β_ge; have hR := h.cutR_pos; have hd := h.d_ge
  have h1 : (u.m : ℝ) + 1 ≤ 2 * β := by linarith [h.m_le]
  calc _ ≤ 2 * (2 * β * β ^ (-(10 * (d : ℝ))) * (K * (2 ^ d * β ^ (2 * (d : ℝ))))) := by
        rw [mul_pow]
        have := h.scale.lk; have := h.cutR_pow_le; have := h.lk_nonneg
        gcongr
    _ = 4 * K * 2 ^ d * (β ^ (1 : ℝ) * β ^ (-(10 * (d : ℝ))) * β ^ (2 * (d : ℝ))) := by
        rw [Real.rpow_one]; ring
    _ ≤ _ := by
        rw [← Real.rpow_add hβ, ← Real.rpow_add hβ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith))
          (by positivity)

end Dir

/-- **The point part of the first `k` blocks, `k'` blocks later.** -/
theorem dir_decay (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ)
    (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ → c' ≤ β →
      ∀ ω, μ ω ≠ 0 → ∀ k k' : ℕ, 1 ≤ k' → k + k' ≤ u.m →
        sqn ((E ω).T (k * u.n * u.Q) (k' * u.n * u.Q) *ᵥ
          (E ω).dev (ψ ω) (0 * u.n * u.Q) (k * (u.n * u.Q))) ≤
          c' * ((k' * T) ^ (-(d : ℝ) / 2) * (∑ i ∈ Finset.range k,
            (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T)) ^ 2 +
              β ^ (-(2 * (d : ℝ)))) := by
  obtain ⟨L, hL, hdec⟩ := side_decay C.hd (Fintype.card B) hKC
  obtain ⟨Kv, hKv, hv⟩ := slots_card d B
  set c₁ := max c 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c₂ := 2 * L * (1 + c₁ ^ ((d : ℝ) / 2)) with hc₂
  set c₃ := 2 * (4 * Kv * 2 ^ d) ^ 2 with hc₃
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  refine ⟨4 + L + c₂ + c₃, by linarith, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h hlarge ω hω k k' hk' hkk
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos; have hβ1 := h.scale.β_ge
  have hd := h.d_ge
  have hs := h.fam.side ω hω
  have hp := h.point ω hω
  have h4 : 4 ≤ β := by linarith
  have hm0 : 0 < u.m := by omega
  have hprof := hp 0 hm0
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk'
  have hk'T : 0 < k' * T := mul_pos hk'0 hT
  have hk'β : k' * T ≤ β := h.time_le (by omega)
  set M₁ := ∑ i ∈ Finset.range k,
    (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T) with hM₁
  have hl1 : ∑ x, |(E ω).dev (ψ ω) (0 * u.n * u.Q) (k * (u.n * u.Q)) x| ≤ M₁ := by
    have h1 := hs.l1_blocks (g := fun i => slopeP c u.ρ x₀ (i * T)) (j := 0) (k := k) (by omega)
      (φ := ψ ω) (r₁ := c * tiny d β T) (rs := c * tiny₂ d β T) fun i hi => hp (0 + i) (by omega)
    simpa only [zero_add] using h1
  have hvol : ∀ l, ∑ x, ψ ω l x ≤ Kv * (2 * cutR d β) ^ d := fun l =>
    (sum_le_slots (ψ ω l) x₀ (2 * cutR d β) (fun x => (hprof.unit l x).2) fun x hx =>
      (hprof.supp l x hx).trans h.Rs_le).trans
        (hv Λ x₀ _ (by linarith [h.cutR_ge]))
  have hθ1 : 2 * ((u.m + 1) * u.lk d) ≤ β ^ (-(d : ℝ) / 2) := by
    have h1 : (u.m : ℝ) + 1 ≤ 2 * β := by linarith [h.m_le]
    calc _ ≤ 2 * (2 * β * β ^ (-(10 * (d : ℝ)))) := by
          have := h.scale.lk; have := h.lk_nonneg
          gcongr
      _ ≤ β * (β * β ^ (-(10 * (d : ℝ)))) := by
          have : 0 ≤ β * β ^ (-(10 * (d : ℝ))) := by positivity
          nlinarith
      _ = β ^ (1 + (1 + -(10 * (d : ℝ)))) := by
          rw [Real.rpow_add hβ, Real.rpow_add hβ, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hθ2 : L * u.ε ≤ (β ^ (-(d : ℝ) / 2)) ^ (2 / (d : ℝ)) := by
    have h1 : u.ε ≤ β ^ (-(2 : ℝ)) := by
      refine le_trans ?_ (h.fine.trans (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)))
      exact le_mul_of_one_le_right hs.ε_nonneg (by linarith [(Nat.cast_nonneg _ :
        (0 : ℝ) ≤ Fintype.card (Slots (B := B) Λ))])
    rw [← Real.rpow_mul hβ.le, show -(d : ℝ) / 2 * (2 / d) = -1 by field_simp]
    calc L * u.ε ≤ β * β ^ (-(2 : ℝ)) := mul_le_mul (by linarith) h1 hs.ε_nonneg hβ.le
      _ = β ^ (1 + -(2 : ℝ)) := by rw [Real.rpow_add hβ, Real.rpow_one]
      _ = _ := by norm_num
  have key := hdec C B Λ (E ω) x₀ a b w u (G ω) hs h.KC_eq le_rfl (ψ ω) (Kv * (2 * cutR d β) ^ d)
    (u.Rs + (u.m + 2) * (C.range * u.M)) (β ^ (-(d : ℝ) / 2)) M₁ 0 k k'
    (fun l x => (hprof.unit l x).1) hprof.supp hvol (hs.vanish hprof.supp) (by omega) hk' le_rfl
    (by linarith [h.margin]) hθ1 hθ2 (by positivity) hl1
  rw [zero_add] at key
  refine key.trans ?_
  have h5 : (u.δ * (k' * (u.n / 2))) ^ (-((d : ℝ) / 2)) ≤
      c₁ ^ ((d : ℝ) / 2) * (k' * T) ^ (-(d : ℝ) / 2) := by
    have h6 : c₁⁻¹ * (k' * T) ≤ u.δ * (k' * (u.n / 2)) := by
      have h7 : c₁⁻¹ * T ≤ u.δ * (u.n / 2) := by
        refine le_trans ?_ h.scale.round
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (le_max_left _ _)) hT.le
      calc _ = k' * (c₁⁻¹ * T) := by ring
        _ ≤ k' * (u.δ * (u.n / 2)) := mul_le_mul_of_nonneg_left h7 hk'0.le
        _ = _ := by ring
    calc _ ≤ (c₁⁻¹ * (k' * T)) ^ (-((d : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h6 (by linarith)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) hk'T.le, Real.inv_rpow hc₁0.le, Real.rpow_neg hc₁0.le,
            inv_inv, neg_div]
  have h8 : β ^ (-(d : ℝ) / 2) ≤ (k' * T) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hk'T hk'β (by linarith)
  have h9 : (2 * ((u.m + 1) * u.lk d * (Kv * (2 * cutR d β) ^ d))) ^ 2 ≤
      (4 * Kv * 2 ^ d) ^ 2 * β ^ (-(2 * (d : ℝ))) := by
    have := h.lk_nonneg; have := h.cutR_pos
    calc _ ≤ (4 * Kv * 2 ^ d * β ^ (-(d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (h.tail_le hKv.le) 2
      _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast hβ.le]; congr 2; push_cast; ring
  have h10 : 0 ≤ (k' * T) ^ (-(d : ℝ) / 2) * M₁ ^ 2 := by positivity
  have h11 : 0 ≤ β ^ (-(2 * (d : ℝ))) := by positivity
  calc _ ≤ 2 * (L * M₁ ^ 2 * ((k' * T) ^ (-(d : ℝ) / 2) +
        c₁ ^ ((d : ℝ) / 2) * (k' * T) ^ (-(d : ℝ) / 2))) +
          2 * ((4 * Kv * 2 ^ d) ^ 2 * β ^ (-(2 * (d : ℝ)))) := by gcongr
    _ = c₂ * ((k' * T) ^ (-(d : ℝ) / 2) * M₁ ^ 2) + c₃ * β ^ (-(2 * (d : ℝ))) := by
        rw [hc₂, hc₃]; ring
    _ ≤ _ := by nlinarith [mul_nonneg hL.le h10, mul_nonneg hL.le h11, mul_nonneg hc₂0 h11,
        mul_nonneg hc₃0 h10]

end HeisenbergDyson
