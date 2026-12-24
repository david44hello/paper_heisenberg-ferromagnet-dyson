-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DirDecay

@[expose] public section

/-!
# The maximum at late times and the mean total mass
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The defects of a block are smaller than the mean mass of the block. -/
lemma Dir.tiny_le_mass {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    {Ω : Type} [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ}
    {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ}
    {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ} {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
    (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ) {i : ℕ} (hi : i ≤ u.m) :
    tiny d β T ≤ 2 * massSize d β T u.ρ i := by
  have hT := h.T_pos; have hβ := h.β_pos; have hβ1 := h.scale.β_ge; have hρ := h.scale.ρ.1
  have hs := h.time_nonneg i; have hsβ := h.time_le hi
  have hd := h.d_ge
  set W := wide u.ρ (i * T) with hW
  have hsq : 0 < Real.sqrt (1 + i * T) := Real.sqrt_pos.2 (by linarith)
  have hW1 : Real.sqrt (1 + i * T) ≤ W := le_max_left _ _
  have hW0 : 0 < W := hsq.trans_le hW1
  have hW2 : W ≤ 2 * β := by
    refine max_le ?_ ?_
    · refine (Real.sqrt_le_sqrt (show 1 + (i : ℝ) * T ≤ (1 + i * T) ^ 2 by nlinarith)).trans ?_
      rw [Real.sqrt_sq (by linarith)]; linarith
    · have := h.ρ_sq; nlinarith
  have h1 : 1 ≤ (W / Real.sqrt (1 + i * T)) ^ (d + 2) :=
    one_le_pow₀ ((one_le_div hsq).2 hW1)
  have h2 : (2 * β)⁻¹ ≤ W⁻¹ := inv_anti₀ hW0 hW2
  have h3 : β ^ (-(d : ℝ)) ≤ β ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  calc _ ≤ T * (β⁻¹ * β ^ (-(d : ℝ))) := h.tiny_le
    _ ≤ T * (β⁻¹ * β ^ (-(d : ℝ) / 2)) := by gcongr
    _ = 2 * (β ^ (-(d : ℝ) / 2) * (T * (1 * (2 * β)⁻¹))) := by field_simp
    _ ≤ _ := by unfold massSize; gcongr

/-- **The maximum of the deviation** at late times, on every good picture. -/
theorem dir_sup (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      ∀ ω, μ ω ≠ 0 → ∀ j k : ℕ, u.m ≤ 8 * j → j + k ≤ u.m → ∀ x,
        |(E ω).dev (φ ω) (j * u.n * u.Q) (k * (u.n * u.Q)) x| +
          |(E ω).dev (ψ ω) (j * u.n * u.Q) (k * (u.n * u.Q)) x| ≤
            c' * (k * T * β ^ (-((d : ℝ) + 1) / 2)) := by
  obtain ⟨K, hK, hlate⟩ := point_late C.hd
  obtain ⟨Kv, hKv, hv⟩ := slots_card d B
  set c₁ := max c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  set c₂ := 2 * d * (c₁ * (c₁ * K)) + Kv * c₁ ^ d * (c₁ * (c₁ * K)) + c₁ with hc₂
  refine ⟨2 * c₂, ?_, ?_⟩
  · have : 0 ≤ 2 * d * (c₁ * (c₁ * K)) + Kv * c₁ ^ d * (c₁ * (c₁ * K)) := by positivity
    linarith
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h ω hω j k hj hjk x
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos; have hβ1 := h.scale.β_ge
  have hd := h.d_ge; have hT1 := h.T_ge_one
  have hcc : c ≤ c₁ := le_max_left _ _
  have hs := h.fam.side ω hω
  set b₀ := β ^ (-((d : ℝ) + 1) / 2) with hb₀
  have hb₀0 : 0 < b₀ := by positivity
  have hW : ∀ v : Fin d → ℤ, Sums.smoothW β v ≤ b₀ := by
    intro v
    unfold Sums.smoothW
    have h1 : (Real.sqrt β + ‖v‖) ^ (1 - (d : ℝ)) ≤ Real.sqrt β ^ (1 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hβ) (by linarith [norm_nonneg v]) (by linarith)
    calc _ ≤ β⁻¹ * Real.sqrt β ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hβ.le)
      _ = _ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le, ← Real.rpow_neg_one, ← Real.rpow_add hβ, hb₀]
          congr 1; ring
  have hA := h.scale.steps
  have hA0 : (0 : ℝ) ≤ u.A * (1 + C.range) := by positivity
  have htiny : ∀ e : ℝ, (d : ℝ) ≤ e → c * (T * (β⁻¹ * β ^ (-e))) ≤ c₁ * (T * b₀) := by
    intro e he
    have h1 : β⁻¹ * β ^ (-e) ≤ b₀ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hβ]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    gcongr
  have key : ∀ (χ : ℕ → Slots (B := B) Λ → ℝ) (g : ℕ → (Fin d → ℤ) → ℝ) (r₁ rs : ℝ),
      (∀ i < k, ProfileBlock (E ω) st x₀ χ ((j + i) * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g (j + i))
        r₁ rs) → (∀ i < k, ∀ v, 0 ≤ g (j + i) v ∧ g (j + i) v ≤ c₁ * K * b₀) → rs ≤ c₁ * (T * b₀) →
      |(E ω).dev χ (j * u.n * u.Q) (k * (u.n * u.Q)) x| ≤ c₂ * (k * T * b₀) := by
    intro χ g r₁ rs hp hg hrs
    set g₀ := c₁ * T * (c₁ * K * b₀) with hg₀
    have hg₀0 : 0 ≤ g₀ := by positivity
    have htv : ∀ i < k, ∀ v, tvb C.range u.A (g (j + i)) v ≤ g₀ := fun i hi v => by
      unfold tvb
      exact mul_le_mul (hA.trans (mul_le_mul_of_nonneg_right hcc hT.le)) (hg i hi v).2 (hg i hi v).1
        (by positivity)
    refine (hs.sup_blocks hjk hp (fun _ => g₀) htv x).trans ?_
    have h2 : ∀ i ∈ Finset.range k, 2 * d * g₀ + u.lk d * sum1 C (E ω) x₀ u (g (j + i)) (j + i) +
        rs ≤ c₂ * (T * b₀) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h3 : sum1 C (E ω) x₀ u (g (j + i)) (j + i) ≤ Kv * u.S ^ d * g₀ := by
        unfold sum1
        calc _ ≤ ∑ _α ∈ blockRegion (E ω) x₀ u (j + i), g₀ :=
              Finset.sum_le_sum fun α _ => htv i hi' _
          _ = (blockRegion (E ω) x₀ u (j + i)).card * g₀ := by simp
          _ ≤ (inRegion B Λ x₀ u.S).card * g₀ := by
              refine mul_le_mul_of_nonneg_right ?_ hg₀0
              refine Nat.cast_le.2 (Finset.card_le_card fun α hα => ?_)
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_region.1 hα).2⟩
          _ ≤ _ := mul_le_mul_of_nonneg_right (hv Λ x₀ u.S h.scale.S.1) hg₀0
      have h4 : u.lk d * (Kv * u.S ^ d) ≤ Kv * c₁ ^ d := by
        have h5 : u.S ^ d ≤ c₁ ^ d * β ^ (2 * (d : ℝ)) := by
          calc _ ≤ (c * cutR d β) ^ d := pow_le_pow_left₀ (by linarith [h.scale.S.1]) h.scale.S.2 d
            _ = c ^ d * cutR d β ^ d := mul_pow _ _ _
            _ ≤ _ := by have := h.cutR_pow_le; have := h.cutR_pos; gcongr
        have hS0 : 0 ≤ u.S := by linarith [h.scale.S.1]
        calc _ ≤ β ^ (-(10 * (d : ℝ))) * (Kv * (c₁ ^ d * β ^ (2 * (d : ℝ)))) := by
              have := h.scale.lk
              gcongr
          _ = Kv * c₁ ^ d * β ^ (-(10 * (d : ℝ)) + 2 * (d : ℝ)) := by rw [Real.rpow_add hβ]; ring
          _ ≤ Kv * c₁ ^ d * 1 := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hβ1 ?_)
                (by positivity)
              linarith
          _ = _ := mul_one _
      have h6 : u.lk d * sum1 C (E ω) x₀ u (g (j + i)) (j + i) ≤ Kv * c₁ ^ d * g₀ :=
        calc _ ≤ u.lk d * (Kv * u.S ^ d * g₀) := mul_le_mul_of_nonneg_left h3 h.lk_nonneg
          _ = u.lk d * (Kv * u.S ^ d) * g₀ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 hg₀0
      calc _ ≤ 2 * d * g₀ + Kv * c₁ ^ d * g₀ + c₁ * (T * b₀) := by linarith
        _ = _ := by rw [hc₂, hg₀]; ring
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have k1 := key (φ ω) (fun _ => slopeS c β x₀) _ _ (fun i hi => h.smooth ω hω (j + i) (by omega))
    (fun i _ v => ⟨h.slopeS_nonneg v, by
      unfold slopeS
      calc _ ≤ c₁ * b₀ := mul_le_mul hcc (hW _) (by unfold Sums.smoothW; positivity) (by linarith)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb₀0.le hK) (by linarith)⟩)
    ((mul_le_mul_of_nonneg_left h.tiny_le hc.le).trans (htiny _ le_rfl))
  have k2 := key (ψ ω) (fun i => slopeP c u.ρ x₀ (i * T)) _ _
    (fun i hi => h.point ω hω (j + i) (by omega))
    (fun i hi v => ⟨h.slopeP_nonneg (h.time_nonneg _) v, by
      unfold slopeP
      have h7 : β / 8 ≤ ((j + i : ℕ) : ℝ) * T := by
        have h8 : (u.m : ℝ) ≤ 8 * ((j + i : ℕ) : ℝ) := by
          have : u.m ≤ 8 * (j + i) := by omega
          exact_mod_cast this
        rw [← h.length]
        nlinarith
      have h9 := (hlate β u.ρ ((j + i : ℕ) * T) (v - x₀) hβ1 h.scale.ρ.1 h.ρ_sq h7
        (h.time_le (by omega))).1
      calc _ ≤ c₁ * (K * b₀) := mul_le_mul hcc (h9.trans (mul_le_mul_of_nonneg_left (hW _)
            (by linarith))) (pointSlope_le C.hd h.scale.ρ.1 (h.time_nonneg _) _).1 (by linarith)
        _ = _ := by ring⟩)
    ((mul_le_mul_of_nonneg_left h.tiny₂_le hc.le).trans (htiny _ (by linarith)))
  calc _ ≤ c₂ * (k * T * b₀) + c₂ * (k * T * b₀) := add_le_add k1 k2
    _ = _ := by ring

/-- **The mean total mass** of the point part. -/
theorem dir_l1 (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      ∀ j k : ℕ, j + k ≤ u.m →
        ∑ ω, μ ω * ∑ x, |(E ω).dev (ψ ω) (j * u.n * u.Q) (k * (u.n * u.Q)) x| ≤
          c' * ∑ i ∈ Finset.range k, massSize d β T u.ρ (j + i) := by
  obtain ⟨c₁, h1, hb⟩ := budget_point C B c
  refine ⟨c₁ + 2 * max c 0, by have := le_max_right c 0; linarith, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h j k hjk
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos
  rw [max_eq_left hc.le]
  calc _ ≤ ∑ ω, μ ω * ∑ i ∈ Finset.range k,
        (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ ((j + i : ℕ) * T)) (j + i) + c * tiny d β T) :=
        h.fam.mono fun ω hω => (h.fam.side ω hω).l1_blocks
          (g := fun i => slopeP c u.ρ x₀ (i * T)) hjk fun i hi => h.point ω hω (j + i) (by omega)
    _ = ∑ i ∈ Finset.range k, (∑ ω, μ ω *
        sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ ((j + i : ℕ) * T)) (j + i) +
          ∑ ω, μ ω * (c * tiny d β T)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _
    _ ≤ ∑ i ∈ Finset.range k, (c₁ + 2 * c) * massSize d β T u.ρ (j + i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        have hs0 := h.time_nonneg (j + i)
        have hsβ := h.time_le (i := j + i) (by omega)
        have h2 := (mean_sums C E x₀ u (slopeP c u.ρ x₀ ((j + i : ℕ) * T)) (j + i) μ lam Kc
          h.fam.weight h.fam.lam_nonneg h.fam.η_unit h.fam.R₁_nonneg
          (fun v => h.slopeP_nonneg hs0 v) (h.fam.sparse _) h.fam.near).1
        have h3 := (hb Λ x₀ u lam Kc β T c (c * tiny d β T) 0 ((j + i : ℕ) * T) h.scale hc.le le_rfl
          hs0 hsβ (mul_nonneg hc.le h.tiny_nonneg) le_rfl le_rfl
          (mul_nonneg hc.le h.tiny₂_nonneg)).2.2.2.1
        have h4 := h.tiny_le_mass (i := j + i) (by omega)
        have h5 : ∑ ω, μ ω * (c * tiny d β T) ≤ c * (2 * massSize d β T u.ρ (j + i)) :=
          (h.fam.const (mul_nonneg hc.le h.tiny_nonneg)).trans (mul_le_mul_of_nonneg_left h4 hc.le)
        calc _ ≤ c₁ * massSize d β T u.ρ (j + i) + c * (2 * massSize d β T u.ρ (j + i)) :=
              add_le_add (h2.trans h3) h5
          _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

end HeisenbergDyson
