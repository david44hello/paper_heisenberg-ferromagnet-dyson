-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFrame
public import HeisenbergDyson.RangePins

@[expose] public section

/-!
# Regular slices on the torus from pin bounds
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.SparseWitness OAI.Heisenberg.Exposure HeisenbergDyson.Range

open HeisenbergDyson.Range (crossing_tail chart_growth)

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

private lemma torus_blocked_le (ch : Charts C) {B : Type} [Fintype B] [Nonempty B]
    {L : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {W : Ω → ℝ}
    (hW : ∀ ω, 0 ≤ W ω) (H : Ω → Set (TSlots (k + 1) L B))
    {p α : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hα100 : α ≤ (1 : ℝ) / 100)
    (htest : ∀ U : Finset (TSlots (k + 1) L B),
      (∀ v ∈ U, v ∈ realSlots (k + 1) L B) →
      localGrowth (fun v : TSlots (k + 1) L B => pos v.1)
        ((1 : ℝ) / 100) (growthOf ch) U →
      ∑ ω, W ω * (if ∀ j ∈ U, j ∉ H ω then (1 : ℝ) else 0) ≤ p ^ U.card)
    (y : TorusSite (k + 1) L) (γ : Fin ch.cosets)
    {F : Finset (Geometry.Site (k + 1))}
    (hF : Sparse α (2 * (k + 1) : ℕ) F) :
    (∑ ω, if (F : Set (Geometry.Site (k + 1))) ⊆ blockedAt ch (H ω) y γ then
      W ω else 0) ≤ p ^ F.card := by
  have hα1 : α ≤ 1 := by linarith
  by_cases hwin : ∀ u ∈ F, 4 * ‖ch.chart γ u‖ ≤ (L : ℝ)
  · let β : B := Classical.arbitrary B
    let A : ℝ := (2 * (k + 1) : ℕ) * (2 * (ch.scale : ℝ))
    let F' : Finset (Geometry.Site (k + 1)) := F.image (ch.chart γ)
    have hinj : Function.Injective (ch.chart γ) := by
      intro u v huv
      exact (Prod.mk.inj
        (ch.bijective.1 (a₁ := (γ, u)) (a₂ := (γ, v)) huv)).2
    have hcardF' : F'.card = F.card :=
      Finset.card_image_of_injective _ hinj
    have hF' : Sparse α A F' := by
      change localGrowth id α A (F.image (ch.chart γ))
      rw [localGrowth_image _ _ _ _ _ hinj]
      exact chart_growth ch hα hα1 (by positivity) hF γ
    have hwin' : ∀ z ∈ F', 4 * ‖z‖ ≤ (L : ℝ) := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact hwin u hu
    obtain ⟨hcardU, hU⟩ :=
      growth_move (A := A) y β hα hα1 (by dsimp [A]; positivity) F' hF' hwin'
    let U : Finset (TSlots (k + 1) L B) :=
      F'.image fun z => (move y z, Sum.inl β)
    have hcard : U.card = F.card := hcardU.trans hcardF'
    have hgrow : localGrowth (fun v : TSlots (k + 1) L B => pos v.1)
        ((1 : ℝ) / 100) (growthOf ch) U := by
      intro x r hr
      calc
        _ ≤ (2 * A) * (1 + r) ^ α := hU x r hr
        _ ≤ (2 * A) * (1 + r) ^ ((1 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hα100)
            (by dsimp [A]; positivity)
        _ = _ := by
          dsimp [A, growthOf]
          push_cast
          ring
    have hreal : ∀ v ∈ U, v ∈ realSlots (k + 1) L B := by
      intro v hv
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨β, rfl⟩
    have havoid : ∀ ω,
        (F : Set (Geometry.Site (k + 1))) ⊆ blockedAt ch (H ω) y γ →
        ∀ j ∈ U, j ∉ H ω := by
      intro ω hb j hj
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      intro hjH
      exact (hb hu).2 ⟨β, hjH⟩
    calc
      _ ≤ ∑ ω, W ω * (if ∀ j ∈ U, j ∉ H ω then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hb :
            (F : Set (Geometry.Site (k + 1))) ⊆ blockedAt ch (H ω) y γ
        · rw [if_pos hb, if_pos (havoid ω hb), mul_one]
        · rw [if_neg hb]
          exact mul_nonneg (hW ω) (by split_ifs <;> norm_num)
      _ ≤ p ^ U.card := htest U hreal hgrow
      _ = p ^ F.card := by rw [hcard]
  · have hz : ∀ ω,
        ¬ (F : Set (Geometry.Site (k + 1))) ⊆ blockedAt ch (H ω) y γ := by
      intro ω hb
      apply hwin
      intro u hu
      exact (hb hu).1
    simp only [hz, ite_false, Finset.sum_const_zero]
    exact pow_nonneg hp _

/-- **Regular slices from pin bounds.** If every sparse set of slots misses the holes with probability
at most `p ^ |U|`, then a slice is irregular at a given anchor only with a small probability. -/
theorem torus_slices (ch : Charts C) (B : Type) [Fintype B] [Nonempty B] (M : ℕ) :
    ∃ p₀ > 0, ∃ G ≥ 0, ∀ (L : ℕ) [NeZero L] (Ω : Type) [Fintype Ω] (W : Ω → ℝ)
      (H : Ω → Set (TSlots (k + 1) L B)) (p : ℝ),
      (∀ ω, 0 ≤ W ω) → ∑ ω, W ω ≤ 1 → 0 ≤ p → p ≤ p₀ →
      (∀ U : Finset (TSlots (k + 1) L B), (∀ v ∈ U, v ∈ realSlots (k + 1) L B) →
        localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) U →
        ∑ ω, W ω * (if ∀ j ∈ U, j ∉ H ω then (1 : ℝ) else 0) ≤ p ^ U.card) →
      ∀ (y : TorusSite (k + 1) L) (R : ℕ),
        ∑ ω, W ω * (if RegularAt ch (H ω) y R M then (0 : ℝ) else 1) ≤
          G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
            (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) := by
  have hL : (1 : ℝ) ≤ (2 * (k + 1) : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
  obtain ⟨p₀, hp₀, c, hc, η, hη, htail⟩ := crossing_tail (k + 1) hL
  obtain ⟨G, hG, hreg⟩ := regularity_bound_of_tail k M 0 (2 * (k + 1) : ℕ)
    (1 / (100 * (k + 1 : ℝ))) (4 * (k + 1 : ℝ)) c η
    le_rfl le_rfl (by positivity) (by positivity) hc hη
  refine ⟨p₀, hp₀, ch.cosets * G, by positivity, ?_⟩
  intro L _ Ω _ W H p hW hW1 hp hpp htest y R
  have hone : ∀ γ : Fin ch.cosets,
      (∑ ω, if ¬ Regular (blockedAt ch (H ω) y γ) (centre ch) R M
        (1 / (100 * (k + 1 : ℝ))) then W ω else 0) ≤
      G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
        (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) := by
    intro γ
    refine hreg Ω W (fun ω => blockedAt ch (H ω) y γ) p hW ?_ ?_ (centre ch) R
    · intro F hF
      exact torus_blocked_le ch hW H hp le_rfl (by norm_num) htest y γ hF
    · exact htail Ω W _ p hW hW1 hp hpp fun F hF =>
        torus_blocked_le ch hW H hp (by norm_num) le_rfl htest y γ hF
  calc
    _ ≤ ∑ ω, ∑ γ : Fin ch.cosets,
        (if ¬ Regular (blockedAt ch (H ω) y γ) (centre ch) R M
          (1 / (100 * (k + 1 : ℝ))) then W ω else 0) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have h0 : ∀ γ ∈ (Finset.univ : Finset (Fin ch.cosets)),
          0 ≤ (if ¬ Regular (blockedAt ch (H ω) y γ) (centre ch) R M
            (1 / (100 * (k + 1 : ℝ))) then W ω else 0) := by
        intro γ _
        split_ifs
        · exact le_rfl
        · exact hW ω
      by_cases h : RegularAt ch (H ω) y R M
      · rw [if_pos h, mul_zero]
        exact Finset.sum_nonneg h0
      · rw [if_neg h, mul_one]
        obtain ⟨γ, hγ⟩ := not_forall.mp h
        have h1 := Finset.single_le_sum h0 (Finset.mem_univ γ)
        rwa [if_pos hγ] at h1
    _ = ∑ γ : Fin ch.cosets, ∑ ω,
        (if ¬ Regular (blockedAt ch (H ω) y γ) (centre ch) R M
          (1 / (100 * (k + 1 : ℝ))) then W ω else 0) := Finset.sum_comm
    _ ≤ ∑ _γ : Fin ch.cosets,
        G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
          (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) :=
      Finset.sum_le_sum fun γ _ => hone γ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end HeisenbergDyson.Torus
