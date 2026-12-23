-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.RangeReturns

/-!
# Snapshot sparsity and regular slices for a coupling of finite range

At one time the slots of a set of at most `2 d` slots all lie on exposed strands with probability at
most `(C r ^ (- d / 2)) ^ m`, and a slice is irregular in some coset chart only with a small
probability, uniformly in the volume, in the pins that contain the boundary, and in the mesh.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology
open HeisenbergFerromagnet

namespace HeisenbergDyson.Range
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.SpatialFrame
  OAI.Heisenberg.MeshPair OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.SparseWitness OAI.Heisenberg.RoutedFlow OAI.Heisenberg.Flow

open private lift_injective sum_lift sum_lift_le near_lift step_support coset_energy edge_list
  from HeisenbergDyson.RangePairing
open private siteDegree range_localization half_period_tail from HeisenbergDyson.RangeReturns

variable {k : ℕ}

/-! ### Regular slices from pin bounds -/

section Slices

variable {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)

/-- A chart changes the growth constant of a sparse set at most by the factor `2 * scale`. -/
private lemma chart_growth {α L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L)
    {F : Finset (Geometry.Site (k + 1))} (hF : Sparse α L F) (γ : Fin ch.cosets) :
    localGrowth (ch.chart γ) α (L * (2 * ch.scale)) F := by
  intro x h hh
  have hs : (1 : ℝ) ≤ ch.scale := by exact_mod_cast ch.one_le_scale
  rcases (F.filter fun v => dist (ch.chart γ v) x ≤ h).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  have hy' := (Finset.mem_filter.mp hy).2
  have hsub : (F.filter fun v => dist (ch.chart γ v) x ≤ h) ⊆
      F.filter fun v => dist v y ≤ 2 * ch.scale * h := by
    intro v hv
    obtain ⟨hvF, hv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hvF, ?_⟩
    have h1 : dist (ch.chart γ v) (ch.chart γ y) ≤ 2 * h := by
      linarith [dist_triangle_right (ch.chart γ v) (ch.chart γ y) x]
    rw [dist_eq_norm] at h1 ⊢
    calc _ ≤ ch.scale * ‖ch.chart γ v - ch.chart γ y‖ := ch.le_chart γ v y
      _ ≤ ch.scale * (2 * h) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h2 : (1 + 2 * ch.scale * h) ^ α ≤ 2 * ch.scale * (1 + h) ^ α := by
    calc _ ≤ (2 * ch.scale * (1 + h)) ^ α :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) hα
      _ = (2 * ch.scale : ℝ) ^ α * (1 + h) ^ α := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by linarith) hα1) (by positivity)
  calc _ ≤ ((F.filter fun v => dist v y ≤ 2 * ch.scale * h).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ L * (1 + 2 * ch.scale * h) ^ α := hF y _ (by positivity)
    _ ≤ L * (2 * ch.scale * (1 + h) ^ α) := mul_le_mul_of_nonneg_left h2 hL
    _ = _ := by ring

/-- A bound for the probability that a set of slots avoids the holes bounds the probability that a
set of sites of one chart is blocked. -/
private lemma chart_blocked_le {B : Type} [Fintype B] [Nonempty B] {Ω : Type} [Fintype Ω]
    {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω) {Λ : Finset (Geometry.Site (k + 1))}
    (H : Ω → Set (Slots (B := B) Λ)) {p α L : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (γ : Fin ch.cosets) {F : Finset (Geometry.Site (k + 1))} (hF : Sparse α L F)
    (h : ∀ U : Finset (Slots (B := B) Λ), U.card = F.card →
      localGrowth (fun v : Slots (B := B) Λ => v.1.val) α (L * (2 * ch.scale)) U →
      ∑ ω, W ω * (if ∀ j ∈ U, j ∉ H ω then (1 : ℝ) else 0) ≤ p ^ U.card) :
    (∑ ω, if (F : Set (Geometry.Site (k + 1))) ⊆ blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω) then
      W ω else 0) ≤ p ^ F.card := by
  by_cases hsub : ∀ x ∈ F, x ∈ part ch Λ γ
  · let β : B := Classical.arbitrary B
    let f : F → Slots (B := B) Λ := fun x => lift ch Λ γ (⟨x.val, hsub x x.property⟩, β)
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 := lift_injective ch Λ γ hxy
      exact Subtype.ext (congrArg (fun j => j.1.val) h1)
    have hcard : (F.attach.image f).card = F.card := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_attach]
    have hgrow : localGrowth (fun v : Slots (B := B) Λ => v.1.val) α (L * (2 * ch.scale))
        (F.attach.image f) := by
      rw [localGrowth_image _ _ _ _ _ hf]
      have h1 := chart_growth ch hα hα1 hL hF γ
      rw [← Finset.attach_image_val (s := F),
        localGrowth_image _ _ _ _ _ Subtype.val_injective] at h1
      exact h1
    rw [← hcard]
    refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (h _ hcard hgrow)
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · refine absurd (fun j hj => ?_) h2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨_, h3⟩ := h1 (Finset.mem_coe.mpr x.property)
      exact h3 β
    · rw [mul_one]; exact hW ω
    · rw [mul_zero]
  · have hz : ∀ ω, ¬ (F : Set (Geometry.Site (k + 1))) ⊆
        blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω) :=
      fun ω h1 => hsub fun x hx => (h1 hx).1
    simp only [hz, ite_false, Finset.sum_const_zero]
    positivity

/-- The probability of a long chain of blocked sites decays as a stretched exponential. -/
private lemma crossing_tail (d : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ p₀ > 0, ∃ c > 0, ∃ η : ℝ, 0 < η ∧ ∀ (Ω : Type) [Fintype Ω] (W : Ω → ℝ)
      (Z : Ω → Set (Geometry.Site d)) (p : ℝ), (∀ ω, 0 ≤ W ω) → ∑ ω, W ω ≤ 1 → 0 ≤ p → p ≤ p₀ →
      (∀ F : Finset (Geometry.Site d), Sparse ((1 : ℝ) / 100) L F →
        (∑ ω, if (F : Set (Geometry.Site d)) ⊆ Z ω then W ω else 0) ≤ p ^ F.card) →
      ∀ z r, 0 ≤ r → (∑ ω, if Crosses (Z ω) z r then W ω else 0) ≤
        Real.exp 1 * Real.exp (-c * r ^ η) := by
  obtain ⟨b, hb, hba⟩ := exists_witness_scale
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨η, hη, hbη⟩ := exists_scale_exponent hbR
  let K : ℝ := (49 ^ d * (b ^ d) ^ 2 : ℕ)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨Real.exp (-2) / K, by positivity, (16 * (b : ℝ)) ^ (-η),
    Real.rpow_pos_of_pos (by positivity) _, η, hη, ?_⟩
  intro Ω _ W Z p hW hW1 hp hpp htest z r hr
  have ht := stretched_tail_of_scales W hW hW1 Z (b : ℝ) η hbR hη hbη ?_ z r hr
  · have he : -(16 * (b : ℝ)) ^ (-η) * r ^ η = -((r / (16 * b)) ^ η) := by
      rw [Real.div_rpow hr (by positivity), Real.rpow_neg (by positivity)]
      ring
    rw [he]
    exact ht
  · intro n z
    calc _ ≤ (K * p) ^ (2 ^ n) :=
          lattice_crossing_mass_bound d b hb _ L (by norm_num) hL hba W hW Z p hp htest n z
      _ ≤ (Real.exp (-2)) ^ (2 ^ n) := by
          apply pow_le_pow_left₀ (mul_nonneg hK.le hp)
          rw [mul_comm]
          exact (le_div_iff₀ hK).mp hpp
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The growth constant of the sets of slots for which the coarse pin bound is needed. -/
private def growthConst (ch : Charts C) : ℝ := (2 * (k + 1) : ℕ) * (2 * ch.scale)

/-- **Regular slices from pin bounds.** The bound `p` for sets of slots of slow growth controls the
large clusters of blocked sites, and the bound `p'` for at most `2 d` slots controls the number of
blocked sites near the centre. -/
private theorem slice_regularity (B : Type) [Fintype B] [Nonempty B] (M : ℕ) :
    ∃ p₀ > 0, ∃ G ≥ 0, ∀ (Ω : Type) [Fintype Ω] (W : Ω → ℝ)
      (Λ : Finset (Geometry.Site (k + 1))) (H : Ω → Set (Slots (B := B) Λ)) (p p' : ℝ),
      (∀ ω, 0 ≤ W ω) → ∑ ω, W ω ≤ 1 → 0 ≤ p → p ≤ p₀ → 0 ≤ p' →
      (∀ U : Finset (Slots (B := B) Λ),
        localGrowth (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) (growthConst ch) U →
        ∑ ω, W ω * (if ∀ j ∈ U, j ∉ H ω then (1 : ℝ) else 0) ≤ p ^ U.card) →
      (∀ U : Finset (Slots (B := B) Λ), U.card ≤ 2 * (k + 1) →
        ∑ ω, W ω * (if ∀ j ∈ U, j ∉ H ω then (1 : ℝ) else 0) ≤ p' ^ U.card) →
      ∀ (x : Fin ch.cosets → Geometry.Site (k + 1)) (R : ℕ),
        ∑ ω, W ω * (if ¬ RegularSlice ch Λ (H ω) x R M then (1 : ℝ) else 0) ≤
          G * ((1 + (R : ℝ)) ^ (k + 1) * p' ^ (2 * (k + 1)) +
            (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) := by
  have hL : (1 : ℝ) ≤ (2 * (k + 1) : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
  obtain ⟨p₀, hp₀, c, hc, η, hη, htail⟩ := crossing_tail (k + 1) hL
  obtain ⟨G, hG, hreg⟩ := regularity_bound_of_tail k M 0 (2 * (k + 1) : ℕ)
    (1 / (100 * (k + 1 : ℝ))) (4 * (k + 1 : ℝ)) c η le_rfl le_rfl (by positivity) (by positivity)
    hc hη
  refine ⟨p₀, hp₀, ch.cosets * G, by positivity, ?_⟩
  intro Ω _ W Λ H p p' hW hW1 hp hpp hp' hcoarse hsharp x R
  have hone : ∀ γ, (∑ ω, if ¬ Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω)) (x γ) R M
      (1 / (100 * (k + 1 : ℝ))) then W ω else 0) ≤
        G * ((1 + (R : ℝ)) ^ (k + 1) * p' ^ (2 * (k + 1)) +
          (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) := by
    intro γ
    refine hreg Ω W (fun ω => blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω)) p' hW ?_ ?_ (x γ) R
    · intro F hF
      have hcard : F.card ≤ 2 * (k + 1) := by
        rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
        · simp
        · obtain ⟨r, hr⟩ := (F.finite_toSet.isBounded).subset_closedBall y
          have h1 := hF y (max r 0) (le_max_right _ _)
          rw [Real.rpow_zero, mul_one, Finset.filter_true_of_mem fun a ha =>
            (Metric.mem_closedBall.mp (hr (Finset.mem_coe.mpr ha))).trans (le_max_left _ _)] at h1
          exact_mod_cast h1
      exact chart_blocked_le ch hW H hp' le_rfl zero_le_one (by linarith) γ hF
        fun U hU _ => hsharp U (hU.trans_le hcard)
    · exact htail Ω W _ p hW hW1 hp hpp fun F hF =>
        chart_blocked_le ch hW H hp (by norm_num) (by norm_num) (by linarith) γ hF
          fun U _ hU => hcoarse U hU
  calc _ ≤ ∑ ω, ∑ γ, (if ¬ Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω)) (x γ) R M
        (1 / (100 * (k + 1 : ℝ))) then W ω else 0) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have h0 : ∀ γ ∈ Finset.univ, 0 ≤ (if ¬ Regular (blocked (part ch Λ γ)
            (lift ch Λ γ ⁻¹' H ω)) (x γ) R M (1 / (100 * (k + 1 : ℝ))) then W ω else 0) := by
          intro γ _
          split_ifs
          exacts [le_rfl, hW ω]
        by_cases h : RegularSlice ch Λ (H ω) x R M
        · rw [ite_eq_right (not_not.mpr h), mul_zero]
          exact Finset.sum_nonneg h0
        · rw [ite_eq_left h, mul_one]
          obtain ⟨γ, hγ⟩ := not_forall.mp h
          have h1 := Finset.single_le_sum h0 (Finset.mem_univ γ)
          rwa [ite_eq_left hγ] at h1
    _ = ∑ γ, ∑ ω, (if ¬ Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω)) (x γ) R M
        (1 / (100 * (k + 1 : ℝ))) then W ω else 0) := Finset.sum_comm
    _ ≤ ∑ _γ : Fin ch.cosets, _ := Finset.sum_le_sum fun γ _ => hone γ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Slices

/-! ### The pairing with many centres in the charts -/

section Leakage

variable {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)

/-- The pairing of the masses `μ · i` with `v` near the centres, over all charts. -/
private def chartPair {B I : Type} [Fintype B] [Fintype I] {Λ : Finset (ZSite k)}
    (H : Set (Slots (B := B) Λ)) (x : I → Fin ch.cosets → ZSite k)
    (μ : Slots (B := B) Λ → I → ℝ) (v : Slots (B := B) Λ → ℝ) (R M : ℕ) : ℝ :=
  ∑ γ, ∑ i, ∑ j : Slots (B := B) (part ch Λ γ),
    Flow.goodMass (fun j i => μ (lift ch Λ γ j) i) (fun i => x i γ) (fun j => j.1.val)
      (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H)) R M i j * v (lift ch Λ γ j)

/-- The square of the pairing with many centres is bounded by the weighted energy, times the number
of centres and a small power of the radius. -/
private theorem chart_pair_sq (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (L : ℝ)
    (hL : 0 ≤ L) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ (I : Type) [Fintype I] (Λ F : Finset (ZSite k))
      (H : Set (Slots (B := B) Λ)) (x : I → Fin ch.cosets → ZSite k)
      (μ : Slots (B := B) Λ → I → ℝ) (v : EuclideanSpace ℝ (Slots (B := B) Λ)) (R : ℕ)
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q : ℕ) (w₀ : ℝ), 0 < w₀ →
      CoversCosets ch Λ a₀ b₀ w q w₀ → F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
      (∀ j, j.1.val ∉ F → v.ofLp j = 0) → (∀ j i, 0 ≤ μ j i) → (∀ i, ∑ j, μ j i ≤ 1) →
      (∀ γ z r, 0 ≤ r → ((Finset.univ.filter fun i => dist (x i γ) z ≤ r).card : ℝ) ≤
        L * (1 + r) ^ ((1 : ℝ) / 100)) →
      (∀ j i, μ j i ≠ 0 → j ∈ H) → (∀ j, 0 ≤ v.ofLp j) →
      chartPair ch H x μ v.ofLp R M ^ 2 ≤
        (K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I) *
          (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v) := by
  obtain ⟨M, K, hK, hpair⟩ := Flow.routed_sweep_pair hk L hL
  refine ⟨M, 2 * (ch.cosets : ℝ) ^ 2 * K, by positivity, ?_⟩
  intro I _ Λ F H x μ v R a₀ b₀ w q w₀ hw₀ hc hF hframe hvF hμ hm hg hμH hv
  set E := w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v with hE
  have hE0 : 0 ≤ E := mul_nonneg (inv_nonneg.mpr hw₀.le)
    (Weighted.weightedEnergy_nonneg H a₀ b₀ w q hc.nonneg v)
  set D : ℝ := K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I with hD
  have hD0 : 0 ≤ D := by positivity
  let c : Fin ch.cosets → ℝ := fun γ => ∑ i, ∑ j : Slots (B := B) (part ch Λ γ),
    Flow.goodMass (fun j i => μ (lift ch Λ γ j) i) (fun i => x i γ) (fun j => j.1.val)
      (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H)) R M i j * v.ofLp (lift ch Λ γ j)
  have hcoset : ∀ γ, c γ ^ 2 ≤ D * (2 * E) := by
    intro γ
    by_cases hne : Nonempty (Slots (B := B) (part ch Λ γ))
    · obtain ⟨n, e, a, b, ha, hb⟩ := edge_list (B := B) (part ch Λ γ)
      have h1 := hpair I B (part ch Λ γ) (part ch F γ) (lift ch Λ γ ⁻¹' H) (fun i => x i γ)
        (fun j i => μ (lift ch Λ γ j) i) (WithLp.toLp 2 fun j => v.ofLp (lift ch Λ γ j)) R a b n e
        ha hb (fun u hu => Finset.mem_preimage.mpr (hF (Finset.mem_preimage.mp hu)))
        (fun z hz u hu => Finset.mem_preimage.mpr (by
          have := hframe _ (Finset.mem_preimage.mp hz) _ (step_support ch γ hu)
          rwa [add_sub_cancel] at this))
        (fun j hj => hvF _ fun h => hj (Finset.mem_preimage.mpr h))
        (fun j i => hμ _ i)
        (fun i => (sum_lift_le ch Λ (fun j => μ j i) (fun j => hμ j i) γ).trans (hm i)) (hg γ)
        (fun j i hj => hμH _ i hj) (fun j => hv _)
      have h2 := coset_energy ch Λ H v a₀ b₀ w q w₀ hw₀ hc γ a b n e ha hb
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hD0)
    · have := not_nonempty_iff.mp hne
      have h1 : c γ = 0 := Finset.sum_eq_zero fun i _ => Fintype.sum_empty _
      rw [h1, zero_pow two_ne_zero]
      positivity
  calc (∑ γ, c γ) ^ 2 ≤ (ch.cosets : ℝ) * ∑ γ, c γ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := c)
    _ ≤ (ch.cosets : ℝ) * ∑ _γ : Fin ch.cosets, D * (2 * E) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hcoset γ) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
        ring

/-- The pairing is at most the pairing near the centres, plus the number of the irregular centres,
plus the mass far from the centres. -/
private lemma chart_pair_split {B I : Type} [Fintype B] [Fintype I] {Λ : Finset (ZSite k)}
    (H : Set (Slots (B := B) Λ)) (x : I → Fin ch.cosets → ZSite k)
    (μ : Slots (B := B) Λ → I → ℝ) (hμ : ∀ j i, 0 ≤ μ j i) (hm : ∀ i, ∑ j, μ j i ≤ 1)
    (v : Slots (B := B) Λ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (R M : ℕ) :
    ∑ i, ∑ j, μ j i * v j ≤
      (∑ i, ((ch.cosets : ℝ) * (if ¬ RegularSlice ch Λ H (x i) R M then (1 : ℝ) else 0) +
        ∑ j, if ¬ NearCentre ch (x i) R j.1.val then μ j i else 0)) +
      chartPair ch H x μ v R M := by
  have h1 : ∑ i, ∑ j, μ j i * v j =
      ∑ γ, ∑ i, ∑ j : Slots (B := B) (part ch Λ γ), μ (lift ch Λ γ j) i * v (lift ch Λ γ j) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin ch.cosets)))]
    exact Finset.sum_congr rfl fun i _ => sum_lift ch Λ fun j => μ j i * v j
  have h2 : ∀ γ, _ := fun γ => Flow.kernel_pairing_split
    (fun (j : Slots (B := B) (part ch Λ γ)) i => μ (lift ch Λ γ j) i) (fun j i => hμ _ i)
    (fun i => (sum_lift_le ch Λ (fun j => μ j i) (fun j => hμ j i) γ).trans (hm i))
    (fun i => x i γ) (fun j => j.1.val) (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H)) R M
    (fun j => v (lift ch Λ γ j)) (fun j => hv _)
  have h3 : ∑ γ, ∑ i, (if ¬ Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H)) (x i γ) R M
      (1 / (100 * (k + 1 : ℝ))) then (1 : ℝ) else 0) ≤
      ∑ i, (ch.cosets : ℝ) * (if ¬ RegularSlice ch Λ H (x i) R M then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ ≤ ∑ _γ : Fin ch.cosets, (if ¬ RegularSlice ch Λ H (x i) R M then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun γ _ => ?_
          by_cases h : RegularSlice ch Λ H (x i) R M
          · rw [ite_eq_right (not_not.mpr (h γ)), ite_eq_right (not_not.mpr h)]
          · rw [ite_eq_left h]
            split_ifs
            exacts [zero_le_one, le_rfl]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ∑ γ, ∑ i, ∑ j : Slots (B := B) (part ch Λ γ),
      (if (R : ℝ) < dist j.1.val (x i γ) then μ (lift ch Λ γ j) i else 0) =
      ∑ i, ∑ j, if ¬ NearCentre ch (x i) R j.1.val then μ j i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_lift ch Λ]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [near_lift ch Λ (x i) R γ j, not_le]
  rw [h1, Finset.sum_add_distrib, ← h4]
  refine (Finset.sum_le_sum fun γ _ => h2 γ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact add_le_add (add_le_add h3 le_rfl) le_rfl

/-! ### The loss of an exposed sweep for a set of slots of slow growth -/

/-- The loss of an exposed sweep is almost `|J|` if the centres of the slots of `J` have slow
growth, for any number of slots. -/
private theorem growth_prefix_leakage (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (L : ℝ)
    (hL : 0 ≤ L) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ (T : Type) [Fintype T]
      (Λ F : Finset (ZSite k)) (s : Equiv.Perm T)
      (a b : T → Slots (B := B) Λ) (p : T → ℝ)
      (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (pins : Set (T × Slots (B := B) Λ))
      (r : ℕ → T) (c : ℕ → ℕ) (J : Finset (Slots (B := B) Λ))
      (x : J → Fin ch.cosets → ZSite k)
      (f : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q n R : ℕ)
      (δ ρ ζ rem : ℝ),
      0 < n → 0 < δ → 0 ≤ rem → (∀ j, r (j + 1) = s (r j)) →
      CoversCosets ch Λ a₀ b₀ w q w₀ →
      F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
      (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∧
        j.1.val ∈ F) →
      (∀ base j, j ∈ J → (f base).ofLp j = 1) →
      (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
      (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩
        {j | j.1.val ∈ F} → (f base).ofLp j = 0) →
      (∀ γ z u, 0 ≤ u → ((Finset.univ.filter fun j : J => dist (x j γ) z ≤ u).card : ℝ) ≤
        L * (1 + u) ^ ((1 : ℝ) / 100)) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (if ¬ RegularSlice ch Λ (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i)))
          (x j) R M then (1 : ℝ) else 0)) ≤ ρ) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (∑ v, if ¬ NearCentre ch (x j) R v.1.val then
          prefixMatrix (fun l => exposedStep s a b base pins {v | v.1.val ∈ F} p (r l)) (c i) v
            j.val else 0)) ≤ ζ) →
      (∀ i : Fin n, 2 * δ * (∑ base, Exposure.layerMass s a b pins p base *
          Weighted.weightedEnergy
            (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i)))
            a₀ b₀ w q (exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c i) (f base))) ≤
          (∑ base, Exposure.layerMass s a b pins p base *
            (‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c i) (f base)‖ ^ 2 -
              ‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c (i + 1)) (f base)‖ ^ 2)) +
            rem) →
      (J.card : ℝ) - 2 * ((ch.cosets * ρ + ζ) * J.card) -
          2 * (K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * J.card) / (δ * n) - n * rem ≤
        ∑ base, Exposure.layerMass s a b pins p base *
          (‖f base‖ ^ 2 -
            ‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c n) (f base)‖ ^ 2) := by
  obtain ⟨M, K, hK, hpair⟩ := chart_pair_sq ch hk B L hL
  refine ⟨M, K * w₀⁻¹, mul_nonneg hK (inv_nonneg.mpr hw₀.le), ?_⟩
  intro T _ Λ F s a b p hp pins r c J x f a₀ b₀ w q n R δ ρ ζ rem hn hδ hrem hr hcov hF hframe hJ
    hfJ hf hfs hg hbad hesc hloss
  let I : Set (Slots (B := B) Λ) := {v | v.1.val ∈ F}
  let H : (T → Bool) → ℕ → Set (Slots (B := B) Λ) :=
    fun base i => holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i))
  let A : (T → Bool) → ℕ → Matrix (Slots (B := B) Λ) (Slots (B := B) Λ) ℝ :=
    fun base i => prefixMatrix (fun l => exposedStep s a b base pins I p (r l)) (c i)
  let P := fun base i => euclideanMap (A base i)
  let W := Exposure.layerMass s a b pins p
  have hW : ∀ base, 0 ≤ W base := layerMass_nonneg s a b pins p hp
  have hW1 : ∑ base, W base = 1 := layerMass_sum s a b pins p hp
  let eta : EuclideanSpace ℝ (Slots (B := B) Λ) := indicatorVector J
  let g := fun base => f base - eta
  have hA (base : T → Bool) (i : ℕ) : MatrixContraction.DoublySubstochastic (A base i) :=
    prefix_substochastic _ _ (fun l _ => exposedStep_substochastic s a b base pins I p hp (r l))
  have heq (base) : eta + g base = f base := by simp [g]
  have hP (base : T → Bool) (i : ℕ) :
      P base i (eta + g base) = exposedSweep s a b base pins I p r (c i) (f base) := by
    rw [heq]
    exact (exposedSweep_prefix ..).symm
  have hbounds (base : T → Bool) (i : ℕ) :
      ∀ j, 0 ≤ (P base i (eta + g base)).ofLp j ∧ (P base i (eta + g base)).ofLp j ≤ 1 := by
    rw [heq]
    exact euclideanMap_bounds _ (hA base i) (f base) (hf base)
  have hsupp (base : T → Bool) (i : ℕ) (j) (hj : j.1.val ∉ F) :
      (P base i (eta + g base)).ofLp j = 0 := by
    rw [hP]
    exact exposedSweep_supported s a b base pins I p r (c i) (fun l _ => hr l) (f base) (hfs base)
      j (fun hh => hj hh.2)
  have hcolumn (l : J) (base : T → Bool) (i : ℕ) (j) (hj : A base i j l.val ≠ 0) :
      j ∈ H base i := by
    by_contra hh
    exact hj (exposedPrefix_column_support s a b base pins I p r (c i) (fun l _ => hr l) l.val
      (hJ base l.val l.property) j (fun hh' => hh hh'.1))
  have hmain := FiniteLeakage.expected_ordered_leakage_moments W hW hW1 P n hn
    (fun base i _ v => euclideanMap_contraction _ (hA base i) v) eta g
    (fun base => indicatorVector_orth J (f base) (hfJ base))
    (fun base i => Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (eta + g base)))
    (fun base i => chartPair ch (H base i) x (fun j l => A base i j l.val)
      (P base i (eta + g base)).ofLp R M)
    (fun base i => ∑ l, ((ch.cosets : ℝ) *
      (if ¬ RegularSlice ch Λ (H base i) (x l) R M then (1 : ℝ) else 0) +
        ∑ j, if ¬ NearCentre ch (x l) R j.1.val then A base i j l.val else 0))
    (K * w₀⁻¹ * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * J.card) δ ((ch.cosets * ρ + ζ) * J.card) rem
    (by positivity) hδ hrem
    (fun base i => Weighted.weightedEnergy_nonneg _ _ _ _ _ hcov.nonneg _)
    (fun base i => by
      have h := hpair J Λ F (H base i) x (fun j l => A base i j l.val) (P base i (eta + g base)) R
        a₀ b₀ w q w₀ hw₀ hcov hF hframe (hsupp base i) (fun j l => (hA base i).nonneg j l.val)
        (fun l => (hA base i).col l.val) hg (fun j l hj => hcolumn l base i j hj)
        (fun j => (hbounds base i j).1)
      rw [Fintype.card_coe] at h
      refine h.trans (le_of_eq ?_)
      ring)
    (fun base i => by
      have h1 := indicatorVector_pairing (A base i) J (P base i (eta + g base))
      refine h1.le.trans ?_
      exact chart_pair_split ch (H base i) x (fun j l => A base i j l.val)
        (fun j l => (hA base i).nonneg j l.val) (fun l => (hA base i).col l.val) _
        (hbounds base i) R M)
    (fun i => by simpa only [hP] using hloss i)
    (fun i => by
      have h1 : ∑ base, W base * (∑ l : J, ((ch.cosets : ℝ) *
          (if ¬ RegularSlice ch Λ (H base i) (x l) R M then (1 : ℝ) else 0) +
            ∑ j, if ¬ NearCentre ch (x l) R j.1.val then A base i j l.val else 0)) =
          ∑ l : J, ((ch.cosets : ℝ) * (∑ base, W base *
            (if ¬ RegularSlice ch Λ (H base i) (x l) R M then (1 : ℝ) else 0)) +
            ∑ base, W base *
              ∑ j, if ¬ NearCentre ch (x l) R j.1.val then A base i j l.val else 0) := by
        refine (Finset.sum_congr rfl fun base _ => Finset.mul_sum _ _ _).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun base _ => by ring
      rw [h1]
      calc _ ≤ ∑ _l : J, (ch.cosets * ρ + ζ) :=
            Finset.sum_le_sum fun l _ => add_le_add
              (mul_le_mul_of_nonneg_left (hbad i l) (Nat.cast_nonneg _)) (hesc i l)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm])
  have hn2 : ‖eta‖ ^ 2 = (J.card : ℝ) := indicatorVector_sq J
  rw [hn2] at hmain
  simp only [hP] at hmain
  simpa only [heq] using hmain

end Leakage

/-! ### The expected number of returns for a set of slots of slow growth -/

section Returns

variable {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)

/-- The two slots of a pair of the list lie at different sites. -/
private lemma pair_ne {B : Type} [Fintype B] {Λ : Finset (ZSite k)}
    {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ}
    (h : BondPattern C Λ a₀ b₀ w q w₀) (j : ℕ) (hj : j < q) : a₀ j ≠ b₀ j := by
  intro he
  have h1 := h.bond j hj
  rw [he, sub_self, C.hJ_support, C.hJ_zero] at h1
  exact lt_irrefl _ h1

/-- The reversed list of pairs has the same properties. -/
private lemma reversePattern {B : Type} [Fintype B] {Λ : Finset (ZSite k)}
    {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ}
    (h : BondPattern C Λ a₀ b₀ w q w₀) :
    BondPattern C Λ (fun j => a₀ (q - 1 - j)) (fun j => b₀ (q - 1 - j)) (fun j => w (q - 1 - j))
      q w₀ := by
  refine ⟨⟨fun i hi => h.covers.nonneg _ (by omega), fun j j' hjj => ?_⟩,
    fun j hj => h.le_one _ (by omega), fun j hj => h.bond _ (by omega), fun x => ?_⟩
  · obtain ⟨i, hi, hw, hab⟩ := h.covers.cover j j' hjj
    have he : q - 1 - (q - 1 - i) = i := by omega
    exact ⟨q - 1 - i, by omega, by simpa only [he] using hw, by simpa only [he] using hab⟩
  · refine (Finset.card_le_card_of_injOn (fun j => q - 1 - j) ?_ ?_).trans (h.degree x)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have h1 := Finset.mem_range.mp hj'.1
      have h2 : q - 1 - j < q := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hj'.2⟩
    · intro i hi j hj hij
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp only at hij
      omega

/-- The coordinates of the slots of a set of slow growth have slow growth, all cosets together. -/
private lemma centre_growth {B : Type} {Λ : Finset (ZSite k)} {L : ℝ} (hL : 0 ≤ L)
    {J : Finset (Slots (B := B) Λ)}
    (hJ : localGrowth (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L J)
    (cen : ZSite k → Fin ch.cosets × ZSite k) (hcen : ∀ y, ch.chart (cen y).1 (cen y).2 = y)
    (z : ZSite k) (u : ℝ) (hu : 0 ≤ u) :
    ((Finset.univ.filter fun l : J => dist (cen l.val.1.val).2 z ≤ u).card : ℝ) ≤
      ch.cosets * (L * ch.scale) * (1 + u) ^ ((1 : ℝ) / 100) := by
  have hs : (1 : ℝ) ≤ ch.scale := by exact_mod_cast ch.one_le_scale
  let S : Fin ch.cosets → Finset (Slots (B := B) Λ) := fun γ =>
    J.filter fun v => dist v.1.val (ch.chart γ z) ≤ ch.scale * u
  have hcard : (Finset.univ.filter fun l : J => dist (cen l.val.1.val).2 z ≤ u).card ≤
      (Finset.univ.biUnion S).card := by
    refine Finset.card_le_card_of_injOn (fun l => l.val) ?_ Subtype.val_injective.injOn
    intro l hl
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(cen l.val.1.val).1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨l.property, ?_⟩⟩)
    have h2 := ch.chart_le (cen l.val.1.val).1 (cen l.val.1.val).2 z
    rw [hcen, ← dist_eq_norm, ← dist_eq_norm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hone : ∀ γ, ((S γ).card : ℝ) ≤ L * ch.scale * (1 + u) ^ ((1 : ℝ) / 100) := by
    intro γ
    have h2 : (1 + ch.scale * u) ^ ((1 : ℝ) / 100) ≤ ch.scale * (1 + u) ^ ((1 : ℝ) / 100) := by
      calc _ ≤ (ch.scale * (1 + u)) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = (ch.scale : ℝ) ^ ((1 : ℝ) / 100) * (1 + u) ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le hs (by norm_num)) (by positivity)
    calc _ ≤ L * (1 + ch.scale * u) ^ ((1 : ℝ) / 100) := hJ _ _ (by positivity)
      _ ≤ L * (ch.scale * (1 + u) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left h2 hL
      _ = _ := by ring
  calc _ ≤ ((Finset.univ.biUnion S).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ γ, ((S γ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _γ : Fin ch.cosets, L * ch.scale * (1 + u) ^ ((1 : ℝ) / 100) :=
        Finset.sum_le_sum fun γ _ => hone γ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

set_option maxHeartbeats 1600000 in
/-- The loss of one half period for a scheme of rounds that is given by indices, for a set of slots
of slow growth. -/
private theorem indexed_growth_leakage (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (L : ℝ)
    (hL : 0 ≤ L) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (_hpat : BondPattern C Λ a₀ b₀ w q w₀)
      (ε : ℝ), 0 < ε →
      ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → δ ≤ 2 →
      ∀ (T : Type) [Fintype T] (m Q : ℕ) [NeZero m]
        (s : Equiv.Perm T) (ι : Fin m ≃ T)
        (_hι : ∀ j, s (ι j) = ι (finRotate m j))
        (_hQ : 0 < Q) (_hqQ : q ≤ Q) (_hdiv : Q ∣ m)
        (a b : T → Slots (B := B) Λ)
        (_hab : ∀ j : Fin m, j.val % Q < q →
          a (ι j) = a₀ (j.val % Q) ∧ b (ι j) = b₀ (j.val % Q))
        (_hsite : ∀ j : Fin m, q ≤ j.val % Q → (a (ι j)).1.val = (b (ι j)).1.val)
        (p : T → ℝ) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
        (_hrate : ∀ j : Fin m, j.val % Q < q → p (ι j) = δ * w (j.val % Q) / 2)
        (P : Set (T × Slots (B := B) Λ)) (t : Fin m)
        (J : Finset (Slots (B := B) Λ))
        (f : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
        (n R r : ℕ) (ρ : ℝ),
        localGrowth (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L J →
        0 < n → Schedule.cut t Q n ≤ m →
        F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
        ch.scale * (1 + (C.range + 1) * r) ≤ R →
        (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∧
          j.1.val ∈ F) →
        (∀ base j, j ∈ J → (f base).ofLp j = 1) →
        (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
        (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∩
          {j | j.1.val ∈ F} → (f base).ofLp j = 0) →
        (∀ (i : Fin n) x, (∑ base, Exposure.layerMass s a b P p base *
          (if ¬ RegularSlice ch Λ (holeCut s (fun l => Equiv.swap (a l) (b l)) base P
              (ι (Schedule.run t (Schedule.cut t Q i)))) x R M then (1 : ℝ) else 0)) ≤ ρ) →
        (J.card : ℝ) - 2 * ((ch.cosets * ρ + ((n + 2 + r).choose r : ℝ) *
            (2 * (siteDegree C B : ℝ) * δ) ^ r) * J.card) -
            2 * (K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * J.card) / ((δ / 2) * (n : ℝ)) -
            (n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) ≤
        ∑ base, Exposure.layerMass s a b P p base *
          (‖f base‖ ^ 2 - ‖exposedSweep s a b base P {v | v.1.val ∈ F} p
            (fun l => ι (Schedule.run t l)) (Schedule.cut t Q n) (f base)‖ ^ 2) := by
  obtain ⟨M, K, hK, hflow⟩ := growth_prefix_leakage ch hk B (ch.cosets * (L * ch.scale))
    (by positivity) w₀ hw₀
  refine ⟨M, K, hK, ?_⟩
  intro Λ F q _ a₀ b₀ w hpat ε hε
  filter_upwards [Weighted.weighted_round_energy a₀ b₀ q w (pair_ne hpat)
    (fun j hj => ⟨hpat.covers.nonneg j hj, hpat.le_one j hj⟩) hε] with δ hδE
  intro hδ hδ2 T _ m Q _ s ι hι hQ hqQ hdiv a b hab hsite p hp hrate P t J f n R r ρ hg hn hhor
    hF hframe hRr hJ hfJ hf hs hbad
  let l : ℕ → T := fun i => ι (Schedule.run t i)
  let c : ℕ → ℕ := Schedule.cut t Q
  have hr : ∀ j, l (j + 1) = s (l j) := by intro j; simp only [l, Schedule.run_succ, ← hι]
  have hc (i : ℕ) : c i + q ≤ c (i + 1) := by
    dsimp only [c]
    rw [Schedule.cut_step]
    omega
  have hmod (i j : ℕ) (hj : j < q) : (Schedule.run t (c i + j)).val % Q = j := by
    rw [Schedule.cut_mod t hQ hdiv, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hqQ)]
  have ha : ∀ i j, j < q → a (l (c i + j)) = a₀ j := by
    intro i j hj
    have h := hab (Schedule.run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.1
  have hb : ∀ i j, j < q → b (l (c i + j)) = b₀ j := by
    intro i j hj
    have h := hab (Schedule.run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.2
  have hrate' : ∀ i j, j < q → p (l (c i + j)) = δ * w j / 2 := by
    intro i j hj
    have h := hrate (Schedule.run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h
  have hrate2 : ∀ j : Fin m, j.val % Q < q → 2 * p (ι j) ≤ δ := by
    intro j hj
    rw [hrate j hj]
    have := mul_le_mul_of_nonneg_left (hpat.le_one _ hj) hδ.le
    linarith
  -- the centre of all cosets is the coordinate of the site of the slot in its own coset
  choose cen hcen using fun y : Geometry.Site (k + 1) => ch.bijective.2 y
  have hrem : 0 ≤ ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2 := by positivity
  apply hflow T Λ F s a b p hp P l c J (fun j _ => (cen j.val.1.val).2) f a₀ b₀ w q n R (δ / 2) ρ
    (((n + 2 + r).choose r : ℝ) * (2 * (siteDegree C B : ℝ) * δ) ^ r)
    (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) hn (by positivity) hrem hr
    (hpat.covers.cosets ch) hF hframe
    (by simpa only [l, Schedule.run_zero] using hJ) hfJ hf
    (by simpa only [l, Schedule.run_zero] using hs)
    (fun _ z u hu => centre_growth ch hL hg cen hcen z u hu)
    (fun i j => hbad i fun _ => (cen j.val.1.val).2)
  · intro i j
    have hcn : c i ≤ c n := by
      dsimp only [c, Schedule.cut]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _
    have hcu : c i ≤ (n + 1) * Q := by
      have hw := Schedule.warm_le (Q := Q) t
      dsimp only [c, Schedule.cut]
      nlinarith [i.isLt]
    exact range_localization ch hpat s ι hι hQ hqQ hdiv a b hab hsite
      P {v | v.1.val ∈ F} p hp δ hδ.le hrate2 t (c i) (n + 1) R r (hcn.trans hhor) hcu hRr j.val
      (cen j.val.1.val).1 (cen j.val.1.val).2 (hcen j.val.1.val)
      (fun base => hJ base j.val j.property)
  · intro i
    have h := hδE hδ.le hδ2 T s a b l c hr hc ha hb p hp hrate' P {v | v.1.val ∈ F} f hf
      (by simpa only [l, Schedule.run_zero, swap_classical] using hs) i
    simpa only [swap_classical, exposedSweep_classical, show 2 * (δ / 2) = δ by ring, add_assoc]
      using h

end Returns

attribute [local irreducible] Pin.pinDensity LayeredExchange.layerWeight
  LayeredExchange.coinWiring Exposure.layerMass Exposure.layerHistory Cycle.MissingSet
  Return.HasHit Exposure.exposedSweep

section Coarse
open scoped Fin.NatCast
open OAI.Heisenberg.Schedule

variable {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)

private lemma half_pow_le_inv (R : ℕ) : (1 / 2 : ℝ) ^ R ≤ 1 / (1 + (R : ℝ)) := by
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) R
  norm_num at h
  linarith

set_option maxHeartbeats 1600000 in
/-- The mean number of returns to a set `J` of slow growth at one time is at most `p / 2 * |J|`, if
the errors of the scale `s` and of the radius `R` are smaller than `p / 4`. -/
private theorem growth_periodic_return (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (L : ℝ)
    (hL : 0 ≤ L) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (p s : ℝ) (R : ℕ) (ρ : ℝ), 0 < p → 0 < s → D₀ ≤ R →
      D₀ * s ≤ R → 2 * (ch.cosets * ρ + 1 / (1 + (R : ℝ))) +
        8 * K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / s < p / 4 →
      ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ), BondPattern C Λ a₀ b₀ w q w₀ →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme C Λ F q a₀ b₀ w s δ N Q a b rates →
          ∀ P : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ P) →
          ∀ (t : Fin (N + 1)) (T : Finset P) (J : Finset (Slots (B := B) Λ)),
          T.image Subtype.val = Serial.targetsAt N t J → J.Nonempty →
          localGrowth (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L J →
          (∀ j ∈ J, j.1.val ∈ F) → (∀ j ∈ J, (t, j) ∈ P) →
          (∀ u x, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            (if ¬ RegularSlice ch Λ (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
              c P u) x R M then (1 : ℝ) else 0)) ≤ ρ) →
          (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            returnCount (layerHistory (finRotate (N + 1))
              (fun i => Equiv.swap (a i) (b i)) c) P T) ≤ p / 2 * J.card := by
  obtain ⟨M, K, hK, hflow⟩ := indexed_growth_leakage ch hk B L hL w₀ hw₀
  let D : ℕ := ch.scale * (C.range + 2)
  let G : ℝ := siteDegree C B
  have hD : 1 ≤ D := Nat.mul_pos ch.one_le_scale (by omega)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hD1 : 0 ≤ 16 * D * Real.exp 1 * (G * 4 ^ D) := by positivity
  refine ⟨M, K, hK, D + 16 * D * Real.exp 1 * (G * 4 ^ D), by positivity, ?_⟩
  intro p s R ρ hp hs hR₀ hKR herr Λ F q _ a₀ b₀ w hpat
  have hDR : D ≤ R := by
    have h1 : (D : ℝ) ≤ R := by linarith
    exact_mod_cast h1
  have hKR' : 16 * D * Real.exp 1 * (G * 4 ^ D) * s ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs.le) hKR
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  -- the number of exchanges that a walk needs to leave the ball of radius `R`
  let r : ℕ := R / D
  have hrR : ch.scale * (1 + (C.range + 1) * r) ≤ R := by
    have h1 : D * r ≤ R := Nat.mul_div_le R D
    have h2 : 0 < r := Nat.div_pos hDR hD
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  let ε : ℝ := p / (16 * s * ((Fintype.card (Slots (B := B) Λ) : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h1 : (0 : ℝ) < s / 2 := by positivity
  have h2 : (0 : ℝ) < s / (r + 2) := by positivity
  have h3 : (0 : ℝ) < p / (16 * s * ((q : ℝ) ^ 2 + 1)) := by positivity
  filter_upwards [hflow Λ F q a₀ b₀ w hpat ε hε,
    hflow Λ F q _ _ _ (reversePattern hpat) ε hε,
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 2)), eventually_le_nhds h1,
    eventually_le_nhds h2, eventually_le_nhds h3] with δ hforward hback hδ2 hδs hδr hsmall
  intro hδ N Q a b rates hS P hP t T J hTJ hJpos hg hJF hJP hbad
  obtain ⟨hQ, hqQ, hdiv, hab, hsite, hrates, hrate, hF, hframe, hroom⟩ := hS
  let : NeZero Q := ⟨hQ.ne'⟩
  let n := ⌊s / δ⌋₊
  have hn : 0 < n := (Bootstrap.mesh_floor s δ hs hδ hδs).1
  have hnd : s / 2 ≤ δ * (n : ℝ) := (Bootstrap.mesh_floor s δ hs hδ hδs).2.1
  have hdn : (n : ℝ) * δ ≤ s := by
    simpa only [mul_comm] using (Bootstrap.mesh_floor s δ hs hδ hδs).2.2
  have htail : ((n + 2 + r).choose r : ℝ) * (2 * (siteDegree C B : ℝ) * δ) ^ r ≤
      1 / (1 + (R : ℝ)) :=
    (half_period_tail hG hD hDR hs hδ hδr hKR').trans (half_pow_le_inv R)
  have hremainder : (n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) ≤
      p / 4 * J.card :=
    Bootstrap.mesh_remainder p s δ ε hp hs hδ _ q n J.card (Finset.card_pos.mpr hJpos) hdn rfl
      hsmall
  have harith := Bootstrap.leakage_arithmetic p s δ K (ch.cosets * ρ)
    (((n + 2 + r).choose r : ℝ) * (2 * (siteDegree C B : ℝ) * δ) ^ r) n R J.card hp hs hδ hK htail
    hnd herr ((n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2)) hremainder
  have hc (u : Fin (N + 1)) : Schedule.cut u Q n ≤ (n + 1) * Q := by
    have hh := Schedule.warm_le (Q := Q) u
    dsimp only [Schedule.cut]
    nlinarith
  have hroom' : Schedule.cut t Q n + Schedule.cut (reverseIndex q t) Q n ≤ N + 1 := by
    have hct := hc t
    have hcr := hc (reverseIndex q t)
    dsimp only [n] at hct hcr ⊢
    nlinarith
  have hinv : reverseIndex q (reverseIndex q t) = t := sub_sub_cancel (q : Fin (N + 1)) t
  have hhole : ∀ c, ∀ j ∈ J,
      j ∈ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t :=
    fun c j hj h => Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) h (hJP j hj)
  have hret := period_return_two_ends N q a b rates hrates P {v | v.1.val ∈ F} hP t T J
    (by convert hTJ) hJF
    (Schedule.cut t Q n) (Schedule.cut (reverseIndex q t) Q n) hroom'
    ((1 - p / 2) * J.card) ((1 - p / 2) * J.card) ?_ ?_
  · have hfin : (J.card : ℝ) - ((1 - p / 2) * J.card + (1 - p / 2) * J.card) / 2 =
        p / 2 * J.card := by ring
    rw [hfin] at hret
    exact hret
  · intro f hf hfJ hfs
    apply harith.trans
    have hh := hforward hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)) (Equiv.refl _)
      (fun _ => rfl) hQ hqQ hdiv a b hab hsite rates hrates hrate P t J f n R r ρ hg hn (by omega)
      hF hframe hrR (fun c j hj => ⟨hhole c j hj, hJF j hj⟩) hfJ hf hfs
      (fun i x => by convert hbad _ x)
    convert hh using 1
    congr!
  · intro f hf hfJ hfs
    apply harith.trans
    have hh := hback hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)).symm (reverseIndex q)
      (reverseIndex_next) hQ hqQ hdiv
      (a ∘ (finRotate (N + 1)).symm) (b ∘ (finRotate (N + 1)).symm) ?_ ?_
      (rates ∘ (finRotate (N + 1)).symm) (fun j => hrates _) ?_ P (reverseIndex q t) J f n R r ρ
      hg hn (by omega) hF hframe hrR ?_ hfJ hf ?_ ?_
    · convert hh using 1
      congr!
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have hj' : q - 1 - j.val % Q < q := by omega
      have ht := hab ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; exact hj')
      simpa only [Function.comp_apply, hh] using ht
    · intro j hj
      exact hsite _ (reverse_phase_completion hdiv (NeZero.pos q) hqQ j hj)
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have ht := hrate ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; omega)
      simpa only [Function.comp_apply, hh] using ht
    · intro c j hj
      rw [hinv]
      exact ⟨fun h => Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) h (hJP j hj), hJF j hj⟩
    · simp only [hinv, Function.comp_apply]
      exact hfs
    · intro i x
      have he := regularity_reverse (finRotate (N + 1)) a b P rates
        (fun H : Set (Slots (B := B) Λ) => ¬ RegularSlice ch Λ H x R M)
        (reverseIndex q (Schedule.run (reverseIndex q t) (Schedule.cut (reverseIndex q t) Q i.val)))
      have hx := hbad (reverseIndex q (Schedule.run (reverseIndex q t)
        (Schedule.cut (reverseIndex q t) Q i.val))) x
      have hz := he.le.trans (show _ ≤ ρ from by convert hx)
      simp only [Function.comp_apply]
      convert hz

end Coarse

section Pins
attribute [-instance] instDecidableEqFin
@[reducible] local instance pinsDecEq (α : Type*) : DecidableEq α := Classical.decEq α
open OAI.Heisenberg.Schedule OAI.Heisenberg.Cycle OAI.Heisenberg.Pin OAI.Heisenberg.Bootstrap
open HeisenbergDyson.Numerics

variable {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)

private lemma growthConst_nonneg : 0 ≤ growthConst ch := by
  unfold growthConst
  positivity

/-! ### The coarse pin bound at every large scale -/

/-- The bound for the slots that miss the pins, as a bound for the slots outside of the holes. -/
private lemma holeCut_moment {V : Type} [Fintype V] {m : ℕ} (s : Equiv.Perm (Fin m))
    (a b : Fin m → V) (P : Set (Fin m × V)) (rates : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p) (t : Fin m)
    (U : Finset V)
    (h : (∀ j ∈ U, (t, j) ∉ P) →
      (∑ c, if ∀ j ∈ U, (t, j) ∈ Cycle.MissingSet
          (layerHistory s (fun i => Equiv.swap (a i) (b i)) c) P then
        Exposure.layerMass s a b P rates c else 0) ≤ p ^ U.card) :
    (∑ c, Exposure.layerMass s a b P rates c *
      (if ∀ j ∈ U, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) c P t then (1 : ℝ) else 0)) ≤
      p ^ U.card := by
  have hiff : ∀ c j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) c P t ↔
      (t, j) ∈ Cycle.MissingSet (layerHistory s (fun i => Equiv.swap (a i) (b i)) c) P :=
    fun c j => not_not
  simp only [hiff, mul_ite, mul_one, mul_zero]
  by_cases hU : ∀ j ∈ U, (t, j) ∉ P
  · exact h hU
  · push Not at hU
    obtain ⟨j, hj, hjP⟩ := hU
    have hz : ∀ c, ¬ ∀ j ∈ U, (t, j) ∈ Cycle.MissingSet
        (layerHistory s (fun i => Equiv.swap (a i) (b i)) c) P := fun c hc =>
      Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) (hc j hj) hjP
    simp only [hz, ite_false, Finset.sum_const_zero]
    positivity

/-- A set of at most `2 d` slots has slow growth. -/
private lemma growth_of_card {B : Type} {Λ : Finset (ZSite k)} {U : Finset (Slots (B := B) Λ)}
    (hU : U.card ≤ 2 * (k + 1)) :
    localGrowth (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) (growthConst ch) U := by
  intro x h hh
  have h1 : ((U.filter fun v => dist v.1.val x ≤ h).card : ℝ) ≤ (2 * (k + 1) : ℕ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans hU
  have hs : (1 : ℝ) ≤ ch.scale := by exact_mod_cast ch.one_le_scale
  have h2 : ((2 * (k + 1) : ℕ) : ℝ) ≤ growthConst ch :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  exact h1.trans (h2.trans (le_mul_of_one_le_right (growthConst_nonneg ch)
    (Real.one_le_rpow (by linarith) (by norm_num))))

attribute [local irreducible] cutAdmissible localGrowth

/-- The pin bound at one set of pins gives the moment bound of all slices. -/
private lemma moment_of_pins {B : Type} [Fintype B] {Λ : Finset (ZSite k)} {N : ℕ}
    (a b : Fin (N + 1) → Slots (B := B) Λ) (P : Set (Fin (N + 1) × Slots (B := B) Λ))
    (rates : Fin (N + 1) → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ U : Finset (Fin (N + 1) × Slots (B := B) Λ),
      cutAdmissible (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) (growthConst ch) U →
      Disjoint P (U : Set (Fin (N + 1) × Slots (B := B) Λ)) →
      (∑ c, if ∀ j ∈ U, ¬ Return.HasHit
          (LayeredExchange.coinWiring (finRotate (N + 1)) a b c) P j then
        Pin.pinDensity (LayeredExchange.layerWeight rates)
          (LayeredExchange.coinWiring (finRotate (N + 1)) a b) P c else 0) ≤ p ^ U.card)
    (t : Fin (N + 1)) (U : Finset (Slots (B := B) Λ))
    (hU : localGrowth (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) (growthConst ch) U) :
    (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
      (if ∀ j ∈ U, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t
        then (1 : ℝ) else 0)) ≤ p ^ U.card := by
  have h1 := cut_moment_of_induction (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100)
    (growthConst ch) (finRotate (N + 1)) a b P rates p (fun V hV hd => by
      with_reducible convert h V hV hd using 1; congr! 20) t U hU
  have h2 := holeCut_moment (finRotate (N + 1)) a b P rates hp t U (fun hUP => by
    with_reducible convert h1 hUP using 1)
  with_reducible convert h2 using 1; congr! 20

set_option maxHeartbeats 1600000 in
/-- **The coarse pin bound at every large scale**, for sets of slots of slow growth at one time. -/
private theorem coarse_pin (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (w₀ : ℝ)
    (hw₀ : 0 < w₀) :
    ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ), BondPattern C Λ a₀ b₀ w q w₀ →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme C Λ F q a₀ b₀ w r δ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ E) →
          ∀ U : Finset (Fin (N + 1) × Slots (B := B) Λ),
          cutAdmissible (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) (growthConst ch) U →
          Disjoint E (U : Set (Fin (N + 1) × Slots (B := B) Λ)) →
          (∑ c, if ∀ j ∈ U, ¬ Return.HasHit
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b c) E j then
            Pin.pinDensity (LayeredExchange.layerWeight rates)
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b) E c else 0) ≤
            ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ U.card := by
  obtain ⟨M, K, hK, D₀, hD₀, hret⟩ := growth_periodic_return ch hk B (growthConst ch)
    (growthConst_nonneg ch) w₀ hw₀
  obtain ⟨p₀, hp₀, G, hG, hreg⟩ := slice_regularity ch B M
  obtain ⟨r₁, hr₁, hpar⟩ := Sharp.coarse_parameters (k + 1) (by omega) D₀ K (ch.cosets * G) p₀ hK
    (by positivity) hp₀
  refine ⟨r₁, hr₁, ?_⟩
  intro r hr Λ F q _ a₀ b₀ w hpat
  obtain ⟨R, hp, hpp, hR1, hclock, herr⟩ := hpar r hr
  set p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ)) with hpdef
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr₁.trans hr
  have hs : (0 : ℝ) < r := by linarith
  have hDR : D₀ * r ≤ R := by
    refine le_trans ?_ hclock
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : D₀ * 1 ≤ D₀ * (8 * Real.exp 1) := mul_le_mul_of_nonneg_left (by linarith) hD₀
    have h3 := mul_le_mul_of_nonneg_right h2 hs.le
    linarith
  have hDR1 : D₀ ≤ R := (le_mul_of_one_le_right hD₀ hr1).trans hDR
  let ρ : ℝ := G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
    (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))))
  have hpow : (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))) ≤ 1 / (1 + (R : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le
    · linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hρ : ch.cosets * ρ ≤ ch.cosets * G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
      1 / (1 + (R : ℝ))) := by
    dsimp only [ρ]
    rw [mul_assoc]
    gcongr
  filter_upwards [hret p r R ρ hp hs hDR1 hDR (by linarith) Λ F q a₀ b₀ w hpat] with δ hδret
  intro hδ N Q a b rates hsch
  have hret' := hδret hδ N Q a b rates hsch
  obtain ⟨hQ, hqQ, hdiv, hab, hsite, hrates, hrate, hF, hframe, hroom⟩ := hsch
  let E₀ : Set (Fin (N + 1) × Slots (B := B) Λ) := {z | z.2.1.val ∉ F}
  let μ := LayeredExchange.layerWeight rates
  let π := LayeredExchange.coinWiring (finRotate (N + 1)) a b
  have hμ : ∀ c, 0 ≤ μ c := LayeredExchange.layerWeight_nonneg rates hrates
  have hpos : 0 < ∑ c, μ c := by
    have hsum : (∑ c, μ c) = 1 := by
      with_reducible convert LayeredExchange.layerWeight_sum rates using 1
      congr! 20
    rw [hsum]
    norm_num
  have hstable : Stable (lawSymbol μ π) := by
    with_reducible convert LayeredExchange.coinWiring_stable (finRotate (N + 1)) a b rates hrates
      using 1
    congr! 20
  have hh := Pin.finite_pin_induction μ π hμ hpos hstable E₀
    (cutAdmissible (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) (growthConst ch)) p hp.le
    ?_
  · intro E hE U hU hdis
    have hEE : E₀ ⊆ E := fun z hz => hE z hz
    with_reducible convert hh E hEE U hU hdis using 1
    congr! 20
  · intro E hE U hUne hU hdis hIH
    unfold cutAdmissible at hU
    obtain ⟨t, J, rfl, hg⟩ := hU
    have hinj : Function.Injective (fun j : Slots (B := B) Λ => (t, j)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hJpos : J.Nonempty := by simpa only [Finset.image_nonempty] using hUne
    let U := J.image (fun j => (t, j))
    let P := E ∪ (U : Set (Fin (N + 1) × Slots (B := B) Λ))
    have hdis' : Disjoint E (U : Set (Fin (N + 1) × Slots (B := B) Λ)) := by
      with_reducible convert hdis using 1
      congr! 20
    have hJP : ∀ j ∈ J, (t, j) ∈ P := fun j hj =>
      Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hJF : ∀ j ∈ J, j.1.val ∈ F := by
      intro j hj
      by_contra hn
      have he : (t, j) ∈ E := hE hn
      exact Set.disjoint_left.mp hdis' he (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hP : ∀ z, z.2.1.val ∉ F → z ∈ P := fun z hz => Or.inl (hE hz)
    have hTJ : (testPins E U).image Subtype.val = Serial.targetsAt N t J := by
      with_reducible convert image_testPins E U using 1
      · congr! 20
      · unfold Serial.targetsAt U
        congr! 20
    have hmom := moment_of_pins ch a b P rates hp.le fun V hV hv => by
      have hv' : Disjoint (E ∪ ((J.image (fun j => (t, j))) :
          Set (Fin (N + 1) × Slots (B := B) Λ)))
          (V : Set (Fin (N + 1) × Slots (B := B) Λ)) := by
        with_reducible convert hv using 1
      with_reducible convert hIH V hV (by with_reducible convert hv' using 1; congr! 20) using 1
      congr! 20
    have hb : ∀ u x, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
        (if ¬ RegularSlice ch Λ (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
          c P u) x R M then (1 : ℝ) else 0)) ≤ ρ := fun u x =>
      hreg _ (Exposure.layerMass (finRotate (N + 1)) a b P rates) Λ
        (fun c => holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P u) p p
        (layerMass_nonneg _ a b P rates hrates)
        (layerMass_sum _ a b P rates hrates).le hp.le hpp hp.le (hmom u)
        (fun V hV => hmom u V (growth_of_card ch hV)) x R
    have hcount := hret' P hP t (testPins E U) J
      (by with_reducible convert hTJ using 1; congr! 20) hJpos hg hJF hJP
      (fun u x => by with_reducible convert hb u x using 1; congr! 20)
    have hcount' : (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
        returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
          (testPins E U)) ≤ p / 2 * J.card := by
      with_reducible convert hcount using 1; congr! 20
    rw [returnFraction_layer]
    have hfinal : 2 * ((∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
        returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
          (testPins E U)) / U.card) ≤ p := by
      have hcard : U.card = J.card := Finset.card_image_of_injective _ hinj
      rw [hcard]
      have hcardpos : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJpos
      have hdivcount := (div_le_iff₀ hcardpos).mpr hcount'
      linarith
    with_reducible convert hfinal using 1
    congr! 20

/-! ### The sharp bound for few slots -/

/-- The test of the pins at one time, in terms of the layers. -/
private lemma moment_of_test {V : Type} [Fintype V] {m : ℕ} (s : Equiv.Perm (Fin m))
    (a b : Fin m → V) (P : Set (Fin m × V)) (rates : Fin m → ℝ) (t : Fin m) (J : Finset V)
    {y : ℝ} (h : (∑ c, if ∀ i ∈ J.image (fun j => (t, j)), ¬ Return.HasHit
        (LayeredExchange.coinWiring s a b c) P i then
      pinDensity (LayeredExchange.layerWeight rates) (LayeredExchange.coinWiring s a b) P c
        else 0) ≤ y) :
    (∑ c, if ∀ j ∈ J, (t, j) ∈ Cycle.MissingSet
        (layerHistory s (fun i => Equiv.swap (a i) (b i)) c) P then
      Exposure.layerMass s a b P rates c else 0) ≤ y := by
  simpa only [Finset.forall_mem_image, missing_iff_not_hit, layerMass_pinDensity,
    coinWiring_eq_history] using h

include ch in
set_option maxHeartbeats 1600000 in
/-- **The sharp snapshot bound** for at most `2 d` slots at one time. -/
private theorem sharp_pin (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (w₀ : ℝ)
    (hw₀ : 0 < w₀) :
    ∃ G ≥ 0, ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ), BondPattern C Λ a₀ b₀ w q w₀ →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme C Λ F q a₀ b₀ w r δ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ E) →
          ∀ (t : Fin (N + 1)) (J : Finset (Slots (B := B) Λ)), J.card ≤ 2 * (k + 1) →
            (∑ c, Exposure.layerMass (finRotate (N + 1)) a b E rates c *
              (if ∀ j ∈ J, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c E t
                then (1 : ℝ) else 0)) ≤ (G * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ J.card := by
  obtain ⟨M, L, hL, R₀, K₀, hret⟩ := range_periodic_return hk ch B (2 * (k + 1)) w₀ hw₀
  obtain ⟨p₀, hp₀, G, hG, hreg⟩ := slice_regularity ch B M
  obtain ⟨r₂, hr₂, hcoarse⟩ := coarse_pin ch hk B w₀ hw₀
  obtain ⟨H, hH, hhalf⟩ := Sharp.half_pow_le_tau k
  obtain ⟨r₃, hr₃⟩ := eventually_atTop.mp
    ((nat_rpow_tendsto_zero (-(10 / 11 : ℝ)) (by norm_num)).eventually (ge_mem_nhds hp₀))
  obtain ⟨K, hK⟩ := exists_nat_ge (max K₀ 1)
  have hK1 : 1 ≤ K := by exact_mod_cast (le_max_right _ _).trans hK
  let G' : ℝ := 2 * (L * (G * (((K : ℝ) + 1) ^ (k + 1) + 1) + H + 1))
  refine ⟨G', by positivity, max (max r₂ r₃) (max R₀ 4), by omega, ?_⟩
  intro r hr Λ F q _ a₀ b₀ w hpat
  have hrr₂ : r₂ ≤ r := by omega
  have hrr₃ : r₃ ≤ r := by omega
  have hrR₀ : R₀ ≤ r := by omega
  have hr4 : 4 ≤ r := by omega
  have hr4R : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hrpos : (0 : ℝ) < r := by linarith
  have hτ : 0 < tau k r := tau_pos hrpos
  let R : ℕ := K * r
  have hRr : r ≤ R := Nat.le_mul_of_pos_left r hK1
  have hRcast : (R : ℝ) = K * r := by dsimp only [R]; push_cast; ring
  set p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ)) with hpdef
  have hp : 0 < p := Real.rpow_pos_of_pos hrpos _
  have hpp : p ≤ p₀ := hr₃ r hrr₃
  let ρ : ℝ := G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
    (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))))
  have hρ0 : 0 ≤ ρ := by positivity
  have hpow : (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))) ≤ (1 + (R : ℝ)) ^ (-(k + 1 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hρ : ρ ≤ G * (((K : ℝ) + 1) ^ (k + 1) + 1) * tau k r := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hG
    exact (add_le_add le_rfl hpow).trans (Sharp.irregular_le_tau k K r (by omega) hK1)
  filter_upwards [hret r R ρ hr4R
      (by rw [hRcast]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK) hrpos.le)
      (hrR₀.trans hRr) hρ0 Λ F q a₀ b₀ w hpat,
    hcoarse r hrr₂ Λ F q a₀ b₀ w hpat] with δ hδret hδcoarse
  intro hδ N Q a b rates hsch E hE t J hJcard
  have hpins := hδcoarse hδ N Q a b rates hsch
  have hret' := hδret hδ N Q a b rates hsch
  have hrates := hsch.unit
  rcases J.eq_empty_or_nonempty with rfl | hJpos
  · have h1 := (layerMass_sum (finRotate (N + 1)) a b E rates hrates).le
    simpa using h1
  have h0 := holeCut_moment (finRotate (N + 1)) a b E rates
    (p := G' * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) (by positivity) t J fun hJE => ?_
  · with_reducible convert h0 using 1; congr! 20
  let μ := LayeredExchange.layerWeight rates
  let π := LayeredExchange.coinWiring (finRotate (N + 1)) a b
  have hμ : ∀ c, 0 ≤ μ c := LayeredExchange.layerWeight_nonneg rates hrates
  have hpos : 0 < ∑ c, μ c := by
    have hsum : (∑ c, μ c) = 1 := by
      with_reducible convert LayeredExchange.layerWeight_sum rates using 1
      congr! 20
    rw [hsum]
    norm_num
  have hstable : Stable (lawSymbol μ π) := by
    with_reducible convert LayeredExchange.coinWiring_stable (finRotate (N + 1)) a b rates hrates
      using 1
    congr! 20
  have hinj : Function.Injective (fun j : Slots (B := B) Λ => (t, j)) :=
    fun _ _ h => (Prod.mk.inj h).2
  let U := J.image (fun j => (t, j))
  let P := E ∪ (U : Set (Fin (N + 1) × Slots (B := B) Λ))
  have hUne : U.Nonempty := hJpos.image _
  have hcard : U.card = J.card := Finset.card_image_of_injective _ hinj
  have hdis : Disjoint E (U : Set (Fin (N + 1) × Slots (B := B) Λ)) := by
    apply Set.disjoint_left.mpr
    intro z hz hzU
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzU)
    exact hJE j hj hz
  have hJP : ∀ j ∈ J, (t, j) ∈ P := fun j hj => Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hJF : ∀ j ∈ J, j.1.val ∈ F := by
    intro j hj
    by_contra hn
    exact hJE j hj (hE _ hn)
  have hP : ∀ z, z.2.1.val ∉ F → z ∈ P := fun z hz => Or.inl (hE z hz)
  have hTJ : (testPins E U).image Subtype.val = Serial.targetsAt N t J := by
    with_reducible convert image_testPins E U using 1
    · congr! 20
    · unfold Serial.targetsAt U
      congr! 20
  have hmom := moment_of_pins ch a b P rates hp.le (hpins P hP)
  have hb : ∀ u x, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
      (if ¬ RegularSlice ch Λ (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
        c P u) x R M then (1 : ℝ) else 0)) ≤ ρ := fun u x =>
    hreg _ (Exposure.layerMass (finRotate (N + 1)) a b P rates) Λ
      (fun c => holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P u) p p
      (layerMass_nonneg _ a b P rates hrates)
      (layerMass_sum _ a b P rates hrates).le hp.le hpp hp.le (hmom u)
      (fun V hV => hmom u V (growth_of_card ch hV)) x R
  have hcount := hret' P hP t (testPins E U) J
    (by with_reducible convert hTJ using 1; congr! 20) hJcard hJF hJP
    (fun u x => by with_reducible convert hb u x using 1; congr! 20)
  have hcount' : (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
      returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
        (testPins E U)) ≤ L * (ρ + (1 / 2) ^ R + tau k r) := by
    with_reducible convert hcount using 1; congr! 20
  have htest := finite_simultaneous_pin_test μ π hμ hpos hstable E U hUne hdis
  have hlayer := returnFraction_layer (finRotate (N + 1)) a b rates E U
  have hJ1 : (1 : ℝ) ≤ J.card := by exact_mod_cast Finset.card_pos.mpr hJpos
  have hbig : L * (ρ + (1 / 2) ^ R + tau k r) ≤ G' / 2 * tau k r := by
    have e1 := hhalf r R (by omega) hRr
    have e2 : G' / 2 * tau k r = L * (G * (((K : ℝ) + 1) ^ (k + 1) + 1) * tau k r +
        H * tau k r + tau k r) := by dsimp only [G']; ring
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  have hfrac : returnFraction μ π E U ≤ G' / 2 * tau k r := by
    have h0 : 0 ≤ G' / 2 * tau k r := by positivity
    have h1 : returnFraction μ π E U =
        (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
          returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
            (testPins E U)) / J.card := by
      rw [← hcard]
      with_reducible convert hlayer using 1
      congr! 20
    rw [h1, div_le_iff₀ (by linarith)]
    exact (hcount'.trans hbig).trans (le_mul_of_one_le_right h0 hJ1)
  have hfrac0 : 0 ≤ returnFraction μ π E U := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact pinDensity_nonneg μ π hμ hpos _ _
    · exact le_rfl
  have hfinal : (2 * returnFraction μ π E U) ^ U.card ≤
      (G' * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ J.card := by
    have h1 : 2 * returnFraction μ π E U ≤ G' * tau k r := by linarith
    rw [hcard]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hmoment := moment_of_test (finRotate (N + 1)) a b E rates t J
    (y := (G' * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ J.card)
    (by with_reducible convert htest.trans hfinal using 1; congr! 20)
  with_reducible convert hmoment using 1

/-! ### Irregular slices -/

/-- The errors of the counting and of the large clusters, in terms of the radius `R` itself. -/
private lemma slice_error {r R : ℕ} (hr : 1 ≤ r) (hR : 1 ≤ R) {G : ℝ} (hG : 0 ≤ G) :
    (1 + (R : ℝ)) ^ (k + 1) * (G * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ (2 * (k + 1)) +
      (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))) ≤
      (2 ^ (k + 1) * G ^ (2 * (k + 1)) + 1) *
        ((R : ℝ) ^ (k + 1) * (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) + (R : ℝ) ^ (-(4 * (k + 1 : ℝ)))) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : ((r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ (2 * (k + 1)) = (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have h2 : (1 + (R : ℝ)) ^ (k + 1) ≤ 2 ^ (k + 1) * (R : ℝ) ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))) ≤ (R : ℝ) ^ (-(4 * (k + 1 : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set X := (R : ℝ) ^ (k + 1) * (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) with hX
  set Y := (R : ℝ) ^ (-(4 * (k + 1 : ℝ))) with hY
  set A := (2 : ℝ) ^ (k + 1) * G ^ (2 * (k + 1)) with hA
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hA0 : 0 ≤ A := by positivity
  have h4 : (1 + (R : ℝ)) ^ (k + 1) * (G * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ (2 * (k + 1)) ≤
      A * X := by
    rw [mul_pow, h1]
    calc _ ≤ 2 ^ (k + 1) * (R : ℝ) ^ (k + 1) *
          (G ^ (2 * (k + 1)) * (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [hA, hX]; ring
  nlinarith [mul_nonneg hA0 hY0]

set_option maxHeartbeats 1600000 in
/-- The probability of an irregular slice, for one constant `M` of the regularity. -/
private theorem slice_pin (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (w₀ : ℝ)
    (hw₀ : 0 < w₀) (M : ℕ) :
    ∃ G ≥ 0, ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ), BondPattern C Λ a₀ b₀ w q w₀ →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme C Λ F q a₀ b₀ w r δ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ E) →
          ∀ (t : Fin (N + 1)) (x : Fin ch.cosets → Geometry.Site (k + 1)) (R : ℕ), 1 ≤ R →
            (∑ c, Exposure.layerMass (finRotate (N + 1)) a b E rates c *
              (if ¬ RegularSlice ch Λ (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
                c E t) x R M then (1 : ℝ) else 0)) ≤
              G * ((R : ℝ) ^ (k + 1) * (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) +
                (R : ℝ) ^ (-(4 * (k + 1 : ℝ)))) := by
  obtain ⟨G₁, hG₁, r₁, hr₁, hsharp⟩ := sharp_pin ch hk B w₀ hw₀
  obtain ⟨r₂, hr₂, hcoarse⟩ := coarse_pin ch hk B w₀ hw₀
  obtain ⟨p₀, hp₀, G₂, hG₂, hreg⟩ := slice_regularity ch B M
  obtain ⟨r₃, hr₃⟩ := eventually_atTop.mp
    ((nat_rpow_tendsto_zero (-(10 / 11 : ℝ)) (by norm_num)).eventually (ge_mem_nhds hp₀))
  refine ⟨G₂ * (2 ^ (k + 1) * G₁ ^ (2 * (k + 1)) + 1), by positivity, max (max r₁ r₂) r₃, by omega,
    ?_⟩
  intro r hr Λ F q _ a₀ b₀ w hpat
  have hr1 : 1 ≤ r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  filter_upwards [hsharp r (by omega) Λ F q a₀ b₀ w hpat,
    hcoarse r (by omega) Λ F q a₀ b₀ w hpat] with δ hδsharp hδcoarse
  intro hδ N Q a b rates hsch E hE t x R hR
  have hp : 0 < (r : ℝ) ^ (-(10 / 11 : ℝ)) := Real.rpow_pos_of_pos hrpos _
  have hrates := hsch.unit
  have hmom := moment_of_pins ch a b E rates hp.le (hδcoarse hδ N Q a b rates hsch E hE) t
  refine (hreg _ (Exposure.layerMass (finRotate (N + 1)) a b E rates) Λ
    (fun c => holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c E t) _
    (G₁ * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) (layerMass_nonneg _ a b E rates hrates)
    (layerMass_sum _ a b E rates hrates).le hp.le (hr₃ r (by omega)) (by positivity) hmom
    (hδsharp hδ N Q a b rates hsch E hE t) x R).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (slice_error hr1 hR hG₁) hG₂

end Pins

/-! ### The two claims together -/

theorem range_mesh_pin_bound (hk : 2 ≤ k) {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)
    (B : Type) [Fintype B] [Nonempty B] (w₀ : ℝ) (hw₀ : 0 < w₀) (M : ℕ) :
    ∃ G ≥ 0, ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ), BondPattern C Λ a₀ b₀ w q w₀ →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme C Λ F q a₀ b₀ w r δ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ E) →
          (∀ (t : Fin (N + 1)) (J : Finset (Slots (B := B) Λ)), J.card ≤ 2 * (k + 1) →
            (∑ c, Exposure.layerMass (finRotate (N + 1)) a b E rates c *
              (if ∀ j ∈ J, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c E t
                then (1 : ℝ) else 0)) ≤ (G * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ J.card) ∧
          ∀ (t : Fin (N + 1)) (x : Fin ch.cosets → Geometry.Site (k + 1)) (R : ℕ), 1 ≤ R →
            (∑ c, Exposure.layerMass (finRotate (N + 1)) a b E rates c *
              (if ¬ RegularSlice ch Λ (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
                c E t) x R M then (1 : ℝ) else 0)) ≤
              G * ((R : ℝ) ^ (k + 1) * (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) + (R : ℝ) ^ (-(4 * (k + 1 : ℝ)))) := by
  obtain ⟨G₁, hG₁, r₁, hr₁, hsharp⟩ := sharp_pin ch hk B w₀ hw₀
  obtain ⟨G₂, hG₂, r₂, hr₂, hslice⟩ := slice_pin ch hk B w₀ hw₀ M
  refine ⟨G₁ + G₂, by positivity, max r₁ r₂, by omega, ?_⟩
  intro r hr Λ F q _ a₀ b₀ w hpat
  filter_upwards [hsharp r (by omega) Λ F q a₀ b₀ w hpat,
    hslice r (by omega) Λ F q a₀ b₀ w hpat] with δ h1 h2
  intro hδ N Q a b rates hsch E hE
  refine ⟨fun t J hJ => ?_, fun t x R hR => ?_⟩
  · have h3 : (G₁ * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ J.card ≤
        ((G₁ + G₂) * (r : ℝ) ^ (-((k + 1 : ℝ) / 2))) ^ J.card :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
    refine le_trans ?_ ((h1 hδ N Q a b rates hsch E hE t J hJ).trans h3)
    apply le_of_eq
    with_reducible congr! 20
  · have h3 := mul_le_mul_of_nonneg_right (show G₂ ≤ G₁ + G₂ by linarith)
      (show 0 ≤ (R : ℝ) ^ (k + 1) * (r : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) +
        (R : ℝ) ^ (-(4 * (k + 1 : ℝ))) by positivity)
    refine le_trans ?_ ((h2 hδ N Q a b rates hsch E hE t x R hR).trans h3)
    apply le_of_eq
    with_reducible congr! 20

end HeisenbergDyson.Range
