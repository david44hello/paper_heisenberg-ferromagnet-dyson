-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFrame
public import HeisenbergDyson.RangePairing
public import OAI.MathematicalPhysics.Heisenberg.RoutedDissipation

@[expose] public section

/-!
# A tapered flow around a regular anchor

Around a regular anchor the flow of the lattice in one coset, multiplied by a cut-off between the
radii `L / 10` and `L / 5`, is a flow on the torus. It has a source at one site and a small error of
its divergence, spread over the transition region.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular OAI.Heisenberg.RoutedFlow
  OAI.Heisenberg.Flow HeisenbergDyson.Range

private def cutoff (L r : ℝ) : ℝ := max 0 (min 1 (2 - 10 * r / L))

private lemma cutoff_nonneg (L r : ℝ) : 0 ≤ cutoff L r := le_max_left _ _

private lemma cutoff_le_one (L r : ℝ) : cutoff L r ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma cutoff_eq_one {L r : ℝ} (hL : 0 < L) (hr : r ≤ L / 10) : cutoff L r = 1 := by
  unfold cutoff
  have h1 : 1 ≤ 2 - 10 * r / L := by
    have : 10 * r / L ≤ 1 := by rw [div_le_iff₀ hL]; linarith
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma cutoff_eq_zero {L r : ℝ} (hL : 0 < L) (hr : L / 5 ≤ r) : cutoff L r = 0 := by
  unfold cutoff
  have h0 : 2 - 10 * r / L ≤ 0 := by
    have : 2 ≤ 10 * r / L := by rw [le_div_iff₀ hL]; linarith
    linarith
  exact max_eq_left (le_trans (min_le_right _ _) h0)

private lemma clamp_sub_le {a b : ℝ} (h : a ≤ b) :
    max (0 : ℝ) (min 1 b) - max 0 (min 1 a) ≤ b - a := by
  have h1 : min (1 : ℝ) b ≤ min 1 a + (b - a) := by
    rcases le_total (1 : ℝ) a with ha | ha
    · rw [min_eq_left ha]
      have hb : min (1 : ℝ) b ≤ 1 := min_le_left (1 : ℝ) b
      linarith
    · rw [min_eq_right ha]
      have hb : min (1 : ℝ) b ≤ b := min_le_right (1 : ℝ) b
      linarith
  have h2 : max (0 : ℝ) (min 1 b) ≤ max 0 (min 1 a) + (b - a) := by
    refine max_le ?_ ?_
    · have := le_max_left (0 : ℝ) (min 1 a)
      linarith
    · have := le_max_right (0 : ℝ) (min 1 a)
      linarith
  linarith

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  rcases le_total a b with h | h
  · have hle : max (0 : ℝ) (min 1 a) ≤ max 0 (min 1 b) :=
      max_le_max_left 0 (min_le_min_left 1 h)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact clamp_sub_le h
  · have hle : max (0 : ℝ) (min 1 b) ≤ max 0 (min 1 a) :=
      max_le_max_left 0 (min_le_min_left 1 h)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr h)]
    exact clamp_sub_le h

private lemma abs_cutoff_sub_le {L r r' : ℝ} (hL : 0 < L) :
    |cutoff L r - cutoff L r'| ≤ 10 * |r - r'| / L := by
  unfold cutoff
  calc |max (0 : ℝ) (min 1 (2 - 10 * r / L)) - max 0 (min 1 (2 - 10 * r' / L))|
      ≤ |(2 - 10 * r / L) - (2 - 10 * r' / L)| := abs_clamp_sub_le _ _
    _ = |10 * (r' - r) / L| := by congr 1; ring
    _ = 10 * |r' - r| / L := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos hL]
    _ = 10 * |r - r'| / L := by rw [abs_sub_comm]

private lemma rpow_neg_le_of_div_le {a b c κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 ≤ κ)
    (h : a / b ≤ c) : c ^ (-κ) ≤ b ^ κ * a ^ (-κ) := by
  have h1 : c ^ (-κ) ≤ (a / b) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos (div_pos ha hb) h (neg_nonpos.mpr hκ)
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hb), Real.rpow_neg (le_of_lt hb),
    div_inv_eq_mul, mul_comm] at h1
  exact h1

private lemma norm_sub_le_one_of_step {d : ℕ} {x y : Fin d → ℤ} (h : Step x y) :
    ‖x - y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  obtain ⟨j, hj, hne⟩ := h
  intro i
  change ‖x i - y i‖ ≤ 1
  by_cases hi : i = j
  · subst hi
    rcases hj with h1 | h1
    · have : x i - y i = -1 := by omega
      rw [this, norm_neg, norm_one]
    · have : x i - y i = 1 := by omega
      rw [this, norm_one]
  · have : x i - y i = 0 := by have := hne i hi; omega
    rw [this, norm_zero]
    exact zero_le_one

private lemma step_symm_aux {d : ℕ} {w v : Fin d → ℤ} (h : Step w v) : Step v w := by
  obtain ⟨j, hj, hne⟩ := h
  exact ⟨j, hj.symm, fun i hi => (hne i hi).symm⟩

private lemma step_chart_mem_support {d : ℕ} {C : FiniteRangeCoupling d} (ch : Charts C)
    (γ : Fin ch.cosets) {z w : Fin d → ℤ} (h : Step z w) :
    ch.chart γ w - ch.chart γ z ∈ C.support := by
  obtain ⟨j, hj, hne⟩ := h
  rcases hj with h1 | h1
  · have hw : w = z + Pi.single j (1 : ℤ) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [Pi.add_apply, Pi.single_apply, h1]
      · simp [Pi.add_apply, Pi.single_apply, hi, hne i hi]
    rw [hw]
    exact ch.step γ z j
  · have hz : z = w + Pi.single j (1 : ℤ) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [Pi.add_apply, Pi.single_apply, h1]
      · simp [Pi.add_apply, Pi.single_apply, hi, (hne i hi).symm]
    have hmem : ch.chart γ z - ch.chart γ w ∈ C.support := by
      rw [hz]
      exact ch.step γ w j
    rw [← neg_sub (ch.chart γ z) (ch.chart γ w), C.hJ_support, C.hJ_symm, ← C.hJ_support]
    exact hmem

private lemma step_mem_nbrs {d : ℕ} {w v : Fin d → ℤ} (h : Step w v) :
    v ∈ (Finset.univ : Finset (Fin d × Bool)).image
      (fun p => if p.2 then w + Pi.single p.1 (1 : ℤ) else w - Pi.single p.1 (1 : ℤ)) := by
  obtain ⟨j, hj, hne⟩ := h
  rw [Finset.mem_image]
  rcases hj with h1 | h1
  · refine ⟨(j, true), Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp [Pi.add_apply, Pi.single_apply, h1]
    · simp [Pi.add_apply, Pi.single_apply, hi, hne i hi]
  · refine ⟨(j, false), Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp [Pi.sub_apply, Pi.single_apply]; omega
    · simp [Pi.sub_apply, Pi.single_apply, hi, hne i hi]

private lemma sum_darts_fst_le {d : ℕ} {U : Set (Fin d → ℤ)}
    (E₀ : Finset (latticeGraph U).Dart) (D : Finset (Fin d → ℤ))
    (hD : ∀ t ∈ E₀, t.fst ∈ D) (f : (Fin d → ℤ) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ t ∈ E₀, f t.fst ≤ (2 * (d : ℝ)) * ∑ w ∈ D, f w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => t.fst) hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hfib : ∑ t ∈ E₀.filter (fun t => t.fst = w), f t.fst =
      ((E₀.filter (fun t => t.fst = w)).card : ℝ) * f w := by
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hf w)
  have hinj : Set.InjOn (fun t : (latticeGraph U).Dart => t.snd)
      ((E₀.filter (fun t => t.fst = w) : Finset _) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    exact SimpleGraph.Dart.ext t₁ t₂ (Prod.ext (h1.trans h2.symm) h)
  have hsub : (E₀.filter (fun t => t.fst = w)).image (fun t => t.snd) ⊆
      (Finset.univ : Finset (Fin d × Bool)).image
        (fun p => if p.2 then w + Pi.single p.1 (1 : ℤ) else w - Pi.single p.1 (1 : ℤ)) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    have h1 := (Finset.mem_filter.mp ht).2
    exact step_mem_nbrs (h1 ▸ t.adj.1)
  have hcard : (E₀.filter (fun t => t.fst = w)).card ≤ 2 * d := by
    calc (E₀.filter (fun t => t.fst = w)).card
        = ((E₀.filter (fun t => t.fst = w)).image (fun t => t.snd)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin d × Bool)).image
            (fun p => if p.2 then w + Pi.single p.1 (1 : ℤ) else w - Pi.single p.1 (1 : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
      _ = 2 * d := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hcast : ((E₀.filter (fun t => t.fst = w)).card : ℝ) ≤ ((2 * d : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  simpa [Nat.cast_mul] using hcast

private lemma sum_darts_snd_le {d : ℕ} {U : Set (Fin d → ℤ)}
    (E₀ : Finset (latticeGraph U).Dart) (D : Finset (Fin d → ℤ))
    (hD : ∀ t ∈ E₀, t.snd ∈ D) (f : (Fin d → ℤ) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ t ∈ E₀, f t.snd ≤ (2 * (d : ℝ)) * ∑ w ∈ D, f w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => t.snd) hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hfib : ∑ t ∈ E₀.filter (fun t => t.snd = w), f t.snd =
      ((E₀.filter (fun t => t.snd = w)).card : ℝ) * f w := by
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hf w)
  have hinj : Set.InjOn (fun t : (latticeGraph U).Dart => t.fst)
      ((E₀.filter (fun t => t.snd = w) : Finset _) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    exact SimpleGraph.Dart.ext t₁ t₂ (Prod.ext h (h1.trans h2.symm))
  have hsub : (E₀.filter (fun t => t.snd = w)).image (fun t => t.fst) ⊆
      (Finset.univ : Finset (Fin d × Bool)).image
        (fun p => if p.2 then w + Pi.single p.1 (1 : ℤ) else w - Pi.single p.1 (1 : ℤ)) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    have h1 := (Finset.mem_filter.mp ht).2
    exact step_mem_nbrs (step_symm_aux (h1 ▸ t.adj.1))
  have hcard : (E₀.filter (fun t => t.snd = w)).card ≤ 2 * d := by
    calc (E₀.filter (fun t => t.snd = w)).card
        = ((E₀.filter (fun t => t.snd = w)).image (fun t => t.fst)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin d × Bool)).image
            (fun p => if p.2 then w + Pi.single p.1 (1 : ℤ) else w - Pi.single p.1 (1 : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
      _ = 2 * d := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hcast : ((E₀.filter (fun t => t.snd = w)).card : ℝ) ≤ ((2 * d : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  simpa [Nat.cast_mul] using hcast

private def windowFinset {k L : ℕ} {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)
    (γ : Fin ch.cosets) : Finset (Fin (k + 1) → ℤ) :=
  let r : ℕ := Nat.ceil ((ch.scale : ℝ) * ((L : ℝ) / 4 + ‖ch.chart γ (centre ch)‖))
  (ballFinset (k + 1) r (centre ch)).filter (fun w => 4 * ‖ch.chart γ w‖ ≤ (L : ℝ))

private lemma mem_windowFinset {k L : ℕ} {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)
    (γ : Fin ch.cosets) (w : Fin (k + 1) → ℤ) :
    w ∈ windowFinset (L := L) ch γ ↔ 4 * ‖ch.chart γ w‖ ≤ (L : ℝ) := by
  unfold windowFinset
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hw
    refine ⟨?_, hw⟩
    apply (mem_ballFinset ..).mpr
    apply (dist_le_iff_mem_ball ..).mp
    rw [dist_comm, dist_eq_norm]
    have h1 : ‖w - centre ch‖ ≤ (ch.scale : ℝ) * ‖ch.chart γ w - ch.chart γ (centre ch)‖ :=
      ch.le_chart γ w (centre ch)
    have h2 : ‖ch.chart γ w - ch.chart γ (centre ch)‖ ≤
        ‖ch.chart γ w‖ + ‖ch.chart γ (centre ch)‖ := norm_sub_le _ _
    have h3 : (ch.scale : ℝ) * ‖ch.chart γ w - ch.chart γ (centre ch)‖ ≤
        (ch.scale : ℝ) * ((L : ℝ) / 4 + ‖ch.chart γ (centre ch)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith
    have hle : ‖w - centre ch‖ ≤
        (Nat.ceil ((ch.scale : ℝ) * ((L : ℝ) / 4 + ‖ch.chart γ (centre ch)‖)) : ℝ) :=
      le_trans (le_trans h1 h3) (Nat.le_ceil _)
    exact_mod_cast hle

private lemma blockedAt_finite {k L : ℕ} {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)
    {B : Type} (H : Set (TSlots (k + 1) L B)) (y : TorusSite (k + 1) L) (γ : Fin ch.cosets) :
    (blockedAt ch H y γ).Finite :=
  (windowFinset (L := L) ch γ).finite_toSet.subset fun w hw =>
    (mem_windowFinset ch γ w).mpr hw.1

private lemma tapered_flow_of_unitFlow {k L : ℕ} [NeZero L] {C : FiniteRangeCoupling (k + 1)}
    (ch : Charts C) {B : Type} (H : Set (TSlots (k + 1) L B))
    (y : TorusSite (k + 1) L) (γ : Fin ch.cosets) (u : Fin (k + 1) → ℤ)
    (R : ℕ) (B₀ κ : ℝ) (hB₀ : 0 ≤ B₀) (hκ0 : 0 ≤ κ)
    (hLpos : (0 : ℝ) < (L : ℝ))
    (hL20 : 20 * (ch.scale : ℝ) ≤ (L : ℝ))
    (hL40 : (ch.scale : ℝ) * (R : ℝ) + ‖ch.chart γ (centre ch)‖ ≤ (L : ℝ) / 40)
    (huR : dist u (centre ch) ≤ R)
    (J₀ : (latticeGraph (blockedAt ch H y γ)ᶜ).Dart → ℝ)
    (hunit : (graphNetwork (latticeGraph (blockedAt ch H y γ)ᶜ)
      (lattice_neighbor_finite (blockedAt ch H y γ)ᶜ)).UnitFlow J₀ u)
    (hdecay : ∀ t, |J₀ t| ≤ B₀ * (1 + dist t.fst u) ^ (-κ)) :
    ∃ J : TorusSite (k + 1) L × C.support → ℝ,
      (∀ e, J e ≠ 0 → Free H e.1 ∧ Free H (move e.1 e.2.val)) ∧
      (∀ e, |J e| ≤ (B₀ * (ch.scale : ℝ) ^ κ) *
        (1 + dist (pos e.1) (pos (move y (ch.chart γ u)))) ^ (-κ)) ∧
      ∀ g : TorusSite (k + 1) L → ℝ,
        |g (move y (ch.chart γ u)) - ∑ e, J e * (g e.1 - g (move e.1 e.2.val))| ≤
          (B₀ * (40 * (ch.scale : ℝ)) ^ κ * (10 * (ch.scale : ℝ)) * (2 * (k + 1 : ℝ))) *
            (L : ℝ) ^ (-κ - 1) * ∑ x, if Free H x then |g x| else 0 := by
  let Z := blockedAt ch H y γ
  let q : (Fin (k + 1) → ℤ) → (Fin (k + 1) → ℤ) := ch.chart γ
  let P : (Fin (k + 1) → ℤ) → TorusSite (k + 1) L := fun w => move y (q w)
  let σ : ℝ := (ch.scale : ℝ)
  have hσ1 : (1 : ℝ) ≤ σ := by dsimp only [σ]; exact_mod_cast ch.one_le_scale
  have hσ0 : (0 : ℝ) < σ := by linarith
  let χ : (Fin (k + 1) → ℤ) → ℝ := fun w => cutoff (L : ℝ) ‖q w‖
  let D : Finset (Fin (k + 1) → ℤ) := windowFinset (L := L) ch γ
  have hmem_D : ∀ w, w ∈ D ↔ 4 * ‖q w‖ ≤ (L : ℝ) := mem_windowFinset ch γ
  have hq_inj : Function.Injective q := fun w₁ w₂ h =>
    (Prod.mk.inj (ch.bijective.1 (a₁ := (γ, w₁)) (a₂ := (γ, w₂)) h)).2
  have hP_inj : Set.InjOn P (D : Set _) := by
    intro w₁ hw₁ w₂ hw₂ hP
    have h1 : 4 * ‖q w₁‖ ≤ (L : ℝ) := (hmem_D w₁).mp (Finset.mem_coe.mp hw₁)
    have h2 : 4 * ‖q w₂‖ ≤ (L : ℝ) := (hmem_D w₂).mp (Finset.mem_coe.mp hw₂)
    have hlt : ‖q w₁ - q w₂‖ < (L : ℝ) := by
      have htri : ‖q w₁ - q w₂‖ ≤ ‖q w₁‖ + ‖q w₂‖ := norm_sub_le _ _
      linarith
    exact hq_inj (move_inj y hlt hP)
  have hqu : ‖q u‖ ≤ (L : ℝ) / 40 := by
    have h1 : ‖q u‖ ≤ ‖q u - q (centre ch)‖ + ‖q (centre ch)‖ := by
      calc ‖q u‖ = ‖(q u - q (centre ch)) + q (centre ch)‖ := by rw [sub_add_cancel]
        _ ≤ ‖q u - q (centre ch)‖ + ‖q (centre ch)‖ := norm_add_le _ _
    have h2 : ‖q u - q (centre ch)‖ ≤ σ * (R : ℝ) := by
      calc ‖q u - q (centre ch)‖
          ≤ σ * ‖u - centre ch‖ := ch.chart_le γ u (centre ch)
        _ = σ * dist u (centre ch) := by rw [dist_eq_norm]
        _ ≤ σ * (R : ℝ) := mul_le_mul_of_nonneg_left huR (le_of_lt hσ0)
    linarith
  have hχu : χ u = 1 := cutoff_eq_one hLpos (by linarith)
  have hstep_norm : ∀ t : (latticeGraph Zᶜ).Dart, ‖q t.fst - q t.snd‖ ≤ σ := fun t => by
    calc ‖q t.fst - q t.snd‖
        ≤ σ * ‖t.fst - t.snd‖ := ch.chart_le γ t.fst t.snd
      _ ≤ σ * 1 := mul_le_mul_of_nonneg_left (norm_sub_le_one_of_step t.adj.1) (le_of_lt hσ0)
      _ = σ := mul_one σ
  have hE₀_fin : {t : (latticeGraph Zᶜ).Dart | t.fst ∈ D ∧ t.snd ∈ D}.Finite := by
    have hsub : {t : (latticeGraph Zᶜ).Dart | t.fst ∈ D ∧ t.snd ∈ D} ⊆
        (fun t : (latticeGraph Zᶜ).Dart => t.toProd) ⁻¹' ((D ×ˢ D : Finset _) : Set _) := by
      intro t ⟨h1, h2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h1, h2⟩)
    have hpre : ((fun t : (latticeGraph Zᶜ).Dart => t.toProd) ⁻¹'
        ((D ×ˢ D : Finset _) : Set _)).Finite :=
      (D ×ˢ D).finite_toSet.preimage (fun t₁ _ t₂ _ h => SimpleGraph.Dart.ext t₁ t₂ h)
    exact hpre.subset hsub
  let E₀ : Finset (latticeGraph Zᶜ).Dart := hE₀_fin.toFinset
  have hmem_E₀ : ∀ t, t ∈ E₀ ↔ t.fst ∈ D ∧ t.snd ∈ D := fun t => by simp [E₀]
  have hdart_free : ∀ t ∈ E₀, Free H (P t.fst) ∧ Free H (P t.snd) := by
    intro t ht
    obtain ⟨h1, h2⟩ := (hmem_E₀ t).mp ht
    constructor
    · by_contra hnf
      exact t.adj.2.1 ⟨(hmem_D t.fst).mp h1, hnf⟩
    · by_contra hnf
      exact t.adj.2.2 ⟨(hmem_D t.snd).mp h2, hnf⟩
  have hdart_mem_E₀ : ∀ t : (latticeGraph Zᶜ).Dart, χ t.fst ≠ 0 ∨ χ t.snd ≠ 0 → t ∈ E₀ := by
    intro t hχ_ne
    rw [hmem_E₀, hmem_D, hmem_D]
    have hsn := hstep_norm t
    rcases hχ_ne with h1 | h2
    · have hlt : ‖q t.fst‖ < (L : ℝ) / 5 := lt_of_not_ge (fun hge => h1 (cutoff_eq_zero hLpos hge))
      have htri : ‖q t.snd‖ - ‖q t.fst‖ ≤ ‖q t.snd - q t.fst‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at htri
      exact ⟨by linarith, by linarith⟩
    · have hlt : ‖q t.snd‖ < (L : ℝ) / 5 := lt_of_not_ge (fun hge => h2 (cutoff_eq_zero hLpos hge))
      have htri : ‖q t.fst‖ - ‖q t.snd‖ ≤ ‖q t.fst - q t.snd‖ := norm_sub_norm_le _ _
      exact ⟨by linarith, by linarith⟩
  have hdart_uniq : ∀ t₁ ∈ E₀, ∀ t₂ ∈ E₀,
      P t₁.fst = P t₂.fst → q t₁.snd - q t₁.fst = q t₂.snd - q t₂.fst → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hp hqd
    have hfst : t₁.fst = t₂.fst :=
      hP_inj ((hmem_E₀ t₁).mp ht₁).1 ((hmem_E₀ t₂).mp ht₂).1 hp
    have hq_snd : q t₁.snd = q t₂.snd := by
      have hsub : q t₁.snd - q t₂.fst = q t₂.snd - q t₂.fst := by
        rw [hfst] at hqd
        exact hqd
      calc q t₁.snd = (q t₁.snd - q t₂.fst) + q t₂.fst := (sub_add_cancel _ _).symm
        _ = (q t₂.snd - q t₂.fst) + q t₂.fst := by rw [hsub]
        _ = q t₂.snd := sub_add_cancel _ _
    exact SimpleGraph.Dart.ext t₁ t₂ (Prod.ext hfst (hq_inj hq_snd))
  let J : TorusSite (k + 1) L × C.support → ℝ := fun e =>
    ∑ t ∈ E₀, if P t.fst = e.1 ∧ q t.snd - q t.fst = e.2.val then
      ((χ t.fst + χ t.snd) / 2) * J₀ t else 0
  refine ⟨J, ?_, ?_, ?_⟩
  · intro e hne
    have hex : ∃ t ∈ E₀, P t.fst = e.1 ∧ q t.snd - q t.fst = e.2.val := by
      by_contra h
      apply hne
      dsimp only [J]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [if_neg]
      intro hc
      exact h ⟨t, ht, hc⟩
    obtain ⟨t, ht, ht1, ht2⟩ := hex
    have hmove : move e.1 e.2.val = P t.snd := by
      rw [← ht1, ← ht2]
      simp only [P, move_add, add_sub_cancel]
    rw [hmove, ← ht1]
    exact hdart_free t ht
  · intro e
    by_cases hex : ∃ t ∈ E₀, P t.fst = e.1 ∧ q t.snd - q t.fst = e.2.val
    · obtain ⟨t, ht, ht1, ht2⟩ := hex
      have hJe : J e = ((χ t.fst + χ t.snd) / 2) * J₀ t := by
        dsimp only [J]
        rw [Finset.sum_eq_single t]
        · simp [ht1, ht2]
        · intro t' ht' hne
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hne (hdart_uniq t' ht' t ht (h1.trans ht1.symm) (h2.trans ht2.symm))
        · intro htnot
          exact absurd ht htnot
      have hχ_bound : 0 ≤ (χ t.fst + χ t.snd) / 2 ∧ (χ t.fst + χ t.snd) / 2 ≤ 1 := by
        have h1 := cutoff_nonneg (L : ℝ) ‖q t.fst‖
        have h2 := cutoff_nonneg (L : ℝ) ‖q t.snd‖
        have h3 := cutoff_le_one (L : ℝ) ‖q t.fst‖
        have h4 := cutoff_le_one (L : ℝ) ‖q t.snd‖
        exact ⟨by linarith, by linarith⟩
      have hJe_le : |J e| ≤ |J₀ t| := by
        rw [hJe, abs_mul, abs_of_nonneg hχ_bound.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hχ_bound.2
      have hdist_cmp : (1 + dist (pos e.1) (pos (P u))) / σ ≤ 1 + dist t.fst u := by
        rw [div_le_iff₀ hσ0, ← ht1]
        have h1 : dist (pos (P t.fst)) (pos (P u)) ≤ ‖q t.fst - q u‖ :=
          dist_move_le y (q t.fst) (q u)
        have h2 : ‖q t.fst - q u‖ ≤ σ * dist t.fst u := by
          rw [dist_eq_norm]; exact ch.chart_le γ t.fst u
        have h3 : (1 + dist t.fst u) * σ = σ + σ * dist t.fst u := by ring
        linarith
      have hpos_lhs : 0 < 1 + dist (pos e.1) (pos (P u)) := by
        linarith [dist_nonneg (x := pos e.1) (y := pos (P u))]
      calc |J e|
          ≤ |J₀ t| := hJe_le
        _ ≤ B₀ * (1 + dist t.fst u) ^ (-κ) := hdecay t
        _ ≤ B₀ * (σ ^ κ * (1 + dist (pos e.1) (pos (P u))) ^ (-κ)) :=
            mul_le_mul_of_nonneg_left
              (rpow_neg_le_of_div_le hpos_lhs hσ0 hκ0 hdist_cmp) hB₀
        _ = (B₀ * σ ^ κ) * (1 + dist (pos e.1) (pos (P u))) ^ (-κ) := by ring
    · have hJe0 : J e = 0 := by
        dsimp only [J]
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [if_neg]
        intro hc
        exact hex ⟨t, ht, hc⟩
      rw [hJe0, abs_zero]
      exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [dist_nonneg (x := pos e.1) (y := pos (P u))]) _)
  · intro g
    let G : (Fin (k + 1) → ℤ) →₀ ℝ :=
      Finsupp.ofSupportFinite (fun w => χ w * g (P w)) (by
        apply D.finite_toSet.subset
        intro w hw
        by_contra hnotD
        apply hw
        have hgt : (L : ℝ) < 4 * ‖q w‖ := not_le.mp (fun h => hnotD ((hmem_D w).mpr h))
        have hχ0 : χ w = 0 := cutoff_eq_zero hLpos (by linarith)
        simp [hχ0])
    let N := graphNetwork (latticeGraph Zᶜ) (lattice_neighbor_finite Zᶜ)
    have hpair : N.pairing J₀ G = G u := by
      have h := N.pairing_injections (I := Unit) (fun _ => (1 : ℝ)) (fun _ => u)
        (fun _ => J₀) (fun _ _ => hunit) G
      simpa using h
    have hgrad_mem : ∀ t : (latticeGraph Zᶜ).Dart, N.gradient G t ≠ 0 → t ∈ E₀ := by
      intro t ht
      have hχ_ne : χ t.fst ≠ 0 ∨ χ t.snd ≠ 0 := by
        by_cases h1 : χ t.fst = 0
        · by_cases h2 : χ t.snd = 0
          · exfalso
            apply ht
            change χ t.fst * g (P t.fst) - χ t.snd * g (P t.snd) = 0
            rw [h1, h2]; ring
          · exact Or.inr h2
        · exact Or.inl h1
      exact hdart_mem_E₀ t hχ_ne
    have hpair_sum : N.pairing J₀ G = ∑ t ∈ E₀, J₀ t * N.gradient G t :=
      N.pairing_eq_sum J₀ G E₀ hgrad_mem
    have hsum_J : ∑ e : TorusSite (k + 1) L × C.support, J e * (g e.1 - g (move e.1 e.2.val)) =
        ∑ t ∈ E₀, (((χ t.fst + χ t.snd) / 2) * J₀ t) * (g (P t.fst) - g (P t.snd)) := by
      dsimp only [J]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hs : q t.snd - q t.fst ∈ C.support := step_chart_mem_support ch γ t.adj.1
      let e₀ : TorusSite (k + 1) L × C.support := (P t.fst, ⟨q t.snd - q t.fst, hs⟩)
      rw [Finset.sum_eq_single e₀]
      · rw [if_pos ⟨rfl, rfl⟩]
        have hmove : move (P t.fst) (q t.snd - q t.fst) = P t.snd := by
          simp only [P, move_add, add_sub_cancel]
        change (((χ t.fst + χ t.snd) / 2) * J₀ t) *
          (g (P t.fst) - g (move (P t.fst) (q t.snd - q t.fst))) = _
        rw [hmove]
      · intro e _ hne
        rw [ite_mul, zero_mul, if_neg]
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h1.symm (Subtype.ext h2.symm))
      · intro hnot
        exact absurd (Finset.mem_univ e₀) hnot
    have hdiff : g (P u) - ∑ e : TorusSite (k + 1) L × C.support,
        J e * (g e.1 - g (move e.1 e.2.val)) =
        ∑ t ∈ E₀, J₀ t * ((χ t.fst - χ t.snd) * ((g (P t.fst) + g (P t.snd)) / 2)) := by
      have hGu : g (P u) = G u := by
        change g (P u) = χ u * g (P u)
        rw [hχu, one_mul]
      rw [hGu, ← hpair, hpair_sum, hsum_J, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      change J₀ t * (χ t.fst * g (P t.fst) - χ t.snd * g (P t.snd)) -
        (((χ t.fst + χ t.snd) / 2) * J₀ t) * (g (P t.fst) - g (P t.snd)) =
        J₀ t * ((χ t.fst - χ t.snd) * ((g (P t.fst) + g (P t.snd)) / 2))
      ring
    have hLpow : (L : ℝ) ^ (-κ) * (L : ℝ) ^ (-1 : ℝ) = (L : ℝ) ^ (-κ - 1) := by
      rw [← Real.rpow_add hLpos]; congr 1
    have hterm_le : ∀ t ∈ E₀,
        |J₀ t * ((χ t.fst - χ t.snd) * ((g (P t.fst) + g (P t.snd)) / 2))| ≤
          ((B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1)) *
            ((|g (P t.fst)| + |g (P t.snd)|) / 2) := by
      intro t _
      by_cases heq : χ t.fst = χ t.snd
      · rw [heq, sub_self, zero_mul, mul_zero, abs_zero]
        positivity
      · have hsn := hstep_norm t
        have hfar : (L : ℝ) / 20 ≤ ‖q t.fst‖ := by
          by_cases h1 : (L : ℝ) / 10 < ‖q t.fst‖
          · linarith
          · have h2 : (L : ℝ) / 10 < ‖q t.snd‖ := by
              by_contra h2
              apply heq
              dsimp only [χ]
              rw [cutoff_eq_one hLpos (not_lt.mp h1), cutoff_eq_one hLpos (not_lt.mp h2)]
            have htri : ‖q t.snd‖ - ‖q t.fst‖ ≤ ‖q t.snd - q t.fst‖ := norm_sub_norm_le _ _
            rw [norm_sub_rev] at htri
            linarith
        have hdist : (L : ℝ) / (40 * σ) ≤ 1 + dist t.fst u := by
          have htri : ‖q t.fst‖ - ‖q u‖ ≤ ‖q t.fst - q u‖ := norm_sub_norm_le _ _
          have hch : ‖q t.fst - q u‖ ≤ σ * dist t.fst u := by
            rw [dist_eq_norm]; exact ch.chart_le γ t.fst u
          have h40 : (L : ℝ) / 40 ≤ σ * dist t.fst u := by linarith
          rw [div_le_iff₀ (by positivity)]
          calc (L : ℝ) ≤ 40 * (σ * dist t.fst u) := by linarith
            _ ≤ 40 * σ + 40 * (σ * dist t.fst u) := by linarith
            _ = (1 + dist t.fst u) * (40 * σ) := by ring
        have hJ₀_far : |J₀ t| ≤ B₀ * (40 * σ) ^ κ * (L : ℝ) ^ (-κ) := by
          calc |J₀ t|
              ≤ B₀ * (1 + dist t.fst u) ^ (-κ) := hdecay t
            _ ≤ B₀ * ((40 * σ) ^ κ * (L : ℝ) ^ (-κ)) :=
                mul_le_mul_of_nonneg_left
                  (rpow_neg_le_of_div_le hLpos (by positivity) hκ0 hdist) hB₀
            _ = B₀ * (40 * σ) ^ κ * (L : ℝ) ^ (-κ) := by ring
        have hχ_lip : |χ t.fst - χ t.snd| ≤ (10 * σ) * (L : ℝ) ^ (-1 : ℝ) := by
          calc |χ t.fst - χ t.snd|
              ≤ 10 * |‖q t.fst‖ - ‖q t.snd‖| / (L : ℝ) := abs_cutoff_sub_le hLpos
            _ ≤ 10 * σ / (L : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hLpos)
                exact mul_le_mul_of_nonneg_left
                  (le_trans (abs_norm_sub_norm_le _ _) hsn) (by norm_num)
            _ = (10 * σ) * (L : ℝ) ^ (-1 : ℝ) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv]
        have hprod_le : |J₀ t| * |χ t.fst - χ t.snd| ≤
            (B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1) := by
          calc |J₀ t| * |χ t.fst - χ t.snd|
              ≤ (B₀ * (40 * σ) ^ κ * (L : ℝ) ^ (-κ)) * ((10 * σ) * (L : ℝ) ^ (-1 : ℝ)) :=
                mul_le_mul hJ₀_far hχ_lip (abs_nonneg _) (by positivity)
            _ = (B₀ * (40 * σ) ^ κ * (10 * σ)) * ((L : ℝ) ^ (-κ) * (L : ℝ) ^ (-1 : ℝ)) := by ring
            _ = (B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1) := by rw [hLpow]
        calc |J₀ t * ((χ t.fst - χ t.snd) * ((g (P t.fst) + g (P t.snd)) / 2))|
            = (|J₀ t| * |χ t.fst - χ t.snd|) * |(g (P t.fst) + g (P t.snd)) / 2| := by
                rw [abs_mul, abs_mul, mul_assoc]
          _ ≤ ((B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1)) *
                ((|g (P t.fst)| + |g (P t.snd)|) / 2) := by
                refine mul_le_mul hprod_le ?_ (abs_nonneg _) (by positivity)
                rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    have hsum_abs : ∑ t ∈ E₀, (|g (P t.fst)| + |g (P t.snd)|) / 2 ≤
        (2 * (k + 1 : ℝ)) * ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0 := by
      let f : (Fin (k + 1) → ℤ) → ℝ := fun w => if Free H (P w) then |g (P w)| else 0
      have hf : ∀ w, 0 ≤ f w := fun w => by dsimp [f]; split_ifs <;> positivity
      have hfst_eq : ∑ t ∈ E₀, |g (P t.fst)| = ∑ t ∈ E₀, f t.fst :=
        Finset.sum_congr rfl fun t ht => by dsimp [f]; rw [if_pos (hdart_free t ht).1]
      have hsnd_eq : ∑ t ∈ E₀, |g (P t.snd)| = ∑ t ∈ E₀, f t.snd :=
        Finset.sum_congr rfl fun t ht => by dsimp [f]; rw [if_pos (hdart_free t ht).2]
      have h1 : ∑ t ∈ E₀, f t.fst ≤ (2 * (k + 1 : ℝ)) * ∑ w ∈ D, f w := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          sum_darts_fst_le E₀ D (fun t ht => ((hmem_E₀ t).mp ht).1) f hf
      have h2 : ∑ t ∈ E₀, f t.snd ≤ (2 * (k + 1 : ℝ)) * ∑ w ∈ D, f w := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          sum_darts_snd_le E₀ D (fun t ht => ((hmem_E₀ t).mp ht).2) f hf
      have hD_le : ∑ w ∈ D, f w ≤ ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0 := by
        rw [← Finset.sum_image (f := fun x => if Free H x then |g x| else 0) (g := P) hP_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => by split_ifs <;> positivity
      have hsplit : ∑ t ∈ E₀, (|g (P t.fst)| + |g (P t.snd)|) / 2 =
          ((∑ t ∈ E₀, |g (P t.fst)|) + ∑ t ∈ E₀, |g (P t.snd)|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [hsplit, hfst_eq, hsnd_eq]
      have hmul_le : (2 * (k + 1 : ℝ)) * ∑ w ∈ D, f w ≤
          (2 * (k + 1 : ℝ)) * ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0 :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      linarith
    rw [hdiff]
    calc |∑ t ∈ E₀, J₀ t * ((χ t.fst - χ t.snd) * ((g (P t.fst) + g (P t.snd)) / 2))|
        ≤ ∑ t ∈ E₀, |J₀ t * ((χ t.fst - χ t.snd) * ((g (P t.fst) + g (P t.snd)) / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ E₀, ((B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1)) *
            ((|g (P t.fst)| + |g (P t.snd)|) / 2) :=
          Finset.sum_le_sum fun t ht => hterm_le t ht
      _ = ((B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1)) *
            ∑ t ∈ E₀, (|g (P t.fst)| + |g (P t.snd)|) / 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((B₀ * (40 * σ) ^ κ * (10 * σ)) * (L : ℝ) ^ (-κ - 1)) *
            ((2 * (k + 1 : ℝ)) * ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = (B₀ * (40 * σ) ^ κ * (10 * σ) * (2 * (k + 1 : ℝ))) * (L : ℝ) ^ (-κ - 1) *
            ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0 := by ring

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

/-- **The tapered flow.** An edge is a pair of a site `x` and a vector `s` of the support, it leads
from `x` to `move x s`. -/
theorem tapered_flow (hk : 2 ≤ k) (ch : Charts C) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ R : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (B : Type) [Fintype B]
      (H : Set (TSlots (k + 1) L B)) (y : TorusSite (k + 1) L) (γ : Fin ch.cosets)
      (u : Fin (k + 1) → ℤ),
      Regular (blockedAt ch H y γ) (centre ch) R M (1 / (100 * (k + 1 : ℝ))) →
      dist u (centre ch) ≤ R → u ∉ blockedAt ch H y γ →
      ∃ J : TorusSite (k + 1) L × C.support → ℝ,
        (∀ e, J e ≠ 0 → Free H e.1 ∧ Free H (move e.1 e.2.val)) ∧
        (∀ e, |J e| ≤ K * (1 + dist (pos e.1) (pos (move y (ch.chart γ u)))) ^
          (-((k : ℝ) - 1 / 100))) ∧
        ∀ g : TorusSite (k + 1) L → ℝ,
          |g (move y (ch.chart γ u)) - ∑ e, J e * (g e.1 - g (move e.1 e.2.val))| ≤
            K * (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) * ∑ x, if Free H x then |g x| else 0 := by
  let ν : ℝ := 1 / (100 * (k + 1 : ℝ))
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hν0 : 0 ≤ ν := by dsimp [ν]; positivity
  have hν1 : ν < 1 := by dsimp [ν]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hprod : (k + 1 : ℝ) * ν = 1 / 100 := by dsimp [ν]; field_simp
  let κ : ℝ := (k : ℝ) - 1 / 100
  have hκ0 : 0 ≤ κ := by dsimp [κ]; linarith
  have hκ_eq : (k : ℝ) - (k + 1 : ℝ) * ν = κ := by dsimp [κ]; rw [hprod]
  have hκ_neg : (k + 1 : ℝ) * ν - (k : ℝ) = -κ := by dsimp [κ]; rw [hprod]; ring
  obtain ⟨M₀, B₀, hB₀, hflow⟩ :=
    connected_envelope (k := k) (by omega) ν (16 * (k + 1 : ℝ) + 2) hν0 hν1
      (by rw [hκ_eq]; exact hκ0) (by positivity)
  let M : ℕ := max M₀ (8 * (2 * (k + 1)))
  let σ : ℝ := (ch.scale : ℝ)
  have hσ1 : (1 : ℝ) ≤ σ := by dsimp only [σ]; exact_mod_cast ch.one_le_scale
  have hσ0 : (0 : ℝ) < σ := by linarith
  let K : ℝ := B₀ * σ ^ κ + B₀ * (40 * σ) ^ κ * (10 * σ) * (2 * (k + 1 : ℝ))
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  let c₁ : ℝ := ∑ γ' : Fin ch.cosets, ‖ch.chart γ' (centre ch)‖
  refine ⟨M, K, hK0, fun R => ?_⟩
  refine Filter.eventually_atTop.mpr
    ⟨max 1 (max (Nat.ceil (20 * σ)) (Nat.ceil (40 * (σ * (R : ℝ) + c₁)))), ?_⟩
  intro L hL _ B _ H y γ u hreg huR huZ
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
  have hL20 : 20 * σ ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hγc : ‖ch.chart γ (centre ch)‖ ≤ c₁ := by
    dsimp only [c₁]
    exact Finset.single_le_sum (f := fun γ' : Fin ch.cosets => ‖ch.chart γ' (centre ch)‖)
      (fun γ' _ => norm_nonneg _) (Finset.mem_univ γ)
  have hL40_mul : 40 * (σ * (R : ℝ) + c₁) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  have hL40 : σ * (R : ℝ) + ‖ch.chart γ (centre ch)‖ ≤ (L : ℝ) / 40 := by linarith
  let Z := blockedAt ch H y γ
  have hZ : Z.Finite := blockedAt_finite ch H y γ
  have huB : u ∈ Ball (R : ℤ) (centre ch) := (dist_le_iff_mem_ball ..).mp (by rwa [dist_comm])
  have hu11 : u ∈ Ball (11 * R : ℕ) (centre ch) := ball_mono (by omega) _ huB
  have hreg₀ := regular_mono_M Z (centre ch) R M₀ M ν (le_max_left ..) hreg
  have henv := regular_component_envelope (by omega : 1 ≤ k + 1) Z hZ (centre ch) u R M
    (le_max_right ..) ν hν0 hν1 huB hreg
  obtain ⟨J₀, hunit, hdecay⟩ := hflow Z hZ u huZ (hreg₀.1 _ hu11)
    (by simpa only [Nat.cast_add, Nat.cast_one] using henv)
  have hdecay' : ∀ t, |J₀ t| ≤ B₀ * (1 + dist t.fst u) ^ (-κ) := by
    simpa only [hκ_neg] using hdecay
  obtain ⟨J, hfree, hJ_decay, hJ_pair⟩ :=
    tapered_flow_of_unitFlow ch H y γ u R B₀ κ hB₀ hκ0 hLpos hL20 hL40 huR J₀ hunit hdecay'
  refine ⟨J, hfree, fun e => ?_, fun g => ?_⟩
  · refine le_trans (hJ_decay e) ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg
        (by linarith [dist_nonneg (x := pos e.1) (y := pos (move y (ch.chart γ u)))]) _)
    have : 0 ≤ B₀ * (40 * σ) ^ κ * (10 * σ) * (2 * (k + 1 : ℝ)) := by positivity
    dsimp only [K]
    linarith
  · refine le_trans (hJ_pair g) ?_
    have hsum_nonneg : 0 ≤ ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
    refine mul_le_mul_of_nonneg_right ?_ hsum_nonneg
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hLpos) _)
    have : 0 ≤ B₀ * σ ^ κ := by positivity
    dsimp only [K]
    linarith

end HeisenbergDyson.Torus
