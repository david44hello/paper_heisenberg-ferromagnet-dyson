-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFlow

@[expose] public section

/-!
# The pairing bound on the torus

Masses near the anchors of a sparse family, paired with a function on the slots: apart from irregular
anchors, mass far from the anchors and a small multiple of the norm, the pairing is bounded by the
square root of the energy.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular OAI.Heisenberg.RoutedFlow
  OAI.Heisenberg.Flow HeisenbergDyson.Range

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

/-! ### Maxima over the available real slots -/

private def pairAvailable {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (x : TorusSite d L) : Finset B :=
  Finset.univ.filter fun b => (x, Sum.inl b) ∈ H

private def pairMaximum {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (v : EuclideanSpace ℝ (TSlots d L B))
    (x : TorusSite d L) : ℝ :=
  SlotMaximum.value (pairAvailable H x) (fun b => v.ofLp (x, Sum.inl b))

private lemma pairAvailable_nonempty_iff {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (x : TorusSite d L) :
    (pairAvailable H x).Nonempty ↔ Free H x := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (Finset.mem_filter.mp hb).2⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩

private lemma pairMaximum_nonneg {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (v : EuclideanSpace ℝ (TSlots d L B))
    (hv : ∀ j, 0 ≤ v.ofLp j) (x : TorusSite d L) :
    0 ≤ pairMaximum H v x := by
  exact SlotMaximum.nonneg (pairAvailable H x)
    (fun b => v.ofLp (x, Sum.inl b)) (fun b _ => hv _)

private lemma pairMaximum_le_one {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (v : EuclideanSpace ℝ (TSlots d L B))
    (hv : ∀ j, v.ofLp j ≤ 1) (x : TorusSite d L) :
    pairMaximum H v x ≤ 1 := by
  unfold pairMaximum
  by_cases hs : (pairAvailable H x).Nonempty
  · obtain ⟨b, hb, he⟩ := SlotMaximum.attained hs
      (fun b => v.ofLp (x, Sum.inl b))
    rw [he]
    exact hv _
  · simp [SlotMaximum.value, hs]

private lemma real_le_pairMaximum {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (v : EuclideanSpace ℝ (TSlots d L B))
    {j : TSlots d L B} (hj : j ∈ H) (hr : j ∈ realSlots d L B) :
    v.ofLp j ≤ pairMaximum H v j.1 := by
  rcases j with ⟨x, c⟩
  rcases hr with ⟨b, hb⟩
  change c = Sum.inl b at hb
  subst c
  exact SlotMaximum.dominates (pairAvailable H x)
    (fun b => v.ofLp (x, Sum.inl b))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hj⟩)

private lemma pairMaximum_sq_le_sum {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (v : EuclideanSpace ℝ (TSlots d L B))
    (x : TorusSite d L) :
    pairMaximum H v x ^ 2 ≤ ∑ b : B, v.ofLp (x, Sum.inl b) ^ 2 := by
  unfold pairMaximum
  by_cases hs : (pairAvailable H x).Nonempty
  · obtain ⟨b, hb, he⟩ := SlotMaximum.attained hs
      (fun b => v.ofLp (x, Sum.inl b))
    rw [he]
    exact Finset.single_le_sum (fun c _ => sq_nonneg (v.ofLp (x, Sum.inl c)))
      (Finset.mem_univ b)
  · have hsum : 0 ≤ ∑ b : B, v.ofLp (x, Sum.inl b) ^ 2 :=
      Finset.sum_nonneg (fun b _ => sq_nonneg _)
    simpa [SlotMaximum.value, hs] using hsum

private lemma pairMaximum_sum_sq_le_norm_sq {d L : ℕ} [NeZero L]
    {B : Type} [Fintype B] (H : Set (TSlots d L B))
    (v : EuclideanSpace ℝ (TSlots d L B)) :
    (∑ x : TorusSite d L, pairMaximum H v x ^ 2) ≤ ‖v‖ ^ 2 := by
  calc
    (∑ x : TorusSite d L, pairMaximum H v x ^ 2) ≤
        ∑ x : TorusSite d L, ∑ b : B, v.ofLp (x, Sum.inl b) ^ 2 :=
      Finset.sum_le_sum (fun x _ => pairMaximum_sq_le_sum H v x)
    _ ≤ ∑ j : TSlots d L B, v.ofLp j ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro x _
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg (fun b _ => sq_nonneg (v.ofLp (x, Sum.inr b))))
    _ = ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm

private lemma pairMaximum_edge_sq_le {d L : ℕ} {B : Type} [Fintype B]
    (H : Set (TSlots d L B)) (v : EuclideanSpace ℝ (TSlots d L B))
    (x z : TorusSite d L) (hx : Free H x) (hz : Free H z) :
    (pairMaximum H v x - pairMaximum H v z) ^ 2 ≤
      ∑ b : B, ∑ b' : B,
        if (x, Sum.inl b) ∈ H ∧ (z, Sum.inl b') ∈ H then
          (v.ofLp (x, Sum.inl b) - v.ofLp (z, Sum.inl b')) ^ 2 else 0 := by
  calc
    (pairMaximum H v x - pairMaximum H v z) ^ 2 ≤
        ∑ b ∈ pairAvailable H x, ∑ b' ∈ pairAvailable H z,
          (v.ofLp (x, Sum.inl b) - v.ofLp (z, Sum.inl b')) ^ 2 :=
      SlotMaximum.edge_energy (pairAvailable H x) (pairAvailable H z)
        ((pairAvailable_nonempty_iff H x).2 hx)
        ((pairAvailable_nonempty_iff H z).2 hz)
        (fun b => v.ofLp (x, Sum.inl b)) (fun b => v.ofLp (z, Sum.inl b))
    _ = _ := by
      simp only [pairAvailable, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : (x, Sum.inl b) ∈ H <;> simp [hb]

/-! ### Selecting the regular, near, nonzero mass -/

private def pairMass {I V : Type} (P : I → Prop) (N : I → V → Prop)
    (μ : V → I → ℝ) (i : I) (j : V) : ℝ :=
  if P i ∧ N i j ∧ μ j i ≠ 0 then μ j i else 0

private lemma pairMass_nonneg {I V : Type} (P : I → Prop) (N : I → V → Prop)
    (μ : V → I → ℝ) (hμ : ∀ j i, 0 ≤ μ j i) (i : I) (j : V) :
    0 ≤ pairMass P N μ i j := by
  unfold pairMass
  split_ifs
  · exact hμ j i
  · exact le_rfl

private lemma pairMass_le {I V : Type} (P : I → Prop) (N : I → V → Prop)
    (μ : V → I → ℝ) (hμ : ∀ j i, 0 ≤ μ j i) (i : I) (j : V) :
    pairMass P N μ i j ≤ μ j i := by
  unfold pairMass
  split_ifs
  · exact le_rfl
  · exact hμ j i

private lemma pairMass_sum_le_one {I V : Type} [Fintype V]
    (P : I → Prop) (N : I → V → Prop) (μ : V → I → ℝ)
    (hμ : ∀ j i, 0 ≤ μ j i) (hmass : ∀ i, ∑ j, μ j i ≤ 1) (i : I) :
    ∑ j, pairMass P N μ i j ≤ 1 := by
  exact (Finset.sum_le_sum (fun j _ => pairMass_le P N μ hμ i j)).trans (hmass i)

private lemma pairMass_conditions {I V : Type} (P : I → Prop) (N : I → V → Prop)
    (μ : V → I → ℝ) {i : I} {j : V} (h : pairMass P N μ i j ≠ 0) :
    P i ∧ N i j ∧ μ j i ≠ 0 := by
  by_contra hn
  exact h (by simp [pairMass, hn])

private lemma pairMass_pairing_le {d L : ℕ} [NeZero L]
    {I B : Type} [Fintype I] [Fintype B]
    (P : I → Prop) (N : I → TSlots d L B → Prop)
    (H : Set (TSlots d L B)) (μ : TSlots d L B → I → ℝ)
    (v : EuclideanSpace ℝ (TSlots d L B))
    (hμ : ∀ j i, 0 ≤ μ j i)
    (hsupp : ∀ j i, μ j i ≠ 0 → j ∈ H ∧ j ∈ realSlots d L B) :
    (∑ i, ∑ j, pairMass P N μ i j * v.ofLp j) ≤
      ∑ i, ∑ j, pairMass P N μ i j * pairMaximum H v j.1 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hz : pairMass P N μ i j = 0
  · simp [hz]
  · obtain ⟨hj, hr⟩ := hsupp j i (pairMass_conditions P N μ hz).2.2
    exact mul_le_mul_of_nonneg_left (real_le_pairMaximum H v hj hr)
      (pairMass_nonneg P N μ hμ i j)

private lemma pair_kernel_split {I V : Type} [Fintype I] [Fintype V]
    (P : I → Prop) (N : I → V → Prop) (μ : V → I → ℝ)
    (hμ : ∀ j i, 0 ≤ μ j i) (hmass : ∀ i, ∑ j, μ j i ≤ 1)
    (v : V → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    (∑ i, ∑ j, μ j i * v j) ≤
      (∑ i, ((if P i then (0 : ℝ) else 1) +
        ∑ j, if N i j then 0 else μ j i)) +
      ∑ i, ∑ j, pairMass P N μ i j * v j := by
  have hrow (i : I) :
      (∑ j, μ j i * v j) ≤
        ((if P i then (0 : ℝ) else 1) +
          ∑ j, if N i j then 0 else μ j i) +
        ∑ j, pairMass P N μ i j * v j := by
    by_cases hi : P i
    · simp only [hi, ite_true, zero_add, pairMass, true_and]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : N i j
      · by_cases hz : μ j i = 0 <;> simp [hj, hz]
      · simpa only [hj, ite_false, false_and, zero_mul, add_zero] using
          (mul_le_of_le_one_right (hμ j i) (hv j).2)
    · have htotal : (∑ j, μ j i * v j) ≤ 1 :=
        (Finset.sum_le_sum (fun j _ =>
          mul_le_of_le_one_right (hμ j i) (hv j).2)).trans (hmass i)
      have hfar : 0 ≤ ∑ j, if N i j then 0 else μ j i := by
        apply Finset.sum_nonneg
        intro j _
        split_ifs
        · exact le_rfl
        · exact hμ j i
      simpa only [hi, ite_false, pairMass, false_and, zero_mul,
        Finset.sum_const_zero, add_zero] using
        (htotal.trans (le_add_of_nonneg_right hfar))
  calc
    (∑ i, ∑ j, μ j i * v j) ≤
        ∑ i, (((if P i then (0 : ℝ) else 1) +
          ∑ j, if N i j then 0 else μ j i) +
          ∑ j, pairMass P N μ i j * v j) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = _ := Finset.sum_add_distrib

/-! ### The displacement of a near source -/

private lemma pair_near_dist_bound (ch : Charts C) {L : ℕ} [NeZero L]
    {B : Type} (y x : TorusSite (k + 1) L) (R : ℝ)
    (hnear : NearAt ch y R x) :
    dist (pos x) (pos y) ≤
      (ch.scale : ℝ) * R + ∑ γ : Fin ch.cosets, ‖ch.chart γ (centre ch)‖ := by
  obtain ⟨γ, u, hu, hRu⟩ := hnear
  have hc : ‖ch.chart γ (centre ch)‖ ≤
      ∑ δ : Fin ch.cosets, ‖ch.chart δ (centre ch)‖ :=
    Finset.single_le_sum
      (fun δ _ => norm_nonneg (ch.chart δ (centre ch))) (Finset.mem_univ γ)
  have hcoord : ‖u - centre ch‖ ≤ R := by
    simpa only [dist_eq_norm] using hRu
  have hnorm : ‖ch.chart γ u‖ ≤
      (ch.scale : ℝ) * R + ∑ δ : Fin ch.cosets, ‖ch.chart δ (centre ch)‖ := by
    calc
      ‖ch.chart γ u‖ ≤
          ‖ch.chart γ u - ch.chart γ (centre ch)‖ + ‖ch.chart γ (centre ch)‖ := by
        simpa only [sub_add_cancel] using
          (norm_add_le (ch.chart γ u - ch.chart γ (centre ch))
            (ch.chart γ (centre ch)))
      _ ≤ (ch.scale : ℝ) * ‖u - centre ch‖ + ‖ch.chart γ (centre ch)‖ :=
        add_le_add (ch.chart_le γ u (centre ch)) le_rfl
      _ ≤ _ :=
        add_le_add (mul_le_mul_of_nonneg_left hcoord (Nat.cast_nonneg ch.scale)) hc
  calc
    dist (pos x) (pos y) ≤ ‖ch.chart γ u‖ := by
      simpa only [hu, move_zero, sub_zero] using
        (dist_move_le y (ch.chart γ u) 0)
    _ ≤ _ := hnorm

/-! ### The tapered flow with a near free site as source -/

private lemma pair_near_tapered_flow (hk : 2 ≤ k) (ch : Charts C) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ R : ℕ, ∀ᶠ L : ℕ in atTop,
      ∀ [NeZero L] (B : Type) [Fintype B]
        (H : Set (TSlots (k + 1) L B)) (y x : TorusSite (k + 1) L),
        RegularAt ch H y R M → NearAt ch y R x → Free H x →
        ∃ J : TorusSite (k + 1) L × C.support → ℝ,
          (∀ e, J e ≠ 0 → Free H e.1 ∧ Free H (move e.1 e.2.val)) ∧
          (∀ e, |J e| ≤ K * (1 + dist (pos e.1) (pos x)) ^
            (-((k : ℝ) - 1 / 100))) ∧
          ∀ g : TorusSite (k + 1) L → ℝ,
            |g x - ∑ e, J e * (g e.1 - g (move e.1 e.2.val))| ≤
              K * (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
                ∑ z, if Free H z then |g z| else 0 := by
  obtain ⟨M, K, hK, hflow⟩ := tapered_flow hk ch
  refine ⟨M, K, hK, ?_⟩
  intro R
  filter_upwards [hflow R] with L hL
  intro instL B instB H y x hreg hnear hfree
  obtain ⟨γ, u, hu, hRu⟩ := hnear
  have huFree : Free H (move y (ch.chart γ u)) := by
    rw [hu]
    exact hfree
  have hub : u ∉ blockedAt ch H y γ := by
    intro hb
    exact hb.2 huFree
  obtain ⟨J, hJfree, hJdecay, hJerror⟩ :=
    hL B H y γ u (hreg γ) hRu hub
  refine ⟨J, hJfree, ?_, ?_⟩
  · simpa only [hu] using hJdecay
  · simpa only [hu] using hJerror

/-! ### Distinct steps give distinct ordered slot pairs for large side length -/

private lemma pair_eventually_step_separation :
    ∀ᶠ L : ℕ in atTop, ∀ s t : C.support, ‖s.val - t.val‖ < (L : ℝ) := by
  let D : ℝ := ∑ s : C.support, ‖s.val‖
  have hD (s : C.support) : ‖s.val‖ ≤ D := by
    exact Finset.single_le_sum (fun t _ => norm_nonneg t.val) (Finset.mem_univ s)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D)
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro L hL s t
  calc
    ‖s.val - t.val‖ ≤ ‖s.val‖ + ‖t.val‖ := norm_sub_le _ _
    _ ≤ D + D := add_le_add (hD s) (hD t)
    _ < (N : ℝ) := by linarith
    _ ≤ (L : ℝ) := by exact_mod_cast hL

private lemma pair_edge_slots_injective {L : ℕ} [NeZero L] {B : Type}
    (hsep : ∀ s t : C.support, ‖s.val - t.val‖ < (L : ℝ)) :
    Function.Injective
      (fun p : (TorusSite (k + 1) L × C.support) × (B × B) =>
        (((p.1.1, Sum.inl p.2.1) : TSlots (k + 1) L B),
          ((move p.1.1 p.1.2.val, Sum.inl p.2.2) : TSlots (k + 1) L B))) := by
  rintro ⟨⟨x, s⟩, b, b'⟩ ⟨⟨z, t⟩, c, c'⟩ h
  have hx : x = z := congrArg Prod.fst (congrArg Prod.fst h)
  have hb : b = c :=
    Sum.inl.inj (congrArg Prod.snd (congrArg Prod.fst h))
  have hb' : b' = c' :=
    Sum.inl.inj (congrArg Prod.snd (congrArg Prod.snd h))
  subst z
  have hm : move x s.val = move x t.val :=
    congrArg Prod.fst (congrArg Prod.snd h)
  have hst : s = t := Subtype.ext (move_inj x (hsep s t) hm)
  subst t
  subst c
  subst c'
  rfl

/-! ### Comparing the torus edge energy with the listed weighted energy -/

private lemma pair_energy_term_le {V : Type} (H : Set V) (v : V → ℝ)
    {a b : V} {w₀ w : ℝ} (hw₀ : 0 < w₀) (hw : w₀ ≤ w) :
    (if a ∈ H ∧ b ∈ H then (v a - v b) ^ 2 else 0) ≤
      w₀⁻¹ * (if a ∈ H ∧ b ∈ H then w * (v a - v b) ^ 2 else 0) := by
  by_cases hab : a ∈ H ∧ b ∈ H
  · simp only [hab, ite_true]
    have hcoef : 1 ≤ w₀⁻¹ * w := by
      calc
        (1 : ℝ) = w₀⁻¹ * w₀ := (inv_mul_cancel₀ (ne_of_gt hw₀)).symm
        _ ≤ w₀⁻¹ * w := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hw₀.le)
    calc
      (v a - v b) ^ 2 = 1 * (v a - v b) ^ 2 := (one_mul _).symm
      _ ≤ (w₀⁻¹ * w) * (v a - v b) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = w₀⁻¹ * (w * (v a - v b) ^ 2) := mul_assoc _ _ _
  · simp [hab]

open HeisenbergDyson.Range (sum_two_to_one)

private lemma pair_total_energy_le {L : ℕ} [NeZero L] {B : Type} [Fintype B]
    (H : Set (TSlots (k + 1) L B))
    (v : EuclideanSpace ℝ (TSlots (k + 1) L B))
    (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ) (q : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (hpat : TorusPattern C a₀ b₀ w q w₀)
    (hsep : ∀ s t : C.support, ‖s.val - t.val‖ < (L : ℝ)) :
    (∑ e : TorusSite (k + 1) L × C.support, ∑ b : B, ∑ b' : B,
      if (e.1, Sum.inl b) ∈ H ∧ (move e.1 e.2.val, Sum.inl b') ∈ H then
        (v.ofLp (e.1, Sum.inl b) - v.ofLp (move e.1 e.2.val, Sum.inl b')) ^ 2
      else 0) ≤
        2 * (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v) := by
  let E := (TorusSite (k + 1) L × C.support) × (B × B)
  let f : E → TSlots (k + 1) L B × TSlots (k + 1) L B :=
    fun p => ((p.1.1, Sum.inl p.2.1), (move p.1.1 p.1.2.val, Sum.inl p.2.2))
  have hf : Function.Injective f := pair_edge_slots_injective (B := B) hsep
  have hc (p : E) :
      ∃ j, j < q ∧ w₀ ≤ w j ∧
        ((a₀ j = (f p).1 ∧ b₀ j = (f p).2) ∨
          (a₀ j = (f p).2 ∧ b₀ j = (f p).1)) :=
    hpat.cover p.1.1 p.1.2.val p.1.2.property p.2.1 p.2.2
  choose J hJ hwJ hab using hc
  have hp (p : E) :
      f p = (a₀ (J p), b₀ (J p)) ∨ f p = (b₀ (J p), a₀ (J p)) := by
    rcases hab p with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl (Prod.ext ha.symm hb.symm)
    · exact Or.inr (Prod.ext hb.symm ha.symm)
  let T : ℕ → ℝ := fun i =>
    w₀⁻¹ * (if a₀ i ∈ H ∧ b₀ i ∈ H then
      w i * (v.ofLp (a₀ i) - v.ofLp (b₀ i)) ^ 2 else 0)
  have hT (i : ℕ) (hi : i < q) : 0 ≤ T i := by
    dsimp [T]
    apply mul_nonneg (inv_nonneg.mpr hw₀.le)
    split_ifs
    · exact mul_nonneg (hpat.nonneg i hi) (sq_nonneg _)
    · exact le_rfl
  have hpoint (p : E) :
      (if (f p).1 ∈ H ∧ (f p).2 ∈ H then
        (v.ofLp (f p).1 - v.ofLp (f p).2) ^ 2 else 0) ≤ T (J p) := by
    have ht := pair_energy_term_le H v.ofLp
      (a := a₀ (J p)) (b := b₀ (J p)) hw₀ (hwJ p)
    rcases hp p with he | he
    · simpa only [he, Prod.fst, Prod.snd, T] using ht
    · have hs :
          (v.ofLp (b₀ (J p)) - v.ofLp (a₀ (J p))) ^ 2 =
            (v.ofLp (a₀ (J p)) - v.ofLp (b₀ (J p))) ^ 2 := by ring
      simpa only [he, Prod.fst, Prod.snd, T, and_comm, hs] using ht
  have hsum :
      (∑ p : E, if (f p).1 ∈ H ∧ (f p).2 ∈ H then
        (v.ofLp (f p).1 - v.ofLp (f p).2) ^ 2 else 0) ≤
          2 * (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v) := by
    calc
      _ ≤ ∑ p : E, T (J p) := Finset.sum_le_sum (fun p _ => hpoint p)
      _ ≤ 2 * ∑ i ∈ Finset.range q, T i :=
        sum_two_to_one f hf a₀ b₀ J q hJ hp T hT
      _ = _ := by
        simp only [T, Weighted.weightedEnergy, Finset.mul_sum]
  simpa only [E, f, Fintype.sum_prod_type] using hsum

private lemma pairMaximum_masked_energy_le {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] (H : Set (TSlots (k + 1) L B))
    (v : EuclideanSpace ℝ (TSlots (k + 1) L B))
    (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ) (q : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (hpat : TorusPattern C a₀ b₀ w q w₀)
    (hsep : ∀ s t : C.support, ‖s.val - t.val‖ < (L : ℝ))
    (F : TorusSite (k + 1) L × C.support → ℝ)
    (hF : ∀ e, F e ≠ 0 → Free H e.1 ∧ Free H (move e.1 e.2.val)) :
    (∑ e : TorusSite (k + 1) L × C.support,
      if F e ≠ 0 then
        (pairMaximum H v e.1 - pairMaximum H v (move e.1 e.2.val)) ^ 2
      else 0) ≤
        2 * (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v) := by
  calc
    (∑ e : TorusSite (k + 1) L × C.support,
        if F e ≠ 0 then
          (pairMaximum H v e.1 - pairMaximum H v (move e.1 e.2.val)) ^ 2
        else 0) ≤
        ∑ e : TorusSite (k + 1) L × C.support, ∑ b : B, ∑ b' : B,
          if (e.1, Sum.inl b) ∈ H ∧ (move e.1 e.2.val, Sum.inl b') ∈ H then
            (v.ofLp (e.1, Sum.inl b) - v.ofLp (move e.1 e.2.val, Sum.inl b')) ^ 2
          else 0 := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs with he
      · exact pairMaximum_edge_sq_le H v e.1 (move e.1 e.2.val)
          (hF e he).1 (hF e he).2
      · apply Finset.sum_nonneg
        intro b _
        apply Finset.sum_nonneg
        intro b' _
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    _ ≤ _ := pair_total_energy_le H v a₀ b₀ w q w₀ hw₀ hpat hsep

/-! ### The norm error of a tapered flow -/

private lemma pairMaximum_sum_abs_le {d L : ℕ} [NeZero L]
    {B : Type} [Fintype B] (H : Set (TSlots d L B))
    (v : EuclideanSpace ℝ (TSlots d L B)) :
    (∑ x : TorusSite d L, |pairMaximum H v x|) ≤
      (L : ℝ) ^ ((d : ℝ) / 2) * ‖v‖ := by
  have hcard : Fintype.card (TorusSite d L) = L ^ d := by
    simp [TorusSite, Fintype.card_fun]
  have hroot :
      Real.sqrt (Fintype.card (TorusSite d L) : ℝ) =
        (L : ℝ) ^ ((d : ℝ) / 2) := by
    rw [hcard, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg L)]
    congr 1
    ring
  have hsquare :
      (∑ x : TorusSite d L, |pairMaximum H v x| ^ 2) ≤ ‖v‖ ^ 2 := by
    simpa only [sq_abs] using pairMaximum_sum_sq_le_norm_sq H v
  have hsqrt :
      Real.sqrt (∑ x : TorusSite d L, |pairMaximum H v x| ^ 2) ≤ ‖v‖ := by
    calc
      _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt hsquare
      _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (Finset.univ : Finset (TorusSite d L))
    (fun _ => (1 : ℝ)) (fun x => |pairMaximum H v x|)
  calc
    _ ≤ Real.sqrt (Fintype.card (TorusSite d L) : ℝ) *
        Real.sqrt (∑ x : TorusSite d L, |pairMaximum H v x| ^ 2) := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] using hcs
    _ ≤ Real.sqrt (Fintype.card (TorusSite d L) : ℝ) * ‖v‖ :=
      mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = _ := by rw [hroot]

private lemma pair_flow_error_le {L : ℕ} [NeZero L] {B : Type} [Fintype B]
    (K : ℝ) (hK : 0 ≤ K) (H : Set (TSlots (k + 1) L B))
    (v : EuclideanSpace ℝ (TSlots (k + 1) L B)) :
    K * (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
        (∑ x : TorusSite (k + 1) L,
          if Free H x then |pairMaximum H v x| else 0) ≤
      K * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖ := by
  have hL : 0 < (L : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne L))
  have hsum :
      (∑ x : TorusSite (k + 1) L,
        if Free H x then |pairMaximum H v x| else 0) ≤
          (L : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * ‖v‖ := by
    calc
      _ ≤ ∑ x : TorusSite (k + 1) L, |pairMaximum H v x| := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _
      _ ≤ _ := pairMaximum_sum_abs_le H v
  have hpow :
      (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
          (L : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) =
        (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) := by
    rw [← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  calc
    _ ≤ K * (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
        ((L : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = K * ((L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
        (L : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) * ‖v‖ := by ring
    _ = _ := by rw [hpow]

/-! ### Finite flow pairings -/

private lemma pair_masked_cauchy {E : Type} [Fintype E] (F D : E → ℝ) :
    (∑ e, F e * D e) ^ 2 ≤
      (∑ e, F e ^ 2) * ∑ e, if F e ≠ 0 then D e ^ 2 else 0 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun e => F e * D e) (f := fun e => F e ^ 2)
    (g := fun e => if F e ≠ 0 then D e ^ 2 else 0) ?_ ?_ ?_
  · intro e _
    exact sq_nonneg _
  · intro e _
    split_ifs <;> positivity
  · intro e _
    by_cases he : F e = 0 <;> simp [he, mul_pow]

private lemma pair_sum_flow_bound {I A E : Type}
    [Fintype I] [Fintype A] [Fintype E]
    (m : I → A → ℝ) (J : I → A → E → ℝ) (t : A → ℝ) (D : E → ℝ)
    (err : ℝ) (hm : ∀ i a, 0 ≤ m i a) (hmass : ∀ i, ∑ a, m i a ≤ 1)
    (herr0 : 0 ≤ err)
    (herr : ∀ i a, m i a ≠ 0 → t a - ∑ e, J i a e * D e ≤ err) :
    (∑ i, ∑ a, m i a * t a) ≤
      (∑ e, (∑ i, ∑ a, m i a * J i a e) * D e) +
        Fintype.card I * err := by
  have hpoint (i : I) (a : A) :
      m i a * t a ≤ m i a * (∑ e, J i a e * D e) + m i a * err := by
    by_cases h : m i a = 0
    · simp [h]
    · calc
        _ ≤ m i a * ((∑ e, J i a e * D e) + err) :=
          mul_le_mul_of_nonneg_left (by linarith [herr i a h]) (hm i a)
        _ = _ := mul_add _ _ _
  have hrow (i : I) :
      (∑ a, m i a * t a) ≤ (∑ a, m i a * ∑ e, J i a e * D e) + err := by
    calc
      _ ≤ ∑ a, (m i a * (∑ e, J i a e * D e) + m i a * err) :=
        Finset.sum_le_sum (fun a _ => hpoint i a)
      _ = (∑ a, m i a * ∑ e, J i a e * D e) + (∑ a, m i a) * err := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add le_rfl
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hmass i) herr0)
  have hswap :
      (∑ i, ∑ a, m i a * ∑ e, J i a e * D e) =
        ∑ e, (∑ i, ∑ a, m i a * J i a e) * D e := by
    calc
      _ = ∑ i, ∑ a, ∑ e, (m i a * J i a e) * D e := by
        simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ i, ∑ e, ∑ a, (m i a * J i a e) * D e := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ e, ∑ i, ∑ a, (m i a * J i a e) * D e := Finset.sum_comm
      _ = _ := by simp_rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, ((∑ a, m i a * ∑ e, J i a e * D e) + err) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = (∑ i, ∑ a, m i a * ∑ e, J i a e * D e) +
        Fintype.card I * err := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by rw [hswap]

/-! ### Uniform energy of a family of decaying flows -/

private lemma pair_uniform_flow_energy (hk : 2 ≤ k) (ch : Charts C)
    (A : ℝ) (hA : 0 ≤ A) (K₁ : ℝ) (hK₁ : 0 ≤ K₁) :
    ∃ K₂ ≥ 0, ∀ (R L : ℕ) [NeZero L] (I B : Type) [Fintype I] [Fintype B]
      (y : I → TorusSite (k + 1) L)
      (m : I → TSlots (k + 1) L B → ℝ)
      (J : I → TSlots (k + 1) L B → TorusSite (k + 1) L × C.support → ℝ),
      (∀ i j, 0 ≤ m i j) → (∀ i, ∑ j, m i j ≤ 1) →
      (∀ z r, 0 ≤ r → ((Finset.univ.filter fun i => dist (pos (y i)) z ≤ r).card : ℝ) ≤
        A * (1 + r) ^ ((1 : ℝ) / 100)) →
      (∀ i j, m i j ≠ 0 → NearAt ch (y i) R j.1) →
      (∀ i j e, |J i j e| ≤ K₁ * (1 + dist (pos e.1) (pos j.1)) ^
        (-((k : ℝ) - 1 / 100))) →
      (∑ e, (∑ i, ∑ j, m i j * J i j e) ^ 2) ≤
        K₂ * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I := by
  let α : ℝ := 1 / 100
  let q₁ : ℝ := 1 / 4
  let κ : ℝ := (k : ℝ) - 1 / 100
  let s : ℝ := 2 * (κ - q₁)
  have hs : ((k + 1 : ℕ) : ℝ) < s := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [s, κ, q₁]
    push_cast
    linarith
  obtain ⟨M₁, hM₁, hsum⟩ := torus_sum (k + 1) s hs
  let c₁ : ℝ := ∑ γ : Fin ch.cosets, ‖ch.chart γ (centre ch)‖
  have hc₁ : 0 ≤ c₁ := Finset.sum_nonneg (fun γ _ => norm_nonneg _)
  let D₁ : ℝ := (ch.scale : ℝ) + c₁ + 1
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  let B₁ : ℝ := 2 * K₁ ^ 2 * (2 : ℝ) ^ q₁ * ((C.support.card : ℝ) * M₁)
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  let T₁ : ℝ := A * (4 : ℝ) ^ α +
    (2 : ℝ) ^ q₁ * ((2 : ℝ) ^ q₁ * (A * (2 : ℝ) ^ α) *
      (1 - (2 : ℝ) ^ (α - q₁))⁻¹)
  refine ⟨|B₁ * T₁| * D₁ ^ α, by positivity, ?_⟩
  intro R L instL I B instI instB y m J hm hmass hgrowth hnear hdecay
  let E := TorusSite (k + 1) L × C.support
  have hexp : -2 * (κ - q₁) = -s := by dsimp [s]; ring
  have hsumE (a : TorusSite (k + 1) L) :
      (∑' e : E, (1 + dist (pos e.1) (pos a)) ^ (-2 * (κ - q₁))) ≤
        (C.support.card : ℝ) * M₁ := by
    calc
      _ = (C.support.card : ℝ) *
          ∑ x : TorusSite (k + 1) L, (1 + dist (pos x) (pos a)) ^ (-s) := by
        rw [tsum_fintype, Fintype.sum_prod_type]
        simp only [hexp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_coe]
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum L a) (Nat.cast_nonneg _)
  have hoverlap (i : I) (a : TSlots (k + 1) L B)
      (j : I) (b : TSlots (k + 1) L B) :
      Summable (fun e => |J i a e * J j b e|) ∧
        (∑' e, |J i a e * J j b e|) ≤
          B₁ * (1 + dist (pos a.1) (pos b.1)) ^ (-q₁) := by
    exact FlowOverlap.overlap_sum (fun e : E => pos e.1)
      (J i a) (J j b) (pos a.1) (pos b.1)
      K₁ κ q₁ ((C.support.card : ℝ) * M₁) hK₁ (by norm_num [q₁])
      (hdecay i a) (hdecay j b)
      (hasSum_fintype _).summable (hasSum_fintype _).summable
      (hsumE a.1) (hsumE b.1)
  let R' : ℝ := (ch.scale : ℝ) * (R : ℝ) + c₁
  have hR' : 0 ≤ R' := by dsimp [R']; positivity
  have hloc (i : I) (j : TSlots (k + 1) L B) (hj : m i j ≠ 0) :
      dist (pos j.1) (pos (y i)) ≤ R' :=
    pair_near_dist_bound (B := B) ch (y i) j.1 R (hnear i j hj)
  obtain ⟨_, henergy⟩ := FlowAggregation.injection_energy
    (fun i => pos (y i)) (fun _ (j : TSlots (k + 1) L B) => pos j.1) m J
    α q₁ A B₁ (by norm_num [α]) (by norm_num [α, q₁]) hA hB₁
    hgrowth hm hmass
    (fun i a j b => (hoverlap i a j b).1)
    (fun i a j b => (hoverlap i a j b).2) R' hR' hloc
  have hbase : 1 + R' ≤ D₁ * (1 + (R : ℝ)) := by
    have hσ : 0 ≤ (ch.scale : ℝ) := Nat.cast_nonneg _
    have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
    dsimp [R', D₁]
    nlinarith [mul_nonneg hc₁ hR]
  have hpow : (1 + R') ^ α ≤ D₁ ^ α * (1 + (R : ℝ)) ^ α := by
    calc
      _ ≤ (D₁ * (1 + (R : ℝ))) ^ α :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num [α])
      _ = _ := Real.mul_rpow hD₁ (by positivity)
  change (∑ e, (∑ i, ∑ j, m i j * J i j e) ^ 2) ≤
    (|B₁ * T₁| * D₁ ^ α) * (1 + (R : ℝ)) ^ α * Fintype.card I
  calc
    _ = ∑' e, (∑ i, ∑ j, m i j * J i j e) ^ 2 := (tsum_fintype _).symm
    _ ≤ (B₁ * T₁) * (1 + R') ^ α * Fintype.card I := henergy
    _ ≤ |B₁ * T₁| * (1 + R') ^ α * Fintype.card I :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (Nat.cast_nonneg _)
    _ ≤ |B₁ * T₁| * (D₁ ^ α * (1 + (R : ℝ)) ^ α) * Fintype.card I :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **The pairing bound on the torus.** -/
theorem torus_pair (hk : 2 ≤ k) (ch : Charts C) (B : Type) [Fintype B] [Nonempty B] (A : ℝ)
    (hA : 0 ≤ A) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ R : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (I : Type) [Fintype I]
      (H : Set (TSlots (k + 1) L B)) (y : I → TorusSite (k + 1) L)
      (μ : TSlots (k + 1) L B → I → ℝ) (v : EuclideanSpace ℝ (TSlots (k + 1) L B))
      (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ) (q : ℕ),
      TorusPattern C a₀ b₀ w q w₀ →
      (∀ j i, 0 ≤ μ j i) → (∀ i, ∑ j, μ j i ≤ 1) →
      (∀ j i, μ j i ≠ 0 → j ∈ H ∧ j ∈ realSlots (k + 1) L B) →
      (∀ z r, 0 ≤ r → ((Finset.univ.filter fun i => dist (pos (y i)) z ≤ r).card : ℝ) ≤
        A * (1 + r) ^ ((1 : ℝ) / 100)) →
      (∀ j, 0 ≤ v.ofLp j ∧ v.ofLp j ≤ 1) →
      ∃ G : ℝ, G ^ 2 ≤ (K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I) *
          Weighted.weightedEnergy H a₀ b₀ w q v ∧
        ∑ i, ∑ j, μ j i * v.ofLp j ≤
          (∑ i, ((if RegularAt ch H (y i) R M then (0 : ℝ) else 1) +
            ∑ j, if NearAt ch (y i) R j.1 then 0 else μ j i)) +
          K * Fintype.card I * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖ + G := by
  obtain ⟨M, K₁, hK₁, hflow⟩ := pair_near_tapered_flow hk ch
  obtain ⟨K₂, hK₂, henergy⟩ := pair_uniform_flow_energy hk ch A hA K₁ hK₁
  let K : ℝ := K₁ + 2 * (w₀⁻¹ * K₂)
  have hterm : 0 ≤ 2 * (w₀⁻¹ * K₂) := by positivity
  have hK : 0 ≤ K := add_nonneg hK₁ hterm
  have hK₁K : K₁ ≤ K := le_add_of_nonneg_right hterm
  have hK₂K : 2 * (w₀⁻¹ * K₂) ≤ K := le_add_of_nonneg_left hK₁
  refine ⟨M, K, hK, ?_⟩
  intro R
  filter_upwards [hflow R, pair_eventually_step_separation (C := C)] with L hflowL hsep
  intro instL I instI H y μ v a₀ b₀ w q hpat hμ hmass hsupp hgrowth hv
  let P : I → Prop := fun i => RegularAt ch H (y i) R M
  let N : I → TSlots (k + 1) L B → Prop := fun i j => NearAt ch (y i) R j.1
  let m : I → TSlots (k + 1) L B → ℝ := pairMass P N μ
  let g : TorusSite (k + 1) L → ℝ := pairMaximum H v
  let E := TorusSite (k + 1) L × C.support
  have hm (i : I) (j : TSlots (k + 1) L B) : 0 ≤ m i j :=
    pairMass_nonneg P N μ hμ i j
  have hmmass (i : I) : ∑ j, m i j ≤ 1 :=
    pairMass_sum_le_one P N μ hμ hmass i
  have hchoose (i : I) (j : TSlots (k + 1) L B) :
      ∃ J : E → ℝ,
        (∀ e, J e ≠ 0 → Free H e.1 ∧ Free H (move e.1 e.2.val)) ∧
        (∀ e, |J e| ≤ K₁ * (1 + dist (pos e.1) (pos j.1)) ^
          (-((k : ℝ) - 1 / 100))) ∧
        (m i j ≠ 0 → ∀ f : TorusSite (k + 1) L → ℝ,
          |f j.1 - ∑ e, J e * (f e.1 - f (move e.1 e.2.val))| ≤
            K₁ * (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
              ∑ x, if Free H x then |f x| else 0) := by
    by_cases hz : m i j = 0
    · refine ⟨0, ?_, ?_, ?_⟩
      · intro e he
        exact (he rfl).elim
      · intro e
        simp only [Pi.zero_apply, abs_zero]
        positivity
      · intro hn
        exact (hn hz).elim
    · have hc := pairMass_conditions P N μ hz
      obtain ⟨hj, hr⟩ := hsupp j i hc.2.2
      have hjfree : Free H j.1 := by
        rcases j with ⟨x, c⟩
        rcases hr with ⟨b, hb⟩
        change c = Sum.inl b at hb
        subst c
        exact ⟨b, hj⟩
      obtain ⟨J, hfree, hdecay, herr⟩ :=
        hflowL B H (y i) j.1 hc.1 hc.2.1 hjfree
      exact ⟨J, hfree, hdecay, fun _ => herr⟩
  choose J hJfree hJdecay hJerror using hchoose
  let F : E → ℝ := fun e => ∑ i, ∑ j, m i j * J i j e
  let D : E → ℝ := fun e => g e.1 - g (move e.1 e.2.val)
  let G : ℝ := ∑ e, F e * D e
  have hFfree (e : E) (he : F e ≠ 0) :
      Free H e.1 ∧ Free H (move e.1 e.2.val) := by
    by_contra hn
    apply he
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hz : J i j e = 0 := by
      by_contra hj
      exact hn (hJfree i j e hj)
    simp only [hz, mul_zero]
  have hE :
      (∑ e, F e ^ 2) ≤
        K₂ * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I :=
    henergy R L I B y m J hm hmmass hgrowth
      (fun i j hj => (pairMass_conditions P N μ hj).2.1) hJdecay
  have hW : 0 ≤ Weighted.weightedEnergy H a₀ b₀ w q v :=
    Weighted.weightedEnergy_nonneg H a₀ b₀ w q hpat.nonneg v
  have hmask := pairMaximum_masked_energy_le H v a₀ b₀ w q w₀ hw₀ hpat hsep F hFfree
  have hmask0 : 0 ≤ ∑ e, if F e ≠ 0 then D e ^ 2 else 0 := by
    apply Finset.sum_nonneg
    intro e _
    split_ifs <;> positivity
  refine ⟨G, ?_, ?_⟩
  · change (∑ e, F e * D e) ^ 2 ≤ _
    calc
      _ ≤ (∑ e, F e ^ 2) * ∑ e, if F e ≠ 0 then D e ^ 2 else 0 :=
        pair_masked_cauchy F D
      _ ≤ (K₂ * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I) *
          (2 * (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v)) :=
        mul_le_mul hE hmask hmask0 (by positivity)
      _ = (2 * (w₀⁻¹ * K₂)) *
          ((1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I *
            Weighted.weightedEnergy H a₀ b₀ w q v) := by ring
      _ ≤ K * ((1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card I *
          Weighted.weightedEnergy H a₀ b₀ w q v) :=
        mul_le_mul_of_nonneg_right hK₂K (by positivity)
      _ = _ := by ring
  · let err : ℝ := K₁ * (L : ℝ) ^ (-((k : ℝ) - 1 / 100) - 1) *
        ∑ x : TorusSite (k + 1) L, if Free H x then |g x| else 0
    have herr0 : 0 ≤ err := by
      dsimp [err]
      positivity
    have herr (i : I) (j : TSlots (k + 1) L B) (hj : m i j ≠ 0) :
        g j.1 - ∑ e, J i j e * D e ≤ err :=
      (abs_le.mp (hJerror i j hj g)).2
    have hpair :
        (∑ i, ∑ j, m i j * g j.1) ≤ G + Fintype.card I * err :=
      pair_sum_flow_bound m J (fun j => g j.1) D err hm hmmass herr0 herr
    have herrsmall :
        err ≤ K₁ * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖ :=
      pair_flow_error_le K₁ hK₁ H v
    have herror :
        Fintype.card I * err ≤
          K * Fintype.card I * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖ := by
      calc
        _ ≤ Fintype.card I *
            (K₁ * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖) :=
          mul_le_mul_of_nonneg_left herrsmall (Nat.cast_nonneg _)
        _ ≤ Fintype.card I *
            (K * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK₁K (by positivity)) (norm_nonneg v))
            (Nat.cast_nonneg _)
        _ = _ := by ring
    let bad : ℝ := ∑ i, ((if P i then (0 : ℝ) else 1) +
      ∑ j, if N i j then 0 else μ j i)
    have hsplit :
        (∑ i, ∑ j, μ j i * v.ofLp j) ≤ bad + ∑ i, ∑ j, m i j * v.ofLp j :=
      pair_kernel_split P N μ hμ hmass v.ofLp hv
    have hmax :
        (∑ i, ∑ j, m i j * v.ofLp j) ≤ ∑ i, ∑ j, m i j * g j.1 :=
      pairMass_pairing_le P N H μ v hμ hsupp
    calc
      (∑ i, ∑ j, μ j i * v.ofLp j) ≤ bad + ∑ i, ∑ j, m i j * v.ofLp j :=
        hsplit
      _ ≤ bad + ∑ i, ∑ j, m i j * g j.1 := add_le_add le_rfl hmax
      _ ≤ bad + (G + Fintype.card I * err) := add_le_add le_rfl hpair
      _ ≤ bad +
          K * Fintype.card I * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) * ‖v‖ + G := by
        linarith

end HeisenbergDyson.Torus
