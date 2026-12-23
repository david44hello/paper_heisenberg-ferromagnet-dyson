-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Charts
import HeisenbergDyson.Pairing
import HeisenbergDyson.WeightedRoundEnergy

/-!
# The pairing bound for a coupling of finite range

In each coset chart the nearest-neighbor pairs are bonds of the coupling, so the pairing bound of the
lattice holds in each chart. The sum over the finitely many charts gives the bound for the coupling,
with the energy of all its weighted pairs.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.RoutedFlow OAI.Heisenberg.SpatialFrame OAI.Heisenberg.Flow

namespace HeisenbergDyson.Range

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)} (ch : Charts C) {B : Type} [Fintype B]

/-- The coordinates of the sites of `Λ` that lie in the coset `γ`. -/
def part (Λ : Finset (ZSite k)) (γ : Fin ch.cosets) : Finset (ZSite k) :=
  Λ.preimage (ch.chart γ) fun _ _ _ _ h => (Prod.mk.inj (ch.bijective.1 (a₁ := (γ, _))
    (a₂ := (γ, _)) h)).2

/-- A slot over the coset `γ` as a slot of the lattice. -/
def lift (Λ : Finset (ZSite k)) (γ : Fin ch.cosets) (j : Slots (B := B) (part ch Λ γ)) :
    Slots (B := B) Λ :=
  (⟨ch.chart γ j.1.val, Finset.mem_preimage.mp j.1.property⟩, j.2)

/-- The first `q` pairs of a list contain all nearest-neighbor pairs of all cosets, with weights at
least `w₀`, and all weights are nonnegative. -/
structure CoversCosets (Λ : Finset (ZSite k)) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q : ℕ)
    (w₀ : ℝ) : Prop where
  nonneg : ∀ j < q, 0 ≤ w j
  cover : ∀ (γ : Fin ch.cosets) (e : Edges (B := B) Step (part ch Λ γ)), ∃ j < q, w₀ ≤ w j ∧
    (a₀ j = lift ch Λ γ e.val.1 ∧ b₀ j = lift ch Λ γ e.val.2 ∨
      a₀ j = lift ch Λ γ e.val.2 ∧ b₀ j = lift ch Λ γ e.val.1)

/-- The coordinates of a site in its coset lie at distance at most `R` from the centre of this
coset. -/
def NearCentre (x : Fin ch.cosets → ZSite k) (R : ℝ) (y : ZSite k) : Prop :=
  ∃ (γ : Fin ch.cosets) (u : ZSite k), ch.chart γ u = y ∧ dist u (x γ) ≤ R

/-! ### The slots of the cosets -/

omit [Fintype B] in
/-- The slots over the cosets are all slots, each once. -/
private lemma lift_bijective (Λ : Finset (ZSite k)) : Function.Bijective
    fun p : (γ : Fin ch.cosets) × Slots (B := B) (part ch Λ γ) => lift ch Λ p.1 p.2 := by
  constructor
  · rintro ⟨γ, ⟨u, hu⟩, c⟩ ⟨γ', ⟨u', hu'⟩, c'⟩ h
    have h1 : ch.chart γ u = ch.chart γ' u' := congrArg (fun j => j.1.val) h
    have h2 : c = c' := congrArg Prod.snd h
    have h3 := ch.bijective.1 (a₁ := (γ, u)) (a₂ := (γ', u')) h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    subst h2
    rfl
  · rintro ⟨⟨y, hy⟩, c⟩
    obtain ⟨⟨γ, u⟩, hu⟩ := ch.bijective.2 y
    change ch.chart γ u = y at hu
    subst hu
    exact ⟨⟨γ, ⟨u, Finset.mem_preimage.mpr hy⟩, c⟩, rfl⟩

omit [Fintype B] in
private lemma lift_injective (Λ : Finset (ZSite k)) (γ : Fin ch.cosets) :
    Function.Injective (lift (B := B) ch Λ γ) := by
  intro i j h
  have h1 := (lift_bijective (B := B) ch Λ).1 (a₁ := ⟨γ, i⟩) (a₂ := ⟨γ, j⟩) h
  exact eq_of_heq (Sigma.mk.inj h1).2

private lemma sum_lift (Λ : Finset (ZSite k)) (f : Slots (B := B) Λ → ℝ) :
    ∑ j, f j = ∑ γ, ∑ j, f (lift ch Λ γ j) := by
  rw [← (lift_bijective (B := B) ch Λ).sum_comp f, Fintype.sum_sigma]

private lemma sum_lift_le (Λ : Finset (ZSite k)) (f : Slots (B := B) Λ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (γ : Fin ch.cosets) : ∑ j, f (lift ch Λ γ j) ≤ ∑ j, f j := by
  rw [sum_lift ch Λ f]
  exact Finset.single_le_sum (f := fun γ => ∑ j, f (lift ch Λ γ j))
    (fun γ _ => Finset.sum_nonneg fun j _ => hf _) (Finset.mem_univ γ)

omit [Fintype B] in
private lemma near_lift (Λ : Finset (ZSite k)) (x : Fin ch.cosets → ZSite k) (R : ℝ)
    (γ : Fin ch.cosets) (j : Slots (B := B) (part ch Λ γ)) :
    NearCentre ch x R (lift ch Λ γ j).1.val ↔ dist j.1.val (x γ) ≤ R := by
  constructor
  · rintro ⟨γ', u, h, hd⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ch.bijective.1 (a₁ := (γ', u)) (a₂ := (γ, j.1.val)) h)
    exact hd
  · exact fun h => ⟨γ, j.1.val, rfl, h⟩

/-- A nearest-neighbor step in a chart is a bond of the coupling. -/
private lemma step_support (γ : Fin ch.cosets) {z w : ZSite k} (h : Step z w) :
    ch.chart γ w - ch.chart γ z ∈ C.support := by
  obtain ⟨j, hj, hne⟩ := h
  rcases hj with hj | hj
  · have hw : w = z + Pi.single j 1 := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simp [hne i hi, hi]
    rw [hw]
    exact ch.step γ z j
  · have hz : z = w + Pi.single j 1 := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simp [hne i hi, hi]
    have h1 := ch.step γ w j
    rw [← hz, C.hJ_support, ← C.hJ_symm, neg_sub, ← C.hJ_support] at h1
    exact h1

/-! ### The energy of one coset -/

/-- If the ordered pairs `f e` are distinct and each is one of the pairs `(a i, b i)`, `i < q`, up
to the order, then each `i` occurs at most twice. -/
private lemma sum_two_to_one {E V : Type} [Fintype E] (f : E → V × V)
    (hf : Function.Injective f) (a b : ℕ → V) (J : E → ℕ) (q : ℕ) (hJ : ∀ e, J e < q)
    (hab : ∀ e, f e = (a (J e), b (J e)) ∨ f e = (b (J e), a (J e))) (T : ℕ → ℝ)
    (hT : ∀ i < q, 0 ≤ T i) : ∑ e, T (J e) ≤ 2 * ∑ i ∈ Finset.range q, T i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range q) (g := J)
    (fun e _ => Finset.mem_range.mpr (hJ e)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : ∑ e ∈ Finset.univ.filter (fun e => J e = i), T (J e) =
      (Finset.univ.filter (fun e => J e = i)).card * T i := by
    rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_const, nsmul_eq_mul]
  have h2 : (Finset.univ.filter (fun e => J e = i)).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn f (t := {(a i, b i), (b i, a i)}) ?_ hf.injOn).trans
      Finset.card_le_two
    intro e he
    have he' : J e = i := (Finset.mem_filter.mp he).2
    have h3 := hab e
    rw [he'] at h3
    simpa using h3
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (hT i (Finset.mem_range.mp hi))

/-- The energy of the nearest-neighbor pairs of one coset is at most twice the weighted energy. -/
private lemma coset_energy (Λ : Finset (ZSite k)) (H : Set (Slots (B := B) Λ))
    (v : EuclideanSpace ℝ (Slots (B := B) Λ)) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (hc : CoversCosets ch Λ a₀ b₀ w q w₀) (γ : Fin ch.cosets)
    (a b : ℕ → Slots (B := B) (part ch Λ γ)) (n : ℕ)
    (e : Fin n ≃ Edges (B := B) Step (part ch Λ γ))
    (ha : ∀ i : Fin n, a i = (e i).val.1) (hb : ∀ i : Fin n, b i = (e i).val.2) :
    OAI.Heisenberg.Exposure.quietEnergy (lift ch Λ γ ⁻¹' H) a b n
      (WithLp.toLp 2 fun j => v.ofLp (lift ch Λ γ j)) ≤
      2 * (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v) := by
  choose J hJ hwJ hab using hc.cover γ
  let T : ℕ → ℝ := fun i =>
    if a₀ i ∈ H ∧ b₀ i ∈ H then w i * (v.ofLp (a₀ i) - v.ofLp (b₀ i)) ^ 2 else 0
  have hT : ∀ i < q, 0 ≤ T i := by
    intro i hi
    have := hc.nonneg i hi
    dsimp only [T]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ i : Fin n, (if a i ∈ lift ch Λ γ ⁻¹' H ∧ b i ∈ lift ch Λ γ ⁻¹' H then
      (v.ofLp (lift ch Λ γ (a i)) - v.ofLp (lift ch Λ γ (b i))) ^ 2 else 0) ≤
        w₀⁻¹ * T (J (e i)) := by
    intro i
    have h1 : ∀ r : ℝ, 0 ≤ r → r ≤ w₀⁻¹ * (w (J (e i)) * r) := by
      intro r hr
      rw [← mul_assoc]
      apply le_mul_of_one_le_left hr
      rw [← inv_mul_cancel₀ hw₀.ne']
      exact mul_le_mul_of_nonneg_left (hwJ (e i)) (inv_nonneg.mpr hw₀.le)
    rw [ha i, hb i]
    simp only [Set.mem_preimage, T]
    rcases hab (e i) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
      split_ifs
      · exact h1 _ (sq_nonneg _)
      · simp
    · rw [h2, h3]
      by_cases h4 : lift ch Λ γ (e i).val.1 ∈ H ∧ lift ch Λ γ (e i).val.2 ∈ H
      · rw [ite_eq_left h4, ite_eq_left h4.symm, sub_sq_comm]
        exact h1 _ (sq_nonneg _)
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.symm, mul_zero]
  have hinj : Function.Injective fun e : Edges (B := B) Step (part ch Λ γ) =>
      (lift ch Λ γ e.val.1, lift ch Λ γ e.val.2) := by
    intro e₁ e₂ h
    exact Subtype.ext (Prod.ext (lift_injective ch Λ γ (Prod.mk.inj h).1)
      (lift_injective ch Λ γ (Prod.mk.inj h).2))
  have h2 := sum_two_to_one _ hinj a₀ b₀ J q hJ (fun e => by
    rcases hab e with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · left; rw [h2, h3]
    · right; rw [h2, h3]) T hT
  calc _ = ∑ i : Fin n, (if a i ∈ lift ch Λ γ ⁻¹' H ∧ b i ∈ lift ch Λ γ ⁻¹' H then
        (v.ofLp (lift ch Λ γ (a i)) - v.ofLp (lift ch Λ γ (b i))) ^ 2 else 0) := by
        unfold OAI.Heisenberg.Exposure.quietEnergy
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          if a i ∈ lift ch Λ γ ⁻¹' H ∧ b i ∈ lift ch Λ γ ⁻¹' H then
            (v.ofLp (lift ch Λ γ (a i)) - v.ofLp (lift ch Λ γ (b i))) ^ 2 else 0)]
    _ ≤ ∑ i : Fin n, w₀⁻¹ * T (J (e i)) := Finset.sum_le_sum fun i _ => hterm i
    _ = w₀⁻¹ * ∑ e, T (J e) := by
        rw [← Finset.mul_sum, e.sum_comp fun e => T (J e)]
    _ ≤ w₀⁻¹ * (2 * ∑ i ∈ Finset.range q, T i) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hw₀.le)
    _ = _ := by unfold Weighted.weightedEnergy; ring

/-- The pairs of a finite set of slots as a list, if there is a slot. -/
private lemma edge_list (Λ : Finset (ZSite k)) [Nonempty (Slots (B := B) Λ)] :
    ∃ (n : ℕ) (e : Fin n ≃ Edges (B := B) Step Λ) (a b : ℕ → Slots (B := B) Λ),
      (∀ i : Fin n, a i = (e i).val.1) ∧ ∀ i : Fin n, b i = (e i).val.2 := by
  let e := (Fintype.equivFin (Edges (B := B) Step Λ)).symm
  let o : Slots (B := B) Λ := Classical.arbitrary _
  refine ⟨_, e, fun i => if h : i < _ then (e ⟨i, h⟩).val.1 else o,
    fun i => if h : i < _ then (e ⟨i, h⟩).val.2 else o, ?_, ?_⟩ <;>
  · intro i
    simp only [i.isLt, dite_true]

/-- **The pairing bound for a coupling of finite range.** -/
theorem range_pairing (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (Λ F : Finset (ZSite k)) (H : Set (Slots (B := B) Λ))
      (x : Fin ch.cosets → ZSite k) (μ : Slots (B := B) Λ → ℝ)
      (v : EuclideanSpace ℝ (Slots (B := B) Λ)) (R s : ℕ) (a₀ b₀ : ℕ → Slots (B := B) Λ)
      (w : ℕ → ℝ) (q : ℕ) (w₀ : ℝ), 0 < w₀ → CoversCosets ch Λ a₀ b₀ w q w₀ →
      F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
      (∀ j, j.1.val ∉ F → v.ofLp j = 0) →
      (∀ j, 0 ≤ μ j) → ∑ j, μ j ≤ 1 → (∀ j, μ j ≠ 0 → j ∈ H) → (∀ j, 0 ≤ v.ofLp j) →
      R₀ ≤ R → 1 ≤ s → s ^ 2 ≤ R →
      (∀ γ, Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H)) (x γ) R M
        (1 / (100 * (k + 1 : ℝ)))) →
      (∑ j, (if NearCentre ch x R j.1.val then μ j else 0) * v.ofLp j) ^ 2 ≤
        K * (w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v) *
          ((s : ℝ) ^ 2 * ∑ j, μ j ^ 2 + ((s : ℝ) ^ (k - 1))⁻¹) := by
  obtain ⟨M, K, hK, R₀, hslot⟩ := Pairing.slot_pairing (k := k) hk
  refine ⟨M, 2 * (ch.cosets : ℝ) ^ 2 * K * Fintype.card B, by positivity, R₀, ?_⟩
  intro Λ F H x μ v R s a₀ b₀ w q w₀ hw₀ hc hF hframe hvF hμ hmass hμH hv hR hs hsR hreg
  set E := w₀⁻¹ * Weighted.weightedEnergy H a₀ b₀ w q v with hE
  set S := ∑ j, μ j ^ 2 with hS
  set σ : ℝ := ((s : ℝ) ^ (k - 1))⁻¹ with hσ
  have hE0 : 0 ≤ E := mul_nonneg (inv_nonneg.mpr hw₀.le)
    (Weighted.weightedEnergy_nonneg H a₀ b₀ w q hc.nonneg v)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hσ0 : 0 ≤ σ := by positivity
  have hB : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  set D := 2 * K * Fintype.card B * E * ((s : ℝ) ^ 2 * S + σ) with hD
  have hD0 : 0 ≤ D := by positivity
  let c : Fin ch.cosets → ℝ := fun γ => ∑ j : Slots (B := B) (part ch Λ γ),
    (if dist j.1.val (x γ) ≤ R then μ (lift ch Λ γ j) else 0) * v.ofLp (lift ch Λ γ j)
  have hcoset : ∀ γ, c γ ^ 2 ≤ D := by
    intro γ
    by_cases hne : Nonempty (Slots (B := B) (part ch Λ γ))
    · obtain ⟨n, e, a, b, ha, hb⟩ := edge_list (B := B) (part ch Λ γ)
      have h1 := hslot B (part ch Λ γ) (part ch F γ) (lift ch Λ γ ⁻¹' H) (x γ)
        (fun j => μ (lift ch Λ γ j)) (WithLp.toLp 2 fun j => v.ofLp (lift ch Λ γ j)) R s a b n e
        ha hb
        (fun u hu => Finset.mem_preimage.mpr (hF (Finset.mem_preimage.mp hu)))
        (fun z hz u hu => Finset.mem_preimage.mpr (by
          have := hframe _ (Finset.mem_preimage.mp hz) _ (step_support ch γ hu)
          rwa [add_sub_cancel] at this))
        (fun j hj => hvF _ fun h => hj (Finset.mem_preimage.mpr h))
        (fun j => hμ _) ((sum_lift_le ch Λ μ hμ γ).trans hmass) (fun j hj => hμH _ hj)
        (fun j => hv _) hR hs hsR (hreg γ)
      have h2 := coset_energy ch Λ H v a₀ b₀ w q w₀ hw₀ hc γ a b n e ha hb
      have h3 : ∑ j, μ (lift ch Λ γ j) ^ 2 ≤ S :=
        sum_lift_le ch Λ (fun j => μ j ^ 2) (fun j => sq_nonneg _) γ
      have h4 : (s : ℝ) ^ 2 * (Fintype.card B * ∑ j, μ (lift ch Λ γ j) ^ 2) + σ ≤
          Fintype.card B * ((s : ℝ) ^ 2 * S + σ) := by
        have h5 := mul_le_mul_of_nonneg_left h3
          (show 0 ≤ (s : ℝ) ^ 2 * Fintype.card B by positivity)
        have h6 := mul_le_mul_of_nonneg_right hB hσ0
        linarith
      have h7 : 0 ≤ ∑ j, μ (lift ch Λ γ j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      calc c γ ^ 2 ≤ _ := h1
        _ ≤ K * (2 * E) * (Fintype.card B * ((s : ℝ) ^ 2 * S + σ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 hK) h4 (by positivity) (by positivity)
        _ = D := by rw [hD]; ring
    · have := not_nonempty_iff.mp hne
      have h1 : c γ = 0 := Fintype.sum_empty _
      rw [h1]
      simpa using hD0
  have hsum : ∑ j, (if NearCentre ch x R j.1.val then μ j else 0) * v.ofLp j = ∑ γ, c γ := by
    rw [sum_lift ch Λ]
    simp only [near_lift, c]
  rw [hsum]
  calc (∑ γ, c γ) ^ 2 ≤ (ch.cosets : ℝ) * ∑ γ, c γ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := c)
    _ ≤ (ch.cosets : ℝ) * ∑ _γ : Fin ch.cosets, D :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hcoset γ) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
        ring

end HeisenbergDyson.Range
