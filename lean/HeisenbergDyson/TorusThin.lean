-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TorusMarks
import HeisenbergDyson.TorusPins

/-!
# Thin places on the torus

By the bound for sparse pins it is unlikely that the balls around many separated sites all have at least
`2 d` sites without a hole.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Torus.TorusRound

open private sup_natAbs_eq_norm from HeisenbergDyson.TorusFrame

variable {k : ℕ}

private lemma exists_chart_growth (C : FiniteRangeCoupling (k + 1)) :
    ∃ ch : HeisenbergDyson.Range.Charts C, ((2 * (k + 1) : ℕ) : ℝ) * 4 ≤ growthOf ch := by
  obtain ⟨ch⟩ := HeisenbergDyson.Range.charts_exist C
  refine ⟨ch, ?_⟩
  have hscale : (1 : ℝ) ≤ (ch.scale : ℝ) := by exact_mod_cast ch.one_le_scale
  have h4 : (4 : ℝ) ≤ 4 * (ch.scale : ℝ) := by linarith
  rw [growthOf]
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (2 * (k + 1)))

private lemma mass_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hunit : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) :
    0 ≤ P.mass r δ θ base := by
  unfold mass
  apply Exposure.layerMass_nonneg <;>
    first
    | exact hunit
    | exact fun t => (hunit t).1
    | exact fun t => (hunit t).2
    | exact fun t => P.ne (t.val % P.Q)

private lemma card_torusBall_le {d L : ℕ} [NeZero L] (x : TorusSite d L) (R : ℕ) :
    (Finset.univ.filter fun y : TorusSite d L => dist (pos y) (pos x) ≤ (R : ℝ)).card ≤
      (2 * R + 1) ^ d := by
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range (2 * R + 1)
  have hsub : (Finset.univ.filter fun y : TorusSite d L => dist (pos y) (pos x) ≤ (R : ℝ)) ⊆
      box.image (fun f => move x fun j => (f j : ℤ) - (R : ℤ)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases exists_move x y with ⟨z, hmz, hzn⟩
    have hsup_real : ((Finset.univ.sup fun j : Fin d => (z j).natAbs : ℕ) : ℝ) ≤ (R : ℝ) := by
      rw [sup_natAbs_eq_norm, hzn]
      exact hy
    have hsup : (Finset.univ.sup fun j : Fin d => (z j).natAbs) ≤ R :=
      Nat.cast_le.mp hsup_real
    have hcoord : ∀ j : Fin d, (z j).natAbs ≤ R :=
      fun j => (Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ j)).trans hsup
    refine Finset.mem_image.mpr ⟨fun j => (z j + (R : ℤ)).toNat, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have := hcoord j
      omega
    · rw [← hmz]
      congr 1
      funext j
      dsimp only
      have := hcoord j
      omega
  calc (Finset.univ.filter fun y : TorusSite d L => dist (pos y) (pos x) ≤ (R : ℝ)).card
      ≤ (box.image (fun f => move x fun j => (f j : ℤ) - (R : ℤ))).card :=
        Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = (2 * R + 1) ^ d := by
        simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
          Finset.card_fin]

private def thinWitnesses {L : ℕ} [NeZero L] (D M : ℕ) (x : TorusSite (k + 1) L) :
    Finset (Finset (TorusSite (k + 1) L)) :=
  Finset.univ.filter fun A =>
    A.card = 2 * (k + 1) ∧ ∃ y, dist (pos y) (pos x) ≤ (D : ℝ) ∧
      ∀ w ∈ A, dist (pos w) (pos y) ≤ (M : ℝ)

private lemma dist_of_mem_thinWitnesses {L : ℕ} [NeZero L] {D M : ℕ}
    {x w : TorusSite (k + 1) L} {A : Finset (TorusSite (k + 1) L)}
    (hA : A ∈ thinWitnesses D M x) (hw : w ∈ A) :
    dist (pos w) (pos x) ≤ (D : ℝ) + (M : ℝ) := by
  simp only [thinWitnesses, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  rcases hA.2 with ⟨y, hdy, hAw⟩
  have hwy := hAw w hw
  have htri := dist_triangle (pos w) (pos y) (pos x)
  linarith

private lemma card_thinWitnesses_le {L : ℕ} [NeZero L] {D M : ℕ} (hD : 1 ≤ D)
    (x : TorusSite (k + 1) L) :
    ((thinWitnesses D M x).card : ℝ) ≤
      (3 : ℝ) ^ (k + 1) * ((2 ^ ((2 * M + 1) ^ (k + 1)) : ℕ) : ℝ) * (D : ℝ) ^ (k + 1) := by
  let ballD := Finset.univ.filter fun y : TorusSite (k + 1) L => dist (pos y) (pos x) ≤ (D : ℝ)
  let ballM := fun y : TorusSite (k + 1) L =>
    Finset.univ.filter fun w : TorusSite (k + 1) L => dist (pos w) (pos y) ≤ (M : ℝ)
  have hsub : thinWitnesses D M x ⊆ ballD.biUnion fun y => (ballM y).powerset := by
    intro A hA
    simp only [thinWitnesses, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨_, y, hdy, hAw⟩
    refine Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩
    · simp only [ballD, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdy
    · rw [Finset.mem_powerset]
      intro w hw
      simp only [ballM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hAw w hw
  have hnat : (thinWitnesses D M x).card ≤
      (3 * D) ^ (k + 1) * 2 ^ ((2 * M + 1) ^ (k + 1)) := by
    calc (thinWitnesses D M x).card
        ≤ (ballD.biUnion fun y => (ballM y).powerset).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ ballD, (ballM y).powerset.card := Finset.card_biUnion_le
      _ = ∑ y ∈ ballD, 2 ^ (ballM y).card :=
          Finset.sum_congr rfl fun y _ => Finset.card_powerset _
      _ ≤ ∑ _y ∈ ballD, 2 ^ ((2 * M + 1) ^ (k + 1)) :=
          Finset.sum_le_sum fun y _ =>
            Nat.pow_le_pow_right (by norm_num) (card_torusBall_le y M)
      _ = ballD.card * 2 ^ ((2 * M + 1) ^ (k + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * D + 1) ^ (k + 1) * 2 ^ ((2 * M + 1) ^ (k + 1)) :=
          Nat.mul_le_mul_right _ (card_torusBall_le x D)
      _ ≤ (3 * D) ^ (k + 1) * 2 ^ ((2 * M + 1) ^ (k + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  calc ((thinWitnesses D M x).card : ℝ)
      ≤ (((3 * D) ^ (k + 1) * 2 ^ ((2 * M + 1) ^ (k + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = (3 : ℝ) ^ (k + 1) * ((2 ^ ((2 * M + 1) ^ (k + 1)) : ℕ) : ℝ) * (D : ℝ) ^ (k + 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
        ring

private def slotUnion {L : ℕ} {B : Type} (b₀ : B) (F : Finset (TorusSite (k + 1) L))
    (φ : ∀ x ∈ F, Finset (TorusSite (k + 1) L)) : Finset (TSlots (k + 1) L B) :=
  F.attach.biUnion fun x => (φ x.1 x.2).image fun w => (w, Sum.inl b₀)

private lemma slotUnion_mem_realSlots {L : ℕ} {B : Type} (b₀ : B)
    {F : Finset (TorusSite (k + 1) L)} {φ : ∀ x ∈ F, Finset (TorusSite (k + 1) L)} :
    ∀ j ∈ slotUnion b₀ F φ, j ∈ realSlots (k + 1) L B := by
  intro j hj
  simp only [slotUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hj
  rcases hj with ⟨_, _, _, rfl⟩
  exact ⟨b₀, rfl⟩

private lemma card_slotUnion {L : ℕ} [NeZero L] {B : Type} (b₀ : B)
    {D M : ℕ} {F : Finset (TorusSite (k + 1) L)}
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ((D : ℝ) + (M : ℝ)) < dist (pos x) (pos y))
    {φ : ∀ x ∈ F, Finset (TorusSite (k + 1) L)}
    (hφ : φ ∈ F.pi (thinWitnesses D M)) :
    (slotUnion b₀ F φ).card = 2 * (k + 1) * F.card := by
  have hdisj : (F.attach : Set {x // x ∈ F}).PairwiseDisjoint
      (fun x => (φ x.1 x.2).image fun w => ((w, Sum.inl b₀) : TSlots (k + 1) L B)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_image] at hv₁ hv₂
    rcases hv₁ with ⟨w₁, hw₁, rfl⟩
    rcases hv₂ with ⟨w₂, hw₂, heq⟩
    have hw : w₂ = w₁ := (Prod.mk.inj heq).1
    rw [hw] at hw₂
    have hd1 := dist_of_mem_thinWitnesses (Finset.mem_pi.mp hφ x₁.1 x₁.2) hw₁
    have hd2 := dist_of_mem_thinWitnesses (Finset.mem_pi.mp hφ x₂.1 x₂.2) hw₂
    have htri := dist_triangle (pos x₁.1) (pos w₁) (pos x₂.1)
    rw [dist_comm (pos x₁.1) (pos w₁)] at htri
    have hxne : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
    linarith [hsep x₁.1 x₁.2 x₂.1 x₂.2 hxne]
  have hinj : Function.Injective (fun w : TorusSite (k + 1) L =>
      ((w, Sum.inl b₀) : TSlots (k + 1) L B)) :=
    fun _ _ h => (Prod.mk.inj h).1
  rw [slotUnion, Finset.card_biUnion hdisj]
  have hterm : ∀ x ∈ F.attach,
      ((φ x.1 x.2).image fun w => ((w, Sum.inl b₀) : TSlots (k + 1) L B)).card = 2 * (k + 1) := by
    intro x _
    rw [Finset.card_image_of_injective _ hinj]
    have hx := Finset.mem_pi.mp hφ x.1 x.2
    simp only [thinWitnesses, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]

private lemma two_rpow_one_div_hundred_le : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 4 / 3 := by
  have ha : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hb : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 / 3 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num : (0 : ℝ) ≤ 4 / 3) ?_
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [hpow]
    norm_num
  linarith

private lemma localGrowth_slotUnion {L : ℕ} [NeZero L] {B : Type} (b₀ : B)
    {D M : ℕ} {F : Finset (TorusSite (k + 1) L)} {G : ℝ}
    (hG : ((2 * (k + 1) : ℕ) : ℝ) * 4 ≤ G)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * ((D : ℝ) + (M : ℝ)) < dist (pos x) (pos y))
    (hF : localGrowth pos ((1 : ℝ) / 100) 3 F)
    {φ : ∀ x ∈ F, Finset (TorusSite (k + 1) L)}
    (hφ : φ ∈ F.pi (thinWitnesses D M)) :
    localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) G (slotUnion b₀ F φ) := by
  intro X h hh
  let F' := F.filter fun x => dist (pos x) X ≤ h + (D : ℝ) + (M : ℝ)
  let F'' := F.attach.filter fun x => dist (pos x.1) X ≤ h + (D : ℝ) + (M : ℝ)
  have hsub : (slotUnion b₀ F φ).filter (fun v => dist (pos v.1) X ≤ h) ⊆
      F''.biUnion (fun x => (φ x.1 x.2).image fun w => (w, Sum.inl b₀)) := by
    intro v hv
    simp only [Finset.mem_filter, slotUnion, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image] at hv ⊢
    rcases hv with ⟨⟨⟨x, hx⟩, w, hw, rfl⟩, hdv⟩
    refine ⟨⟨x, hx⟩, ?_, w, hw, rfl⟩
    simp only [F'', Finset.mem_filter, Finset.mem_attach, true_and]
    have hwx := dist_of_mem_thinWitnesses (Finset.mem_pi.mp hφ x hx) hw
    have htri := dist_triangle (pos x) (pos w) X
    rw [dist_comm (pos x) (pos w)] at htri
    linarith
  have hcard_le : ((slotUnion b₀ F φ).filter fun v => dist (pos v.1) X ≤ h).card ≤
      F''.card * (2 * (k + 1)) := by
    calc ((slotUnion b₀ F φ).filter fun v => dist (pos v.1) X ≤ h).card
        ≤ (F''.biUnion fun x => (φ x.1 x.2).image fun w => (w, Sum.inl b₀)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ F'', ((φ x.1 x.2).image fun w => (w, Sum.inl b₀)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ F'', (2 * (k + 1)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hx := Finset.mem_pi.mp hφ x.1 x.2
          simp only [thinWitnesses, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.card_image_le.trans hx.1.le
      _ = F''.card * (2 * (k + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_eq : F''.card = F'.card := by
    rw [← Finset.card_image_of_injective F'' Subtype.val_injective]
    congr 1
    ext x
    simp only [F'', F', Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, hdy, rfl⟩; exact ⟨hy, hdy⟩
    · rintro ⟨hx, hdx⟩; exact ⟨⟨x, hx⟩, hdx, rfl⟩
  have hpow_nn : 0 ≤ (1 + h) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg (by linarith) _
  have hF'_le : (F'.card : ℝ) ≤ 4 * (1 + h) ^ ((1 : ℝ) / 100) := by
    by_cases hDM : h ≤ (D : ℝ) + (M : ℝ)
    · have hcard1 : F'.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        by_contra hne
        simp only [F', Finset.mem_filter] at hx hy
        have htri := dist_triangle_right (pos x) (pos y) X
        linarith [hsep x hx.1 y hy.1 hne]
      have h1 : (F'.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      have hpow1 : (1 : ℝ) ≤ (1 + h) ^ ((1 : ℝ) / 100) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    · push_neg at hDM
      have hF'sub : F' ⊆ F.filter fun x => dist (pos x) X ≤ 2 * h := by
        intro x hx
        simp only [F', Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, by linarith⟩
      have hc1 : (F'.card : ℝ) ≤ ((F.filter fun x => dist (pos x) X ≤ 2 * h).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hF'sub)
      have hc2 : ((F.filter fun x => dist (pos x) X ≤ 2 * h).card : ℝ) ≤
          3 * (1 + 2 * h) ^ ((1 : ℝ) / 100) :=
        hF X (2 * h) (by linarith)
      have h12 : (1 + 2 * h) ^ ((1 : ℝ) / 100) ≤ (2 * (1 + h)) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hmul : (2 * (1 + h)) ^ ((1 : ℝ) / 100) =
          (2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + h) ^ ((1 : ℝ) / 100) :=
        Real.mul_rpow (by norm_num) (by linarith)
      have h2pow := two_rpow_one_div_hundred_le
      nlinarith
  calc (((slotUnion b₀ F φ).filter fun v => dist (pos v.1) X ≤ h).card : ℝ)
      ≤ ((F'.card * (2 * (k + 1)) : ℕ) : ℝ) := by
        rw [← hcard_eq]; exact Nat.cast_le.mpr hcard_le
    _ = ((2 * (k + 1) : ℕ) : ℝ) * (F'.card : ℝ) := by push_cast; ring
    _ ≤ ((2 * (k + 1) : ℕ) : ℝ) * (4 * (1 + h) ^ ((1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left hF'_le (Nat.cast_nonneg _)
    _ = (((2 * (k + 1) : ℕ) : ℝ) * 4) * (1 + h) ^ ((1 : ℝ) / 100) := by ring
    _ ≤ G * (1 + h) ^ ((1 : ℝ) / 100) := mul_le_mul_of_nonneg_right hG hpow_nn

private lemma sum_thin_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r D M : ℕ} {δ θ G p : ℝ} (b₀ : B)
    (hmass : ∀ base, 0 ≤ P.mass r δ θ base)
    (hpin : ∀ U : Finset (TSlots (k + 1) L B),
      (∀ j ∈ U, j ∈ realSlots (k + 1) L B) →
      localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) G U →
      ∑ base, P.mass r δ θ base * (if ∀ j ∈ U, j ∉ P.holes r base then (1 : ℝ) else 0) ≤
        p ^ U.card)
    (hG : ((2 * (k + 1) : ℕ) : ℝ) * 4 ≤ G)
    {F : Finset (TorusSite (k + 1) L)}
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * ((D : ℝ) + (M : ℝ)) < dist (pos x) (pos y))
    (hF : localGrowth pos ((1 : ℝ) / 100) 3 F) :
    ∑ base, P.mass r δ θ base *
        (if ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ (D : ℝ) ∧ P.Thin r base M y then (1 : ℝ) else 0) ≤
      (∏ x ∈ F, ((thinWitnesses D M x).card : ℝ)) * (p ^ (2 * (k + 1))) ^ F.card := by
  have hsep2 : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ((D : ℝ) + (M : ℝ)) < dist (pos x) (pos y) := by
    intro x hx y hy hne
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith [hsep x hx y hy hne]
  have hpt : ∀ base : Fin (P.last r + 1) → Bool,
      P.mass r δ θ base *
        (if ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ (D : ℝ) ∧ P.Thin r base M y then (1 : ℝ) else 0) ≤
      ∑ φ ∈ F.pi (thinWitnesses D M),
        P.mass r δ θ base * (if ∀ j ∈ slotUnion b₀ F φ, j ∉ P.holes r base then (1 : ℝ) else 0) := by
    intro base
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hmass base)
    by_cases hEv : ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ (D : ℝ) ∧ P.Thin r base M y
    · rw [if_pos hEv]
      have hex : ∀ x ∈ F, ∃ A ∈ thinWitnesses D M x, ∀ w ∈ A, ¬ Free (P.holes r base) w := by
        intro x hx
        rcases hEv x hx with ⟨y, hdy, A, hAcard, hAw⟩
        refine ⟨A, ?_, fun w hw => (hAw w hw).2⟩
        simp only [thinWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hAcard, y, hdy, fun w hw => (hAw w hw).1⟩
      let φ : ∀ x ∈ F, Finset (TorusSite (k + 1) L) := fun x hx => (hex x hx).choose
      have hφ_mem : φ ∈ F.pi (thinWitnesses D M) :=
        Finset.mem_pi.mpr fun x hx => (hex x hx).choose_spec.1
      have hφ_miss : ∀ j ∈ slotUnion b₀ F φ, j ∉ P.holes r base := by
        intro j hj hmem
        simp only [slotUnion, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Finset.mem_image] at hj
        rcases hj with ⟨⟨x, hx⟩, w, hw, rfl⟩
        exact (hex x hx).choose_spec.2 w hw ⟨b₀, hmem⟩
      let g : (∀ x ∈ F, Finset (TorusSite (k + 1) L)) → ℝ := fun ψ =>
        if ∀ j ∈ slotUnion b₀ F ψ, j ∉ P.holes r base then 1 else 0
      have hg_nn : ∀ ψ ∈ F.pi (thinWitnesses D M), 0 ≤ g ψ := fun ψ _ => by
        dsimp only [g]
        split_ifs <;> norm_num
      calc (1 : ℝ) = g φ := (if_pos hφ_miss).symm
        _ ≤ ∑ ψ ∈ F.pi (thinWitnesses D M), g ψ := Finset.single_le_sum hg_nn hφ_mem
    · rw [if_neg hEv]
      exact Finset.sum_nonneg fun ψ _ => by split_ifs <;> norm_num
  calc ∑ base, P.mass r δ θ base *
          (if ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ (D : ℝ) ∧ P.Thin r base M y then (1 : ℝ) else 0)
      ≤ ∑ base, ∑ φ ∈ F.pi (thinWitnesses D M),
          P.mass r δ θ base * (if ∀ j ∈ slotUnion b₀ F φ, j ∉ P.holes r base then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun base _ => hpt base
    _ = ∑ φ ∈ F.pi (thinWitnesses D M), ∑ base,
          P.mass r δ θ base * (if ∀ j ∈ slotUnion b₀ F φ, j ∉ P.holes r base then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _φ ∈ F.pi (thinWitnesses D M), (p ^ (2 * (k + 1))) ^ F.card := by
        refine Finset.sum_le_sum fun φ hφ => ?_
        have hcard := card_slotUnion b₀ hsep2 hφ
        have hreal := slotUnion_mem_realSlots b₀ (F := F) (φ := φ)
        have hlg := localGrowth_slotUnion b₀ hG hsep hF hφ
        calc ∑ base, P.mass r δ θ base *
                (if ∀ j ∈ slotUnion b₀ F φ, j ∉ P.holes r base then (1 : ℝ) else 0)
            ≤ p ^ (slotUnion b₀ F φ).card := hpin _ hreal hlg
          _ = (p ^ (2 * (k + 1))) ^ F.card := by rw [hcard, pow_mul]
    _ = ((F.pi (thinWitnesses D M)).card : ℝ) * (p ^ (2 * (k + 1))) ^ F.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ x ∈ F, ((thinWitnesses D M x).card : ℝ)) * (p ^ (2 * (k + 1))) ^ F.card := by
        rw [Finset.card_pi, Nat.cast_prod]

private lemma pin_bound_eventually_r {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (P : TorusRound C L B m₀ c₀ w₀) (ch : HeisenbergDyson.Range.Charts C)
    {s : ℕ} {T θ : ℝ} (hT : 0 < T) (hs_le : (s : ℝ) ≤ T / 3)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hδ : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
      ∀ (N Q : ℕ) (a b : Fin (N + 1) → TSlots (k + 1) L B) (rates : Fin (N + 1) → ℝ),
        TorusScheme P.q P.a P.b P.w (s : ℝ) δ θ N Q a b rates →
        ∀ E : Set (Fin (N + 1) × TSlots (k + 1) L B),
        (∀ z, z.2 ∉ realSlots (k + 1) L B → z ∈ E) →
        ∀ (t : Fin (N + 1)) (J : Finset (TSlots (k + 1) L B)),
        (∀ j ∈ J, j ∈ realSlots (k + 1) L B) →
        localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) J →
        (∑ c, Exposure.layerMass (finRotate (N + 1)) a b E rates c *
          (if ∀ j ∈ J, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c E t
            then (1 : ℝ) else 0)) ≤ ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ J.card) :
    ∀ᶠ r : ℕ in atTop,
      (∀ base, 0 ≤ P.mass r (T / r) θ base) ∧
      ∀ U : Finset (TSlots (k + 1) L B),
        (∀ j ∈ U, j ∈ realSlots (k + 1) L B) →
        localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) U →
        ∑ base, P.mass r (T / r) θ base *
            (if ∀ j ∈ U, j ∉ P.holes r base then (1 : ℝ) else 0) ≤
          ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ U.card := by
  have hr_pins := (tendsto_const_div_atTop_nhds_zero_nat T).eventually hδ
  filter_upwards [hr_pins, eventually_ge_atTop (max 6 (⌈T⌉₊ + 1))] with r hr hr_ge
  have hr6 : 6 ≤ r := (le_max_left _ _).trans hr_ge
  have hrT : ⌈T⌉₊ + 1 ≤ r := (le_max_right _ _).trans hr_ge
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < T / (r : ℝ) := div_pos hT hr_pos
  have hT_le_r : T ≤ (r : ℝ) := by
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : (⌈T⌉₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show ⌈T⌉₊ ≤ r by omega)
    linarith
  have hδ_le2 : T / (r : ℝ) ≤ 2 := by
    have h1 : T / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hT_le_r
    linarith
  have hroom : 2 * (⌊(s : ℝ) / (T / (r : ℝ))⌋₊ + 1) ≤ r := by
    have hdiv_nn : 0 ≤ (s : ℝ) / (T / (r : ℝ)) := by positivity
    have hdiv_le : (s : ℝ) / (T / (r : ℝ)) ≤ (r : ℝ) / 3 := by
      rw [div_div_eq_mul_div]
      have h1 : (s : ℝ) * (r : ℝ) ≤ T / 3 * (r : ℝ) :=
        mul_le_mul_of_nonneg_right hs_le hr_pos.le
      have h2 : (s : ℝ) * (r : ℝ) / T ≤ T / 3 * (r : ℝ) / T :=
        div_le_div_of_nonneg_right h1 hT.le
      have h3 : T / 3 * (r : ℝ) / T = (r : ℝ) / 3 := by
        calc T / 3 * (r : ℝ) / T = (T / T) * ((r : ℝ) / 3) := by ring
          _ = 1 * ((r : ℝ) / 3) := by rw [div_self hT.ne']
          _ = (r : ℝ) / 3 := one_mul _
      linarith
    have hfl : (⌊(s : ℝ) / (T / (r : ℝ))⌋₊ : ℝ) ≤ (r : ℝ) / 3 :=
      (Nat.floor_le hdiv_nn).trans hdiv_le
    have hr6' : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
    have hroom_real : ((2 * (⌊(s : ℝ) / (T / (r : ℝ))⌋₊ + 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast; linarith
    exact Nat.cast_le.mp hroom_real
  have hsch : TorusScheme P.q P.a P.b P.w (s : ℝ) (T / r) θ (P.last r) P.Q
      (P.ma r) (P.mb r) (P.rate r (T / r) θ) :=
    P.scheme hc₀ ⟨hδ_pos.le, hδ_le2⟩ ⟨hθ0, hθ1⟩ hroom
  refine ⟨fun base => mass_nonneg P r hsch.unit base, fun U hUreal hUlg => ?_⟩
  exact hr hδ_pos (P.last r) P.Q (P.ma r) (P.mb r) (P.rate r (T / r) θ) hsch
    (Field.outer (realSlots (k + 1) L B)) (fun _ hz => hz) 0 U hUreal hUlg

private lemma rpow_scale_le {s : ℕ} {T : ℝ} (hT : 0 < T) (hs : T / 4 ≤ (s : ℝ)) :
    ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1)) ≤
      (4 : ℝ) ^ ((20 / 11 : ℝ) * (k + 1)) * T ^ (-(20 / 11 : ℝ) * (k + 1)) := by
  have heq : ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1)) =
      (s : ℝ) ^ (-(20 / 11 : ℝ) * (k + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s)]
    congr 1
    push_cast
    ring
  rw [heq]
  have hexp_np : -(20 / 11 : ℝ) * (k + 1) ≤ 0 := by
    have hk0 : (0 : ℝ) ≤ (k + 1) := by positivity
    nlinarith
  have hle : (s : ℝ) ^ (-(20 / 11 : ℝ) * (k + 1)) ≤
      (T / 4) ^ (-(20 / 11 : ℝ) * (k + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hs hexp_np
  have hT4 : (T / 4) ^ (-(20 / 11 : ℝ) * (k + 1)) =
      (4 : ℝ) ^ ((20 / 11 : ℝ) * (k + 1)) * T ^ (-(20 / 11 : ℝ) * (k + 1)) := by
    rw [Real.div_rpow hT.le (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : (4 : ℝ) ^ (-(20 / 11 : ℝ) * (k + 1)) =
        ((4 : ℝ) ^ ((20 / 11 : ℝ) * (k + 1)))⁻¹ := by
      rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h4, div_inv_eq_mul, mul_comm]
  linarith

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  revert hf hfg
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert a s ha ih =>
    intro hf hfg
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    obtain ⟨hfs_nn, hfs_le⟩ := ih
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg hfa hfs_nn, mul_le_mul hga hfs_le hfs_nn (hfa.trans hga)⟩

/-- **Thin places at many separated sites.** `T` is the length of the period. -/
theorem thin_family (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B] [Nonempty B]
    (m₀ : ℕ) (c₀ w₀ : ℝ) (hc₀ : 0 ≤ c₀) (hw₀ : 0 < w₀) (M : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ T : ℝ, K ≤ T → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (P : TorusRound C L B m₀ c₀ w₀) (θ : ℝ), (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ → θ ≤ 1 →
        ∀ᶠ r : ℕ in atTop, ∀ (D : ℕ) (F : Finset (TorusSite (k + 1) L)), 1 ≤ D →
          (∀ x ∈ F, ∀ y ∈ F, x ≠ y → K * (D + 1) < dist (pos x) (pos y)) →
          localGrowth pos ((1 : ℝ) / 100) 3 F →
          ∑ base, P.mass r (T / r) θ base * (if ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ D ∧
              P.Thin r base M y then (1 : ℝ) else 0) ≤
            (K * (D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1))) ^ F.card := by
  obtain ⟨ch, hch⟩ := exists_chart_growth C
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨r₁, hr₁, hpins⟩ := torus_pins hk ch B w₀ hw₀
  let cM : ℕ := 2 ^ ((2 * M + 1) ^ (k + 1))
  let K₀ : ℝ := (3 : ℝ) ^ (k + 1) * (cM : ℝ) * (4 : ℝ) ^ ((20 / 11 : ℝ) * (k + 1))
  let K : ℝ := max (max 1 (12 * ((r₁ : ℝ) + 1))) (max (4 * ((M : ℝ) + 1)) K₀)
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKr₁ : 12 * ((r₁ : ℝ) + 1) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKM : 4 * ((M : ℝ) + 1) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKK₀ : K₀ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK1, ?_⟩
  intro T hT
  have hT12 : 12 * ((r₁ : ℝ) + 1) ≤ T := hKr₁.trans hT
  have hr₁_real : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hT_pos : 0 < T := by linarith
  let s : ℕ := ⌊T / 3⌋₊
  have hs_le : (s : ℝ) ≤ T / 3 := Nat.floor_le (by linarith)
  have hs_gt : T / 3 < (s : ℝ) + 1 := Nat.lt_floor_add_one (T / 3)
  have hs_ge_r₁ : r₁ ≤ s := Nat.le_floor (by linarith)
  have hs_ge_T4 : T / 4 ≤ (s : ℝ) := by linarith
  filter_upwards [hpins s hs_ge_r₁] with L hL
  intro hLne P θ hθL hθ1
  have hθ0 : 0 ≤ θ := (Real.rpow_nonneg (Nat.cast_nonneg L) _).trans hθL
  haveI : NeZero P.q := ⟨P.q_pos.ne'⟩
  have hδ := hL P.q P.a P.b P.w P.pattern θ hθL hθ1
  filter_upwards [pin_bound_eventually_r hc₀ P ch hT_pos hs_le hθ0 hθ1 hδ] with r ⟨hmass, hpin⟩
  intro D F hD hsep hF
  have hsep4 : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * ((D : ℝ) + (M : ℝ)) < dist (pos x) (pos y) := by
    intro x hx y hy hne
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have h1 : 4 * ((D : ℝ) + (M : ℝ)) ≤ 4 * ((M : ℝ) + 1) * ((D : ℝ) + 1) := by nlinarith
    have h2 : 4 * ((M : ℝ) + 1) * ((D : ℝ) + 1) ≤ K * ((D : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hKM (by positivity)
    have h3 : K * ((D : ℝ) + 1) < dist (pos x) (pos y) := by simpa using hsep x hx y hy hne
    linarith
  have hunion := sum_thin_le P b₀ hmass hpin hch hsep4 hF
  have hprod : ∏ x ∈ F, ((thinWitnesses D M x).card : ℝ) ≤
      ((3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1)) ^ F.card := by
    calc ∏ x ∈ F, ((thinWitnesses D M x).card : ℝ)
        ≤ ∏ _x ∈ F, ((3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1)) :=
          (prod_le_prod_real F
            (f := fun x => ((thinWitnesses D M x).card : ℝ))
            (g := fun _ => (3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1))
            (fun _ _ => Nat.cast_nonneg _)
            (fun x _ => card_thinWitnesses_le hD x)).2
      _ = ((3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1)) ^ F.card := Finset.prod_const _
  have hp_pow : ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1)) ≤
      (4 : ℝ) ^ ((20 / 11 : ℝ) * (k + 1)) * T ^ (-(20 / 11 : ℝ) * (k + 1)) :=
    rpow_scale_le hT_pos hs_ge_T4
  have hbase_le : (3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1) *
        ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1)) ≤
      K * (D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1)) := by
    calc (3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1) *
          ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1))
        ≤ (3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1) *
          ((4 : ℝ) ^ ((20 / 11 : ℝ) * (k + 1)) * T ^ (-(20 / 11 : ℝ) * (k + 1))) :=
          mul_le_mul_of_nonneg_left hp_pow (by positivity)
      _ = K₀ * ((D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1))) := by
          dsimp only [K₀]; ring
      _ ≤ K * ((D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1))) :=
          mul_le_mul_of_nonneg_right hKK₀
            (mul_nonneg (by positivity) (Real.rpow_nonneg hT_pos.le _))
      _ = K * (D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1)) := by ring
  have hp_nn : 0 ≤ ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1)) :=
    pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) _
  calc ∑ base, P.mass r (T / r) θ base *
          (if ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ D ∧ P.Thin r base M y then (1 : ℝ) else 0)
      ≤ (∏ x ∈ F, ((thinWitnesses D M x).card : ℝ)) *
          (((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1))) ^ F.card := hunion
    _ ≤ ((3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1)) ^ F.card *
          (((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1))) ^ F.card :=
        mul_le_mul_of_nonneg_right hprod (pow_nonneg hp_nn _)
    _ = ((3 : ℝ) ^ (k + 1) * (cM : ℝ) * (D : ℝ) ^ (k + 1) *
          ((s : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1))) ^ F.card := (mul_pow _ _ _).symm
    _ ≤ (K * (D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1))) ^ F.card :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) hp_nn) hbase_le F.card

end HeisenbergDyson.Torus.TorusRound
