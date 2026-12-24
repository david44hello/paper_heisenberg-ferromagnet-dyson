-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusThin

@[expose] public section

/-!
# Bad boxes on the torus do not cross

Around every site the torus is divided into boxes of the side `J`, a multiple of the length of the period.
A box is bad if one of the three disturbances occurs near it. The bad boxes form small clusters.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.SparseWitness
  OAI.Heisenberg.Exposure HeisenbergDyson.Range

namespace HeisenbergDyson.Torus.TorusRound

open HeisenbergDyson.Range (crossing_tail)

variable {k : ℕ}

private lemma mass_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool) :
    0 ≤ P.mass r δ θ base := by
  unfold mass
  apply Exposure.layerMass_nonneg
  all_goals first
    | exact hp
    | exact fun t => (hp t).1
    | exact fun t => (hp t).2
    | exact fun t => P.ne _

attribute [local irreducible] mass Thin Chain Flag

private lemma ite_eq_ite_of_iff {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) {α : Type*} (a b : α) :
    @ite α P dP a b = @ite α Q dQ a b := by
  cases dP with
  | isFalse hP =>
    cases dQ with
    | isFalse _ => rfl
    | isTrue hQ => exact absurd (h.mpr hQ) hP
  | isTrue hP =>
    cases dQ with
    | isFalse hQ => exact absurd (h.mp hP) hQ
    | isTrue _ => rfl

private lemma norm_nsmul_site {d : ℕ} (J : ℕ) (u : Geometry.Site d) :
    ‖J • u‖ = (J : ℝ) * ‖u‖ := by
  have hcoord : ∀ i : Fin d, ‖(J • u) i‖ = (J : ℝ) * ‖u i‖ := by
    intro i
    rw [Pi.smul_apply, nsmul_eq_mul]
    simp [Int.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg J : (0 : ℝ) ≤ J),
      abs_of_nonneg (Nat.cast_nonneg J : (0 : ℤ) ≤ J)]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg J) (norm_nonneg u))]
    intro i
    rw [hcoord i]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (Nat.cast_nonneg J)
  · by_cases hJ : J = 0
    · subst hJ; simp
    · have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
      rw [← le_div_iff₀' hJpos]
      rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hJpos.le)]
      intro i
      rw [le_div_iff₀' hJpos, ← hcoord i]
      exact norm_le_pi_norm (J • u) i

private lemma dist_move_scale {d L : ℕ} [NeZero L] (x : TorusSite d L) (J : ℕ) {w : ℝ}
    (hw : 4 * (J : ℝ) * w ≤ (L : ℝ)) {z z' : Geometry.Site d} (hz : ‖z‖ ≤ w) (hz' : ‖z'‖ ≤ w) :
    dist (pos (move x (J • z))) (pos (move x (J • z'))) = (J : ℝ) * dist z z' := by
  have hsub : J • z - J • z' = J • (z - z') := by
    ext i
    simp [nsmul_eq_mul]
    ring
  have hnorm : ‖J • z - J • z'‖ = (J : ℝ) * ‖z - z'‖ := by
    rw [hsub, norm_nsmul_site]
  have hle : 2 * ‖J • z - J • z'‖ ≤ (L : ℝ) := by
    rw [hnorm]
    have htri : ‖z - z'‖ ≤ 2 * w := by
      calc ‖z - z'‖ ≤ ‖z‖ + ‖z'‖ := norm_sub_le z z'
        _ ≤ w + w := add_le_add hz hz'
        _ = 2 * w := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  rw [dist_move_eq x (J • z) (J • z') hle, hnorm, dist_eq_norm]

private lemma exists_separated_subset {d : ℕ} (F : Finset (Geometry.Site d)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ F' ⊆ F, (∀ x ∈ F', ∀ y ∈ F', x ≠ y → R < dist x y) ∧
      ∀ z ∈ F, ∃ y ∈ F', dist z y ≤ R := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert u s hus ih =>
    rcases ih with ⟨F', hF's, hsep, hcov⟩
    by_cases hu : ∃ y ∈ F', dist u y ≤ R
    · refine ⟨F', hF's.trans (Finset.subset_insert u s), hsep, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact hu
      · exact hcov z hzs
    · push_neg at hu
      refine ⟨insert u F', Finset.insert_subset_insert u hF's, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hu y hy'
        · rw [dist_comm]; exact hu x hx'
        · exact hsep x hx' y hy' hxy
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact ⟨z, Finset.mem_insert_self z F', by simpa using hR⟩
        · rcases hcov z hzs with ⟨y, hy, hzy⟩
          exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩

private lemma card_le_mul_separated {d : ℕ} {F F' : Finset (Geometry.Site d)} {α R : ℝ} {m : ℕ}
    (hR : 0 ≤ R) (hF : Sparse α 1 F) (hcov : ∀ z ∈ F, ∃ y ∈ F', dist z y ≤ R)
    (hm : (1 + R) ^ α ≤ (m : ℝ)) : F.card ≤ m * F'.card := by
  have hsub : F ⊆ F'.biUnion (fun y => F.filter (fun z => dist z y ≤ R)) := by
    intro z hz
    rcases hcov z hz with ⟨y, hy, hzy⟩
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hz, hzy⟩⟩
  calc F.card
      ≤ (F'.biUnion (fun y => F.filter (fun z => dist z y ≤ R))).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ F', (F.filter (fun z => dist z y ≤ R)).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ F', m := by
        apply Finset.sum_le_sum
        intro y _
        have h1 : ((F.filter (fun z => dist z y ≤ R)).card : ℝ) ≤ (m : ℝ) := by
          have := hF y R hR
          linarith
        exact_mod_cast h1
    _ = m * F'.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma localGrowth_image_scale {d L : ℕ} [NeZero L] (x : TorusSite d L) (J : ℕ)
    (hJ2 : 2 ≤ J) {w : ℝ} (hw : 4 * (J : ℝ) * w ≤ (L : ℝ))
    {F F₁ : Finset (Geometry.Site d)} (hF₁F : F₁ ⊆ F) (hF : Sparse ((1 : ℝ) / 100) 1 F)
    (hwin : ∀ z ∈ F₁, ‖z‖ ≤ w) :
    localGrowth pos ((1 : ℝ) / 100) 3 (F₁.image fun z => move x (J • z)) := by
  intro X t ht
  set S := F₁.image (fun z => move x (J • z))
  by_cases hne : (S.filter fun u => dist (pos u) X ≤ t).Nonempty
  · rcases hne with ⟨u₀, hu₀⟩
    rw [Finset.mem_filter] at hu₀
    rcases Finset.mem_image.mp hu₀.1 with ⟨z₀, hz₀, rfl⟩
    have hsub : S.filter (fun u => dist (pos u) X ≤ t) ⊆
        (F.filter fun z => dist z z₀ ≤ t).image (fun z => move x (J • z)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rcases Finset.mem_image.mp hu.1 with ⟨z, hz, rfl⟩
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hF₁F hz, ?_⟩, rfl⟩
      have hdist : dist (pos (move x (J • z))) (pos (move x (J • z₀))) = (J : ℝ) * dist z z₀ :=
        dist_move_scale x J hw (hwin z hz) (hwin z₀ hz₀)
      have htri : dist (pos (move x (J • z))) (pos (move x (J • z₀))) ≤ 2 * t := by
        calc dist (pos (move x (J • z))) (pos (move x (J • z₀)))
            ≤ dist (pos (move x (J • z))) X + dist X (pos (move x (J • z₀))) := dist_triangle _ _ _
          _ = dist (pos (move x (J • z))) X + dist (pos (move x (J • z₀))) X := by rw [dist_comm X]
          _ ≤ t + t := add_le_add hu.2 hu₀.2
          _ = 2 * t := by ring
      have hJreal : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ2
      nlinarith [dist_nonneg (x := z) (y := z₀)]
    have hcard : ((S.filter fun u => dist (pos u) X ≤ t).card : ℝ) ≤
        ((F.filter fun z => dist z z₀ ≤ t).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hsp := hF z₀ t ht
    have hpow : 0 ≤ (1 + t) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg (by linarith) _
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)

private lemma image_card_scale {d L : ℕ} [NeZero L] (x : TorusSite d L) (J : ℕ) (hJ : 1 ≤ J)
    {w : ℝ} (hw : 4 * (J : ℝ) * w ≤ (L : ℝ))
    {F₁ : Finset (Geometry.Site d)} (hwin : ∀ z ∈ F₁, ‖z‖ ≤ w) :
    (F₁.image fun z => move x (J • z)).card = F₁.card := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  apply Finset.card_image_of_injOn
  intro z hz z' hz' heq
  have heq' : move x (J • z) = move x (J • z') := heq
  have hdist := dist_move_scale x J hw (hwin z (Finset.mem_coe.mp hz))
    (hwin z' (Finset.mem_coe.mp hz'))
  rw [heq', dist_self] at hdist
  exact dist_eq_zero.mp ((mul_eq_zero.mp hdist.symm).resolve_left hJ_pos.ne')

private lemma image_sep {d L : ℕ} [NeZero L] (x : TorusSite d L) (J : ℕ) (hJ : 1 ≤ J)
    {w R c₃ : ℝ} (hw : 4 * (J : ℝ) * w ≤ (L : ℝ)) (hR : R ≤ (J : ℝ) * c₃)
    {F₁ : Finset (Geometry.Site d)} (hwin : ∀ z ∈ F₁, ‖z‖ ≤ w)
    (hsep : ∀ z ∈ F₁, ∀ z' ∈ F₁, z ≠ z' → c₃ < dist z z') :
    ∀ u ∈ F₁.image (fun z => move x (J • z)), ∀ v ∈ F₁.image (fun z => move x (J • z)),
      u ≠ v → R < dist (pos u) (pos v) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨z', hz', rfl⟩
  have hzz' : z ≠ z' := fun he => huv (congrArg (fun a => move x (J • a)) he)
  rw [dist_move_scale x J hw (hwin z hz) (hwin z' hz')]
  exact lt_of_le_of_lt hR (mul_lt_mul_of_pos_left (hsep z hz z' hz' hzz') hJ_pos)

private lemma crosses_truncate {d : ℕ} {S : Set (Geometry.Site d)} {ρ w : ℝ}
    (hρ : 0 ≤ ρ) (hw : ρ + 8 ≤ w) (h : Crosses S 0 ρ) :
    Crosses {z | ‖z‖ ≤ w ∧ z ∈ S} 0 ρ := by
  rcases h with ⟨p, n, hp0, hpS, hpstep, hpdist⟩
  have hex : ∃ i, i ≤ n ∧ ρ ≤ dist (p 0) (p i) := ⟨n, le_rfl, hpdist⟩
  let m' := Nat.find hex
  have hm' : m' ≤ n ∧ ρ ≤ dist (p 0) (p m') := Nat.find_spec hex
  have hmin : ∀ j < m', dist (p 0) (p j) < ρ := by
    intro j hj
    have hnot := Nat.find_min hex hj
    push_neg at hnot
    exact hnot (le_trans (le_of_lt hj) hm'.1)
  refine ⟨p, m', hp0, ?_, fun i hi => hpstep i (lt_of_lt_of_le hi hm'.1), hm'.2⟩
  intro i hi
  refine ⟨?_, hpS i (le_trans hi hm'.1)⟩
  have hnorm : ‖p i‖ = dist (p 0) (p i) := by rw [hp0, dist_zero_left]
  rw [hnorm]
  rcases lt_or_eq_of_le hi with hlt | rfl
  · linarith [hmin i hlt]
  · by_cases hm'0 : m' = 0
    · rw [hm'0, dist_self]; linarith
    · have hj : m' - 1 < m' := Nat.sub_lt (Nat.pos_of_ne_zero hm'0) Nat.one_pos
      have hjn : m' - 1 < n := lt_of_lt_of_le hj hm'.1
      have hsucc : m' - 1 + 1 = m' := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm'0)
      have htri : dist (p 0) (p m') ≤ dist (p 0) (p (m' - 1)) + dist (p (m' - 1)) (p (m' - 1 + 1)) := by
        rw [hsucc]; exact dist_triangle _ _ _
      linarith [hmin (m' - 1) hj, hpstep (m' - 1) hjn]

private lemma crosses_sum_le {Ω : Type*} [Fintype Ω] {d : ℕ} (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (S : Ω → Set (Geometry.Site d)) {ρ w B : ℝ} (hρ : 0 ≤ ρ) (hw : ρ + 8 ≤ w)
    (htail : (∑ ω, if Crosses {z | ‖z‖ ≤ w ∧ z ∈ S ω} 0 ρ then W ω else 0) ≤ B) :
    ∑ ω, W ω * (if Crosses (S ω) 0 ρ then (1 : ℝ) else 0) ≤ B := by
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_) htail
  by_cases hcr : Crosses (S ω) 0 ρ
  · have hcrZ : Crosses {z | ‖z‖ ≤ w ∧ z ∈ S ω} 0 ρ := crosses_truncate hρ hw hcr
    rw [if_pos hcr, if_pos hcrZ, mul_one]
  · rw [if_neg hcr, mul_zero]
    split_ifs
    · exact hW ω
    · exact le_rfl

private lemma union_bound_split {Ω : Type*} [Fintype Ω] {α : Type*} [DecidableEq α]
    (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (F' : Finset α) (P₁ P₂ : Ω → α → Prop) (B : Ω → Prop)
    (hB : ∀ ω, B ω → ∀ z ∈ F', P₁ ω z ∨ P₂ ω z)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : ∀ F₁ ⊆ F', F'.card ≤ 2 * F₁.card →
      ∑ ω, W ω * (if ∀ z ∈ F₁, P₁ ω z then (1 : ℝ) else 0) ≤ (s ^ 2) ^ F₁.card)
    (h2 : ∀ F₂ ⊆ F', F'.card ≤ 2 * F₂.card →
      ∑ ω, W ω * (if ∀ z ∈ F₂, P₂ ω z then (1 : ℝ) else 0) ≤ (s ^ 2) ^ F₂.card) :
    (∑ ω, if B ω then W ω else 0) ≤ (2 * s) ^ F'.card := by
  let g : Finset α → Ω → ℝ := fun F₁ ω =>
    if F'.card ≤ 2 * F₁.card then
      if ∀ z ∈ F₁, P₁ ω z then 1 else 0
    else
      if ∀ z ∈ F' \ F₁, P₂ ω z then 1 else 0
  have hg_nonneg : ∀ F₁ ω, 0 ≤ g F₁ ω := by
    intro F₁ ω
    dsimp [g]
    split_ifs <;> norm_num
  have hpt : ∀ ω, (if B ω then W ω else 0) ≤ ∑ F₁ ∈ F'.powerset, W ω * g F₁ ω := by
    intro ω
    by_cases hω : B ω
    · rw [if_pos hω]
      let F₁₀ := F'.filter (fun z => P₁ ω z)
      have hF₁₀_mem : F₁₀ ∈ F'.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hg1 : g F₁₀ ω = 1 := by
        by_cases hcard : F'.card ≤ 2 * F₁₀.card
        · simp only [g, if_pos hcard]
          exact if_pos fun z hz => (Finset.mem_filter.mp hz).2
        · simp only [g, if_neg hcard]
          refine if_pos fun z hz => ?_
          rw [Finset.mem_sdiff] at hz
          exact (hB ω hω z hz.1).resolve_left fun h => hz.2 (Finset.mem_filter.mpr ⟨hz.1, h⟩)
      calc W ω = W ω * g F₁₀ ω := by rw [hg1, mul_one]
        _ ≤ ∑ F₁ ∈ F'.powerset, W ω * g F₁ ω :=
            Finset.single_le_sum (fun F₁ _ => mul_nonneg (hW ω) (hg_nonneg F₁ ω)) hF₁₀_mem
    · rw [if_neg hω]
      exact Finset.sum_nonneg fun F₁ _ => mul_nonneg (hW ω) (hg_nonneg F₁ ω)
  calc (∑ ω, if B ω then W ω else 0)
      ≤ ∑ ω, ∑ F₁ ∈ F'.powerset, W ω * g F₁ ω := Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ F₁ ∈ F'.powerset, ∑ ω, W ω * g F₁ ω := Finset.sum_comm
    _ ≤ ∑ _F₁ ∈ F'.powerset, s ^ F'.card := by
        apply Finset.sum_le_sum
        intro F₁ hF₁
        have hF₁sub : F₁ ⊆ F' := Finset.mem_powerset.mp hF₁
        by_cases hcard : F'.card ≤ 2 * F₁.card
        · simp only [g, if_pos hcard]
          calc (∑ ω, W ω * if ∀ z ∈ F₁, P₁ ω z then (1 : ℝ) else 0)
              ≤ (s ^ 2) ^ F₁.card := h1 F₁ hF₁sub hcard
            _ = s ^ (2 * F₁.card) := by rw [← pow_mul]
            _ ≤ s ^ F'.card := pow_le_pow_of_le_one hs0 hs1 hcard
        · simp only [g, if_neg hcard]
          have hF₂sub : F' \ F₁ ⊆ F' := Finset.sdiff_subset
          have hsum_card : (F' \ F₁).card + F₁.card = F'.card :=
            Finset.card_sdiff_add_card_eq_card hF₁sub
          have hcard₂ : F'.card ≤ 2 * (F' \ F₁).card := by omega
          calc (∑ ω, W ω * if ∀ z ∈ F' \ F₁, P₂ ω z then (1 : ℝ) else 0)
              ≤ (s ^ 2) ^ (F' \ F₁).card := h2 (F' \ F₁) hF₂sub hcard₂
            _ = s ^ (2 * (F' \ F₁).card) := by rw [← pow_mul]
            _ ≤ s ^ F'.card := pow_le_pow_of_le_one hs0 hs1 hcard₂
    _ = (2 * s) ^ F'.card := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_pow]

private lemma thin_term_le {k E J D : ℕ} (hk : 2 ≤ k) {K₂ C₀ T ε : ℝ}
    (hK₂ : 1 ≤ K₂) (hC₀ : 0 ≤ C₀) (hT1 : 1 ≤ T) (hε : 0 < ε)
    (hJ : J = ⌈C₀ * T⌉₊) (hD : D = E * J)
    (hT_bound : K₂ * ((E : ℝ) * (C₀ + 1)) ^ (k + 1) / ε ≤ T) :
    K₂ * (D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1)) ≤ ε := by
  have hTpos : 0 < T := by linarith
  have hK₂pos : 0 < K₂ := by linarith
  have hJ_le : (J : ℝ) ≤ (C₀ + 1) * T := by
    have hlt : (J : ℝ) < C₀ * T + 1 := by
      rw [hJ]
      exact Nat.ceil_lt_add_one (mul_nonneg hC₀ hTpos.le)
    linarith
  have hD_le : (D : ℝ) ≤ (E : ℝ) * (C₀ + 1) * T := by
    rw [hD, Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) E]
  have hD_pow : (D : ℝ) ^ (k + 1) ≤ ((E : ℝ) * (C₀ + 1)) ^ (k + 1) * T ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le (k + 1)
  have hrpow : T ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1)) ≤ T⁻¹ := by
    rw [← Real.rpow_natCast T (k + 1), ← Real.rpow_add hTpos, ← Real.rpow_neg_one T]
    apply Real.rpow_le_rpow_of_exponent_le hT1
    push_cast
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc K₂ * (D : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1))
      ≤ K₂ * (((E : ℝ) * (C₀ + 1)) ^ (k + 1) * T ^ (k + 1)) *
          T ^ (-(20 / 11 : ℝ) * (k + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_pow hK₂pos.le)
          (Real.rpow_nonneg hTpos.le _)
    _ = K₂ * ((E : ℝ) * (C₀ + 1)) ^ (k + 1) *
          (T ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1))) := by ring
    _ ≤ K₂ * ((E : ℝ) * (C₀ + 1)) ^ (k + 1) * T⁻¹ :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = K₂ * ((E : ℝ) * (C₀ + 1)) ^ (k + 1) / T := by rw [div_eq_mul_inv]
    _ ≤ ε := by
        rw [div_le_iff₀ hTpos]
        have hT' := (div_le_iff₀ hε).mp hT_bound
        linarith [show ε * T = T * ε by ring]

private lemma chain_term_le {k E J D r : ℕ} {K₁ T ε : ℝ}
    (hK₁ : 1 ≤ K₁) (hT1 : 1 ≤ T) (hε : 0 < ε)
    (hJ : J = ⌈8 * Real.exp 1 * K₁ * T⌉₊) (hD : D = E * J) (hrJ : J ≤ r)
    (hT_bound : 2 * K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) / ε ≤ T) :
    K₁ * (D : ℝ) ^ (k + 1) *
      ((K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ)) ≤ ε / 2 := by
  have hTpos : 0 < T := by linarith
  have hK₁pos : 0 < K₁ := by linarith
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hCT : 8 * Real.exp 1 * K₁ * T ≤ (J : ℝ) := by
    rw [hJ]
    exact Nat.le_ceil _
  have h8eK₁ : 16 ≤ 8 * Real.exp 1 * K₁ := by nlinarith
  have hTJ : T ≤ (J : ℝ) := by nlinarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith
  have hr_ge_J : (J : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrJ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hmul_rJ : (T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)) ≤ 2 * T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
    nlinarith
  have hbase_le : K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ))) ≤ 2 * K₁ * T := by nlinarith
  have hexpJ : Real.exp (J : ℝ) = Real.exp 1 ^ J := by
    rw [← Real.exp_nat_mul, mul_one]
  have hfacJ : (J : ℝ) ^ J / (J.factorial : ℝ) ≤ Real.exp 1 ^ J := by
    rw [← hexpJ]
    exact Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg J) J
  have hstep : (2 * K₁ * T) ^ J / (J.factorial : ℝ) =
      (2 * K₁ * T / (J : ℝ)) ^ J * ((J : ℝ) ^ J / (J.factorial : ℝ)) := by
    rw [div_pow]
    field_simp [hJ_pos.ne']
  have hterm_le : (K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ) ≤
      (1 / 4 : ℝ) ^ J := by
    calc (K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ)
        ≤ (2 * K₁ * T) ^ J / (J.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_le J) (by positivity)
      _ = (2 * K₁ * T / (J : ℝ)) ^ J * ((J : ℝ) ^ J / (J.factorial : ℝ)) := hstep
      _ ≤ (2 * K₁ * T / (J : ℝ)) ^ J * Real.exp 1 ^ J :=
          mul_le_mul_of_nonneg_left hfacJ (by positivity)
      _ = (2 * K₁ * T * Real.exp 1 / (J : ℝ)) ^ J := by
          rw [← mul_pow, div_mul_eq_mul_div]
      _ ≤ (1 / 4 : ℝ) ^ J := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_iff₀ hJ_pos]
          linarith [show 8 * Real.exp 1 * K₁ * T = 4 * (2 * K₁ * T * Real.exp 1) by ring]
  have hexp4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have h4J : Real.exp (J : ℝ) ≤ 4 ^ J := by
    rw [hexpJ]
    exact pow_le_pow_left₀ (Real.exp_nonneg 1) hexp4 J
  have hpowJ : (J : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ Real.exp (J : ℝ) :=
    Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg J) (k + 2)
  have h14 : (1 / 4 : ℝ) ^ J ≤ ((k + 2).factorial : ℝ) / (J : ℝ) ^ (k + 2) := by
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
    have hmul := (div_le_iff₀ hfac_pos).mp (hpowJ.trans h4J)
    linarith [mul_comm ((4 : ℝ) ^ J) ((k + 2).factorial : ℝ)]
  calc K₁ * (D : ℝ) ^ (k + 1) *
        ((K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ))
      ≤ K₁ * (D : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ J :=
        mul_le_mul_of_nonneg_left hterm_le (by positivity)
    _ ≤ K₁ * (D : ℝ) ^ (k + 1) * (((k + 2).factorial : ℝ) / (J : ℝ) ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left h14 (by positivity)
    _ = K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) / (J : ℝ) := by
        rw [hD, Nat.cast_mul, mul_pow,
          show (J : ℝ) ^ (k + 2) = (J : ℝ) ^ (k + 1) * (J : ℝ) by rw [pow_succ]]
        field_simp [hJ_pos.ne']
    _ ≤ K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) / T := by
        rw [div_le_div_iff₀ hJ_pos hTpos]
        exact mul_le_mul_of_nonneg_left hTJ (by positivity)
    _ ≤ ε / 2 := by
        rw [div_le_div_iff₀ hTpos (by norm_num : (0 : ℝ) < 2)]
        have hT2 := (div_le_iff₀ hε).mp hT_bound
        linarith [
          show K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) * 2 =
            2 * K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) by ring,
          show ε * T = T * ε by ring]

private lemma marks_term_le {k E J r : ℕ} {K₁ T ε τ τ₀ : ℝ}
    (hK₁ : 1 ≤ K₁) (hT1 : 1 ≤ T) (hε : 0 < ε)
    (hJ : J = ⌈8 * Real.exp 1 * K₁ * T⌉₊) (hrJ : J ≤ r)
    (hT_chain : 2 * K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) / ε ≤ T)
    (hτ_le : τ ≤ τ₀)
    (hτ₀_bound : K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) *
      (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1)) * τ₀ ≤ ε / 2) :
    K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) *
      ((K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ) +
        ((E * J : ℕ) : ℝ) ^ (k + 1) * ((T / (r : ℝ)) * (r : ℝ) + 1) * τ) ≤ ε := by
  have hTpos : 0 < T := by linarith only [hT1]
  have hK₁pos : 0 < K₁ := by linarith only [hK₁]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by
    have h1 : 8 * Real.exp 1 * K₁ * T ≤ (J : ℝ) := by rw [hJ]; exact Nat.le_ceil _
    have h2 : 0 < 8 * Real.exp 1 * K₁ * T := by positivity
    linarith only [h1, h2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hJ_pos (Nat.cast_le.mpr hrJ)
  have hchain := chain_term_le hK₁ hT1 hε (r := r) (D := E * J) (k := k) (E := E)
    hJ rfl hrJ hT_chain
  have hflag : K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) *
      (((E * J : ℕ) : ℝ) ^ (k + 1) * ((T / (r : ℝ)) * (r : ℝ) + 1) * τ) ≤ ε / 2 := by
    rw [div_mul_cancel₀ T hr_pos.ne']
    calc K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) * (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1) * τ)
        = K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) * (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1)) * τ := by
          ring
      _ ≤ K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) * (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1)) * τ₀ :=
          mul_le_mul_of_nonneg_left hτ_le (by positivity)
      _ ≤ ε / 2 := hτ₀_bound
  rw [mul_add]
  linarith only [hchain, hflag]

private lemma exists_window {J L : ℕ} {ρ : ℝ} (hJ : 1 ≤ J) (hρ : 0 ≤ ρ)
    (hLρ : 100 * (J : ℝ) * (ρ + 1) ≤ (L : ℝ)) :
    ∃ w : ℝ, 4 * (J : ℝ) * w ≤ (L : ℝ) ∧ ρ + 8 ≤ w := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  refine ⟨(L : ℝ) / (8 * (J : ℝ)), ?_, ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hJL : 0 ≤ (J : ℝ) * (L : ℝ) := mul_nonneg hJ_pos.le (Nat.cast_nonneg L)
    have hdiff : (L : ℝ) * (8 * (J : ℝ)) - 4 * (J : ℝ) * (L : ℝ) = 4 * ((J : ℝ) * (L : ℝ)) := by
      ring
    linarith only [hdiff, hJL]
  · rw [le_div_iff₀ (by positivity)]
    have hJρ : 0 ≤ (J : ℝ) * ρ := mul_nonneg hJ_pos.le hρ
    have hdiff : 100 * (J : ℝ) * (ρ + 1) - (ρ + 8) * (8 * (J : ℝ)) =
        92 * ((J : ℝ) * ρ) + 36 * (J : ℝ) := by
      ring
    linarith only [hLρ, hdiff, hJρ, hJ_pos]

private lemma sep_thin_bound {E J D c₃ : ℕ} {K₁ K₂ : ℝ}
    (hE : 1 ≤ E) (hJ : 1 ≤ J) (hD : D = E * J) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hc₃ : 4 * (E : ℝ) + 2 * K₁ + 2 * K₂ * ((E : ℝ) + 1) + 8 ≤ (c₃ : ℝ)) :
    K₂ * ((D : ℝ) + 1) ≤ (J : ℝ) * (c₃ : ℝ) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hD_eq : (D : ℝ) = (E : ℝ) * (J : ℝ) := by rw [hD, Nat.cast_mul]
  have h1 : (D : ℝ) + 1 ≤ ((E : ℝ) + 1) * (J : ℝ) := by rw [hD_eq]; nlinarith
  have h2 : K₂ * ((D : ℝ) + 1) ≤ K₂ * ((E : ℝ) + 1) * (J : ℝ) := by
    have : K₂ * ((D : ℝ) + 1) ≤ K₂ * (((E : ℝ) + 1) * (J : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have h3 : K₂ * ((E : ℝ) + 1) ≤ (c₃ : ℝ) := by nlinarith
  have h4 : K₂ * ((E : ℝ) + 1) * (J : ℝ) ≤ (c₃ : ℝ) * (J : ℝ) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  linarith

private lemma sep_marks_bound {E J D c₃ : ℕ} {K₁ K₂ : ℝ}
    (hE : 1 ≤ E) (hJ : 1 ≤ J) (hD : D = E * J) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hc₃ : 4 * (E : ℝ) + 2 * K₁ + 2 * K₂ * ((E : ℝ) + 1) + 8 ≤ (c₃ : ℝ)) :
    4 * (D : ℝ) + K₁ * ((J : ℝ) + 1) ≤ (J : ℝ) * (c₃ : ℝ) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hD_eq : (D : ℝ) = (E : ℝ) * (J : ℝ) := by rw [hD, Nat.cast_mul]
  have h1 : 4 * (D : ℝ) + K₁ * ((J : ℝ) + 1) ≤ (4 * (E : ℝ) + 2 * K₁) * (J : ℝ) := by
    rw [hD_eq]; nlinarith
  have h2 : 4 * (E : ℝ) + 2 * K₁ ≤ (c₃ : ℝ) := by nlinarith
  have h3 : (4 * (E : ℝ) + 2 * K₁) * (J : ℝ) ≤ (c₃ : ℝ) * (J : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith

private lemma sparse_union_bound {d L : ℕ} [NeZero L] {Ω : Type*} [Fintype Ω]
    (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (Q₁ Q₂ : Ω → TorusSite d L → Prop)
    {J D c₃ m : ℕ} {R₁ R₂ p s w : ℝ}
    (hJ2 : 2 ≤ J) (hm : (1 + (c₃ : ℝ)) ^ ((1 : ℝ) / 100) ≤ (m : ℝ))
    (hR₁ : R₁ ≤ (J : ℝ) * (c₃ : ℝ)) (hR₂ : R₂ ≤ (J : ℝ) * (c₃ : ℝ))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h2s : 2 * s = p ^ m)
    (h4Jw : 4 * (J : ℝ) * w ≤ (L : ℝ))
    (h1 : ∀ F : Finset (TorusSite d L),
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → R₁ < dist (pos u) (pos v)) →
      localGrowth pos ((1 : ℝ) / 100) 3 F →
      ∑ ω, W ω * (if ∀ u ∈ F, ∃ y, dist (pos y) (pos u) ≤ (D : ℝ) ∧ Q₁ ω y
        then (1 : ℝ) else 0) ≤ (s ^ 2) ^ F.card)
    (h2 : ∀ F : Finset (TorusSite d L),
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → R₂ < dist (pos u) (pos v)) →
      ∑ ω, W ω * (if ∀ u ∈ F, ∃ y, dist (pos y) (pos u) ≤ (D : ℝ) ∧ Q₂ ω y
        then (1 : ℝ) else 0) ≤ (s ^ 2) ^ F.card)
    (x : TorusSite d L)
    (F : Finset (Geometry.Site d)) (hF : Sparse ((1 : ℝ) / 100) 1 F) :
    (∑ ω, if (F : Set (Geometry.Site d)) ⊆
        {z | ‖z‖ ≤ w ∧ ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧
          (Q₁ ω y ∨ Q₂ ω y)} then W ω else 0) ≤ p ^ F.card := by
  have hJ1 : 1 ≤ J := le_trans (by decide : 1 ≤ 2) hJ2
  by_cases hwin : ∀ z ∈ F, ‖z‖ ≤ w
  · obtain ⟨F', hF'sub, hF'sep, hF'cov⟩ := exists_separated_subset F (Nat.cast_nonneg c₃)
    have hcard_F : F.card ≤ m * F'.card :=
      card_le_mul_separated (Nat.cast_nonneg c₃) hF hF'cov hm
    have hB : ∀ ω, ((F : Set (Geometry.Site d)) ⊆
        {z | ‖z‖ ≤ w ∧ ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧
          (Q₁ ω y ∨ Q₂ ω y)}) →
        ∀ z ∈ F', (∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧ Q₁ ω y) ∨
          (∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧ Q₂ ω y) := by
      intro ω hω z hz
      rcases (hω (Finset.mem_coe.mpr (hF'sub hz))).2 with ⟨y, hy, hQ₁ | hQ₂⟩
      · exact Or.inl ⟨y, hy, hQ₁⟩
      · exact Or.inr ⟨y, hy, hQ₂⟩
    have h1' : ∀ F₁ ⊆ F', F'.card ≤ 2 * F₁.card →
        ∑ ω, W ω * (if ∀ z ∈ F₁, ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧ Q₁ ω y
          then (1 : ℝ) else 0) ≤ (s ^ 2) ^ F₁.card := by
      intro F₁ hF₁sub _
      have hwin₁ : ∀ z ∈ F₁, ‖z‖ ≤ w := fun z hz => hwin z (hF'sub (hF₁sub hz))
      have hsep₁ : ∀ z ∈ F₁, ∀ z' ∈ F₁, z ≠ z' → (c₃ : ℝ) < dist z z' :=
        fun z hz z' hz' hzz' => hF'sep z (hF₁sub hz) z' (hF₁sub hz') hzz'
      have hcard_img := image_card_scale x J hJ1 h4Jw hwin₁
      have hsep_img := image_sep x J hJ1 h4Jw hR₁ hwin₁ hsep₁
      have hgrow := localGrowth_image_scale x J hJ2 h4Jw (hF₁sub.trans hF'sub) hF hwin₁
      have htb := h1 (F₁.image fun z => move x (J • z)) hsep_img hgrow
      rw [hcard_img] at htb
      refine le_trans (le_of_eq ?_) htb
      refine Finset.sum_congr rfl fun ω _ =>
        congrArg (W ω * ·) (ite_eq_ite_of_iff ?_ (1 : ℝ) (0 : ℝ))
      constructor
      · intro hP u hu
        rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
        exact hP z hz
      · intro h' z hz
        exact h' (move x (J • z)) (Finset.mem_image_of_mem (fun z => move x (J • z)) hz)
    have h2' : ∀ F₂ ⊆ F', F'.card ≤ 2 * F₂.card →
        ∑ ω, W ω * (if ∀ z ∈ F₂, ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧ Q₂ ω y
          then (1 : ℝ) else 0) ≤ (s ^ 2) ^ F₂.card := by
      intro F₂ hF₂sub _
      have hwin₂ : ∀ z ∈ F₂, ‖z‖ ≤ w := fun z hz => hwin z (hF'sub (hF₂sub hz))
      have hsep₂ : ∀ z ∈ F₂, ∀ z' ∈ F₂, z ≠ z' → (c₃ : ℝ) < dist z z' :=
        fun z hz z' hz' hzz' => hF'sep z (hF₂sub hz) z' (hF₂sub hz') hzz'
      have hcard_img := image_card_scale x J hJ1 h4Jw hwin₂
      have hsep_img := image_sep x J hJ1 h4Jw hR₂ hwin₂ hsep₂
      have hmb := h2 (F₂.image fun z => move x (J • z)) hsep_img
      rw [hcard_img] at hmb
      refine le_trans (le_of_eq ?_) hmb
      refine Finset.sum_congr rfl fun ω _ =>
        congrArg (W ω * ·) (ite_eq_ite_of_iff ?_ (1 : ℝ) (0 : ℝ))
      constructor
      · intro hP u hu
        rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
        exact hP z hz
      · intro h' z hz
        exact h' (move x (J • z)) (Finset.mem_image_of_mem (fun z => move x (J • z)) hz)
    have hsplit := union_bound_split W hW F'
      (fun ω z => ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧ Q₁ ω y)
      (fun ω z => ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧ Q₂ ω y)
      (fun ω => (F : Set (Geometry.Site d)) ⊆
        {z | ‖z‖ ≤ w ∧ ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧
          (Q₁ ω y ∨ Q₂ ω y)})
      hB hs0 hs1
      (fun F₁ hF₁sub hcard => by
        refine le_trans (le_of_eq ?_) (h1' F₁ hF₁sub hcard)
        refine Finset.sum_congr rfl fun ω _ =>
          congrArg (W ω * ·) (ite_eq_ite_of_iff ?_ (1 : ℝ) (0 : ℝ))
        exact Iff.rfl)
      (fun F₂ hF₂sub hcard => by
        refine le_trans (le_of_eq ?_) (h2' F₂ hF₂sub hcard)
        refine Finset.sum_congr rfl fun ω _ =>
          congrArg (W ω * ·) (ite_eq_ite_of_iff ?_ (1 : ℝ) (0 : ℝ))
        exact Iff.rfl)
    calc (∑ ω, if (F : Set (Geometry.Site d)) ⊆
            {z | ‖z‖ ≤ w ∧ ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧
              (Q₁ ω y ∨ Q₂ ω y)} then W ω else 0)
        ≤ (2 * s) ^ F'.card := by
          refine le_trans (le_of_eq ?_) hsplit
          refine Finset.sum_congr rfl fun ω _ => ite_eq_ite_of_iff ?_ (W ω) (0 : ℝ)
          exact Iff.rfl
      _ = (p ^ m) ^ F'.card := by rw [h2s]
      _ = p ^ (m * F'.card) := by rw [← pow_mul]
      _ ≤ p ^ F.card := pow_le_pow_of_le_one hp0 hp1 hcard_F
  · push_neg at hwin
    rcases hwin with ⟨z, hzF, hzw⟩
    have hzero : ∀ ω, ¬ ((F : Set (Geometry.Site d)) ⊆
        {z | ‖z‖ ≤ w ∧ ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧
          (Q₁ ω y ∨ Q₂ ω y)}) := by
      intro ω hsub
      exact not_le_of_gt hzw (hsub (Finset.mem_coe.mpr hzF)).1
    have hsum0 : (∑ ω, if (F : Set (Geometry.Site d)) ⊆
        {z | ‖z‖ ≤ w ∧ ∃ y, dist (pos y) (pos (move x (J • z))) ≤ (D : ℝ) ∧
          (Q₁ ω y ∨ Q₂ ω y)} then W ω else 0) = 0 :=
      Finset.sum_eq_zero fun ω _ => if_neg (hzero ω)
    rw [hsum0]
    exact pow_nonneg hp0 _

/-- **Bad boxes do not cross.** The neighborhoods have the radius `E * J`, `h` rounds have the length
`τ` at most. -/
theorem coarse_crossing (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B]
    [Nonempty B] (m₀ : ℕ) (c₀ w₀ : ℝ) (hc₀ : 0 ≤ c₀) (hw₀ : 0 < w₀) (M E : ℕ) (hE : 1 ≤ E) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ J : ℕ, 1 ≤ J ∧ ∃ c > 0, ∃ η : ℝ, 0 < η ∧ ∃ τ₀ > 0,
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (P : TorusRound C L B m₀ c₀ w₀) (θ : ℝ),
        (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ → θ ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ᶠ r : ℕ in atTop, ∀ h : ℕ,
          h * (T / r) ≤ τ → ∀ (x : TorusSite (k + 1) L) (ρ : ℝ), 0 ≤ ρ → 100 * J * (ρ + 1) ≤ L →
            ∑ base, P.mass r (T / r) θ base *
              (if Crosses {z : Fin (k + 1) → ℤ | P.BadNear r base M J (E * J) h (move x (J • z))} 0 ρ
                then (1 : ℝ) else 0) ≤ Real.exp 1 * Real.exp (-c * ρ ^ η) := by
  obtain ⟨K₁, hK₁, hmarks⟩ := marks_family (k := k) C B
  obtain ⟨K₂, hK₂, hthin⟩ := thin_family hk C B m₀ c₀ w₀ hc₀ hw₀ M
  obtain ⟨p₀, hp₀, c, hc, η, hη, hcross⟩ := crossing_tail (k + 1) (L := 1) le_rfl
  obtain ⟨c₃, hc₃_ge⟩ : ∃ c₃ : ℕ,
      4 * (E : ℝ) + 2 * K₁ + 2 * K₂ * ((E : ℝ) + 1) + 8 ≤ (c₃ : ℝ) :=
    ⟨⌈4 * (E : ℝ) + 2 * K₁ + 2 * K₂ * ((E : ℝ) + 1) + 8⌉₊, Nat.le_ceil _⟩
  obtain ⟨m, hm_ge⟩ : ∃ m : ℕ, (1 + (c₃ : ℝ)) ^ ((1 : ℝ) / 100) ≤ (m : ℝ) :=
    ⟨⌈(1 + (c₃ : ℝ)) ^ ((1 : ℝ) / 100)⌉₊, Nat.le_ceil _⟩
  obtain ⟨p, hp_pos, hp_le_one, hp_le_p₀⟩ : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ p ≤ p₀ :=
    ⟨min 1 p₀, lt_min zero_lt_one hp₀, min_le_left 1 p₀, min_le_right 1 p₀⟩
  obtain ⟨s, hs_pos, hs_le_one, h2s⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ 2 * s = p ^ m := by
    refine ⟨p ^ m / 2, by positivity, ?_, by ring⟩
    have hpm : p ^ m ≤ 1 := pow_le_one₀ hp_pos.le hp_le_one
    linarith only [hpm]
  obtain ⟨ε, hε_eq, hε_pos⟩ : ∃ ε : ℝ, ε = s ^ 2 ∧ 0 < ε := ⟨s ^ 2, rfl, by positivity⟩
  let C₀ : ℝ := 8 * Real.exp 1 * K₁
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₀_ge : 16 ≤ C₀ := by
    have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    dsimp [C₀]
    nlinarith only [hexp_ge, hK₁]
  refine ⟨max (max 1 K₂)
      (max (K₂ * ((E : ℝ) * (C₀ + 1)) ^ (k + 1) / ε)
        (2 * K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) / ε)),
    le_trans (le_max_left 1 K₂) (le_max_left _ _), ?_⟩
  intro T hT₀
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_left 1 K₂) (le_max_left _ _)) hT₀
  have hT_pos : 0 < T := by linarith only [hT1]
  have hK₂T : K₂ ≤ T := le_trans (le_trans (le_max_right 1 K₂) (le_max_left _ _)) hT₀
  have hT_thin : K₂ * ((E : ℝ) * (C₀ + 1)) ^ (k + 1) / ε ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀
  have hT_chain : 2 * K₁ * (E : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ) / ε ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT₀
  obtain ⟨J, hJ_eq⟩ : ∃ J : ℕ, J = ⌈C₀ * T⌉₊ := ⟨⌈C₀ * T⌉₊, rfl⟩
  have hJ2 : 2 ≤ J := by
    have h16 : (16 : ℝ) ≤ (J : ℝ) := by
      have : 16 ≤ C₀ * T := by nlinarith only [hC₀_ge, hT1]
      rw [hJ_eq]
      exact this.trans (Nat.le_ceil _)
    have h2 : (2 : ℝ) ≤ (J : ℝ) := by linarith only [h16]
    exact_mod_cast h2
  have hJ1 : 1 ≤ J := by omega
  have hD1 : 1 ≤ E * J := by
    have : 1 * 1 ≤ E * J := Nat.mul_le_mul hE hJ1
    simpa using this
  have hD_pos : (0 : ℝ) < ((E * J : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < E * J)
  have hK₁_pos : 0 < K₁ := by linarith only [hK₁]
  have hK₂_pos : 0 < K₂ := by linarith only [hK₂]
  have hsep_thin : K₂ * (((E * J : ℕ) : ℝ) + 1) ≤ (J : ℝ) * (c₃ : ℝ) :=
    sep_thin_bound hE hJ1 rfl hK₁ hK₂ hc₃_ge
  have hsep_marks : 4 * ((E * J : ℕ) : ℝ) + K₁ * ((J : ℝ) + 1) ≤ (J : ℝ) * (c₃ : ℝ) :=
    sep_marks_bound hE hJ1 rfl hK₁ hK₂ hc₃_ge
  obtain ⟨τ₀, hτ₀_pos, hτ₀_bound⟩ : ∃ τ₀ > 0,
      K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) * (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1)) * τ₀ ≤ ε / 2 := by
    have hden_pos : 0 < K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) *
        (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1)) := by positivity
    refine ⟨ε / (2 * (K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) *
      (((E * J : ℕ) : ℝ) ^ (k + 1) * (T + 1)))), by positivity, le_of_eq ?_⟩
    field_simp [hden_pos.ne']
  have hthin_le : K₂ * ((E * J : ℕ) : ℝ) ^ (k + 1) * T ^ (-(20 / 11 : ℝ) * (k + 1)) ≤ s ^ 2 := by
    rw [← hε_eq]
    exact thin_term_le hk hK₂ hC₀_pos.le hT1 hε_pos hJ_eq rfl hT_thin
  refine ⟨J, hJ1, c, hc, η, hη, τ₀, hτ₀_pos, ?_⟩
  filter_upwards [hthin T hK₂T] with L hL_thin
  intro _ P θ hθL hθ1 τ hτ_pos hτ_le
  have hθ0 : 0 ≤ θ := (Real.rpow_nonneg (Nat.cast_nonneg L) _).trans hθL
  filter_upwards [hL_thin P θ hθL hθ1, eventually_ge_atTop (max J (max ⌈T / 2⌉₊ ⌈T / τ⌉₊))] with
    r hr_thin hr_ge
  have hrJ : J ≤ r := le_trans (le_max_left _ _) hr_ge
  have hr2 : 2 ≤ r := le_trans hJ2 hrJ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hδ_pos : 0 < T / (r : ℝ) := div_pos hT_pos hr_pos
  have hδ2 : T / (r : ℝ) ≤ 2 := by
    have h1 : T / 2 ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr_ge))
    rw [div_le_iff₀ hr_pos]
    linarith only [h1]
  have hδ_le_τ : T / (r : ℝ) ≤ τ := by
    have h1 : T / τ ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr_ge))
    rw [div_le_iff₀ hr_pos]
    have h2 := (div_le_iff₀ hτ_pos).mp h1
    linarith only [h2, show τ * (r : ℝ) = (r : ℝ) * τ by ring]
  have hsch := P.scheme hc₀ (s := 0) ⟨hδ_pos.le, hδ2⟩ ⟨hθ0, hθ1⟩
    (by simp only [zero_div, Nat.floor_zero]; omega)
  have hW_nonneg : ∀ base, 0 ≤ P.mass r (T / r) θ base := fun base =>
    mass_nonneg P r hsch.unit base
  have hmarks_le : K₁ * ((E * J : ℕ) : ℝ) ^ (k + 1) *
      ((K₁ * ((T / (r : ℝ)) * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ) +
        ((E * J : ℕ) : ℝ) ^ (k + 1) * ((T / (r : ℝ)) * (r : ℝ) + 1) * τ) ≤ s ^ 2 := by
    rw [← hε_eq]
    exact marks_term_le hK₁ hT1 hε_pos hJ_eq hrJ hT_chain hτ_le hτ₀_bound
  intro h hhδ x ρ hρ hLρ
  push_cast at hLρ
  have hW_sum : ∑ base, P.mass r (T / r) θ base ≤ 1 := by
    have h0 := hmarks L m₀ c₀ w₀ hc₀ P r J (E * J) h (T / r) θ τ
      hδ_pos hδ2 hθ0 hθ1 hD1 hδ_le_τ hhδ ∅ (by simp)
    rw [Finset.card_empty, pow_zero] at h0
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun base _ => ?_)) h0
    rw [if_pos (by simp), mul_one]
  obtain ⟨w, h4Jw, hw_ge⟩ := exists_window hJ1 hρ hLρ
  have hZ_sparse : ∀ F : Finset (Geometry.Site (k + 1)), Sparse ((1 : ℝ) / 100) 1 F →
      (∑ base, if (F : Set (Geometry.Site (k + 1))) ⊆
          {z | ‖z‖ ≤ w ∧ P.BadNear r base M J (E * J) h (move x (J • z))} then
        P.mass r (T / r) θ base else 0) ≤ p ^ F.card := by
    intro F hF
    have hsp := sparse_union_bound (P.mass r (T / r) θ) hW_nonneg
      (fun base y => P.Thin r base M y)
      (fun base y => P.Chain r base J y ∨ P.Flag r base (E * J) h y)
      (D := E * J) hJ2 hm_ge hsep_thin hsep_marks
      hp_pos.le hp_le_one hs_pos.le hs_le_one h2s h4Jw
      (fun F₁ hsep hgrow => by
        refine le_trans (le_of_eq ?_)
          ((hr_thin (E * J) F₁ hD1 hsep hgrow).trans
            (pow_le_pow_left₀
              (mul_nonneg (mul_nonneg hK₂_pos.le (pow_nonneg (Nat.cast_nonneg _) _))
                (Real.rpow_nonneg hT_pos.le _))
              hthin_le F₁.card))
        refine Finset.sum_congr rfl fun base _ =>
          congrArg (P.mass r (T / r) θ base * ·) (ite_eq_ite_of_iff ?_ (1 : ℝ) (0 : ℝ))
        exact Iff.rfl)
      (fun F₂ hsep => by
        refine le_trans (le_of_eq ?_)
          ((hmarks L m₀ c₀ w₀ hc₀ P r J (E * J) h (T / r) θ τ
            hδ_pos hδ2 hθ0 hθ1 hD1 hδ_le_τ hhδ F₂ hsep).trans
            (pow_le_pow_left₀ (by positivity) hmarks_le F₂.card))
        refine Finset.sum_congr rfl fun base _ =>
          congrArg (P.mass r (T / r) θ base * ·) (ite_eq_ite_of_iff ?_ (1 : ℝ) (0 : ℝ))
        exact Iff.rfl)
      x F hF
    refine le_trans (le_of_eq ?_) hsp
    refine Finset.sum_congr rfl fun base _ => ite_eq_ite_of_iff ?_ (P.mass r (T / r) θ base) (0 : ℝ)
    exact Iff.rfl
  have htail := hcross (Fin (P.last r + 1) → Bool) (P.mass r (T / r) θ)
    (fun base => {z | ‖z‖ ≤ w ∧ P.BadNear r base M J (E * J) h (move x (J • z))}) p
    hW_nonneg hW_sum hp_pos.le hp_le_p₀ hZ_sparse 0 ρ hρ
  exact crosses_sum_le (P.mass r (T / r) θ) hW_nonneg
    (fun base => {z : Fin (k + 1) → ℤ | P.BadNear r base M J (E * J) h (move x (J • z))})
    hρ hw_ge htail

end HeisenbergDyson.Torus.TorusRound
