-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.CellSum
public import HeisenbergDyson.TorusCells
public import HeisenbergDyson.TorusCrossing
public import HeisenbergDyson.TwoPointSwitches

@[expose] public section

/-!
# The mean pairing of a function of mean zero with its resolvent
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg

namespace HeisenbergDyson.Torus.TorusRound


variable {k : ℕ}

/-- The function `θ (1 - (1 - θ) K)⁻¹ f` on the holes, `K` the transition matrix of one turn. -/
def resolved {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) [NeZero L] (δ θ : ℝ) (base : Fin (P.last r + 1) → Bool)
    (f : TorusSite (k + 1) L → ℝ) : P.Hole r base → ℝ :=
  (θ • (1 - (1 - θ) • P.step r δ θ base)⁻¹).mulVec fun i => f i.1.1

/-! ### Auxiliary bridges -/

private lemma rate_unit_aux {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L] (hc₀ : 0 ≤ c₀) (r : ℕ)
    {δ θ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
    ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1 := by
  intro t
  unfold TorusRound.rate
  split_ifs with h1 h2 h3
  · have hw0 : 0 ≤ P.w (t.val % P.Q) := P.pattern.nonneg _ h1
    have hw1 : P.w (t.val % P.Q) ≤ 1 := P.pattern.le_one _ h1
    constructor <;> nlinarith
  · have hlt : t.val % P.Q - P.q < P.c := by omega
    have hσ := (P.seam (t.val % P.Q - P.q) hlt).2.2.2
    rcases hσ with h0 | ⟨hlo, hhi⟩
    · rw [h0]
      norm_num
    · constructor <;> linarith
  · exact hθ
  · norm_num

private lemma mass_sum_le_one {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L] (hc₀ : 0 ≤ c₀) (r : ℕ)
    {δ θ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ base, P.mass r δ θ base ≤ 1 := by
  obtain ⟨K, _, hmf⟩ := marks_family C B
  have h := hmf L m₀ c₀ w₀ hc₀ P r 0 1 0 δ θ δ hδ hδ2 hθ hθ1 le_rfl le_rfl (by simp [hδ.le])
    ∅ (by simp)
  have htrue : ∀ base, (∀ x ∈ (∅ : Finset (TorusSite (k + 1) L)),
      ∃ y, dist (pos y) (pos x) ≤ (1 : ℕ) ∧ (P.Chain r base 0 y ∨ P.Flag r base 1 0 y)) :=
    fun _ _ hx => by simp at hx
  have h1 : ∑ base, P.mass r δ θ base =
      ∑ base, P.mass r δ θ base * (if ∀ x ∈ (∅ : Finset (TorusSite (k + 1) L)),
        ∃ y, dist (pos y) (pos x) ≤ (1 : ℕ) ∧ (P.Chain r base 0 y ∨ P.Flag r base 1 0 y)
        then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun base _ => by rw [if_pos (htrue base), mul_one]
  rw [h1]
  simpa only [Finset.card_empty, pow_zero] using h

private lemma meet_symm_aux {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    {i j : TSlots (k + 1) L B} {l : ℕ} (h : P.Meet r hp base i j l) :
    P.Meet r hp base j i l := by
  unfold TorusRound.Meet HeisenbergDyson.Env.Contact at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

private lemma ite_nonneg {p : Prop} {_ : Decidable p} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ if p then a else b := by
  by_cases h : p
  · rw [if_pos h]
    exact ha
  · rw [if_neg h]
    exact hb

private lemma ite_or_le_add {p q : Prop} {_ : Decidable (p ∨ q)} {_ : Decidable p}
    {_ : Decidable q} :
    (if p ∨ q then (1 : ℝ) else 0) ≤ (if p then (1 : ℝ) else 0) + (if q then (1 : ℝ) else 0) := by
  by_cases hp : p
  · rw [if_pos (Or.inl hp), if_pos hp]
    have hq0 : (0 : ℝ) ≤ if q then (1 : ℝ) else 0 := ite_nonneg zero_le_one le_rfl
    linarith
  · by_cases hq : q
    · rw [if_pos (Or.inr hq), if_neg hp, if_pos hq]
      norm_num
    · rw [if_neg (fun h => h.elim hp hq), if_neg hp, if_neg hq]
      norm_num

/-! ### DecidableEq bridges for matrix lemmas -/

private lemma resolvent_det' {H : Type} [Fintype H] [d : DecidableEq H]
    {K : Matrix H H ℝ} {q : ℝ} (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - (1 - q) • K).det ≠ 0 := by
  obtain rfl : d = Classical.decEq H := Subsingleton.elim _ _
  exact Blocks.resolvent_det hK hq hq1

private lemma resolvent_bound' {H : Type} [Fintype H] [d : DecidableEq H]
    {K : Matrix H H ℝ} {q : ℝ} (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    {f : H → ℝ} (hf : ∀ i, |f i| ≤ 1) (i : H) :
    |(q • (1 - (1 - q) • K)⁻¹).mulVec f i| ≤ 1 := by
  obtain rfl : d = Classical.decEq H := Subsingleton.elim _ _
  exact Blocks.resolvent_bound hK hq hq1 hf i

private lemma resolvent_energy' {H : Type} [Fintype H] [d : DecidableEq H]
    {K : Matrix H H ℝ} {q : ℝ} (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1 / 2)
    {f : H → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    let u := (q • (1 - (1 - q) • K)⁻¹).mulVec f
    ∑ i, ∑ j, K i j * (u i - u j) ^ 2 ≤ q * Fintype.card H := by
  obtain rfl : d = Classical.decEq H := Subsingleton.elim _ _
  exact Blocks.resolvent_energy hK hq hq1 hf

private lemma closed_class_count' {H : Type} [Fintype H] [d : DecidableEq H]
    {K : Matrix H H ℝ} {q : ℝ} (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    (F : Finset (Finset H)) (hne : ∀ S ∈ F, S.Nonempty)
    (hdisj : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)
    (hcl : ∀ S ∈ F, ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) :
    (F.card : ℝ) ≤ q * ((1 - (1 - q) • K)⁻¹).trace := by
  obtain rfl : d = Classical.decEq H := Subsingleton.elim _ _
  exact Blocks.closed_class_count hK hq hq1 F hne hdisj hcl

private lemma det_and_inv_of_right_inv {V : Type} [Fintype V] [dV : DecidableEq V]
    {T G' : Matrix V V ℝ} (hTG : (1 - T) * G' = 1) :
    (1 - T).det ≠ 0 ∧ (1 - T)⁻¹ = G' := by
  have hdet : (1 - T).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hTG
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : (1 - T)⁻¹ = G' := by
    have hleft : (1 - T)⁻¹ * (1 - T) = 1 :=
      Matrix.nonsing_inv_mul (1 - T) (isUnit_iff_ne_zero.mpr hdet)
    calc (1 - T)⁻¹ = (1 - T)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - T)⁻¹ * ((1 - T) * G') := by rw [hTG]
      _ = ((1 - T)⁻¹ * (1 - T)) * G' := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * G' := by rw [hleft]
      _ = G' := Matrix.one_mul _
  exact ⟨hdet, hinv⟩

private lemma green_eq_of_right_inv {V : Type} [Fintype V] [dV : DecidableEq V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (base : Fin (N + 1) → Bool) (G' : Matrix V V ℝ)
    (hTG : (1 - Field.turnMatrix a b p I t₀ base) * G' = 1) :
    Field.green a b p I t₀ base = G' := by
  obtain rfl : dV = Classical.decEq V := Subsingleton.elim _ _
  exact (det_and_inv_of_right_inv hTG).2

private lemma green_diag' {V : Type} [Fintype V] [dV : DecidableEq V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1))
    (hdet : ∀ base, (1 - Field.turnMatrix a b p I t₀ base).det ≠ 0) {i : V} (hi : i ∈ I) :
    ∑ base, Exposure.layerMass (finRotate (N + 1)) a b (Field.outer I) p base *
      (if i ∈ Exposure.holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base
          (Field.outer I) t₀ then
        Field.green a b p I t₀ base i i else 0) ≤ 1 := by
  obtain rfl : dV = Classical.decEq V := Subsingleton.elim _ _
  exact Field.green_diag a b hab p hp I t₀ hdet hi

/-! ### Counting slots and holes -/

private lemma card_realSlots (d L : ℕ) [NeZero L] (B : Type) [Fintype B] :
    ((Finset.univ.filter fun v : TSlots d L B => v ∈ realSlots d L B).card : ℝ) =
      (L : ℝ) ^ d * Fintype.card B := by
  let e : TorusSite d L × B ↪ TSlots d L B :=
    ⟨fun p => (p.1, Sum.inl p.2), fun p q h => by
      cases p; cases q
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩
  have hset : Finset.univ.filter (fun v : TSlots d L B => v ∈ realSlots d L B) =
      Finset.univ.map e := by
    ext ⟨x, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, realSlots, Set.mem_setOf_eq,
      Finset.mem_map]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(x, b), rfl⟩
    · rintro ⟨⟨y, b⟩, h⟩
      exact ⟨b, congrArg Prod.snd h.symm⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod]
  have hT : Fintype.card (TorusSite d L) = L ^ d := by
    change Fintype.card (Fin d → ZMod L) = L ^ d
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hT]
  push_cast
  rfl

private lemma card_hole_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (r : ℕ) (base : Fin (P.last r + 1) → Bool) :
    (Fintype.card (P.Hole r base) : ℝ) ≤ (L : ℝ) ^ (k + 1) * Fintype.card B := by
  rw [← card_realSlots (k + 1) L B]
  norm_cast
  rw [Fintype.card_subtype]
  exact Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2

private lemma card_hole_at_site_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (r : ℕ) (base : Fin (P.last r + 1) → Bool) (x : TorusSite (k + 1) L) :
    ((Finset.univ.filter fun i : P.Hole r base => i.1.1 = x).card : ℝ) ≤ Fintype.card B := by
  norm_cast
  let g : P.Hole r base → B := fun i => Classical.choose i.2.2
  have hg : ∀ i : P.Hole r base, i.1.2 = Sum.inl (g i) := fun i => Classical.choose_spec i.2.2
  have hinj : Set.InjOn g (Finset.univ.filter fun i : P.Hole r base => i.1.1 = x) := by
    intro i hi j hj hgi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    apply Subtype.ext
    apply Prod.ext
    · exact hi.trans hj.symm
    · rw [hg i, hg j, hgi]
  calc (Finset.univ.filter fun i : P.Hole r base => i.1.1 = x).card
      = ((Finset.univ.filter fun i : P.Hole r base => i.1.1 = x).image g).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card B := Finset.card_le_univ _

private lemma sum_hole_site_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (r : ℕ) (base : Fin (P.last r + 1) → Bool) (g : TorusSite (k + 1) L → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ i : P.Hole r base, g i.1.1 ≤
      (Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, g x := by
  calc ∑ i : P.Hole r base, g i.1.1
      = ∑ i : P.Hole r base, ∑ x : TorusSite (k + 1) L, if i.1.1 = x then g x else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
    _ = ∑ x : TorusSite (k + 1) L, ∑ i : P.Hole r base, if i.1.1 = x then g x else 0 :=
        Finset.sum_comm
    _ = ∑ x : TorusSite (k + 1) L,
          ((Finset.univ.filter fun i : P.Hole r base => i.1.1 = x).card : ℝ) * g x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x : TorusSite (k + 1) L, (Fintype.card B : ℝ) * g x := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_right (card_hole_at_site_le P r base x) (hg x)
    _ = (Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, g x := (Finset.mul_sum _ _ _).symm

/-! ### Trace and Green function -/

private lemma green_diag_eq_resolvent {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type}
    [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    {r : ℕ} (hr : 1 ≤ r) {δ θ : ℝ} (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool) :
    (1 - Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ)
        (realSlots (k + 1) L B) 0 base).det ≠ 0 ∧
      ((1 - (1 - θ) • P.step r δ θ base)⁻¹).trace =
        ∑ v ∈ Finset.univ.filter (fun v : TSlots (k + 1) L B => v ∈ realSlots (k + 1) L B),
          if v ∈ P.holes r base then
            Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base v v
          else 0 := by
  let IsHole : TSlots (k + 1) L B → Prop := fun v =>
    v ∈ P.holes r base ∧ v ∈ realSlots (k + 1) L B
  let T := Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base
  let M : Matrix (P.Hole r base) (P.Hole r base) ℝ := 1 - (1 - θ) • P.step r δ θ base
  let A : Matrix (P.Hole r base) (P.Hole r base) ℝ := M⁻¹
  have hK : Blocks.IsDoublyStochastic (P.step r δ θ base) :=
    P.step_stochastic base hr ⟨hθ.1.le, hθ.2⟩ hp
  have hMdet : M.det ≠ 0 := resolvent_det' hK hθ.1 hθ.2.le
  have hAM : A * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
  have hT : ∀ v' v, T v' v =
      if h : IsHole v ∧ IsHole v' then (1 - θ) * P.step r δ θ base ⟨v, h.1⟩ ⟨v', h.2⟩ else 0 :=
    fun v' v => P.turn_eq base hr ⟨hθ.1.le, hθ.2⟩ hp v v'
  let G' : Matrix (TSlots (k + 1) L B) (TSlots (k + 1) L B) ℝ := fun v' v =>
    if h : IsHole v ∧ IsHole v' then A ⟨v, h.1⟩ ⟨v', h.2⟩ else if v' = v then 1 else 0
  have hTG : (1 - T) * G' = 1 := by
    ext u w
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
    by_cases hu : IsHole u
    · by_cases hw : IsHole w
      · have hzero : ∀ x, ¬ IsHole x → ((if u = x then (1 : ℝ) else 0) - T u x) * G' x w = 0 := by
          intro x hx
          have hux : u ≠ x := fun h => hx (h ▸ hu)
          have hTux : T u x = 0 := by rw [hT u x, dif_neg (fun (h : IsHole x ∧ IsHole u) => hx h.1)]
          simp [hux, hTux]
        have hsum_sub :
            ∑ x : TSlots (k + 1) L B, ((if u = x then (1 : ℝ) else 0) - T u x) * G' x w =
              ∑ x : P.Hole r base, ((if u = x.1 then (1 : ℝ) else 0) - T u x.1) * G' x.1 w := by
          calc ∑ x : TSlots (k + 1) L B, ((if u = x then (1 : ℝ) else 0) - T u x) * G' x w
              = ∑ x : TSlots (k + 1) L B,
                  if IsHole x then ((if u = x then (1 : ℝ) else 0) - T u x) * G' x w else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : IsHole x
                · rw [if_pos hx]
                · rw [if_neg hx]
                  exact hzero x hx
            _ = ∑ x ∈ Finset.univ.filter IsHole,
                  ((if u = x then (1 : ℝ) else 0) - T u x) * G' x w := by
                rw [Finset.sum_filter]
            _ = ∑ x : P.Hole r base,
                  ((if u = x.1 then (1 : ℝ) else 0) - T u x.1) * G' x.1 w := by
                refine (Finset.sum_bij (fun (x : P.Hole r base) _ => x.1)
                  (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)).symm
        rw [hsum_sub]
        have hterm :
            ∑ x : P.Hole r base, ((if u = x.1 then (1 : ℝ) else 0) - T u x.1) * G' x.1 w =
              (A * M) ⟨w, hw⟩ ⟨u, hu⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hTux : T u x.1 = (1 - θ) * P.step r δ θ base x ⟨u, hu⟩ := by
            rw [hT u x.1, dif_pos (And.intro x.2 hu)]
          have hGxw : G' x.1 w = A ⟨w, hw⟩ x := by
            dsimp only [G']
            rw [dif_pos (And.intro hw x.2)]
          have hiff : (u = x.1) ↔ (x = ⟨u, hu⟩) := by
            constructor
            · intro h; exact Subtype.ext h.symm
            · intro h; exact (congrArg Subtype.val h).symm
          rw [hTux, hGxw, mul_comm]
          congr 1
          simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hiff]
        rw [hterm, hAM, Matrix.one_apply]
        have hiff : (⟨w, hw⟩ : P.Hole r base) = ⟨u, hu⟩ ↔ u = w := by
          constructor
          · intro h; exact (congrArg Subtype.val h).symm
          · intro h; exact Subtype.ext h.symm
        simp only [hiff]
      · have hGw : ∀ x, G' x w = if x = w then 1 else 0 := by
          intro x
          dsimp only [G']
          rw [dif_neg (fun (h : IsHole w ∧ IsHole x) => hw h.1)]
        have hTuw : T u w = 0 := by
          rw [hT u w, dif_neg (fun (h : IsHole w ∧ IsHole u) => hw h.1)]
        simp only [hGw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hTuw, sub_zero]
    · have hTu : ∀ x, T u x = 0 := fun x => by
        rw [hT u x, dif_neg (fun (h : IsHole x ∧ IsHole u) => hu h.2)]
      simp only [hTu, sub_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, G']
      rw [dif_neg (fun (h : IsHole w ∧ IsHole u) => hu h.2)]
  have hdet : (1 - T).det ≠ 0 := (det_and_inv_of_right_inv hTG).1
  have hgreen : Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
      (realSlots (k + 1) L B) 0 base = G' :=
    green_eq_of_right_inv (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base G' hTG
  refine ⟨hdet, ?_⟩
  change ∑ i : P.Hole r base, A i i = _
  calc ∑ i : P.Hole r base, A i i
      = ∑ i : P.Hole r base, Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
          (realSlots (k + 1) L B) 0 base i.1 i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hgreen]
        dsimp only [G']
        rw [dif_pos (And.intro i.2 i.2)]
    _ = ∑ v ∈ Finset.univ.filter IsHole, Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
          (realSlots (k + 1) L B) 0 base v v := by
        refine Finset.sum_bij (fun (i : P.Hole r base) _ => i.1)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    _ = ∑ v ∈ Finset.univ.filter (fun v : TSlots (k + 1) L B => v ∈ realSlots (k + 1) L B),
          if v ∈ P.holes r base then
            Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base v v
          else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsHole, and_comm]

/-- **The mean number of classes**: the mean trace of the resolvent is at most the number of slots. -/
theorem mean_trace {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ}
    {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L] (hc₀ : 0 ≤ c₀) {r : ℕ} (hr : 1 ≤ r)
    {δ θ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (hθ : 0 < θ ∧ θ < 1) :
    ∑ base, P.mass r δ θ base * ((1 - (1 - θ) • P.step r δ θ base)⁻¹).trace ≤
      (L : ℝ) ^ (k + 1) * Fintype.card B := by
  have hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1 :=
    rate_unit_aux P hc₀ r hδ ⟨hθ.1.le, hθ.2.le⟩
  have hdet : ∀ base, (1 - Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ)
      (realSlots (k + 1) L B) 0 base).det ≠ 0 :=
    fun base => (green_diag_eq_resolvent P hr hθ hp base).1
  calc ∑ base, P.mass r δ θ base * ((1 - (1 - θ) • P.step r δ θ base)⁻¹).trace
      = ∑ base, P.mass r δ θ base *
          ∑ v ∈ Finset.univ.filter (fun v : TSlots (k + 1) L B => v ∈ realSlots (k + 1) L B),
            if v ∈ P.holes r base then
              Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base v v
            else 0 := by
        refine Finset.sum_congr rfl fun base _ => ?_
        rw [(green_diag_eq_resolvent P hr hθ hp base).2]
    _ = ∑ v ∈ Finset.univ.filter (fun v : TSlots (k + 1) L B => v ∈ realSlots (k + 1) L B),
          ∑ base, P.mass r δ θ base *
            if v ∈ P.holes r base then
              Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base v v
            else 0 := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : TSlots (k + 1) L B => v ∈ realSlots (k + 1) L B),
          (1 : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvr : v ∈ realSlots (k + 1) L B := (Finset.mem_filter.mp hv).2
        exact green_diag' (P.ma r) (P.mb r) (fun _ => P.ne _) (P.rate r δ θ) hp
          (realSlots (k + 1) L B) 0 hdet hvr
    _ = (L : ℝ) ^ (k + 1) * Fintype.card B := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_realSlots]

/-! ### Helper lemmas for `mean_pairing` -/

private lemma energyAt_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r : ℕ} (hr : 1 ≤ r) {δ θ : ℝ} (hθ : 0 ≤ θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ) (i : P.Hole r base) :
    0 ≤ P.energyAt r δ θ base u i := by
  have hK := P.step_stochastic base hr hθ hp
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hK.nonneg i j) (sq_nonneg _)

private lemma sum_cell_holes {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (r : ℕ) (base : Fin (P.last r + 1) → Bool) (cells : Cells (k + 1) L R)
    (c : Fin cells.card) (g : P.Hole r base → ℝ) :
    ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
        ∑ i : P.Hole r base, (if i.1.1 = move 0 z then g i else 0) =
      ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then g i else 0 := by
  let G : TorusSite (k + 1) L → ℝ := fun x => ∑ i : P.Hole r base, if i.1.1 = x then g i else 0
  calc ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0, G (move 0 z)
      = ∑ x ∈ cells.sites c, G x :=
        (Finset.sum_image (fun x hx y hy h => cells.inj c hx hy h)).symm
    _ = ∑ i : P.Hole r base, ∑ x ∈ cells.sites c, if i.1.1 = x then g i else 0 :=
        Finset.sum_comm
    _ = ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then g i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp

private lemma sum_all_cells_holes {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (r : ℕ) (base : Fin (P.last r + 1) → Bool) (cells : Cells (k + 1) L R)
    (g : P.Hole r base → ℝ) :
    ∑ c, ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then g i else 0) =
      ∑ i : P.Hole r base, g i := by
  let G : TorusSite (k + 1) L → ℝ := fun x => ∑ i : P.Hole r base, if i.1.1 = x then g i else 0
  calc ∑ c, ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then g i else 0)
      = ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0, G (move 0 z) := by
        refine Finset.sum_congr rfl fun c _ => (sum_cell_holes P r base cells c g).symm
    _ = ∑ x : TorusSite (k + 1) L, G x := cells.sum_eq G
    _ = ∑ i : P.Hole r base, ∑ x : TorusSite (k + 1) L, if i.1.1 = x then g i else 0 :=
        Finset.sum_comm
    _ = ∑ i : P.Hole r base, g i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp

private lemma am_gm_abs {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |x * y| ≤ (t * x ^ 2 + t⁻¹ * y ^ 2) / 2 := by
  have h1 : 0 ≤ (t * |x| - |y|) ^ 2 := sq_nonneg _
  have h2 : 2 * t * |x * y| ≤ t ^ 2 * x ^ 2 + y ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_abs x, sq_abs y]
  have h3 : (2 * t * |x * y|) / (2 * t) ≤ (t ^ 2 * x ^ 2 + y ^ 2) / (2 * t) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hL : (2 * t * |x * y|) / (2 * t) = |x * y| := by field_simp
  have hR : (t ^ 2 * x ^ 2 + y ^ 2) / (2 * t) = (t * x ^ 2 + t⁻¹ * y ^ 2) / 2 := by
    field_simp
  linarith

private lemma small_classes_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r : ℕ} (hr : 1 ≤ r) {δ θ : ℝ} (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) {N_cl : ℝ} (hN_cl : 0 ≤ N_cl) :
    ∑ i : P.Hole r base,
        (if (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤ N_cl
          then (1 : ℝ) else 0) ≤
      N_cl * (θ * ((1 - (1 - θ) • P.step r δ θ base)⁻¹).trace) := by
  let rel : P.Hole r base → P.Hole r base → Prop := Relation.ReflTransGen (P.Link r hp base)
  have hlink_symm : ∀ a b, P.Link r hp base a b → P.Link r hp base b a := by
    intro a b h
    rcases h with ⟨l, hm⟩ | hc | hc
    · exact Or.inl ⟨l, meet_symm_aux P r hp base hm⟩
    · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hc)
  have hrel_refl : ∀ a, rel a a := fun _ => Relation.ReflTransGen.refl
  have hrel_trans : ∀ {a b c}, rel a b → rel b c → rel a c :=
    fun h1 h2 => Relation.ReflTransGen.trans h1 h2
  have hrel_symm : ∀ {a b}, rel a b → rel b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.trans (.single (hlink_symm _ _ hbc)) ih
  let cls : P.Hole r base → Finset (P.Hole r base) := fun i => Finset.univ.filter (fun j => rel i j)
  have hcls_eq : ∀ {i j}, j ∈ cls i → cls j = cls i := by
    intro i j hj
    have hij : rel i j := (Finset.mem_filter.mp hj).2
    ext x
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hrel_trans hij h, fun h => hrel_trans (hrel_symm hij) h⟩
  let F : Finset (Finset (P.Hole r base)) := Finset.univ.image cls
  have hne : ∀ S ∈ F, S.Nonempty := by
    intro S hS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_refl i⟩⟩
  have hdisj : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T := by
    intro S hS T hT hST
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    refine Finset.disjoint_left.mpr fun x hxi hxj => hST ?_
    rw [← hcls_eq hxi, hcls_eq hxj]
  have hcl : ∀ S ∈ F, ∀ i ∈ S, ∀ j, P.step r δ θ base i j ≠ 0 → j ∈ S := by
    intro S hS i hi j hij
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hS
    have hmeet : ∀ a ∈ (cls i₀ : Set (P.Hole r base)), ∀ b : P.Hole r base,
        (∃ l, P.Meet r hp base a.1 b.1 l) → b ∈ (cls i₀ : Set (P.Hole r base)) := by
      intro a ha b hm
      have ha' : rel i₀ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hrel_trans ha' (.single (Or.inl hm))⟩)
    have hcarry : ∀ a ∈ (cls i₀ : Set (P.Hole r base)), ∀ b : P.Hole r base,
        P.Carry r hp base a.1 b.1 → b ∈ (cls i₀ : Set (P.Hole r base)) := by
      intro a ha b hc
      have ha' : rel i₀ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hrel_trans ha' (.single (Or.inr (Or.inl hc)))⟩)
    exact Finset.mem_coe.mp (P.closed_of_links hp base hr ⟨hθ.1.le, hθ.2⟩ (cls i₀ : Set _)
      hmeet hcarry (Finset.mem_coe.mpr hi) hij)
  have hFcard : (F.card : ℝ) ≤ θ * ((1 - (1 - θ) • P.step r δ θ base)⁻¹).trace :=
    closed_class_count' (P.step_stochastic base hr ⟨hθ.1.le, hθ.2⟩ hp)
      hθ.1 hθ.2.le F hne hdisj hcl
  have hbi : (Finset.univ : Finset (P.Hole r base)) = F.biUnion id := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨cls i, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_refl i⟩⟩
  have hpd : Set.PairwiseDisjoint (F : Set (Finset (P.Hole r base))) id :=
    fun S hS T hT hST => hdisj S hS T hT hST
  have hsum_part :
      ∑ i : P.Hole r base,
          (if (Nat.card {j // rel i j} : ℝ) ≤ N_cl then (1 : ℝ) else 0) =
        ∑ S ∈ F, ∑ i ∈ S,
          (if (Nat.card {j // rel i j} : ℝ) ≤ N_cl then (1 : ℝ) else 0) := by
    conv_lhs => rw [hbi]
    exact Finset.sum_biUnion hpd
  rw [hsum_part]
  calc ∑ S ∈ F, ∑ i ∈ S, (if (Nat.card {j // rel i j} : ℝ) ≤ N_cl then (1 : ℝ) else 0)
      ≤ ∑ _S ∈ F, N_cl := by
        refine Finset.sum_le_sum fun S hS => ?_
        obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hS
        have hconst :
            ∑ i ∈ cls i₀, (if (Nat.card {j // rel i j} : ℝ) ≤ N_cl then (1 : ℝ) else 0) =
              ∑ _i ∈ cls i₀, (if ((cls i₀).card : ℝ) ≤ N_cl then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hcard : Nat.card {j // rel i j} = (cls i₀).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            exact congrArg Finset.card (hcls_eq hi)
          rw [hcard]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        split_ifs with hle
        · simpa using hle
        · simpa using hN_cl
    _ = N_cl * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ N_cl * (θ * ((1 - (1 - θ) • P.step r δ θ base)⁻¹).trace) :=
        mul_le_mul_of_nonneg_left hFcard hN_cl

private lemma flags_expectation_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r D h : ℕ} {δ θ τ ρ K₂ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (hρ : 1 ≤ ρ)
    (hflag : ∀ x : TorusSite (k + 1) L,
      ∑ base, P.mass r δ θ base * (if P.Flag r base D h x then (1 : ℝ) else 0) ≤
        K₂ * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) :
    ∑ base, P.mass r δ θ base *
        (∑ i : P.Hole r base,
          if (∃ w, dist (pos w) (pos i.1.1) ≤ ρ ∧ P.Flag r base D h w) then (1 : ℝ) else 0) ≤
      (5 * ρ) ^ (k + 1) * (K₂ * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) *
        ((L : ℝ) ^ (k + 1) * Fintype.card B) := by
  have hmass : ∀ base, 0 ≤ P.mass r δ θ base := fun base => mass_nonneg_torusThin P r hp base
  have hstep1 : ∀ base,
      ∑ i : P.Hole r base,
          (if (∃ w, dist (pos w) (pos i.1.1) ≤ ρ ∧ P.Flag r base D h w) then (1 : ℝ) else 0) ≤
        (Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
          if dist (pos w) (pos x) ≤ ρ then (if P.Flag r base D h w then (1 : ℝ) else 0) else 0 := by
    intro base
    calc ∑ i : P.Hole r base,
            (if (∃ w, dist (pos w) (pos i.1.1) ≤ ρ ∧ P.Flag r base D h w) then (1 : ℝ) else 0)
        ≤ ∑ i : P.Hole r base, ∑ w : TorusSite (k + 1) L,
            if dist (pos w) (pos i.1.1) ≤ ρ then (if P.Flag r base D h w then (1 : ℝ) else 0)
            else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hex
          · obtain ⟨w₀, hw₀d, hw₀f⟩ := hex
            have hle := Finset.single_le_sum
              (f := fun w : TorusSite (k + 1) L =>
                if dist (pos w) (pos i.1.1) ≤ ρ then (if P.Flag r base D h w then (1 : ℝ) else 0)
                else 0)
              (fun w _ => by split_ifs <;> norm_num) (Finset.mem_univ w₀)
            rw [if_pos hw₀d, if_pos hw₀f] at hle
            exact hle
          · exact Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
      _ ≤ (Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
            if dist (pos w) (pos x) ≤ ρ then (if P.Flag r base D h w then (1 : ℝ) else 0)
            else 0 :=
          sum_hole_site_le P r base
            (fun x => ∑ w : TorusSite (k + 1) L,
              if dist (pos w) (pos x) ≤ ρ then (if P.Flag r base D h w then (1 : ℝ) else 0) else 0)
            (fun x => Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num)
  let M_flag : ℝ := K₂ * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ
  have hM_nonneg : 0 ≤ M_flag := by
    have h0 : (0 : ℝ) ≤ ∑ base, P.mass r δ θ base * (if P.Flag r base D h 0 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun base _ => mul_nonneg (hmass base) (by split_ifs <;> norm_num)
    exact le_trans h0 (hflag 0)
  have hball : ∀ x : TorusSite (k + 1) L,
      ((Finset.univ.filter fun w : TorusSite (k + 1) L => dist (pos w) (pos x) ≤ ρ).card : ℝ) ≤
        (5 * ρ) ^ (k + 1) := by
    intro x
    let m : ℕ := ⌈ρ⌉₊
    have hm_ge : ρ ≤ (m : ℝ) := Nat.le_ceil ρ
    have hm_lt : (m : ℝ) < ρ + 1 := Nat.ceil_lt_add_one (by linarith)
    have hsub : (Finset.univ.filter fun w : TorusSite (k + 1) L => dist (pos w) (pos x) ≤ ρ).card ≤
        (Finset.univ.filter fun w : TorusSite (k + 1) L => dist (pos w) (pos x) ≤ (m : ℝ)).card :=
      Finset.card_le_card fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact le_trans hw hm_ge
    have hcard_le : (Finset.univ.filter fun w : TorusSite (k + 1) L =>
        dist (pos w) (pos x) ≤ ρ).card ≤ (2 * m + 1) ^ (k + 1) :=
      le_trans hsub (card_torusBall_le x m)
    calc ((Finset.univ.filter fun w : TorusSite (k + 1) L =>
            dist (pos w) (pos x) ≤ ρ).card : ℝ)
        ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (k + 1) := by exact_mod_cast hcard_le
      _ ≤ (5 * ρ) ^ (k + 1) := by
          gcongr
          push_cast
          linarith
  calc ∑ base, P.mass r δ θ base *
          (∑ i : P.Hole r base,
            if (∃ w, dist (pos w) (pos i.1.1) ≤ ρ ∧ P.Flag r base D h w) then (1 : ℝ) else 0)
      ≤ ∑ base, P.mass r δ θ base *
          ((Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
            if dist (pos w) (pos x) ≤ ρ then (if P.Flag r base D h w then (1 : ℝ) else 0)
            else 0) :=
        Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (hstep1 base) (hmass base)
    _ = (Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
          if dist (pos w) (pos x) ≤ ρ then
            ∑ base, P.mass r δ θ base * (if P.Flag r base D h w then (1 : ℝ) else 0)
          else 0 := by
        have hswap1 :
            ∑ base, P.mass r δ θ base *
                ((Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
                  if dist (pos w) (pos x) ≤ ρ then
                    (if P.Flag r base D h w then (1 : ℝ) else 0) else 0) =
              (Fintype.card B : ℝ) * ∑ base, ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
                P.mass r δ θ base * (if dist (pos w) (pos x) ≤ ρ then
                  (if P.Flag r base D h w then (1 : ℝ) else 0) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun base _ => ?_
          rw [← mul_assoc, mul_comm (P.mass r δ θ base), mul_assoc]
          congr 1
          simp_rw [Finset.mul_sum]
        rw [hswap1]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs
        · rfl
        · simp
    _ ≤ (Fintype.card B : ℝ) * ∑ x : TorusSite (k + 1) L, ∑ w : TorusSite (k + 1) L,
          if dist (pos w) (pos x) ≤ ρ then M_flag else 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => ?_
        split_ifs
        · exact hflag w
        · exact le_rfl
    _ ≤ (Fintype.card B : ℝ) * ∑ _x : TorusSite (k + 1) L, ((5 * ρ) ^ (k + 1) * M_flag) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hball x) hM_nonneg
    _ = (5 * ρ) ^ (k + 1) * M_flag * ((L : ℝ) ^ (k + 1) * Fintype.card B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hT : Fintype.card (TorusSite (k + 1) L) = L ^ (k + 1) := by
          change Fintype.card (Fin (k + 1) → ZMod L) = L ^ (k + 1)
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rw [hT]
        push_cast
        ring

private lemma card_box_enlarged_le {L R : ℕ} (cells : Cells (k + 1) L R) (c : Fin cells.card) :
    ((Holes.box (cells.lo c) (cells.hi c) (2 * R)).card : ℝ) ≤ (8 * (R : ℝ)) ^ (k + 1) := by
  have hcard : (Holes.box (cells.lo c) (cells.hi c) (2 * R)).card ≤ (8 * R) ^ (k + 1) := by
    rw [Holes.box, Fintype.card_piFinset]
    calc ∏ j : Fin (k + 1),
            (Finset.Icc (cells.lo c j - ((2 * R : ℕ) : ℤ))
              (cells.hi c j + ((2 * R : ℕ) : ℤ))).card
        ≤ ∏ _j : Fin (k + 1), (8 * R) := by
          refine Finset.prod_le_prod' fun j _ => ?_
          rw [Int.card_Icc]
          have hside := (cells.side c j).2.2
          omega
      _ = (8 * R) ^ (k + 1) := by simp
  exact_mod_cast hcard

private lemma stretched_exp_bound (d J : ℕ) (hd : 1 ≤ d) (hJ : 1 ≤ J) {c₁ η : ℝ}
    (hc₁ : 0 < c₁) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ R : ℕ, 1 ≤ R →
      (8 * (R : ℝ)) ^ d * Real.exp 1 *
        Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (d : ℕ))) / (2 * J)) ^ η) ≤
        C * (R : ℝ) ^ (-(1 / 10 : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℕ) := by exact_mod_cast hd
  have hJ_pos : (0 : ℝ) < (J : ℕ) := by exact_mod_cast hJ
  let β : ℝ := η / (100 * (d : ℕ))
  have hβ : 0 < β := by positivity
  let c₂ : ℝ := c₁ * ((2 * (J : ℝ)) ^ (-η))
  have hc₂ : 0 < c₂ := by positivity
  let m : ℕ := ⌈((d : ℝ) + 1) / β⌉₊ + 1
  have hm_ge : (d : ℝ) + 1 ≤ (m : ℝ) * β := by
    have h1 : ((d : ℝ) + 1) / β ≤ (⌈((d : ℝ) + 1) / β⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((d : ℝ) + 1) / β ≤ (m : ℝ) := by
      have : (⌈((d : ℝ) + 1) / β⌉₊ : ℝ) ≤ (m : ℝ) := by
        simp only [m, Nat.cast_add, Nat.cast_one]
        linarith
      exact le_trans h1 this
    exact (div_le_iff₀ hβ).mp h2
  let C : ℝ := (8 : ℝ) ^ d * Real.exp 1 * (m.factorial : ℝ) / c₂ ^ m
  refine ⟨C, by positivity, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  let x : ℝ := c₂ * (R : ℝ) ^ β
  have hx_pos : 0 < x := by positivity
  have harg : c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (d : ℕ))) / (2 * J)) ^ η = x := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le]
    have hexp : (1 : ℝ) / (100 * (d : ℕ)) * η = β := by ring
    rw [hexp]
    simp only [x, c₂]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (J : ℝ))]
    ring
  rw [neg_mul, harg]
  have hexp_ge : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_pos.le (m + 1)
    have hterm := Finset.single_le_sum
      (f := fun i => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    exact le_trans hterm hsum
  have hexp_neg_le : Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by positivity : 0 < x ^ m / (m.factorial : ℝ)) hexp_ge
    rwa [inv_div] at h1
  have hxm : x ^ m = c₂ ^ m * (R : ℝ) ^ ((m : ℝ) * β) := by
    simp only [x, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, mul_comm]
  have hRpow : (R : ℝ) ^ ((d : ℝ) + 1 / 10) ≤ (R : ℝ) ^ ((m : ℝ) * β) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hinv_Rpow : (R : ℝ) ^ (d : ℝ) / (R : ℝ) ^ ((m : ℝ) * β) ≤ (R : ℝ) ^ (-(1 / 10 : ℝ)) := by
    calc (R : ℝ) ^ (d : ℝ) / (R : ℝ) ^ ((m : ℝ) * β)
        ≤ (R : ℝ) ^ (d : ℝ) / (R : ℝ) ^ ((d : ℝ) + 1 / 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hRpow
      _ = (R : ℝ) ^ ((d : ℝ) - ((d : ℝ) + 1 / 10)) := (Real.rpow_sub hR0 _ _).symm
      _ = (R : ℝ) ^ (-(1 / 10 : ℝ)) := by congr 1; ring
  calc (8 * (R : ℝ)) ^ d * Real.exp 1 * Real.exp (-x)
      ≤ (8 * (R : ℝ)) ^ d * Real.exp 1 * ((m.factorial : ℝ) / x ^ m) :=
        mul_le_mul_of_nonneg_left hexp_neg_le (by positivity)
    _ = C * ((R : ℝ) ^ (d : ℝ) / (R : ℝ) ^ ((m : ℝ) * β)) := by
        rw [mul_pow, ← Real.rpow_natCast (R : ℝ) d, hxm]
        simp only [C]
        ring
    _ ≤ C * (R : ℝ) ^ (-(1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv_Rpow (by positivity)

/-! ### Exponent bounds in `R` and step-size bounds in `r` -/

private lemma rpow_powers_le (k : ℕ) {R : ℕ} (hR : 2 ≤ R) :
    0 < (R : ℝ) ^ (-(5 / 2 : ℝ)) ∧
      (R : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 / 2 ∧
      (R : ℝ) ^ (2 + (1 : ℝ) / 20) / ((R : ℝ) ^ (-(1 / 8 : ℝ)) / 2) *
        (R : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 2 * (R : ℝ) ^ (-(1 / 10 : ℝ)) ∧
      ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) * (R : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (R : ℝ) ^ (-(1 / 10 : ℝ)) ∧
      (R : ℝ) ^ ((1 : ℝ) / 50) * (R : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (R : ℝ) ^ (-(1 / 10 : ℝ)) ∧
      ((R : ℝ) ^ (-(1 / 40 : ℝ)))⁻¹ * (R : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) := by
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  refine ⟨Real.rpow_pos_of_pos hR0 _, ?_, ?_, ?_, ?_, ?_⟩
  · calc (R : ℝ) ^ (-(5 / 2 : ℝ))
        ≤ (2 : ℝ) ^ (-(5 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hR2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  · have hdiv : (R : ℝ) ^ (2 + (1 : ℝ) / 20) / ((R : ℝ) ^ (-(1 / 8 : ℝ)) / 2) *
        (R : ℝ) ^ (-(5 / 2 : ℝ)) = 2 * (R : ℝ) ^ (-(13 / 40 : ℝ)) := by
      rw [div_div_eq_mul_div, Real.rpow_neg hR0.le, div_inv_eq_mul]
      calc (R : ℝ) ^ (2 + (1 : ℝ) / 20) * 2 * (R : ℝ) ^ ((1 : ℝ) / 8) * (R : ℝ) ^ (-(5 / 2 : ℝ))
          = 2 * ((R : ℝ) ^ (2 + (1 : ℝ) / 20) * (R : ℝ) ^ ((1 : ℝ) / 8) *
              (R : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
        _ = 2 * (R : ℝ) ^ (2 + (1 : ℝ) / 20 + 1 / 8 + -(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
        _ = 2 * (R : ℝ) ^ (-(13 / 40 : ℝ)) := by congr 2; norm_num
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by norm_num)
  · have hmul : ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) * (R : ℝ) ^ (-(1 / 8 : ℝ)) =
        (R : ℝ) ^ (-(23 / 200 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
      congr 1
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hmul]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  · rw [← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  · rw [← Real.rpow_neg hR0.le, neg_neg, ← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)

private lemma rpow_tau_le {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ Rτ : ℕ, 2 ≤ Rτ ∧ ∀ R : ℕ, Rτ ≤ R →
      (R : ℝ) ^ (-(1 / 8 : ℝ)) ≤ τ₀ ∧ (R : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 2 := by
  let Rτ : ℕ := max 256 (⌈τ₀⁻¹ ^ (8 : ℕ)⌉₊ + 1)
  refine ⟨Rτ, by omega, fun R hR => ?_⟩
  have h256 : (256 : ℝ) ≤ R := by
    have : 256 ≤ R := le_trans (le_max_left _ _) hR
    exact_mod_cast this
  have hτR : (τ₀⁻¹) ^ (8 : ℕ) ≤ R := by
    have h1 : (τ₀⁻¹) ^ (8 : ℕ) ≤ (⌈τ₀⁻¹ ^ (8 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈τ₀⁻¹ ^ (8 : ℕ)⌉₊ ≤ R := by
      have : ⌈τ₀⁻¹ ^ (8 : ℕ)⌉₊ + 1 ≤ R := le_trans (le_max_right _ _) hR
      omega
    have h3 : (⌈τ₀⁻¹ ^ (8 : ℕ)⌉₊ : ℝ) ≤ R := by exact_mod_cast h2
    exact le_trans h1 h3
  constructor
  · calc (R : ℝ) ^ (-(1 / 8 : ℝ))
        ≤ ((τ₀⁻¹) ^ (8 : ℕ)) ^ (-(1 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hτR (by norm_num)
      _ = (τ₀⁻¹) ^ (((8 : ℕ) : ℝ) * -(1 / 8 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = (τ₀⁻¹) ^ (-1 : ℝ) := by congr 1; norm_num
      _ = τ₀ := by rw [Real.rpow_neg_one, inv_inv]
  · calc (R : ℝ) ^ (-(1 / 8 : ℝ))
        ≤ (256 : ℝ) ^ (-(1 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h256 (by norm_num)
      _ = ((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 8 : ℝ)) := by norm_num
      _ = (2 : ℝ) ^ (((8 : ℕ) : ℝ) * -(1 / 8 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (-1 : ℝ) := by congr 1; norm_num
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num

private lemma rpow_n_bound (k J : ℕ) (hJ : 1 ≤ J) {R : ℕ} (hR : max (200 * J) 10000 ≤ R) :
    100 * (J : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * (J : ℝ)) + 1) ≤ (R : ℝ) := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hR10000 : (10000 : ℝ) ≤ R := by
    have : 10000 ≤ R := le_trans (le_max_right _ _) hR
    exact_mod_cast this
  have hR200J : 200 * (J : ℝ) ≤ R := by
    have : 200 * J ≤ R := le_trans (le_max_left _ _) hR
    exact_mod_cast this
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hexp : (1 : ℝ) / (100 * (k + 1 : ℕ)) ≤ 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hn_le : (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ≤ Real.sqrt (R : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR1 hexp
  have hsqrt_le : 100 * Real.sqrt (R : ℝ) ≤ R := by
    have hsq : (100 * Real.sqrt (R : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR0]
      nlinarith
    nlinarith [Real.sqrt_nonneg (R : ℝ)]
  have hrewrite :
      100 * (J : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * (J : ℝ)) + 1) =
        50 * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) + 100 * (J : ℝ) := by
    field_simp
    ring
  rw [hrewrite]
  linarith

private lemma r_step_bounds {T τ : ℝ} {q R r₁ r : ℕ}
    (hT1 : 1 ≤ T) (hτ_pos : 0 < τ) (hτ_half : τ ≤ 1 / 2) (hR1 : 1 ≤ R)
    (hr : max r₁ (max 1 (max ⌈2 * T / τ⌉₊
      ⌈(q : ℝ) ^ 2 * T ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 40)⌉₊)) ≤ r) :
    let h : ℕ := ⌊τ * (r : ℝ) / T⌋₊
    r₁ ≤ r ∧ 1 ≤ r ∧ 0 < T / (r : ℝ) ∧ T / (r : ℝ) ≤ τ ∧ T / (r : ℝ) ≤ 2 ∧ T ≤ (r : ℝ) ∧
      2 ≤ h ∧ 2 * h ≤ r ∧ (h : ℝ) * (T / (r : ℝ)) ≤ τ ∧ τ / 2 ≤ (h : ℝ) * (T / (r : ℝ)) ∧
      (r : ℝ) * ((q : ℝ) * (T / (r : ℝ))) ^ 2 ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) := by
  intro h
  have hT_pos : 0 < T := by linarith
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hr_r₁ : r₁ ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hr_2T : 2 * T / τ ≤ (r : ℝ) := by
    have h1 : ⌈2 * T / τ⌉₊ ≤ r := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hr_q : (q : ℝ) ^ 2 * T ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 40) ≤ (r : ℝ) := by
    have h1 : ⌈(q : ℝ) ^ 2 * T ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 40)⌉₊ ≤ r := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hδ_pos : 0 < T / (r : ℝ) := div_pos hT_pos hr_pos
  have hδ_le_α : T / (r : ℝ) ≤ τ / 2 := by
    rw [div_le_iff₀ hr_pos]
    have h1 : 2 * T ≤ (r : ℝ) * τ := (div_le_iff₀ hτ_pos).mp hr_2T
    have h2 : τ / 2 * (r : ℝ) = (r : ℝ) * τ / 2 := by ring
    linarith
  have hδ_le_τ : T / (r : ℝ) ≤ τ := by linarith
  have hδ2 : T / (r : ℝ) ≤ 2 := by linarith
  have hTr : T ≤ (r : ℝ) := by
    have : T / (r : ℝ) ≤ 1 := by linarith
    exact (div_le_one hr_pos).mp this
  have hh_le_real : (h : ℝ) ≤ τ * (r : ℝ) / T := Nat.floor_le (by positivity)
  have hh2 : 2 ≤ h := by
    apply Nat.le_floor
    norm_num
    rw [le_div_iff₀ hT_pos]
    have h1 : 2 * T ≤ (r : ℝ) * τ := (div_le_iff₀ hτ_pos).mp hr_2T
    rw [mul_comm τ (r : ℝ)]
    exact h1
  have h2hr : 2 * h ≤ r := by
    have h2 : τ * (r : ℝ) / T ≤ (r : ℝ) / 2 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      nlinarith
    have h1 : ((2 * h : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hhδ_le : (h : ℝ) * (T / (r : ℝ)) ≤ τ := by
    calc (h : ℝ) * (T / (r : ℝ))
        ≤ (τ * (r : ℝ) / T) * (T / (r : ℝ)) := mul_le_mul_of_nonneg_right hh_le_real hδ_pos.le
      _ = τ := by
          rw [div_mul_div_comm, mul_assoc τ (r : ℝ) T, mul_comm (r : ℝ) T]
          exact mul_div_cancel_right₀ τ (mul_ne_zero hT_pos.ne' hr_pos.ne')
  have hα_le_hδ : τ / 2 ≤ (h : ℝ) * (T / (r : ℝ)) := by
    have hgt : τ * (r : ℝ) / T - 1 < (h : ℝ) := Nat.sub_one_lt_floor _
    have hmul : (τ * (r : ℝ) / T - 1) * (T / (r : ℝ)) < (h : ℝ) * (T / (r : ℝ)) :=
      mul_lt_mul_of_pos_right hgt hδ_pos
    have hsimp : (τ * (r : ℝ) / T - 1) * (T / (r : ℝ)) = τ - T / (r : ℝ) := by
      calc (τ * (r : ℝ) / T - 1) * (T / (r : ℝ))
          = (τ * (r : ℝ) / T) * (T / (r : ℝ)) - T / (r : ℝ) := by ring
        _ = τ - T / (r : ℝ) := by
            rw [div_mul_div_comm, mul_assoc τ (r : ℝ) T, mul_comm (r : ℝ) T,
              mul_div_cancel_right₀ τ (mul_ne_zero hT_pos.ne' hr_pos.ne')]
    linarith
  have hq_le : (r : ℝ) * ((q : ℝ) * (T / (r : ℝ))) ^ 2 ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) := by
    have hrew : (r : ℝ) * ((q : ℝ) * (T / (r : ℝ))) ^ 2 = (q : ℝ) ^ 2 * T ^ 2 / (r : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
      field_simp
      all_goals ring
    rw [hrew, div_le_iff₀ hr_pos]
    have ht_pos : 0 < (R : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_pos_of_pos hR_pos _
    have ht_inv : (R : ℝ) ^ (-(1 / 40 : ℝ)) * (R : ℝ) ^ ((1 : ℝ) / 40) = 1 := by
      rw [← Real.rpow_add hR_pos]
      have : -(1 / 40 : ℝ) + (1 : ℝ) / 40 = 0 := by norm_num
      rw [this, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hr_q ht_pos.le
    calc (q : ℝ) ^ 2 * T ^ 2
        = (R : ℝ) ^ (-(1 / 40 : ℝ)) * ((q : ℝ) ^ 2 * T ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 40)) := by
          calc (q : ℝ) ^ 2 * T ^ 2
              = (q : ℝ) ^ 2 * T ^ 2 * ((R : ℝ) ^ (-(1 / 40 : ℝ)) * (R : ℝ) ^ ((1 : ℝ) / 40)) := by
                rw [ht_inv, mul_one]
            _ = (R : ℝ) ^ (-(1 / 40 : ℝ)) * ((q : ℝ) ^ 2 * T ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 40)) := by
                ring
      _ ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) * (r : ℝ) := hmul
  exact ⟨hr_r₁, hr1, hδ_pos, hδ_le_τ, hδ2, hTr, hh2, h2hr, hhδ_le, hα_le_hδ, hq_le⟩

/-! ### Energy, single-picture, and unusable-cell estimates -/

private lemma energy_cells_le {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (cells : Cells (k + 1) L R) (hR : 1 ≤ R) {K₃ : ℝ}
    (hsumle : ∀ F : TorusSite (k + 1) L → ℝ, (∀ x, 0 ≤ F x) →
      ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R), F (move 0 z) ≤ K₃ * ∑ x, F x)
    (hK₃ : 0 ≤ K₃) {r : ℕ} (hr : 1 ≤ r) {δ θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ∑ i : P.Hole r base,
          (if i.1.1 = move 0 z then P.energyAt r δ θ base (P.resolved r δ θ base f) i else 0) ≤
      K₃ * θ * ((L : ℝ) ^ (k + 1) * Fintype.card B) := by
  let u := P.resolved r δ θ base f
  have hθ1 : θ < 1 := by linarith
  let F : TorusSite (k + 1) L → ℝ := fun x =>
    ∑ i : P.Hole r base, if i.1.1 = x then P.energyAt r δ θ base u i else 0
  have hFnonneg : ∀ x, 0 ≤ F x := fun x =>
    Finset.sum_nonneg fun i _ =>
      ite_nonneg (energyAt_nonneg P hr ⟨hθ0.le, hθ1⟩ hp base u i) le_rfl
  have hsumF : ∑ x : TorusSite (k + 1) L, F x = ∑ i : P.Hole r base, P.energyAt r δ θ base u i := by
    calc ∑ x : TorusSite (k + 1) L, ∑ i : P.Hole r base,
            (if i.1.1 = x then P.energyAt r δ θ base u i else 0)
        = ∑ i : P.Hole r base, ∑ x : TorusSite (k + 1) L,
            if i.1.1 = x then P.energyAt r δ θ base u i else 0 := Finset.sum_comm
      _ = ∑ i : P.Hole r base, P.energyAt r δ θ base u i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
  have hK := P.step_stochastic base hr ⟨hθ0.le, hθ1⟩ hp
  have henergy : ∑ i : P.Hole r base, P.energyAt r δ θ base u i ≤ θ * Fintype.card (P.Hole r base) :=
    resolvent_energy' hK hθ0 hθhalf (fun i => hf i.1.1)
  calc ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R), F (move 0 z)
      ≤ K₃ * ∑ x, F x := hsumle F hFnonneg
    _ = K₃ * ∑ i : P.Hole r base, P.energyAt r δ θ base u i := by rw [hsumF]
    _ ≤ K₃ * (θ * Fintype.card (P.Hole r base)) := mul_le_mul_of_nonneg_left henergy hK₃
    _ = K₃ * θ * (Fintype.card (P.Hole r base) : ℝ) := by ring
    _ ≤ K₃ * θ * ((L : ℝ) ^ (k + 1) * Fintype.card B) :=
        mul_le_mul_of_nonneg_left (card_hole_le P r base) (mul_nonneg hK₃ hθ0.le)

private lemma non_sane_abs_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r : ℕ} (hr : 1 ≤ r) {δ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ i : P.Hole r base, f i.1.1 * P.resolved r δ θ base f i| ≤
      (L : ℝ) ^ (k + 1) * Fintype.card B := by
  have hK := P.step_stochastic base hr ⟨hθ0.le, hθ1⟩ hp
  have hu : ∀ i : P.Hole r base, |P.resolved r δ θ base f i| ≤ 1 :=
    fun i => resolvent_bound' hK hθ0 hθ1.le (fun j => hf j.1.1) i
  calc |∑ i : P.Hole r base, f i.1.1 * P.resolved r δ θ base f i|
      ≤ ∑ i : P.Hole r base, |f i.1.1 * P.resolved r δ θ base f i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : P.Hole r base, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        nlinarith [hf i.1.1, hu i, abs_nonneg (f i.1.1), abs_nonneg (P.resolved r δ θ base f i)]
    _ = (Fintype.card (P.Hole r base) : ℝ) := by simp
    _ ≤ (L : ℝ) ^ (k + 1) * Fintype.card B := card_hole_le P r base

private lemma one_picture_sane {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (cells : Cells (k + 1) L R) {M J E D r h : ℕ} {T θ α K₁ : ℝ}
    (hr : 1 ≤ r) (hR : 1 ≤ R) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hK₁ : 0 ≤ K₁)
    (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcell : ∀ c : Fin cells.card,
      (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))) →
      ∃ a : ℝ, |a| ≤ 1 ∧
        ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base,
            (if i.1.1 = move 0 z then (P.resolved r (T / r) θ base f i - a) ^ 2 else 0) ≤
          K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
            (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
              ∑ i : P.Hole r base,
                if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
                else 0) +
          4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z ∧
                P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
                  (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) :
    let u := P.resolved r (T / r) θ base f
    let Usable : Fin cells.card → Prop := fun c =>
      ∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))
    |∑ i : P.Hole r base, f i.1.1 * u i| ≤
      ((R : ℝ) ^ (-(1 / 40 : ℝ)) * ((L : ℝ) ^ (k + 1) * Fintype.card B)) / 2 +
      (((R : ℝ) ^ (-(1 / 40 : ℝ)))⁻¹ / 2) *
        (K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base, if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
         4 * ∑ i : P.Hole r base,
           (if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
             (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
         ∑ c, if Usable c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) +
      ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
  intro u Usable
  have hK := P.step_stochastic base hr ⟨hθ0.le, hθ1⟩ hp
  have hu : ∀ i : P.Hole r base, |u i| ≤ 1 :=
    fun i => resolvent_bound' hK hθ0 hθ1.le (fun j => hf j.1.1) i
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have ha_ex : ∀ c : Fin cells.card, ∃ a : ℝ, |a| ≤ 1 ∧
      ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then (u i - a) ^ 2 else 0) ≤
        K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base, if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
        4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base, (if i.1.1 = move 0 z ∧
            P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
              (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
        (if Usable c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) := by
    intro c
    by_cases huc : Usable c
    · obtain ⟨a, ha, hle⟩ := hcell c huc
      refine ⟨a, ha, ?_⟩
      rw [← sum_cell_holes P r base cells c (fun i => (u i - a) ^ 2), if_pos huc, add_zero]
      exact hle
    · refine ⟨0, by norm_num, ?_⟩
      rw [if_neg huc]
      have hQ0 : ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then (u i - 0) ^ 2 else 0) ≤
          (Fintype.card B : ℝ) * (cells.sites c).card := by
        calc ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then (u i - 0) ^ 2 else 0)
            ≤ ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · have h1 := abs_le.mp (hu i)
                nlinarith
              · exact le_rfl
          _ ≤ (Fintype.card B : ℝ) *
                ∑ x : TorusSite (k + 1) L, if x ∈ cells.sites c then (1 : ℝ) else 0 :=
              sum_hole_site_le P r base (fun x => if x ∈ cells.sites c then (1 : ℝ) else 0)
                (fun x => ite_nonneg zero_le_one le_rfl)
          _ = (Fintype.card B : ℝ) * (cells.sites c).card := by
              congr 1
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, mul_one]
      have hE_nonneg : 0 ≤ K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ =>
            ite_nonneg (energyAt_nonneg P hr ⟨hθ0.le, hθ1⟩ hp base u i) le_rfl)
      have hEx_nonneg : 0 ≤ 4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base, (if i.1.1 = move 0 z ∧
            P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
              (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) :=
        mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ => ite_nonneg zero_le_one le_rfl)
      linarith
  let a : Fin cells.card → ℝ := fun c => Classical.choose (ha_ex c)
  have ha_abs : ∀ c, |a c| ≤ 1 := fun c => (Classical.choose_spec (ha_ex c)).1
  have ha_le : ∀ c,
      ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) ≤
        K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base, if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
        4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base, (if i.1.1 = move 0 z ∧
            P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
              (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
        (if Usable c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) :=
    fun c => (Classical.choose_spec (ha_ex c)).2
  have hEx_sum :
      ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base, (if i.1.1 = move 0 z ∧
            P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
              (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) =
        ∑ i : P.Hole r base,
          if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
            (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0 := by
    let gEx : P.Hole r base → ℝ := fun i =>
      if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
        (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0
    calc ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
            ∑ i : P.Hole r base, (if i.1.1 = move 0 z ∧
              P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
                (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0)
        = ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
            ∑ i : P.Hole r base, (if i.1.1 = move 0 z then gEx i else 0) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun i _ => ?_
          simp only [gEx]
          split_ifs <;> tauto
      _ = ∑ c, ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then gEx i else 0) := by
          refine Finset.sum_congr rfl fun c _ => sum_cell_holes P r base cells c gEx
      _ = ∑ i : P.Hole r base, gEx i := sum_all_cells_holes P r base cells gEx
  have hQ_sum :
      ∑ c, ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) ≤
        K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base, if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
        4 * ∑ i : P.Hole r base,
          (if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
            (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
        ∑ c, if Usable c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card := by
    calc ∑ c, ∑ i : P.Hole r base, (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0)
        ≤ ∑ c, (K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
            (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
              ∑ i : P.Hole r base, if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
            4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
              ∑ i : P.Hole r base, (if i.1.1 = move 0 z ∧
                P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
                  (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
            (if Usable c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card)) :=
          Finset.sum_le_sum fun c _ => ha_le c
      _ = K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
            (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
              ∑ i : P.Hole r base, if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
          4 * ∑ i : P.Hole r base,
            (if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
              (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
          ∑ c, if Usable c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hEx_sum]
  have hsplit :
      ∑ i : P.Hole r base, f i.1.1 * u i =
        (∑ c, ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 * (u i - a c) else 0) +
        (∑ c, a c * ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0) := by
    rw [← sum_all_cells_holes P r base cells (fun i => f i.1.1 * u i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  let t : ℝ := (R : ℝ) ^ (-(1 / 40 : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hR0 _
  have hpart1 :
      |∑ c, ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 * (u i - a c) else 0| ≤
        (t * ((L : ℝ) ^ (k + 1) * Fintype.card B)) / 2 +
        (t⁻¹ / 2) * ∑ c, ∑ i : P.Hole r base,
          (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) := by
    calc |∑ c, ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 * (u i - a c) else 0|
        ≤ ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 * (u i - a c) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, ∑ i : P.Hole r base,
            |if i.1.1 ∈ cells.sites c then f i.1.1 * (u i - a c) else 0| :=
          Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, ∑ i : P.Hole r base,
            if i.1.1 ∈ cells.sites c then (t * 1 + t⁻¹ * (u i - a c) ^ 2) / 2 else 0 := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have h1 := am_gm_abs ht (f i.1.1) (u i - a c)
            have hf2 : (f i.1.1) ^ 2 ≤ 1 := by
              have := abs_le.mp (hf i.1.1)
              nlinarith
            have h2 : t * (f i.1.1) ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left hf2 ht.le
            linarith
          · simp
      _ = (t / 2) * (∑ c, ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then (1 : ℝ) else 0) +
          (t⁻¹ / 2) * ∑ c, ∑ i : P.Hole r base,
            (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) := by
          have hterm : ∀ c, ∑ i : P.Hole r base,
              (if i.1.1 ∈ cells.sites c then (t * 1 + t⁻¹ * (u i - a c) ^ 2) / 2 else 0) =
              (t / 2) * (∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then (1 : ℝ) else 0) +
              (t⁻¹ / 2) * ∑ i : P.Hole r base,
                (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) := by
            intro c
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (t * (Fintype.card (P.Hole r base) : ℝ)) / 2 +
          (t⁻¹ / 2) * ∑ c, ∑ i : P.Hole r base,
            (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) := by
          rw [sum_all_cells_holes P r base cells (fun _ => (1 : ℝ))]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          ring
      _ ≤ (t * ((L : ℝ) ^ (k + 1) * Fintype.card B)) / 2 +
          (t⁻¹ / 2) * ∑ c, ∑ i : P.Hole r base,
            (if i.1.1 ∈ cells.sites c then (u i - a c) ^ 2 else 0) := by
          have := mul_le_mul_of_nonneg_left (card_hole_le P r base) ht.le
          linarith
  have hpart2 :
      |∑ c, a c * ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| ≤
        ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
    calc |∑ c, a c * ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0|
        ≤ ∑ c, |a c * ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul]
          calc |a c| * |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0|
              ≤ 1 * |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| :=
                mul_le_mul_of_nonneg_right (ha_abs c) (abs_nonneg _)
            _ = |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := one_mul _
  rw [hsplit]
  have htri := abs_add_le
    (∑ c, ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 * (u i - a c) else 0)
    (∑ c, a c * ∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0)
  have hQ_mul := mul_le_mul_of_nonneg_left hQ_sum (by positivity : 0 ≤ t⁻¹ / 2)
  dsimp only [t] at hpart1 hQ_mul
  linarith

private lemma one_picture_bound {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (cells : Cells (k + 1) L R) {M J E D r h : ℕ} {T θ α K₁ : ℝ}
    (hr : 1 ≤ r) (hR : 1 ≤ R) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hK₁ : 0 ≤ K₁)
    (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcell : P.Sane r (T / r) θ base → ∀ c : Fin cells.card,
      (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))) →
      ∃ a : ℝ, |a| ≤ 1 ∧
        ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base,
            (if i.1.1 = move 0 z then (P.resolved r (T / r) θ base f i - a) ^ 2 else 0) ≤
          K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
            (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
              ∑ i : P.Hole r base,
                if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
                else 0) +
          4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z ∧
                P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
                  (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) :
    let t : ℝ := (R : ℝ) ^ (-(1 / 40 : ℝ))
    let N : ℝ := (L : ℝ) ^ (k + 1) * Fintype.card B
    |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) θ base f i| ≤
      (t * N) / 2 +
      (t⁻¹ / 2) *
        (K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
              else 0) +
         4 * ∑ i : P.Hole r base,
           (if (∃ w, dist (pos w) (pos i.1.1) ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ∧
             P.Flag r base D h w) then (1 : ℝ) else 0) +
         4 * ∑ i : P.Hole r base,
           (if (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤
             K₁ * (R : ℝ) ^ ((1 : ℝ) / 50) then (1 : ℝ) else 0) +
         ∑ c, if (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
           ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
             P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
               ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)))
           then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) +
      (if P.Sane r (T / r) θ base then (0 : ℝ) else N) +
      ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
  intro t N
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hR_pos _
  have hN_nonneg : 0 ≤ N := by dsimp only [N]; positivity
  by_cases hsane : P.Sane r (T / r) θ base
  · rw [if_pos hsane, add_zero]
    have h1 := one_picture_sane P cells hr hR hθ0 hθ1 hα hK₁ hp base f hf (hcell hsane)
    have hEx_le :
        4 * ∑ i : P.Hole r base,
          (if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
            (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) ≤
          4 * ∑ i : P.Hole r base,
            (if (∃ w, dist (pos w) (pos i.1.1) ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ∧
              P.Flag r base D h w) then (1 : ℝ) else 0) +
          4 * ∑ i : P.Hole r base,
            (if (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤
              K₁ * (R : ℝ) ^ ((1 : ℝ) / 50) then (1 : ℝ) else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
      dsimp only [Exceptional]
      exact ite_or_le_add
    have hQ_le :
        K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
              else 0) +
        4 * ∑ i : P.Hole r base,
          (if P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
            (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) +
        ∑ c, (if (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
          ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
            P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
              ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)))
          then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) ≤
        K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
          (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
              else 0) +
        4 * ∑ i : P.Hole r base,
          (if (∃ w, dist (pos w) (pos i.1.1) ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ∧
            P.Flag r base D h w) then (1 : ℝ) else 0) +
        4 * ∑ i : P.Hole r base,
          (if (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤
            K₁ * (R : ℝ) ^ ((1 : ℝ) / 50) then (1 : ℝ) else 0) +
        ∑ c, (if (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
          ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
            P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
              ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)))
          then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) := by
      have h' := add_le_add (le_refl (K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
        (∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
          ∑ i : P.Hole r base,
            if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
            else 0))) hEx_le
      rw [← add_assoc] at h'
      exact add_le_add h' le_rfl
    have hmul := mul_le_mul_of_nonneg_left hQ_le (by positivity : 0 ≤ t⁻¹ / 2)
    have hstep := add_le_add (add_le_add (le_refl ((t * N) / 2)) hmul)
      (le_refl (∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0|))
    exact le_trans h1 hstep
  · rw [if_neg hsane]
    have hns : |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) θ base f i| ≤ N :=
      non_sane_abs_le P hr hθ0 hθ1 hp base f hf
    have hE0 : 0 ≤ K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
        ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
          ∑ i : P.Hole r base,
            if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
            else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun z _ =>
        Finset.sum_nonneg fun i _ => ite_nonneg (energyAt_nonneg P hr ⟨hθ0.le, hθ1⟩ hp base _ i) le_rfl)
    have hFl0 : 0 ≤ 4 * ∑ i : P.Hole r base,
        (if (∃ w, dist (pos w) (pos i.1.1) ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ∧
          P.Flag r base D h w) then (1 : ℝ) else 0) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    have hCl0 : 0 ≤ 4 * ∑ i : P.Hole r base,
        (if (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤
          K₁ * (R : ℝ) ^ ((1 : ℝ) / 50) then (1 : ℝ) else 0) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    have hUn0 : 0 ≤ ∑ c, if (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)))
        then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card :=
      Finset.sum_nonneg fun c _ =>
        ite_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hSf0 : 0 ≤ ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 0 ≤ (t * N) / 2 := by positivity
    have h2 := mul_nonneg (by positivity : 0 ≤ t⁻¹ / 2)
      (add_nonneg (add_nonneg (add_nonneg hE0 hFl0) hCl0) hUn0)
    exact le_trans hns (le_trans (le_add_of_nonneg_left (add_nonneg h1 h2))
      (le_add_of_nonneg_right hSf0))

private lemma unusable_expectation_le {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (cells : Cells (k + 1) L R) {M J E r h : ℕ} {T θ c₁ η : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
    (hcross : ∀ x : TorusSite (k + 1) L,
      ∑ base, P.mass r (T / r) θ base *
        (if SparseWitness.Crosses {z : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move x (J • z))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) then (1 : ℝ) else 0) ≤
        Real.exp 1 * Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η)) :
    let Usable : (Fin (P.last r + 1) → Bool) → Fin cells.card → Prop := fun base c =>
      ∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))
    ∑ base, P.mass r (T / r) θ base *
        (∑ c, if Usable base c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card) ≤
      (8 * (R : ℝ)) ^ (k + 1) * Real.exp 1 *
        Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η) *
        ((L : ℝ) ^ (k + 1) * Fintype.card B) := by
  intro Usable
  have hmass : ∀ base, 0 ≤ P.mass r (T / r) θ base := fun base => mass_nonneg_torusThin P r hp base
  let p_cross : ℝ := Real.exp 1 *
    Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η)
  have hcell_prob : ∀ c : Fin cells.card,
      ∑ base, P.mass r (T / r) θ base * (if Usable base c then (0 : ℝ) else (1 : ℝ)) ≤
        (8 * (R : ℝ)) ^ (k + 1) * p_cross := by
    intro c
    have hpt : ∀ base, (if Usable base c then (0 : ℝ) else (1 : ℝ)) ≤
        ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
          if SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
            P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
              ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) then (1 : ℝ) else 0 := by
      intro base
      split_ifs with huc
      · exact Finset.sum_nonneg fun z _ => ite_nonneg zero_le_one le_rfl
      · simp only [Usable, not_forall, not_not] at huc
        obtain ⟨z₀, hz₀, hcr⟩ := huc
        have hle := Finset.single_le_sum
          (f := fun z =>
            if SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
              P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
                ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) then (1 : ℝ) else 0)
          (fun z _ => ite_nonneg zero_le_one le_rfl) hz₀
        rw [if_pos hcr] at hle
        exact hle
    calc ∑ base, P.mass r (T / r) θ base * (if Usable base c then (0 : ℝ) else (1 : ℝ))
        ≤ ∑ base, P.mass r (T / r) θ base *
            ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
              if SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
                P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
                  ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (hpt base) (hmass base)
      _ = ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
            ∑ base, P.mass r (T / r) θ base *
              if SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
                P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
                  ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) then (1 : ℝ) else 0 := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R), p_cross :=
          Finset.sum_le_sum fun z _ => hcross (move 0 z)
      _ = ((Holes.box (cells.lo c) (cells.hi c) (2 * R)).card : ℝ) * p_cross := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (R : ℝ)) ^ (k + 1) * p_cross :=
          mul_le_mul_of_nonneg_right (card_box_enlarged_le cells c) (by positivity)
  calc ∑ base, P.mass r (T / r) θ base *
          (∑ c, if Usable base c then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card)
      = ∑ c, ((Fintype.card B : ℝ) * (cells.sites c).card) *
          ∑ base, P.mass r (T / r) θ base * (if Usable base c then (0 : ℝ) else (1 : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun base _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ c, ((Fintype.card B : ℝ) * (cells.sites c).card) *
          ((8 * (R : ℝ)) ^ (k + 1) * p_cross) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcell_prob c) (by positivity)
    _ = (8 * (R : ℝ)) ^ (k + 1) * p_cross *
          ((∑ c, ((cells.sites c).card : ℝ)) * Fintype.card B) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ = (8 * (R : ℝ)) ^ (k + 1) * p_cross * ((L : ℝ) ^ (k + 1) * Fintype.card B) := by
        rw [cells.sum_card]
    _ = (8 * (R : ℝ)) ^ (k + 1) * Real.exp 1 *
          Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η) *
          ((L : ℝ) ^ (k + 1) * Fintype.card B) := by
        simp only [p_cross]
        ring

private lemma mean_pairing_fixed_r {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (P : TorusRound C L B m₀ c₀ w₀) (cells : Cells (k + 1) L R)
    {M J E D r h : ℕ} {T K₁ K₂ K₃ c₁ η C_un : ℝ}
    (hT_pos : 0 < T) (hR2 : 2 ≤ R) (hr1 : 1 ≤ r) (hδ_pos : 0 < T / (r : ℝ))
    (hδ2 : T / (r : ℝ) ≤ 2) (hK₁ : 1 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hC_un : 0 ≤ C_un)
    (hq_le : (r : ℝ) * ((P.q : ℝ) * (T / (r : ℝ))) ^ 2 ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)))
    (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hsumle : ∀ F : TorusSite (k + 1) L → ℝ, (∀ x, 0 ≤ F x) →
      ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R), F (move 0 z) ≤ K₃ * ∑ x, F x)
    (hflag : ∀ x : TorusSite (k + 1) L,
      ∑ base, P.mass r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        (if P.Flag r base D h x then (1 : ℝ) else 0) ≤
        K₂ * (D : ℝ) ^ (k + 1) * (T / (r : ℝ) * r + 1) * (R : ℝ) ^ (-(1 / 8 : ℝ)))
    (hcross : ∀ x : TorusSite (k + 1) L,
      ∑ base, P.mass r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        (if SparseWitness.Crosses {z : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move x (J • z))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) then (1 : ℝ) else 0) ≤
        Real.exp 1 * Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η))
    (hstretch : (8 * (R : ℝ)) ^ (k + 1) * Real.exp 1 *
      Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η) ≤
      C_un * (R : ℝ) ^ (-(1 / 10 : ℝ)))
    (hcell : ∀ (hp : ∀ s, 0 ≤ P.rate r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) s ∧
        P.rate r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) s ≤ 1)
      (base : Fin (P.last r + 1) → Bool),
      P.Sane r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base → ∀ c : Fin cells.card,
      (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
          P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
            ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))) →
      ∃ a : ℝ, |a| ≤ 1 ∧
        ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
          ∑ i : P.Hole r base,
            (if i.1.1 = move 0 z then
              (P.resolved r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base f i - a) ^ 2 else 0) ≤
          K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / ((R : ℝ) ^ (-(1 / 8 : ℝ)) / 2) *
            (∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
              ∑ i : P.Hole r base,
                if i.1.1 = move 0 z then
                  P.energyAt r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base
                    (P.resolved r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base f) i
                else 0) +
          4 * ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) 0,
            ∑ i : P.Hole r base,
              if i.1.1 = move 0 z ∧
                P.Exceptional r hp base D h (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
                  (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0) :
    let C_Q : ℝ := 2 * K₁ * K₃ +
      4 * (5 * K₁) ^ (k + 1) * K₂ * (D : ℝ) ^ (k + 1) * (T + 1) + 4 * K₁ + C_un
    ∑ base, P.mass r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base f i| ≤
      ((3 / 2 + C_Q / 2) * (Fintype.card B : ℝ)) * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) +
        ∑ base, P.mass r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base * ∑ c, |∑ i : P.Hole r base,
          if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
  intro C_Q
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hK₁0 : 0 ≤ K₁ := by linarith
  have hC_Q_nonneg : 0 ≤ C_Q := by dsimp only [C_Q]; positivity
  let θ : ℝ := (R : ℝ) ^ (-(5 / 2 : ℝ))
  let τ : ℝ := (R : ℝ) ^ (-(1 / 8 : ℝ))
  let α : ℝ := τ / 2
  let t : ℝ := (R : ℝ) ^ (-(1 / 40 : ℝ))
  let N : ℝ := (L : ℝ) ^ (k + 1) * Fintype.card B
  have hN_nonneg : 0 ≤ N := by dsimp only [N]; positivity
  have hpow := rpow_powers_le k hR2
  have hθ0 : 0 < θ := hpow.1
  have hθhalf : θ ≤ 1 / 2 := hpow.2.1
  have hθ1 : θ < 1 := by linarith
  have hpow_E : (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * θ ≤ 2 * (R : ℝ) ^ (-(1 / 10 : ℝ)) := hpow.2.2.1
  have hpow_F : ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) * τ ≤
      (R : ℝ) ^ (-(1 / 10 : ℝ)) := hpow.2.2.2.1
  have hpow_C : (R : ℝ) ^ ((1 : ℝ) / 50) * θ ≤ (R : ℝ) ^ (-(1 / 10 : ℝ)) := hpow.2.2.2.2.1
  have hpow_t : t⁻¹ * (R : ℝ) ^ (-(1 / 10 : ℝ)) ≤ t := hpow.2.2.2.2.2
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hR_pos _
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hR_pos _
  have hp : ∀ s, 0 ≤ P.rate r (T / r) θ s ∧ P.rate r (T / r) θ s ≤ 1 :=
    rate_unit_aux P hc₀ r ⟨hδ_pos.le, hδ2⟩ ⟨hθ0.le, hθ1.le⟩
  have hmass : ∀ base, 0 ≤ P.mass r (T / r) θ base := fun base => mass_nonneg_torusThin P r hp base
  have hmass_sum : ∑ base, P.mass r (T / r) θ base ≤ 1 :=
    mass_sum_le_one P hc₀ r hδ_pos hδ2 hθ0.le hθ1.le
  let E_term : (Fin (P.last r + 1) → Bool) → ℝ := fun base =>
    K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
      ∑ c, ∑ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
        ∑ i : P.Hole r base,
          if i.1.1 = move 0 z then P.energyAt r (T / r) θ base (P.resolved r (T / r) θ base f) i
          else 0
  let Fl_term : (Fin (P.last r + 1) → Bool) → ℝ := fun base =>
    4 * ∑ i : P.Hole r base,
      if (∃ w, dist (pos w) (pos i.1.1) ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ∧
        P.Flag r base D h w) then (1 : ℝ) else 0
  let Cl_term : (Fin (P.last r + 1) → Bool) → ℝ := fun base =>
    4 * ∑ i : P.Hole r base,
      if (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤
        K₁ * (R : ℝ) ^ ((1 : ℝ) / 50) then (1 : ℝ) else 0
  let Un_term : (Fin (P.last r + 1) → Bool) → ℝ := fun base =>
    ∑ c, if (∀ z ∈ Holes.box (cells.lo c) (cells.hi c) (2 * R),
      ¬ SparseWitness.Crosses {w : Fin (k + 1) → ℤ |
        P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
          ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)))
      then (0 : ℝ) else (Fintype.card B : ℝ) * (cells.sites c).card
  let Sf_term : (Fin (P.last r + 1) → Bool) → ℝ := fun base =>
    ∑ c, |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0|
  have hpt : ∀ base,
      |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) θ base f i| ≤
        (t * N) / 2 + (t⁻¹ / 2) * (E_term base + Fl_term base + Cl_term base + Un_term base) +
        (if P.Sane r (T / r) θ base then (0 : ℝ) else N) + Sf_term base :=
    fun base => one_picture_bound P cells hr1 hR1 hθ0 hθ1 hα0 hK₁0 hp base f hf (hcell hp base)
  have hE_exp : ∑ base, P.mass r (T / r) θ base * E_term base ≤
      (2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
    have hE_pt : ∀ base, E_term base ≤ (2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
      intro base
      have h1 := energy_cells_le P cells hR1 hsumle hK₃ hr1 hθ0 hθhalf hp base f hf
      calc E_term base
          ≤ K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * (K₃ * θ * N) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K₁ * K₃ * ((R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * θ) * N := by ring
        _ ≤ K₁ * K₃ * (2 * (R : ℝ) ^ (-(1 / 10 : ℝ))) * N := by
            refine mul_le_mul_of_nonneg_right ?_ hN_nonneg
            exact mul_le_mul_of_nonneg_left hpow_E (by positivity)
        _ = (2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by ring
    calc ∑ base, P.mass r (T / r) θ base * E_term base
        ≤ ∑ base, P.mass r (T / r) θ base * ((2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N) :=
          Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (hE_pt base) (hmass base)
      _ = (∑ base, P.mass r (T / r) θ base) * ((2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N) :=
          mul_le_mul_of_nonneg_right hmass_sum (by positivity)
      _ = (2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := one_mul _
  have hFl_exp : ∑ base, P.mass r (T / r) θ base * Fl_term base ≤
      (4 * (5 * K₁) ^ (k + 1) * K₂ * (D : ℝ) ^ (k + 1) * (T + 1)) *
        (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
    have hρ1 : 1 ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) :=
        Real.one_le_rpow (by exact_mod_cast hR1) (by positivity)
      nlinarith
    have hfl := flags_expectation_le P hp hρ1 hflag
    have hδr : T / (r : ℝ) * (r : ℝ) = T := div_mul_cancel₀ T (ne_of_gt hr_pos)
    rw [hδr] at hfl
    calc ∑ base, P.mass r (T / r) θ base * Fl_term base
        = 4 * ∑ base, P.mass r (T / r) θ base *
            ∑ i : P.Hole r base,
              if (∃ w, dist (pos w) (pos i.1.1) ≤ K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ∧
                P.Flag r base D h w) then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun base _ => ?_
          simp only [Fl_term]
          ring
      _ ≤ 4 * ((5 * (K₁ * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))) ^ (k + 1) *
            (K₂ * (D : ℝ) ^ (k + 1) * (T + 1) * τ) * N) :=
          mul_le_mul_of_nonneg_left hfl (by norm_num)
      _ = (4 * (5 * K₁) ^ (k + 1) * K₂ * (D : ℝ) ^ (k + 1) * (T + 1)) *
            (((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) * τ) * N := by
          rw [← mul_assoc (5 : ℝ) K₁, mul_pow]
          ring
      _ ≤ (4 * (5 * K₁) ^ (k + 1) * K₂ * (D : ℝ) ^ (k + 1) * (T + 1)) *
            (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
          refine mul_le_mul_of_nonneg_right ?_ hN_nonneg
          exact mul_le_mul_of_nonneg_left hpow_F (by positivity)
  have hCl_exp : ∑ base, P.mass r (T / r) θ base * Cl_term base ≤
      (4 * K₁) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
    have htr := mean_trace P hc₀ hr1 ⟨hδ_pos.le, hδ2⟩ ⟨hθ0, hθ1⟩
    calc ∑ base, P.mass r (T / r) θ base * Cl_term base
        ≤ ∑ base, P.mass r (T / r) θ base *
            (4 * (K₁ * (R : ℝ) ^ ((1 : ℝ) / 50) *
              (θ * ((1 - (1 - θ) • P.step r (T / r) θ base)⁻¹).trace))) := by
          refine Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left ?_ (hmass base)
          exact mul_le_mul_of_nonneg_left
            (small_classes_le P hr1 ⟨hθ0, hθ1⟩ hp base (by positivity)) (by norm_num)
      _ = (4 * K₁) * ((R : ℝ) ^ ((1 : ℝ) / 50) * θ) *
            ∑ base, P.mass r (T / r) θ base *
              ((1 - (1 - θ) • P.step r (T / r) θ base)⁻¹).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun base _ => by ring
      _ ≤ (4 * K₁) * ((R : ℝ) ^ ((1 : ℝ) / 50) * θ) * N :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ ≤ (4 * K₁) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
          refine mul_le_mul_of_nonneg_right ?_ hN_nonneg
          exact mul_le_mul_of_nonneg_left hpow_C (by positivity)
  have hUn_exp : ∑ base, P.mass r (T / r) θ base * Un_term base ≤
      C_un * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
    calc ∑ base, P.mass r (T / r) θ base * Un_term base
        ≤ (8 * (R : ℝ)) ^ (k + 1) * Real.exp 1 *
            Real.exp (-c₁ * ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)) ^ η) * N :=
          unusable_expectation_le P cells hp hcross
      _ ≤ (C_un * (R : ℝ) ^ (-(1 / 10 : ℝ))) * N :=
          mul_le_mul_of_nonneg_right hstretch hN_nonneg
  have hSane_exp : ∑ base, P.mass r (T / r) θ base *
      (if P.Sane r (T / r) θ base then (0 : ℝ) else N) ≤ t * N := by
    have hs := P.sane_prob r hc₀ hδ_pos hδ2 hθ0.le hθ1.le
    calc ∑ base, P.mass r (T / r) θ base * (if P.Sane r (T / r) θ base then (0 : ℝ) else N)
        = N * ∑ base, P.mass r (T / r) θ base *
            (if P.Sane r (T / r) θ base then (0 : ℝ) else 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun base _ => ?_
          by_cases hs' : P.Sane r (T / r) θ base
          · rw [if_pos hs', if_pos hs']; ring
          · rw [if_neg hs', if_neg hs']; ring
      _ ≤ N * ((r : ℝ) * ((P.q : ℝ) * (T / (r : ℝ))) ^ 2) := mul_le_mul_of_nonneg_left hs hN_nonneg
      _ ≤ N * t := mul_le_mul_of_nonneg_left hq_le hN_nonneg
      _ = t * N := mul_comm _ _
  have hQ_exp : ∑ base, P.mass r (T / r) θ base *
      (E_term base + Fl_term base + Cl_term base + Un_term base) ≤
      C_Q * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
    have hsplit_sum :
        ∑ base, P.mass r (T / r) θ base *
            (E_term base + Fl_term base + Cl_term base + Un_term base) =
          (∑ base, P.mass r (T / r) θ base * E_term base) +
          (∑ base, P.mass r (T / r) θ base * Fl_term base) +
          (∑ base, P.mass r (T / r) θ base * Cl_term base) +
          (∑ base, P.mass r (T / r) θ base * Un_term base) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hrhs : C_Q * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N =
        (2 * K₁ * K₃) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N +
        (4 * (5 * K₁) ^ (k + 1) * K₂ * (D : ℝ) ^ (k + 1) * (T + 1)) *
          (R : ℝ) ^ (-(1 / 10 : ℝ)) * N +
        (4 * K₁) * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N +
        C_un * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
      simp only [C_Q]
      ring
    rw [hsplit_sum, hrhs]
    exact add_le_add (add_le_add (add_le_add hE_exp hFl_exp) hCl_exp) hUn_exp
  calc ∑ base, P.mass r (T / r) θ base *
          |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) θ base f i|
      ≤ ∑ base, P.mass r (T / r) θ base *
          ((t * N) / 2 + (t⁻¹ / 2) * (E_term base + Fl_term base + Cl_term base + Un_term base) +
            (if P.Sane r (T / r) θ base then (0 : ℝ) else N) + Sf_term base) :=
        Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (hpt base) (hmass base)
    _ = (∑ base, P.mass r (T / r) θ base) * ((t * N) / 2) +
        (t⁻¹ / 2) * ∑ base, P.mass r (T / r) θ base *
          (E_term base + Fl_term base + Cl_term base + Un_term base) +
        (∑ base, P.mass r (T / r) θ base *
          (if P.Sane r (T / r) θ base then (0 : ℝ) else N)) +
        ∑ base, P.mass r (T / r) θ base * Sf_term base := by
        have hA : ∑ base, P.mass r (T / r) θ base * ((t * N) / 2) =
            (∑ base, P.mass r (T / r) θ base) * ((t * N) / 2) := (Finset.sum_mul _ _ _).symm
        have hpull : ∀ g : (Fin (P.last r + 1) → Bool) → ℝ,
            ∑ x, P.mass r (T / r) θ x * ((t⁻¹ / 2) * g x) =
              (t⁻¹ / 2) * ∑ x, P.mass r (T / r) θ x * g x := fun g => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hA, hpull E_term, hpull Fl_term, hpull Cl_term, hpull Un_term]
    _ ≤ (t * N) / 2 + (t⁻¹ / 2) * (C_Q * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N) + t * N +
          ∑ base, P.mass r (T / r) θ base * Sf_term base := by
        have h0 : (∑ base, P.mass r (T / r) θ base) * ((t * N) / 2) ≤ (t * N) / 2 := by
          have := mul_le_mul_of_nonneg_right hmass_sum (by positivity : 0 ≤ (t * N) / 2)
          simpa only [one_mul] using this
        have h1 := mul_le_mul_of_nonneg_left hQ_exp (by positivity : 0 ≤ t⁻¹ / 2)
        exact add_le_add (add_le_add (add_le_add h0 h1) hSane_exp) le_rfl
    _ ≤ (t * N) / 2 + (C_Q / 2) * (t * N) + t * N +
          ∑ base, P.mass r (T / r) θ base * Sf_term base := by
        have h2 : (t⁻¹ / 2) * (C_Q * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N) ≤ (C_Q / 2) * (t * N) := by
          have hrew : (t⁻¹ / 2) * (C_Q * (R : ℝ) ^ (-(1 / 10 : ℝ)) * N) =
              (C_Q / 2) * ((t⁻¹ * (R : ℝ) ^ (-(1 / 10 : ℝ))) * N) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_t hN_nonneg)
            (by positivity)
        exact add_le_add (add_le_add (add_le_add le_rfl h2) le_rfl) le_rfl
    _ = ((3 / 2 + C_Q / 2) * (Fintype.card B : ℝ)) * t * (L : ℝ) ^ (k + 1) +
          ∑ base, P.mass r (T / r) θ base * Sf_term base := by
        congr 1
        simp only [N]
        ring

/-- **The mean pairing.** Up to a small multiple of the volume it is bounded by the sums of `f` over the
holes in the cells. -/
theorem mean_pairing (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B] [Nonempty B]
    (m₀ : ℕ) (c₀ w₀ : ℝ) (hc₀ : 0 < c₀) (hw₀ : 0 < w₀) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ (K : ℝ) (R₀ : ℕ), 1 ≤ K ∧ 2 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
      ∀ (P : TorusRound C L B m₀ c₀ w₀) (cells : Cells (k + 1) L R) (f : TorusSite (k + 1) L → ℝ),
      (∀ x, |f x| ≤ 1) → ∀ᶠ r : ℕ in atTop,
        ∑ base, P.mass r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
          |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base f i| ≤
        K * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) +
          ∑ base, P.mass r (T / r) ((R : ℝ) ^ (-(5 / 2 : ℝ))) base * ∑ c, |∑ i : P.Hole r base,
            if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
  obtain ⟨M, E, _, hE, hcell⟩ := cell_sum C B m₀ c₀ hc₀
  obtain ⟨T₀, hT₀, hcross⟩ := coarse_crossing hk C B m₀ c₀ w₀ hc₀.le hw₀ M E hE
  refine ⟨T₀, hT₀, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (le_trans hT₀ hT)
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  obtain ⟨J, hJ, c₁, hc₁, η, hη, τ₀, hτ₀, hcross_evL⟩ := hcross T hT
  obtain ⟨L₁, hcrossL⟩ := Filter.eventually_atTop.mp hcross_evL
  obtain ⟨K₁, D, R₁, hK₁, hD, hcellR⟩ := hcell T hT_pos J hJ
  obtain ⟨K₂, hK₂, hflag⟩ := flag_prob C B
  obtain ⟨K₃, hK₃, hsumle⟩ := Cells.sum_le (k + 1)
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hK₃0 : 0 ≤ K₃ := by linarith
  obtain ⟨C_un, hC_un, hstretch⟩ := stretched_exp_bound (k + 1) J (Nat.succ_pos k) hJ hc₁ hη
  obtain ⟨Rτ, hRτ2, hRτ⟩ := rpow_tau_le hτ₀
  let C_Q : ℝ := 2 * K₁ * K₃ +
    4 * (5 * K₁) ^ (k + 1) * K₂ * (D : ℝ) ^ (k + 1) * (T + 1) + 4 * K₁ + C_un
  let K : ℝ := max 1 ((3 / 2 + C_Q / 2) * (Fintype.card B : ℝ))
  let R₀ : ℕ := max (max R₁ L₁) (max Rτ (max (200 * J) 10000))
  have hR₀2 : 2 ≤ R₀ := by
    have h1 : 10000 ≤ max (200 * J) 10000 := le_max_right _ _
    have h2 : max (200 * J) 10000 ≤ max Rτ (max (200 * J) 10000) := le_max_right _ _
    have h3 : max Rτ (max (200 * J) 10000) ≤ R₀ := le_max_right _ _
    omega
  refine ⟨K, R₀, le_max_left _ _, hR₀2, ?_⟩
  intro R hR L _ hRL P cells f hf
  have hR_R₁ : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR_L₁ : L₁ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_Rτ : Rτ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR_n : max (200 * J) 10000 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hR2 : 2 ≤ R := le_trans hRτ2 hR_Rτ
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  let θ : ℝ := (R : ℝ) ^ (-(5 / 2 : ℝ))
  let τ : ℝ := (R : ℝ) ^ (-(1 / 8 : ℝ))
  let α : ℝ := τ / 2
  have hpow := rpow_powers_le k hR2
  have hθ0 : 0 < θ := hpow.1
  have hθhalf : θ ≤ 1 / 2 := hpow.2.1
  have hθ1 : θ < 1 := by linarith
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hR_pos _
  have hτ_le_τ₀ : τ ≤ τ₀ := (hRτ R hR_Rτ).1
  have hτ_half : τ ≤ 1 / 2 := (hRτ R hR_Rτ).2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hL_L₁ : L₁ ≤ L := le_trans hR_L₁ hRL
  have hθL : (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ :=
    Real.rpow_le_rpow_of_nonpos hR_pos (by exact_mod_cast hRL) (by norm_num)
  have hcross_evr := hcrossL L hL_L₁ P θ hθL hθ1.le τ hτ_pos hτ_le_τ₀
  obtain ⟨r₁, hcross_r⟩ := Filter.eventually_atTop.mp hcross_evr
  let r₀ : ℕ := max r₁ (max 1 (max ⌈2 * T / τ⌉₊ ⌈(P.q : ℝ) ^ 2 * T ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 40)⌉₊))
  refine Filter.eventually_atTop.mpr ⟨r₀, fun r hr => ?_⟩
  obtain ⟨hr_r₁, hr1, hδ_pos, hδ_le_τ, hδ2, hTr, hh2, h2hr, hhδ_le, hα_le_hδ, hq_le⟩ :=
    r_step_bounds (q := P.q) (r₁ := r₁) hT1 hτ_pos hτ_half hR1 hr
  let h : ℕ := ⌊τ * (r : ℝ) / T⌋₊
  have h100L : 100 * (J : ℝ) *
      ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * (J : ℝ)) + 1) ≤ (L : ℝ) :=
    le_trans (rpow_n_bound k J hJ hR_n) (by exact_mod_cast hRL)
  have hmain := mean_pairing_fixed_r hc₀.le P cells hT_pos hR2 hr1 hδ_pos hδ2 hK₁ hK₂0 hK₃0 hC_un
    hq_le f hf (hsumle L R cells hR1)
    (fun x => hflag L m₀ c₀ w₀ hc₀.le P r D h (T / r) θ τ hδ_pos hδ2 hθ0.le hθ1.le hD hδ_le_τ hhδ_le x)
    (fun x => hcross_r r hr_r₁ h hhδ_le x ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))
      (by positivity) h100L)
    (hstretch R hR1)
    (fun hp base hsane c huc => by
      have hside : ∀ j, cells.lo c j ≤ cells.hi c j ∧ cells.hi c j - cells.lo c j ≤ 4 * R :=
        fun j => ⟨(cells.side c j).1, by have := (cells.side c j).2.2; omega⟩
      have hu : ∀ i : P.Hole r base, |P.resolved r (T / r) θ base f i| ≤ 1 :=
        fun i => resolvent_bound' (P.step_stochastic base hr1 ⟨hθ0.le, hθ1⟩ hp)
          hθ0 hθ1.le (fun j => hf j.1.1) i
      exact hcellR R hR_R₁ L hRL w₀ P r h hr1 hTr hh2 h2hr θ ⟨hθ0.le, hθ1⟩ hp base hsane
        (cells.lo c) (cells.hi c) hside huc (P.resolved r (T / r) θ base f) hu α hα0 hα1 hα_le_hδ)
  have hK_ge : (3 / 2 + C_Q / 2) * (Fintype.card B : ℝ) ≤ K := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_pos_of_pos hR_pos (-(1 / 40 : ℝ))).le)
    (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (k + 1))
  exact le_trans hmain (add_le_add hmul le_rfl)

end HeisenbergDyson.Torus.TorusRound
