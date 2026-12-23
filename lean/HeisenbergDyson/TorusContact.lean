-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TorusLinks

/-!
# Fine sites and contacts

A site is fine if none of the three disturbances occurs near it. There is a hole near a fine site, a
contact of two lines without a flag near it lasts, and a line without a long chain of marks stays near.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Field
open private finRotate_pow from HeisenbergDyson.FieldIdentity

private lemma tick_zero_val {N : ℕ} (m : ℕ) :
    (HeisenbergDyson.tick (0 : Fin (N + 1)) m).val = m % (N + 1) := by
  change ((finRotate (N + 1) ^ m) (0 : Fin (N + 1))).val = m % (N + 1)
  rw [finRotate_pow, OAI.Heisenberg.Schedule.run_val]
  simp

end HeisenbergDyson.Field

namespace HeisenbergDyson.Torus.TorusRound

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ}
  {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)

/-- No disturbance within the distance `D` of `x`. -/
def Fine (base : Fin (P.last r + 1) → Bool) (M J D h : ℕ) (x : TorusSite (k + 1) L) : Prop :=
  ∀ y, dist (pos y) (pos x) ≤ D →
    ¬ P.Thin r base M y ∧ ¬ P.Chain r base J y ∧ ¬ P.Flag r base D h y

/-- Two holes are linked if their lines meet or the seam can carry the line of one to the other. -/
def Link [NeZero L] {δ θ : ℝ} (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (i j : P.Hole r base) : Prop :=
  (∃ l, P.Meet r hp base i.1 j.1 l) ∨ P.Carry r hp base i.1 j.1 ∨ P.Carry r hp base j.1 i.1

/-- The energy of `u` at the holes within the distance `D` of `x`. -/
def nearEnergy [NeZero L] (δ θ : ℝ) (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ)
    (x : TorusSite (k + 1) L) (D : ℕ) : ℝ :=
  ∑ i : P.Hole r base, if dist (pos i.1.1) (pos x) ≤ D then P.energyAt r δ θ base u i else 0

private lemma Q_pos : 0 < P.Q := by
  have := P.q_pos
  dsimp [TorusRound.Q]
  omega

private lemma last_succ_eq (hr : 1 ≤ r) : P.last r + 1 = r * P.Q := by
  dsimp [TorusRound.last]
  exact Nat.sub_add_cancel (Nat.mul_pos hr P.Q_pos)

private lemma bonds_le_last_succ (hr : 1 ≤ r) : P.bonds r ≤ P.last r + 1 := by
  rw [P.last_succ_eq r hr]
  have hqQ : P.q ≤ P.Q := by dsimp [TorusRound.Q]; omega
  calc P.bonds r = (r - 1) * P.Q + P.q := rfl
    _ ≤ (r - 1) * P.Q + P.Q := Nat.add_le_add_left hqQ _
    _ = (r - 1 + 1) * P.Q := by ring
    _ = r * P.Q := by rw [Nat.sub_add_cancel hr]

private lemma env_a_eq [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) {m : ℕ} (hm : m < P.last r + 1) :
    (P.env r hp base).a m = P.a (m % P.Q) := by
  change P.a ((HeisenbergDyson.tick (0 : Fin (P.last r + 1)) m).val % P.Q) = P.a (m % P.Q)
  rw [HeisenbergDyson.Field.tick_zero_val, Nat.mod_eq_of_lt hm]

private lemma env_b_eq [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) {m : ℕ} (hm : m < P.last r + 1) :
    (P.env r hp base).b m = P.b (m % P.Q) := by
  change P.b ((HeisenbergDyson.tick (0 : Fin (P.last r + 1)) m).val % P.Q) = P.b (m % P.Q)
  rw [HeisenbergDyson.Field.tick_zero_val, Nat.mod_eq_of_lt hm]

private lemma dist_of_at [NeZero L] {R : ℕ} (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    {t : Fin (P.last r + 1)} (ht : t.val % P.Q < P.q) {x y : TorusSite (k + 1) L}
    (hx : P.At r t x) (hy : P.At r t y) : dist (pos x) (pos y) ≤ (R : ℝ) := by
  obtain ⟨u, hu, hmove, _⟩ := P.weight (t.val % P.Q) ht
  have hab : dist (pos (P.mb r t).1) (pos (P.ma r t).1) ≤ (R : ℝ) := by
    have hle := dist_move_le (P.a (t.val % P.Q)).1 u 0
    rw [move_zero, ← hmove] at hle
    exact hle.trans (by simpa using hR u hu)
  have hba : dist (pos (P.ma r t).1) (pos (P.mb r t).1) ≤ (R : ℝ) := by
    rw [dist_comm]; exact hab
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact hba
  · exact hab
  · simp

private lemma track_const_of_eq [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (v : TSlots (k + 1) L B) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ s, a ≤ s → s < b → P.track r hp base v (s + 1) = P.track r hp base v s) :
    P.track r hp base v b = P.track r hp base v a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · rw [h b (by omega) (Nat.lt_succ_self b)]
      exact ih (by omega) fun s hs1 hs2 => h s hs1 (by omega)

/-- **There is a hole near a fine site.** -/
theorem exists_hole [NeZero L] (hL : 3 ≤ L) {base : Fin (P.last r + 1) → Bool} {M J D h : ℕ}
    (hM : 1 ≤ M) {x : TorusSite (k + 1) L} (hx : P.Fine r base M J D h x) :
    ∃ i : P.Hole r base, dist (pos i.1.1) (pos x) ≤ 1 := by
  have hnotThin : ¬ P.Thin r base M x := (hx x (by simp)).1
  let coord : (Fin (k + 1) → Fin 3) → (Fin (k + 1) → ℤ) := fun c j => ((c j).val : ℤ) - 1
  have hnorm : ∀ c, ‖coord c‖ ≤ 1 := by
    intro c
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hlt : (c j).val < 3 := (c j).isLt
    have hcases : coord c j = -1 ∨ coord c j = 0 ∨ coord c j = 1 := by
      dsimp [coord]; omega
    rcases hcases with h1 | h1 | h1 <;> simp [h1]
  have hL' : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let g : (Fin (k + 1) → Fin 3) → TorusSite (k + 1) L := fun c => move x (coord c)
  have hg_inj : Function.Injective g := by
    intro c c' he
    have hsub : ‖coord c - coord c'‖ ≤ ‖coord c‖ + ‖coord c'‖ := norm_sub_le _ _
    have hcc : coord c = coord c' := move_inj x (by linarith [hnorm c, hnorm c']) he
    funext j
    have hj : coord c j = coord c' j := congrFun hcc j
    dsimp [coord] at hj
    exact Fin.ext (by omega)
  let T : Finset (TorusSite (k + 1) L) := Finset.univ.image g
  have hT_card : T.card = 3 ^ (k + 1) := by
    rw [Finset.card_image_of_injective _ hg_inj]
    simp
  have h23 : ∀ n : ℕ, 2 * n ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
      rw [pow_succ]
      omega
  have hT_dist : ∀ w ∈ T, dist (pos w) (pos x) ≤ 1 := by
    intro w hw
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hw
    have hle := dist_move_le x (coord c) 0
    rw [move_zero] at hle
    exact hle.trans (by simpa using hnorm c)
  have hex : ∃ w ∈ T, Free (P.holes r base) w := by
    by_contra hnone
    push_neg at hnone
    have hcard : 2 * (k + 1) ≤ T.card := by
      rw [hT_card]
      exact h23 (k + 1)
    obtain ⟨A, hAT, hAcard⟩ := Finset.exists_subset_card_eq hcard
    have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact hnotThin ⟨A, hAcard, fun w hw =>
      ⟨(hT_dist w (hAT hw)).trans hM', hnone w (hAT hw)⟩⟩
  obtain ⟨w, hwT, b, hb⟩ := hex
  exact ⟨⟨(w, Sum.inl b), hb, ⟨b, rfl⟩⟩, hT_dist w hwT⟩

private lemma moved_left_mark [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hr1 : 1 ≤ r) (hs : P.Sane r δ θ base)
    (i j : P.Hole r base) {l : ℕ} (hl_bonds : l < P.bonds r)
    (hS : ∃ m < l, P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m ∨
      P.track r hp base j.1 (m + 1) ≠ P.track r hp base j.1 m) :
    ∃ (tL : Fin (P.last r + 1)) (u : TorusSite (k + 1) L),
      (u = (P.track r hp base i.1 l).1 ∨ u = (P.track r hp base j.1 l).1) ∧
      tL.val < l ∧ P.Mark r base tL ∧ P.At r tL u ∧
      ∀ s < l, (P.track r hp base i.1 (s + 1) ≠ P.track r hp base i.1 s ∨
        P.track r hp base j.1 (s + 1) ≠ P.track r hp base j.1 s) → s ≤ tL.val := by
  let SL := (Finset.range l).filter fun m =>
    P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m ∨
      P.track r hp base j.1 (m + 1) ≠ P.track r hp base j.1 m
  have hSL : SL.Nonempty := by
    obtain ⟨m, hm, hmv⟩ := hS
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, hmv⟩⟩
  let mL := SL.max' hSL
  have hmL_mem : mL ∈ SL := Finset.max'_mem SL hSL
  have hmL_lt : mL < l := Finset.mem_range.1 (Finset.mem_filter.1 hmL_mem).1
  have hmL_mv := (Finset.mem_filter.1 hmL_mem).2
  have hle_all : ∀ s < l, (P.track r hp base i.1 (s + 1) ≠ P.track r hp base i.1 s ∨
      P.track r hp base j.1 (s + 1) ≠ P.track r hp base j.1 s) → s ≤ mL := fun s hs_lt hmv =>
    Finset.le_max' SL s (Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_lt, hmv⟩)
  have hi_eq : P.track r hp base i.1 l = P.track r hp base i.1 (mL + 1) :=
    P.track_const_of_eq r hp i.1 (by omega) fun s hs1 hs2 => by
      by_contra hne
      have := hle_all s hs2 (Or.inl hne)
      omega
  have hj_eq : P.track r hp base j.1 l = P.track r hp base j.1 (mL + 1) :=
    P.track_const_of_eq r hp j.1 (by omega) fun s hs1 hs2 => by
      by_contra hne
      have := hle_all s hs2 (Or.inr hne)
      omega
  rcases hmL_mv with hi_ne | hj_ne
  · obtain ⟨tL, htL_val, htL_mark, _, htL_at⟩ :=
      (P.track_move hp base hr1 hs i (lt_trans hmL_lt hl_bonds)).2.2 hi_ne
    exact ⟨tL, (P.track r hp base i.1 l).1, Or.inl rfl, by omega, htL_mark,
      by rwa [← hi_eq] at htL_at, fun s hs_lt hmv => by rw [htL_val]; exact hle_all s hs_lt hmv⟩
  · obtain ⟨tL, htL_val, htL_mark, _, htL_at⟩ :=
      (P.track_move hp base hr1 hs j (lt_trans hmL_lt hl_bonds)).2.2 hj_ne
    exact ⟨tL, (P.track r hp base j.1 l).1, Or.inr rfl, by omega, htL_mark,
      by rwa [← hj_eq] at htL_at, fun s hs_lt hmv => by rw [htL_val]; exact hle_all s hs_lt hmv⟩

private lemma moved_right_mark [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hr1 : 1 ≤ r) (hs : P.Sane r δ θ base)
    (i j : P.Hole r base) {l : ℕ}
    (hS : ∃ m, l ≤ m ∧ m < P.bonds r ∧
      (P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m ∨
        P.track r hp base j.1 (m + 1) ≠ P.track r hp base j.1 m)) :
    ∃ (tR : Fin (P.last r + 1)) (u' : TorusSite (k + 1) L),
      (u' = (P.track r hp base i.1 l).1 ∨ u' = (P.track r hp base j.1 l).1) ∧
      l ≤ tR.val ∧ tR.val < P.bonds r ∧ P.Mark r base tR ∧ P.At r tR u' ∧
      ∀ s, l ≤ s → s < P.bonds r →
        (P.track r hp base i.1 (s + 1) ≠ P.track r hp base i.1 s ∨
          P.track r hp base j.1 (s + 1) ≠ P.track r hp base j.1 s) → tR.val ≤ s := by
  let SR := (Finset.Ico l (P.bonds r)).filter fun m =>
    P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m ∨
      P.track r hp base j.1 (m + 1) ≠ P.track r hp base j.1 m
  have hSR : SR.Nonempty := by
    obtain ⟨m, hm1, hm2, hmv⟩ := hS
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hm1, hm2⟩, hmv⟩⟩
  let mR := SR.min' hSR
  have hmR_mem : mR ∈ SR := Finset.min'_mem SR hSR
  have hmR_ge : l ≤ mR := (Finset.mem_Ico.1 (Finset.mem_filter.1 hmR_mem).1).1
  have hmR_lt : mR < P.bonds r := (Finset.mem_Ico.1 (Finset.mem_filter.1 hmR_mem).1).2
  have hmR_mv := (Finset.mem_filter.1 hmR_mem).2
  have hge_all : ∀ s, l ≤ s → s < P.bonds r →
      (P.track r hp base i.1 (s + 1) ≠ P.track r hp base i.1 s ∨
        P.track r hp base j.1 (s + 1) ≠ P.track r hp base j.1 s) → mR ≤ s := fun s hs1 hs2 hmv =>
    Finset.min'_le SR s (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hs1, hs2⟩, hmv⟩)
  have hi_eq : P.track r hp base i.1 mR = P.track r hp base i.1 l :=
    P.track_const_of_eq r hp i.1 hmR_ge fun s hs1 hs2 => by
      by_contra hne
      have := hge_all s hs1 (lt_trans hs2 hmR_lt) (Or.inl hne)
      omega
  have hj_eq : P.track r hp base j.1 mR = P.track r hp base j.1 l :=
    P.track_const_of_eq r hp j.1 hmR_ge fun s hs1 hs2 => by
      by_contra hne
      have := hge_all s hs1 (lt_trans hs2 hmR_lt) (Or.inr hne)
      omega
  rcases hmR_mv with hi_ne | hj_ne
  · obtain ⟨tR, htR_val, htR_mark, htR_at, _⟩ :=
      (P.track_move hp base hr1 hs i hmR_lt).2.2 hi_ne
    exact ⟨tR, (P.track r hp base i.1 l).1, Or.inl rfl, by omega, by omega, htR_mark,
      by rwa [hi_eq] at htR_at, fun s hs1 hs2 hmv => by rw [htR_val]; exact hge_all s hs1 hs2 hmv⟩
  · obtain ⟨tR, htR_val, htR_mark, htR_at, _⟩ :=
      (P.track_move hp base hr1 hs j hmR_lt).2.2 hj_ne
    exact ⟨tR, (P.track r hp base j.1 l).1, Or.inr rfl, by omega, by omega, htR_mark,
      by rwa [hj_eq] at htR_at, fun s hs1 hs2 hmv => by rw [htR_val]; exact hge_all s hs1 hs2 hmv⟩

private lemma meet_round_interval [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hs : P.Sane r δ θ base) {D h : ℕ}
    (hr : 2 * h ≤ r) (hh : 1 ≤ h) (i j : P.Hole r base) {l : ℕ}
    (hl_bonds : l < P.bonds r) (hl_mod : l % P.Q < P.q)
    (hdist_pair : ∀ u u',
      (u = (P.track r hp base i.1 l).1 ∨ u = (P.track r hp base j.1 l).1) →
      (u' = (P.track r hp base i.1 l).1 ∨ u' = (P.track r hp base j.1 l).1) →
      dist (pos u') (pos u) ≤ (D : ℝ))
    (hi : ¬ P.Flag r base D h (P.track r hp base i.1 l).1)
    (hj : ¬ P.Flag r base D h (P.track r hp base j.1 l).1) :
    ∃ lo hi_r : ℕ, hi_r ≤ r ∧ lo + (h - 1) ≤ hi_r ∧
      (∀ ρ, lo ≤ ρ → ρ < hi_r → ∀ s, ρ * P.Q + l % P.Q ≤ s → s < l →
        P.track r hp base i.1 (s + 1) = P.track r hp base i.1 s ∧
          P.track r hp base j.1 (s + 1) = P.track r hp base j.1 s) ∧
      (∀ ρ, lo ≤ ρ → ρ < hi_r → ∀ s, l ≤ s → s < ρ * P.Q + l % P.Q →
        P.track r hp base i.1 (s + 1) = P.track r hp base i.1 s ∧
          P.track r hp base j.1 (s + 1) = P.track r hp base j.1 s) := by
  have hr1 : 1 ≤ r := by omega
  have hQ_pos : 0 < P.Q := P.Q_pos
  have hqQ : P.q ≤ P.Q := by dsimp [TorusRound.Q]; omega
  have hlast : P.last r + 1 = r * P.Q := P.last_succ_eq r hr1
  have hbonds_le : P.bonds r ≤ P.last r + 1 := P.bonds_le_last_succ r hr1
  have hm_div_lt : ∀ m < r * P.Q, m / P.Q < r := by
    intro m hm
    by_contra hge
    have h1 : r * P.Q ≤ (m / P.Q) * P.Q := Nat.mul_le_mul_right P.Q (by omega)
    have h2 : (m / P.Q) * P.Q ≤ m := Nat.div_mul_le_self m P.Q
    omega
  have hdiv_eq : ∀ ρ, (ρ * P.Q + l % P.Q) / P.Q = ρ := fun ρ => by
    rw [Nat.mul_comm ρ P.Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hlt_bonds : ∀ ρ < r, ρ * P.Q + l % P.Q < P.bonds r := fun ρ hρ => by
    have h1 : ρ * P.Q ≤ (r - 1) * P.Q := Nat.mul_le_mul_right P.Q (by omega)
    dsimp [TorusRound.bonds]; omega
  have hnoflag : ∀ u, (u = (P.track r hp base i.1 l).1 ∨ u = (P.track r hp base j.1 l).1) →
      ¬ P.Flag r base D h u := fun u hu => by
    rcases hu with rfl | rfl
    · exact hi
    · exact hj
  let Moved : ℕ → Prop := fun m =>
    P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m ∨
      P.track r hp base j.1 (m + 1) ≠ P.track r hp base j.1 m
  have hEq : ∀ {s}, ¬ Moved s →
      P.track r hp base i.1 (s + 1) = P.track r hp base i.1 s ∧
        P.track r hp base j.1 (s + 1) = P.track r hp base j.1 s := fun h =>
    ⟨by by_contra hne; exact h (Or.inl hne), by by_contra hne; exact h (Or.inr hne)⟩
  by_cases hSL : ∃ m < l, Moved m <;> by_cases hSR : ∃ m, l ≤ m ∧ m < P.bonds r ∧ Moved m
  · obtain ⟨tL, u, hu, htL_lt, htL_mark, htL_at, hle_all⟩ :=
      P.moved_left_mark r hp hr1 hs i j hl_bonds hSL
    obtain ⟨tR, u', hu', htR_ge, htR_lt, htR_mark, htR_at, hge_all⟩ :=
      P.moved_right_mark r hp hr1 hs i j hSR
    have hhi_lt : P.round r tR < r :=
      hm_div_lt tR.val (by rw [← hlast]; exact lt_of_lt_of_le htR_lt hbonds_le)
    have hne_tt : tR ≠ tL := by
      intro heq; have := congrArg Fin.val heq; omega
    have hround_le : P.round r tL ≤ P.round r tR := Nat.div_le_div_right (by omega)
    have hgap : P.round r tL + h ≤ P.round r tR := by
      by_contra hlt
      exact hnoflag u hu ⟨tL, htL_mark, htL_at, Or.inr (Or.inr ⟨tR, hne_tt, htR_mark,
        ⟨u', hdist_pair u u' hu hu', htR_at⟩, by omega, by omega⟩)⟩
    refine ⟨P.round r tL + 1, P.round r tR, by omega, by omega, ?_, ?_⟩
    · intro ρ hlo hhi s hs1 hs2
      refine hEq fun hmv => ?_
      have h1 : ρ ≤ s / P.Q := by rw [← hdiv_eq ρ]; exact Nat.div_le_div_right hs1
      have h2 : s / P.Q ≤ P.round r tL := Nat.div_le_div_right (hle_all s hs2 hmv)
      omega
    · intro ρ hlo hhi s hs1 hs2
      refine hEq fun hmv => ?_
      have hs_bonds : s < P.bonds r := lt_trans hs2 (hlt_bonds ρ (by omega))
      have h1 : P.round r tR ≤ s / P.Q := Nat.div_le_div_right (hge_all s hs1 hs_bonds hmv)
      have h2 : s / P.Q ≤ ρ := by rw [← hdiv_eq ρ]; exact Nat.div_le_div_right (by omega)
      omega
  · obtain ⟨tL, u, hu, htL_lt, htL_mark, htL_at, hle_all⟩ :=
      P.moved_left_mark r hp hr1 hs i j hl_bonds hSL
    have hgap : P.round r tL + h < r := by
      by_contra hge
      exact hnoflag u hu ⟨tL, htL_mark, htL_at, Or.inr (Or.inl (by omega))⟩
    refine ⟨P.round r tL + 1, r, le_rfl, by omega, ?_, ?_⟩
    · intro ρ hlo hhi s hs1 hs2
      refine hEq fun hmv => ?_
      have h1 : ρ ≤ s / P.Q := by rw [← hdiv_eq ρ]; exact Nat.div_le_div_right hs1
      have h2 : s / P.Q ≤ P.round r tL := Nat.div_le_div_right (hle_all s hs2 hmv)
      omega
    · intro ρ _ hhi s hs1 hs2
      refine hEq fun hmv => hSR ⟨s, hs1, lt_trans hs2 (hlt_bonds ρ hhi), hmv⟩
  · obtain ⟨tR, u', hu', htR_ge, htR_lt, htR_mark, htR_at, hge_all⟩ :=
      P.moved_right_mark r hp hr1 hs i j hSR
    have hhi_lt : P.round r tR < r :=
      hm_div_lt tR.val (by rw [← hlast]; exact lt_of_lt_of_le htR_lt hbonds_le)
    have hgap : h ≤ P.round r tR := by
      by_contra hlt
      exact hnoflag u' hu' ⟨tR, htR_mark, htR_at, Or.inl (by omega)⟩
    refine ⟨0, P.round r tR, by omega, by omega, ?_, ?_⟩
    · intro ρ _ _ s _ hs2
      refine hEq fun hmv => hSL ⟨s, hs2, hmv⟩
    · intro ρ _ hhi s hs1 hs2
      refine hEq fun hmv => ?_
      have hs_bonds : s < P.bonds r := lt_trans hs2 (hlt_bonds ρ (by omega))
      have h1 : P.round r tR ≤ s / P.Q := Nat.div_le_div_right (hge_all s hs1 hs_bonds hmv)
      have h2 : s / P.Q ≤ ρ := by rw [← hdiv_eq ρ]; exact Nat.div_le_div_right (by omega)
      omega
  · refine ⟨0, r, le_rfl, by omega, ?_, ?_⟩
    · intro ρ _ _ s _ hs2
      refine hEq fun hmv => hSL ⟨s, hs2, hmv⟩
    · intro ρ _ hhi s hs1 hs2
      refine hEq fun hmv => hSR ⟨s, hs1, lt_trans hs2 (hlt_bonds ρ hhi), hmv⟩

/-- **A contact lasts.** If two lines meet at two sites without a flag, then they meet in at least `h - 1`
rounds. -/
theorem meet_lasts [NeZero L] {δ θ : ℝ} (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hs : P.Sane r δ θ base) {D h : ℕ} (hr : 2 * h ≤ r)
    (hh : 1 ≤ h) (hD : ∀ u ∈ C.support, ‖u‖ ≤ (D : ℝ)) (hδ : 0 ≤ δ) (i j : P.Hole r base) {l : ℕ}
    (hl : P.Meet r hp base i.1 j.1 l)
    (hi : ¬ P.Flag r base D h (P.track r hp base i.1 l).1)
    (hj : ¬ P.Flag r base D h (P.track r hp base j.1 l).1) :
    ∃ (A : Finset (Fin (P.last r + 1))) (v : Fin (k + 1) → ℤ), v ∈ C.support ∧
      (∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val) ∧
      ((h : ℝ) - 1) * (δ * (C.J v / C.wSite) / 2) ≤ ∑ t ∈ A, P.rate r δ θ t := by
  have hr1 : 1 ≤ r := by omega
  have hQ_pos : 0 < P.Q := P.Q_pos
  have hqQ : P.q ≤ P.Q := by dsimp [TorusRound.Q]; omega
  have hbonds_le : P.bonds r ≤ P.last r + 1 := P.bonds_le_last_succ r hr1
  rcases hl with ⟨hl_bonds, hl_mod, hl_ab, hiH0, hjH0⟩
  let j₀ : ℕ := l % P.Q
  have hj₀ : j₀ < P.q := hl_mod
  have hdist_pair : ∀ u u',
      (u = (P.track r hp base i.1 l).1 ∨ u = (P.track r hp base j.1 l).1) →
      (u' = (P.track r hp base i.1 l).1 ∨ u' = (P.track r hp base j.1 l).1) →
      dist (pos u') (pos u) ≤ (D : ℝ) := by
    have hl_last : l < P.last r + 1 := lt_of_lt_of_le hl_bonds hbonds_le
    let tl : Fin (P.last r + 1) := ⟨l, hl_last⟩
    have ha_l : (P.env r hp base).a l = P.ma r tl := P.env_a_eq r hp base hl_last
    have hb_l : (P.env r hp base).b l = P.mb r tl := P.env_b_eq r hp base hl_last
    have htl_w : P.At r tl (P.track r hp base i.1 l).1 := by
      rcases hl_ab with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact Or.inl (by rw [← ha_l, ha]; rfl)
      · exact Or.inr (by rw [← hb_l, hb]; rfl)
    have htl_w' : P.At r tl (P.track r hp base j.1 l).1 := by
      rcases hl_ab with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact Or.inr (by rw [← hb_l, hb]; rfl)
      · exact Or.inl (by rw [← ha_l, ha]; rfl)
    intro u u' hu hu'
    have htu : P.At r tl u := by rcases hu with rfl | rfl; exact htl_w; exact htl_w'
    have htu' : P.At r tl u' := by rcases hu' with rfl | rfl; exact htl_w; exact htl_w'
    exact P.dist_of_at r hD hj₀ htu' htu
  obtain ⟨lo, hi_r, hhi_le, hlen, hno_left, hno_right⟩ :=
    P.meet_round_interval r hp hs hr hh i j hl_bonds hl_mod hdist_pair hi hj
  obtain ⟨v, hv_supp, _, hw_eq⟩ := P.weight j₀ hj₀
  have hw_nonneg : 0 ≤ P.w j₀ := P.pattern.nonneg j₀ hj₀
  let f : ℕ → Fin (P.last r + 1) :=
    fun ρ => ⟨(ρ * P.Q + j₀) % (P.last r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let A : Finset (Fin (P.last r + 1)) := (Finset.Ico lo hi_r).image f
  have hf_bonds : ∀ ρ ∈ Finset.Ico lo hi_r, ρ * P.Q + j₀ < P.bonds r := by
    intro ρ hρ
    have hρ_lt : ρ < r := lt_of_lt_of_le (Finset.mem_Ico.1 hρ).2 hhi_le
    have h1 : ρ * P.Q ≤ (r - 1) * P.Q := Nat.mul_le_mul_right P.Q (by omega)
    dsimp [TorusRound.bonds]; omega
  have hf_val : ∀ ρ ∈ Finset.Ico lo hi_r, (f ρ).val = ρ * P.Q + j₀ := fun ρ hρ =>
    Nat.mod_eq_of_lt (lt_of_lt_of_le (hf_bonds ρ hρ) hbonds_le)
  have hf_mod : ∀ ρ ∈ Finset.Ico lo hi_r, (f ρ).val % P.Q = j₀ := fun ρ hρ => by
    rw [hf_val ρ hρ, Nat.mul_comm ρ P.Q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hA_card : A.card = hi_r - lo := by
    have hinj : Set.InjOn f (Finset.Ico lo hi_r : Set ℕ) := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ he
      have h1 : (f ρ₁).val = (f ρ₂).val := congrArg Fin.val he
      rw [hf_val ρ₁ (Finset.mem_coe.1 hρ₁), hf_val ρ₂ (Finset.mem_coe.1 hρ₂)] at h1
      exact Nat.eq_of_mul_eq_mul_right hQ_pos (by omega)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have hA_meet : ∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val := by
    intro t ht
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 ht
    have hρ_lo : lo ≤ ρ := (Finset.mem_Ico.1 hρ).1
    have hρ_hi : ρ < hi_r := (Finset.mem_Ico.1 hρ).2
    have hval := hf_val ρ hρ
    have hmod := hf_mod ρ hρ
    have hlt_b : (f ρ).val < P.bonds r := by rw [hval]; exact hf_bonds ρ hρ
    have htrack_i : (P.env r hp base).line i.1 (f ρ).val = (P.env r hp base).line i.1 l := by
      rcases le_total (f ρ).val l with hle | hle
      · exact (P.track_const_of_eq r hp i.1 hle fun s hs1 hs2 =>
          (hno_left ρ hρ_lo hρ_hi s (by omega) hs2).1).symm
      · exact P.track_const_of_eq r hp i.1 hle fun s hs1 hs2 =>
          (hno_right ρ hρ_lo hρ_hi s hs1 (by omega)).1
    have htrack_j : (P.env r hp base).line j.1 (f ρ).val = (P.env r hp base).line j.1 l := by
      rcases le_total (f ρ).val l with hle | hle
      · exact (P.track_const_of_eq r hp j.1 hle fun s hs1 hs2 =>
          (hno_left ρ hρ_lo hρ_hi s (by omega) hs2).2).symm
      · exact P.track_const_of_eq r hp j.1 hle fun s hs1 hs2 =>
          (hno_right ρ hρ_lo hρ_hi s hs1 (by omega)).2
    have ha_eq : (P.env r hp base).a (f ρ).val = (P.env r hp base).a l := by
      rw [P.env_a_eq r hp base (lt_of_lt_of_le hlt_b hbonds_le),
        P.env_a_eq r hp base (lt_of_lt_of_le hl_bonds hbonds_le), hmod]
    have hb_eq : (P.env r hp base).b (f ρ).val = (P.env r hp base).b l := by
      rw [P.env_b_eq r hp base (lt_of_lt_of_le hlt_b hbonds_le),
        P.env_b_eq r hp base (lt_of_lt_of_le hl_bonds hbonds_le), hmod]
    refine ⟨hlt_b, by rw [hmod]; exact hj₀, ?_, hiH0, hjH0⟩
    rw [ha_eq, hb_eq, htrack_i, htrack_j]
    exact hl_ab
  have hA_rate : ∀ t ∈ A, P.rate r δ θ t = δ * (C.J v / C.wSite) / 2 := by
    intro t ht
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 ht
    have hmod := hf_mod ρ hρ
    rw [TorusRound.rate, hmod, if_pos hj₀, hw_eq]
  refine ⟨A, v, hv_supp, hA_meet, ?_⟩
  have hsum : ∑ t ∈ A, P.rate r δ θ t = (A.card : ℝ) * (δ * (C.J v / C.wSite) / 2) := by
    rw [Finset.sum_congr rfl hA_rate, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard_le : ((h : ℝ) - 1) ≤ (A.card : ℝ) := by
    have hnat : h - 1 ≤ A.card := by rw [hA_card]; omega
    have hcast : ((h - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.2 hnat
    rwa [Nat.cast_sub hh, Nat.cast_one] at hcast
  have hterm_nn : 0 ≤ δ * (C.J v / C.wSite) / 2 := by
    rw [← hw_eq]
    exact div_nonneg (mul_nonneg hδ hw_nonneg) (by norm_num)
  exact mul_le_mul_of_nonneg_right hcard_le hterm_nn

private def FwdChain (base : Fin (P.last r + 1) → Bool) (J m : ℕ) (x : TorusSite (k + 1) L) :
    Prop :=
  ∃ t : Fin J → Fin (P.last r + 1), StrictMono t ∧ (∀ a, m ≤ (t a).val) ∧
    (∀ a, P.Mark r base (t a)) ∧
    (∀ h : 0 < J, P.At r (t ⟨0, h⟩) x) ∧
    ∀ (a : ℕ) (h : a + 1 < J), ∃ w, P.At r (t ⟨a, by omega⟩) w ∧ P.At r (t ⟨a + 1, h⟩) w

private def BwdChain (base : Fin (P.last r + 1) → Bool) (J m : ℕ) (x : TorusSite (k + 1) L) :
    Prop :=
  ∃ t : Fin J → Fin (P.last r + 1), StrictAnti t ∧ (∀ a, (t a).val < m) ∧
    (∀ a, P.Mark r base (t a)) ∧
    (∀ h : 0 < J, P.At r (t ⟨0, h⟩) x) ∧
    ∀ (a : ℕ) (h : a + 1 < J), ∃ w, P.At r (t ⟨a, by omega⟩) w ∧ P.At r (t ⟨a + 1, h⟩) w

private lemma fwdChain_of_dist [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hr : 1 ≤ r) (hs : P.Sane r δ θ base) {R : ℕ}
    (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ)) (i : P.Hole r base) :
    ∀ (J : ℕ) {l l' : ℕ}, l ≤ l' → l' ≤ P.bonds r →
      (R : ℝ) * (J : ℝ) <
        dist (pos (P.track r hp base i.1 l').1) (pos (P.track r hp base i.1 l).1) →
      P.FwdChain r base J l (P.track r hp base i.1 l).1 := by
  intro J
  induction J with
  | zero =>
    intro l l' _ _ _
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun h => by omega, fun a h => by omega⟩
  | succ J ih =>
    intro l l' hle hl' hdist
    let S : Finset ℕ := (Finset.Ico l l').filter fun m =>
      P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m
    have hS_ne : S.Nonempty := by
      by_contra hne
      have hconst : P.track r hp base i.1 l' = P.track r hp base i.1 l := by
        refine P.track_const_of_eq r hp i.1 hle fun s hs1 hs2 => ?_
        by_contra hne'
        exact hne ⟨s, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hs1, hs2⟩, hne'⟩⟩
      rw [hconst, dist_self] at hdist
      have hnn : (0 : ℝ) ≤ (R : ℝ) * ((J + 1 : ℕ) : ℝ) := by positivity
      linarith
    let m := S.min' hS_ne
    have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
    have hlm : l ≤ m := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm_mem).1).1
    have hml' : m < l' := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm_mem).1).2
    have hm_ne : P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m :=
      (Finset.mem_filter.1 hm_mem).2
    have hm_eq : P.track r hp base i.1 m = P.track r hp base i.1 l := by
      refine P.track_const_of_eq r hp i.1 hlm fun s hs1 hs2 => ?_
      by_contra hne'
      have hs_mem : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hs1, by omega⟩, hne'⟩
      have hle_ms : m ≤ s := Finset.min'_le S s hs_mem
      omega
    obtain ⟨t₀, ht₀_val, ht₀_mark, ht₀_at_m, ht₀_at_next⟩ :=
      (P.track_move hp base hr hs i (lt_of_lt_of_le hml' hl')).2.2 hm_ne
    have ht₀_at_l : P.At r t₀ (P.track r hp base i.1 l).1 := by
      rwa [hm_eq] at ht₀_at_m
    have hstep : dist (pos (P.track r hp base i.1 (m + 1)).1)
        (pos (P.track r hp base i.1 l).1) ≤ (R : ℝ) :=
      P.dist_of_at r hR ht₀_mark.1 ht₀_at_next ht₀_at_l
    have htri := dist_triangle (pos (P.track r hp base i.1 l').1)
      (pos (P.track r hp base i.1 (m + 1)).1) (pos (P.track r hp base i.1 l).1)
    have hdist' : (R : ℝ) * (J : ℝ) <
        dist (pos (P.track r hp base i.1 l').1) (pos (P.track r hp base i.1 (m + 1)).1) := by
      push_cast at hdist
      linarith
    obtain ⟨t, ht_mono, ht_ge, ht_mark, ht_at0, ht_adj⟩ := ih (by omega) hl' hdist'
    let ts : Fin (J + 1) → Fin (P.last r + 1) := Fin.cons t₀ t
    have hts_zero : ts 0 = t₀ := by simp only [ts, Fin.cons_zero]
    have hts_succ : ∀ a : Fin J, ts a.succ = t a := fun a => by simp only [ts, Fin.cons_succ]
    have hts0 : ∀ (h : 0 < J + 1), ts ⟨0, h⟩ = t₀ := fun h => by
      have heq : (⟨0, h⟩ : Fin (J + 1)) = 0 := Fin.ext (by simp)
      rw [heq, hts_zero]
    have htss : ∀ (a : ℕ) (h : a + 1 < J + 1),
        ts ⟨a + 1, h⟩ = t ⟨a, Nat.lt_of_succ_lt_succ h⟩ := fun a h => by
      have heq : (⟨a + 1, h⟩ : Fin (J + 1)) = (⟨a, Nat.lt_of_succ_lt_succ h⟩ : Fin J).succ :=
        Fin.ext (by simp)
      rw [heq, hts_succ]
    refine ⟨ts, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact (lt_irrefl _ hab).elim
        | succ b' =>
          rw [hts_zero, hts_succ b']
          exact Fin.lt_def.2 (by have := ht_ge b'; omega)
      | succ a' =>
        induction b using Fin.cases with
        | zero =>
          rw [Fin.lt_def] at hab
          simp at hab
        | succ b' =>
          rw [hts_succ a', hts_succ b']
          rw [Fin.lt_def] at hab
          exact ht_mono (Fin.lt_def.2 (by simp at hab; omega))
    · intro a
      induction a using Fin.cases with
      | zero => rw [hts_zero]; omega
      | succ a' =>
        rw [hts_succ a']
        have := ht_ge a'
        omega
    · intro a
      induction a using Fin.cases with
      | zero => rw [hts_zero]; exact ht₀_mark
      | succ a' => rw [hts_succ a']; exact ht_mark a'
    · intro h
      rw [hts0 h]
      exact ht₀_at_l
    · intro a h
      cases a with
      | zero =>
        refine ⟨(P.track r hp base i.1 (m + 1)).1, ?_, ?_⟩
        · rw [hts0]
          exact ht₀_at_next
        · rw [htss 0 h]
          exact ht_at0 (Nat.lt_of_succ_lt_succ h)
      | succ a' =>
        rcases ht_adj a' (Nat.lt_of_succ_lt_succ h) with ⟨w, hw1, hw2⟩
        refine ⟨w, ?_, ?_⟩
        · rw [htss a']
          exact hw1
        · rw [htss (a' + 1) h]
          exact hw2

private lemma bwdChain_of_dist [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hr : 1 ≤ r) (hs : P.Sane r δ θ base) {R : ℕ}
    (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ)) (i : P.Hole r base) :
    ∀ (J : ℕ) {l' l : ℕ}, l' ≤ l → l ≤ P.bonds r →
      (R : ℝ) * (J : ℝ) <
        dist (pos (P.track r hp base i.1 l').1) (pos (P.track r hp base i.1 l).1) →
      P.BwdChain r base J l (P.track r hp base i.1 l).1 := by
  intro J
  induction J with
  | zero =>
    intro l' l _ _ _
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun h => by omega, fun a h => by omega⟩
  | succ J ih =>
    intro l' l hle hl hdist
    let S : Finset ℕ := (Finset.Ico l' l).filter fun m =>
      P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m
    have hS_ne : S.Nonempty := by
      by_contra hne
      have hconst : P.track r hp base i.1 l = P.track r hp base i.1 l' := by
        refine P.track_const_of_eq r hp i.1 hle fun s hs1 hs2 => ?_
        by_contra hne'
        exact hne ⟨s, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hs1, hs2⟩, hne'⟩⟩
      rw [hconst, dist_self] at hdist
      have hnn : (0 : ℝ) ≤ (R : ℝ) * ((J + 1 : ℕ) : ℝ) := by positivity
      linarith
    let m := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    have hl'm : l' ≤ m := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm_mem).1).1
    have hml : m < l := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm_mem).1).2
    have hm_ne : P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m :=
      (Finset.mem_filter.1 hm_mem).2
    have hm_eq : P.track r hp base i.1 l = P.track r hp base i.1 (m + 1) := by
      refine P.track_const_of_eq r hp i.1 (by omega) fun s hs1 hs2 => ?_
      by_contra hne'
      have hs_mem : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hs2⟩, hne'⟩
      have hle_sm : s ≤ m := Finset.le_max' S s hs_mem
      omega
    obtain ⟨t₀, ht₀_val, ht₀_mark, ht₀_at_m, ht₀_at_next⟩ :=
      (P.track_move hp base hr hs i (lt_of_lt_of_le hml hl)).2.2 hm_ne
    have ht₀_at_l : P.At r t₀ (P.track r hp base i.1 l).1 := by
      rwa [← hm_eq] at ht₀_at_next
    have hstep : dist (pos (P.track r hp base i.1 m).1)
        (pos (P.track r hp base i.1 l).1) ≤ (R : ℝ) :=
      P.dist_of_at r hR ht₀_mark.1 ht₀_at_m ht₀_at_l
    have htri := dist_triangle (pos (P.track r hp base i.1 l').1)
      (pos (P.track r hp base i.1 m).1) (pos (P.track r hp base i.1 l).1)
    have hdist' : (R : ℝ) * (J : ℝ) <
        dist (pos (P.track r hp base i.1 l').1) (pos (P.track r hp base i.1 m).1) := by
      push_cast at hdist
      linarith
    obtain ⟨t, ht_anti, ht_lt, ht_mark, ht_at0, ht_adj⟩ := ih hl'm (by omega) hdist'
    let ts : Fin (J + 1) → Fin (P.last r + 1) := Fin.cons t₀ t
    have hts_zero : ts 0 = t₀ := by simp only [ts, Fin.cons_zero]
    have hts_succ : ∀ a : Fin J, ts a.succ = t a := fun a => by simp only [ts, Fin.cons_succ]
    have hts0 : ∀ (h : 0 < J + 1), ts ⟨0, h⟩ = t₀ := fun h => by
      have heq : (⟨0, h⟩ : Fin (J + 1)) = 0 := Fin.ext (by simp)
      rw [heq, hts_zero]
    have htss : ∀ (a : ℕ) (h : a + 1 < J + 1),
        ts ⟨a + 1, h⟩ = t ⟨a, Nat.lt_of_succ_lt_succ h⟩ := fun a h => by
      have heq : (⟨a + 1, h⟩ : Fin (J + 1)) = (⟨a, Nat.lt_of_succ_lt_succ h⟩ : Fin J).succ :=
        Fin.ext (by simp)
      rw [heq, hts_succ]
    refine ⟨ts, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact (lt_irrefl _ hab).elim
        | succ b' =>
          rw [hts_succ b', hts_zero]
          exact Fin.lt_def.2 (by have := ht_lt b'; omega)
      | succ a' =>
        induction b using Fin.cases with
        | zero =>
          rw [Fin.lt_def] at hab
          simp at hab
        | succ b' =>
          rw [hts_succ b', hts_succ a']
          rw [Fin.lt_def] at hab
          exact ht_anti (Fin.lt_def.2 (by simp at hab; omega))
    · intro a
      induction a using Fin.cases with
      | zero => rw [hts_zero]; omega
      | succ a' =>
        rw [hts_succ a']
        have := ht_lt a'
        omega
    · intro a
      induction a using Fin.cases with
      | zero => rw [hts_zero]; exact ht₀_mark
      | succ a' => rw [hts_succ a']; exact ht_mark a'
    · intro h
      rw [hts0 h]
      exact ht₀_at_l
    · intro a h
      cases a with
      | zero =>
        refine ⟨(P.track r hp base i.1 m).1, ?_, ?_⟩
        · rw [hts0]
          exact ht₀_at_m
        · rw [htss 0 h]
          exact ht_at0 (Nat.lt_of_succ_lt_succ h)
      | succ a' =>
        rcases ht_adj a' (Nat.lt_of_succ_lt_succ h) with ⟨w, hw1, hw2⟩
        refine ⟨w, ?_, ?_⟩
        · rw [htss a']
          exact hw1
        · rw [htss (a' + 1) h]
          exact hw2

/-- **A line without a long chain of marks stays near.** -/
theorem track_near [NeZero L] {δ θ : ℝ} (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool} (hr : 1 ≤ r) (hs : P.Sane r δ θ base) {J R : ℕ}
    (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ)) (i : P.Hole r base) {l l' : ℕ} (hl : l ≤ P.bonds r)
    (hl' : l' ≤ P.bonds r) (hc : ¬ P.Chain r base J (P.track r hp base i.1 l).1) :
    dist (pos (P.track r hp base i.1 l').1) (pos (P.track r hp base i.1 l).1) ≤ R * J := by
  by_contra hgt
  push_neg at hgt
  have hgt' : (R : ℝ) * (J : ℝ) <
      dist (pos (P.track r hp base i.1 l').1) (pos (P.track r hp base i.1 l).1) := by
    simpa using hgt
  rcases le_total l l' with hle | hle
  · obtain ⟨t, ht_mono, _, ht_mark, ht_at0, ht_adj⟩ :=
      P.fwdChain_of_dist r hp hr hs hR i J hle hl' hgt'
    exact hc ⟨t, Or.inl ht_mono, ht_mark, ht_at0, ht_adj⟩
  · obtain ⟨t, ht_anti, _, ht_mark, ht_at0, ht_adj⟩ :=
      P.bwdChain_of_dist r hp hr hs hR i J hle hl hgt'
    exact hc ⟨t, Or.inr ht_anti, ht_mark, ht_at0, ht_adj⟩

end HeisenbergDyson.Torus.TorusRound
