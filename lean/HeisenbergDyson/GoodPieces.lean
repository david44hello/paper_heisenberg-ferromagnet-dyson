-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPins
public import HeisenbergDyson.Calm
public import HeisenbergDyson.LoneStep
public import HeisenbergDyson.EarlyDecay
public import HeisenbergDyson.ChargeSlots
public import HeisenbergDyson.Charts

@[expose] public section

/-!
# From typical windows to a good picture

The deterministic part. In every block of a picture let few exposed strands be near each point, let no
strand that comes near `x₀` move often, let a strand that touches mixed layers only end near its
start, and let many rounds be quiet and regular. Then the picture is good in both directions of time:
the strands of the reversed picture are the strands of the picture, read from their end.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

/-! ### The reversed picture -/

namespace Env
variable {V : Type} [Fintype V] (E : Env V)

omit [Fintype V] in
/-- An exchange keeps the pair of slots of its layer. -/
lemma move_pair (l : ℕ) (x : V) :
    (E.move l x = E.a l ∨ E.move l x = E.b l) ↔ (x = E.a l ∨ x = E.b l) := by
  unfold move
  cases E.coin l
  · rfl
  · rw [ite_eq_left rfl, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact ⟨fun _ => Or.inl h1, fun _ => Or.inr rfl⟩
    · exact ⟨fun _ => Or.inr h2, fun _ => Or.inl rfl⟩
    · rfl

variable {E} {n s m c : ℕ}

/-- The strand that is at `x` at the cut `s` is run backward from its end at the cut `s + m`. -/
lemma rev_pos_at (h : n = s + m + c) {i : ℕ} (hi : i ≤ m) (x : V) :
    (E.rev n).pos c i (E.pos s m x) = E.pos s (m - i) x := by
  rw [E.rev_pos (by omega : c + i ≤ n), show n - c - i = s + (m - i) by omega]
  conv_lhs => rw [show m = m - i + i by omega, E.pos_add]
  rw [show m - i + i - i = m - i by omega]
  exact Equiv.symm_apply_apply _ _

lemma rev_touch (h : n = s + m + c) {i : ℕ} (hi : i < m) (x : V) :
    (E.rev n).Touch c i (E.pos s m x) ↔ E.Touch s (m - 1 - i) x := by
  unfold Touch
  rw [rev_pos_at h hi.le, show m - i = m - 1 - i + 1 by omega, pos_succ]
  simp only [rev]
  rw [show n - 1 - (c + i) = s + (m - 1 - i) by omega]
  exact E.move_pair _ _

omit [Fintype V] in
lemma rev_coin (h : n = s + m + c) {i : ℕ} (hi : i < m) :
    (E.rev n).coin (c + i) = E.coin (s + (m - 1 - i)) := by
  simp only [rev]
  rw [ite_eq_left (by omega), show n - 1 - (c + i) = s + (m - 1 - i) by omega]

omit [Fintype V] in
lemma rev_p (h : n = s + m + c) {i : ℕ} (hi : i < m) :
    (E.rev n).p (c + i) = E.p (s + (m - 1 - i)) := by
  simp only [rev]
  rw [ite_eq_left (by omega), show n - 1 - (c + i) = s + (m - 1 - i) by omega]

omit [Fintype V] in
lemma rev_mixed (h : n = s + m + c) {i : ℕ} (hi : i < m) :
    (E.rev n).Mixed (c + i) ↔ E.Mixed (s + (m - 1 - i)) := by
  unfold Mixed
  simp only [rev]
  rw [show n - 1 - (c + i) = s + (m - 1 - i) by omega,
    show n - (c + i) = s + (m - 1 - i) + 1 by omega, E.mem_next, E.mem_next]
  unfold move
  cases E.coin (s + (m - 1 - i))
  · rfl
  · rw [ite_eq_left rfl, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_congr Iff.comm

lemma rev_moves (h : n = s + m + c) (x : V) :
    (E.rev n).moves c m (E.pos s m x) = E.moves s m x := by
  unfold moves
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h1 := rev_touch (E := E) h (i := m - 1 - i) (by omega) x
  have h2 := rev_coin (E := E) h (i := m - 1 - i) (by omega)
  rw [show m - 1 - (m - 1 - i) = i by omega] at h1 h2
  rw [h2]
  simp only [h1]

lemma rev_activity (h : n = s + m + c) (x : V) :
    (E.rev n).activity c m (E.pos s m x) = E.activity s m x := by
  unfold activity
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h1 := rev_touch (E := E) h (i := m - 1 - i) (by omega) x
  have h2 := rev_coin (E := E) h (i := m - 1 - i) (by omega)
  have h3 := rev_p (E := E) h (i := m - 1 - i) (by omega)
  rw [show m - 1 - (m - 1 - i) = i by omega] at h1 h2 h3
  rw [h2, h3]
  simp only [h1]

lemma rev_meetings (h : n = s + m + c) (x : V) :
    (E.rev n).meetings c m (E.pos s m x) = E.meetings s m x := by
  unfold meetings
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h1 := rev_touch (E := E) h (i := m - 1 - i) (by omega) x
  have h2 := rev_coin (E := E) h (i := m - 1 - i) (by omega)
  have h3 := rev_p (E := E) h (i := m - 1 - i) (by omega)
  have h4 := rev_mixed (E := E) h (i := m - 1 - i) (by omega)
  rw [show m - 1 - (m - 1 - i) = i by omega] at h1 h2 h3 h4
  rw [h2, h3]
  simp only [h1, h4]

omit [Fintype V] in
lemma marks_le_moves {d : ℕ} (E : Env V) (site : V → Fin d → ℤ) (c m : ℕ) (α : V) :
    E.marks site c m α ≤ E.moves c m α := by
  unfold marks moves
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩

omit [Fintype V] in
lemma moves_mono (E : Env V) (c : ℕ) {m m' : ℕ} (h : m ≤ m') (α : V) :
    E.moves c m α ≤ E.moves c m' α :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

omit [Fintype V] in
lemma meetings_zero {E : Env V} {c m : ℕ} {α : V}
    (h : ∀ i < m, E.Touch c i α → E.Mixed (c + i)) : E.meetings c m α = 0 := by
  unfold meetings
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right fun h1 => h1.2 (h i (Finset.mem_range.mp hi) h1.1)

end Env

/-! ### The activity of a strand -/

/-- A sum over the layers of `n` rounds. -/
lemma sum_rounds (f : ℕ → ℝ) (n Q : ℕ) :
    ∑ i ∈ Finset.range (n * Q), f i =
      ∑ r ∈ Finset.range n, ∑ q ∈ Finset.range Q, f (r * Q + q) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

section Activity
variable {d : ℕ} {V : Type}

/-- The strand stays at its site in a layer without a mark. -/
private lemma site_same (E : Env V) (site : V → Fin d → ℤ) (c i : ℕ) (α : V)
    (h : ¬ (E.Touch c i α ∧ E.coin (c + i) = true ∧ site (E.a (c + i)) ≠ site (E.b (c + i)))) :
    site (E.pos c (i + 1) α) = site (E.pos c i α) := by
  rw [E.pos_succ]
  unfold Env.move
  by_cases hc : E.coin (c + i) = true
  · rw [ite_eq_left hc, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · by_contra h3
      exact h ⟨Or.inl h1, hc, fun h4 => h3 (by rw [h1, h4])⟩
    · by_contra h3
      exact h ⟨Or.inr h2, hc, fun h4 => h3 (by rw [h2, h4])⟩
    · rfl
  · rw [ite_eq_right hc]
    rfl

private lemma marks_next (E : Env V) (site : V → Fin d → ℤ) (c i : ℕ) (α : V) :
    E.marks site c (i + 1) α = E.marks site c i α +
      if E.Touch c i α ∧ E.coin (c + i) = true ∧ site (E.a (c + i)) ≠ site (E.b (c + i))
        then 1 else 0 := by
  unfold Env.marks
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The rates of the first `q` layers of the round `r` that lead away from the site `u`. -/
private def away (E : Env V) (site : V → Fin d → ℤ) (Q r q : ℕ) (u : Fin d → ℤ) : ℝ :=
  ∑ i ∈ Finset.range q, if (site (E.a (r * Q + i)) = u ∨ site (E.b (r * Q + i)) = u) ∧
      site (E.a (r * Q + i)) ≠ site (E.b (r * Q + i)) then E.p (r * Q + i) else 0

private lemma away_term_nonneg (E : Env V) (site : V → Fin d → ℤ) (Q r i : ℕ) (u : Fin d → ℤ) :
    0 ≤ if (site (E.a (r * Q + i)) = u ∨ site (E.b (r * Q + i)) = u) ∧
      site (E.a (r * Q + i)) ≠ site (E.b (r * Q + i)) then E.p (r * Q + i) else 0 := by
  split_ifs
  exacts [(E.unit _).1, le_rfl]

private lemma away_nonneg (E : Env V) (site : V → Fin d → ℤ) (Q r q : ℕ) (u : Fin d → ℤ) :
    0 ≤ away E site Q r q u :=
  Finset.sum_nonneg fun i _ => away_term_nonneg E site Q r i u

/-- **The rates of the bonds that a strand touches** in `n` rounds: each round and each move opens
the layers at one site once more. -/
theorem bond_rates [Fintype V] {E : Env V} {site : V → Fin d → ℤ} {rA Q N r₀ n : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (hN : r₀ + n ≤ N) (α : V) :
    (∑ i ∈ Finset.range (n * Q), if E.Touch (r₀ * Q) i α ∧
      site (E.a (r₀ * Q + i)) ≠ site (E.b (r₀ * Q + i)) then E.p (r₀ * Q + i) else 0) ≤
        κ * (n + E.marks site (r₀ * Q) (n * Q) α) := by
  have hle : ∀ r < n, ∀ q ≤ Q, ∀ u, away E site Q (r₀ + r) q u ≤ κ := by
    intro r hr q hq u
    refine le_trans ?_ (hE.rate (r₀ + r) (by omega) u)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
      fun i _ _ => away_term_nonneg E site Q (r₀ + r) i u
  -- the rates so far are paid by the rounds and the moves before and by the current site
  have key : ∀ r < n, ∀ q ≤ Q, (∑ i ∈ Finset.range (r * Q), if E.Touch (r₀ * Q) i α ∧
      site (E.a (r₀ * Q + i)) ≠ site (E.b (r₀ * Q + i)) then E.p (r₀ * Q + i) else 0) ≤
        κ * (r + E.marks site (r₀ * Q) (r * Q) α) →
      (∑ i ∈ Finset.range (r * Q + q), if E.Touch (r₀ * Q) i α ∧
        site (E.a (r₀ * Q + i)) ≠ site (E.b (r₀ * Q + i)) then E.p (r₀ * Q + i) else 0) ≤
          κ * (r + E.marks site (r₀ * Q) (r * Q + q) α) +
            away E site Q (r₀ + r) q (site (E.pos (r₀ * Q) (r * Q + q) α)) := by
    intro r hr q
    induction q with
    | zero =>
      intro _ h0
      have h1 := away_nonneg E site Q (r₀ + r) 0 (site (E.pos (r₀ * Q) (r * Q + 0) α))
      rw [add_zero] at h1 ⊢
      linarith
    | succ q ih =>
      intro hq h0
      have h1 := ih (by omega) h0
      have hidx : r₀ * Q + (r * Q + q) = (r₀ + r) * Q + q := by ring
      set u := site (E.pos (r₀ * Q) (r * Q + q) α) with hu
      have hnew : away E site Q (r₀ + r) (q + 1) u = away E site Q (r₀ + r) q u +
          if (site (E.a ((r₀ + r) * Q + q)) = u ∨ site (E.b ((r₀ + r) * Q + q)) = u) ∧
            site (E.a ((r₀ + r) * Q + q)) ≠ site (E.b ((r₀ + r) * Q + q))
              then E.p ((r₀ + r) * Q + q) else 0 := Finset.sum_range_succ _ _
      have hterm : (if E.Touch (r₀ * Q) (r * Q + q) α ∧
          site (E.a (r₀ * Q + (r * Q + q))) ≠ site (E.b (r₀ * Q + (r * Q + q)))
            then E.p (r₀ * Q + (r * Q + q)) else 0) ≤
          if (site (E.a ((r₀ + r) * Q + q)) = u ∨ site (E.b ((r₀ + r) * Q + q)) = u) ∧
            site (E.a ((r₀ + r) * Q + q)) ≠ site (E.b ((r₀ + r) * Q + q))
              then E.p ((r₀ + r) * Q + q) else 0 := by
        rw [hidx]
        by_cases ht : E.Touch (r₀ * Q) (r * Q + q) α ∧
            site (E.a ((r₀ + r) * Q + q)) ≠ site (E.b ((r₀ + r) * Q + q))
        · have h3 : site (E.a ((r₀ + r) * Q + q)) = u ∨ site (E.b ((r₀ + r) * Q + q)) = u := by
            have h4 := ht.1
            unfold Env.Touch at h4
            rw [hidx] at h4
            rcases h4 with h4 | h4
            · exact Or.inl (by rw [hu, h4])
            · exact Or.inr (by rw [hu, h4])
          rw [ite_eq_left ht, ite_eq_left ⟨h3, ht.2⟩]
        · rw [ite_eq_right ht]
          exact away_term_nonneg E site Q (r₀ + r) q u
      rw [← add_assoc, Finset.sum_range_succ, marks_next]
      by_cases hm : E.Touch (r₀ * Q) (r * Q + q) α ∧ E.coin (r₀ * Q + (r * Q + q)) = true ∧
          site (E.a (r₀ * Q + (r * Q + q))) ≠ site (E.b (r₀ * Q + (r * Q + q)))
      · rw [ite_eq_left hm]
        have h2 := hle r hr (q + 1) hq u
        have h3 := away_nonneg E site Q (r₀ + r) (q + 1)
          (site (E.pos (r₀ * Q) (r * Q + q + 1) α))
        push_cast
        linarith
      · rw [ite_eq_right hm, site_same E site _ _ α hm, ← hu, hnew, add_zero]
        linarith
  have hall : ∀ r ≤ n, (∑ i ∈ Finset.range (r * Q), if E.Touch (r₀ * Q) i α ∧
      site (E.a (r₀ * Q + i)) ≠ site (E.b (r₀ * Q + i)) then E.p (r₀ * Q + i) else 0) ≤
        κ * (r + E.marks site (r₀ * Q) (r * Q) α) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [Env.marks]
    | succ r ih =>
      intro hr
      have h1 := key r (by omega) Q le_rfl (ih (by omega))
      have h2 := hle r (by omega) Q le_rfl (site (E.pos (r₀ * Q) (r * Q + Q) α))
      rw [Nat.succ_mul]
      push_cast
      linarith
  exact hall n le_rfl

/-- The activity of a strand is at most the number of its moves and the rates that it touches. -/
theorem activity_le_moves [Fintype V] (E : Env V) (c m : ℕ) (α : V) :
    E.activity c m α ≤ E.moves c m α +
      ∑ i ∈ Finset.range m, if E.Touch c i α then E.p (c + i) else 0 := by
  unfold Env.activity Env.moves
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h0, h1⟩ := E.unit (c + i)
  by_cases ht : E.Touch c i α
  · simp only [ht, ite_true, true_and, Source.coin]
    cases E.coin (c + i)
    · simp [abs_of_nonneg h0]
    · simp only [ite_true]
      rw [abs_le]
      constructor <;> linarith
  · simp [ht]

end Activity

/-! ### The seam -/

section Seam
variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
  {m₀ : ℕ} (P : Pattern C B Λ m₀) {E : Env (Slots (B := B) Λ)} {R s N r₀ n : ℕ} {δ : ℝ}

/-- From the first layer inside the sites on, a strand stays at its site for the rest of the round. -/
private lemma site_late (hF : Follows E P.a P.b P.w P.σ P.Q R s N δ) {r : ℕ} (hr : r₀ + r < N)
    (α : Slots (B := B) Λ) {q : ℕ} (hq : P.q + q ≤ P.Q) :
    st (E.pos (r₀ * P.Q) (r * P.Q + (P.q + q)) α) = st (E.pos (r₀ * P.Q) (r * P.Q + P.q) α) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← ih (by omega), ← add_assoc P.q, ← add_assoc]
    refine site_same E st _ _ α fun h => ?_
    have hidx : r₀ * P.Q + (r * P.Q + (P.q + q)) = (r₀ + r) * P.Q + (P.q + q) := by ring
    obtain ⟨h1, h2, -⟩ := hF (r₀ + r) hr (P.q + q) (by omega)
    have h3 := h.2.2
    rw [hidx, h1, h2] at h3
    have h4 := (P.first (P.q + q) (by omega)).mpr fun h5 => h3 (congrArg Subtype.val h5)
    omega

/-- The layers inside one site that a strand touches in one round. -/
private lemma seam_round (hF : Follows E P.a P.b P.w P.σ P.Q R s N δ) {r : ℕ} (hr : r₀ + r < N)
    (α : Slots (B := B) Λ) :
    (∑ q ∈ Finset.range P.Q, if E.Touch (r₀ * P.Q) (r * P.Q + q) α ∧
      st (E.a (r₀ * P.Q + (r * P.Q + q))) = st (E.b (r₀ * P.Q + (r * P.Q + q)))
        then E.p (r₀ * P.Q + (r * P.Q + q)) else 0) ≤ if (r₀ + r) % R = s then (m₀ : ℝ) else 0 := by
  set u := (E.pos (r₀ * P.Q) (r * P.Q + P.q) α).1 with hu
  have hterm : ∀ q ∈ Finset.range P.Q, (if E.Touch (r₀ * P.Q) (r * P.Q + q) α ∧
      st (E.a (r₀ * P.Q + (r * P.Q + q))) = st (E.b (r₀ * P.Q + (r * P.Q + q)))
        then E.p (r₀ * P.Q + (r * P.Q + q)) else 0) ≤
      if (r₀ + r) % R = s then (if (P.a q).1 = u ∧ (P.b q).1 = u then (1 : ℝ) else 0) else 0 := by
    intro q hq
    have hq' := Finset.mem_range.mp hq
    have hidx : r₀ * P.Q + (r * P.Q + q) = (r₀ + r) * P.Q + q := by ring
    obtain ⟨h1, h2, h3⟩ := hF (r₀ + r) hr q hq'
    by_cases ht : E.Touch (r₀ * P.Q) (r * P.Q + q) α ∧
        st (E.a (r₀ * P.Q + (r * P.Q + q))) = st (E.b (r₀ * P.Q + (r * P.Q + q)))
    · obtain ⟨htouch, hsite⟩ := ht
      rw [ite_eq_left ⟨htouch, hsite⟩]
      rw [hidx, h1, h2] at hsite
      have hab : (P.a q).1 = (P.b q).1 := Subtype.ext hsite
      have hqq : P.q ≤ q := by
        by_contra h
        exact (P.first q hq').mp (by omega) hab
      have hlate := site_late P hF hr α (q := q - P.q) (by omega)
      rw [show P.q + (q - P.q) = q by omega] at hlate
      have hau : (P.a q).1 = u := by
        apply Subtype.ext
        rw [hu]
        refine Eq.trans (b := st (E.pos (r₀ * P.Q) (r * P.Q + q) α)) ?_ hlate
        unfold Env.Touch at htouch
        rw [hidx, h1, h2] at htouch
        rcases htouch with h | h
        · rw [h]
        · rw [h]; exact hsite
      rw [hidx, h3]
      have hw : P.w q = 0 ∧ P.σ q ≤ 1 := by
        rcases P.round.kind q hq' with ⟨h4, -, -⟩ | ⟨-, h4, -, h5⟩
        · exfalso
          rw [hab, sub_self, C.hJ_support, C.hJ_zero] at h4
          exact lt_irrefl _ h4
        · exact ⟨h4, h5⟩
      rw [hw.1, mul_zero, zero_div, zero_add, ite_eq_left (⟨hau, hab ▸ hau⟩ : _ ∧ _)]
      split_ifs
      exacts [hw.2, le_rfl]
    · rw [ite_eq_right ht]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  split_ifs with hs
  · rw [Finset.sum_boole]
    exact_mod_cast P.round.few u
  · simp

/-- **The layers inside the sites** that a strand touches in a window that is not longer than a
period: they lie in one seam, and there the strand stays at one site. -/
theorem onsite_rates (hF : Follows E P.a P.b P.w P.σ P.Q R s N δ) (hN : r₀ + n ≤ N) (hn : n ≤ R)
    (α : Slots (B := B) Λ) :
    (∑ i ∈ Finset.range (n * P.Q), if E.Touch (r₀ * P.Q) i α ∧
      st (E.a (r₀ * P.Q + i)) = st (E.b (r₀ * P.Q + i)) then E.p (r₀ * P.Q + i) else 0) ≤ m₀ := by
  rw [sum_rounds]
  refine (Finset.sum_le_sum fun r hr => seam_round P hF
    (by have := Finset.mem_range.mp hr; omega) α).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
  have h1 : ((Finset.range n).filter fun r => (r₀ + r) % R = s).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r hr r' hr'
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hr
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hr'
    have h6 : r ≡ r' [MOD R] := Nat.ModEq.add_left_cancel' r₀ (h3.trans h5.symm)
    exact h6.eq_of_lt_of_lt (lt_of_lt_of_le (Finset.mem_range.mp h2) hn)
      (lt_of_lt_of_le (Finset.mem_range.mp h4) hn)
  exact_mod_cast h1

/-- **The activity of a strand** in a window that is not longer than a period. -/
theorem activity_le {κ : ℝ} (hκ : 0 ≤ κ) (hF : Follows E P.a P.b P.w P.σ P.Q R s N δ)
    (hE : Tame E st C.range P.Q N κ) (hN : r₀ + n ≤ N) (hn : n ≤ R) (α : Slots (B := B) Λ) {A₀ : ℕ}
    (hA : E.moves (r₀ * P.Q) (n * P.Q) α ≤ A₀) :
    E.activity (r₀ * P.Q) (n * P.Q) α ≤ A₀ + κ * (n + A₀) + m₀ := by
  have h1 := activity_le_moves E (r₀ * P.Q) (n * P.Q) α
  have h2 := bond_rates hE hN α
  have h3 := onsite_rates P hF hN hn α
  have h4 : (∑ i ∈ Finset.range (n * P.Q),
      if E.Touch (r₀ * P.Q) i α then E.p (r₀ * P.Q + i) else 0) =
      (∑ i ∈ Finset.range (n * P.Q), if E.Touch (r₀ * P.Q) i α ∧
        st (E.a (r₀ * P.Q + i)) ≠ st (E.b (r₀ * P.Q + i)) then E.p (r₀ * P.Q + i) else 0) +
      ∑ i ∈ Finset.range (n * P.Q), if E.Touch (r₀ * P.Q) i α ∧
        st (E.a (r₀ * P.Q + i)) = st (E.b (r₀ * P.Q + i)) then E.p (r₀ * P.Q + i) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h5 : E.Touch (r₀ * P.Q) i α <;>
      by_cases h6 : st (E.a (r₀ * P.Q + i)) = st (E.b (r₀ * P.Q + i)) <;> simp [h5, h6]
  have h5 : (E.moves (r₀ * P.Q) (n * P.Q) α : ℝ) ≤ A₀ := by exact_mod_cast hA
  have h6 : (E.marks st (r₀ * P.Q) (n * P.Q) α : ℝ) ≤ A₀ := by
    exact_mod_cast (E.marks_le_moves st _ _ α).trans hA
  have h7 := mul_le_mul_of_nonneg_left h6 hκ
  rw [mul_add] at h2 ⊢
  linarith

end Seam

/-! ### Good windows in both directions of time -/

/-- **What a typical picture satisfies** at the cuts `j * n * Q`, `j ≤ L`, for blocks of `n` rounds of
`Q` layers: few exposed strands near each point; no strand that comes near `x₀` makes more than `A₀`
moves in two blocks, and its activity in one block is at most `A`; a strand that touches mixed layers
only in one block ends within `D₀` of its start. -/
structure Typical {d : ℕ} {V : Type} [Fintype V] (E : Env V) (site : V → Fin d → ℤ)
    (x₀ : Fin d → ℤ) (Q n L A₀ A : ℕ) (S R₁ D₀ : ℝ) : Prop where
  sparse : ∀ j ≤ L, ∀ u, ‖u - x₀‖ ≤ S →
    (Finset.univ.filter fun o => o ∉ E.H (j * n * Q) ∧ ‖site o - u‖ ≤ R₁).card < 2 * d
  calm : ∀ j ≤ L, ∀ α, (∃ i ≤ 2 * n * Q, ‖site (E.pos (j * n * Q) i α) - x₀‖ ≤ 3 * S) →
    E.moves (j * n * Q) (2 * n * Q) α ≤ A₀
  active : ∀ j ≤ L, ∀ α, (∃ i ≤ 2 * n * Q, ‖site (E.pos (j * n * Q) i α) - x₀‖ ≤ 3 * S) →
    E.activity (j * n * Q) (n * Q) α ≤ A
  stays : ∀ j ≤ L, ∀ α, α ∉ E.H (j * n * Q) → ‖site α - x₀‖ ≤ 2 * S →
    (∀ i < n * Q, E.Touch (j * n * Q) i α → E.Mixed (j * n * Q + i)) →
      ‖site (E.pos (j * n * Q) (n * Q) α) - site α‖ ≤ D₀

section Windows
variable {d : ℕ} {V : Type} [Fintype V] {E : Env V} {site : V → Fin d → ℤ} {x₀ : Fin d → ℤ}
  {rA Q n L A₀ A M N : ℕ} {S R₁ D₀ κ : ℝ}

/-- The way of a strand that comes near `x₀`. -/
private lemma Typical.near (h : Typical E site x₀ Q n L A₀ A S R₁ D₀) (hE : Tame E site rA Q N κ)
    (hA : 2 * A₀ ≤ A) {j : ℕ} (hj : j ≤ L) {α : V}
    (hα : ∃ i ≤ 2 * n * Q, ‖site (E.pos (j * n * Q) i α) - x₀‖ ≤ 3 * S) {i i' : ℕ}
    (hi : i ≤ 2 * n * Q) (hi' : i' ≤ 2 * n * Q) :
    ‖site (E.pos (j * n * Q) i α) - site (E.pos (j * n * Q) i' α)‖ ≤ rA * A := by
  have h1 := pos_dist E site hE (j * n * Q) (2 * n * Q) α hi
  have h2 := pos_dist E site hE (j * n * Q) (2 * n * Q) α hi'
  have h3 : (E.marks site (j * n * Q) (2 * n * Q) α : ℝ) ≤ A₀ := by
    exact_mod_cast (E.marks_le_moves site _ _ α).trans (h.calm j hj α hα)
  have h4 : (2 : ℝ) * A₀ ≤ A := by exact_mod_cast hA
  have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) rA)
  have h6 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) rA)
  rw [norm_sub_rev] at h2
  have h7 := norm_sub_le_norm_sub_add_norm_sub (site (E.pos (j * n * Q) i α)) (site α)
    (site (E.pos (j * n * Q) i' α))
  linarith

/-- **A strand that is alone at one cut of a block meets no other exposed strand in the block.** -/
private lemma Typical.mixed (h : Typical E site x₀ Q n L A₀ A S R₁ D₀) (hE : Tame E site rA Q N κ)
    (hA : 2 * A₀ ≤ A) (hR : (rA : ℝ) * (2 * A + 1) ≤ R₁) (hS : R₁ ≤ S) {j : ℕ} (hj : j ≤ L) {α : V}
    (hα : α ∉ E.H (j * n * Q)) {i₀ : ℕ} (hi₀ : i₀ ≤ n * Q)
    (hnear : ‖site (E.pos (j * n * Q) i₀ α) - x₀‖ ≤ S)
    (hlone : ∀ o, o ∉ E.H (j * n * Q + i₀) → o ≠ E.pos (j * n * Q) i₀ α →
      R₁ < ‖site o - site (E.pos (j * n * Q) i₀ α)‖) :
    ∀ i < n * Q, E.Touch (j * n * Q) i α → E.Mixed (j * n * Q + i) := by
  intro i hi ht hm
  have hle : n * Q ≤ 2 * n * Q := by nlinarith
  have hrA : (0 : ℝ) ≤ rA * (2 * A + 1) := by positivity
  have hrA' : (0 : ℝ) ≤ rA * A := by positivity
  have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
  set c := j * n * Q with hc
  have hxH : E.pos c i α ∉ E.H (c + i) := by rwa [E.pos_mem]
  -- the other slot of the layer is exposed too
  obtain ⟨y, hyH, hyx, hyd⟩ : ∃ y, y ∉ E.H (c + i) ∧ y ≠ E.pos c i α ∧
      ‖site y - site (E.pos c i α)‖ ≤ rA := by
    rcases ht with h1 | h1
    · refine ⟨E.b (c + i), fun h2 => hxH (by rw [h1]; exact hm.mpr h2), ?_, ?_⟩
      · rw [h1]; exact (E.ne _).symm
      · rw [h1, norm_sub_rev]; exact hE.step _
    · refine ⟨E.a (c + i), fun h2 => hxH (by rw [h1]; exact hm.mp h2), ?_, ?_⟩
      · rw [h1]; exact E.ne _
      · rw [h1]; exact hE.step _
  obtain ⟨o, rfl⟩ := (E.pos c i).surjective y
  have hoα : o ≠ α := fun h1 => hyx (by rw [h1])
  have hoH : o ∉ E.H c := by rwa [E.pos_mem] at hyH
  have h1 := h.near hE hA hj (α := α) ⟨i₀, hi₀.trans hle, by linarith⟩ (hi.le.trans hle)
    (hi₀.trans hle)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (site (E.pos c i o)) (site (E.pos c i α))
    (site (E.pos c i₀ α))
  have h3 := norm_sub_le_norm_sub_add_norm_sub (site (E.pos c i o)) (site (E.pos c i₀ α)) x₀
  have h4 := h.near hE hA hj (α := o) ⟨i, hi.le.trans hle, by nlinarith⟩ (hi₀.trans hle)
    (hi.le.trans hle)
  have h5 := norm_sub_le_norm_sub_add_norm_sub (site (E.pos c i₀ o)) (site (E.pos c i o))
    (site (E.pos c i₀ α))
  have h6 := hlone (E.pos c i₀ o) (by rwa [E.pos_mem]) fun h7 => hoα ((E.pos c i₀).injective h7)
  nlinarith

/-- **The windows of the picture.** -/
theorem Typical.forward (h : Typical E site x₀ Q n L A₀ A S R₁ D₀) (hE : Tame E site rA Q N κ)
    (hA : 2 * A₀ ≤ A) (hR : (rA : ℝ) * (2 * A + 1) ≤ R₁) (hS : R₁ ≤ S)
    (hI : ∀ x, ‖site x - x₀‖ ≤ 2 * S → x ∈ E.I) (hM : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁)
    (hAM : A + 1 ≤ M) {j : ℕ} (hj : j ≤ L) :
    GoodWindow E site x₀ rA Q n (j * n) A M S R₁ R₁ D₀ := by
  have hS0 : 0 ≤ S := le_trans (by positivity) (hR.trans hS)
  have hself : ∀ α, ‖site α - x₀‖ ≤ S →
      ∃ i ≤ 2 * n * Q, ‖site (E.pos (j * n * Q) i α) - x₀‖ ≤ 3 * S :=
    fun α hα => ⟨0, Nat.zero_le _, by change ‖site α - x₀‖ ≤ 3 * S; linarith⟩
  refine ⟨fun u hu => ⟨h.sparse j hj u hu, fun o _ i hi hv => ?_⟩, fun α _ hα => ?_,
    fun x hx => hI x (by linarith), fun α hαH hα hlone => ?_, hM, hAM⟩
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (site (E.pos (j * n * Q) i o)) u x₀
    have h2 := h.calm j hj o ⟨i, hi, by linarith⟩
    have h3 := E.marks_le_moves site (j * n * Q) (2 * n * Q) o
    omega
  · exact h.active j hj α (hself α hα)
  · have h1 := h.mixed hE hA hR hS hj hαH (Nat.zero_le _) hα hlone
    exact ⟨h.stays j hj α hαH (by linarith) h1, Env.meetings_zero h1⟩

/-- **The windows of the reversed picture.** -/
theorem Typical.backward (h : Typical E site x₀ Q n L A₀ A S R₁ D₀) (hE : Tame E site rA Q N κ)
    (hA : 2 * A₀ ≤ A) (hR : (rA : ℝ) * (2 * A + 1) ≤ R₁) (hS : R₁ ≤ S)
    (hI : ∀ x, ‖site x - x₀‖ ≤ 2 * S → x ∈ E.I) (hM : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁)
    (hAM : A + 1 ≤ M) {j : ℕ} (hj : j + 2 ≤ L) {T : ℕ} (hT : T = L * n * Q) :
    GoodWindow (E.rev T) site x₀ rA Q n (j * n) A M S R₁ R₁ D₀ := by
  obtain ⟨j₂, rfl⟩ : ∃ j₂, L = j₂ + 2 + j := ⟨L - 2 - j, by omega⟩
  have hS0 : 0 ≤ S := le_trans (by positivity) (hR.trans hS)
  have hrA : (0 : ℝ) ≤ rA * A := by positivity
  have hrA' : (rA : ℝ) * A ≤ S := by nlinarith [(Nat.cast_nonneg rA : (0 : ℝ) ≤ rA)]
  have hle : n * Q ≤ 2 * n * Q := by nlinarith
  have hT2 : T = j₂ * n * Q + 2 * n * Q + j * n * Q := by rw [hT]; ring
  have hT1 : T = (j₂ + 1) * n * Q + n * Q + j * n * Q := by rw [hT]; ring
  have hH : (E.rev T).H (j * n * Q) = E.H ((j₂ + 2) * n * Q) := by
    change E.H (T - j * n * Q) = _
    rw [hT, show (j₂ + 2 + j) * n * Q - j * n * Q = (j₂ + 2) * n * Q by
      rw [show (j₂ + 2 + j) * n * Q = (j₂ + 2) * n * Q + j * n * Q by ring]; omega]
  have hH1 : (j₂ + 2) * n * Q = (j₂ + 1) * n * Q + n * Q := by ring
  refine ⟨fun u hu => ⟨?_, fun o _ i hi hv => ?_⟩, fun α _ hα => ?_,
    fun x hx => hI x (by linarith), fun α hαH hα hlone => ?_, hM, hAM⟩
  · rw [hH]
    exact h.sparse (j₂ + 2) (by omega) u hu
  · obtain ⟨o, rfl⟩ := (E.pos (j₂ * n * Q) (2 * n * Q)).surjective o
    rw [Env.rev_pos_at hT2 hi] at hv
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (site (E.pos (j₂ * n * Q) (2 * n * Q - i) o)) u x₀
    have h2 := h.calm j₂ (by omega) o ⟨2 * n * Q - i, by omega, by linarith⟩
    have h3 := (E.rev T).marks_le_moves site (j * n * Q) (2 * n * Q)
      (E.pos (j₂ * n * Q) (2 * n * Q) o)
    rw [Env.rev_moves hT2] at h3
    omega
  · obtain ⟨o, rfl⟩ := (E.pos ((j₂ + 1) * n * Q) (n * Q)).surjective α
    rw [Env.rev_activity hT1]
    exact h.active (j₂ + 1) (by omega) o ⟨n * Q, hle, by linarith⟩
  · obtain ⟨o, rfl⟩ := (E.pos ((j₂ + 1) * n * Q) (n * Q)).surjective α
    rw [hH, hH1, E.pos_mem] at hαH
    have h1 := h.mixed hE hA hR hS (by omega : j₂ + 1 ≤ j₂ + 2 + j) hαH le_rfl hα fun y hy hne => by
      apply hlone y _ hne
      rw [hH, hH1]
      exact hy
    have h2 := h.near hE hA (by omega : j₂ + 1 ≤ j₂ + 2 + j) (α := o)
      ⟨n * Q, hle, by linarith⟩ (Nat.zero_le _) hle
    change ‖site o - site (E.pos ((j₂ + 1) * n * Q) (n * Q) o)‖ ≤ rA * A at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (site o)
      (site (E.pos ((j₂ + 1) * n * Q) (n * Q) o)) x₀
    refine ⟨?_, ?_⟩
    · rw [Env.rev_pos_at hT1 le_rfl, Nat.sub_self, norm_sub_rev]
      exact h.stays (j₂ + 1) (by omega) o hαH (by linarith) h1
    · rw [Env.rev_meetings hT1]
      exact Env.meetings_zero h1

end Windows

/-! ### Good rounds -/

section Rounds
variable {d : ℕ} {V : Type} [Fintype V] {E : Env V} {site : V → Fin d → ℤ} {x₀ : Fin d → ℤ}
  {a b : ℕ → V} {w : ℕ → ℝ} {δ S' KC : ℝ} {Q : ℕ}

/-- The round `r` is quiet, and the holes near `x₀` have the charge bound. -/
def GoodRound (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (a b : ℕ → V) (w : ℕ → ℝ)
    (δ S' KC : ℝ) (Q r : ℕ) : Prop :=
  E.Quiet a b w Q δ (r * Q) ∧ ChargeBound site E.I {x | x ∈ E.H (r * Q) ∧ ‖site x - x₀‖ ≤ S'}
    (Env.form a b w Q (E.H (r * Q))) KC

omit [Fintype V] in
/-- The Dirichlet form does not depend on the order of the pairs. -/
private lemma form_reflect (H : Set V) (v : V → ℝ) :
    Env.form (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i)) (fun i => w (Q - 1 - i)) Q H v =
      Env.form a b w Q H v :=
  Finset.sum_range_reflect
    (fun i => if a i ∈ H ∧ b i ∈ H then w i * (v (a i) - v (b i)) ^ 2 else 0) Q

/-- A good round is a good round of the reversed picture. -/
lemma GoodRound.rev {r r' T : ℕ} (h : GoodRound E site x₀ a b w δ S' KC Q r)
    (hT : T = r * Q + Q + r' * Q) :
    GoodRound (E.rev T) site x₀ (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i))
      (fun i => w (Q - 1 - i)) δ S' KC Q r' := by
  obtain ⟨hq, hc⟩ := h
  have hH : (E.rev T).H (r' * Q) = E.H (r * Q) := by
    change E.H (T - r' * Q) = _
    rw [show T - r' * Q = r * Q + Q by omega]
    exact hq.holes le_rfl
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 := hq (Q - 1 - i) (by omega)
    simp only [Env.rev]
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show T - 1 - (r' * Q + i) = r * Q + (Q - 1 - i) by omega]
    exact h1
  · rw [hH]
    intro q Y hq' hY
    rw [form_reflect]
    exact hc q Y hq' hY

variable {rA n m A₀ A M N : ℕ} {S R₁ D₀ κ : ℝ}

/-- **The picture is good in its own direction of time.** -/
theorem Typical.run (h : Typical E site x₀ Q n (2 * m) A₀ A S R₁ D₀) (hE : Tame E site rA Q N κ)
    (hA : 2 * A₀ ≤ A) (hR : (rA : ℝ) * (2 * A + 1) ≤ R₁) (hS : R₁ ≤ S)
    (hI : ∀ x, ‖site x - x₀‖ ≤ 2 * S → x ∈ E.I) (hM : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁)
    (hAM : A + 1 ≤ M) (hm : 2 ≤ m) {g : ℝ} (hG : ∀ j < 2 * m, g ≤ ((Finset.Ico (j * n)
      ((j + 1) * n)).filter (GoodRound E site x₀ a b w δ S' KC Q)).card) :
    GoodRun E site x₀ a b w δ rA Q n 0 (m + 1) A M S S' R₁ R₁ D₀ KC g
      fun j => (Finset.Ico (j * n) ((j + 1) * n)).filter (GoodRound E site x₀ a b w δ S' KC Q) := by
  refine ⟨fun j hj => ?_, fun j _ r hr => ?_, fun j hj => hG j (by omega)⟩
  · rw [Nat.zero_add]
    exact h.forward hE hA hR hS hI hM hAM (by omega)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hr
    obtain ⟨h4, h5⟩ := Finset.mem_Ico.mp h1
    rw [Nat.zero_add]
    exact ⟨h4, h5, h2, h3⟩

/-- **The picture is good in the reversed direction of time.** -/
theorem Typical.run_rev (h : Typical E site x₀ Q n (2 * m) A₀ A S R₁ D₀)
    (hE : Tame E site rA Q N κ) (hA : 2 * A₀ ≤ A) (hR : (rA : ℝ) * (2 * A + 1) ≤ R₁) (hS : R₁ ≤ S)
    (hI : ∀ x, ‖site x - x₀‖ ≤ 2 * S → x ∈ E.I) (hM : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁)
    (hAM : A + 1 ≤ M) (hm : 2 ≤ m) {g : ℝ} (hG : ∀ j < 2 * m, g ≤ ((Finset.Ico (j * n)
      ((j + 1) * n)).filter (GoodRound E site x₀ a b w δ S' KC Q)).card) :
    GoodRun (E.rev (2 * (m * n) * Q)) site x₀ (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i))
      (fun i => w (Q - 1 - i)) δ rA Q n 0 (m + 1) A M S S' R₁ R₁ D₀ KC g
      fun j => (Finset.Ico (j * n) ((j + 1) * n)).filter (GoodRound (E.rev (2 * (m * n) * Q)) site x₀
        (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i)) (fun i => w (Q - 1 - i)) δ S' KC Q) := by
  refine ⟨fun j hj => ?_, fun j _ r hr => ?_, fun j hj => ?_⟩
  · rw [Nat.zero_add]
    exact h.backward hE hA hR hS hI hM hAM (by omega) (by ring)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hr
    obtain ⟨h4, h5⟩ := Finset.mem_Ico.mp h1
    rw [Nat.zero_add]
    exact ⟨h4, h5, h2, h3⟩
  · obtain ⟨j', hj'⟩ : ∃ j', 2 * m = j' + 1 + j := ⟨2 * m - 1 - j, by omega⟩
    refine (hG j' (by omega)).trans ?_
    have hT : 2 * (m * n) = j' * n + n + j * n := by
      rw [← mul_assoc, hj']
      ring
    norm_cast
    refine Finset.card_le_card_of_injOn (fun r => 2 * (m * n) - 1 - r) ?_ ?_
    · intro r hr
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
      obtain ⟨h4, h5⟩ := Finset.mem_Ico.mp h1
      rw [Nat.succ_mul] at h5
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, h2.rev ?_⟩)
      · rw [Nat.succ_mul j n]
        dsimp only
        omega
      · have h6 : 2 * (m * n) = r + 1 + (2 * (m * n) - 1 - r) := by omega
        exact (congrArg (· * Q) h6).trans (by ring)
    · intro r hr r' hr' h1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1).2
      have h3 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr')).1).2
      rw [Nat.succ_mul] at h2 h3
      dsimp only at h1
      omega

end Rounds

/-! ### Regular slices have the charge bound -/

/-- A site near `x₀` has coordinates near those of `x₀`. -/
private lemma near_centre {k : ℕ} {C : FiniteRangeCoupling (k + 1)}
    (ch : Range.Charts C) {γ₀ : Fin ch.cosets} {w₀ x₀ y : Fin (k + 1) → ℤ}
    (hw : ch.chart γ₀ w₀ = x₀) {S' : ℝ} {s : ℕ} (hs : ch.scale * (1 + S') ≤ s)
    (hy : ‖y - x₀‖ ≤ S') : Range.NearCentre ch (fun _ => w₀) s y := by
  obtain ⟨⟨γ, u⟩, hu⟩ := ch.bijective.2 y
  change ch.chart γ u = y at hu
  refine ⟨γ, u, hu, ?_⟩
  have h1 := ch.cross γ γ₀ u w₀
  rw [hu, hw] at h1
  rw [dist_eq_norm]
  refine h1.trans (le_trans ?_ hs)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- **Quiet rounds that start with a regular slice are good.** The constant depends on the coupling and
the number of slots of a site only. -/
theorem goodRound_of_regular {k : ℕ} (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C)
    (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) : ∃ M : ℕ, ∃ KC : ℝ, 0 < KC ∧ ∃ r₀ : ℕ,
      ∀ (Λ D : Finset (Fin (k + 1) → ℤ)) (P : Pattern C B Λ m₀) (x₀ : Fin (k + 1) → ℤ), D ⊆ Λ →
        (∀ z ∈ D, ∀ u ∈ C.support, z + u ∈ Λ) → ∃ x : Fin ch.cosets → Fin (k + 1) → ℤ,
        ∀ (E : Env (Slots (B := B) Λ)) (δ S' : ℝ) (s R r : ℕ), E.I = Pattern.inside B Λ D →
          ch.scale * (1 + S') ≤ s → r₀ ≤ R → 4 * s ≤ R →
          (s : ℝ) ^ (k - 1) ≤ (R : ℝ) ^ ((k : ℝ) - 1 - 1 / 50) →
          E.Quiet P.a P.b P.w P.Q δ (r * P.Q) → Range.RegularSlice ch Λ (E.H (r * P.Q)) x R M →
          GoodRound E st x₀ P.a P.b P.w δ S' KC P.Q r := by
  obtain ⟨w₀, hw₀, -, hcov⟩ := weight_covers C
  obtain ⟨M, K, hK, r₀, hmain⟩ := chargeBound_of_regular ch B
  refine ⟨M, K * w₀⁻¹, by positivity, r₀, fun Λ D P x₀ hD hframe => ?_⟩
  obtain ⟨⟨γ₀, c₀⟩, hc₀⟩ := ch.bijective.2 x₀
  refine ⟨fun _ => c₀, fun E δ S' s R r hI hs hR hsR hpow hq hreg => ⟨hq, ?_⟩⟩
  have h1 := hmain Λ D (E.H (r * P.Q)) (fun _ => c₀) R s P.a P.b P.w P.Q w₀ hw₀
    (hcov B Λ P.a P.b P.w P.σ P.Q m₀ P.round) hD hframe hR hsR hpow hreg
  rw [hI]
  intro q Y hq' hY
  exact h1 q Y (fun i hi => ⟨(hq' i hi).1, near_centre ch hc₀ hs (hq' i hi).2⟩) hY

end HeisenbergDyson
