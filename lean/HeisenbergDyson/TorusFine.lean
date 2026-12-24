-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusContact
public import HeisenbergDyson.LocalPoincare

@[expose] public section

/-!
# Holes near a fine site

The values of a function at the holes near a fine site differ by at most the energy of the holes near it.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure
open HeisenbergDyson.Field (finRotate_pow)

namespace HeisenbergDyson.Torus.TorusRound

variable {k : ℕ} (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B]

private lemma coupling_props :
    2 ≤ k + 1 ∧
    (∀ v ∈ C.support, -v ∈ C.support) ∧
    AddSubgroup.closure (C.support : Set (Fin (k + 1) → ℤ)) = ⊤ ∧
    (0 : Fin (k + 1) → ℤ) ∉ C.support ∧
    (∀ v ∈ C.support, 0 < C.J v / C.wSite) := by
  refine ⟨?_, ?_, C.hJ_gen, ?_, ?_⟩
  · have := C.hd
    omega
  · intro v hv
    rw [C.hJ_support] at hv ⊢
    rwa [C.hJ_symm]
  · intro h0
    have hpos : 0 < C.J 0 := (C.hJ_support 0).mp h0
    linarith [C.hJ_zero]
  · intro v hv
    have hv_pos : 0 < C.J v := (C.hJ_support v).mp hv
    have hw_le : C.J v ≤ C.wSite := by
      unfold FiniteRangeCoupling.wSite
      exact Finset.single_le_sum (f := C.J) (fun u _ => C.hJ_nonneg u) hv
    exact div_pos hv_pos (lt_of_lt_of_le hv_pos hw_le)

private lemma support_nonempty
    (hgen : AddSubgroup.closure (C.support : Set (Fin (k + 1) → ℤ)) = ⊤) :
    C.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 : (fun _ : Fin (k + 1) => (1 : ℤ)) ∈
      AddSubgroup.closure (C.support : Set (Fin (k + 1) → ℤ)) := by
    rw [hgen]
    trivial
  rw [h, Finset.coe_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at h1
  have h0 := congr_fun h1 ⟨0, Nat.succ_pos k⟩
  norm_num at h0

private lemma exists_support_radius :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ v ∈ C.support, ‖v‖ ≤ (R : ℝ) := by
  refine ⟨(∑ v ∈ C.support, Nat.ceil ‖v‖) + 1, by omega, fun v hv => ?_⟩
  have h1 : ‖v‖ ≤ (Nat.ceil ‖v‖ : ℝ) := Nat.le_ceil ‖v‖
  have h2a : Nat.ceil ‖v‖ ≤ ∑ u ∈ C.support, Nat.ceil ‖u‖ :=
    Finset.single_le_sum (f := fun u => Nat.ceil ‖u‖) (fun _ _ => Nat.zero_le _) hv
  have h2 : Nat.ceil ‖v‖ ≤ (∑ u ∈ C.support, Nat.ceil ‖u‖) + 1 := by omega
  exact h1.trans (Nat.cast_le.mpr h2)

private lemma exists_w_min (hne : C.support.Nonempty)
    (hpos : ∀ v ∈ C.support, 0 < C.J v / C.wSite) :
    ∃ w_min : ℝ, 0 < w_min ∧ w_min ≤ 1 ∧ ∀ v ∈ C.support, w_min ≤ C.J v / C.wSite := by
  refine ⟨min 1 (C.support.inf' hne fun v => C.J v / C.wSite), ?_, min_le_left _ _, ?_⟩
  · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr hpos)
  · intro v hv
    exact (min_le_right _ _).trans (Finset.inf'_le (fun u => C.J u / C.wSite) hv)

private lemma tick_zero_val {N : ℕ} (l : ℕ) (hl : l < N + 1) :
    (tick (0 : Fin (N + 1)) l).val = l := by
  rw [tick, finRotate_pow, Schedule.run_val]
  simp [Nat.mod_eq_of_lt hl]

private lemma norm_le_nat_iff {d : ℕ} (z : Fin d → ℤ) (ρ : ℕ) :
    ‖z‖ ≤ (ρ : ℝ) ↔ HeisenbergDyson.Paths.Near ρ 0 z := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg ρ)]
  constructor <;> intro h j
  · have hj := h j
    rw [Int.norm_eq_abs] at hj
    have hj' : ((|z j| : ℤ) : ℝ) ≤ ((ρ : ℤ) : ℝ) := by simpa [Int.cast_abs] using hj
    simpa using Int.cast_le.mp hj'
  · have hj := h j
    simp only [Pi.zero_apply, sub_zero] at hj
    rw [Int.norm_eq_abs]
    have hj' : ((|z j| : ℤ) : ℝ) ≤ ((ρ : ℤ) : ℝ) := Int.cast_le.mpr hj
    simpa [Int.cast_abs] using hj'

private lemma mem_cube_zero_iff {d : ℕ} (z : Fin d → ℤ) (ρ : ℕ) :
    z ∈ HeisenbergDyson.Paths.cube 0 ρ ↔ ‖z‖ ≤ (ρ : ℝ) := by
  rw [norm_le_nat_iff]
  unfold HeisenbergDyson.Paths.cube HeisenbergDyson.Paths.Near
  simp [Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

private lemma dist_move_self_le {d L : ℕ} [NeZero L] (y : TorusSite d L) (z : Fin d → ℤ) :
    dist (pos (move y z)) (pos y) ≤ ‖z‖ := by
  simpa [move_zero] using dist_move_le y z 0

private def shrink {d : ℕ} (z : Fin d → ℤ) (s : ℕ) : Fin d → ℤ :=
  fun c => if 0 ≤ z c then max (z c - (s : ℤ)) 0 else min (z c + (s : ℤ)) 0

private lemma shrink_zero {d : ℕ} (z : Fin d → ℤ) : shrink z 0 = z := by
  funext c
  dsimp [shrink]
  split_ifs <;> omega

private lemma shrink_end {d : ℕ} {z : Fin d → ℤ} {D : ℕ} (hz : ‖z‖ ≤ (D : ℝ)) :
    shrink z D = 0 := by
  have hnear := (norm_le_nat_iff z D).mp hz
  funext c
  have hc := hnear c
  simp only [Pi.zero_apply, sub_zero, abs_le] at hc ⊢
  dsimp [shrink]
  split_ifs <;> omega

private lemma shrink_norm_le {d : ℕ} {z : Fin d → ℤ} {D : ℕ} (hz : ‖z‖ ≤ (D : ℝ)) (s : ℕ) :
    ‖shrink z s‖ ≤ (D : ℝ) := by
  have hnear := (norm_le_nat_iff z D).mp hz
  rw [norm_le_nat_iff]
  intro c
  have hc := hnear c
  simp only [Pi.zero_apply, sub_zero, abs_le] at hc ⊢
  dsimp [shrink]
  split_ifs <;> omega

private lemma shrink_step_norm_le {d : ℕ} (z : Fin d → ℤ) (s : ℕ) :
    ‖shrink z (s + 1) - shrink z s‖ ≤ (1 : ℝ) := by
  have h : ‖shrink z (s + 1) - shrink z s‖ ≤ ((1 : ℕ) : ℝ) := by
    rw [norm_le_nat_iff]
    intro c
    simp only [Pi.sub_apply, sub_zero, Nat.cast_one, abs_le]
    dsimp [shrink]
    push_cast
    split_ifs <;> omega
  simpa using h

private lemma telescoping_sq_le (f : ℕ → ℝ) (n : ℕ) :
    (f 0 - f n) ^ 2 ≤ (n : ℝ) * ∑ s ∈ Finset.range n, (f s - f (s + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    cases m with
    | zero => simp
    | succ j =>
      have hm : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hsq : 0 ≤ ((f 0 - f (j + 1)) - ((j + 1 : ℕ) : ℝ) * (f (j + 1) - f (j + 2))) ^ 2 :=
        sq_nonneg _
      have hcast : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hid : ((j + 1 : ℕ) : ℝ) * ((((j + 1 : ℕ) : ℝ) + 1) *
            ((∑ s ∈ Finset.range (j + 1), (f s - f (s + 1)) ^ 2) + (f (j + 1) - f (j + 2)) ^ 2) -
            (f 0 - f (j + 2)) ^ 2) =
          (((j + 1 : ℕ) : ℝ) + 1) *
            (((j + 1 : ℕ) : ℝ) * (∑ s ∈ Finset.range (j + 1), (f s - f (s + 1)) ^ 2) -
              (f 0 - f (j + 1)) ^ 2) +
          ((f 0 - f (j + 1)) - ((j + 1 : ℕ) : ℝ) * (f (j + 1) - f (j + 2))) ^ 2 := by ring
      have hpos : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((((j + 1 : ℕ) : ℝ) + 1) *
            ((∑ s ∈ Finset.range (j + 1), (f s - f (s + 1)) ^ 2) + (f (j + 1) - f (j + 2)) ^ 2) -
            (f 0 - f (j + 2)) ^ 2) := by
        rw [hid]
        exact add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ih)) hsq
      have hsub := nonneg_of_mul_nonneg_right hpos hm
      linarith

section Helpers

variable {C} {B}

private lemma Q_pos {L : ℕ} {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) :
    0 < P.Q := by
  have := P.q_pos
  unfold TorusRound.Q
  omega

private lemma last_add_one {L : ℕ} {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r : ℕ} (hr : 1 ≤ r) : P.last r + 1 = r * P.Q := by
  have hQ : 0 < P.Q := P.Q_pos
  have : 1 ≤ r * P.Q := Nat.mul_pos (by omega) hQ
  unfold TorusRound.last
  omega

private lemma hQ_le_bonds {L : ℕ} {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r h : ℕ} (hh : 1 ≤ h) (h2h : 2 * h ≤ r) : h * P.Q ≤ P.bonds r := by
  unfold TorusRound.bonds
  have h1 : h ≤ r - 1 := by omega
  have h2 : h * P.Q ≤ (r - 1) * P.Q := Nat.mul_le_mul_right P.Q h1
  omega

private lemma bonds_le_last_add_one {L : ℕ} {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    {r : ℕ} (hr : 1 ≤ r) : P.bonds r ≤ P.last r + 1 := by
  rw [P.last_add_one hr]
  unfold TorusRound.bonds TorusRound.Q
  have hr_eq : r = (r - 1) + 1 := by omega
  calc (r - 1) * (P.q + P.c + P.n) + P.q
      ≤ (r - 1) * (P.q + P.c + P.n) + (P.q + P.c + P.n) := by omega
    _ = ((r - 1) + 1) * (P.q + P.c + P.n) := by ring
    _ = r * (P.q + P.c + P.n) := by rw [← hr_eq]

private lemma env_H_zero {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) :
    (P.env r hp base).H 0 = P.holes r base := by
  simp [TorusRound.env, meshEnv, tick, TorusRound.holes]
  congr! <;> first
    | exact Subsingleton.elim _ _
    | (funext t; ext x; simp [Equiv.swap_apply_def])
    | (ext x; simp [Equiv.swap_apply_def])

private lemma env_a_eq {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).a l = P.a (l % P.Q) := by
  change P.ma r (tick 0 l) = P.a (l % P.Q)
  simp [TorusRound.ma, tick_zero_val l hl]

private lemma env_b_eq {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).b l = P.b (l % P.Q) := by
  change P.mb r (tick 0 l) = P.b (l % P.Q)
  simp [TorusRound.mb, tick_zero_val l hl]

private lemma energyAt_nonneg {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1)
    (u : P.Hole r base → ℝ) (i : P.Hole r base) :
    0 ≤ P.energyAt r δ θ base u i := by
  unfold TorusRound.energyAt
  have hst := P.step_stochastic base hr hθ hp
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hst.nonneg i j) (sq_nonneg _)

private lemma nearEnergy_nonneg {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1)
    (u : P.Hole r base → ℝ) (x : TorusSite (k + 1) L) (D : ℕ) :
    0 ≤ P.nearEnergy r δ θ base u x D := by
  unfold TorusRound.nearEnergy
  exact Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact P.energyAt_nonneg hp base hr hθ u i
    · exact le_rfl

private lemma energyAt_le_nearEnergy {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1)
    (u : P.Hole r base → ℝ) (x : TorusSite (k + 1) L) (D : ℕ) (i : P.Hole r base)
    (hi : dist (pos i.1.1) (pos x) ≤ (D : ℝ)) :
    P.energyAt r δ θ base u i ≤ P.nearEnergy r δ θ base u x D := by
  unfold TorusRound.nearEnergy
  have hle := Finset.single_le_sum
    (f := fun j : P.Hole r base =>
      if dist (pos j.1.1) (pos x) ≤ (D : ℝ) then P.energyAt r δ θ base u j else 0)
    (fun j _ => by
      split_ifs
      · exact P.energyAt_nonneg hp base hr hθ u j
      · exact le_rfl)
    (Finset.mem_univ i)
  simpa [hi] using hle

private lemma track_const_of_no_flag {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r h D' : ℕ} {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool}
    (hr : 1 ≤ r) (hh : 1 ≤ h) (h2h : 2 * h ≤ r) (hs : P.Sane r δ θ base)
    (i : P.Hole r base) (hflag : ¬ P.Flag r base D' h i.1.1) :
    ∀ l ≤ h * P.Q, P.track r hp base i.1 l = i.1 := by
  intro l hl
  induction l with
  | zero => rfl
  | succ m ih =>
    have hm : P.track r hp base i.1 m = i.1 := ih (by omega)
    have hmbonds : m < P.bonds r := lt_of_lt_of_le (by omega) (P.hQ_le_bonds hh h2h)
    by_contra hne
    have hne' : P.track r hp base i.1 (m + 1) ≠ P.track r hp base i.1 m := by
      rwa [hm]
    obtain ⟨t, htval, htmark, htat, _⟩ := (P.track_move hp base hr hs i hmbonds).2.2 hne'
    rw [hm] at htat
    apply hflag
    refine ⟨t, htmark, htat, Or.inl ?_⟩
    unfold TorusRound.round
    rw [htval]
    exact (Nat.div_lt_iff_lt_mul P.Q_pos).mpr (by omega)

private lemma adj_holes_bound {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ T w_min κ₁ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r M h J D : ℕ} {θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool}
    (hr : 1 ≤ r) (hh : 1 ≤ h) (h2h : 2 * h ≤ r)
    (hs : P.Sane r (T / r) θ base)
    (hw_pos : 0 < w_min) (hw_le1 : w_min ≤ 1)
    (hw_min : ∀ v ∈ C.support, w_min ≤ C.J v / C.wSite)
    (hlinks : ∀ (u : P.Hole r base → ℝ) (i j : P.Hole r base)
      (A : Finset (Fin (P.last r + 1))) (α' : ℝ),
      i ≠ j → (∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val) →
      0 < α' → α' ≤ 1 → α' ≤ ∑ t ∈ A, P.rate r (T / r) θ t →
      (u i - u j) ^ 2 ≤ κ₁ / α' *
        (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j))
    {x : TorusSite (k + 1) L} (hx : P.Fine r base M J (2 * D) h x)
    (u : P.Hole r base → ℝ) {i j : P.Hole r base} {v : Fin (k + 1) → ℤ} {α : ℝ}
    (hij : i ≠ j) (hv : v ∈ C.support) (hsite : j.1.1 = move i.1.1 v)
    (hiD : dist (pos i.1.1) (pos x) ≤ ((2 * D : ℕ) : ℝ))
    (hjD : dist (pos j.1.1) (pos x) ≤ ((2 * D : ℕ) : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαh : α ≤ h * (T / r)) :
    (u i - u j) ^ 2 ≤ (2 * κ₁ / w_min) / α *
      (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j) := by
  obtain ⟨β, hβ⟩ := i.2.2
  obtain ⟨β', hβ'⟩ := j.2.2
  have hi_eq : i.1 = (i.1.1, Sum.inl β) := Prod.ext rfl hβ
  have hj_eq : j.1 = (move i.1.1 v, Sum.inl β') := Prod.ext hsite hβ'
  obtain ⟨j₀, ⟨hj₀q, hj₀pair⟩, _⟩ := P.once i.1.1 v hv β β'
  rw [← hi_eq, ← hj_eq] at hj₀pair
  have hti := P.track_const_of_no_flag hp hr hh h2h hs i (hx i.1.1 hiD).2.2
  have htj := P.track_const_of_no_flag hp hr hh h2h hs j (hx j.1.1 hjD).2.2
  have hQ : 0 < P.Q := P.Q_pos
  have hj₀Q : j₀ < P.Q := by unfold TorusRound.Q; omega
  have hf_lt : ∀ ρ : Fin h, ρ.val * P.Q + j₀ < h * P.Q := fun ρ => by
    have h1 : (ρ.val + 1) * P.Q ≤ h * P.Q := Nat.mul_le_mul_right P.Q (by omega)
    have h2 : ρ.val * P.Q + P.Q = (ρ.val + 1) * P.Q := by ring
    omega
  let f : Fin h → Fin (P.last r + 1) := fun ρ =>
    ⟨ρ.val * P.Q + j₀,
      lt_of_lt_of_le (lt_of_lt_of_le (hf_lt ρ) (P.hQ_le_bonds hh h2h))
        (P.bonds_le_last_add_one hr)⟩
  have hf_inj : Function.Injective f := by
    intro ρ₁ ρ₂ hfeq
    have hval : ρ₁.val * P.Q + j₀ = ρ₂.val * P.Q + j₀ := congrArg Fin.val hfeq
    have hmul : ρ₁.val * P.Q = ρ₂.val * P.Q := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hQ hmul)
  have hf_mod : ∀ ρ : Fin h, (f ρ).val % P.Q = j₀ := fun ρ => by
    change (ρ.val * P.Q + j₀) % P.Q = j₀
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₀Q]
  let A : Finset (Fin (P.last r + 1)) := Finset.univ.image f
  have hMeet : ∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val := by
    intro t ht
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp ht
    have hlt_hQ : (f ρ).val < h * P.Q := hf_lt ρ
    have hlt_bonds : (f ρ).val < P.bonds r := lt_of_lt_of_le hlt_hQ (P.hQ_le_bonds hh h2h)
    have hlt_last : (f ρ).val < P.last r + 1 := (f ρ).isLt
    refine ⟨hlt_bonds, by rw [hf_mod ρ]; exact hj₀q, ?_, ?_, ?_⟩
    · rw [P.env_a_eq r hp base hlt_last, P.env_b_eq r hp base hlt_last, hf_mod ρ]
      have hli : (P.env r hp base).line i.1 (f ρ).val = i.1 := hti _ hlt_hQ.le
      have hlj : (P.env r hp base).line j.1 (f ρ).val = j.1 := htj _ hlt_hQ.le
      rw [hli, hlj]
      exact hj₀pair
    · rw [P.env_H_zero r hp base]; exact i.2.1
    · rw [P.env_H_zero r hp base]; exact j.2.1
  obtain ⟨u₀, hu₀_supp, -, hw_eq⟩ := P.weight j₀ hj₀q
  have hw_ge : w_min ≤ P.w j₀ := by rw [hw_eq]; exact hw_min u₀ hu₀_supp
  have hsum : ∑ t ∈ A, P.rate r (T / r) θ t = (h : ℝ) * ((T / r) * P.w j₀ / 2) := by
    rw [Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
    have hterm : ∀ ρ : Fin h, P.rate r (T / r) θ (f ρ) = (T / r) * P.w j₀ / 2 := fun ρ => by
      unfold TorusRound.rate
      rw [hf_mod ρ, if_pos hj₀q]
    simp [hterm]
  have hα'_le : α * w_min / 2 ≤ ∑ t ∈ A, P.rate r (T / r) θ t := by
    rw [hsum]
    have hTr_nonneg : 0 ≤ (h : ℝ) * (T / r) := le_trans hα0.le hαh
    have h1 : α * w_min ≤ (h : ℝ) * (T / r) * w_min :=
      mul_le_mul_of_nonneg_right hαh hw_pos.le
    have h2 : (h : ℝ) * (T / r) * w_min ≤ (h : ℝ) * (T / r) * P.w j₀ :=
      mul_le_mul_of_nonneg_left hw_ge hTr_nonneg
    linarith
  have hα'_pos : 0 < α * w_min / 2 := by positivity
  have hα'_le1 : α * w_min / 2 ≤ 1 := by nlinarith
  have hres := hlinks u i j A (α * w_min / 2) hij hMeet hα'_pos hα'_le1 hα'_le
  have hcoeff : κ₁ / (α * w_min / 2) = (2 * κ₁ / w_min) / α := by
    field_simp [hα0.ne', hw_pos.ne']
  rwa [hcoeff] at hres

private lemma two_holes_near_site {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ T w_min κ₁ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r h J D M K₀ R : ℕ} {θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
    {base : Fin (P.last r + 1) → Bool}
    (hM_eq : 2 + K₀ = M)
    (hR_bound : ∀ v ∈ C.support, ‖v‖ ≤ (R : ℝ))
    (hJ0 : (0 : Fin (k + 1) → ℤ) ∉ C.support)
    (hpoinc : ∀ (H : Set ((Fin (k + 1) → ℤ) × B)) (x : Fin (k + 1) → ℤ) (m : ℕ),
      ((HeisenbergDyson.Paths.cube x (m + K₀)).filter fun w => ∀ c, (w, c) ∉ H).card < 2 * (k + 1) →
      ∀ (Y : (Fin (k + 1) → ℤ) × B → ℝ) (s t : (Fin (k + 1) → ℤ) × B),
        s ∈ H → t ∈ H → HeisenbergDyson.Paths.Near m x s.1 → HeisenbergDyson.Paths.Near m x t.1 →
        (Y s - Y t) ^ 2 ≤ K₀ * (m + 1) * HeisenbergDyson.Paths.cubeEnergy C.support H Y x (m + K₀))
    (hD₀ : M + R + 2 ≤ D) (hL : 8 * D ≤ L)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (h2h : 2 * h ≤ r)
    (hθ : 0 ≤ θ ∧ θ < 1) (hs : P.Sane r (T / r) θ base)
    (hw_pos : 0 < w_min) (hw_le1 : w_min ≤ 1)
    (hw_min : ∀ v ∈ C.support, w_min ≤ C.J v / C.wSite)
    (hκ₁ : 1 ≤ κ₁)
    (hlinks : ∀ (u : P.Hole r base → ℝ) (i j : P.Hole r base)
      (A : Finset (Fin (P.last r + 1))) (α' : ℝ),
      i ≠ j → (∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val) →
      0 < α' → α' ≤ 1 → α' ≤ ∑ t ∈ A, P.rate r (T / r) θ t →
      (u i - u j) ^ 2 ≤ κ₁ / α' *
        (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j))
    {x y : TorusSite (k + 1) L} (hx : P.Fine r base M J (2 * D) h x)
    (u : P.Hole r base → ℝ) {i j : P.Hole r base} {α : ℝ}
    (hy : dist (pos y) (pos x) ≤ (D : ℝ))
    (hiy : dist (pos i.1.1) (pos y) ≤ 2) (hjy : dist (pos j.1.1) (pos y) ≤ 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαh : α ≤ h * (T / r)) :
    (u i - u j) ^ 2 ≤
      (3 * (K₀ : ℝ) * ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M).card : ℝ) *
        (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * (4 * κ₁ / w_min)) / α *
      P.nearEnergy r (T / r) θ base u x (2 * D) := by
  let H : Set ((Fin (k + 1) → ℤ) × B) := {p | (move y p.1, Sum.inl p.2) ∈ P.holes r base}
  let Y : (Fin (k + 1) → ℤ) × B → ℝ := fun p =>
    if hpH : p ∈ H then u ⟨(move y p.1, Sum.inl p.2), ⟨hpH, ⟨p.2, rfl⟩⟩⟩ else 0
  have hblocked :
      ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) (2 + K₀)).filter
        fun w => ∀ c : B, (w, c) ∉ H).card < 2 * (k + 1) := by
    by_contra hge
    push_neg at hge
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hge
    have hinj : Set.InjOn (move y) (S₀ : Set (Fin (k + 1) → ℤ)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' := (Finset.mem_filter.mp (hS₀sub (Finset.mem_coe.mp hz₁))).1
      have hz₂' := (Finset.mem_filter.mp (hS₀sub (Finset.mem_coe.mp hz₂))).1
      rw [hM_eq, mem_cube_zero_iff] at hz₁' hz₂'
      have hdiff : ‖z₁ - z₂‖ < (L : ℝ) := by
        calc ‖z₁ - z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_sub_le z₁ z₂
          _ ≤ (M : ℝ) + (M : ℝ) := add_le_add hz₁' hz₂'
          _ < (L : ℝ) := by exact_mod_cast (show M + M < L by omega)
      exact move_inj y hdiff heq
    have hThin : P.Thin r base M y := by
      refine ⟨S₀.image (move y), ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hinj, hS₀card]
      · intro w hw
        obtain ⟨z, hzS₀, rfl⟩ := Finset.mem_image.mp hw
        have hzS := Finset.mem_filter.mp (hS₀sub hzS₀)
        have hzM : ‖z‖ ≤ (M : ℝ) := (mem_cube_zero_iff z M).mp (hM_eq ▸ hzS.1)
        refine ⟨(dist_move_self_le y z).trans hzM, ?_⟩
        rintro ⟨b, hb⟩
        exact hzS.2 b hb
    have hy2D : dist (pos y) (pos x) ≤ ((2 * D : ℕ) : ℝ) := by
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      push_cast
      linarith
    exact (hx y hy2D).1 hThin
  obtain ⟨z₁, hz₁_eq, hz₁_norm⟩ := exists_move y i.1.1
  obtain ⟨b₁, hb₁⟩ := i.2.2
  have hi_pair : i.1 = (move y z₁, Sum.inl b₁) := Prod.ext hz₁_eq.symm hb₁
  have hsH : (z₁, b₁) ∈ H := by
    change (move y z₁, Sum.inl b₁) ∈ P.holes r base
    rw [← hi_pair]
    exact i.2.1
  have hsNear : HeisenbergDyson.Paths.Near 2 0 z₁ :=
    (norm_le_nat_iff z₁ 2).mp (by rw [hz₁_norm]; simpa using hiy)
  have hYs : Y (z₁, b₁) = u i := by
    simp only [Y, dif_pos hsH]
    congr 1
    exact Subtype.ext hi_pair.symm
  obtain ⟨z₂, hz₂_eq, hz₂_norm⟩ := exists_move y j.1.1
  obtain ⟨b₂, hb₂⟩ := j.2.2
  have hj_pair : j.1 = (move y z₂, Sum.inl b₂) := Prod.ext hz₂_eq.symm hb₂
  have htH : (z₂, b₂) ∈ H := by
    change (move y z₂, Sum.inl b₂) ∈ P.holes r base
    rw [← hj_pair]
    exact j.2.1
  have htNear : HeisenbergDyson.Paths.Near 2 0 z₂ :=
    (norm_le_nat_iff z₂ 2).mp (by rw [hz₂_norm]; simpa using hjy)
  have hYt : Y (z₂, b₂) = u j := by
    simp only [Y, dif_pos htH]
    congr 1
    exact Subtype.ext hj_pair.symm
  have hκ₁_pos : 0 < κ₁ := by linarith
  let E_near := P.nearEnergy r (T / r) θ base u x (2 * D)
  have hE_nonneg : 0 ≤ E_near := P.nearEnergy_nonneg hp base hr hθ u x (2 * D)
  let c_edge := (4 * κ₁ / w_min) / α * E_near
  have hc_nonneg : 0 ≤ c_edge := by positivity
  have hedge : ∀ w ∈ HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M, ∀ v ∈ C.support, ∀ c c' : B,
      (if (w, c) ∈ H ∧ (w + v, c') ∈ H then (Y (w + v, c') - Y (w, c)) ^ 2 else 0) ≤ c_edge := by
    intro w hw v hv c c'
    split_ifs with hboth
    · rcases hboth with ⟨hwc, hwvc'⟩
      let p₁ : P.Hole r base := ⟨(move y w, Sum.inl c), ⟨hwc, ⟨c, rfl⟩⟩⟩
      let p₂ : P.Hole r base := ⟨(move y (w + v), Sum.inl c'), ⟨hwvc', ⟨c', rfl⟩⟩⟩
      have hY1 : Y (w, c) = u p₁ := dif_pos hwc
      have hY2 : Y (w + v, c') = u p₂ := dif_pos hwvc'
      have hwM : ‖w‖ ≤ (M : ℝ) := (mem_cube_zero_iff w M).mp hw
      have hvR : ‖v‖ ≤ (R : ℝ) := hR_bound v hv
      have hp_ne : p₁ ≠ p₂ := by
        intro heq
        have hsite_eq : move y w = move y (w + v) := congrArg (fun p : P.Hole r base => p.1.1) heq
        have hdiff : ‖w - (w + v)‖ < (L : ℝ) := by
          have h1 : w - (w + v) = -v := by abel
          rw [h1, norm_neg]
          exact lt_of_le_of_lt hvR (by exact_mod_cast (show R < L by omega))
        have hw_eq : w = w + v := move_inj y hdiff hsite_eq
        have hv0 : v = 0 := by
          have := congrArg (fun z => z - w) hw_eq
          simpa using this.symm
        exact hJ0 (hv0 ▸ hv)
      have hsite_step : p₂.1.1 = move p₁.1.1 v := (move_add y w v).symm
      have hp1D : dist (pos p₁.1.1) (pos x) ≤ ((2 * D : ℕ) : ℝ) := by
        calc dist (pos (move y w)) (pos x)
            ≤ dist (pos (move y w)) (pos y) + dist (pos y) (pos x) := dist_triangle _ _ _
          _ ≤ ‖w‖ + (D : ℝ) := add_le_add (dist_move_self_le y w) hy
          _ ≤ (M : ℝ) + (D : ℝ) := add_le_add hwM le_rfl
          _ ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast (show M + D ≤ 2 * D by omega)
      have hp2D : dist (pos p₂.1.1) (pos x) ≤ ((2 * D : ℕ) : ℝ) := by
        calc dist (pos (move y (w + v))) (pos x)
            ≤ dist (pos (move y (w + v))) (pos y) + dist (pos y) (pos x) := dist_triangle _ _ _
          _ ≤ ‖w + v‖ + (D : ℝ) := add_le_add (dist_move_self_le y (w + v)) hy
          _ ≤ (‖w‖ + ‖v‖) + (D : ℝ) := add_le_add (norm_add_le w v) le_rfl
          _ ≤ ((M : ℝ) + (R : ℝ)) + (D : ℝ) := add_le_add (add_le_add hwM hvR) le_rfl
          _ ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast (show M + R + D ≤ 2 * D by omega)
      have hadj := P.adj_holes_bound hp hr hh h2h hs hw_pos hw_le1 hw_min hlinks hx u
        hp_ne hv hsite_step hp1D hp2D hα0 hα1 hαh
      have he1 := P.energyAt_le_nearEnergy hp base hr hθ u x (2 * D) p₁ hp1D
      have he2 := P.energyAt_le_nearEnergy hp base hr hθ u x (2 * D) p₂ hp2D
      have hfac : 0 ≤ (2 * κ₁ / w_min) / α := by positivity
      have hsum_e : P.energyAt r (T / r) θ base u p₁ + P.energyAt r (T / r) θ base u p₂ ≤ 2 * E_near := by
        linarith
      rw [hY1, hY2]
      calc (u p₂ - u p₁) ^ 2
          = (u p₁ - u p₂) ^ 2 := by ring
        _ ≤ (2 * κ₁ / w_min) / α *
              (P.energyAt r (T / r) θ base u p₁ + P.energyAt r (T / r) θ base u p₂) := hadj
        _ ≤ (2 * κ₁ / w_min) / α * (2 * E_near) := mul_le_mul_of_nonneg_left hsum_e hfac
        _ = c_edge := by simp only [c_edge]; ring
    · exact hc_nonneg
  have hcube : HeisenbergDyson.Paths.cubeEnergy C.support H Y 0 M ≤
      ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M).card : ℝ) *
      (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * c_edge := by
    unfold HeisenbergDyson.Paths.cubeEnergy
    have h1 : ∀ w ∈ HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M,
        ∑ v ∈ C.support, ∑ c : B, ∑ c' : B,
          (if (w, c) ∈ H ∧ (w + v, c') ∈ H then (Y (w + v, c') - Y (w, c)) ^ 2 else 0) ≤
        (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * c_edge := by
      intro w hw
      calc ∑ v ∈ C.support, ∑ c : B, ∑ c' : B,
            (if (w, c) ∈ H ∧ (w + v, c') ∈ H then (Y (w + v, c') - Y (w, c)) ^ 2 else 0)
          ≤ ∑ _v ∈ C.support, ∑ _c : B, ∑ _c' : B, c_edge :=
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun c _ =>
              Finset.sum_le_sum fun c' _ => hedge w hw v hv c c'
        _ = (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * c_edge := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    calc ∑ w ∈ HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M,
          ∑ v ∈ C.support, ∑ c : B, ∑ c' : B,
            (if (w, c) ∈ H ∧ (w + v, c') ∈ H then (Y (w + v, c') - Y (w, c)) ^ 2 else 0)
        ≤ ∑ _w ∈ HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M,
          ((C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * c_edge) :=
          Finset.sum_le_sum h1
      _ = ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M).card : ℝ) *
          (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * c_edge := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hpo := hpoinc H 0 2 hblocked Y (z₁, b₁) (z₂, b₂) hsH htH hsNear htNear
  rw [hYs, hYt, hM_eq] at hpo
  have hK₀_nonneg : (0 : ℝ) ≤ 3 * (K₀ : ℝ) := by positivity
  calc (u i - u j) ^ 2
      ≤ 3 * (K₀ : ℝ) * HeisenbergDyson.Paths.cubeEnergy C.support H Y 0 M :=
        le_trans hpo (le_of_eq (by push_cast; ring))
    _ ≤ 3 * (K₀ : ℝ) * (((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M).card : ℝ) *
          (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * c_edge) :=
        mul_le_mul_of_nonneg_left hcube hK₀_nonneg
    _ = (3 * (K₀ : ℝ) * ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M).card : ℝ) *
          (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * (4 * κ₁ / w_min)) / α *
        P.nearEnergy r (T / r) θ base u x (2 * D) := by
        simp only [c_edge, E_near]
        ring

private lemma flag_mono {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r D₁ D₂ h : ℕ}
    {base : Fin (P.last r + 1) → Bool} {y : TorusSite (k + 1) L}
    (hD : D₁ ≤ D₂) (hf : P.Flag r base D₁ h y) : P.Flag r base D₂ h y := by
  rcases hf with ⟨t, htm, hta, h1 | h2 | ⟨t', hne, htm', ⟨w, hw, hwa⟩, hr1, hr2⟩⟩
  · exact ⟨t, htm, hta, Or.inl h1⟩
  · exact ⟨t, htm, hta, Or.inr (Or.inl h2)⟩
  · exact ⟨t, htm, hta,
      Or.inr (Or.inr ⟨t', hne, htm', ⟨w, hw.trans (Nat.cast_le.mpr hD), hwa⟩, hr1, hr2⟩)⟩

private lemma fine_zero_of_fine {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r M J D h : ℕ}
    {base : Fin (P.last r + 1) → Bool} {x y : TorusSite (k + 1) L}
    (hx : P.Fine r base M J (2 * D) h x) (hy : dist (pos y) (pos x) ≤ (D : ℝ)) :
    P.Fine r base M J 0 h y := by
  intro y' hy'
  have hy'x : dist (pos y') (pos x) ≤ ((2 * D : ℕ) : ℝ) := by
    have h0 : dist (pos y') (pos y) ≤ 0 := by simpa using hy'
    have htr := dist_triangle (pos y') (pos y) (pos x)
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    push_cast
    linarith
  obtain ⟨hT, hC, hF⟩ := hx y' hy'x
  exact ⟨hT, hC, fun hf => hF (P.flag_mono (Nat.zero_le _) hf)⟩

private lemma hole_to_center_bound {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ B_two : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r M J D h : ℕ}
    {base : Fin (P.last r + 1) → Bool} {x : TorusSite (k + 1) L}
    (hL : 3 ≤ L) (hM : 1 ≤ M) (hD : 1 ≤ D)
    (hx : P.Fine r base M J (2 * D) h x)
    (u : P.Hole r base → ℝ) (h_x i : P.Hole r base)
    (hhx : dist (pos h_x.1.1) (pos x) ≤ 1)
    (hi : dist (pos i.1.1) (pos x) ≤ (D : ℝ))
    (htwo : ∀ y : TorusSite (k + 1) L, dist (pos y) (pos x) ≤ (D : ℝ) →
      ∀ a b : P.Hole r base, dist (pos a.1.1) (pos y) ≤ 2 → dist (pos b.1.1) (pos y) ≤ 2 →
      (u a - u b) ^ 2 ≤ B_two) :
    (u i - u h_x) ^ 2 ≤ (D : ℝ) ^ 2 * B_two := by
  obtain ⟨z₀, hz₀_eq, hz₀_norm⟩ := exists_move x i.1.1
  have hz₀D : ‖z₀‖ ≤ (D : ℝ) := by rw [hz₀_norm]; exact hi
  let y : ℕ → TorusSite (k + 1) L := fun s => move x (shrink z₀ s)
  have hy_dist : ∀ s, dist (pos (y s)) (pos x) ≤ (D : ℝ) := fun s =>
    (dist_move_self_le x (shrink z₀ s)).trans (shrink_norm_le hz₀D s)
  have hy_step : ∀ s, dist (pos (y (s + 1))) (pos (y s)) ≤ 1 := fun s =>
    (dist_move_le x (shrink z₀ (s + 1)) (shrink z₀ s)).trans (shrink_step_norm_le z₀ s)
  have hex : ∀ s, ∃ a : P.Hole r base, dist (pos a.1.1) (pos (y s)) ≤ 1 := fun s =>
    P.exists_hole r hL hM (P.fine_zero_of_fine hx (hy_dist s))
  let pick : ℕ → P.Hole r base := fun s =>
    if s = 0 then i
    else if s = D then h_x
    else Classical.choose (hex s)
  have hpick0 : pick 0 = i := by simp [pick]
  have hpickD : pick D = h_x := by
    have hD0 : D ≠ 0 := by omega
    simp [pick, hD0]
  have hpick_dist : ∀ s, dist (pos (pick s).1.1) (pos (y s)) ≤ 1 := fun s => by
    dsimp [pick]
    split_ifs with h0 hEq
    · rw [h0]
      have hy0 : y 0 = i.1.1 := by dsimp [y]; rw [shrink_zero, hz₀_eq]
      rw [hy0, dist_self]
      norm_num
    · rw [hEq]
      have hyD : y D = x := by dsimp [y]; rw [shrink_end hz₀D, move_zero]
      rw [hyD]
      exact hhx
    · exact Classical.choose_spec (hex s)
  have hstep_sq : ∀ s ∈ Finset.range D, (u (pick s) - u (pick (s + 1))) ^ 2 ≤ B_two := by
    intro s _
    apply htwo (y s) (hy_dist s) (pick s) (pick (s + 1))
    · linarith [hpick_dist s]
    · linarith [dist_triangle (pos (pick (s + 1)).1.1) (pos (y (s + 1))) (pos (y s)),
        hpick_dist (s + 1), hy_step s]
  calc (u i - u h_x) ^ 2
      = (u (pick 0) - u (pick D)) ^ 2 := by rw [hpick0, hpickD]
    _ ≤ (D : ℝ) * ∑ s ∈ Finset.range D, (u (pick s) - u (pick (s + 1))) ^ 2 :=
        telescoping_sq_le (fun s => u (pick s)) D
    _ ≤ (D : ℝ) * ∑ _s ∈ Finset.range D, B_two :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_sq) (Nat.cast_nonneg D)
    _ = (D : ℝ) ^ 2 * B_two := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

end Helpers

/-- **Near a fine site** the values at the holes differ by at most the energy of the holes near it. The
number `M` depends on the coupling only. -/
theorem near_fine [Nonempty B] (m₀ : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) : ∃ M D₀ : ℕ, 1 ≤ M ∧ 1 ≤ D₀ ∧
    ∀ T : ℝ, 0 < T → ∀ D : ℕ, D₀ ≤ D → ∃ κ : ℝ, 1 ≤ κ ∧ ∀ (L : ℕ) [NeZero L] (w₀ : ℝ)
      (P : TorusRound C L B m₀ c₀ w₀) (r h J : ℕ), 8 * D ≤ L → 1 ≤ r → T ≤ r → 1 ≤ h → 2 * h ≤ r →
      ∀ (θ : ℝ), 0 ≤ θ ∧ θ < 1 → ∀ base : Fin (P.last r + 1) → Bool, P.Sane r (T / r) θ base →
      ∀ x : TorusSite (k + 1) L, P.Fine r base M J (2 * D) h x →
      ∀ (u : P.Hole r base → ℝ) (i j : P.Hole r base) (α : ℝ), dist (pos i.1.1) (pos x) ≤ D →
        dist (pos j.1.1) (pos x) ≤ D → 0 < α → α ≤ 1 → α ≤ h * (T / r) →
        (u i - u j) ^ 2 ≤ κ / α * P.nearEnergy r (T / r) θ base u x (2 * D) := by
  obtain ⟨hd, hsymm, hgen, hJ0, hJpos⟩ := coupling_props C
  obtain ⟨K₀, hK₀, hpoinc⟩ := HeisenbergDyson.Paths.local_poincare hd C.support hsymm hgen B
  obtain ⟨R, hR1, hR_bound⟩ := exists_support_radius C
  obtain ⟨w_min, hw_pos, hw_le1, hw_min⟩ := exists_w_min C (support_nonempty C hgen) hJpos
  refine ⟨2 + K₀, (2 + K₀) + R + 2, by omega, by omega, ?_⟩
  intro T hT D hD₀
  obtain ⟨κ₁, hκ₁, hlinks_all⟩ := links C B m₀ c₀ hc₀ T hT
  let M := 2 + K₀
  let K₂ : ℝ := 3 * (K₀ : ℝ) * ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) M).card : ℝ) *
    (C.support.card : ℝ) * ((Fintype.card B : ℝ) ^ 2) * (4 * κ₁ / w_min)
  refine ⟨max 1 (4 * (D : ℝ) ^ 2 * K₂), le_max_left _ _, ?_⟩
  intro L _ w₀ P r h J hL hr hTr hh h2h θ hθ base hs x hx u i j α hiD hjD hα0 hα1 hαh
  have hδ0 : 0 ≤ T / r := div_nonneg hT.le (Nat.cast_nonneg r)
  have hδ2 : T / r ≤ 2 := by
    have h1 : T / r ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < r by omega))).mpr hTr
    linarith
  have hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1 :=
    P.rate_unit r hc₀.le ⟨hδ0, hδ2⟩ ⟨hθ.1, hθ.2.le⟩
  have hlinks : ∀ (u' : P.Hole r base → ℝ) (a b : P.Hole r base)
      (A : Finset (Fin (P.last r + 1))) (α' : ℝ),
      a ≠ b → (∀ t ∈ A, P.Meet r hp base a.1 b.1 t.val) →
      0 < α' → α' ≤ 1 → α' ≤ ∑ t ∈ A, P.rate r (T / r) θ t →
      (u' a - u' b) ^ 2 ≤ κ₁ / α' *
        (P.energyAt r (T / r) θ base u' a + P.energyAt r (T / r) θ base u' b) :=
    fun u' a b => (hlinks_all L w₀ P r hr hTr θ hθ hp base hs u' a b).2
  have htwo : ∀ y : TorusSite (k + 1) L, dist (pos y) (pos x) ≤ (D : ℝ) →
      ∀ a b : P.Hole r base, dist (pos a.1.1) (pos y) ≤ 2 → dist (pos b.1.1) (pos y) ≤ 2 →
      (u a - u b) ^ 2 ≤ K₂ / α * P.nearEnergy r (T / r) θ base u x (2 * D) :=
    fun y hy a b ha hb =>
      P.two_holes_near_site hp rfl hR_bound hJ0 hpoinc (by omega) hL hr hh h2h hθ hs
        hw_pos hw_le1 hw_min hκ₁ hlinks hx u hy ha hb hα0 hα1 hαh
  have hL3 : 3 ≤ L := by omega
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by omega
  obtain ⟨h_x, hhx⟩ := P.exists_hole r hL3 hM1
    (P.fine_zero_of_fine hx (by rw [dist_self]; exact Nat.cast_nonneg D))
  have hi_hx := P.hole_to_center_bound hL3 hM1 hD1 hx u h_x i hhx hiD htwo
  have hj_hx := P.hole_to_center_bound hL3 hM1 hD1 hx u h_x j hhx hjD htwo
  have hE_nonneg : 0 ≤ P.nearEnergy r (T / r) θ base u x (2 * D) :=
    P.nearEnergy_nonneg hp base hr hθ u x (2 * D)
  have htri : (u i - u j) ^ 2 ≤ 2 * (u i - u h_x) ^ 2 + 2 * (u j - u h_x) ^ 2 := by
    nlinarith [sq_nonneg (u i + u j - 2 * u h_x)]
  have hbound : (u i - u j) ^ 2 ≤
      (4 * (D : ℝ) ^ 2 * K₂) / α * P.nearEnergy r (T / r) θ base u x (2 * D) := by
    calc (u i - u j) ^ 2
        ≤ 2 * (u i - u h_x) ^ 2 + 2 * (u j - u h_x) ^ 2 := htri
      _ ≤ 2 * ((D : ℝ) ^ 2 * (K₂ / α * P.nearEnergy r (T / r) θ base u x (2 * D))) +
          2 * ((D : ℝ) ^ 2 * (K₂ / α * P.nearEnergy r (T / r) θ base u x (2 * D))) := by
            linarith [hi_hx, hj_hx]
      _ = (4 * (D : ℝ) ^ 2 * K₂) / α * P.nearEnergy r (T / r) θ base u x (2 * D) := by ring
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right _ _) hα0.le) hE_nonneg)

end HeisenbergDyson.Torus.TorusRound
