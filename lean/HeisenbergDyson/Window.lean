-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.BlockSources
public import HeisenbergDyson.EnvRev
public import HeisenbergDyson.WalkTail
public import HeisenbergDyson.LocalPoincare
public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# A window with few exposed strands

The slots carry sites of `ℤ^d`, and every layer joins two slots at distance at most `rA`. If only few
exposed strands start near the strand `α` and none of them moves often, then the sources of `α` stay
near `α`, and a test function on the holes varies near `α` at most by the root of its local energy.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.MeshPair

namespace HeisenbergDyson

variable {d : ℕ} {V : Type} [Fintype V]

/-- The layers join slots at distance at most `rA`, and in each of the first `N` rounds of `Q` layers
the rates of the layers that lead from one site to another add up to at most `κ`. -/
structure Tame (E : Env V) (site : V → Fin d → ℤ) (rA : ℕ) (Q N : ℕ) (κ : ℝ) : Prop where
  step : ∀ l, ‖site (E.a l) - site (E.b l)‖ ≤ rA
  rate : ∀ r < N, ∀ u : Fin d → ℤ, (∑ i ∈ Finset.range Q,
    if (site (E.a (r * Q + i)) = u ∨ site (E.b (r * Q + i)) = u) ∧
      site (E.a (r * Q + i)) ≠ site (E.b (r * Q + i)) then E.p (r * Q + i) else 0) ≤ κ

/-- The number of times the strand of `α` moves to another site in the `m` layers after the cut
`c`. -/
def Env.marks (E : Env V) (site : V → Fin d → ℤ) (c m : ℕ) (α : V) : ℕ :=
  ((Finset.range m).filter fun i => E.Touch c i α ∧ E.coin (c + i) = true ∧
    site (E.a (c + i)) ≠ site (E.b (c + i))).card

/-- At the cut `c` fewer than `2 d` exposed strands lie at distance at most `R₁` from the site `u`,
and each strand that visits this ball in the next `n` layers moves at most `A` times in them. -/
def Few (E : Env V) (site : V → Fin d → ℤ) (c n : ℕ) (R₁ : ℝ) (A : ℕ) (u : Fin d → ℤ) : Prop :=
  (Finset.univ.filter fun o => o ∉ E.H c ∧ ‖site o - u‖ ≤ R₁).card < 2 * d ∧
    ∀ o, o ∉ E.H c → ∀ i ≤ n, ‖site (E.pos c i o) - u‖ ≤ R₁ → E.marks site c n o ≤ A

/-! ### The way of one strand -/

section Strand
omit [Fintype V]

private lemma move_cases (E : Env V) (t : ℕ) (x : V) :
    E.move t x = x ∨ E.move t x = Equiv.swap (E.a t) (E.b t) x := by
  unfold Env.move
  cases E.coin t
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma swap_site (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (t : ℕ) (x : V) :
    ‖site (Equiv.swap (E.a t) (E.b t) x) - site x‖ ≤ rA := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, norm_sub_rev]
    exact hE.step t
  · rw [h2]
    exact hE.step t
  · rw [sub_self, norm_zero]
    exact Nat.cast_nonneg _

private lemma move_site (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (t : ℕ) (x : V) : ‖site (E.move t x) - site x‖ ≤ rA := by
  rcases move_cases E t x with h | h
  · rw [h, sub_self, norm_zero]
    exact Nat.cast_nonneg _
  · rw [h]
    exact swap_site E site hE t x

/-- A layer without a mark leaves the strand at its site. -/
private lemma site_unmarked (E : Env V) (site : V → Fin d → ℤ) (c i : ℕ) (α : V)
    (h : ¬ (E.Touch c i α ∧ E.coin (c + i) = true ∧ site (E.a (c + i)) ≠ site (E.b (c + i)))) :
    site (E.move (c + i) (E.pos c i α)) = site (E.pos c i α) := by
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

private lemma marks_succ (E : Env V) (site : V → Fin d → ℤ) (c i : ℕ) (α : V) :
    E.marks site c (i + 1) α = E.marks site c i α +
      if E.Touch c i α ∧ E.coin (c + i) = true ∧ site (E.a (c + i)) ≠ site (E.b (c + i))
        then 1 else 0 := by
  unfold Env.marks
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma marks_mono (E : Env V) (site : V → Fin d → ℤ) (c : ℕ) (α : V) {i n : ℕ}
    (hi : i ≤ n) : E.marks site c i α ≤ E.marks site c n α :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hi))

private lemma pos_dist_self (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (c i : ℕ) (α : V) :
    ‖site (E.pos c i α) - site α‖ ≤ rA * E.marks site c i α := by
  induction i with
  | zero =>
    have h : E.pos c 0 α = α := rfl
    rw [h, sub_self, norm_zero]
    positivity
  | succ i ih =>
    rw [marks_succ, E.pos_succ]
    split_ifs with h
    · have h1 := move_site E site hE (c + i) (E.pos c i α)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (site (E.move (c + i) (E.pos c i α)))
        (site (E.pos c i α)) (site α)
      push_cast
      rw [mul_add, mul_one]
      linarith
    · rw [site_unmarked E site c i α h, Nat.add_zero]
      exact ih

end Strand

/-- A strand moves at most `rA` with each of its marks. -/
theorem pos_dist (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (c n : ℕ) (α : V) {i : ℕ} (hi : i ≤ n) :
    ‖site (E.pos c i α) - site α‖ ≤ rA * E.marks site c n α := by
  refine (pos_dist_self E site hE c i α).trans ?_
  have h := marks_mono E site c α hi
  gcongr

/-- An exposed strand that is near `u` during the window starts near `u` and has few marks. -/
private lemma few_visit (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) {c n A : ℕ} {R₁ R₂ : ℝ} {u : Fin d → ℤ}
    (hfew : Few E site c n R₁ A u) (hR : R₂ + rA * A ≤ R₁) {i : ℕ} (hi : i ≤ n) {v : V}
    (hv : v ∉ E.H (c + i)) (hvu : ‖site v - u‖ ≤ R₂) :
    (E.pos c i).symm v ∉ E.H c ∧ ‖site ((E.pos c i).symm v) - u‖ ≤ R₁ ∧
      E.marks site c n ((E.pos c i).symm v) ≤ A := by
  set o := (E.pos c i).symm v with ho
  have hov : E.pos c i o = v := Equiv.apply_symm_apply _ _
  have hoH : o ∉ E.H c := by
    rw [← E.pos_mem c i, hov]
    exact hv
  have h0 : (0 : ℝ) ≤ rA * A := by positivity
  have hmarks : E.marks site c n o ≤ A := hfew.2 o hoH i hi (by rw [hov]; linarith)
  refine ⟨hoH, ?_, hmarks⟩
  have h1 := pos_dist E site hE c n o hi
  rw [hov, norm_sub_rev] at h1
  have h2 : (rA : ℝ) * E.marks site c n o ≤ rA * A := by gcongr
  have h3 := norm_sub_le_norm_sub_add_norm_sub (site o) (site v) u
  linarith

/-- Until the end of the window fewer than `2 d` exposed strands are near `u`. -/
theorem few_later (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) {c n A : ℕ} {R₁ R₂ : ℝ} {u : Fin d → ℤ}
    (hfew : Few E site c n R₁ A u) (hR : R₂ + rA * A ≤ R₁) {i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter fun o => o ∉ E.H (c + i) ∧ ‖site o - u‖ ≤ R₂).card < 2 * d := by
  refine lt_of_le_of_lt ?_ hfew.1
  apply Finset.card_le_card_of_injOn (fun o => (E.pos c i).symm o)
  · intro o ho
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp ho)).2
    have h1 := few_visit E site hE hfew hR hi h.1 h.2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2.1⟩)
  · exact fun x _ y _ h => (E.pos c i).symm.injective h

/-! ### The matrices of the walk, completed on the exposed slots -/

/-- The matrix of the layer `t`; an exposed slot is carried along its strand, so that no mass is lost
there. -/
private def fill (E : Env V) (t : ℕ) : Matrix V V ℝ := fun x z =>
  if z ∈ E.H t then E.K t x z else if x = E.move t z then 1 else 0

private lemma fill_nonneg (E : Env V) (t : ℕ) (x z : V) : 0 ≤ fill E t x z := by
  unfold fill
  split_ifs
  exacts [(E.K_sub t).nonneg x z, zero_le_one, le_rfl]

private lemma fill_col_exposed (E : Env V) {t : ℕ} {z : V} (hz : z ∉ E.H t) :
    ∑ x, fill E t x z = 1 := by
  simp only [fill, ite_eq_right hz, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma fill_col (E : Env V) (t : ℕ) (z : V) : ∑ x, fill E t x z ≤ 1 := by
  by_cases hz : z ∈ E.H t
  · simp only [fill, ite_eq_left hz]
    exact (E.K_sub t).col z
  · exact (fill_col_exposed E hz).le

omit [Fintype V] in
private lemma killed_zero (D D' : Set V) (σ : Equiv.Perm V) {x z : V} (h : x ≠ σ z) :
    killedBetween D D' σ x z = 0 :=
  ite_eq_right fun h1 => h h1.2.2

private lemma killed_col (D D' : Set V) (σ : Equiv.Perm V) {z : V} (hz : z ∈ D) (hσ : σ z ∈ D') :
    ∑ x, killedBetween D D' σ x z = 1 := by
  rw [Finset.sum_eq_single (σ z)]
  · exact ite_eq_left ⟨hz, hσ, rfl⟩
  · intro x _ hx
    exact killed_zero D D' σ hx
  · simp

omit [Fintype V] in
private lemma fill_supp (E : Env V) (t : ℕ) (x z : V) (h : fill E t x z ≠ 0) :
    x = z ∨ (x = E.a t ∧ z = E.b t) ∨ (x = E.b t ∧ z = E.a t) := by
  have h1 : x = z ∨ x = Equiv.swap (E.a t) (E.b t) z := by
    by_contra! hne
    apply h
    have hmove : x ≠ E.move t z := by
      rcases move_cases E t z with h2 | h2 <;> rw [h2]
      exacts [hne.1, hne.2]
    unfold fill
    rw [ite_eq_right hmove]
    split_ifs with hz
    · unfold Env.K residualBetween
      split_ifs with hr hc
      · exact killed_zero _ _ _ hne.2
      · exact killed_zero _ _ _ hne.1
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, killed_zero _ _ _ hne.2,
          killed_zero _ _ 1 hne.1, smul_zero, smul_zero, add_zero]
    · rfl
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · rw [Equiv.swap_apply_def] at h1
    split_ifs at h1 with h2 h3
    exacts [Or.inr (Or.inr ⟨h1, h2⟩), Or.inr (Or.inl ⟨h1, h3⟩), Or.inl h1]

omit [Fintype V] in
/-- A layer that does not carry an exposed strand moves mass at most with its rate. -/
private lemma fill_free (E : Env V) {t : ℕ} {x z : V} (hxz : x ≠ z) (hz : z = E.a t ∨ z = E.b t)
    (hfree : (E.a t ∉ E.H t ∨ E.b t ∉ E.H t) → E.coin t = false) : fill E t x z ≤ E.p t := by
  have hp := (E.unit t).1
  unfold fill
  by_cases hr : E.a t ∉ E.H t ∨ E.b t ∉ E.H t
  · have hc := hfree hr
    have hmove : x ≠ E.move t z := by
      unfold Env.move
      rw [hc]
      exact hxz
    rw [ite_eq_right hmove]
    split_ifs
    · unfold Env.K residualBetween
      rw [ite_eq_left hr, hc, killed_zero _ _ _ hxz]
      exact hp
    · exact hp
  · have hzH : z ∈ E.H t := by
      push Not at hr
      rcases hz with h | h <;> rw [h]
      exacts [hr.1, hr.2]
    rw [ite_eq_left hzH]
    unfold Env.K residualBetween
    rw [ite_eq_right hr, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      killed_zero _ _ 1 hxz, smul_zero, zero_add, smul_eq_mul]
    refine mul_le_of_le_one_right hp ?_
    unfold killedBetween
    split_ifs
    exacts [le_rfl, zero_le_one]

/-- No mass is lost at a slot that lies in `I` with its partner. -/
private lemma fill_cons (E : Env V) {t : ℕ} {z : V} (hz : z ∈ E.I)
    (hz' : Equiv.swap (E.a t) (E.b t) z ∈ E.I) : ∑ x, fill E t x z = 1 := by
  by_cases hzH : z ∈ E.H t
  · simp only [fill, ite_eq_left hzH]
    have hmem : E.move t z ∈ E.H (t + 1) := by
      rw [E.mem_next, E.move_move]
      exact hzH
    unfold Env.K residualBetween
    by_cases hr : E.a t ∉ E.H t ∨ E.b t ∉ E.H t
    · simp only [ite_eq_left hr]
      refine killed_col _ _ _ ⟨hzH, hz⟩ ⟨hmem, ?_⟩
      change E.move t z ∈ E.I
      rcases move_cases E t z with h | h <;> rw [h]
      exacts [hz, hz']
    · simp only [ite_eq_right hr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      push Not at hr
      have hswap : ∀ w ∈ E.H t, Equiv.swap (E.a t) (E.b t) w ∈ E.H t := by
        intro w hw
        rw [Equiv.swap_apply_def]
        split_ifs
        exacts [hr.2, hr.1, hw]
      have hstay : ∀ w ∈ E.H t, w ∈ E.H (t + 1) := by
        intro w hw
        rw [E.mem_next]
        rcases move_cases E t w with h | h <;> rw [h]
        exacts [hw, hswap w hw]
      have h1 := killed_col (E.H t ∩ E.I) (E.H (t + 1) ∩ E.I) 1 ⟨hzH, hz⟩ ⟨hstay z hzH, hz⟩
      have h2 := killed_col (E.H t ∩ E.I) (E.H (t + 1) ∩ E.I) (Equiv.swap (E.a t) (E.b t))
        ⟨hzH, hz⟩ ⟨hstay _ (hswap z hzH), hz'⟩
      rw [h1, h2]
      ring
  · exact fill_col_exposed E hzH

/-- From a hole the completed matrices carry the same mass as the true ones. -/
private lemma prod_fill (E : Env V) (s : ℕ) {y : V} (hy : y ∈ E.H s) (k : ℕ) (x : V) :
    WalkTail.prod (fun l => fill E (s + l)) k x y = E.T s k x y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [E.T_succ]
    change ((fill E (s + k)) * WalkTail.prod (fun l => fill E (s + l)) k) x y = _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih z]
    by_cases hz : z ∈ E.H (s + k)
    · rw [fill, ite_eq_left hz]
    · have h0 : E.T s k z y = 0 := by
        cases k with
        | zero =>
          rw [E.T_zero, Matrix.one_apply_ne]
          rintro rfl
          exact hz hy
        | succ k =>
          rw [E.T_succ, Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro w _
          have h1 : E.K (s + k) z w = 0 := E.K_support fun h => hz h.1
          rw [h1, zero_mul]
      rw [h0, mul_zero, mul_zero]

/-! ### The forced layers near `u` -/

/-- The layers near `u` in which an exposed strand goes to another site are few. -/
private lemma forced_card (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) {c n A : ℕ} {R₁ B : ℝ} {u : Fin d → ℤ}
    (hfew : Few E site c n R₁ A u) (hB : B + rA + rA * A ≤ R₁) (j : ℕ) (F : Finset ℕ)
    (hF : ∀ l ∈ F, j + l < n ∧ E.coin (c + (j + l)) = true ∧
      (E.a (c + (j + l)) ∉ E.H (c + (j + l)) ∨ E.b (c + (j + l)) ∉ E.H (c + (j + l))) ∧
      site (E.a (c + (j + l))) ≠ site (E.b (c + (j + l))) ∧
      (‖site (E.a (c + (j + l))) - u‖ ≤ B ∨ ‖site (E.b (c + (j + l))) - u‖ ≤ B)) :
    F.card ≤ 2 * d * A := by
  have : Nonempty V := ⟨E.a 0⟩
  have hex : ∀ l, ∃ o, l ∈ F → (o ∉ E.H c ∧ ‖site o - u‖ ≤ R₁ ∧ E.marks site c n o ≤ A) ∧
      E.Touch c (j + l) o := by
    intro l
    by_cases hl : l ∈ F
    · obtain ⟨hn, -, hH, -, hd⟩ := hF l hl
      have hs := hE.step (c + (j + l))
      have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
      have h1 := norm_sub_le_norm_sub_add_norm_sub (site (E.a (c + (j + l))))
        (site (E.b (c + (j + l)))) u
      have h2 := norm_sub_le_norm_sub_add_norm_sub (site (E.b (c + (j + l))))
        (site (E.a (c + (j + l)))) u
      rw [norm_sub_rev (site (E.b (c + (j + l)))) (site (E.a (c + (j + l))))] at h2
      rcases hH with hH | hH
      · refine ⟨_, fun _ => ⟨few_visit E site hE hfew hB hn.le hH ?_,
          Or.inl (Equiv.apply_symm_apply _ _)⟩⟩
        rcases hd with hd | hd <;> linarith
      · refine ⟨_, fun _ => ⟨few_visit E site hE hfew hB hn.le hH ?_,
          Or.inr (Equiv.apply_symm_apply _ _)⟩⟩
        rcases hd with hd | hd <;> linarith
    · exact ⟨E.a 0, fun h => absurd h hl⟩
  choose f hf using hex
  have hcard := Finset.card_le_mul_card_image_of_maps_to (s := F) (f := f)
    (t := Finset.univ.filter fun o => o ∉ E.H c ∧ ‖site o - u‖ ≤ R₁)
    (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf l hl).1.1, (hf l hl).1.2.1⟩) A
    (by
      intro o ho
      by_cases hne : (F.filter fun l => f l = o).Nonempty
      · obtain ⟨l₀, hl₀⟩ := hne
        rw [Finset.mem_filter] at hl₀
        refine le_trans ?_ (hl₀.2 ▸ (hf l₀ hl₀.1).1.2.2)
        apply Finset.card_le_card_of_injOn (fun l => j + l)
        · intro l hl
          obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
          obtain ⟨hn, hc, -, hs, -⟩ := hF l hl1
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hn, hl2 ▸ (hf l hl1).2, hc, hs⟩)
        · exact fun x _ y _ h => Nat.add_left_cancel h
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _)
  calc F.card ≤ A * _ := hcard
    _ ≤ A * (2 * d) := Nat.mul_le_mul_left _ hfew.1.le
    _ = 2 * d * A := Nat.mul_comm _ _

/-! ### The rate that a site still meets -/

section Load
omit [Fintype V]

/-- The rate of the layer `t` if it leads from the site `v` to another site or back. -/
private def lead (E : Env V) (site : V → Fin d → ℤ) (t : ℕ) (v : Fin d → ℤ) : ℝ :=
  if (site (E.a t) = v ∨ site (E.b t) = v) ∧ site (E.a t) ≠ site (E.b t) then E.p t else 0

/-- `κ` for each of the later rounds before the round `R`, and the rates at `v` in the rest of the
present round. -/
private def load (E : Env V) (site : V → Fin d → ℤ) (κ : ℝ) (Q R t : ℕ) (v : Fin d → ℤ) : ℝ :=
  if t < R * Q then κ * ((R - 1 - t / Q : ℕ) : ℝ) +
    ∑ i ∈ Finset.Ico (t % Q) Q, lead E site (t / Q * Q + i) v else 0

private lemma lead_nonneg (E : Env V) (site : V → Fin d → ℤ) (t : ℕ) (v : Fin d → ℤ) :
    0 ≤ lead E site t v := by
  unfold lead
  split_ifs
  exacts [(E.unit t).1, le_rfl]

private lemma lead_sum_nonneg (E : Env V) (site : V → Fin d → ℤ) (S : Finset ℕ) (k : ℕ)
    (v : Fin d → ℤ) : 0 ≤ ∑ i ∈ S, lead E site (k + i) v :=
  Finset.sum_nonneg fun _ _ => lead_nonneg E site _ v

private lemma lead_sum_le (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) {r : ℕ} (hr : r < N) (q : ℕ) (v : Fin d → ℤ) :
    ∑ i ∈ Finset.Ico q Q, lead E site (r * Q + i) v ≤ κ := by
  refine le_trans ?_ (hE.rate r hr v)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  · intro i _ _
    exact lead_nonneg E site _ v

private lemma load_eq (E : Env V) (site : V → Fin d → ℤ) (κ : ℝ) {Q R r q : ℕ} (hr : r < R)
    (hq : q < Q) (v : Fin d → ℤ) : load E site κ Q R (r * Q + q) v =
      κ * ((R - 1 - r : ℕ) : ℝ) + ∑ i ∈ Finset.Ico q Q, lead E site (r * Q + i) v := by
  have hQ : 0 < Q := by omega
  have h1 : (r * Q + q) / Q = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hq, Nat.zero_add]
  have h2 : (r * Q + q) % Q = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have h3 : r * Q + q < R * Q := by
    calc r * Q + q < r * Q + Q := by omega
      _ = (r + 1) * Q := by ring
      _ ≤ R * Q := Nat.mul_le_mul_right _ hr
  unfold load
  rw [ite_eq_left h3, h1, h2]

private lemma load_nonneg (E : Env V) (site : V → Fin d → ℤ) {κ : ℝ} (hκ : 0 ≤ κ) (Q R t : ℕ)
    (v : Fin d → ℤ) : 0 ≤ load E site κ Q R t v := by
  unfold load
  split_ifs
  · have := lead_sum_nonneg E site (Finset.Ico (t % Q) Q) (t / Q * Q) v
    positivity
  · exact le_rfl

/-- In each layer the load at `v` drops at least by the rate that this layer has at `v`. -/
private lemma load_step (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (hκ : 0 ≤ κ) (hQ : 0 < Q) {R t : ℕ} (hR : R ≤ N)
    (ht : t < R * Q) (v : Fin d → ℤ) :
    load E site κ Q R (t + 1) v + lead E site t v ≤ load E site κ Q R t v := by
  obtain ⟨r, q, hq, rfl⟩ : ∃ r q, q < Q ∧ t = r * Q + q :=
    ⟨t / Q, t % Q, Nat.mod_lt _ hQ, (Nat.div_add_mod' t Q).symm⟩
  have hr : r < R := by
    by_contra! h
    have := Nat.mul_le_mul_right Q h
    omega
  rw [load_eq E site κ hr hq, Finset.sum_eq_sum_Ico_succ_bot hq]
  by_cases hq1 : q + 1 < Q
  · rw [add_assoc (r * Q) q 1, load_eq E site κ hr hq1]
    linarith
  · have ht1 : r * Q + q + 1 = (r + 1) * Q + 0 := by
      have : q + 1 = Q := by omega
      calc r * Q + q + 1 = r * Q + (q + 1) := by ring
        _ = (r + 1) * Q + 0 := by rw [this]; ring
    have h0 := lead_sum_nonneg E site (Finset.Ico (q + 1) Q) (r * Q) v
    rw [ht1]
    by_cases hr1 : r + 1 < R
    · rw [load_eq E site κ hr1 hQ]
      have h1 := lead_sum_le E site hE (lt_of_lt_of_le hr1 hR) 0 v
      have h2 : R - 1 - r = (R - 1 - (r + 1)) + 1 := by omega
      rw [h2]
      push_cast
      rw [mul_add, mul_one]
      linarith
    · have h1 : load E site κ Q R ((r + 1) * Q + 0) v = 0 := by
        unfold load
        rw [ite_eq_right]
        have := Nat.mul_le_mul_right Q (not_lt.mp hr1)
        omega
      have h2 : 0 ≤ κ * ((R - 1 - r : ℕ) : ℝ) := by positivity
      rw [h1]
      linarith

private lemma load_join (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (hκ : 0 ≤ κ) (hQ : 0 < Q) {R : ℕ} (hR : R ≤ N) (t : ℕ)
    (v w : Fin d → ℤ) : |load E site κ Q R t v - load E site κ Q R t w| ≤ κ := by
  unfold load
  split_ifs with ht
  · have hr : t / Q < N := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hQ).mpr ht) hR
    have h1 := lead_sum_le E site hE hr (t % Q) v
    have h2 := lead_sum_le E site hE hr (t % Q) w
    have h3 := lead_sum_nonneg E site (Finset.Ico (t % Q) Q) (t / Q * Q) v
    have h4 := lead_sum_nonneg E site (Finset.Ico (t % Q) Q) (t / Q * Q) w
    rw [abs_le]
    constructor <;> linarith
  · rw [sub_self, abs_zero]
    exact hκ

private lemma load_max (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ}
    (hE : Tame E site rA Q N κ) (hκ : 0 ≤ κ) (hQ : 0 < Q) {r₀ n' : ℕ} (hN : r₀ + n' ≤ N) (j : ℕ)
    (v : Fin d → ℤ) : load E site κ Q (r₀ + n') (r₀ * Q + j) v ≤ κ * (n' + 1) := by
  unfold load
  split_ifs with ht
  · have hr : (r₀ * Q + j) / Q < N := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hQ).mpr ht) hN
    have h1 := lead_sum_le E site hE hr ((r₀ * Q + j) % Q) v
    have h2 : r₀ ≤ (r₀ * Q + j) / Q :=
      (Nat.le_div_iff_mul_le hQ).mpr (Nat.le_add_right _ _)
    have h3 : ((r₀ + n' - 1 - (r₀ * Q + j) / Q : ℕ) : ℝ) ≤ n' := by
      exact_mod_cast (by omega : r₀ + n' - 1 - (r₀ * Q + j) / Q ≤ n')
    have h4 := mul_le_mul_of_nonneg_left h3 hκ
    rw [mul_add, mul_one]
    linarith
  · positivity

end Load

/-! ### The walk -/

private lemma start_near (E : Env V) (site : V → Fin d → ℤ) (s : ℕ) {B : ℝ} {u : Fin d → ℤ}
    {y : V} (hyu : ‖site y - u‖ ≤ B) :
    (∑ x, if B < ‖site x - u‖ then E.T s 0 x y else 0) + (1 - ∑ x, E.T s 0 x y) = 0 := by
  have h1 : ∀ x, x ≠ y → E.T s 0 x y = 0 := by
    intro x hx
    rw [E.T_zero, Matrix.one_apply_ne hx]
  have h2 : ∑ x, E.T s 0 x y = 1 := by
    rw [Finset.sum_eq_single y (fun x _ hx => h1 x hx) (by simp), E.T_zero, Matrix.one_apply_eq]
  rw [h2, sub_self, add_zero]
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with h
  · apply h1
    rintro rfl
    exact absurd hyu (not_le.mpr h)
  · rfl

/-- **A walk that starts near `u` stays near `u`.** The window starts at the round `r₀` and ends
before the round `r₀ + n'`. The walk starts at the hole `y` at the cut `r₀ * Q + j`. The mass that is
far from `u` at the end of the window, together with the lost mass, is exponentially small. -/
theorem walk_near (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ} (hrA : 1 ≤ rA)
    (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hE : Tame E site rA Q N κ) {r₀ n' n A M : ℕ}
    (hn : n ≤ n' * Q) (hN : r₀ + n' ≤ N) {u : Fin d → ℤ} {R₁ : ℝ}
    (hR₁ : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁) (hfew : Few E site (r₀ * Q) n R₁ A u)
    (hAM : A + 1 ≤ M) (hI : ∀ x, ‖site x - u‖ ≤ R₁ → x ∈ E.I) {j : ℕ} (hj : j ≤ n) {y : V}
    (hy : y ∈ E.H (r₀ * Q + j)) (hyu : ‖site y - u‖ ≤ rA * (A + 1)) :
    (∑ x, if (rA : ℝ) * M < ‖site x - u‖ then E.T (r₀ * Q + j) (n - j) x y else 0) +
      (1 - ∑ x, E.T (r₀ * Q + j) (n - j) x y) ≤
        Real.exp (4 * d * A + 8 * (κ * (n' + 1)) + A + 1 - M) := by
  have hrA0 : (0 : ℝ) < rA := by exact_mod_cast hrA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hAM' : (A : ℝ) + 1 ≤ M := by exact_mod_cast hAM
  rcases Nat.eq_zero_or_pos n' with h0 | hn'
  · -- without layers the walk is still at `y`
    have hnj : n - j = 0 := by
      rw [h0, Nat.zero_mul] at hn
      omega
    refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    rw [hnj]
    exact start_near E site _ (hyu.trans (by gcongr))
  have hκ0 : 0 ≤ κ := by
    have h1 := lead_sum_le E site hE (show r₀ < N by omega) 0 u
    exact (lead_sum_nonneg E site _ _ u).trans h1
  have hnQ : ∀ l < n - j, r₀ * Q + j + l < (r₀ + n') * Q := by
    intro l hl
    rw [Nat.add_mul]
    omega
  have hin : ∀ x, ‖site x - u‖ / rA - (A + 1) < (M : ℝ) - (A + 1) → ‖site x - u‖ < rA * M := by
    intro x hx
    have h1 : ‖site x - u‖ / rA < M := by linarith
    rwa [div_lt_iff₀ hrA0, mul_comm] at h1
  have hB : (rA : ℝ) * M + rA + rA * A ≤ R₁ := by nlinarith
  have hbound := WalkTail.exit_bound (n - j) (fun l => fill E (r₀ * Q + j + l))
    (fun l => E.a (r₀ * Q + j + l)) (fun l => E.b (r₀ * Q + j + l))
    (fun l => E.p (r₀ * Q + j + l))
    (fun l => E.coin (r₀ * Q + j + l) = true ∧
      (E.a (r₀ * Q + j + l) ∉ E.H (r₀ * Q + j + l) ∨ E.b (r₀ * Q + j + l) ∉ E.H (r₀ * Q + j + l)) ∧
      site (E.a (r₀ * Q + j + l)) ≠ site (E.b (r₀ * Q + j + l)))
    (fun l => site (E.a (r₀ * Q + j + l)) = site (E.b (r₀ * Q + j + l)))
    (fun x => ‖site x - u‖ / rA - (A + 1)) (M - (A + 1)) (2 * d * A)
    (fun l x => load E site κ Q (r₀ + n') (r₀ * Q + j + l) (site x)) (κ * (n' + 1)) y
    (fun l => fill_nonneg E _) (fun l => fill_col E _) (fun l => fill_supp E _)
    (by
      intro l _ z hz
      have h1 := hin z hz
      have h2 := swap_site E site hE (r₀ * Q + j + l) z
      have h3 := norm_sub_le_norm_sub_add_norm_sub
        (site (Equiv.swap (E.a (r₀ * Q + j + l)) (E.b (r₀ * Q + j + l)) z)) (site z) u
      have h4 : (0 : ℝ) ≤ rA * A := by positivity
      exact fill_cons E (hI z (by linarith)) (hI _ (by linarith)))
    (by
      intro l _ hforced hstill hab
      have hfree : (E.a (r₀ * Q + j + l) ∉ E.H (r₀ * Q + j + l) ∨
          E.b (r₀ * Q + j + l) ∉ E.H (r₀ * Q + j + l)) → E.coin (r₀ * Q + j + l) = false := by
        intro hr
        by_contra hc
        exact hforced ⟨by simpa using hc, hr, hstill⟩
      exact ⟨fill_free E hab (Or.inr rfl) hfree, fill_free E hab.symm (Or.inl rfl) hfree⟩)
    (fun l => (E.unit _).1)
    (by
      intro l
      have h1 : ‖site (E.a (r₀ * Q + j + l)) - u‖ / rA - (A + 1) -
          (‖site (E.b (r₀ * Q + j + l)) - u‖ / rA - (A + 1)) =
          (‖site (E.a (r₀ * Q + j + l)) - u‖ - ‖site (E.b (r₀ * Q + j + l)) - u‖) / rA := by ring
      change |_ - _| ≤ (1 : ℝ)
      rw [h1, abs_div, abs_of_pos hrA0, div_le_one hrA0]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact hE.step _)
    (by
      intro l _ hs
      exact ⟨by rw [hs], by rw [hs]⟩)
    (by
      apply forced_card E site hE hfew hB j
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      obtain ⟨hl1, ⟨hc, hr, hs⟩, hd⟩ := hl
      rw [← Nat.add_assoc]
      exact ⟨by omega, hc, hr, hs, hd.imp (fun h => (hin _ h).le) (fun h => (hin _ h).le)⟩)
    (fun l x => load_nonneg E site hκ0 _ _ _ _)
    (fun x => load_max E site hE hκ0 hQ hN j _)
    (by
      intro l hl x
      have h1 := load_step E site hE hκ0 hQ hN (hnQ l hl) (site x)
      have h2 := lead_nonneg E site (r₀ * Q + j + l) (site x)
      change load E site κ Q (r₀ + n') (r₀ * Q + j + l + 1) (site x) ≤ _
      linarith)
    (by
      intro l hl _ _ hstill
      have h1 := load_step E site hE hκ0 hQ hN (hnQ l hl) (site (E.a (r₀ * Q + j + l)))
      have h2 := load_step E site hE hκ0 hQ hN (hnQ l hl) (site (E.b (r₀ * Q + j + l)))
      rw [lead, ite_eq_left ⟨Or.inl rfl, hstill⟩] at h1
      rw [lead, ite_eq_left ⟨Or.inr rfl, hstill⟩] at h2
      exact ⟨h1, h2⟩)
    (fun l _ => (load_join E site hE hκ0 hQ hN _ _ _).trans hκ)
    (by
      have h1 : ‖site y - u‖ / rA ≤ A + 1 := by rwa [div_le_iff₀ hrA0, mul_comm]
      linarith)
    (by linarith)
  simp only [prod_fill E _ hy] at hbound
  refine le_trans ?_ (hbound.trans (le_of_eq ?_))
  · refine add_le_add (Finset.sum_le_sum fun x _ => ?_) le_rfl
    have hT := (E.T_sub (r₀ * Q + j) (n - j)).nonneg x y
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have h3 : (M : ℝ) ≤ ‖site x - u‖ / rA := by
        rw [le_div_iff₀ hrA0, mul_comm]
        exact h1.le
      linarith
    · exact hT
    · exact le_rfl
  · congr 1
    push_cast
    ring

/-- **The sources of a strand stay near the strand.** The window starts at the round `r₀` and ends
before the round `r₀ + n'`. -/
theorem stays_near (E : Env V) (site : V → Fin d → ℤ) {rA Q N : ℕ} {κ : ℝ} (hrA : 1 ≤ rA)
    (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hE : Tame E site rA Q N κ) (φ : ℕ → V → ℝ)
    {r₀ n' m n A M : ℕ} (hmn : m ≤ n) (hn : n ≤ n' * Q) (hN : r₀ + n' ≤ N) {α : V} {R₁ : ℝ}
    (hR₁ : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁) (hfew : Few E site (r₀ * Q) n R₁ A (site α))
    (hAM : A + 1 ≤ M) (hI : ∀ x, ‖site x - site α‖ ≤ R₁ → x ∈ E.I) :
    E.Stays φ (r₀ * Q) m n α (fun x => (rA : ℝ) * M < ‖site x - site α‖)
      (Real.exp (4 * d * A + 8 * (κ * (n' + 1)) + A + 1 - M)) := by
  intro i him y hy
  have hα : α ∉ E.H (r₀ * Q) ∧ E.Touch (r₀ * Q) i α := by
    by_contra h
    exact hy (ite_eq_right h)
  have hsrc : E.source φ (r₀ * Q + i) y ≠ 0 := by
    intro h
    exact hy (by rw [Env.strandSource, ite_eq_left hα, h])
  have hyH : y ∈ E.H (r₀ * Q + i + 1) := by
    by_contra h
    exact hsrc (E.source_support _ fun h1 => h h1.1)
  have hyeq : y = Equiv.swap (E.a (r₀ * Q + i)) (E.b (r₀ * Q + i)) (E.pos (r₀ * Q) (i + 1) α) := by
    by_contra h
    rw [E.source_eq φ _ i α hα.1 hα.2] at hsrc
    exact hsrc (ite_eq_right fun h1 => h h1.2.1)
  have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
  have hR0 : 0 ≤ R₁ := le_trans (by positivity) hR₁
  have hmarks : E.marks site (r₀ * Q) n α ≤ A := by
    apply hfew.2 α hα.1 0 (Nat.zero_le _)
    have h : E.pos (r₀ * Q) 0 α = α := rfl
    rw [h, sub_self, norm_zero]
    exact hR0
  have hyu : ‖site y - site α‖ ≤ rA * (A + 1) := by
    have h1 := pos_dist E site hE (r₀ * Q) n α (show i + 1 ≤ n by omega)
    have h2 := swap_site E site hE (r₀ * Q + i) (E.pos (r₀ * Q) (i + 1) α)
    rw [← hyeq] at h2
    have h3 : (rA : ℝ) * E.marks site (r₀ * Q) n α ≤ rA * A := by gcongr
    have h4 := norm_sub_le_norm_sub_add_norm_sub (site y) (site (E.pos (r₀ * Q) (i + 1) α))
      (site α)
    rw [mul_add, mul_one]
    linarith
  exact walk_near E site hrA hQ hκ hE hn hN hR₁ hfew hAM hI (show i + 1 ≤ n by omega) hyH hyu

end HeisenbergDyson
