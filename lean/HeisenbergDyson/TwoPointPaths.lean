-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.FieldIdentity

/-!
# Colorings with two changes on the strands of a permutation

A coloring that changes at the points `i` and `j` exists only if `j` is met from `i` before a pin. The
number of these colorings is a power of two, and the same condition is an off-diagonal minor of the
killed permutation matrix.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Field

open private stopped cycle_of_walk_none escapes_of_pow mem_iff_of_sameCycle from
  HeisenbergDyson.FieldIdentity

section Walks

variable {Q : Type*}

lemma walk_succ_right (f : Q → Option Q) (n : ℕ) (x : Q) :
    walk f (n + 1) x = (walk f n x).bind f := by
  rw [walk_add]
  congr 1
  funext y
  cases h : f y <;> simp [walk, h]

/-- The last step of a walk. -/
lemma walk_last {f : Q → Option Q} {n : ℕ} {x y : Q} (h : walk f (n + 1) x = some y) :
    ∃ z, walk f n x = some z ∧ f z = some y := by
  rw [walk_succ_right] at h
  cases hz : walk f n x with
  | none => simp [hz] at h
  | some z => exact ⟨z, rfl, by simpa [hz] using h⟩

/-- A walk that returns to its start never stops. -/
lemma walk_loop {f : Q → Option Q} {m : ℕ} {x : Q} (h : walk f (m + 1) x = some x) (n : ℕ) :
    walk f n x ≠ none := by
  have hk (k : ℕ) : walk f (k * (m + 1)) x = some x := by
    induction k with
    | zero => simp [walk]
    | succ k ih => rw [Nat.succ_mul, walk_add, ih]; exact h
  intro hn
  have := walk_eq_none_of_le f (Nat.le_mul_of_pos_right n (Nat.succ_pos m)) hn
  rw [hk n] at this
  exact Option.some_ne_none _ this

/-- Redirecting the stopped point `j` to `i`: all points still escape exactly when `i` does not lead
to `j`. -/
lemma escapes_redirect {f g : Q → Option Q} {i j : Q} (hf : f j = some i) (hg : g j = none)
    (hfg : ∀ x, x ≠ j → f x = g x) :
    (∀ x, Escapes f x) ↔ (∀ x, Escapes g x) ∧ ¬ ∃ n, walk g n i = some j := by
  constructor
  · refine fun h => ⟨fun x => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := h x
      induction n generalizing x with
      | zero => simp [walk] at hn
      | succ n ih =>
        by_cases hx : x = j
        · exact escapes_of_none (hx ▸ hg)
        · cases hy : g x with
          | none => exact escapes_of_none hy
          | some y =>
            exact (escapes_iff_of_some hy).mpr (ih y (by simpa [walk, hfg x hx, hy] using hn))
    · rintro ⟨n, hn⟩
      have key : ∀ n x, walk g n x = some j → ∃ m, walk f m x = some j := by
        intro n
        induction n with
        | zero => exact fun x hx => ⟨0, hx⟩
        | succ n ih =>
          intro x hx
          by_cases hxj : x = j
          · exact ⟨0, by simp [walk, hxj]⟩
          · cases hy : g x with
            | none => simp [walk, hy] at hx
            | some y =>
              obtain ⟨m, hm⟩ := ih y (by simpa [walk, hy] using hx)
              exact ⟨m + 1, by simpa [walk, hfg x hxj, hy] using hm⟩
      obtain ⟨m, hm⟩ := key n i hn
      obtain ⟨k, hk⟩ := h j
      exact walk_loop (m := m) (by simpa [walk, hf] using hm) k hk
  · rintro ⟨h, hr⟩
    have h1 : ∀ n x, walk g n x = none → (∀ m, walk g m x ≠ some j) → Escapes f x := by
      intro n
      induction n with
      | zero => exact fun x hx => by simp [walk] at hx
      | succ n ih =>
        intro x hx hj
        have hxj : x ≠ j := fun hxj => hj 0 (by simp [walk, hxj])
        cases hy : g x with
        | none => exact escapes_of_none ((hfg x hxj).trans hy)
        | some y =>
          exact (escapes_iff_of_some ((hfg x hxj).trans hy)).mpr
            (ih y (by simpa [walk, hy] using hx) fun m hm => hj (m + 1) (by simpa [walk, hy] using hm))
    have hj : Escapes f j := by
      obtain ⟨n, hn⟩ := h i
      exact (escapes_iff_of_some hf).mpr (h1 n i hn fun m hm => hr ⟨m, hm⟩)
    intro x
    obtain ⟨n, hn⟩ := h x
    induction n generalizing x with
    | zero => simp [walk] at hn
    | succ n ih =>
      by_cases hx : x = j
      · exact hx ▸ hj
      · cases hy : g x with
        | none => exact escapes_of_none ((hfg x hx).trans hy)
        | some y =>
          exact (escapes_iff_of_some ((hfg x hx).trans hy)).mpr (ih y (by simpa [walk, hy] using hn))

end Walks

section Colorings

variable {X : Type*}

/-- A coloring that changes at `i` and `j` along the strands of `π` and is `true` on `K`. -/
def FlipColor (π : Equiv.Perm X) (K : Set X) (i j : X) (σ : X → Bool) : Prop :=
  (∀ x, σ (π x) = if x = i ∨ x = j then !σ x else σ x) ∧ ∀ x ∈ K, σ x = true

lemma FlipColor.symm {π : Equiv.Perm X} {K : Set X} {i j : X} {σ : X → Bool}
    (h : FlipColor π K i j σ) : FlipColor π K j i σ :=
  ⟨fun x => by rw [h.1 x]; simp only [or_comm], h.2⟩

/-- The indicator of a pin free arc that leads from `j` to `i`, as the existence of a coloring that
is `false` at `i`. -/
def arc (π : Equiv.Perm X) (K : Set X) (i j : X) : ℝ :=
  if ∃ σ, FlipColor π K i j σ ∧ σ i = false then 1 else 0

private lemma stopped_some {π : Equiv.Perm X} {K : Set X} {x y : X}
    (h : stopped π K x = some y) : x ∉ K ∧ x = π y := by
  unfold stopped at h
  split_ifs at h with hx
  exact ⟨hx, by rw [← Option.some.inj h]; exact (π.apply_symm_apply x).symm⟩

/-- Backwards from `i` the color stays `false` up to `j`. -/
private lemma false_before {π : Equiv.Perm X} {K : Set X} {i j : X} {σ : X → Bool}
    (h : FlipColor π K i j σ) (hi : σ i = false) (n : ℕ) (y : X)
    (hy : walk (stopped π (insert j K)) n i = some y) (hyj : y ≠ j) : σ y = false := by
  induction n generalizing y with
  | zero =>
    obtain rfl : i = y := by simpa [walk] using hy
    exact hi
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := walk_last hy
    obtain ⟨hzK, rfl⟩ := stopped_some hzy
    have h1 := ih _ hz fun h' => hzK (h' ▸ Set.mem_insert _ _)
    have h2 := h.1 y
    by_cases hyi : y = i
    · rw [hyi, hi, ← hyi, h1] at h2
      simp at h2
    · rw [ite_eq_right (not_or.mpr ⟨hyi, hyj⟩)] at h2
      exact h2 ▸ h1

private lemma reach_of_color [Fintype X] {π : Equiv.Perm X} {K : Set X} {i j : X} {σ : X → Bool}
    (h : FlipColor π K i j σ) (hi : σ i = false) :
    ∃ n, walk (stopped π (insert j K)) n i = some j := by
  by_contra! hno
  have key (n : ℕ) : walk (stopped π (insert j K)) n i = some ((π⁻¹ ^ n) i) := by
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      have hj : (π⁻¹ ^ n) i ≠ j := fun h' => hno n (h' ▸ ih)
      have hf := false_before h hi n _ ih hj
      have hK : (π⁻¹ ^ n) i ∉ insert j K := by
        rintro (h' | h')
        · exact hj h'
        · rw [h.2 _ h'] at hf
          cases hf
      rw [walk_succ_right, ih, pow_succ', Equiv.Perm.mul_apply]
      exact ite_eq_right hK
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos π⁻¹).ne'
  have h1 := key (m + 1)
  rw [← Nat.succ_eq_add_one, ← hm, pow_orderOf_eq_one, hm] at h1
  obtain ⟨z, hz, hzi⟩ := walk_last h1
  obtain ⟨hzK, rfl⟩ := stopped_some hzi
  have h2 := false_before h hi m _ hz fun h' => hzK (h' ▸ Set.mem_insert _ _)
  have h3 := h.1 i
  have hone : (1 : Equiv.Perm X) i = i := rfl
  rw [hone] at h2
  simp [h2, hi] at h3

private lemma color_of_reach {π : Equiv.Perm X} {K : Set X} {i j : X} (hij : i ≠ j)
    (h : ∃ n, walk (stopped π (insert j K)) n i = some j) :
    ∃ σ, FlipColor π K i j σ ∧ σ i = false := by
  obtain ⟨m, hm⟩ := h
  set g := stopped π (insert j K) with hg
  have hgj : g j = none := ite_eq_left (Set.mem_insert _ _)
  have hend : walk g (m + 1) i = none := by rw [walk_succ_right, hm]; exact hgj
  have hgo (n : ℕ) (y : X) (hy : walk g n i = some y) (hyj : y ≠ j) :
      y ∉ insert j K ∧ walk g (n + 1) i = some (π⁻¹ y) := by
    have hyK : y ∉ insert j K := by
      intro hyK
      have hn : walk g (n + 1) i = none := by
        rw [walk_succ_right, hy]
        exact ite_eq_left hyK
      rcases lt_trichotomy n m with hnm | hnm | hnm
      · rw [walk_eq_none_of_le g hnm hn] at hm
        cases hm
      · rw [hnm, hm] at hy
        exact hyj (Option.some.inj hy).symm
      · rw [walk_eq_none_of_le g hnm hend] at hy
        cases hy
    refine ⟨hyK, ?_⟩
    rw [walk_succ_right, hy]
    exact ite_eq_right hyK
  let Pth : X → Prop := fun y => ∃ n, walk g n i = some y ∧ y ≠ j
  have hPi : Pth i := ⟨0, rfl, hij⟩
  have hPj : ¬ Pth j := fun ⟨_, _, h⟩ => h rfl
  have hback (x : X) (hx : x ≠ i) (h : ∃ n, walk g n i = some x) : Pth (π x) := by
    obtain ⟨n, hn⟩ := h
    cases n with
    | zero => exact absurd (Option.some.inj hn).symm hx
    | succ n =>
      obtain ⟨z, hz, hzx⟩ := walk_last hn
      obtain ⟨hzK, rfl⟩ := stopped_some hzx
      exact ⟨n, hz, fun h' => hzK (h' ▸ Set.mem_insert _ _)⟩
  have hPπi : ¬ Pth (π i) := by
    rintro ⟨n, hn, hne⟩
    have := (hgo n _ hn hne).2
    rw [show π⁻¹ (π i) = i from π.symm_apply_apply i] at this
    exact walk_loop this _ hend
  refine ⟨fun y => !decide (Pth y), ⟨fun x => ?_, fun x hx => ?_⟩, by simp [hPi]⟩
  · by_cases hxi : x = i
    · subst hxi
      simp [hPi, hPπi]
    by_cases hxj : x = j
    · subst hxj
      simp [hPj, hback x hxi ⟨m, hm⟩]
    · have : Pth (π x) ↔ Pth x := by
        refine ⟨fun ⟨n, hn, hne⟩ => ⟨n + 1, ?_, hxj⟩, fun ⟨n, hn, _⟩ => hback x hxi ⟨n, hn⟩⟩
        have := (hgo n _ hn hne).2
        rwa [show π⁻¹ (π x) = x from π.symm_apply_apply x] at this
      simp [hxi, hxj, this]
  · have : ¬ Pth x := fun ⟨n, hn, hne⟩ => (hgo n x hn hne).1 (Set.mem_insert_of_mem _ hx)
    simp [this]

variable [Fintype X]

private lemma opposite_of_false {π : Equiv.Perm X} {K : Set X} {i j : X} (hij : i ≠ j)
    {σ : X → Bool} (h : FlipColor π K i j σ) (hi : σ i = false) : σ j = true := by
  obtain ⟨n, hn⟩ := reach_of_color h hi
  cases n with
  | zero => exact absurd (Option.some.inj hn) hij
  | succ n =>
    obtain ⟨z, hz, hzj⟩ := walk_last hn
    obtain ⟨hzK, rfl⟩ := stopped_some hzj
    have h1 := false_before h hi n _ hz fun h' => hzK (by rw [h']; exact Set.mem_insert _ _)
    have h2 := h.1 j
    simpa [h1] using h2

/-- The colors at the two changes are opposite. -/
lemma FlipColor.opposite {π : Equiv.Perm X} {K : Set X} {i j : X} (hij : i ≠ j)
    {σ : X → Bool} (h : FlipColor π K i j σ) : σ j = !σ i := by
  cases hi : σ i
  · exact opposite_of_false hij h hi
  · have h' : FlipColor π ∅ i j fun x => !σ x :=
      ⟨fun x => by simp only [h.1 x]; split_ifs <;> rfl, fun x hx => hx.elim⟩
    simpa using opposite_of_false hij h' (by simp [hi])

/-- The two changes lie on one strand. -/
lemma FlipColor.sameCycle {π : Equiv.Perm X} {K : Set X} {i j : X} {σ : X → Bool}
    (h : FlipColor π K i j σ) (hi : σ i = false) : π.SameCycle i j := by
  obtain ⟨n, hn⟩ := reach_of_color h hi
  have key : ∀ n y, walk (stopped π (insert j K)) n i = some y → π.SameCycle i y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      obtain rfl : i = y := by simpa [walk] using hy
      exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, hzy⟩ := walk_last hy
      obtain ⟨-, rfl⟩ := stopped_some hzy
      exact Equiv.Perm.sameCycle_apply_right.mp (ih _ hz)
  exact key n j hn

/-- Pins on an invariant set without `i` and `j` do not change the arc. -/
lemma arc_union {π : Equiv.Perm X} {A : Set X} (hA : ∀ x, π x ∈ A ↔ x ∈ A) (E : Set X) {i j : X}
    (hi : i ∉ A) (hj : j ∉ A) : arc π (A ∪ E) i j = arc π E i j := by
  have : (∃ σ, FlipColor π (A ∪ E) i j σ ∧ σ i = false) ↔ ∃ σ, FlipColor π E i j σ ∧ σ i = false := by
    refine ⟨fun ⟨σ, h, h'⟩ => ⟨σ, ⟨h.1, fun x hx => h.2 x (Or.inr hx)⟩, h'⟩, fun ⟨σ, h, h'⟩ =>
      ⟨fun x => if x ∈ A then true else σ x, ⟨fun x => ?_, ?_⟩, by simp [hi, h']⟩⟩
    · by_cases hx : x ∈ A
      · have hxi : x ≠ i := fun h => hi (h ▸ hx)
        have hxj : x ≠ j := fun h => hj (h ▸ hx)
        simp [hA, hx, hxi, hxj]
      · simp only [hA, hx, ite_false]
        exact h.1 x
    · rintro x (hx | hx)
      · simp [hx]
      · by_cases hxA : x ∈ A <;> simp [hxA, h.2 x hx]
  unfold arc
  by_cases h : ∃ σ, FlipColor π E i j σ ∧ σ i = false
  · rw [ite_eq_left h, ite_eq_left (this.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mp h'))]

/-- The colorings with two changes and a given color at `i` are a torsor over the colorings that are
constant along the strands. -/
private lemma flip_count {π : Equiv.Perm X} {E P : Set X} {i j : X} (hij : i ≠ j)
    (hP : ∀ x, x ∈ P ↔ x = i ∨ x = j ∨ x ∈ E) (β : Bool) :
    ∑ σ : X → Bool, (if FlipColor π E i j σ ∧ σ i = β then (1 : ℝ) else 0) =
      2 ^ Cycle.missingCount π P * if ∃ σ, FlipColor π E i j σ ∧ σ i = β then 1 else 0 := by
  split_ifs with h
  swap
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun hσ => h ⟨σ, hσ⟩
  obtain ⟨τ, hτ, hτi⟩ := h
  have hτj := hτ.opposite hij
  let e : Equiv.Perm (X → Bool) :=
    ⟨fun σ x => σ x == τ x, fun σ x => σ x == τ x,
      fun σ => by funext x; cases h1 : σ x <;> cases h2 : τ x <;> simp [h1, h2],
      fun σ => by funext x; cases h1 : σ x <;> cases h2 : τ x <;> simp [h1, h2]⟩
  have he (σ : X → Bool) : (FlipColor π E i j (e σ) ∧ e σ i = β) ↔
      (∀ x, σ (π x) = σ x) ∧ ∀ x ∈ P, σ x = true := by
    have hrule : (∀ x, e σ (π x) = if x = i ∨ x = j then !e σ x else e σ x) ↔
        ∀ x, σ (π x) = σ x := by
      refine forall_congr' fun x => ?_
      change (σ (π x) == τ (π x)) = (if x = i ∨ x = j then !(σ x == τ x) else (σ x == τ x)) ↔ _
      rw [hτ.1 x]
      split_ifs <;> cases σ (π x) <;> cases σ x <;> cases τ x <;> simp
    have hfix (x : X) (γ : Bool) (h : τ x = γ) : (e σ x = γ ↔ σ x = true) := by
      change (σ x == τ x) = γ ↔ _
      rw [h]
      cases σ x <;> cases γ <;> simp
    constructor
    · rintro ⟨h, hi⟩
      have hj := h.opposite hij
      refine ⟨hrule.mp h.1, fun x hx => ?_⟩
      rcases (hP x).mp hx with rfl | rfl | hx
      · exact (hfix _ β hτi).mp hi
      · exact (hfix _ _ hτj).mp (by rw [hj, hi, hτi])
      · exact (hfix x true (hτ.2 x hx)).mp (h.2 x hx)
    · rintro ⟨h, hx⟩
      exact ⟨⟨hrule.mpr h, fun x hxE => (hfix x true (hτ.2 x hxE)).mpr
        (hx x ((hP x).mpr (Or.inr (Or.inr hxE))))⟩,
        (hfix _ β hτi).mpr (hx i ((hP i).mpr (Or.inl rfl)))⟩
  rw [mul_one, ← Equiv.sum_comp e]
  have hsum : ∑ σ : X → Bool, (if FlipColor π E i j (e σ) ∧ e σ i = β then (1 : ℝ) else 0) =
      ∑ _σ : Surface.PinnedColor π P, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_subtype _ (fun σ => ?_) (fun _ => (1 : ℝ))
    rw [Finset.mem_filter, he σ]
    simp
  rw [hsum, Finset.sum_const, Finset.card_univ, Surface.card_pinnedColor]
  simp

/-- **The number of colorings with two changes.** -/
lemma flip_sum_eq (π : Equiv.Perm X) {E P : Set X} {i j : X} (hij : i ≠ j)
    (hP : ∀ x, x ∈ P ↔ x = i ∨ x = j ∨ x ∈ E) :
    ∑ σ : X → Bool, (if FlipColor π E i j σ then (1 : ℝ) else 0) =
      2 ^ Cycle.missingCount π P * (arc π E i j + arc π E j i) := by
  have hsplit (σ : X → Bool) : (if FlipColor π E i j σ then (1 : ℝ) else 0) =
      (if FlipColor π E i j σ ∧ σ i = false then 1 else 0) +
        if FlipColor π E i j σ ∧ σ i = true then 1 else 0 := by
    cases h : σ i <;> simp
  have hex : (∃ σ, FlipColor π E i j σ ∧ σ i = true) ↔ ∃ σ, FlipColor π E j i σ ∧ σ j = false := by
    refine exists_congr fun σ => ⟨fun h => ⟨h.1.symm, ?_⟩, fun h => ⟨h.1.symm, ?_⟩⟩
    · rw [h.1.opposite hij, h.2]; rfl
    · rw [h.1.opposite hij.symm, h.2]; rfl
  have harc : (if ∃ σ, FlipColor π E i j σ ∧ σ i = true then (1 : ℝ) else 0) = arc π E j i := by
    unfold arc
    by_cases h : ∃ σ, FlipColor π E j i σ ∧ σ j = false
    · rw [ite_eq_left h, ite_eq_left (hex.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hex.mp h'))]
  rw [Finset.sum_congr rfl fun σ _ => hsplit σ, Finset.sum_add_distrib, flip_count hij hP,
    flip_count hij hP, mul_add]
  refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ((Eq.trans (by congr!) harc)))
  unfold arc
  congr!

end Colorings

section Minor

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **An off-diagonal minor of a killed permutation** is the indicator that the arc from `j` to `i`
avoids the killed set and all other strands meet it. -/
lemma adjugate_perm (π : Equiv.Perm X) (K : Set X) {i j : X} (hij : i ≠ j) :
    (1 - Matrix.diagonal (fun x => if x ∈ K then (0 : ℝ) else 1) *
        LayeredExchange.forwardHom (R := ℝ) π).adjugate i j =
      if ∀ x, ∃ k ∈ insert j K, π.SameCycle x k then arc π K i j else 0 := by
  have hm : Matrix.diagonal (fun x => if x ∈ K then (0 : ℝ) else 1) *
      LayeredExchange.forwardHom (R := ℝ) π = partialMatrix ℝ (stopped π K) := by
    ext x y
    rw [Matrix.diagonal_mul]
    change _ * (π.permMatrix ℝ) y x = _
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_some_iff, partialMatrix, stopped]
    by_cases hx : x ∈ K
    · simp [hx]
    · have h : π y = x ↔ π⁻¹ x = y := by rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
      simp only [hx, ite_false, one_mul, Option.some.injEq, h]
  rw [hm]
  set A := 1 - partialMatrix ℝ (stopped π K) with hA
  let f : X → Option X := fun x => if x = j then some i else stopped π K x
  let g : X → Option X := stopped π (insert j K)
  have hgj : g j = none := ite_eq_left (Set.mem_insert _ _)
  have hgx (x : X) (hx : x ≠ j) : g x = stopped π K x := by
    simp only [g, stopped, Set.mem_insert_iff, hx, false_or]
  have h1 : A.updateRow j (Pi.single j 1) = 1 - partialMatrix ℝ g := by
    ext x y
    by_cases hx : x = j
    · subst hx
      simp [partialMatrix, hgj, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [hA, partialMatrix, hgx x hx, hx]
  have h2 : A.updateRow j (Pi.single j 1 - Pi.single i 1) = 1 - partialMatrix ℝ f := by
    ext x y
    by_cases hx : x = j
    · subst hx
      simp [partialMatrix, f, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [hA, partialMatrix, f, hx]
  have h3 : (A.updateRow j (Pi.single j 1 - Pi.single i 1)).det =
      (A.updateRow j (Pi.single j 1)).det - (A.updateRow j (Pi.single i 1)).det := by
    have := Matrix.det_updateRow_add A j (Pi.single j 1 - Pi.single i 1) (Pi.single i 1)
    rw [sub_add_cancel] at this
    linarith
  have hesc : (∀ x, Escapes g x) ↔ ∀ x, ∃ k ∈ insert j K, π.SameCycle x k := by
    refine forall_congr' fun x => ⟨fun ⟨n, hn⟩ => cycle_of_walk_none π _ n x hn, ?_⟩
    rintro ⟨k, hk, hc⟩
    obtain ⟨n, hn⟩ := (Equiv.Perm.sameCycle_inv.mpr hc).exists_nat_pow_eq
    exact escapes_of_pow π _ n x (hn ▸ hk)
  have hred := escapes_redirect (f := f) (g := g) (i := i) (j := j) (by simp [f]) hgj
    (fun x hx => by rw [hgx x hx]; simp [f, hx])
  have hreach : (∃ n, walk g n i = some j) ↔ ∃ σ, FlipColor π K i j σ ∧ σ i = false :=
    ⟨color_of_reach hij, fun ⟨_, h, hi⟩ => reach_of_color h hi⟩
  rw [Matrix.adjugate_apply]
  rw [h1, h2, det_one_sub_partialMatrix, det_one_sub_partialMatrix] at h3
  have h4 : (A.updateRow j (Pi.single i 1)).det =
      (if ∀ x, Escapes g x then (1 : ℝ) else 0) - if ∀ x, Escapes f x then 1 else 0 := by linarith
  rw [h4]
  simp only [hred, hreach, hesc, arc]
  by_cases p1 : ∀ x, ∃ k ∈ insert j K, π.SameCycle x k <;>
    by_cases p2 : ∃ σ, FlipColor π K i j σ ∧ σ i = false <;> simp only [p1, p2] <;> simp

end Minor

end HeisenbergDyson.Field
