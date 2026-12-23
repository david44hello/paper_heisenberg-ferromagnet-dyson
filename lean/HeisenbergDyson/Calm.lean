-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshFacts

@[expose] public section

/-!
# The number of moves of the exposed strands

In a window of the time `T` no strand that comes near a point `x₀` makes more than a multiple of `T`
moves, up to an exponentially small probability. One exchange changes the weight of a picture by at
most a factor two, so a chain of moves is as rare as for independent coins with twice the rates.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

/-- The number of exchanges that move the strand of `α` in the `m` layers after the cut `c`. -/
def Env.moves {V : Type} (E : Env V) (c m : ℕ) (α : V) : ℕ :=
  ((Finset.range m).filter fun j => E.Touch c j α ∧ E.coin (c + j) = true).card

variable {d : ℕ}

/-! ### Chains and the backward operator -/

private lemma pow_mono_of_one_le {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have hk : ∀ r : ℕ, 1 ≤ a ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ]; nlinarith
  have hm : 0 ≤ a ^ m := pow_nonneg (by linarith) m
  nlinarith [hk k]

/-- The chain weight operator acting backward over `len` layers starting at layer `j`. -/
private def chainOp {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) (θ : ℝ) :
    ℕ → ℕ → (V → ℝ) → (V → ℝ)
  | _, 0, f => f
  | j, len + 1, f =>
      let g := chainOp a b p θ (j + 1) len f
      fun x => g x +
        if x = a j ∨ x = b j then 2 * θ * p j * g (Equiv.swap (a j) (b j) x) else 0

private lemma chainOp_succ {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) (θ : ℝ) (j len : ℕ)
    (f : V → ℝ) (x : V) :
    chainOp a b p θ j (len + 1) f x =
      chainOp a b p θ (j + 1) len f x +
        if x = a j ∨ x = b j then
          2 * θ * p j * chainOp a b p θ (j + 1) len f (Equiv.swap (a j) (b j) x)
        else 0 := rfl

private lemma chainOp_add {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) (θ : ℝ)
    (j len₁ len₂ : ℕ) (f : V → ℝ) :
    chainOp a b p θ j (len₁ + len₂) f =
      chainOp a b p θ j len₁ (chainOp a b p θ (j + len₁) len₂ f) := by
  induction len₁ generalizing j with
  | zero => simp [chainOp]
  | succ n ih =>
    ext x
    rw [show n + 1 + len₂ = (n + len₂) + 1 by omega, chainOp_succ, chainOp_succ, ih (j + 1),
      show j + 1 + n = j + (n + 1) by omega]

private lemma chainOp_mono {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hp : ∀ l, 0 ≤ p l) (j len : ℕ) {f g : V → ℝ} (hfg : ∀ x, f x ≤ g x) (x : V) :
    chainOp a b p θ j len f x ≤ chainOp a b p θ j len g x := by
  induction len generalizing j x with
  | zero => exact hfg x
  | succ n ih =>
    simp only [chainOp_succ]
    refine add_le_add (ih (j + 1) x) ?_
    split_ifs
    · have hpj := hp j
      exact mul_le_mul_of_nonneg_left (ih (j + 1) _) (by positivity)
    · exact le_rfl

private lemma chainOp_const_mul {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) (θ : ℝ)
    (j len : ℕ) (c : ℝ) (f : V → ℝ) (x : V) :
    chainOp a b p θ j len (fun y => c * f y) x = c * chainOp a b p θ j len f x := by
  induction len generalizing j x with
  | zero => rfl
  | succ n ih =>
    simp only [chainOp_succ, ih]
    split_ifs <;> ring

private lemma chainOp_le_mul {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hp : ∀ l, 0 ≤ p l) (j len : ℕ) {f : V → ℝ} {M : ℝ} (hf : ∀ x, f x ≤ M) (x : V) :
    chainOp a b p θ j len f x ≤ M * chainOp a b p θ j len (fun _ => 1) x := by
  calc chainOp a b p θ j len f x
      ≤ chainOp a b p θ j len (fun _ => M * 1) x :=
        chainOp_mono a b p hθ hp j len (fun y => by simpa using hf y) x
    _ = M * chainOp a b p θ j len (fun _ => 1) x :=
        chainOp_const_mul a b p θ j len M (fun _ => 1) x

/-- Position along the subset `s` of active layers, starting at `x` at layer `j`. -/
private def wayAt {V : Type} (a b : ℕ → V) (s : Finset ℕ) (j : ℕ) (x : V) : ℕ → V
  | 0 => x
  | k + 1 =>
      if j + k ∈ s then Equiv.swap (a (j + k)) (b (j + k)) (wayAt a b s j x k)
      else wayAt a b s j x k

private lemma wayAt_succ {V : Type} (a b : ℕ → V) (s : Finset ℕ) (j : ℕ) (x : V) (k : ℕ) :
    wayAt a b s j x (k + 1) =
      if j + k ∈ s then Equiv.swap (a (j + k)) (b (j + k)) (wayAt a b s j x k)
      else wayAt a b s j x k := rfl

/-- `s` is a valid chain of moves in `[j, j + len)` starting from `x`. -/
private def IsChain {V : Type} (a b : ℕ → V) (j len : ℕ) (x : V) (s : Finset ℕ) : Prop :=
  s ⊆ Finset.Ico j (j + len) ∧
    ∀ k < len, j + k ∈ s → wayAt a b s j x k = a (j + k) ∨ wayAt a b s j x k = b (j + k)

private lemma wayAt_succ_not_mem {V : Type} (a b : ℕ → V) {s : Finset ℕ} {j : ℕ} (hj : j ∉ s)
    (x : V) (k : ℕ) :
    wayAt a b s j x (k + 1) = wayAt a b s (j + 1) x k := by
  induction k with
  | zero => simp [wayAt, hj]
  | succ k ih =>
    have heq : j + (k + 1) = j + 1 + k := by omega
    rw [wayAt_succ, ih, wayAt_succ]
    simp only [heq]

private lemma wayAt_succ_insert {V : Type} (a b : ℕ → V) {s : Finset ℕ} {j : ℕ}
    (x : V) (k : ℕ) :
    wayAt a b (insert j s) j x (k + 1) =
      wayAt a b s (j + 1) (Equiv.swap (a j) (b j) x) k := by
  induction k with
  | zero => simp [wayAt]
  | succ k ih =>
    have hne : j + 1 + k ≠ j := by omega
    have heq : j + (k + 1) = j + 1 + k := by omega
    rw [wayAt_succ, ih, wayAt_succ, heq]
    simp only [Finset.mem_insert, hne, false_or]

private lemma isChain_succ_not_mem {V : Type} (a b : ℕ → V) {j len : ℕ} {x : V} {s : Finset ℕ}
    (hj : j ∉ s) :
    IsChain a b j (len + 1) x s ↔ IsChain a b (j + 1) len x s := by
  constructor
  · rintro ⟨hsub, htouch⟩
    refine ⟨?_, ?_⟩
    · intro l hl
      have h1 := hsub hl
      simp only [Finset.mem_Ico] at h1 ⊢
      have hne : l ≠ j := fun h => hj (h ▸ hl)
      omega
    · intro k hk hmem
      have h := htouch (k + 1) (by omega) (by rwa [show j + (k + 1) = j + 1 + k by omega])
      rw [wayAt_succ_not_mem a b hj x k, show j + (k + 1) = j + 1 + k by omega] at h
      exact h
  · rintro ⟨hsub, htouch⟩
    refine ⟨?_, ?_⟩
    · intro l hl
      have h1 := hsub hl
      simp only [Finset.mem_Ico] at h1 ⊢
      omega
    · intro k hk hmem
      cases k with
      | zero => exact absurd (by simpa using hmem) hj
      | succ k =>
        rw [wayAt_succ_not_mem a b hj x k, show j + (k + 1) = j + 1 + k by omega]
        exact htouch k (by omega) (by rwa [← show j + (k + 1) = j + 1 + k by omega])

private lemma isChain_succ_insert {V : Type} (a b : ℕ → V) {j len : ℕ} {x : V} {s : Finset ℕ}
    (hs : s ⊆ Finset.Ico (j + 1) (j + 1 + len)) :
    IsChain a b j (len + 1) x (insert j s) ↔
      (x = a j ∨ x = b j) ∧ IsChain a b (j + 1) len (Equiv.swap (a j) (b j) x) s := by
  constructor
  · rintro ⟨_, htouch⟩
    refine ⟨?_, hs, ?_⟩
    · have h0 := htouch 0 (by omega) (by simp)
      simpa [wayAt] using h0
    · intro k hk hmem
      have h := htouch (k + 1) (by omega)
        (Finset.mem_insert_of_mem (by rwa [show j + (k + 1) = j + 1 + k by omega]))
      rw [wayAt_succ_insert a b x k, show j + (k + 1) = j + 1 + k by omega] at h
      exact h
  · rintro ⟨hx, _, htouch⟩
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · simp only [Finset.mem_Ico]; omega
      · have h1 := hs hl'
        simp only [Finset.mem_Ico] at h1 ⊢; omega
    · intro k hk hmem
      cases k with
      | zero => simpa [wayAt] using hx
      | succ k =>
        rw [wayAt_succ_insert a b x k, show j + (k + 1) = j + 1 + k by omega]
        have hne : j + (k + 1) ≠ j := by omega
        have hmem' : j + 1 + k ∈ s := by
          rcases Finset.mem_insert.mp hmem with h | h
          · exact absurd h hne
          · rwa [← show j + (k + 1) = j + 1 + k by omega]
        exact htouch k (by omega) hmem'

private lemma sum_isChain_eq_chainOp {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) (θ : ℝ)
    (j len : ℕ) (x : V) :
    ∑ s ∈ (Finset.Ico j (j + len)).powerset.filter (IsChain a b j len x),
        θ ^ s.card * ∏ l ∈ s, (2 * p l) =
      chainOp a b p θ j len (fun _ => 1) x := by
  induction len generalizing j x with
  | zero =>
    have hIco : Finset.Ico j (j + 0) = ∅ := by simp
    rw [hIco, Finset.powerset_empty, Finset.sum_filter]
    have hch : IsChain a b j 0 x ∅ := ⟨Finset.empty_subset _, fun k hk => by omega⟩
    simp [hch, chainOp]
  | succ len ih =>
    rw [chainOp_succ, ← ih (j + 1) x, ← ih (j + 1) (Equiv.swap (a j) (b j) x)]
    rw [Finset.sum_filter]
    let T := Finset.Ico (j + 1) (j + 1 + len)
    have hIco : Finset.Ico j (j + (len + 1)) = insert j T := by
      ext l; simp only [T, Finset.mem_Ico, Finset.mem_insert]; omega
    have hj_not : j ∉ T := by simp [T]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert j)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_image] at hs2
      obtain ⟨t, _, rfl⟩ := hs2
      exact hj_not (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self j t))
    have hinj : Set.InjOn (insert j) (T.powerset : Set (Finset ℕ)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hj₁ : j ∉ s₁ := fun h => hj_not (Finset.mem_powerset.mp hs₁ h)
      have hj₂ : j ∉ s₂ := fun h => hj_not (Finset.mem_powerset.mp hs₂ h)
      have h := congrArg (fun u => Finset.erase u j) heq
      simpa [Finset.erase_insert hj₁, Finset.erase_insert hj₂] using h
    rw [hIco, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ s ∈ T.powerset,
        (if IsChain a b j (len + 1) x s then θ ^ s.card * ∏ l ∈ s, (2 * p l) else 0) =
        ∑ s ∈ T.powerset.filter (IsChain a b (j + 1) len x),
          θ ^ s.card * ∏ l ∈ s, (2 * p l) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hjs : j ∉ s := fun h => hj_not (Finset.mem_powerset.mp hs h)
      rw [isChain_succ_not_mem a b hjs]
    have h2 : ∑ s ∈ T.powerset,
        (if IsChain a b j (len + 1) x (insert j s) then
          θ ^ (insert j s).card * ∏ l ∈ insert j s, (2 * p l) else 0) =
        if x = a j ∨ x = b j then
          2 * θ * p j * ∑ s ∈ T.powerset.filter (IsChain a b (j + 1) len (Equiv.swap (a j) (b j) x)),
            θ ^ s.card * ∏ l ∈ s, (2 * p l)
        else 0 := by
      rw [Finset.sum_filter]
      split_ifs with hx
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsub : s ⊆ T := Finset.mem_powerset.mp hs
        have hjs : j ∉ s := fun h => hj_not (hsub h)
        rw [isChain_succ_insert a b hsub]
        simp only [hx, true_and]
        split_ifs
        · have hcard : (insert j s).card = s.card + 1 := by simp [hjs]
          rw [hcard, Finset.prod_insert hjs, pow_succ]
          ring
        · ring
      · refine Finset.sum_eq_zero fun s hs => ?_
        have hsub : s ⊆ T := Finset.mem_powerset.mp hs
        rw [isChain_succ_insert a b hsub]
        simp [hx]
    rw [h1, h2]

private lemma theta_pow_moves_le_chainSum {V : Type} (E : Env V) (j len : ℕ) (x : V)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ (E.moves j len x) ≤
      ∑ s ∈ (Finset.Ico j (j + len)).powerset.filter (IsChain E.a E.b j len x),
        θ ^ s.card * (if ∀ l ∈ s, E.coin l = true then (1 : ℝ) else 0) := by
  let hit : Finset ℕ :=
    ((Finset.range len).filter fun k => E.Touch j k x ∧ E.coin (j + k) = true).image (fun k => j + k)
  have hcard : hit.card = E.moves j len x := by
    exact Finset.card_image_of_injective _ (fun a b h => by omega)
  have hmem_hit : ∀ k < len, j + k ∈ hit ↔ E.Touch j k x ∧ E.coin (j + k) = true := by
    intro k hk
    simp only [hit, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k', ⟨_, h'⟩, heq⟩
      have : k' = k := by omega
      subst this; exact h'
    · intro h'
      exact ⟨k, ⟨hk, h'⟩, rfl⟩
  have hway : ∀ k ≤ len, wayAt E.a E.b hit j x k = E.pos j k x := by
    intro k hk
    induction k with
    | zero => simp [wayAt, Env.pos]
    | succ k ih =>
      rw [wayAt_succ, Env.pos_succ, ih (by omega)]
      by_cases h : E.Touch j k x ∧ E.coin (j + k) = true
      · have hmem : j + k ∈ hit := (hmem_hit k (by omega)).mpr h
        rw [if_pos hmem]
        simp [Env.move, h.2]
      · have hmem : j + k ∉ hit := fun hm => h ((hmem_hit k (by omega)).mp hm)
        rw [if_neg hmem]
        simp only [Env.move]
        by_cases hc : E.coin (j + k) = true
        · rw [if_pos hc]
          have hnt : ¬ E.Touch j k x := fun ht => h ⟨ht, hc⟩
          simp only [Env.Touch, not_or] at hnt
          exact (Equiv.swap_apply_of_ne_of_ne hnt.1 hnt.2).symm
        · rw [if_neg hc]; rfl
  have hsub : hit ⊆ Finset.Ico j (j + len) := by
    intro l hl
    simp only [hit, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hl
    simp only [Finset.mem_Ico]; omega
  have hchain : IsChain E.a E.b j len x hit := by
    refine ⟨hsub, fun k hk hmem => ?_⟩
    rw [hway k (by omega)]
    exact ((hmem_hit k hk).mp hmem).1
  have hcoin : ∀ l ∈ hit, E.coin l = true := by
    intro l hl
    simp only [hit, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨k, ⟨_, _, hc⟩, rfl⟩ := hl
    exact hc
  have hmem_filt : hit ∈ (Finset.Ico j (j + len)).powerset.filter (IsChain E.a E.b j len x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hchain⟩
  have hle := Finset.single_le_sum
    (f := fun s => θ ^ s.card * (if ∀ l ∈ s, E.coin l = true then (1 : ℝ) else 0))
    (fun s _ => mul_nonneg (pow_nonneg hθ s.card) (by split_ifs <;> norm_num)) hmem_filt
  rw [if_pos hcoin, mul_one, hcard] at hle
  exact hle

/-! ### Round bounds for the chain operator -/

private lemma bond_degree_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) (x : Slots (B := B) Λ) :
    ((Finset.range P.Q).filter fun j =>
        (P.b j).1.val - (P.a j).1.val ∈ C.support ∧ (P.a j = x ∨ P.b j = x)).card ≤
      2 * C.support.card * Fintype.card B := by
  let S := (Finset.range P.Q).filter fun j =>
    (P.b j).1.val - (P.a j).1.val ∈ C.support ∧ (P.a j = x ∨ P.b j = x)
  let T : Finset (Bool × ((Fin d → ℤ) × B)) :=
    (Finset.univ : Finset Bool) ×ˢ (C.support ×ˢ (Finset.univ : Finset B))
  let f : ℕ → Bool × ((Fin d → ℤ) × B) := fun j =>
    if P.a j = x then (false, ((P.b j).1.val - (P.a j).1.val, (P.b j).2))
    else (true, ((P.b j).1.val - (P.a j).1.val, (P.a j).2))
  have hmaps : ∀ j ∈ S, f j ∈ T := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2.1
    dsimp only [f, T]
    split_ifs <;> simp [hj']
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    dsimp only [f] at heq
    by_cases h1 : P.a j₁ = x <;> by_cases h2 : P.a j₂ = x
    · rw [if_pos h1, if_pos h2] at heq
      have hv : (P.b j₁).1.val - (P.a j₁).1.val = (P.b j₂).1.val - (P.a j₂).1.val :=
        congrArg (fun p => p.2.1) heq
      have hb2 : (P.b j₁).2 = (P.b j₂).2 := congrArg (fun p => p.2.2) heq
      have hb1 : (P.b j₁).1 = (P.b j₂).1 := by
        apply Subtype.ext
        rw [h1, h2] at hv
        exact sub_left_injective hv
      have hbeq : P.b j₁ = P.b j₂ := Prod.ext hb1 hb2
      have hsup : (P.b j₁).1.val - x.1.val ∈ C.support := h1 ▸ hj₁.2.1
      obtain ⟨i₀, _, huniq⟩ := P.round.once x (P.b j₁) hsup
      have e1 : j₁ = i₀ := huniq j₁ ⟨hj₁.1, Or.inl ⟨h1, rfl⟩⟩
      have e2 : j₂ = i₀ := huniq j₂ ⟨hj₂.1, Or.inl ⟨h2, hbeq.symm⟩⟩
      exact e1.trans e2.symm
    · rw [if_pos h1, if_neg h2] at heq
      simp at heq
    · rw [if_neg h1, if_pos h2] at heq
      simp at heq
    · rw [if_neg h1, if_neg h2] at heq
      have hb1 : P.b j₁ = x := hj₁.2.2.resolve_left h1
      have hb2 : P.b j₂ = x := hj₂.2.2.resolve_left h2
      have hv : (P.b j₁).1.val - (P.a j₁).1.val = (P.b j₂).1.val - (P.a j₂).1.val :=
        congrArg (fun p => p.2.1) heq
      have ha2 : (P.a j₁).2 = (P.a j₂).2 := congrArg (fun p => p.2.2) heq
      have ha1 : (P.a j₁).1 = (P.a j₂).1 := by
        apply Subtype.ext
        rw [hb1, hb2] at hv
        exact sub_right_injective hv
      have haeq : P.a j₁ = P.a j₂ := Prod.ext ha1 ha2
      have hsup : x.1.val - (P.a j₁).1.val ∈ C.support := hb1 ▸ hj₁.2.1
      obtain ⟨i₀, _, huniq⟩ := P.round.once (P.a j₁) x hsup
      have e1 : j₁ = i₀ := huniq j₁ ⟨hj₁.1, Or.inl ⟨rfl, hb1⟩⟩
      have e2 : j₂ = i₀ := huniq j₂ ⟨hj₂.1, Or.inl ⟨haeq.symm, hb2⟩⟩
      exact e1.trans e2.symm
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  have hT : T.card = 2 * C.support.card * Fintype.card B := by
    simp [T, Finset.card_product, mul_assoc]
  exact hT ▸ hle

private lemma chainOp_bond_segment_le {V : Type} (a b : ℕ → V) (p : ℕ → ℝ) {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (j₀ L g : ℕ) (hsmall : 2 * θ * δ * g ≤ 1)
    (hp_nonneg : ∀ i < L, 0 ≤ p (j₀ + i))
    (hp_le : ∀ i < L, p (j₀ + i) ≤ δ / 2)
    (hdeg : ∀ x, ((Finset.range L).filter fun i =>
        p (j₀ + i) ≠ 0 ∧ (a (j₀ + i) = x ∨ b (j₀ + i) = x)).card ≤ g)
    (x : V) :
    chainOp a b p θ j₀ L (fun _ => 1) x ≤ Real.exp (2 * θ * g * δ) := by
  let N (k : ℕ) (y : V) : ℕ :=
    ((Finset.Ico k L).filter fun i => p (j₀ + i) ≠ 0 ∧ (a (j₀ + i) = y ∨ b (j₀ + i) = y)).card
  have hN_le : ∀ k y, N k y ≤ g := fun k y =>
    le_trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
      exact ⟨hi.1.2, hi.2⟩) (hdeg y)
  have hN_mono : ∀ k y, N (k + 1) y ≤ N k y := fun k y =>
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨by omega, hi.1.2⟩, hi.2⟩
  have hN_step : ∀ k < L, ∀ y, p (j₀ + k) ≠ 0 → (a (j₀ + k) = y ∨ b (j₀ + k) = y) →
      N k y = N (k + 1) y + 1 := by
    intro k hk y hp0 hy
    have hIco : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    simp only [N, hIco, Finset.filter_insert, if_pos (And.intro hp0 hy)]
    have hnot : k ∉ (Finset.Ico (k + 1) L).filter fun i =>
        p (j₀ + i) ≠ 0 ∧ (a (j₀ + i) = y ∨ b (j₀ + i) = y) := by simp
    simp [hnot]
  have hind : ∀ m ≤ L, ∀ y,
      chainOp a b p θ (j₀ + (L - m)) m (fun _ => 1) y ≤ 1 + 2 * θ * δ * (N (L - m) y : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      intro y
      simp only [chainOp]
      have h0 : 0 ≤ 2 * θ * δ * (N (L - 0) y : ℝ) := by positivity
      linarith
    | succ m ih =>
      intro y
      set k := L - (m + 1) with hk_def
      have hk : k < L := by omega
      have hk1 : L - m = k + 1 := by omega
      have hj1 : j₀ + k + 1 = j₀ + (k + 1) := by omega
      rw [chainOp_succ, hj1]
      have hy1 := ih (by omega) y
      rw [hk1] at hy1
      have h2 : 0 ≤ 2 * θ * δ := by positivity
      by_cases hy : y = a (j₀ + k) ∨ y = b (j₀ + k)
      · rw [if_pos hy]
        by_cases hp0 : p (j₀ + k) = 0
        · rw [hp0]
          have hNm : (N (k + 1) y : ℝ) ≤ (N k y : ℝ) := Nat.cast_le.mpr (hN_mono k y)
          have hmul : 2 * θ * δ * (N (k + 1) y : ℝ) ≤ 2 * θ * δ * (N k y : ℝ) :=
            mul_le_mul_of_nonneg_left hNm h2
          linarith
        · have hy2 := ih (by omega) (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y)
          rw [hk1] at hy2
          have hNg : (N (k + 1) (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y) : ℝ) ≤ (g : ℝ) :=
            Nat.cast_le.mpr (hN_le _ _)
          have hmul_g :
              2 * θ * δ * (N (k + 1) (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y) : ℝ) ≤
                2 * θ * δ * (g : ℝ) :=
            mul_le_mul_of_nonneg_left hNg h2
          have hy2_le : chainOp a b p θ (j₀ + (k + 1)) m (fun _ => 1)
              (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y) ≤ 2 := by linarith
          have hp_nn : 0 ≤ p (j₀ + k) := hp_nonneg k hk
          have hp_ub : p (j₀ + k) ≤ δ / 2 := hp_le k hk
          have hstep : (N k y : ℝ) = (N (k + 1) y : ℝ) + 1 := by
            have := hN_step k hk y hp0 (Or.imp Eq.symm Eq.symm hy)
            exact_mod_cast this
          have hprod : 2 * θ * p (j₀ + k) *
              chainOp a b p θ (j₀ + (k + 1)) m (fun _ => 1)
                (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y) ≤ 2 * θ * δ := by
            have hcoeff : 2 * θ * p (j₀ + k) ≤ θ * δ := by nlinarith
            have hcoeff_nn : 0 ≤ 2 * θ * p (j₀ + k) := by positivity
            nlinarith
          rw [hstep, mul_add, mul_one]
          linarith
      · rw [if_neg hy, add_zero]
        have hNm : (N (k + 1) y : ℝ) ≤ (N k y : ℝ) := Nat.cast_le.mpr (hN_mono k y)
        have hmul : 2 * θ * δ * (N (k + 1) y : ℝ) ≤ 2 * θ * δ * (N k y : ℝ) :=
          mul_le_mul_of_nonneg_left hNm h2
        linarith
  have hmain := hind L le_rfl x
  simp only [Nat.sub_self, add_zero] at hmain
  have hNg : (N 0 x : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr (hN_le 0 x)
  have h2 : 0 ≤ 2 * θ * δ := by positivity
  have hlin : 1 + 2 * θ * δ * (N 0 x : ℝ) ≤ 2 * θ * g * δ + 1 := by nlinarith
  exact le_trans hmain (le_trans hlin (Real.add_one_le_exp _))

private lemma chainOp_onsite_segment_le {V W : Type} (site : V → W) (a b : ℕ → V) (p : ℕ → ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (j₀ L m₀ : ℕ)
    (hp_unit : ∀ i < L, 0 ≤ p (j₀ + i) ∧ p (j₀ + i) ≤ 1)
    (hsite : ∀ i < L, site (a (j₀ + i)) = site (b (j₀ + i)))
    (hfew : ∀ u : W, ((Finset.range L).filter fun i => site (a (j₀ + i)) = u).card ≤ m₀)
    (x : V) :
    chainOp a b p θ j₀ L (fun _ => 1) x ≤ (1 + 2 * θ) ^ m₀ := by
  let S (k : ℕ) (u : W) : ℕ :=
    ((Finset.Ico k L).filter fun i => site (a (j₀ + i)) = u).card
  have hS_le : ∀ k u, S k u ≤ m₀ := fun k u =>
    le_trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
      exact ⟨hi.1.2, hi.2⟩) (hfew u)
  have hS_mono : ∀ k u, S (k + 1) u ≤ S k u := fun k u =>
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨by omega, hi.1.2⟩, hi.2⟩
  have hS_step : ∀ k < L, ∀ u, site (a (j₀ + k)) = u → S k u = S (k + 1) u + 1 := by
    intro k hk u hu
    have hIco : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    simp only [S, hIco, Finset.filter_insert, if_pos hu]
    have hnot : k ∉ (Finset.Ico (k + 1) L).filter fun i => site (a (j₀ + i)) = u := by simp
    simp [hnot]
  have h1θ : 1 ≤ 1 + 2 * θ := by linarith
  have hind : ∀ m ≤ L, ∀ y,
      chainOp a b p θ (j₀ + (L - m)) m (fun _ => 1) y ≤ (1 + 2 * θ) ^ (S (L - m) (site y)) := by
    intro m hm
    induction m with
    | zero =>
      intro y
      simp only [chainOp]
      exact pow_mono_of_one_le h1θ (Nat.zero_le _)
    | succ m ih =>
      intro y
      set k := L - (m + 1) with hk_def
      have hk : k < L := by omega
      have hk1 : L - m = k + 1 := by omega
      have hj1 : j₀ + k + 1 = j₀ + (k + 1) := by omega
      rw [chainOp_succ, hj1]
      have hy1 := ih (by omega) y
      rw [hk1] at hy1
      by_cases hy : y = a (j₀ + k) ∨ y = b (j₀ + k)
      · rw [if_pos hy]
        have hs_eq : site (a (j₀ + k)) = site y := by
          rcases hy with rfl | rfl
          · rfl
          · exact hsite k hk
        have hswap_site : site (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y) = site y := by
          rcases hy with rfl | rfl
          · rw [Equiv.swap_apply_left]; exact (hsite k hk).symm
          · rw [Equiv.swap_apply_right]; exact hsite k hk
        have hy2 := ih (by omega) (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y)
        rw [hk1, hswap_site] at hy2
        have hpk := hp_unit k hk
        have hpow_nn : 0 ≤ (1 + 2 * θ) ^ (S (k + 1) (site y)) :=
          pow_nonneg (by linarith) _
        have hcoeff_nn : 0 ≤ 2 * θ * p (j₀ + k) := by nlinarith [hpk.1]
        have hcoeff_ub : 2 * θ * p (j₀ + k) ≤ 2 * θ := by nlinarith [hpk.2]
        have hterm2 : 2 * θ * p (j₀ + k) *
            chainOp a b p θ (j₀ + (k + 1)) m (fun _ => 1)
              (Equiv.swap (a (j₀ + k)) (b (j₀ + k)) y) ≤
            2 * θ * (1 + 2 * θ) ^ (S (k + 1) (site y)) :=
          le_trans (mul_le_mul_of_nonneg_left hy2 hcoeff_nn)
            (mul_le_mul_of_nonneg_right hcoeff_ub hpow_nn)
        have hstep : S k (site y) = S (k + 1) (site y) + 1 := hS_step k hk (site y) hs_eq
        rw [hstep, pow_succ]
        linarith
      · rw [if_neg hy, add_zero]
        exact le_trans hy1 (pow_mono_of_one_le h1θ (hS_mono k (site y)))
  have hmain := hind L le_rfl x
  simp only [Nat.sub_self, add_zero] at hmain
  exact le_trans hmain (pow_mono_of_one_le h1θ (hS_le 0 (site x)))

private lemma chainOp_one_round_normal {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {E : Env (Slots (B := B) Λ)} {R N : ℕ} {δ θ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hfol : Follows E P.a P.b P.w P.σ P.Q R (R - 1) N δ)
    (hsmall : 2 * θ * δ * (2 * C.support.card * Fintype.card B) ≤ 1)
    {r : ℕ} (hr : r < N) (hnotseam : r % R ≠ R - 1) (x : Slots (B := B) Λ) :
    chainOp E.a E.b E.p θ (r * P.Q) P.Q (fun _ => 1) x ≤
      Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ) := by
  refine chainOp_bond_segment_le E.a E.b E.p hθ hδ (r * P.Q) P.Q
    (2 * C.support.card * Fintype.card B) (by exact_mod_cast hsmall) ?_ ?_ ?_ x
  · intro i hi
    exact (E.unit _).1
  · intro i hi
    have h := (hfol r hr i hi).2.2
    rw [h, if_neg hnotseam, add_zero]
    have hw := (P.w_unit hi).2
    nlinarith
  · intro y
    refine le_trans (Finset.card_le_card ?_) (bond_degree_le P y)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨hiQ, hp0, hab⟩ := hi
    obtain ⟨ha, hb, hp⟩ := hfol r hr i hiQ
    rw [ha, hb] at hab
    rw [hp, if_neg hnotseam, add_zero] at hp0
    have hw0 : P.w i ≠ 0 := by
      intro h0; apply hp0; rw [h0]; ring
    rcases P.round.kind i hiQ with ⟨hsup, _, _⟩ | ⟨_, hwz, _, _⟩
    · exact ⟨hiQ, hsup, hab⟩
    · exact absurd hwz hw0

private lemma chainOp_one_round_seam {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {E : Env (Slots (B := B) Λ)} {R N : ℕ} {δ θ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hfol : Follows E P.a P.b P.w P.σ P.Q R (R - 1) N δ)
    (hsmall : 2 * θ * δ * (2 * C.support.card * Fintype.card B) ≤ 1)
    {r : ℕ} (hr : r < N) (x : Slots (B := B) Λ) :
    chainOp E.a E.b E.p θ (r * P.Q) P.Q (fun _ => 1) x ≤
      (1 + 2 * θ) ^ m₀ * Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ) := by
  have hdecomp : chainOp E.a E.b E.p θ (r * P.Q) P.Q (fun _ => 1) x =
      chainOp E.a E.b E.p θ (r * P.Q) P.q
        (chainOp E.a E.b E.p θ (r * P.Q + P.q) (P.Q - P.q) (fun _ => 1)) x := by
    calc chainOp E.a E.b E.p θ (r * P.Q) P.Q (fun _ => 1) x
        = chainOp E.a E.b E.p θ (r * P.Q) (P.q + (P.Q - P.q)) (fun _ => 1) x := by
          rw [Nat.add_sub_of_le P.le]
      _ = chainOp E.a E.b E.p θ (r * P.Q) P.q
            (chainOp E.a E.b E.p θ (r * P.Q + P.q) (P.Q - P.q) (fun _ => 1)) x := by
          rw [chainOp_add]
  rw [hdecomp]
  have htail : ∀ y, chainOp E.a E.b E.p θ (r * P.Q + P.q) (P.Q - P.q) (fun _ => 1) y ≤
      (1 + 2 * θ) ^ m₀ := by
    intro y
    refine chainOp_onsite_segment_le (fun z : Slots (B := B) Λ => z.1) E.a E.b E.p hθ
      (r * P.Q + P.q) (P.Q - P.q) m₀ ?_ ?_ ?_ y
    · intro i _; exact E.unit _
    · intro i hi
      have hqi : P.q + i < P.Q := by omega
      obtain ⟨ha, hb, _⟩ := hfol r hr (P.q + i) hqi
      rw [show r * P.Q + P.q + i = r * P.Q + (P.q + i) by omega, ha, hb]
      have hfirst := P.first (P.q + i) hqi
      by_contra hne
      have : P.q + i < P.q := hfirst.mpr hne
      omega
    · intro u
      let S₁ := (Finset.range (P.Q - P.q)).filter fun i => (E.a (r * P.Q + P.q + i)).1 = u
      let S₂ := (Finset.range P.Q).filter fun j => (P.a j).1 = u ∧ (P.b j).1 = u
      refine le_trans ?_ (P.round.few u)
      refine Finset.card_le_card_of_injOn (fun i => P.q + i) ?_
        (fun a _ b _ h => Nat.add_left_cancel h)
      intro i hi
      simp only [S₁, S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hle := P.le
      have hqi : P.q + i < P.Q := by omega
      obtain ⟨ha, hb, _⟩ := hfol r hr (P.q + i) hqi
      rw [show r * P.Q + P.q + i = r * P.Q + (P.q + i) by omega, ha] at hi
      have heq : (P.a (P.q + i)).1 = (P.b (P.q + i)).1 := by
        by_contra hne
        have : P.q + i < P.q := (P.first (P.q + i) hqi).mpr hne
        omega
      exact ⟨hqi, hi.2, heq.symm.trans hi.2⟩
  have hhead : chainOp E.a E.b E.p θ (r * P.Q) P.q (fun _ => 1) x ≤
      Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ) := by
    refine chainOp_bond_segment_le E.a E.b E.p hθ hδ (r * P.Q) P.q
      (2 * C.support.card * Fintype.card B) (by exact_mod_cast hsmall) ?_ ?_ ?_ x
    · intro i _; exact (E.unit _).1
    · intro i hi
      have hiQ : i < P.Q := lt_of_lt_of_le hi P.le
      have hne : (P.a i).1 ≠ (P.b i).1 := (P.first i hiQ).mp hi
      have hσ : P.σ i = 0 := by
        rcases P.round.kind i hiQ with ⟨_, _, hσ⟩ | ⟨heq, _, _, _⟩
        · exact hσ
        · exact absurd heq hne
      have hp := (hfol r hr i hiQ).2.2
      rw [hp, hσ]
      have hw := (P.w_unit hiQ).2
      split_ifs <;> nlinarith
    · intro y
      refine le_trans (Finset.card_le_card ?_) (bond_degree_le P y)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hiQ : i < P.Q := lt_of_lt_of_le hi.1 P.le
      obtain ⟨ha, hb, _⟩ := hfol r hr i hiQ
      have hne : (P.a i).1 ≠ (P.b i).1 := (P.first i hiQ).mp hi.1
      have hsup : (P.b i).1.val - (P.a i).1.val ∈ C.support := by
        rcases P.round.kind i hiQ with ⟨hsup, _, _⟩ | ⟨heq, _, _, _⟩
        · exact hsup
        · exact absurd heq hne
      rw [ha, hb] at hi
      exact ⟨hiQ, hsup, hi.2.2⟩
  have h1 := chainOp_le_mul E.a E.b E.p hθ (fun l => (E.unit l).1) (r * P.Q) P.q htail x
  exact le_trans h1 (mul_le_mul_of_nonneg_left hhead (pow_nonneg (by linarith) m₀))

private lemma chainOp_rounds_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {E : Env (Slots (B := B) Λ)} {R N : ℕ} {δ θ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hfol : Follows E P.a P.b P.w P.σ P.Q R (R - 1) N δ)
    (hsmall : 2 * θ * δ * (2 * C.support.card * Fintype.card B) ≤ 1)
    (m r₀ : ℕ) (hN : r₀ + m ≤ N) (hmR : m ≤ R) (x : Slots (B := B) Λ) :
    chainOp E.a E.b E.p θ (r₀ * P.Q) (m * P.Q) (fun _ => 1) x ≤
      (if ∃ r, r₀ ≤ r ∧ r < r₀ + m ∧ r % R = R - 1 then (1 + 2 * θ) ^ m₀ else 1) *
        Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ * m) := by
  induction m generalizing r₀ x with
  | zero =>
    have hno : ¬ ∃ r, r₀ ≤ r ∧ r < r₀ ∧ r % R = R - 1 := by
      rintro ⟨r, h1, h2, _⟩; omega
    simp [chainOp, hno]
  | succ m ih =>
    have hsplit : (m + 1) * P.Q = P.Q + m * P.Q := by ring
    rw [hsplit, chainOp_add, show r₀ * P.Q + P.Q = (r₀ + 1) * P.Q by ring]
    let M' : ℝ :=
      (if ∃ r, r₀ + 1 ≤ r ∧ r < r₀ + 1 + m ∧ r % R = R - 1 then (1 + 2 * θ) ^ m₀ else 1) *
        Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ * m)
    have hM'_nn : 0 ≤ M' := by
      refine mul_nonneg ?_ (Real.exp_nonneg _)
      split_ifs
      · exact pow_nonneg (by linarith) m₀
      · norm_num
    have hinner : ∀ y, chainOp E.a E.b E.p θ ((r₀ + 1) * P.Q) (m * P.Q) (fun _ => 1) y ≤ M' :=
      fun y => ih (r₀ + 1) (by omega) (by omega) y
    have hstep := chainOp_le_mul E.a E.b E.p hθ (fun l => (E.unit l).1) (r₀ * P.Q) P.Q hinner x
    have hexp : Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ * m) *
        Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ) =
        Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    by_cases hseam : r₀ % R = R - 1
    · have hyes : ∃ r, r₀ ≤ r ∧ r < r₀ + (m + 1) ∧ r % R = R - 1 := ⟨r₀, le_rfl, by omega, hseam⟩
      have hno : ¬ ∃ r, r₀ + 1 ≤ r ∧ r < r₀ + 1 + m ∧ r % R = R - 1 := by
        rintro ⟨r, hr1, hr2, hrmod⟩
        have h1 := Nat.div_add_mod r R
        have h2 := Nat.div_add_mod r₀ R
        have hlt : r₀ / R < r / R := by
          by_contra hle
          push_neg at hle
          have := Nat.mul_le_mul_left R hle
          omega
        have hge : R * (r₀ / R + 1) ≤ R * (r / R) := Nat.mul_le_mul_left R hlt
        rw [mul_add, mul_one] at hge
        omega
      have hround := chainOp_one_round_seam P hδ hθ hfol hsmall (r := r₀) (by omega) x
      calc chainOp E.a E.b E.p θ (r₀ * P.Q) P.Q
            (chainOp E.a E.b E.p θ ((r₀ + 1) * P.Q) (m * P.Q) (fun _ => 1)) x
          ≤ M' * chainOp E.a E.b E.p θ (r₀ * P.Q) P.Q (fun _ => 1) x := hstep
        _ ≤ M' * ((1 + 2 * θ) ^ m₀ *
              Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ)) :=
            mul_le_mul_of_nonneg_left hround hM'_nn
        _ = (if ∃ r, r₀ ≤ r ∧ r < r₀ + (m + 1) ∧ r % R = R - 1 then (1 + 2 * θ) ^ m₀ else 1) *
              Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ *
                ((m + 1 : ℕ) : ℝ)) := by
            simp only [M', if_neg hno, if_pos hyes, one_mul]
            rw [← hexp]; ring
    · have hiff : (∃ r, r₀ ≤ r ∧ r < r₀ + (m + 1) ∧ r % R = R - 1) ↔
          (∃ r, r₀ + 1 ≤ r ∧ r < r₀ + 1 + m ∧ r % R = R - 1) := by
        constructor
        · rintro ⟨r, hr1, hr2, hrmod⟩
          have hne : r ≠ r₀ := fun h => hseam (h ▸ hrmod)
          exact ⟨r, by omega, by omega, hrmod⟩
        · rintro ⟨r, hr1, hr2, hrmod⟩
          exact ⟨r, by omega, by omega, hrmod⟩
      have hround := chainOp_one_round_normal P hδ hθ hfol hsmall (r := r₀) (by omega) hseam x
      calc chainOp E.a E.b E.p θ (r₀ * P.Q) P.Q
            (chainOp E.a E.b E.p θ ((r₀ + 1) * P.Q) (m * P.Q) (fun _ => 1)) x
          ≤ M' * chainOp E.a E.b E.p θ (r₀ * P.Q) P.Q (fun _ => 1) x := hstep
        _ ≤ M' * Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ) :=
            mul_le_mul_of_nonneg_left hround hM'_nn
        _ = (if ∃ r, r₀ ≤ r ∧ r < r₀ + (m + 1) ∧ r % R = R - 1 then (1 + 2 * θ) ^ m₀ else 1) *
              Real.exp (2 * θ * (2 * C.support.card * Fintype.card B : ℕ) * δ *
                ((m + 1 : ℕ) : ℝ)) := by
            dsimp only [M']
            rw [mul_assoc, hexp]
            congr 1
            exact if_congr hiff.symm rfl rfl

/-! ### Tilted coin bound (via `layer_factorial_bound` with factor `2`) -/

private lemma finRotate_val {N : ℕ} (x : Fin (N + 1)) :
    (finRotate (N + 1) x).val = (x.val + 1) % (N + 1) := by
  by_cases h : x.val < N
  · obtain ⟨y, rfl⟩ : ∃ y : Fin N, x = Fin.castAdd 1 y := ⟨⟨x.val, h⟩, Fin.ext rfl⟩
    rw [Nat.mod_eq_of_lt (by simp)]
    simp [finRotate] <;> omega
  · have hx : x = Fin.natAdd N (0 : Fin 1) := by
      apply Fin.ext
      simp only [Fin.val_natAdd, Fin.val_zero, add_zero]
      omega
    rw [hx]
    simp [finRotate]

private lemma tick_zero_val {N : ℕ} (l : ℕ) :
    (tick (0 : Fin (N + 1)) l).val = l % (N + 1) := by
  induction l with
  | zero => simp [tick]
  | succ l ih =>
    rw [tick_succ, finRotate_val, ih]
    rw [Nat.add_mod (l % (N + 1)), Nat.mod_mod, ← Nat.add_mod]

private lemma eq_of_mod_eq_of_lt {a m M l₁ l₂ : ℕ} (hm : m ≤ M)
    (h1a : a ≤ l₁) (h1b : l₁ < a + m) (h2a : a ≤ l₂) (h2b : l₂ < a + m)
    (hmod : l₁ % M = l₂ % M) : l₁ = l₂ := by
  have hd1 := Nat.div_add_mod l₁ M
  have hd2 := Nat.div_add_mod l₂ M
  have hq : l₁ / M = l₂ / M := by
    rcases lt_trichotomy (l₁ / M) (l₂ / M) with h | h | h
    · have hge : M * (l₁ / M + 1) ≤ M * (l₂ / M) := Nat.mul_le_mul_left M h
      rw [mul_add, mul_one] at hge
      omega
    · exact h
    · have hge : M * (l₂ / M + 1) ≤ M * (l₁ / M) := Nat.mul_le_mul_left M h
      rw [mul_add, mul_one] at hge
      omega
  rw [hq, hmod] at hd1
  exact hd1.symm.trans hd2

private lemma prob_coin_event_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ D : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) {R : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ ≤ 2) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ))
    (hR : 0 < R) (r₀ n : ℕ) (hn : n ≤ R) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ico (r₀ * P.Q) (r₀ * P.Q + n * P.Q)) :
    ∑ base, P.prob R δ D i F base *
      (if ∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true then (1 : ℝ) else 0) ≤
      ∏ l ∈ s, (2 * P.rate R δ (tick 0 l)) := by
  let t0 : Fin (P.last R + 1) := 0
  let S : Finset (Fin (P.last R + 1)) := s.image (tick t0)
  have hm : n * P.Q ≤ P.last R + 1 := by
    rw [P.last_succ hR]
    exact Nat.mul_le_mul_right P.Q hn
  have hinj : Set.InjOn (tick t0) (s : Set ℕ) := by
    intro l₁ hl₁ l₂ hl₂ heq
    have h1 := Finset.mem_Ico.mp (hs (Finset.mem_coe.mp hl₁))
    have h2 := Finset.mem_Ico.mp (hs (Finset.mem_coe.mp hl₂))
    have hmod : l₁ % (P.last R + 1) = l₂ % (P.last R + 1) := by
      have hv := congrArg Fin.val heq
      dsimp only [t0] at hv
      rwa [tick_zero_val, tick_zero_val] at hv
    exact eq_of_mod_eq_of_lt hm h1.1 h1.2 h2.1 h2.2 hmod
  have hbound := Exposure.layer_factorial_bound (finRotate (P.last R + 1)) (P.ma R) (P.mb R)
    (Field.pins (Pattern.inside B Λ D) 0 i F) (P.rate R δ) (P.rate_unit R hδ) S
  have hlhs :
      (∑ base, P.prob R δ D i F base *
        (if ∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true then (1 : ℝ) else 0)) =
      ∑ base, if ∀ t ∈ S, base t = true then
        Exposure.layerMass (finRotate (P.last R + 1)) (P.ma R) (P.mb R)
          (Field.pins (Pattern.inside B Λ D) 0 i F) (P.rate R δ) base else 0 := by
    refine Finset.sum_congr rfl fun base _ => ?_
    have hiff : (∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true) ↔
        (∀ t ∈ S, base t = true) := by
      constructor
      · intro h t ht
        rcases Finset.mem_image.mp ht with ⟨l, hl, rfl⟩
        exact h l hl
      · intro h l hl
        exact h (tick t0 l) (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
    by_cases h : ∀ t ∈ S, base t = true
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]; rfl
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
  have hrhs : (∏ t ∈ S, 2 * P.rate R δ t) = ∏ l ∈ s, (2 * P.rate R δ (tick 0 l)) :=
    Finset.prod_image hinj
  rw [hlhs, ← hrhs]
  convert hbound

/-- **One strand.** The window has `n` rounds and starts at the round `r₀`; it is not longer than a
period, so that its coins are different. -/
theorem moves_tail (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Λ D : Finset (Fin d → ℤ)) (P : Pattern C B Λ m₀) (R : ℕ) (δ : ℝ)
      (hδ : 0 ≤ δ ∧ δ ≤ 2) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (r₀ n A : ℕ)
      (α : Slots (B := B) Λ), 0 < R → K * δ ≤ 1 → n ≤ R →
        ∑ base, P.prob R δ D i F base *
          (if A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
            K * Real.exp (K * (δ * n) - 3 * A) := by
  let θ : ℝ := Real.exp 3
  let g : ℕ := 2 * C.support.card * Fintype.card B
  let K : ℝ := max ((1 + 2 * θ) ^ m₀) (2 * θ * g + 1)
  have hθ_pos : 0 < θ := Real.exp_pos 3
  have hθ_nn : 0 ≤ θ := le_of_lt hθ_pos
  have h1θ : 1 ≤ θ := Real.one_le_exp (by norm_num)
  have hK1 : 1 ≤ K := by
    refine le_trans ?_ (le_max_right _ _)
    have : 0 ≤ 2 * θ * (g : ℝ) := by positivity
    linarith
  refine ⟨K, hK1, ?_⟩
  intro Λ D P R δ hδ i F r₀ n A α hR hKδ hn
  let E₀ := P.env R δ hδ D i F (fun _ => false)
  let chains : Finset (Finset ℕ) :=
    (Finset.Ico (r₀ * P.Q) (r₀ * P.Q + n * P.Q)).powerset.filter
      (IsChain E₀.a E₀.b (r₀ * P.Q) (n * P.Q) α)
  have hmarkov : ∀ base,
      (if A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
        Real.exp (-3 * (A : ℝ)) * θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α) := by
    intro base
    split_ifs with hlt
    · have hle : θ ^ A ≤ θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α) :=
        pow_mono_of_one_le h1θ (Nat.le_of_lt hlt)
      have hmul1 : Real.exp (-3 * (A : ℝ)) * θ ^ A = 1 := by
        dsimp only [θ]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have : -3 * (A : ℝ) + (A : ℝ) * 3 = 0 := by ring
        rw [this, Real.exp_zero]
      calc (1 : ℝ) = Real.exp (-3 * (A : ℝ)) * θ ^ A := hmul1.symm
        _ ≤ Real.exp (-3 * (A : ℝ)) *
              θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    · exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg hθ_nn _)
  have hstep1 :
      ∑ base, P.prob R δ D i F base *
          (if A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
        Real.exp (-3 * (A : ℝ)) *
          ∑ base, P.prob R δ D i F base *
            θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun base _ => ?_
    have hp := P.prob_nonneg hδ D i F base
    calc P.prob R δ D i F base *
          (if A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0)
        ≤ P.prob R δ D i F base *
            (Real.exp (-3 * (A : ℝ)) *
              θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α)) :=
          mul_le_mul_of_nonneg_left (hmarkov base) hp
      _ = Real.exp (-3 * (A : ℝ)) *
            (P.prob R δ D i F base *
              θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α)) := by ring
  have hstep2 :
      ∑ base, P.prob R δ D i F base *
          θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α) ≤
        chainOp E₀.a E₀.b E₀.p θ (r₀ * P.Q) (n * P.Q) (fun _ => 1) α := by
    have hch : ∑ base, P.prob R δ D i F base *
          θ ^ ((P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α) ≤
        ∑ base, P.prob R δ D i F base *
          ∑ s ∈ chains, θ ^ s.card *
            (if ∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun base _ => ?_
      exact mul_le_mul_of_nonneg_left
        (theta_pow_moves_le_chainSum (P.env R δ hδ D i F base) (r₀ * P.Q) (n * P.Q) α hθ_nn)
        (P.prob_nonneg hδ D i F base)
    have hswap : ∑ base, P.prob R δ D i F base *
          ∑ s ∈ chains, θ ^ s.card *
            (if ∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true then (1 : ℝ) else 0) =
        ∑ s ∈ chains, θ ^ s.card *
          ∑ base, P.prob R δ D i F base *
            (if ∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun base _ => by ring
    have hbound : ∑ s ∈ chains, θ ^ s.card *
          ∑ base, P.prob R δ D i F base *
            (if ∀ l ∈ s, (P.env R δ hδ D i F base).coin l = true then (1 : ℝ) else 0) ≤
        ∑ s ∈ chains, θ ^ s.card * ∏ l ∈ s, (2 * E₀.p l) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsub : s ⊆ Finset.Ico (r₀ * P.Q) (r₀ * P.Q + n * P.Q) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      exact mul_le_mul_of_nonneg_left
        (prob_coin_event_le P hδ i F hR r₀ n hn s hsub) (pow_nonneg hθ_nn s.card)
    exact le_trans hch (by
      rw [hswap]
      exact le_trans hbound
        (le_of_eq (sum_isChain_eq_chainOp E₀.a E₀.b E₀.p θ (r₀ * P.Q) (n * P.Q) α)))
  have h2θg_le : 2 * θ * (g : ℝ) ≤ K := by
    have : 2 * θ * (g : ℝ) + 1 ≤ K := le_max_right _ _
    linarith
  have hsmall : 2 * θ * δ * (2 * C.support.card * Fintype.card B) ≤ 1 := by
    have hcast : (2 : ℝ) * (C.support.card : ℝ) * (Fintype.card B : ℝ) = (g : ℝ) := by
      dsimp only [g]; push_cast; ring
    rw [hcast]
    have h1 : 2 * θ * δ * (g : ℝ) = (2 * θ * (g : ℝ)) * δ := by ring
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_right h2θg_le hδ.1) hKδ
  have hstep3 : chainOp E₀.a E₀.b E₀.p θ (r₀ * P.Q) (n * P.Q) (fun _ => 1) α ≤
      K * Real.exp (K * (δ * n)) := by
    have hfol := P.env_follows hδ D i F (fun _ => false) hR (r₀ + n)
    have hr := chainOp_rounds_le P hR hδ.1 hθ_nn hfol hsmall n r₀ le_rfl hn α
    have hpref : (if ∃ r, r₀ ≤ r ∧ r < r₀ + n ∧ r % R = R - 1 then (1 + 2 * θ) ^ m₀ else 1) ≤ K := by
      split_ifs
      · exact le_max_left _ _
      · exact hK1
    have hexp_le : Real.exp (2 * θ * (g : ℝ) * δ * (n : ℝ)) ≤ Real.exp (K * (δ * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hδn : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ.1 (Nat.cast_nonneg n)
      have heq : 2 * θ * (g : ℝ) * δ * (n : ℝ) = (2 * θ * (g : ℝ)) * (δ * (n : ℝ)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h2θg_le hδn
    exact le_trans hr (mul_le_mul hpref hexp_le (Real.exp_nonneg _) (by linarith))
  calc ∑ base, P.prob R δ D i F base *
        (if A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0)
      ≤ Real.exp (-3 * (A : ℝ)) * (K * Real.exp (K * (δ * n))) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (Real.exp_nonneg _))
    _ = K * Real.exp (K * (δ * n) - 3 * A) := by
        rw [show Real.exp (-3 * (A : ℝ)) * (K * Real.exp (K * (δ * n))) =
              K * (Real.exp (K * (δ * n)) * Real.exp (-3 * (A : ℝ))) by ring, ← Real.exp_add]
        congr 2; ring

/-! ### Displacement and lattice sums for `calm` -/

private lemma step_norm_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {E : Env (Slots (B := B) Λ)}
    (hl : ∀ l, ∃ k < P.Q, E.a l = P.a k ∧ E.b l = P.b k) (l : ℕ) :
    ‖st (E.b l) - st (E.a l)‖ ≤ 1 + ∑ v ∈ C.support, ‖v‖ := by
  obtain ⟨k, hk, ha, hb⟩ := hl l
  rw [ha, hb]
  rcases P.round.kind k hk with ⟨hmem, _, _⟩ | ⟨heq, _, _, _⟩
  · have hle : ‖st (P.b k) - st (P.a k)‖ ≤ ∑ v ∈ C.support, ‖v‖ :=
      Finset.single_le_sum (fun v _ => norm_nonneg v) hmem
    linarith
  · have h0 : st (P.b k) - st (P.a k) = 0 := by simp [st, heq]
    rw [h0, norm_zero]
    have hsum : 0 ≤ ∑ v ∈ C.support, ‖v‖ := Finset.sum_nonneg (fun v _ => norm_nonneg v)
    linarith

private lemma dist_pos_le_moves {V : Type} (E : Env V) (site : V → Fin d → ℤ) {rA : ℝ}
    (hrA : ∀ l, ‖site (E.b l) - site (E.a l)‖ ≤ rA) (c j : ℕ) (α : V) :
    ‖site (E.pos c j α) - site α‖ ≤ (E.moves c j α : ℝ) * rA := by
  induction j with
  | zero => simp [Env.pos, Env.moves]
  | succ j ih =>
    have hmoves : E.moves c (j + 1) α =
        E.moves c j α + if E.Touch c j α ∧ E.coin (c + j) = true then 1 else 0 := by
      have hnot : j ∉ (Finset.range j).filter fun k => E.Touch c k α ∧ E.coin (c + k) = true := by
        simp
      by_cases h : E.Touch c j α ∧ E.coin (c + j) = true <;>
        simp [Env.moves, Finset.range_add_one, Finset.filter_insert, h, hnot]
    by_cases h : E.Touch c j α ∧ E.coin (c + j) = true
    · rw [if_pos h] at hmoves
      have hpos : E.pos c (j + 1) α = Equiv.swap (E.a (c + j)) (E.b (c + j)) (E.pos c j α) := by
        rw [Env.pos_succ]; simp [Env.move, h.2]
      have hstep : ‖site (E.pos c (j + 1) α) - site (E.pos c j α)‖ ≤ rA := by
        rw [hpos]
        rcases h.1 with ha | hb
        · rw [ha, Equiv.swap_apply_left]; exact hrA (c + j)
        · rw [hb, Equiv.swap_apply_right, norm_sub_rev]; exact hrA (c + j)
      have htri : ‖site (E.pos c (j + 1) α) - site α‖ ≤
          ‖site (E.pos c (j + 1) α) - site (E.pos c j α)‖ + ‖site (E.pos c j α) - site α‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (site (E.pos c (j + 1) α) - site (E.pos c j α)) (site (E.pos c j α) - site α)
      rw [hmoves]
      push_cast
      rw [add_mul, one_mul]
      linarith
    · rw [if_neg h, add_zero] at hmoves
      have hpos : E.pos c (j + 1) α = E.pos c j α := by
        rw [Env.pos_succ]
        simp only [Env.move]
        by_cases hc : E.coin (c + j) = true
        · rw [if_pos hc]
          have hnt : ¬ E.Touch c j α := fun ht => h ⟨ht, hc⟩
          simp only [Env.Touch, not_or] at hnt
          exact Equiv.swap_apply_of_ne_of_ne hnt.1 hnt.2
        · rw [if_neg hc]; rfl
      rw [hpos, hmoves]
      exact ih

private lemma moves_mono {V : Type} (E : Env V) (c : ℕ) {j m : ℕ} (hjm : j ≤ m) (α : V) :
    E.moves c j α ≤ E.moves c m α := by
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨by omega, hk.2⟩

private lemma int_norm_nat (k : ℕ) : ‖(k : ℤ)‖ = (k : ℝ) := by
  rw [Int.norm_eq_abs]
  simp

private lemma int_norm_eq_natAbs (z : ℤ) : ‖z‖ = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    exact int_norm_nat z.natAbs
  · conv_lhs => rw [h]
    rw [norm_neg]
    exact int_norm_nat z.natAbs

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ m ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r]
  have hmul : (∑ m ∈ Finset.range N, r ^ m) * (1 - r) = 1 - r ^ N := by
    have h := geom_sum_mul r N
    linear_combination -h
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith

private lemma sum_exp_int_le {c S : ℝ} (hc : 0 < c) (hS : 1 ≤ S) (M : ℕ) :
    ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-max 0 ((‖z‖ - S) / c)) ≤
      (4 + 2 / (1 - Real.exp (-1 / c))) * S := by
  let f : ℕ → ℝ := fun k => Real.exp (-max 0 (((k : ℝ) - S) / c))
  have hf_eq : ∀ z : ℤ, Real.exp (-max 0 ((‖z‖ - S) / c)) = f z.natAbs := fun z => by
    simp only [f, int_norm_eq_natAbs]
  have hsym : ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f z.natAbs ≤
      2 * ∑ k ∈ Finset.range (M + 1), f k := by
    let A : Finset ℤ := (Finset.range (M + 1)).image (fun k : ℕ => (k : ℤ))
    let B : Finset ℤ := (Finset.range (M + 1)).image (fun k : ℕ => -(k : ℤ))
    have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ A ∪ B := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      have hnat : z.natAbs < M + 1 := by omega
      rw [Finset.mem_union]
      rcases Int.natAbs_eq z with h | h
      · left
        exact Finset.mem_image.mpr ⟨z.natAbs, Finset.mem_range.mpr hnat, h.symm⟩
      · right
        exact Finset.mem_image.mpr ⟨z.natAbs, Finset.mem_range.mpr hnat, h.symm⟩
    have h1 : ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f z.natAbs ≤ ∑ z ∈ A ∪ B, f z.natAbs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => Real.exp_nonneg _
    have h2 : ∑ z ∈ A ∪ B, f z.natAbs ≤ ∑ z ∈ A, f z.natAbs + ∑ z ∈ B, f z.natAbs := by
      have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun z : ℤ => f z.natAbs)
      have hi : 0 ≤ ∑ z ∈ A ∩ B, f z.natAbs := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      linarith
    have hA : ∑ z ∈ A, f z.natAbs = ∑ k ∈ Finset.range (M + 1), f k := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hB : ∑ z ∈ B, f z.natAbs = ∑ k ∈ Finset.range (M + 1), f k := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun k _ => by simp
    linarith
  let K₀ : ℕ := ⌊S⌋₊ + 1
  have hpart1 : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < K₀), f k ≤ 2 * S := by
    have h1 : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < K₀), f k ≤
        ∑ _k ∈ (Finset.range (M + 1)).filter (fun k => k < K₀), (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [f]
      have : -max 0 (((k : ℝ) - S) / c) ≤ 0 := by linarith [le_max_left (0 : ℝ) (((k : ℝ) - S) / c)]
      exact Real.exp_le_one_iff.mpr this
    have hcard : ((Finset.range (M + 1)).filter (fun k => k < K₀)).card ≤ K₀ := by
      have hsub : (Finset.range (M + 1)).filter (fun k => k < K₀) ⊆ Finset.range K₀ := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hK₀ : (K₀ : ℝ) ≤ 2 * S := by
      simp only [K₀, Nat.cast_add, Nat.cast_one]
      have hfl : (⌊S⌋₊ : ℝ) ≤ S := Nat.floor_le (by linarith)
      linarith
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact le_trans h1 (le_trans (Nat.cast_le.mpr hcard) hK₀)
  have hpart2 : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => ¬ k < K₀), f k ≤
      (1 / (1 - Real.exp (-1 / c))) * S := by
    let S₂ := (Finset.range (M + 1)).filter (fun k => ¬ k < K₀)
    have hle1 : ∑ k ∈ S₂, f k ≤ ∑ k ∈ S₂, (Real.exp (-1 / c)) ^ (k - K₀) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_range, not_lt] at hk
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hfloor : S < (K₀ : ℝ) := by
        simp only [K₀, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one S
      have hk_sub : ((k - K₀ : ℕ) : ℝ) = (k : ℝ) - (K₀ : ℝ) := Nat.cast_sub hk.2
      have harg : ((k - K₀ : ℕ) : ℝ) / c ≤ max 0 (((k : ℝ) - S) / c) := by
        refine le_trans ?_ (le_max_right _ _)
        rw [hk_sub]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
      have hmul : ((k - K₀ : ℕ) : ℝ) * (-1 / c) = -(((k - K₀ : ℕ) : ℝ) / c) := by ring
      linarith
    have hinj : Set.InjOn (fun k => k - K₀) (S₂ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, not_lt] at hk₁ hk₂
      omega
    have hsub : S₂.image (fun k => k - K₀) ⊆ Finset.range (M + 1) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      simp only [S₂, Finset.mem_filter, Finset.mem_range, not_lt] at hk ⊢
      omega
    have hlt1 : Real.exp (-1 / c) < 1 := Real.exp_lt_one_iff.mpr (by rw [div_lt_iff₀ hc]; linarith)
    have hinv_nn : 0 ≤ 1 / (1 - Real.exp (-1 / c)) :=
      div_nonneg zero_le_one (by linarith)
    calc ∑ k ∈ S₂, f k
        ≤ ∑ k ∈ S₂, (Real.exp (-1 / c)) ^ (k - K₀) := hle1
      _ = ∑ m ∈ S₂.image (fun k => k - K₀), (Real.exp (-1 / c)) ^ m :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ m ∈ Finset.range (M + 1), (Real.exp (-1 / c)) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => pow_nonneg (Real.exp_nonneg _) m
      _ ≤ 1 / (1 - Real.exp (-1 / c)) := geom_sum_le_inv (Real.exp_nonneg _) hlt1 (M + 1)
      _ ≤ (1 / (1 - Real.exp (-1 / c))) * S := by nlinarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun k => k < K₀) f
  have hcomb : 2 * (2 * S + (1 / (1 - Real.exp (-1 / c))) * S) =
      (4 + 2 / (1 - Real.exp (-1 / c))) * S := by ring
  simp_rw [hf_eq]
  linarith

private lemma sum_exp_lattice_le {rA S : ℝ} (hrA : 0 < rA) (hS : 1 ≤ S)
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) :
    ∑ y ∈ Λ, Real.exp (-max 0 ((‖y - x₀‖ - S) / rA)) ≤
      (if d = 0 then (1 : ℝ) else (4 + 2 / (1 - Real.exp (-1 / ((d : ℝ) * rA)))) ^ d) * S ^ d := by
  by_cases hd : d = 0
  · subst hd
    simp only [if_true, pow_zero, mul_one]
    have h1 : ∑ y ∈ Λ, Real.exp (-max 0 ((‖y - x₀‖ - S) / rA)) ≤ ∑ _y ∈ Λ, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have : -max 0 ((‖y - x₀‖ - S) / rA) ≤ 0 := by
        linarith [le_max_left (0 : ℝ) ((‖y - x₀‖ - S) / rA)]
      exact Real.exp_le_one_iff.mpr this
    have hcard : Λ.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact le_trans h1 (by exact_mod_cast hcard)
  · simp only [if_neg hd]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let c : ℝ := (d : ℝ) * rA
    have hc : 0 < c := mul_pos hd_pos hrA
    let f : ℤ → ℝ := fun z => Real.exp (-max 0 ((‖z‖ - S) / c))
    have hpt : ∀ y : Fin d → ℤ,
        Real.exp (-max 0 ((‖y - x₀‖ - S) / rA)) ≤ ∏ i : Fin d, f (y i - x₀ i) := by
      intro y
      dsimp only [f]
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have hcoord : ∀ i : Fin d,
          max 0 ((‖y i - x₀ i‖ - S) / c) ≤ max 0 ((‖y - x₀‖ - S) / c) := by
        intro i
        have hle : ‖(y - x₀) i‖ ≤ ‖y - x₀‖ := norm_le_pi_norm (y - x₀) i
        have hdiv : (‖y i - x₀ i‖ - S) / c ≤ (‖y - x₀‖ - S) / c :=
          div_le_div_of_nonneg_right (by simpa using sub_le_sub_right hle S) (le_of_lt hc)
        exact max_le_max_left 0 hdiv
      have hsum : ∑ i : Fin d, max 0 ((‖y i - x₀ i‖ - S) / c) ≤
          (d : ℝ) * max 0 ((‖y - x₀‖ - S) / c) := by
        calc ∑ i : Fin d, max 0 ((‖y i - x₀ i‖ - S) / c)
            ≤ ∑ _i : Fin d, max 0 ((‖y - x₀‖ - S) / c) :=
              Finset.sum_le_sum fun i _ => hcoord i
          _ = (d : ℝ) * max 0 ((‖y - x₀‖ - S) / c) := by simp
      have hscale : (d : ℝ) * max 0 ((‖y - x₀‖ - S) / c) = max 0 ((‖y - x₀‖ - S) / rA) := by
        have hdiv : (d : ℝ) * ((‖y - x₀‖ - S) / c) = (‖y - x₀‖ - S) / rA := by
          dsimp only [c]
          rw [← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt hd_pos)]
        rcases le_total 0 ((‖y - x₀‖ - S) / c) with h | h
        · have h' : 0 ≤ (‖y - x₀‖ - S) / rA := by
            rw [← hdiv]; exact mul_nonneg (le_of_lt hd_pos) h
          rw [max_eq_right h, max_eq_right h', hdiv]
        · have h' : (‖y - x₀‖ - S) / rA ≤ 0 := by
            rw [← hdiv]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd_pos) h
          rw [max_eq_left h, max_eq_left h', mul_zero]
      rw [Finset.sum_neg_distrib]
      linarith
    let M : ℕ := Λ.sup fun y => Finset.univ.sup fun i : Fin d => (y i - x₀ i).natAbs
    let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    let φ : ↥Λ → (Fin d → ↥I) := fun y i =>
      ⟨y.val i - x₀ i, by
        have h1 : (y.val i - x₀ i).natAbs ≤
            Finset.univ.sup (fun j : Fin d => (y.val j - x₀ j).natAbs) :=
          Finset.le_sup (f := fun j : Fin d => (y.val j - x₀ j).natAbs) (Finset.mem_univ i)
        have h2 : Finset.univ.sup (fun j : Fin d => (y.val j - x₀ j).natAbs) ≤ M :=
          Finset.le_sup (f := fun w => Finset.univ.sup fun j : Fin d => (w j - x₀ j).natAbs) y.prop
        have hle : (y.val i - x₀ i).natAbs ≤ M := le_trans h1 h2
        simp only [I, Finset.mem_Icc]
        omega⟩
    have hφ_inj : Function.Injective φ := by
      intro y₁ y₂ heq
      apply Subtype.ext
      ext i
      have hi := congrArg (fun g => (g i).val) heq
      simp only [φ] at hi
      omega
    have h1d := sum_exp_int_le hc hS M
    have hsum_nn : 0 ≤ ∑ z ∈ I, f z := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    calc ∑ y ∈ Λ, Real.exp (-max 0 ((‖y - x₀‖ - S) / rA))
        ≤ ∑ y ∈ Λ, ∏ i : Fin d, f (y i - x₀ i) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = ∑ y : ↥Λ, ∏ i : Fin d, f (φ y i).val := by
          rw [← Finset.sum_coe_sort]
      _ = ∑ g ∈ Finset.univ.image φ, ∏ i : Fin d, f (g i).val := by
          rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
      _ ≤ ∑ g : Fin d → ↥I, ∏ i : Fin d, f (g i).val :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun g _ _ => Finset.prod_nonneg fun i _ => Real.exp_nonneg _
      _ = ∏ _i : Fin d, ∑ z : ↥I, f z.val :=
          (Fintype.prod_sum (fun (_ : Fin d) (z : ↥I) => f z.val)).symm
      _ = (∑ z ∈ I, f z) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_coe_sort]
      _ ≤ ((4 + 2 / (1 - Real.exp (-1 / c))) * S) ^ d :=
          pow_le_pow_left₀ hsum_nn h1d d
      _ = (4 + 2 / (1 - Real.exp (-1 / ((d : ℝ) * rA)))) ^ d * S ^ d := by
          rw [mul_pow]

private lemma sum_slots {B : Type} [Fintype B] (Λ : Finset (Fin d → ℤ))
    (g : (Fin d → ℤ) → ℝ) :
    ∑ α : Slots (B := B) Λ, g (st α) = (Fintype.card B : ℝ) * ∑ y ∈ Λ, g y := by
  change ∑ α : ↥Λ × B, g α.1.val = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_coe_sort]

/-- **All strands that come near `x₀`.** -/
theorem calm (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Λ D : Finset (Fin d → ℤ)) (P : Pattern C B Λ m₀) (R : ℕ) (δ : ℝ)
      (hδ : 0 ≤ δ ∧ δ ≤ 2) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (r₀ n A : ℕ)
      (x₀ : Fin d → ℤ) (S : ℝ), 0 < R → K * δ ≤ 1 → n ≤ R → K * (δ * n) ≤ A → 1 ≤ S →
        ∑ base, P.prob R δ D i F base *
          (if ∃ α, (∃ j ≤ n * P.Q,
              ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) j α) - x₀‖ ≤ S) ∧
              A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
            K * S ^ d * Real.exp (-A) := by
  obtain ⟨K₁, hK₁1, htail⟩ := moves_tail C B m₀
  let rA : ℝ := 1 + ∑ v ∈ C.support, ‖v‖
  have hrA_ge : 1 ≤ rA := by
    have : 0 ≤ ∑ v ∈ C.support, ‖v‖ := Finset.sum_nonneg fun v _ => norm_nonneg v
    linarith
  have hrA_pos : 0 < rA := by linarith
  let C_lat : ℝ :=
    if d = 0 then (1 : ℝ) else (4 + 2 / (1 - Real.exp (-1 / ((d : ℝ) * rA)))) ^ d
  let K : ℝ := max K₁ (K₁ * Real.exp 1 * (Fintype.card B : ℝ) * C_lat)
  have hK₁_le : K₁ ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := le_trans hK₁1 hK₁_le
  refine ⟨K, hK1, ?_⟩
  intro Λ D P R δ hδ i F r₀ n A x₀ S hR hKδ hn hKA hS
  let thresh : Slots (B := B) Λ → ℕ := fun α =>
    max A (⌈(‖st α - x₀‖ - S) / rA⌉₊ - 1)
  have hunion : ∀ base,
      (if ∃ α, (∃ j ≤ n * P.Q,
            ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) j α) - x₀‖ ≤ S) ∧
            A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
        ∑ α : Slots (B := B) Λ,
          if thresh α < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then
            (1 : ℝ) else 0 := by
    intro base
    split_ifs with hex
    · obtain ⟨α, ⟨j, hj, hnear⟩, hA⟩ := hex
      let E := P.env R δ hδ D i F base
      change A < E.moves (r₀ * P.Q) (n * P.Q) α at hA
      have hdisp : ‖st (E.pos (r₀ * P.Q) j α) - st α‖ ≤
          (E.moves (r₀ * P.Q) (n * P.Q) α : ℝ) * rA := by
        have h1 := dist_pos_le_moves E st
          (step_norm_le P (P.env_listed hδ D i F base)) (r₀ * P.Q) j α
        have h2 : (E.moves (r₀ * P.Q) j α : ℝ) ≤ (E.moves (r₀ * P.Q) (n * P.Q) α : ℝ) :=
          Nat.cast_le.mpr (moves_mono E (r₀ * P.Q) hj α)
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hrA_pos))
      have htri : ‖st α - x₀‖ ≤ ‖st (E.pos (r₀ * P.Q) j α) - st α‖ +
          ‖st (E.pos (r₀ * P.Q) j α) - x₀‖ := by
        have hrev : ‖st α - st (E.pos (r₀ * P.Q) j α)‖ = ‖st (E.pos (r₀ * P.Q) j α) - st α‖ :=
          norm_sub_rev _ _
        have hadd := norm_add_le (st α - st (E.pos (r₀ * P.Q) j α))
          (st (E.pos (r₀ * P.Q) j α) - x₀)
        simpa [sub_add_sub_cancel, hrev] using hadd
      have hdiv : (‖st α - x₀‖ - S) / rA ≤ (E.moves (r₀ * P.Q) (n * P.Q) α : ℝ) := by
        rw [div_le_iff₀ hrA_pos]
        linarith
      have hceil : ⌈(‖st α - x₀‖ - S) / rA⌉₊ ≤ E.moves (r₀ * P.Q) (n * P.Q) α :=
        Nat.ceil_le.mpr hdiv
      have hth : thresh α < E.moves (r₀ * P.Q) (n * P.Q) α := by
        dsimp only [thresh]
        exact max_lt hA (by omega)
      have hle := Finset.single_le_sum
        (f := fun β : Slots (B := B) Λ =>
          if thresh β < E.moves (r₀ * P.Q) (n * P.Q) β then (1 : ℝ) else 0)
        (fun β _ => by split_ifs <;> norm_num) (Finset.mem_univ α)
      rwa [if_pos hth] at hle
    · exact Finset.sum_nonneg fun β _ => by split_ifs <;> norm_num
  have hK₁δ : K₁ * δ ≤ 1 := by nlinarith [hδ.1]
  have hK₁A : K₁ * (δ * n) ≤ A := by
    have hδn : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ.1 (Nat.cast_nonneg n)
    nlinarith
  have hterm : ∀ α : Slots (B := B) Λ,
      K₁ * Real.exp (K₁ * (δ * n) - 3 * (thresh α : ℝ)) ≤
        K₁ * Real.exp 1 * Real.exp (-(A : ℝ)) *
          Real.exp (-max 0 ((‖st α - x₀‖ - S) / rA)) := by
    intro α
    have hA_le : (A : ℝ) ≤ (thresh α : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hD_le : max 0 ((‖st α - x₀‖ - S) / rA) - 1 ≤ (thresh α : ℝ) := by
      have h1 : (‖st α - x₀‖ - S) / rA - 1 ≤ (thresh α : ℝ) := by
        cases hb : ⌈(‖st α - x₀‖ - S) / rA⌉₊ with
        | zero =>
          have hz : (‖st α - x₀‖ - S) / rA ≤ 0 := Nat.ceil_eq_zero.mp hb
          linarith [Nat.cast_nonneg (α := ℝ) (thresh α)]
        | succ m =>
          have hle : (‖st α - x₀‖ - S) / rA ≤ ((m + 1 : ℕ) : ℝ) := hb ▸ Nat.le_ceil _
          have hm : (m : ℝ) ≤ (thresh α : ℝ) := by
            have : m ≤ thresh α := by
              dsimp only [thresh]; rw [hb]; simp
            exact Nat.cast_le.mpr this
          push_cast at hle
          linarith
      rcases max_cases (0 : ℝ) ((‖st α - x₀‖ - S) / rA) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Nat.cast_nonneg (α := ℝ) (thresh α)]
      · rw [h]; exact h1
    have hexp : K₁ * (δ * n) - 3 * (thresh α : ℝ) ≤
        1 - (A : ℝ) - max 0 ((‖st α - x₀‖ - S) / rA) := by linarith
    have hmul : K₁ * Real.exp (1 - (A : ℝ) - max 0 ((‖st α - x₀‖ - S) / rA)) =
        K₁ * Real.exp 1 * Real.exp (-(A : ℝ)) *
          Real.exp (-max 0 ((‖st α - x₀‖ - S) / rA)) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by linarith)
  have hsum_swap :
      ∑ base, P.prob R δ D i F base *
          (if ∃ α, (∃ j ≤ n * P.Q,
                ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) j α) - x₀‖ ≤ S) ∧
                A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
        ∑ α : Slots (B := B) Λ,
          ∑ base, P.prob R δ D i F base *
            (if thresh α < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then
              (1 : ℝ) else 0) := by
    calc ∑ base, P.prob R δ D i F base *
            (if ∃ α, (∃ j ≤ n * P.Q,
                  ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) j α) - x₀‖ ≤ S) ∧
                  A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0)
        ≤ ∑ base, P.prob R δ D i F base *
            ∑ α : Slots (B := B) Λ,
              if thresh α < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then
                (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun base _ =>
            mul_le_mul_of_nonneg_left (hunion base) (P.prob_nonneg hδ D i F base)
      _ = ∑ α : Slots (B := B) Λ,
            ∑ base, P.prob R δ D i F base *
              (if thresh α < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then
                (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
  have hlat := sum_exp_lattice_le hrA_pos hS Λ x₀
  have hcoeff_nn : 0 ≤ K₁ * Real.exp 1 * Real.exp (-(A : ℝ)) := by
    have : 0 ≤ K₁ := by linarith
    positivity
  have hK_right : K₁ * Real.exp 1 * (Fintype.card B : ℝ) * C_lat ≤ K := le_max_right _ _
  have hSd_nn : 0 ≤ S ^ d * Real.exp (-(A : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith) d) (Real.exp_nonneg _)
  calc ∑ base, P.prob R δ D i F base *
        (if ∃ α, (∃ j ≤ n * P.Q,
              ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) j α) - x₀‖ ≤ S) ∧
              A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0)
      ≤ ∑ α : Slots (B := B) Λ, K₁ * Real.exp (K₁ * (δ * n) - 3 * (thresh α : ℝ)) :=
        le_trans hsum_swap (Finset.sum_le_sum fun α _ =>
          htail Λ D P R δ hδ i F r₀ n (thresh α) α hR hK₁δ hn)
    _ ≤ ∑ α : Slots (B := B) Λ,
          K₁ * Real.exp 1 * Real.exp (-(A : ℝ)) *
            Real.exp (-max 0 ((‖st α - x₀‖ - S) / rA)) :=
        Finset.sum_le_sum fun α _ => hterm α
    _ = K₁ * Real.exp 1 * Real.exp (-(A : ℝ)) *
          ((Fintype.card B : ℝ) * ∑ y ∈ Λ, Real.exp (-max 0 ((‖y - x₀‖ - S) / rA))) := by
        rw [← Finset.mul_sum]
        congr 1
        exact sum_slots Λ (fun y => Real.exp (-max 0 ((‖y - x₀‖ - S) / rA)))
    _ ≤ K₁ * Real.exp 1 * Real.exp (-(A : ℝ)) * ((Fintype.card B : ℝ) * (C_lat * S ^ d)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlat (Nat.cast_nonneg _)) hcoeff_nn
    _ = (K₁ * Real.exp 1 * (Fintype.card B : ℝ) * C_lat) * (S ^ d * Real.exp (-(A : ℝ))) := by
        ring
    _ ≤ K * (S ^ d * Real.exp (-(A : ℝ))) :=
        mul_le_mul_of_nonneg_right hK_right hSd_nn
    _ = K * S ^ d * Real.exp (-A) := by ring

end HeisenbergDyson
