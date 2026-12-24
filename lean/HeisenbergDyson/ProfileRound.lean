-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Mesh
public import HeisenbergDyson.BlockFacts

@[expose] public section

/-!
# From the profile at the starts of the rounds to a profile for all layers

The profile is given at the starts of the rounds. Inside a round it follows the free layers to first
order, so that the defect of each layer is of second order in the step, apart from the last layer of
the round, where the whole difference to the next round appears.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}

/-- The generator of the bonds of one round, in the time unit of the coupling. -/
def listGen (C : FiniteRangeCoupling d) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
    (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ) : ℝ :=
  ∑ i ∈ Finset.range Q, C.wSite * w i / 2 * (f (Equiv.swap (a i) (b i) x) - f x)

/-- The mean over the slots of each site. -/
def siteMean (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ) : ℝ :=
  (Fintype.card B : ℝ)⁻¹ * ∑ e, f (x.1, e)

/-- The profile of the round `r`, after the seam if the round contains it. -/
def seamed (s r : ℕ) (f : Slots (B := B) Λ → ℝ) : Slots (B := B) Λ → ℝ :=
  if r = s then siteMean f else f

/-! ### Auxiliary lemmas -/

private lemma swap_congr_dec {V : Type} {d₁ d₂ : DecidableEq V} (a b : V) :
    @Equiv.swap V d₁ a b = @Equiv.swap V d₂ a b := by
  have hd : d₁ = d₂ := funext fun x => funext fun y =>
    match d₁ x y, d₂ x y with
    | Decidable.isTrue _, Decidable.isTrue _ => rfl
    | Decidable.isFalse _, Decidable.isFalse _ => rfl
    | Decidable.isTrue h₁, Decidable.isFalse h₂ => absurd h₁ h₂
    | Decidable.isFalse h₁, Decidable.isTrue h₂ => absurd h₂ h₁
  subst hd
  rfl

private lemma freeLayer_apply {V : Type} [DecidableEq V] (p : ℝ) (a b : V) (f : V → ℝ) (x : V) :
    Source.freeLayer p a b f x = (1 - p) * f x + p * f (Equiv.swap a b x) := by
  unfold Source.freeLayer
  rw [swap_congr_dec (d₂ := inferInstance) a b]
  ring

private lemma convex_le {p x y c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : x ≤ c) (hy : y ≤ c) :
    (1 - p) * x + p * y ≤ c := by
  have h1 : (1 - p) * x ≤ (1 - p) * c := mul_le_mul_of_nonneg_left hx (by linarith)
  have h2 : p * y ≤ p * c := mul_le_mul_of_nonneg_left hy hp0
  linarith

private lemma le_convex {p x y c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : c ≤ x) (hy : c ≤ y) :
    c ≤ (1 - p) * x + p * y := by
  have h1 : (1 - p) * c ≤ (1 - p) * x := mul_le_mul_of_nonneg_left hx (by linarith)
  have h2 : p * c ≤ p * y := mul_le_mul_of_nonneg_left hy hp0
  linarith

private lemma convex_mono {p x₁ x₂ y₁ y₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) :
    (1 - p) * x₁ + p * x₂ ≤ (1 - p) * y₁ + p * y₂ :=
  add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hp0)

private lemma int_norm_le_natAbs (z : ℤ) : ‖z‖ ≤ (z.natAbs : ℝ) := by
  have hnat : ∀ k : ℕ, ‖(k : ℤ)‖ ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      calc ‖(k : ℤ) + 1‖ ≤ ‖(k : ℤ)‖ + ‖(1 : ℤ)‖ := norm_add_le _ _
        _ ≤ (k : ℝ) + 1 := by rw [norm_one]; linarith
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    exact hnat z.natAbs
  · conv_lhs => rw [h]
    rw [norm_neg]
    exact hnat z.natAbs

private lemma range_nonneg (C : FiniteRangeCoupling d) : (0 : ℝ) ≤ (C.range : ℝ) :=
  Nat.cast_nonneg C.range

private lemma norm_le_range (C : FiniteRangeCoupling d) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    ‖v‖ ≤ (C.range : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (range_nonneg C)]
  intro j
  have h1 : (v j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (v i).natAbs) :=
    Finset.le_sup (f := fun i : Fin d => (v i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i : Fin d => (v i).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun u : Fin d → ℤ => Finset.univ.sup fun i => (u i).natAbs) hv
  exact le_trans (int_norm_le_natAbs (v j)) (Nat.cast_le.mpr (le_trans h1 h2))

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (n Q : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (n * Q), f k =
      ∑ r' ∈ Finset.range n, ∑ j ∈ Finset.range Q, f (r' * Q + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_ite_last {Q : ℕ} (hQ : 0 < Q) (c : ℝ) :
    ∑ j ∈ Finset.range Q, (if j + 1 = Q then c else 0) = c := by
  rw [Finset.sum_eq_single (Q - 1)]
  · simp [Nat.sub_add_cancel hQ]
  · intro j _ hj
    have hne : j + 1 ≠ Q := by omega
    simp [hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.sub_lt hQ Nat.one_pos)) h

private lemma sum_range_ite_shift_le (i n s : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ r' ∈ Finset.range n, (if i * n + r' = s then c else 0) ≤ c := by
  by_cases h : ∃ r' ∈ Finset.range n, i * n + r' = s
  · obtain ⟨r', hr', heq⟩ := h
    rw [Finset.sum_eq_single r']
    · simp [heq]
    · intro k _ hk
      have hne : i * n + k ≠ s := by omega
      simp [hne]
    · intro hnr'; exact absurd hr' hnr'
  · push_neg at h
    have hzero : ∑ r' ∈ Finset.range n, (if i * n + r' = s then c else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => if_neg (h k hk)
    rw [hzero]
    exact hc

/-! ### Inside-round recursion -/

private def isOnsite (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (j : ℕ) : Prop :=
  (a j).1 = (b j).1 ∧ w j = 0 ∧ 0 ≤ σ j ∧ σ j ≤ 1

private lemma not_isOnsite_spec {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) {j : ℕ} (hj : j < Q)
    (h : ¬ isOnsite a b w σ j) :
    (b j).1.val - (a j).1.val ∈ C.support ∧
      w j = C.J ((b j).1.val - (a j).1.val) / C.wSite ∧ σ j = 0 :=
  (hr.kind j hj).resolve_right h

private lemma swap_fst_eq {x y z : Slots (B := B) Λ} (h : x.1 = y.1) :
    (Equiv.swap x y z).1 = z.1 := by
  by_cases h1 : z = x
  · subst h1; simp [Equiv.swap_apply_left, h]
  · by_cases h2 : z = y
    · subst h2; simp [Equiv.swap_apply_right, h]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

private def stepU (a b : ℕ → Slots (B := B) Λ) (σ : ℕ → ℝ) (s r : ℕ)
    (f : Slots (B := B) Λ → ℝ) : ℕ → Slots (B := B) Λ → ℝ
  | 0 => f
  | j + 1 => Source.freeLayer (if r = s then σ j else 0) (a j) (b j) (stepU a b σ s r f j)

private def stepV (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (δ : ℝ) (s r : ℕ)
    (f : Slots (B := B) Λ → ℝ) : ℕ → Slots (B := B) Λ → ℝ
  | 0 => fun _ => 0
  | j + 1 =>
    if isOnsite a b w σ j then
      Source.freeLayer (if r = s then σ j else 0) (a j) (b j) (stepV a b w σ δ s r f j)
    else
      fun x => stepV a b w σ δ s r f j x +
        (δ * w j / 2) *
          (stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x)

private def bondSum (w : ℕ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, δ * w k / 2

private lemma sum_bond_mul (w : ℕ → ℝ) (δ c : ℝ) (Q : ℕ) :
    ∑ j ∈ Finset.range Q, c * (δ * w j / 2) = c * bondSum w δ Q := by
  rw [← Finset.mul_sum]; rfl

private lemma bondSum_mono {w : ℕ → ℝ} {δ : ℝ} {Q : ℕ}
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Q) :
    bondSum w δ j ≤ bondSum w δ k := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) ?_
  intro i hi _
  exact hδw i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)

/-! ### Properties of `stepU` -/

private lemma stepU_ne_seam (a b : ℕ → Slots (B := B) Λ) (σ : ℕ → ℝ) {s r : ℕ} (hrs : r ≠ s)
    (f : Slots (B := B) Λ → ℝ) (j : ℕ) : stepU a b σ s r f j = f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [stepU, if_neg hrs, freeLayer_apply, ih]
    ring

private lemma stepU_le {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ}
    {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) {f : Slots (B := B) Λ → ℝ}
    {z : Λ} {c : ℝ} (hc : ∀ e : B, f (z, e) ≤ c) :
    ∀ j ≤ Q, ∀ x : Slots (B := B) Λ, x.1 = z → stepU a b σ s r f j x ≤ c := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    change f x ≤ c
    rw [show x = (z, x.2) from Prod.ext hx rfl]
    exact hc x.2
  | succ j ih =>
    intro hj x hx
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    rw [stepU, freeLayer_apply]
    by_cases hon : isOnsite a b w σ j
    · set p : ℝ := if r = s then σ j else 0
      have hp0 : 0 ≤ p := by dsimp [p]; split_ifs <;> [exact hon.2.2.1; exact le_rfl]
      have hp1 : p ≤ 1 := by dsimp [p]; split_ifs <;> [exact hon.2.2.2; exact zero_le_one]
      exact convex_le hp0 hp1 (ih hjlt.le x hx) (ih hjlt.le _ ((swap_fst_eq hon.1).trans hx))
    · have hσ0 : σ j = 0 := (not_isOnsite_spec hr hjlt hon).2.2
      have hp0 : (if r = s then σ j else 0) = 0 := by simp [hσ0]
      rw [hp0]
      have h1 : stepU a b σ s r f j x ≤ c := ih hjlt.le x hx
      linarith

private lemma stepU_ge {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ}
    {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) {f : Slots (B := B) Λ → ℝ}
    {z : Λ} {c : ℝ} (hc : ∀ e : B, c ≤ f (z, e)) :
    ∀ j ≤ Q, ∀ x : Slots (B := B) Λ, x.1 = z → c ≤ stepU a b σ s r f j x := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    change c ≤ f x
    rw [show x = (z, x.2) from Prod.ext hx rfl]
    exact hc x.2
  | succ j ih =>
    intro hj x hx
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    rw [stepU, freeLayer_apply]
    by_cases hon : isOnsite a b w σ j
    · set p : ℝ := if r = s then σ j else 0
      have hp0 : 0 ≤ p := by dsimp [p]; split_ifs <;> [exact hon.2.2.1; exact le_rfl]
      have hp1 : p ≤ 1 := by dsimp [p]; split_ifs <;> [exact hon.2.2.2; exact zero_le_one]
      exact le_convex hp0 hp1 (ih hjlt.le x hx) (ih hjlt.le _ ((swap_fst_eq hon.1).trans hx))
    · have hσ0 : σ j = 0 := (not_isOnsite_spec hr hjlt hon).2.2
      have hp0 : (if r = s then σ j else 0) = 0 := by simp [hσ0]
      rw [hp0]
      have h1 : c ≤ stepU a b σ s r f j x := ih hjlt.le x hx
      linarith

private lemma stepU_unit {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ}
    {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) {f : Slots (B := B) Λ → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {j : ℕ} (hj : j ≤ Q) (x : Slots (B := B) Λ) :
    0 ≤ stepU a b σ s r f j x ∧ stepU a b σ s r f j x ≤ 1 :=
  ⟨stepU_ge hr s r (fun e => (hf (x.1, e)).1) j hj x rfl,
   stepU_le hr s r (fun e => (hf (x.1, e)).2) j hj x rfl⟩

private lemma stepU_supp {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ}
    {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) {f : Slots (B := B) Λ → ℝ}
    {x₀ : Fin d → ℤ} {R : ℝ} (hsupp : ∀ x, f x ≠ 0 → ‖st x - x₀‖ ≤ R)
    {j : ℕ} (hj : j ≤ Q) {x : Slots (B := B) Λ} (hx : stepU a b σ s r f j x ≠ 0) :
    ‖st x - x₀‖ ≤ R := by
  by_contra hfar
  have hzero : ∀ e : B, f (x.1, e) = 0 := by
    intro e
    by_contra hne
    exact hfar (hsupp (x.1, e) hne)
  have hle := stepU_le hr s r (fun e => (hzero e).le) j hj x rfl
  have hge := stepU_ge hr s r (fun e => (hzero e).symm.le) j hj x rfl
  exact hx (le_antisymm hle hge)

private lemma stepU_exists_le [Nonempty B] {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) (f : Slots (B := B) Λ → ℝ)
    {j : ℕ} (hj : j ≤ Q) (x : Slots (B := B) Λ) :
    ∃ e : B, stepU a b σ s r f j x ≤ f (x.1, e) := by
  obtain ⟨e, -, he⟩ := Finset.exists_max_image Finset.univ (fun e : B => f (x.1, e))
    Finset.univ_nonempty
  exact ⟨e, stepU_le hr s r (fun e' => he e' (Finset.mem_univ _)) j hj x rfl⟩

private lemma stepU_exists_ge [Nonempty B] {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) (f : Slots (B := B) Λ → ℝ)
    {j : ℕ} (hj : j ≤ Q) (x : Slots (B := B) Λ) :
    ∃ e : B, f (x.1, e) ≤ stepU a b σ s r f j x := by
  obtain ⟨e, -, he⟩ := Finset.exists_min_image Finset.univ (fun e : B => f (x.1, e))
    Finset.univ_nonempty
  exact ⟨e, stepU_ge hr s r (fun e' => he e' (Finset.mem_univ _)) j hj x rfl⟩

private lemma stepU_lip [Nonempty B] {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (s r : ℕ) {f : Slots (B := B) Λ → ℝ}
    {u : Fin d → ℤ} {ρ gu : ℝ}
    (hlip : ∀ x y, ‖st x - u‖ ≤ ρ → ‖st y - u‖ ≤ ρ → |f x - f y| ≤ (1 + ‖st x - st y‖) * gu)
    {j : ℕ} (hj : j ≤ Q) {x y : Slots (B := B) Λ} (hx : ‖st x - u‖ ≤ ρ) (hy : ‖st y - u‖ ≤ ρ) :
    |stepU a b σ s r f j x - stepU a b σ s r f j y| ≤ (1 + ‖st x - st y‖) * gu := by
  obtain ⟨ex1, hex1⟩ := stepU_exists_le hr s r f hj x
  obtain ⟨ey1, hey1⟩ := stepU_exists_ge hr s r f hj y
  obtain ⟨ey2, hey2⟩ := stepU_exists_le hr s r f hj y
  obtain ⟨ex2, hex2⟩ := stepU_exists_ge hr s r f hj x
  have h1 := hlip (x.1, ex1) (y.1, ey1) hx hy
  have h2 := hlip (y.1, ey2) (x.1, ex2) hy hx
  rw [norm_sub_rev (st y) (st x)] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-! ### Seam averaging -/

private lemma prodSwaps_congr {V : Type} (u v : ℕ → V) {c₁ c₂ : ℕ → Bool} :
    ∀ n, (∀ i < n, c₁ i = c₂ i) → prodSwaps u v c₁ n = prodSwaps u v c₂ n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodSwaps, h n (Nat.lt_succ_self n),
      prodSwaps_congr u v n (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private def coinsEquiv (c : ℕ) : (Fin (c + 1) → Bool) ≃ Bool × (Fin c → Bool) where
  toFun coin := (coin (Fin.last c), fun i => coin i.castSucc)
  invFun p i := if h : i.val < c then p.2 ⟨i.val, h⟩ else p.1
  left_inv coin := by
    funext i
    by_cases h : i.val < c
    · simp only [dif_pos h]
      congr 1
    · simp only [dif_neg h]
      have hi : i = Fin.last c := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [hi]
  right_inv p := by
    rcases p with ⟨b, coin'⟩
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [Fin.last]
    · simp [i.isLt]

private lemma stepU_eq_sum_coins (a b : ℕ → Slots (B := B) Λ) (σ : ℕ → ℝ) (s : ℕ)
    (f : Slots (B := B) Λ → ℝ) (c : ℕ) (x : Slots (B := B) Λ) :
    stepU a b σ s s f c x =
      ∑ coin : Fin c → Bool, (∏ i : Fin c, if coin i then σ i else 1 - σ i) *
        f ((prodSwaps a b (extendCoins coin) c)⁻¹ x) := by
  induction c generalizing x with
  | zero =>
    simp only [stepU, prodSwaps, inv_one, Equiv.Perm.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext coin
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
  | succ c ih =>
    rw [stepU, if_pos rfl, freeLayer_apply, ih x, ih (Equiv.swap (a c) (b c) x)]
    symm
    rw [← Equiv.sum_comp (coinsEquiv c).symm]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (b₀ : Bool) (coin' : Fin c → Bool),
        (∏ i : Fin (c + 1), if (coinsEquiv c).symm (b₀, coin') i then σ i else 1 - σ i) *
          f ((prodSwaps a b (extendCoins ((coinsEquiv c).symm (b₀, coin'))) (c + 1))⁻¹ x) =
        (if b₀ then σ c else 1 - σ c) *
          ((∏ i : Fin c, if coin' i then σ i else 1 - σ i) *
            f ((prodSwaps a b (extendCoins coin') c)⁻¹
              ((if b₀ then Equiv.swap (a c) (b c) else 1 : Equiv.Perm _) x))) := by
      intro b₀ coin'
      have hprod : (∏ i : Fin (c + 1),
          if (coinsEquiv c).symm (b₀, coin') i then σ i else 1 - σ i) =
          (∏ i : Fin c, if coin' i then σ i else 1 - σ i) * (if b₀ then σ c else 1 - σ c) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp [coinsEquiv, i.isLt]
        · simp [coinsEquiv, Fin.last]
      have hext_c : extendCoins ((coinsEquiv c).symm (b₀, coin')) c = b₀ := by
        simp [extendCoins, coinsEquiv]
      have hext_lt : ∀ i < c, extendCoins ((coinsEquiv c).symm (b₀, coin')) i =
          extendCoins coin' i := by
        intro i hi
        have hi' : i < c + 1 := Nat.lt_succ_of_lt hi
        simp [extendCoins, coinsEquiv, hi, hi']
      have hswaps : prodSwaps a b (extendCoins ((coinsEquiv c).symm (b₀, coin'))) (c + 1) =
          (if b₀ then Equiv.swap (a c) (b c) else 1) * prodSwaps a b (extendCoins coin') c := by
        rw [prodSwaps, hext_c, prodSwaps_congr a b c hext_lt]
        congr 1
        split_ifs
        · exact swap_congr_dec (a c) (b c)
        · rfl
      have hinv : ((if b₀ then Equiv.swap (a c) (b c) else 1 : Equiv.Perm _) *
          prodSwaps a b (extendCoins coin') c)⁻¹ x =
          (prodSwaps a b (extendCoins coin') c)⁻¹
            ((if b₀ then Equiv.swap (a c) (b c) else 1 : Equiv.Perm _) x) := by
        rw [mul_inv_rev, Equiv.Perm.mul_apply]
        congr 1
        cases b₀
        · simp
        · simp [Equiv.Perm.inv_def, Equiv.symm_swap]
      rw [hprod, hswaps, hinv]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Fintype.sum_bool]
    simp only [eq_self_iff_true, Bool.false_eq_true, ite_true, ite_false, Equiv.Perm.one_apply]
    ring

private lemma onsitePerms_inv {π : Equiv.Perm (Slots (B := B) Λ)}
    (hπ : π ∈ onsitePerms B Λ) : π⁻¹ ∈ onsitePerms B Λ := by
  simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
  intro x
  have h := hπ (π⁻¹ x)
  simpa [Equiv.Perm.inv_def] using h.symm

private lemma onsitePerms_mul {τ π : Equiv.Perm (Slots (B := B) Λ)}
    (hτ : τ ∈ onsitePerms B Λ) (hπ : π ∈ onsitePerms B Λ) : τ * π ∈ onsitePerms B Λ := by
  simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and] at hτ hπ ⊢
  intro x
  rw [Equiv.Perm.mul_apply, hτ, hπ]

private lemma onsitePerms_mean [Nonempty B] (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ) :
    ((onsitePerms B Λ).card : ℝ)⁻¹ * ∑ π ∈ onsitePerms B Λ, f (π⁻¹ x) = siteMean f x := by
  have hinv_sum : ∑ π ∈ onsitePerms B Λ, f (π⁻¹ x) = ∑ π ∈ onsitePerms B Λ, f (π x) := by
    refine Finset.sum_bij (fun π _ => π⁻¹) ?_ ?_ ?_ ?_
    · intro π hπ; exact onsitePerms_inv hπ
    · intro π₁ _ π₂ _ h; exact inv_injective h
    · intro π hπ; exact ⟨π⁻¹, onsitePerms_inv hπ, inv_inv π⟩
    · intro π _; rfl
  rw [hinv_sum]
  let fib : B → Finset (Equiv.Perm (Slots (B := B) Λ)) :=
    fun e => (onsitePerms B Λ).filter fun π => (π x).2 = e
  have hfib_card : ∀ e : B, (fib e).card = (fib x.2).card := by
    intro e
    let τ : Equiv.Perm (Slots (B := B) Λ) := Equiv.swap (x.1, e) (x.1, x.2)
    have hτ_mem : τ ∈ onsitePerms B Λ := by
      simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y
      exact swap_fst_eq rfl
    have hτ_sq : τ * τ = 1 := by
      refine Equiv.ext fun y => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, τ]
      by_cases h1 : y = (x.1, e)
      · subst h1; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases h2 : y = (x.1, x.2)
        · subst h2; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine Finset.card_bij (fun π _ => τ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fib, Finset.mem_filter] at hπ ⊢
      refine ⟨onsitePerms_mul hτ_mem hπ.1, ?_⟩
      have hπ1 : (π x).1 = x.1 := (Finset.mem_filter.mp hπ.1).2 x
      have hπx : π x = (x.1, e) := Prod.ext hπ1 hπ.2
      simp only [Equiv.Perm.mul_apply, hπx, τ, Equiv.swap_apply_left]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      simp only [fib, Finset.mem_filter] at hπ
      refine ⟨τ * π, ?_, by rw [← mul_assoc, hτ_sq, one_mul]⟩
      simp only [fib, Finset.mem_filter]
      refine ⟨onsitePerms_mul hτ_mem hπ.1, ?_⟩
      have hπ1 : (π x).1 = x.1 := (Finset.mem_filter.mp hπ.1).2 x
      have hπx : π x = (x.1, x.2) := Prod.ext hπ1 hπ.2
      simp only [Equiv.Perm.mul_apply, hπx, τ, Equiv.swap_apply_right]
  have hcard_sum : ((onsitePerms B Λ).card : ℝ) =
      (Fintype.card B : ℝ) * ((fib x.2).card : ℝ) := by
    have h1 : ∑ e : B, ∑ _π ∈ fib e, (1 : ℝ) = ∑ _π ∈ onsitePerms B Λ, (1 : ℝ) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [← h1]
    have h2 : ∑ e : B, ((fib e).card : ℝ) = ∑ _e : B, ((fib x.2).card : ℝ) :=
      Finset.sum_congr rfl fun e _ => by rw [hfib_card e]
    rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_f : ∑ π ∈ onsitePerms B Λ, f (π x) =
      ((fib x.2).card : ℝ) * ∑ e : B, f (x.1, e) := by
    have h1 : ∑ e : B, ∑ π ∈ fib e, f (π x) = ∑ π ∈ onsitePerms B Λ, f (π x) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 : ∑ π ∈ fib e, f (π x) = ∑ _π ∈ fib e, f (x.1, e) := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      simp only [fib, Finset.mem_filter] at hπ
      have hπ1 : (π x).1 = x.1 := (Finset.mem_filter.mp hπ.1).2 x
      rw [show π x = (x.1, e) from Prod.ext hπ1 hπ.2]
    rw [h2, Finset.sum_const, nsmul_eq_mul, hfib_card e]
  have h1_mem : (1 : Equiv.Perm (Slots (B := B) Λ)) ∈ fib x.2 := by
    simp [fib, onsitePerms]
  have hc_ne : ((fib x.2).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, h1_mem⟩)
  rw [hcard_sum, hsum_f, siteMean, mul_inv_rev]
  calc (((fib x.2).card : ℝ)⁻¹ * (Fintype.card B : ℝ)⁻¹) *
        (((fib x.2).card : ℝ) * ∑ e : B, f (x.1, e))
      = (Fintype.card B : ℝ)⁻¹ * ((((fib x.2).card : ℝ)⁻¹ * ((fib x.2).card : ℝ)) *
        ∑ e : B, f (x.1, e)) := by ring
    _ = (Fintype.card B : ℝ)⁻¹ * ∑ e : B, f (x.1, e) := by rw [inv_mul_cancel₀ hc_ne, one_mul]

private lemma stepU_Q_eq_seamed [Nonempty B] {C : FiniteRangeCoupling d}
    {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀)
    (s r : ℕ) (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ) :
    stepU a b σ s r f Q x = seamed s r f x := by
  by_cases hrs : r = s
  · subst hrs
    rw [seamed, if_pos rfl, stepU_eq_sum_coins, hr.seam (fun π => f (π⁻¹ x)), onsitePerms_mean]
  · rw [seamed, if_neg hrs, stepU_ne_seam a b σ hrs]

private lemma seamed_unit [Nonempty B] (s r : ℕ) {f : Slots (B := B) Λ → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Slots (B := B) Λ) :
    0 ≤ seamed s r f x ∧ seamed s r f x ≤ 1 := by
  by_cases hrs : r = s
  · rw [seamed, if_pos hrs, siteMean]
    have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hB_pos.le) (Finset.sum_nonneg fun e _ => (hf _).1)
    · have hsum : ∑ e : B, f (x.1, e) ≤ (Fintype.card B : ℝ) := by
        calc ∑ e : B, f (x.1, e) ≤ ∑ _e : B, (1 : ℝ) := Finset.sum_le_sum fun e _ => (hf _).2
          _ = (Fintype.card B : ℝ) := by simp
      calc (Fintype.card B : ℝ)⁻¹ * ∑ e : B, f (x.1, e)
          ≤ (Fintype.card B : ℝ)⁻¹ * (Fintype.card B : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB_pos.le)
        _ = 1 := inv_mul_cancel₀ hB_pos.ne'
  · rw [seamed, if_neg hrs]
    exact hf x

/-! ### Properties of `stepV` -/

private lemma stepV_abs_le {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) (s r : ℕ)
    {f : Slots (B := B) Λ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) :
    ∀ j ≤ Q, ∀ x, |stepV a b w σ δ s r f j x| ≤ bondSum w δ j := by
  intro j
  induction j with
  | zero =>
    intro _ x
    simp [stepV, bondSum]
  | succ j ih =>
    intro hj x
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    have hP : bondSum w δ (j + 1) = bondSum w δ j + δ * w j / 2 := Finset.sum_range_succ _ j
    rw [hP, stepV]
    by_cases hon : isOnsite a b w σ j
    · rw [if_pos hon, freeLayer_apply, hon.2.1, mul_zero, zero_div, add_zero]
      set p : ℝ := if r = s then σ j else 0
      have hp0 : 0 ≤ p := by dsimp [p]; split_ifs <;> [exact hon.2.2.1; exact le_rfl]
      have hp1 : p ≤ 1 := by dsimp [p]; split_ifs <;> [exact hon.2.2.2; exact zero_le_one]
      calc |(1 - p) * stepV a b w σ δ s r f j x +
            p * stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x)|
          ≤ |(1 - p) * stepV a b w σ δ s r f j x| +
            |p * stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x)| := abs_add_le _ _
        _ = (1 - p) * |stepV a b w σ δ s r f j x| +
            p * |stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hp0]
        _ ≤ bondSum w δ j := convex_le hp0 hp1 (ih hjlt.le x) (ih hjlt.le _)
    · rw [if_neg hon]
      have h1 := ih hjlt.le x
      have hu1 := stepU_unit hr s r hf hjlt.le (Equiv.swap (a j) (b j) x)
      have hu2 := stepU_unit hr s r hf hjlt.le x
      have hdiff : |stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hp0 := hδw j hjlt
      have hmul : (δ * w j / 2) *
          |stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x| ≤
          δ * w j / 2 := mul_le_of_le_one_right hp0 hdiff
      calc |stepV a b w σ δ s r f j x + (δ * w j / 2) *
            (stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x)|
          ≤ |stepV a b w σ δ s r f j x| + |(δ * w j / 2) *
            (stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x)| :=
            abs_add_le _ _
        _ = |stepV a b w σ δ s r f j x| + (δ * w j / 2) *
            |stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x| := by
            rw [abs_mul, abs_of_nonneg hp0]
        _ ≤ bondSum w δ j + δ * w j / 2 := by linarith

private lemma stepV_ge_neg_mul_stepU {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) (s r : ℕ)
    {f : Slots (B := B) Λ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) :
    ∀ j ≤ Q, ∀ x, -(bondSum w δ j) * stepU a b σ s r f j x ≤ stepV a b w σ δ s r f j x := by
  intro j
  induction j with
  | zero =>
    intro _ x
    simp [stepV, bondSum]
  | succ j ih =>
    intro hj x
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    have hP : bondSum w δ (j + 1) = bondSum w δ j + δ * w j / 2 := Finset.sum_range_succ _ j
    rw [hP, stepU, stepV]
    by_cases hon : isOnsite a b w σ j
    · rw [if_pos hon, freeLayer_apply, freeLayer_apply, hon.2.1, mul_zero, zero_div, add_zero]
      set p : ℝ := if r = s then σ j else 0
      have hp0 : 0 ≤ p := by dsimp [p]; split_ifs <;> [exact hon.2.2.1; exact le_rfl]
      have hp1 : p ≤ 1 := by dsimp [p]; split_ifs <;> [exact hon.2.2.2; exact zero_le_one]
      calc -(bondSum w δ j) * ((1 - p) * stepU a b σ s r f j x +
              p * stepU a b σ s r f j (Equiv.swap (a j) (b j) x))
          = (1 - p) * (-(bondSum w δ j) * stepU a b σ s r f j x) +
            p * (-(bondSum w δ j) * stepU a b σ s r f j (Equiv.swap (a j) (b j) x)) := by ring
        _ ≤ (1 - p) * stepV a b w σ δ s r f j x +
            p * stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x) :=
            convex_mono hp0 hp1 (ih hjlt.le x) (ih hjlt.le _)
    · rw [if_neg hon, freeLayer_apply]
      have hσ0 : σ j = 0 := (not_isOnsite_spec hr hjlt hon).2.2
      have hrate : (if r = s then σ j else 0) = 0 := by simp [hσ0]
      rw [hrate]
      have h1 := ih hjlt.le x
      have hu_swap := (stepU_unit hr s r hf hjlt.le (Equiv.swap (a j) (b j) x)).1
      have hmul : 0 ≤ (δ * w j / 2) * stepU a b σ s r f j (Equiv.swap (a j) (b j) x) :=
        mul_nonneg (hδw j hjlt) hu_swap
      have hexp : -(bondSum w δ j + δ * w j / 2) *
          ((1 - 0) * stepU a b σ s r f j x +
            0 * stepU a b σ s r f j (Equiv.swap (a j) (b j) x)) =
          -(bondSum w δ j) * stepU a b σ s r f j x -
            (δ * w j / 2) * stepU a b σ s r f j x := by ring
      have hexp2 : stepV a b w σ δ s r f j x + (δ * w j / 2) *
          (stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x) =
          stepV a b w σ δ s r f j x +
            (δ * w j / 2) * stepU a b σ s r f j (Equiv.swap (a j) (b j) x) -
            (δ * w j / 2) * stepU a b σ s r f j x := by ring
      linarith

private lemma stepV_le_mul_one_sub_stepU {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) (s r : ℕ)
    {f : Slots (B := B) Λ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) :
    ∀ j ≤ Q, ∀ x, stepV a b w σ δ s r f j x ≤ bondSum w δ j * (1 - stepU a b σ s r f j x) := by
  intro j
  induction j with
  | zero =>
    intro _ x
    simp [stepV, bondSum]
  | succ j ih =>
    intro hj x
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    have hP : bondSum w δ (j + 1) = bondSum w δ j + δ * w j / 2 := Finset.sum_range_succ _ j
    rw [hP, stepU, stepV]
    by_cases hon : isOnsite a b w σ j
    · rw [if_pos hon, freeLayer_apply, freeLayer_apply, hon.2.1, mul_zero, zero_div, add_zero]
      set p : ℝ := if r = s then σ j else 0
      have hp0 : 0 ≤ p := by dsimp [p]; split_ifs <;> [exact hon.2.2.1; exact le_rfl]
      have hp1 : p ≤ 1 := by dsimp [p]; split_ifs <;> [exact hon.2.2.2; exact zero_le_one]
      calc (1 - p) * stepV a b w σ δ s r f j x +
            p * stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x)
          ≤ (1 - p) * (bondSum w δ j * (1 - stepU a b σ s r f j x)) +
            p * (bondSum w δ j * (1 - stepU a b σ s r f j (Equiv.swap (a j) (b j) x))) :=
            convex_mono hp0 hp1 (ih hjlt.le x) (ih hjlt.le _)
        _ = bondSum w δ j * (1 - ((1 - p) * stepU a b σ s r f j x +
              p * stepU a b σ s r f j (Equiv.swap (a j) (b j) x))) := by ring
    · rw [if_neg hon, freeLayer_apply]
      have hσ0 : σ j = 0 := (not_isOnsite_spec hr hjlt hon).2.2
      have hrate : (if r = s then σ j else 0) = 0 := by simp [hσ0]
      rw [hrate]
      have h1 := ih hjlt.le x
      have hu_swap := (stepU_unit hr s r hf hjlt.le (Equiv.swap (a j) (b j) x)).2
      have hmul : (δ * w j / 2) * stepU a b σ s r f j (Equiv.swap (a j) (b j) x) ≤
          δ * w j / 2 := mul_le_of_le_one_right (hδw j hjlt) hu_swap
      have hexp : (bondSum w δ j + δ * w j / 2) *
          (1 - ((1 - 0) * stepU a b σ s r f j x +
            0 * stepU a b σ s r f j (Equiv.swap (a j) (b j) x))) =
          bondSum w δ j * (1 - stepU a b σ s r f j x) +
            (δ * w j / 2) - (δ * w j / 2) * stepU a b σ s r f j x := by ring
      have hexp2 : stepV a b w σ δ s r f j x + (δ * w j / 2) *
          (stepU a b σ s r f j (Equiv.swap (a j) (b j) x) - stepU a b σ s r f j x) =
          stepV a b w σ δ s r f j x +
            (δ * w j / 2) * stepU a b σ s r f j (Equiv.swap (a j) (b j) x) -
            (δ * w j / 2) * stepU a b σ s r f j x := by ring
      linarith

private lemma stepU_add_stepV_unit {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) (s r : ℕ)
    {f : Slots (B := B) Λ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) (hP : bondSum w δ Q ≤ 1) {j : ℕ} (hj : j ≤ Q)
    (x : Slots (B := B) Λ) :
    0 ≤ stepU a b σ s r f j x + stepV a b w σ δ s r f j x ∧
      stepU a b σ s r f j x + stepV a b w σ δ s r f j x ≤ 1 := by
  have hu := stepU_unit hr s r hf hj x
  have hPj : bondSum w δ j ≤ 1 := le_trans (bondSum_mono hδw hj le_rfl) hP
  have hlo := stepV_ge_neg_mul_stepU hr δ s r hf hδw j hj x
  have hhi := stepV_le_mul_one_sub_stepU hr δ s r hf hδw j hj x
  have h1 : 0 ≤ (1 - bondSum w δ j) * stepU a b σ s r f j x :=
    mul_nonneg (by linarith) hu.1
  have h2 : bondSum w δ j * (1 - stepU a b σ s r f j x) ≤ 1 - stepU a b σ s r f j x :=
    mul_le_of_le_one_left (by linarith) hPj
  constructor <;> linarith

private lemma stepV_supp {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) (s r : ℕ)
    {f : Slots (B := B) Λ → ℝ} {x₀ : Fin d → ℤ} {R : ℝ}
    (hsupp : ∀ x, f x ≠ 0 → ‖st x - x₀‖ ≤ R) :
    ∀ j ≤ Q, ∀ x, stepV a b w σ δ s r f j x ≠ 0 → ‖st x - x₀‖ ≤ R + C.range := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    exact absurd rfl hx
  | succ j ih =>
    intro hj x hx
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    rw [stepV] at hx
    by_cases hon : isOnsite a b w σ j
    · rw [if_pos hon, freeLayer_apply] at hx
      by_cases hv1 : stepV a b w σ δ s r f j x ≠ 0
      · exact ih hjlt.le x hv1
      · push_neg at hv1
        have hv2 : stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x) ≠ 0 := by
          intro h0
          rw [hv1, h0] at hx
          exact hx (by ring)
        have hst : st (Equiv.swap (a j) (b j) x) = st x := congrArg Subtype.val (swap_fst_eq hon.1)
        have hres := ih hjlt.le _ hv2
        rwa [hst] at hres
    · rw [if_neg hon] at hx
      by_cases hv1 : stepV a b w σ δ s r f j x ≠ 0
      · exact ih hjlt.le x hv1
      · push_neg at hv1
        by_cases hu1 : stepU a b σ s r f j x ≠ 0
        · linarith [stepU_supp hr s r hsupp hjlt.le hu1, range_nonneg C]
        · push_neg at hu1
          have hu2 : stepU a b σ s r f j (Equiv.swap (a j) (b j) x) ≠ 0 := by
            intro h0
            rw [hv1, hu1, h0] at hx
            exact hx (by ring)
          have hnear := stepU_supp hr s r hsupp hjlt.le hu2
          have hbond : ‖st (b j) - st (a j)‖ ≤ C.range :=
            norm_le_range C (not_isOnsite_spec hr hjlt hon).1
          have hstep : ‖st x - st (Equiv.swap (a j) (b j) x)‖ ≤ C.range := by
            by_cases hxa : x = a j
            · subst hxa
              rw [Equiv.swap_apply_left, norm_sub_rev]
              exact hbond
            · by_cases hxb : x = b j
              · subst hxb
                rw [Equiv.swap_apply_right]
                exact hbond
              · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, sub_self, norm_zero]
                exact range_nonneg C
          calc ‖st x - x₀‖
              = ‖(st x - st (Equiv.swap (a j) (b j) x)) +
                  (st (Equiv.swap (a j) (b j) x) - x₀)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖st x - st (Equiv.swap (a j) (b j) x)‖ +
                  ‖st (Equiv.swap (a j) (b j) x) - x₀‖ := norm_add_le _ _
            _ ≤ R + C.range := by linarith

private lemma stepV_ne_seam {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) {s r : ℕ} (hrs : r ≠ s)
    (f : Slots (B := B) Λ → ℝ) :
    ∀ j ≤ Q, ∀ x, stepV a b w σ δ s r f j x =
      ∑ k ∈ Finset.range j, (δ * w k / 2) * (f (Equiv.swap (a k) (b k) x) - f x) := by
  intro j
  induction j with
  | zero =>
    intro _ x
    simp [stepV]
  | succ j ih =>
    intro hj x
    have hjlt : j < Q := Nat.lt_of_succ_le hj
    rw [stepV, Finset.sum_range_succ, ← ih hjlt.le x]
    by_cases hon : isOnsite a b w σ j
    · rw [if_pos hon, if_neg hrs, freeLayer_apply, hon.2.1]
      ring
    · rw [if_neg hon, stepU_ne_seam a b σ hrs]

private lemma stepV_Q_ne_seam {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (T : ℝ) (n : ℕ) {s r : ℕ}
    (hrs : r ≠ s) (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ) :
    stepV a b w σ (C.wSite * T / n) s r f Q x = T / n * listGen C a b w Q f x := by
  rw [stepV_ne_seam hr (C.wSite * T / n) hrs f Q le_rfl x, listGen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma listGen_abs_le (C : FiniteRangeCoupling d) (a b : ℕ → Slots (B := B) Λ)
    (w : ℕ → ℝ) (Q : ℕ) (T : ℝ) (n : ℕ)
    (hδw : ∀ j < Q, 0 ≤ (C.wSite * T / n) * w j / 2) {f : Slots (B := B) Λ → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Slots (B := B) Λ) :
    |T / n * listGen C a b w Q f x| ≤ bondSum w (C.wSite * T / n) Q := by
  have heq : T / n * listGen C a b w Q f x =
      ∑ k ∈ Finset.range Q,
        ((C.wSite * T / n) * w k / 2) * (f (Equiv.swap (a k) (b k) x) - f x) := by
    rw [listGen, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]
  calc |∑ k ∈ Finset.range Q,
          ((C.wSite * T / n) * w k / 2) * (f (Equiv.swap (a k) (b k) x) - f x)|
      ≤ ∑ k ∈ Finset.range Q,
          |((C.wSite * T / n) * w k / 2) * (f (Equiv.swap (a k) (b k) x) - f x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range Q, (C.wSite * T / n) * w k / 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k < Q := Finset.mem_range.mp hk
        rw [abs_mul, abs_of_nonneg (hδw k hklt)]
        have h1 := hf (Equiv.swap (a k) (b k) x)
        have h2 := hf x
        have hdiff : |f (Equiv.swap (a k) (b k) x) - f x| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        exact mul_le_of_le_one_right (hδw k hklt) hdiff
    _ = bondSum w (C.wSite * T / n) Q := rfl

private lemma freeLayer_step_diff {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ) (s r : ℕ)
    {f : Slots (B := B) Λ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) {j : ℕ} (hj : j < Q) (x : Slots (B := B) Λ) :
    |Source.freeLayer (δ * w j / 2 + if r = s then σ j else 0) (a j) (b j)
        (fun y => stepU a b σ s r f j y + stepV a b w σ δ s r f j y) x -
      (stepU a b σ s r f (j + 1) x + stepV a b w σ δ s r f (j + 1) x)| ≤
      2 * (δ * w j / 2) * bondSum w δ Q := by
  by_cases hon : isOnsite a b w σ j
  · have hzero : Source.freeLayer (δ * w j / 2 + if r = s then σ j else 0) (a j) (b j)
        (fun y => stepU a b σ s r f j y + stepV a b w σ δ s r f j y) x -
        (stepU a b σ s r f (j + 1) x + stepV a b w σ δ s r f (j + 1) x) = 0 := by
      rw [stepU, stepV, if_pos hon, freeLayer_apply, freeLayer_apply, freeLayer_apply, hon.2.1]
      ring
    rw [hzero, abs_zero, hon.2.1]
    linarith
  · have hσ0 : σ j = 0 := (not_isOnsite_spec hr hj hon).2.2
    have hrate : (if r = s then σ j else 0) = 0 := by simp [hσ0]
    have hdiff : Source.freeLayer (δ * w j / 2 + if r = s then σ j else 0) (a j) (b j)
        (fun y => stepU a b σ s r f j y + stepV a b w σ δ s r f j y) x -
        (stepU a b σ s r f (j + 1) x + stepV a b w σ δ s r f (j + 1) x) =
        (δ * w j / 2) * (stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x) -
          stepV a b w σ δ s r f j x) := by
      rw [stepU, stepV, if_neg hon, hrate, freeLayer_apply, freeLayer_apply]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (hδw j hj)]
    have hv1 := le_trans (stepV_abs_le hr δ s r hf hδw j hj.le (Equiv.swap (a j) (b j) x))
      (bondSum_mono hδw hj.le le_rfl)
    have hv2 := le_trans (stepV_abs_le hr δ s r hf hδw j hj.le x)
      (bondSum_mono hδw hj.le le_rfl)
    have hvsub : |stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x) -
        stepV a b w σ δ s r f j x| ≤ 2 * bondSum w δ Q := by
      calc |stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x) - stepV a b w σ δ s r f j x|
          ≤ |stepV a b w σ δ s r f j (Equiv.swap (a j) (b j) x)| + |stepV a b w σ δ s r f j x| :=
            abs_sub _ _
        _ ≤ 2 * bondSum w δ Q := by linarith
    have hmul := mul_le_mul_of_nonneg_left hvsub (hδw j hj)
    linarith

/-! ### Interpolated profile and block bounds -/

private def interpPhi (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (δ : ℝ) (Q m n s : ℕ)
    (Phi : ℕ → Slots (B := B) Λ → ℝ) (l : ℕ) : Slots (B := B) Λ → ℝ :=
  if l < m * n * Q then
    fun x => stepU a b σ s (l / Q) (Phi (l / Q)) (l % Q) x +
      stepV a b w σ δ s (l / Q) (Phi (l / Q)) (l % Q) x
  else
    Phi (m * n)

private lemma interpPhi_in (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (δ : ℝ) {Q m n s : ℕ}
    (hQ : 0 < Q) (Phi : ℕ → Slots (B := B) Λ → ℝ) {r j : ℕ} (hr_lt : r < m * n) (hj : j < Q)
    (x : Slots (B := B) Λ) :
    interpPhi a b w σ δ Q m n s Phi (r * Q + j) x =
      stepU a b σ s r (Phi r) j x + stepV a b w σ δ s r (Phi r) j x := by
  have hlt : r * Q + j < m * n * Q := by
    calc r * Q + j < r * Q + Q := Nat.add_lt_add_left hj _
      _ = (r + 1) * Q := by ring
      _ ≤ m * n * Q := Nat.mul_le_mul_right Q hr_lt
  have hdiv : (r * Q + j) / Q = r := by
    rw [mul_comm r Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (r * Q + j) % Q = j := by
    rw [mul_comm r Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [interpPhi, if_pos hlt, hdiv, hmod]

private lemma interpPhi_round (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (δ : ℝ) {Q m n s : ℕ}
    (hQ : 0 < Q) (Phi : ℕ → Slots (B := B) Λ → ℝ) {r : ℕ} (hr_le : r ≤ m * n) :
    interpPhi a b w σ δ Q m n s Phi (r * Q) = Phi r := by
  rcases eq_or_lt_of_le hr_le with rfl | hr_lt
  · simp only [interpPhi, lt_irrefl, ite_false]
  · funext x
    have h := interpPhi_in a b w σ δ (s := s) hQ Phi hr_lt hQ x
    simp only [add_zero, stepU, stepV] at h
    exact h

private lemma interpPhi_unit {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ m n s : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ)
    {Phi : ℕ → Slots (B := B) Λ → ℝ} (hPhi01 : ∀ r x, 0 ≤ Phi r x ∧ Phi r x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) (hP : bondSum w δ Q ≤ 1) (l : ℕ) (x : Slots (B := B) Λ) :
    0 ≤ interpPhi a b w σ δ Q m n s Phi l x ∧ interpPhi a b w σ δ Q m n s Phi l x ≤ 1 := by
  by_cases hl : l < m * n * Q
  · simp only [interpPhi, if_pos hl]
    exact stepU_add_stepV_unit hr δ s (l / Q) (hPhi01 (l / Q)) hδw hP (Nat.mod_lt l hr.pos).le x
  · simp only [interpPhi, if_neg hl]
    exact hPhi01 (m * n) x

private lemma interpPhi_supp {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ m n s : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ)
    {Phi : ℕ → Slots (B := B) Λ → ℝ} {x₀ : Fin d → ℤ} {R : ℝ}
    (hPhisupp : ∀ r x, Phi r x ≠ 0 → ‖st x - x₀‖ ≤ R)
    (l : ℕ) (x : Slots (B := B) Λ) (hx : interpPhi a b w σ δ Q m n s Phi l x ≠ 0) :
    ‖st x - x₀‖ ≤ R + C.range := by
  by_cases hl : l < m * n * Q
  · simp only [interpPhi, if_pos hl] at hx
    have hmod : l % Q ≤ Q := (Nat.mod_lt l hr.pos).le
    by_cases hu : stepU a b σ s (l / Q) (Phi (l / Q)) (l % Q) x ≠ 0
    · linarith [stepU_supp hr s (l / Q) (hPhisupp (l / Q)) hmod hu, range_nonneg C]
    · push_neg at hu
      have hv : stepV a b w σ δ s (l / Q) (Phi (l / Q)) (l % Q) x ≠ 0 := by
        intro h0; exact hx (by rw [hu, h0, add_zero])
      exact stepV_supp hr δ s (l / Q) (hPhisupp (l / Q)) (l % Q) hmod x hv
  · simp only [interpPhi, if_neg hl] at hx
    linarith [hPhisupp (m * n) x hx, range_nonneg C]

private lemma interpPhi_upper [Nonempty B] {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ m n s : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ)
    {Phi : ℕ → Slots (B := B) Λ → ℝ} (hPhi01 : ∀ r x, 0 ≤ Phi r x ∧ Phi r x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2) {r j : ℕ} (hr_lt : r < m * n) (hj : j < Q)
    (x : Slots (B := B) Λ) :
    ∃ e : B, interpPhi a b w σ δ Q m n s Phi (r * Q + j) x ≤ Phi r (x.1, e) + bondSum w δ Q := by
  obtain ⟨e, he⟩ := stepU_exists_le hr s r (Phi r) hj.le x
  refine ⟨e, ?_⟩
  rw [interpPhi_in a b w σ δ hr.pos Phi hr_lt hj x]
  have hv := le_trans (stepV_abs_le hr δ s r (hPhi01 r) hδw j hj.le x)
    (bondSum_mono hδw hj.le le_rfl)
  have hv_le : stepV a b w σ δ s r (Phi r) j x ≤ bondSum w δ Q := (abs_le.mp hv).2
  linarith

private lemma interpPhi_lip [Nonempty B] {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ}
    {w σ : ℕ → ℝ} {Q m₀ m n s : ℕ} (hr : Round C a b w σ Q m₀) (δ : ℝ)
    {Phi : ℕ → Slots (B := B) Λ → ℝ} {ρ ε : ℝ} {g : ℕ → (Fin d → ℤ) → ℝ}
    (hPhi01 : ∀ r x, 0 ≤ Phi r x ∧ Phi r x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ δ * w j / 2)
    (h2P : 2 * bondSum w δ Q ≤ ε) (hε : 0 < ε)
    (hPhilip : ∀ i < m, ∀ r, i * n ≤ r → r ≤ (i + 1) * n → ∀ u x y,
      ‖st x - u‖ ≤ ρ → ‖st y - u‖ ≤ ρ → |Phi r x - Phi r y| ≤ (1 + ‖st x - st y‖) * g i u)
    {i : ℕ} (hi : i < m) {k : ℕ} (hk : k ≤ n * Q) (u : Fin d → ℤ)
    (x y : Slots (B := B) Λ) (hxu : ‖st x - u‖ ≤ ρ) (hyu : ‖st y - u‖ ≤ ρ) :
    |interpPhi a b w σ δ Q m n s Phi (i * n * Q + k) x -
      interpPhi a b w σ δ Q m n s Phi (i * n * Q + k) y| ≤
      (1 + ‖st x - st y‖) * (g i u + ε) := by
  have hnorm : 0 ≤ ‖st x - st y‖ := norm_nonneg _
  have heps_mul : ε ≤ (1 + ‖st x - st y‖) * ε := by
    have : 0 ≤ ‖st x - st y‖ * ε := mul_nonneg hnorm hε.le
    linarith
  have hdist : (1 + ‖st x - st y‖) * (g i u + ε) =
      (1 + ‖st x - st y‖) * g i u + (1 + ‖st x - st y‖) * ε := by ring
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hidx : i * n * Q + n * Q = (i + 1) * n * Q := by ring
    rw [hidx, interpPhi_round a b w σ δ hr.pos Phi (Nat.mul_le_mul_right n hi)]
    have h1 := hPhilip i hi ((i + 1) * n) (Nat.mul_le_mul_right n (Nat.le_succ i)) le_rfl u x y
      hxu hyu
    linarith
  · let r' := k / Q
    let j := k % Q
    have hr'_lt : r' < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj_lt : j < Q := Nat.mod_lt k hr.pos
    have hk_eq : r' * Q + j = k := by rw [mul_comm r' Q, Nat.div_add_mod]
    have hr_hi : i * n + r' ≤ (i + 1) * n := by
      calc i * n + r' ≤ i * n + n := Nat.add_le_add_left hr'_lt.le _
        _ = (i + 1) * n := by ring
    have hr_mn : i * n + r' < m * n :=
      lt_of_lt_of_le (by calc i * n + r' < i * n + n := Nat.add_lt_add_left hr'_lt _
        _ = (i + 1) * n := by ring) (Nat.mul_le_mul_right n hi)
    have hidx : i * n * Q + k = (i * n + r') * Q + j := by rw [← hk_eq]; ring
    rw [hidx, interpPhi_in a b w σ δ hr.pos Phi hr_mn hj_lt x,
      interpPhi_in a b w σ δ hr.pos Phi hr_mn hj_lt y]
    have hu_lip := stepU_lip hr s (i * n + r')
      (hPhilip i hi (i * n + r') (Nat.le_add_right _ _) hr_hi u) hj_lt.le hxu hyu
    have hvx := le_trans (stepV_abs_le hr δ s (i * n + r') (hPhi01 (i * n + r')) hδw j hj_lt.le x)
      (bondSum_mono hδw hj_lt.le le_rfl)
    have hvy := le_trans (stepV_abs_le hr δ s (i * n + r') (hPhi01 (i * n + r')) hδw j hj_lt.le y)
      (bondSum_mono hδw hj_lt.le le_rfl)
    set u1 := stepU a b σ s (i * n + r') (Phi (i * n + r')) j x
    set u2 := stepU a b σ s (i * n + r') (Phi (i * n + r')) j y
    set v1 := stepV a b w σ δ s (i * n + r') (Phi (i * n + r')) j x
    set v2 := stepV a b w σ δ s (i * n + r') (Phi (i * n + r')) j y
    have htri1 : |(u1 + v1) - (u2 + v2)| ≤ |u1 - u2| + |v1 - v2| := by
      rw [show (u1 + v1) - (u2 + v2) = (u1 - u2) + (v1 - v2) by ring]
      exact abs_add_le _ _
    have htri2 : |v1 - v2| ≤ |v1| + |v2| := abs_sub v1 v2
    linarith

private lemma interpPhi_defect_le [Nonempty B] {C : FiniteRangeCoupling d}
    {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ} {Q m₀ m n s : ℕ} (hr : Round C a b w σ Q m₀)
    {T ε₁ : ℝ} {E : Env (Slots (B := B) Λ)}
    (hF : Follows E a b w σ Q (m * n) s (m * n) (C.wSite * T / n))
    {Phi : ℕ → Slots (B := B) Λ → ℝ} {γ : ℕ → Slots (B := B) Λ → ℝ}
    (hPhi01 : ∀ r x, 0 ≤ Phi r x ∧ Phi r x ≤ 1)
    (hδw : ∀ j < Q, 0 ≤ (C.wSite * T / n) * w j / 2)
    (hPhiStep : ∀ i < m, ∀ r, i * n ≤ r → r < (i + 1) * n → ∀ x,
      |seamed s r (Phi r) x + T / n * listGen C a b w Q (seamed s r (Phi r)) x - Phi (r + 1) x| ≤
        T / n * (γ i x + ε₁))
    {i r' j : ℕ} (hi : i < m) (hr' : r' < n) (hj : j < Q) (x : Slots (B := B) Λ) :
    |E.defect (interpPhi a b w σ (C.wSite * T / n) Q m n s Phi) ((i * n + r') * Q + j) x| ≤
      2 * ((C.wSite * T / n) * w j / 2) * bondSum w (C.wSite * T / n) Q +
        if j + 1 = Q then
          T / (n : ℝ) * (γ i x + ε₁) +
            if i * n + r' = s then 2 * bondSum w (C.wSite * T / n) Q else 0
        else 0 := by
  let δ : ℝ := C.wSite * T / n
  let P : ℝ := bondSum w δ Q
  let r : ℕ := i * n + r'
  have hr_hi : r < (i + 1) * n := by
    calc i * n + r' < i * n + n := Nat.add_lt_add_left hr' _
      _ = (i + 1) * n := by ring
  have hr_mn : r < m * n := lt_of_lt_of_le hr_hi (Nat.mul_le_mul_right n hi)
  have hFr := hF r hr_mn j hj
  have hr_mod : r % (m * n) = r := Nat.mod_eq_of_lt hr_mn
  have hφ_cur : interpPhi a b w σ δ Q m n s Phi (r * Q + j) =
      fun y => stepU a b σ s r (Phi r) j y + stepV a b w σ δ s r (Phi r) j y :=
    funext fun y => interpPhi_in a b w σ δ hr.pos Phi hr_mn hj y
  have hstep1 := freeLayer_step_diff hr δ s r (hPhi01 r) hδw hj x
  rw [Env.defect, hFr.1, hFr.2.1, hFr.2.2, hr_mod]
  change |Source.freeLayer (δ * w j / 2 + if r = s then σ j else 0) (a j) (b j)
      (interpPhi a b w σ δ Q m n s Phi (r * Q + j)) x -
    interpPhi a b w σ δ Q m n s Phi (r * Q + j + 1) x| ≤ _
  rw [hφ_cur]
  by_cases hlast : j + 1 = Q
  · rw [if_pos hlast]
    have hnext_eq : r * Q + j + 1 = (r + 1) * Q := by
      calc r * Q + j + 1 = r * Q + (j + 1) := by ring
        _ = r * Q + Q := by rw [hlast]
        _ = (r + 1) * Q := by ring
    have hφ_next : interpPhi a b w σ δ Q m n s Phi (r * Q + j + 1) x = Phi (r + 1) x := by
      rw [hnext_eq, interpPhi_round a b w σ δ hr.pos Phi hr_mn]
    rw [hφ_next]
    have hmain := hPhiStep i hi r (Nat.le_add_right _ _) hr_hi x
    have huQ : stepU a b σ s r (Phi r) (j + 1) x = seamed s r (Phi r) x := by
      rw [hlast]; exact stepU_Q_eq_seamed hr s r (Phi r) x
    set A := Source.freeLayer (δ * w j / 2 + if r = s then σ j else 0) (a j) (b j)
      (fun y => stepU a b σ s r (Phi r) j y + stepV a b w σ δ s r (Phi r) j y) x
    set B₁ := stepU a b σ s r (Phi r) (j + 1) x + stepV a b w σ δ s r (Phi r) (j + 1) x
    set C₀ := seamed s r (Phi r) x + T / (n : ℝ) * listGen C a b w Q (seamed s r (Phi r)) x
    have hmid : |B₁ - C₀| ≤ if r = s then 2 * P else 0 := by
      have hsub : B₁ - C₀ = stepV a b w σ δ s r (Phi r) (j + 1) x -
          T / (n : ℝ) * listGen C a b w Q (seamed s r (Phi r)) x := by
        dsimp only [B₁, C₀]; rw [huQ]; ring
      rw [hsub]
      by_cases hrs : r = s
      · rw [if_pos hrs, hlast]
        have hvQ := stepV_abs_le hr δ s r (hPhi01 r) hδw Q le_rfl x
        have hlg := listGen_abs_le C a b w Q T n hδw (seamed_unit s r (hPhi01 r)) x
        calc |stepV a b w σ δ s r (Phi r) Q x -
              T / (n : ℝ) * listGen C a b w Q (seamed s r (Phi r)) x|
            ≤ |stepV a b w σ δ s r (Phi r) Q x| +
              |T / (n : ℝ) * listGen C a b w Q (seamed s r (Phi r)) x| := abs_sub _ _
          _ ≤ 2 * P := by linarith
      · rw [if_neg hrs, hlast, seamed, if_neg hrs, stepV_Q_ne_seam hr T n hrs (Phi r) x,
          sub_self, abs_zero]
    have htri1 : |A - Phi (r + 1) x| ≤ |(A - B₁) + (B₁ - C₀)| + |C₀ - Phi (r + 1) x| := by
      rw [show A - Phi (r + 1) x = ((A - B₁) + (B₁ - C₀)) + (C₀ - Phi (r + 1) x) by ring]
      exact abs_add_le _ _
    have htri2 : |(A - B₁) + (B₁ - C₀)| ≤ |A - B₁| + |B₁ - C₀| := abs_add_le _ _
    linarith
  · rw [if_neg hlast, add_zero]
    have hj1 : j + 1 < Q := by omega
    have hφ_next : interpPhi a b w σ δ Q m n s Phi (r * Q + j + 1) x =
        stepU a b σ s r (Phi r) (j + 1) x + stepV a b w σ δ s r (Phi r) (j + 1) x := by
      rw [add_assoc]
      exact interpPhi_in a b w σ δ hr.pos Phi hr_mn hj1 x
    rw [hφ_next]
    exact hstep1

private lemma weighted_defect_sum {V : Type} [Fintype V] {Q n i s : ℕ} (hQ : 0 < Q)
    (hn : (n : ℝ) ≠ 0) {δ T ε₁ ε : ℝ} {w : ℕ → ℝ} (hδw : ∀ j < Q, 0 ≤ δ * w j / 2)
    (hT : 0 < T) (hε₁ : 0 < ε₁)
    (hP_err : (2 * (n : ℝ) * bondSum w δ Q ^ 2 + 2 * bondSum w δ Q) * (Fintype.card V : ℝ) ≤ ε / 2)
    (hTε₁ : T * ε₁ * (Fintype.card V : ℝ) ≤ ε / 2)
    (γ : V → ℝ) (df : ℕ → V → ℝ)
    (hd : ∀ r' < n, ∀ j < Q, ∀ x, df (r' * Q + j) x ≤
      2 * (δ * w j / 2) * bondSum w δ Q +
        if j + 1 = Q then T / (n : ℝ) * (γ x + ε₁) +
          if i * n + r' = s then 2 * bondSum w δ Q else 0
        else 0)
    (Ψ : V → ℝ) (hΨ : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) :
    ∑ k ∈ Finset.range (n * Q), ∑ x, df k x * Ψ x ≤ T * ∑ x, γ x * Ψ x + ε := by
  let S_card : ℝ := (Fintype.card V : ℝ)
  let P : ℝ := bondSum w δ Q
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k hk => hδw k (Finset.mem_range.mp hk)
  have hS0 : 0 ≤ S_card := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg n) hn.symm
  rw [sum_range_mul]
  have hinner : ∀ r' ∈ Finset.range n,
      ∑ j ∈ Finset.range Q, ∑ x, df (r' * Q + j) x * Ψ x ≤
        S_card * (2 * P ^ 2) + T / (n : ℝ) * (∑ x, γ x * Ψ x) +
          S_card * (T / (n : ℝ) * ε₁) +
          if i * n + r' = s then S_card * (2 * P) else 0 := by
    intro r' hr'
    have hr'_lt : r' < n := Finset.mem_range.mp hr'
    have hterm : ∀ j ∈ Finset.range Q,
        ∑ x, df (r' * Q + j) x * Ψ x ≤
          S_card * (2 * (δ * w j / 2) * P) +
            if j + 1 = Q then
              T / (n : ℝ) * (∑ x, γ x * Ψ x) + S_card * (T / (n : ℝ) * ε₁) +
                if i * n + r' = s then S_card * (2 * P) else 0
            else 0 := by
      intro j hj
      have hj_lt : j < Q := Finset.mem_range.mp hj
      have ha : 0 ≤ 2 * (δ * w j / 2) * P :=
        mul_nonneg (mul_nonneg (by norm_num) (hδw j hj_lt)) hP0
      have hb : 0 ≤ T / (n : ℝ) * ε₁ := mul_nonneg (div_nonneg hT.le hn_pos.le) hε₁.le
      have hc : 0 ≤ if i * n + r' = s then 2 * P else 0 := by split_ifs <;> linarith
      have hpt : ∀ x, df (r' * Q + j) x * Ψ x ≤
          2 * (δ * w j / 2) * P +
            if j + 1 = Q then
              T / (n : ℝ) * (γ x * Ψ x) + T / (n : ℝ) * ε₁ +
                if i * n + r' = s then 2 * P else 0
            else 0 := by
        intro x
        have hdx := hd r' hr'_lt j hj_lt x
        have hΨx := hΨ x
        have h1 := mul_le_mul_of_nonneg_right hdx hΨx.1
        have haΨ : (2 * (δ * w j / 2) * P) * Ψ x ≤ 2 * (δ * w j / 2) * P :=
          mul_le_of_le_one_right ha hΨx.2
        by_cases hlast : j + 1 = Q
        · simp only [if_pos hlast] at h1 ⊢
          have hbΨ : (T / (n : ℝ) * ε₁) * Ψ x ≤ T / (n : ℝ) * ε₁ :=
            mul_le_of_le_one_right hb hΨx.2
          have hcΨ : (if i * n + r' = s then 2 * P else 0) * Ψ x ≤
              if i * n + r' = s then 2 * P else 0 :=
            mul_le_of_le_one_right hc hΨx.2
          have hexp : (2 * (δ * w j / 2) * P + (T / (n : ℝ) * (γ x + ε₁) +
              if i * n + r' = s then 2 * P else 0)) * Ψ x =
              (2 * (δ * w j / 2) * P) * Ψ x + T / (n : ℝ) * (γ x * Ψ x) +
              (T / (n : ℝ) * ε₁) * Ψ x + (if i * n + r' = s then 2 * P else 0) * Ψ x := by ring
          linarith
        · simp only [if_neg hlast, add_zero] at h1 ⊢
          linarith
      calc ∑ x, df (r' * Q + j) x * Ψ x
          ≤ ∑ x, (2 * (δ * w j / 2) * P +
              if j + 1 = Q then
                T / (n : ℝ) * (γ x * Ψ x) + T / (n : ℝ) * ε₁ +
                  if i * n + r' = s then 2 * P else 0
              else 0) := Finset.sum_le_sum fun x _ => hpt x
        _ = S_card * (2 * (δ * w j / 2) * P) +
              if j + 1 = Q then
                T / (n : ℝ) * (∑ x, γ x * Ψ x) + S_card * (T / (n : ℝ) * ε₁) +
                  if i * n + r' = s then S_card * (2 * P) else 0
              else 0 := by
            rw [Finset.sum_add_distrib]
            congr 1
            · simp [S_card]
            · by_cases hlast : j + 1 = Q
              · by_cases hrs : i * n + r' = s
                · simp only [if_pos hlast, if_pos hrs, Finset.sum_add_distrib, ← Finset.mul_sum,
                    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, S_card]
                  ring
                · simp only [if_pos hlast, if_neg hrs, add_zero, Finset.sum_add_distrib,
                    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, S_card]
                  ring
              · simp only [if_neg hlast, Finset.sum_const_zero]
    calc ∑ j ∈ Finset.range Q, ∑ x, df (r' * Q + j) x * Ψ x
        ≤ ∑ j ∈ Finset.range Q,
            (S_card * (2 * (δ * w j / 2) * P) +
              if j + 1 = Q then
                T / (n : ℝ) * (∑ x, γ x * Ψ x) + S_card * (T / (n : ℝ) * ε₁) +
                  if i * n + r' = s then S_card * (2 * P) else 0
              else 0) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range Q, S_card * (2 * (δ * w j / 2) * P)) +
            (T / (n : ℝ) * (∑ x, γ x * Ψ x) + S_card * (T / (n : ℝ) * ε₁) +
              if i * n + r' = s then S_card * (2 * P) else 0) := by
          rw [Finset.sum_add_distrib, sum_range_ite_last hQ]
      _ = S_card * (2 * P ^ 2) + T / (n : ℝ) * (∑ x, γ x * Ψ x) +
            S_card * (T / (n : ℝ) * ε₁) +
            if i * n + r' = s then S_card * (2 * P) else 0 := by
          have hsum_P : ∑ j ∈ Finset.range Q, S_card * (2 * (δ * w j / 2) * P) =
              S_card * (2 * P ^ 2) := by
            rw [Finset.sum_congr rfl fun j _ =>
              show S_card * (2 * (δ * w j / 2) * P) = (S_card * (2 * P)) * (δ * w j / 2) by ring,
              sum_bond_mul]
            change (S_card * (2 * P)) * P = S_card * (2 * P ^ 2)
            ring
          rw [hsum_P]
          ring
  calc ∑ r' ∈ Finset.range n, ∑ j ∈ Finset.range Q, ∑ x, df (r' * Q + j) x * Ψ x
      ≤ ∑ r' ∈ Finset.range n,
          (S_card * (2 * P ^ 2) + T / (n : ℝ) * (∑ x, γ x * Ψ x) +
            S_card * (T / (n : ℝ) * ε₁) +
            if i * n + r' = s then S_card * (2 * P) else 0) := Finset.sum_le_sum hinner
    _ ≤ (n : ℝ) * (S_card * (2 * P ^ 2) + T / (n : ℝ) * (∑ x, γ x * Ψ x) +
          S_card * (T / (n : ℝ) * ε₁)) + S_card * (2 * P) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith [sum_range_ite_shift_le i n s (mul_nonneg hS0 (show 0 ≤ 2 * P by linarith))]
    _ = T * (∑ x, γ x * Ψ x) + T * ε₁ * S_card +
          (2 * (n : ℝ) * P ^ 2 + 2 * P) * S_card := by
        have hTn : (n : ℝ) * (T / (n : ℝ)) = T := mul_div_cancel₀ T hn
        calc (n : ℝ) * (S_card * (2 * P ^ 2) + T / (n : ℝ) * (∑ x, γ x * Ψ x) +
              S_card * (T / (n : ℝ) * ε₁)) + S_card * (2 * P)
            = ((n : ℝ) * (T / (n : ℝ))) * (∑ x, γ x * Ψ x) +
              ((n : ℝ) * (T / (n : ℝ))) * ε₁ * S_card +
              (2 * (n : ℝ) * P ^ 2 + 2 * P) * S_card := by ring
          _ = T * (∑ x, γ x * Ψ x) + T * ε₁ * S_card +
              (2 * (n : ℝ) * P ^ 2 + 2 * P) * S_card := by rw [hTn]
    _ ≤ T * (∑ x, γ x * Ψ x) + ε := by linarith

private lemma path_defect_sum {V : Type} {Q n i s : ℕ} (hQ : 0 < Q)
    (hn : (n : ℝ) ≠ 0) {δ T ε₁ ε gu : ℝ} {w : ℕ → ℝ} (hδw : ∀ j < Q, 0 ≤ δ * w j / 2)
    (hP_err : 2 * (n : ℝ) * bondSum w δ Q ^ 2 + 2 * bondSum w δ Q ≤ ε / 2)
    (hTε₁ : T * ε₁ ≤ ε / 2)
    (γ : V → ℝ) (df : ℕ → V → ℝ) (x : ℕ → V)
    (hd : ∀ r' < n, ∀ j < Q, df (r' * Q + j) (x (r' * Q + j)) ≤
      2 * (δ * w j / 2) * bondSum w δ Q +
        if j + 1 = Q then T / (n : ℝ) * (γ (x (r' * Q + j)) + ε₁) +
          if i * n + r' = s then 2 * bondSum w δ Q else 0
        else 0)
    (hγg : ∀ k < n * Q, T * γ (x k) ≤ gu) :
    ∑ k ∈ Finset.range (n * Q), df k (x k) ≤ gu + ε := by
  let P : ℝ := bondSum w δ Q
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k hk => hδw k (Finset.mem_range.mp hk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg n) hn.symm
  rw [sum_range_mul]
  have hinner : ∀ r' ∈ Finset.range n,
      ∑ j ∈ Finset.range Q, df (r' * Q + j) (x (r' * Q + j)) ≤
        2 * P ^ 2 + gu / (n : ℝ) + T / (n : ℝ) * ε₁ +
          if i * n + r' = s then 2 * P else 0 := by
    intro r' hr'
    have hr'_lt : r' < n := Finset.mem_range.mp hr'
    have hterm : ∀ j ∈ Finset.range Q,
        df (r' * Q + j) (x (r' * Q + j)) ≤
          2 * (δ * w j / 2) * P +
            if j + 1 = Q then
              gu / (n : ℝ) + T / (n : ℝ) * ε₁ + if i * n + r' = s then 2 * P else 0
            else 0 := by
      intro j hj
      have hj_lt : j < Q := Finset.mem_range.mp hj
      have hk_lt : r' * Q + j < n * Q := by
        calc r' * Q + j < r' * Q + Q := Nat.add_lt_add_left hj_lt _
          _ = (r' + 1) * Q := by ring
          _ ≤ n * Q := Nat.mul_le_mul_right Q hr'_lt
      have hdx := hd r' hr'_lt j hj_lt
      have hγ_le : T / (n : ℝ) * γ (x (r' * Q + j)) ≤ gu / (n : ℝ) := by
        rw [show T / (n : ℝ) * γ (x (r' * Q + j)) = (T * γ (x (r' * Q + j))) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (hγg _ hk_lt) hn_pos.le
      by_cases hlast : j + 1 = Q
      · simp only [if_pos hlast] at hdx ⊢
        have hexp : T / (n : ℝ) * (γ (x (r' * Q + j)) + ε₁) =
            T / (n : ℝ) * γ (x (r' * Q + j)) + T / (n : ℝ) * ε₁ := by ring
        linarith
      · simp only [if_neg hlast] at hdx ⊢
        exact hdx
    calc ∑ j ∈ Finset.range Q, df (r' * Q + j) (x (r' * Q + j))
        ≤ ∑ j ∈ Finset.range Q,
            (2 * (δ * w j / 2) * P +
              if j + 1 = Q then
                gu / (n : ℝ) + T / (n : ℝ) * ε₁ + if i * n + r' = s then 2 * P else 0
              else 0) := Finset.sum_le_sum hterm
      _ = 2 * P ^ 2 + gu / (n : ℝ) + T / (n : ℝ) * ε₁ +
            if i * n + r' = s then 2 * P else 0 := by
          rw [Finset.sum_add_distrib, sum_range_ite_last hQ]
          have hsum_P : ∑ j ∈ Finset.range Q, 2 * (δ * w j / 2) * P = 2 * P ^ 2 := by
            rw [Finset.sum_congr rfl fun j _ =>
              show 2 * (δ * w j / 2) * P = (2 * P) * (δ * w j / 2) by ring,
              sum_bond_mul]
            change (2 * P) * P = 2 * P ^ 2
            ring
          rw [hsum_P]
          ring
  calc ∑ r' ∈ Finset.range n, ∑ j ∈ Finset.range Q, df (r' * Q + j) (x (r' * Q + j))
      ≤ ∑ r' ∈ Finset.range n,
          (2 * P ^ 2 + gu / (n : ℝ) + T / (n : ℝ) * ε₁ +
            if i * n + r' = s then 2 * P else 0) := Finset.sum_le_sum hinner
    _ ≤ (n : ℝ) * (2 * P ^ 2 + gu / (n : ℝ) + T / (n : ℝ) * ε₁) + 2 * P := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith [sum_range_ite_shift_le i n s (by linarith : 0 ≤ 2 * P)]
    _ = gu + T * ε₁ + (2 * (n : ℝ) * P ^ 2 + 2 * P) := by
        have hgn : (n : ℝ) * (gu / (n : ℝ)) = gu := mul_div_cancel₀ gu hn
        have hTn : (n : ℝ) * (T / (n : ℝ)) = T := mul_div_cancel₀ T hn
        calc (n : ℝ) * (2 * P ^ 2 + gu / (n : ℝ) + T / (n : ℝ) * ε₁) + 2 * P
            = (n : ℝ) * (gu / (n : ℝ)) + ((n : ℝ) * (T / (n : ℝ))) * ε₁ +
              (2 * (n : ℝ) * P ^ 2 + 2 * P) := by ring
          _ = gu + T * ε₁ + (2 * (n : ℝ) * P ^ 2 + 2 * P) := by rw [hgn, hTn]
    _ ≤ gu + ε := by linarith

private lemma sup_defect_sum {V : Type} {Q n i s : ℕ} (hQ : 0 < Q)
    (hn : (n : ℝ) ≠ 0) {δ T ε₁ ε γ₀ : ℝ} {w : ℕ → ℝ} (hδw : ∀ j < Q, 0 ≤ δ * w j / 2)
    (hT : 0 < T)
    (hP_err : 2 * (n : ℝ) * bondSum w δ Q ^ 2 + 2 * bondSum w δ Q ≤ ε / 2)
    (hTε₁ : T * ε₁ ≤ ε / 2)
    (γ : V → ℝ) (hγ : ∀ x, γ x ≤ γ₀) (df : ℕ → V → ℝ)
    (hd : ∀ r' < n, ∀ j < Q, ∀ x, df (r' * Q + j) x ≤
      2 * (δ * w j / 2) * bondSum w δ Q +
        if j + 1 = Q then T / (n : ℝ) * (γ x + ε₁) +
          if i * n + r' = s then 2 * bondSum w δ Q else 0
        else 0) :
    ∃ s_seq : ℕ → ℝ, (∀ k < n * Q, ∀ x, df k x ≤ s_seq k) ∧
      ∑ k ∈ Finset.range (n * Q), s_seq k ≤ T * γ₀ + ε := by
  let P : ℝ := bondSum w δ Q
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k hk => hδw k (Finset.mem_range.mp hk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg n) hn.symm
  let s_seq : ℕ → ℝ := fun k =>
    2 * (δ * w (k % Q) / 2) * P +
      if k % Q + 1 = Q then
        T / (n : ℝ) * (γ₀ + ε₁) + if i * n + k / Q = s then 2 * P else 0
      else 0
  refine ⟨s_seq, ?_, ?_⟩
  · intro k hk x
    have hr'_lt : k / Q < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj_lt : k % Q < Q := Nat.mod_lt k hQ
    have hk_eq : (k / Q) * Q + k % Q = k := by rw [mul_comm (k / Q) Q, Nat.div_add_mod]
    have hdx := hd (k / Q) hr'_lt (k % Q) hj_lt x
    rw [hk_eq] at hdx
    have hγ0 : T / (n : ℝ) * (γ x + ε₁) ≤ T / (n : ℝ) * (γ₀ + ε₁) :=
      mul_le_mul_of_nonneg_left (by linarith [hγ x]) (div_nonneg hT.le hn_pos.le)
    simp only [s_seq]
    by_cases hlast : k % Q + 1 = Q
    · simp only [if_pos hlast] at hdx ⊢
      linarith
    · simp only [if_neg hlast] at hdx ⊢
      exact hdx
  · rw [sum_range_mul]
    have hinner : ∀ r' ∈ Finset.range n,
        ∑ j ∈ Finset.range Q, s_seq (r' * Q + j) =
          2 * P ^ 2 + T / (n : ℝ) * (γ₀ + ε₁) + if i * n + r' = s then 2 * P else 0 := by
      intro r' _
      have hterm : ∀ j ∈ Finset.range Q,
          s_seq (r' * Q + j) =
            2 * (δ * w j / 2) * P +
              if j + 1 = Q then
                T / (n : ℝ) * (γ₀ + ε₁) + if i * n + r' = s then 2 * P else 0
              else 0 := by
        intro j hj
        have hj_lt : j < Q := Finset.mem_range.mp hj
        have hdiv : (r' * Q + j) / Q = r' := by
          rw [mul_comm r' Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hj_lt, add_zero]
        have hmod : (r' * Q + j) % Q = j := by
          rw [mul_comm r' Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        simp only [s_seq, hdiv, hmod]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_range_ite_last hQ]
      have hsum_P : ∑ j ∈ Finset.range Q, 2 * (δ * w j / 2) * P = 2 * P ^ 2 := by
        rw [Finset.sum_congr rfl fun j _ =>
          show 2 * (δ * w j / 2) * P = (2 * P) * (δ * w j / 2) by ring,
          sum_bond_mul]
        change (2 * P) * P = 2 * P ^ 2
        ring
      rw [hsum_P]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hshift := sum_range_ite_shift_le i n s (by linarith : 0 ≤ 2 * P)
    have hTn : (n : ℝ) * (T / (n : ℝ)) = T := mul_div_cancel₀ T hn
    have halg : (n : ℝ) * (2 * P ^ 2 + T / (n : ℝ) * (γ₀ + ε₁)) + 2 * P =
        T * γ₀ + T * ε₁ + (2 * (n : ℝ) * P ^ 2 + 2 * P) := by
      calc (n : ℝ) * (2 * P ^ 2 + T / (n : ℝ) * (γ₀ + ε₁)) + 2 * P
          = ((n : ℝ) * (T / (n : ℝ))) * γ₀ + ((n : ℝ) * (T / (n : ℝ))) * ε₁ +
            (2 * (n : ℝ) * P ^ 2 + 2 * P) := by ring
        _ = T * γ₀ + T * ε₁ + (2 * (n : ℝ) * P ^ 2 + 2 * P) := by rw [hTn]
    linarith

/-! ### Main interpolation theorem -/

/-- **The profile inside the rounds.** `Phi r` is the profile at the start of the round `r`. A block has
`n` rounds and the time `T`. All errors that come from the mesh are below `ε` for large `n`. -/
theorem exists_interpolation [Nonempty B] (C : FiniteRangeCoupling d) (D : Finset (Fin d → ℤ))
    (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (Q m₀ : ℕ) (hr : Round C a b w σ Q m₀) (T : ℝ)
    (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ (m s : ℕ) (E : Env (Slots (B := B) Λ)),
      s < m * n → E.I = Pattern.inside B Λ D →
      Follows E a b w σ Q (m * n) s (m * n) (C.wSite * T / n) →
      ∀ (Phi : ℕ → Slots (B := B) Λ → ℝ) (x₀ : Fin d → ℤ) (R ρ γ₀ : ℝ)
        (g : ℕ → (Fin d → ℤ) → ℝ) (γ : ℕ → Slots (B := B) Λ → ℝ),
        (∀ r x, 0 ≤ Phi r x ∧ Phi r x ≤ 1) → (∀ r x, Phi r x ≠ 0 → ‖st x - x₀‖ ≤ R) →
        (∀ i u, 0 ≤ g i u) → (∀ i x, 0 ≤ γ i x ∧ γ i x ≤ γ₀) →
        (∀ i < m, ∀ r, i * n ≤ r → r ≤ (i + 1) * n → ∀ u x y, ‖st x - u‖ ≤ ρ → ‖st y - u‖ ≤ ρ →
          |Phi r x - Phi r y| ≤ (1 + ‖st x - st y‖) * g i u) →
        (∀ i < m, ∀ r r', i * n ≤ r → r ≤ (i + 1) * n → i * n ≤ r' → r' ≤ (i + 1) * n →
          ∀ u x, ‖st x - u‖ ≤ ρ → |Phi r x - Phi r' x| ≤ g i u) →
        (∀ i < m, ∀ u x, ‖st x - u‖ ≤ ρ → T * γ i x ≤ g i u) →
        (∀ i < m, ∀ r, i * n ≤ r → r < (i + 1) * n → ∀ x, |seamed s r (Phi r) x +
          T / n * listGen C a b w Q (seamed s r (Phi r)) x - Phi (r + 1) x| ≤ T / n * (γ i x + ε₁)) →
        ∃ φ : ℕ → Slots (B := B) Λ → ℝ,
          (∀ r ≤ m * n, φ (r * Q) = Phi r) ∧
          (∀ r < m * n, ∀ j < Q, ∀ x, ∃ e, φ (r * Q + j) x ≤ Phi r (x.1, e) + ε) ∧
          (∀ i < m, ∀ Ψ : Slots (B := B) Λ → ℝ, (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) →
            ∑ j ∈ Finset.range (n * Q), ∑ x, |E.defect φ (i * n * Q + j) x| * Ψ x ≤
              T * ∑ x, γ i x * Ψ x + ε) ∧
          ∀ i < m, ProfileBlock E st x₀ φ (i * n * Q) (n * Q) (R + C.range) ρ
            (fun u => g i u + ε) (T * ∑ x, γ i x + ε) (T * γ₀ + ε) := by
  let S_card : ℝ := (Fintype.card (Slots (B := B) Λ) : ℝ)
  let M_card : ℝ := S_card + 1
  have hS_nonneg : 0 ≤ S_card := Nat.cast_nonneg _
  have hM_ge_one : 1 ≤ M_card := by linarith
  have hM_pos : 0 < M_card := by linarith
  let ε₁ : ℝ := ε / (2 * T * M_card)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  have hTε₁M : T * ε₁ * M_card = ε / 2 := by
    have h1 : 2 * T * M_card ≠ 0 := by positivity
    calc T * (ε / (2 * T * M_card)) * M_card
        = (ε / (2 * T * M_card)) * (2 * T * M_card) / 2 := by ring
      _ = ε / 2 := by rw [div_mul_cancel₀ ε h1]
  have hTε₁_S : T * ε₁ * S_card ≤ ε / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : S_card ≤ M_card) (by positivity)) hTε₁M.le
  have hTε₁_one : T * ε₁ ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hM_ge_one (show 0 ≤ T * ε₁ by positivity)
    linarith
  let W : ℝ := ∑ k ∈ Finset.range Q, |w k|
  let C₁ : ℝ := |C.wSite| * T * W / 2
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (max 1 (max C₁ (max (2 * C₁ / ε) (2 * (2 * C₁ ^ 2 + 2 * C₁) * M_card / ε))))
  refine ⟨ε₁, hε₁_pos, Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩⟩
  have hn_ge : max 1 (max C₁ (max (2 * C₁ / ε) (2 * (2 * C₁ ^ 2 + 2 * C₁) * M_card / ε))) ≤
      (n : ℝ) := le_trans hN₀.le (Nat.cast_le.mpr hn)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos_real.ne'
  have hC₁_le_n : C₁ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have h2C₁_le : 2 * C₁ / ε ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_ge
  have herr_n : 2 * (2 * C₁ ^ 2 + 2 * C₁) * M_card / ε ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_ge
  intro m s E hs _hI hF Phi x₀ R ρ γ₀ g γ hPhi01 hPhisupp hg hγ hPhilip hPhidrift hγg hPhiStep
  have hmn_pos : 0 < m * n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  let δ : ℝ := C.wSite * T / n
  have hδw : ∀ j < Q, 0 ≤ δ * w j / 2 := by
    intro j hj
    by_cases hon : isOnsite a b w σ j
    · rw [hon.2.1]; simp
    · have hσ0 : σ j = 0 := (not_isOnsite_spec hr hj hon).2.2
      have hp := (hF 0 hmn_pos j hj).2.2
      have hunit := (E.unit (0 * Q + j)).1
      simp only [hσ0, ite_self, add_zero] at hp
      linarith
  let P : ℝ := bondSum w δ Q
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun k hk => hδw k (Finset.mem_range.mp hk)
  have hP_le : P ≤ C₁ / (n : ℝ) := by
    have h1 : P = ∑ k ∈ Finset.range Q, |δ * w k / 2| :=
      Finset.sum_congr rfl fun k hk => (abs_of_nonneg (hδw k (Finset.mem_range.mp hk))).symm
    have h2 : ∑ k ∈ Finset.range Q, |δ * w k / 2| = (|C.wSite| * T / (2 * (n : ℝ))) * W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [δ, abs_div, abs_mul, abs_of_pos hT, abs_of_pos hn_pos_real,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      ring
    have h3 : (|C.wSite| * T / (2 * (n : ℝ))) * W = C₁ / (n : ℝ) := by
      simp only [C₁]; ring
    linarith
  have hP_le_one : P ≤ 1 := le_trans hP_le ((div_le_one hn_pos_real).mpr hC₁_le_n)
  have h2P_le_eps : 2 * P ≤ ε := by
    have h1 : 2 * C₁ ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h2C₁_le
    have h2 : 2 * (C₁ / (n : ℝ)) ≤ ε := by
      rw [show 2 * (C₁ / (n : ℝ)) = (2 * C₁) / (n : ℝ) by ring, div_le_iff₀ hn_pos_real]
      linarith
    linarith
  have hP_err_M : (2 * (n : ℝ) * P ^ 2 + 2 * P) * M_card ≤ ε / 2 := by
    have hsq : P ^ 2 ≤ (C₁ / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hP_nonneg hP_le 2
    have hlin : 2 * (n : ℝ) * P ^ 2 + 2 * P ≤
        2 * (n : ℝ) * (C₁ / (n : ℝ)) ^ 2 + 2 * (C₁ / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (n : ℝ) by linarith)
      linarith
    have heq : 2 * (n : ℝ) * (C₁ / (n : ℝ)) ^ 2 + 2 * (C₁ / (n : ℝ)) =
        (2 * C₁ ^ 2 + 2 * C₁) / (n : ℝ) := by
      rw [eq_div_iff hn_ne]
      calc (2 * (n : ℝ) * (C₁ / (n : ℝ)) ^ 2 + 2 * (C₁ / (n : ℝ))) * (n : ℝ)
          = 2 * ((C₁ / (n : ℝ)) * (n : ℝ)) ^ 2 + 2 * ((C₁ / (n : ℝ)) * (n : ℝ)) := by ring
        _ = 2 * C₁ ^ 2 + 2 * C₁ := by rw [div_mul_cancel₀ C₁ hn_ne]
    have hbound1 : 2 * (n : ℝ) * P ^ 2 + 2 * P ≤ (2 * C₁ ^ 2 + 2 * C₁) / (n : ℝ) := by linarith
    have h4 : 2 * (2 * C₁ ^ 2 + 2 * C₁) * M_card ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp herr_n
    have hbound2 : ((2 * C₁ ^ 2 + 2 * C₁) / (n : ℝ)) * M_card ≤ ε / 2 := by
      have hmul : (((2 * C₁ ^ 2 + 2 * C₁) / (n : ℝ)) * M_card) * (2 * (n : ℝ)) ≤
          (ε / 2) * (2 * (n : ℝ)) := by
        calc (((2 * C₁ ^ 2 + 2 * C₁) / (n : ℝ)) * M_card) * (2 * (n : ℝ))
            = 2 * (((2 * C₁ ^ 2 + 2 * C₁) / (n : ℝ)) * (n : ℝ)) * M_card := by ring
          _ = 2 * (2 * C₁ ^ 2 + 2 * C₁) * M_card := by rw [div_mul_cancel₀ _ hn_ne]
          _ ≤ (n : ℝ) * ε := h4
          _ = (ε / 2) * (2 * (n : ℝ)) := by ring
      exact le_of_mul_le_mul_right hmul (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hbound1 hM_pos.le) hbound2
  have hP_err_S : (2 * (n : ℝ) * P ^ 2 + 2 * P) * S_card ≤ ε / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : S_card ≤ M_card) (by positivity)) hP_err_M
  have hP_err_one : 2 * (n : ℝ) * P ^ 2 + 2 * P ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hM_ge_one (show 0 ≤ 2 * (n : ℝ) * P ^ 2 + 2 * P by positivity)
    linarith
  let φ := interpPhi a b w σ δ Q m n s Phi
  have hd_i : ∀ i < m, ∀ r' < n, ∀ j < Q, ∀ x,
      |E.defect φ (i * n * Q + (r' * Q + j)) x| ≤
        2 * (δ * w j / 2) * P +
          if j + 1 = Q then
            T / (n : ℝ) * (γ i x + ε₁) + if i * n + r' = s then 2 * P else 0
          else 0 := by
    intro i hi r' hr' j hj x
    rw [show i * n * Q + (r' * Q + j) = (i * n + r') * Q + j by ring]
    exact interpPhi_defect_le hr hF hPhi01 hδw hPhiStep hi hr' hj x
  have hweighted : ∀ i < m, ∀ Ψ : Slots (B := B) Λ → ℝ, (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) →
      ∑ k ∈ Finset.range (n * Q), ∑ x, |E.defect φ (i * n * Q + k) x| * Ψ x ≤
        T * ∑ x, γ i x * Ψ x + ε := by
    intro i hi Ψ hΨ
    exact weighted_defect_sum hr.pos hn_ne hδw hT hε₁_pos hP_err_S hTε₁_S (γ i)
      (fun k x => |E.defect φ (i * n * Q + k) x|) (hd_i i hi) Ψ hΨ
  refine ⟨φ, fun r hr_le => interpPhi_round a b w σ δ hr.pos Phi hr_le, ?_, hweighted, ?_⟩
  · intro r hr_lt j hj x
    obtain ⟨e, he⟩ := interpPhi_upper hr δ hPhi01 hδw hr_lt hj x
    exact ⟨e, by linarith⟩
  · intro i hi
    refine ⟨interpPhi_unit hr δ hPhi01 hδw hP_le_one, interpPhi_supp hr δ hPhisupp,
      fun u => by linarith [hg i u],
      fun k hk u x y hxu hyu => interpPhi_lip hr δ hPhi01 hδw h2P_le_eps hε hPhilip hi hk u x y
        hxu hyu,
      ?_, ?_, ?_, ?_⟩
    · intro u x hxu
      have hidx : i * n * Q + n * Q = (i + 1) * n * Q := by ring
      have hφ1 : φ ((i + 1) * n * Q) = Phi ((i + 1) * n) :=
        interpPhi_round a b w σ δ hr.pos Phi (Nat.mul_le_mul_right n hi)
      have hφ2 : φ (i * n * Q) = Phi (i * n) :=
        interpPhi_round a b w σ δ hr.pos Phi (Nat.mul_le_mul_right n hi.le)
      rw [hidx, hφ1, hφ2]
      have h1 := hPhidrift i hi ((i + 1) * n) (i * n)
        (Nat.mul_le_mul_right n (Nat.le_succ i)) le_rfl le_rfl
        (Nat.mul_le_mul_right n (Nat.le_succ i)) u x hxu
      linarith
    · intro u x hx
      exact path_defect_sum hr.pos hn_ne hδw hP_err_one hTε₁_one (γ i)
        (fun k y => |E.defect φ (i * n * Q + k) y|) x
        (fun r' hr' j hj => hd_i i hi r' hr' j hj (x (r' * Q + j)))
        (fun k hk => hγg i hi u (x k) (hx k hk))
    · simpa only [mul_one] using hweighted i hi (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    · exact sup_defect_sum hr.pos hn_ne hδw hT hP_err_one hTε₁_one (γ i) (fun x => (hγ i x).2)
        (fun k x => |E.defect φ (i * n * Q + k) x|) (hd_i i hi)

end HeisenbergDyson
