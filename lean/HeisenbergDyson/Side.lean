-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.BlockFacts
public import HeisenbergDyson.EarlyDecay

@[expose] public section

/-!
# One direction of time of a good picture

`Side` collects what is known of a good picture in one direction of time: good windows and good rounds
in all blocks, the loss of energy in quiet rounds, and the relations between the lengths. For a profile
with known slopes in the blocks this gives the square norm of the deviation over any interval of
blocks, and its pairing with a test vector.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

/-- The numbers that belong to one direction. -/
structure Nums where
  (Ko Q n m A M N : ℕ)
  (S S' R₁ D₀ Rs ρ δ ε κ w₀ KC η ϱ Ck : ℝ)

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B]
  {Λ : Finset (Fin d → ℤ)}

/-- **One direction of a good picture.** -/
structure Side (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
    (u : Nums) (G : ℕ → Finset ℕ) : Prop where
  run : GoodRun E st x₀ a b w u.δ C.range u.Q u.n 0 (u.m + 1) u.A u.M u.S u.S' u.R₁ u.R₁ u.D₀ u.KC
    (u.n / 2) G
  tame : Tame E st C.range u.Q u.N u.κ
  energy : ∀ j, E.Quiet a b w u.Q u.δ j → ∀ v : Slots (B := B) Λ → ℝ,
    (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
      sqn (E.T j u.Q *ᵥ v) ≤ sqn v - u.δ * Env.form a b w u.Q (E.H j) v + u.ε * u.δ * sqn v ∧
      sqn ((E.T j u.Q)ᵀ *ᵥ v) ≤ sqn v - u.δ * Env.form a b w u.Q (E.H j) v + u.ε * u.δ * sqn v
  covers : CoversBonds C Λ a b w u.Q u.w₀
  osc : ∀ (H : Set (Slots (B := B) Λ)) (O : Finset (Slots (B := B) Λ)) (m D₀ : ℕ),
    (∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ m + u.Ko → v ∈ Λ) →
    (∀ α ∈ O, (Finset.univ.filter fun o : Slots (B := B) Λ =>
      o ∉ H ∧ ‖o.1.val - α.1.val‖ ≤ m + u.Ko).card < 2 * d) →
    (∀ v : Fin d → ℤ, (O.filter fun α => ‖α.1.val - v‖ ≤ m + u.Ko).card ≤ D₀) →
    ∀ s t : Slots (B := B) Λ → Slots (B := B) Λ,
      (∀ α ∈ O, s α ∈ H ∧ t α ∈ H ∧ ‖(s α).1.val - α.1.val‖ ≤ m ∧ ‖(t α).1.val - α.1.val‖ ≤ m) →
      ∀ Y : Slots (B := B) Λ → ℝ, ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤
        u.Ko * (m + 1) * D₀ * u.w₀⁻¹ * Env.form a b w u.Q H Y
  ball : ∀ v, ‖v - x₀‖ ≤ u.S + u.R₁ → v ∈ Λ
  kernel : ∀ ϱ : ℝ, 1 ≤ ϱ → ∀ v : Fin d → ℤ,
    (∑ i : Slots (B := B) Λ, if ‖st i - v‖ ≤ ϱ then kern (st i) v else 0) ≤ u.Ck * ϱ ^ 2
  dim : 3 ≤ d
  range_pos : 1 ≤ C.range
  Q_pos : 0 < u.Q
  n_pos : 0 < u.n
  δ_pos : 0 < u.δ
  ε_nonneg : 0 ≤ u.ε
  ε_small : u.ε * u.δ * ((u.m + 1 : ℕ) * u.n) ≤ 1
  κ_small : u.κ ≤ 1 / 8
  fits : (u.m + 2) * u.n ≤ u.N
  w₀_pos : 0 < u.w₀
  KC_nonneg : 0 ≤ u.KC
  η_nonneg : 0 ≤ u.η
  ϱ_ge : 1 ≤ u.ϱ
  net : 3 + u.D₀ + leak d u.A u.M u.n u.κ * (u.A * (1 + C.range)) ≤ u.η * (u.A * (1 + C.range))
  radius : C.range * ((u.A : ℝ) + 1) ≤ u.ρ
  reach : (C.range : ℝ) * u.M ≤ u.ρ
  large : u.Rs + C.range * (u.A + 1) ≤ u.S
  room : 2 * ((C.range * u.M : ℕ) + (u.Ko : ℝ) + C.range * u.A) ≤ u.R₁
  wide : 2 * d ≤ C.range * u.M
  outer : u.S + C.range * u.M ≤ u.S'

/-- The strands of the region at the start of the block `j`. -/
def blockRegion (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums) (j : ℕ) :
    Finset (Slots (B := B) Λ) := region E st x₀ (j * u.n * u.Q) u.S

/-- The sum of the total variations of the strands. -/
def sum1 (C : FiniteRangeCoupling d) (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums)
    (g : (Fin d → ℤ) → ℝ) (j : ℕ) : ℝ :=
  ∑ α ∈ blockRegion E x₀ u j, tvb C.range u.A g (st α)

/-- The sum of the squares of the total variations. -/
def sum2 (C : FiniteRangeCoupling d) (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums)
    (g : (Fin d → ℤ) → ℝ) (j : ℕ) : ℝ :=
  ∑ α ∈ blockRegion E x₀ u j, tvb C.range u.A g (st α) ^ 2

/-- The energy of the net masses. -/
def sumN (C : FiniteRangeCoupling d) (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums)
    (g : (Fin d → ℤ) → ℝ) (j : ℕ) : ℝ :=
  ∑ α ∈ blockRegion E x₀ u j, ∑ α' ∈ blockRegion E x₀ u j,
    (theta E st (j * u.n * u.Q) u.R₁ u.η α * tvb C.range u.A g (st α)) *
      (theta E st (j * u.n * u.Q) u.R₁ u.η α' * tvb C.range u.A g (st α')) * kern (st α) (st α')

/-- The constant of the oscillation. -/
def Nums.KP (u : Nums) (C : FiniteRangeCoupling d) : ℝ :=
  u.Ko * ((C.range * u.M : ℕ) + 1) * (2 * d : ℕ) * u.w₀⁻¹

/-- The part of the mass that a walk may carry away. -/
def Nums.lk (u : Nums) (d : ℕ) : ℝ := leak d u.A u.M u.n u.κ

/-- The price of the block `j` on a good slice. -/
def blockPrice (C : FiniteRangeCoupling d) (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums)
    (g : (Fin d → ℤ) → ℝ) (r₁ rs : ℝ) (j : ℕ) : ℝ :=
  3 * (u.KP C * sum2 C E x₀ u g j + u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) * sumN C E x₀ u g j +
    u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)))

/-- The error of the block `j` on a good slice. -/
def blockErr (C : FiniteRangeCoupling d) (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums)
    (g : (Fin d → ℤ) → ℝ) (r₁ : ℝ) (j : ℕ) : ℝ :=
  u.lk d * (2 * sum1 C E x₀ u g j + r₁)

/-- The square norm of the deviation of the block `j`. -/
def blockSq (C : FiniteRangeCoupling d) (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums)
    (g : (Fin d → ℤ) → ℝ) (r₁ rs : ℝ) (j : ℕ) : ℝ :=
  8 * d * sum2 C E x₀ u g j + 4 * (u.lk d * sum1 C E x₀ u g j) ^ 2 + 2 * (rs * r₁)

section Facts
variable {E : Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ}
  {u : Nums} {G : ℕ → Finset ℕ} (h : Side C E x₀ a b w u G)
include h

lemma Side.window {j : ℕ} (hj : j < u.m + 1) :
    GoodWindow E st x₀ C.range u.Q u.n (j * u.n) u.A u.M u.S u.R₁ u.R₁ u.D₀ := by
  simpa using h.run.window j hj

lemma Side.R₁_nonneg : 0 ≤ u.R₁ := le_trans (by positivity) h.room

/-- The block `j` with a smooth profile. -/
lemma Side.block {φ : ℕ → Slots (B := B) Λ → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j : ℕ}
    (hj : j < u.m)
    (hp : ProfileBlock E st x₀ φ (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ g r₁ rs) :
    BlockSetting E st x₀ C.range u.Q u.n (j * u.n) u.A u.M u.N u.S u.R₁ u.R₁ u.D₀ u.κ u.Rs u.ρ φ g
      r₁ rs where
  window := h.window (by omega)
  tame := h.tame
  profile := hp
  one_le := h.range_pos
  pos := h.Q_pos
  small := h.κ_small
  fits := by have := h.fits; nlinarith
  radius := h.radius
  large := h.large

/-- Where the profile varies the slots are inside. -/
lemma Side.inside {φ : ℕ → Slots (B := B) Λ → ℝ} (hsupp : ∀ l x, φ l x ≠ 0 → ‖st x - x₀‖ ≤ u.Rs)
    (l : ℕ) (hl : φ l (E.a l) ≠ φ l (E.b l)) : E.a l ∈ E.I ∧ E.b l ∈ E.I := by
  have hstep := h.tame.step l
  have hin := (h.window (j := 0) (by omega)).inner
  have hR := h.R₁_nonneg
  have hlarge := h.large
  have hA : (0 : ℝ) ≤ C.range * u.A := by positivity
  have hrA : (0 : ℝ) ≤ C.range := by positivity
  have key : ∀ x y : Slots (B := B) Λ, ‖st x - st y‖ ≤ C.range → φ l x ≠ 0 →
      x ∈ E.I ∧ y ∈ E.I := by
    intro x y hxy hx
    have h1 := hsupp l x hx
    refine ⟨hin x (by nlinarith), hin y ?_⟩
    have h2 : st y - x₀ = -(st x - st y) + (st x - x₀) := by abel
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    nlinarith
  by_cases h0 : φ l (E.a l) = 0
  · have := key (E.b l) (E.a l) (by rwa [norm_sub_rev]) fun h1 => hl (h0.trans h1.symm)
    exact ⟨this.2, this.1⟩
  · exact key (E.a l) (E.b l) hstep h0

lemma Side.vanish {φ : ℕ → Slots (B := B) Λ → ℝ} (hsupp : ∀ l x, φ l x ≠ 0 → ‖st x - x₀‖ ≤ u.Rs)
    (l : ℕ) (x : Slots (B := B) Λ) (hx : x ∉ E.I) : φ l x = 0 := by
  by_contra h0
  have h1 := hsupp l x h0
  have hR := h.R₁_nonneg
  have hlarge := h.large
  have hA : (0 : ℝ) ≤ C.range * (u.A + 1) := by positivity
  exact hx ((h.window (j := 0) (by omega)).inner x (by linarith))

lemma Side.norms {φ : ℕ → Slots (B := B) Λ → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j : ℕ}
    (hj : j < u.m) (hp : ProfileBlock E st x₀ φ (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ g r₁ rs) :
    ∑ x, |E.dev φ (j * u.n * u.Q) (u.n * u.Q) x| ≤ sum1 C E x₀ u g j + r₁ ∧
      sqn (E.dev φ (j * u.n * u.Q) (u.n * u.Q)) ≤ blockSq C E x₀ u g r₁ rs j := by
  have hs := h.block hj hp
  have hM : 2 * ((C.range : ℝ) * u.M) ≤ u.R₁ := by
    refine le_trans ?_ h.room
    push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ u.Ko), (by positivity : (0 : ℝ) ≤ C.range * u.A)]
  exact ⟨hs.l1, hs.square hM⟩

/-- **The block `j` against a test function on a good slice** of the next block. -/
lemma Side.pair_round {φ : ℕ → Slots (B := B) Λ → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j : ℕ}
    (hj : j < u.m) (hp : ProfileBlock E st x₀ φ (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ g r₁ rs)
    {t : ℕ} (ht : j * u.n + u.n + t ∈ G (j + 1)) (Y : Slots (B := B) Λ → ℝ) (hY : ∀ x, |Y x| ≤ 1)
    (hYs : ∀ x, x ∉ E.H (j * u.n * u.Q + (u.n * u.Q + (t + 1) * u.Q)) ∩ E.I → Y x = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (E.T (j * u.n * u.Q + u.n * u.Q) ((t + 1) * u.Q) *ᵥ
        E.dev φ (j * u.n * u.Q) (u.n * u.Q)) x * Y x| ≤ e + blockErr C E x₀ u g r₁ j ∧
      e ^ 2 ≤ blockPrice C E x₀ u g r₁ rs j *
        Env.form a b w u.Q (E.H (j * u.n * u.Q + (u.n * u.Q + (t + 1) * u.Q))) Y := by
  obtain ⟨-, htn, hquiet, hC⟩ := h.run.good (j + 1) (by omega) _ ht
  have htn' : t + 1 ≤ u.n := by nlinarith
  have hcut : (0 + (j * u.n + u.n + t)) * u.Q + u.Q =
      j * u.n * u.Q + (u.n * u.Q + (t + 1) * u.Q) := by ring
  have hH : E.H (j * u.n * u.Q + (u.n * u.Q + (t + 1) * u.Q)) =
      E.H ((0 + (j * u.n + u.n + t)) * u.Q) := by
    rw [← hcut, hquiet.holes le_rfl]
  have hs := h.block hj hp
  have hlarge := h.large
  have hrA1 := h.range_pos
  have hrA : (1 : ℝ) ≤ C.range := by exact_mod_cast hrA1
  have hA0 : (0 : ℝ) ≤ u.A := Nat.cast_nonneg _
  have hpair := hs.pair h.dim (n' := u.n * u.Q + (t + 1) * u.Q) (Nat.le_add_right _ _)
    (by nlinarith [Nat.mul_le_mul_right u.Q htn']) (h.inside hp.supp) h.ball h.η_nonneg h.net
    h.covers.nonneg h.w₀_pos h.KC_nonneg h.covers h.osc h.room h.wide (by nlinarith) h.outer
    (by rw [hH]; exact hC) h.ϱ_ge (h.kernel _ h.ϱ_ge) Y hY hYs
  rw [Nat.add_sub_cancel_left] at hpair
  exact hpair

omit [Nonempty B] h in
lemma sum1_nonneg {g : (Fin d → ℤ) → ℝ} (hg : ∀ v, 0 ≤ g v) (j : ℕ) : 0 ≤ sum1 C E x₀ u g j :=
  Finset.sum_nonneg fun _ _ => tvb_nonneg hg _

omit [Nonempty B] h in
lemma sum2_nonneg (g : (Fin d → ℤ) → ℝ) (j : ℕ) : 0 ≤ sum2 C E x₀ u g j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty B] in
lemma Side.sumN_nonneg {g : (Fin d → ℤ) → ℝ} (hg : ∀ v, 0 ≤ g v) (j : ℕ) :
    0 ≤ sumN C E x₀ u g j := by
  have hθ : ∀ α, 0 ≤ theta E st (j * u.n * u.Q) u.R₁ u.η α := by
    intro α
    unfold theta
    split_ifs
    exacts [h.η_nonneg, zero_le_one]
  exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun α' _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hθ α) (tvb_nonneg hg _))
      (mul_nonneg (hθ α') (tvb_nonneg hg _))) (kern_pos _ _).le

omit [Nonempty B] in
lemma Side.KP_nonneg : 0 ≤ u.KP C :=
  mul_nonneg (by positivity) (inv_nonneg.mpr h.w₀_pos.le)

omit [Nonempty B] in
lemma Side.kernel_nonneg : 0 ≤ u.Ck * u.ϱ ^ 2 :=
  le_trans (Finset.sum_nonneg fun i _ => by split_ifs; exacts [(kern_pos _ _).le, le_rfl]) (h.kernel _ h.ϱ_ge x₀)

omit [Nonempty B] in
/-- The bounds of the defects are not negative. -/
lemma Side.defects_nonneg {φ : ℕ → Slots (B := B) Λ → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {c m : ℕ}
    (hp : ProfileBlock E st x₀ φ c m u.Rs u.ρ g r₁ rs) : 0 ≤ r₁ ∧ 0 ≤ rs := by
  obtain ⟨s, hs, hsum⟩ := hp.defect_sup
  refine ⟨le_trans (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => abs_nonneg _)
    hp.defect_l1, le_trans (Finset.sum_nonneg fun i hi => ?_) hsum⟩
  exact (abs_nonneg _).trans (hs i (Finset.mem_range.mp hi) (E.a 0))

omit [Nonempty B] in
lemma Side.price_nonneg {φ : ℕ → Slots (B := B) Λ → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {c m : ℕ}
    (hp : ProfileBlock E st x₀ φ c m u.Rs u.ρ g r₁ rs) (j : ℕ) :
    0 ≤ blockPrice C E x₀ u g r₁ rs j := by
  obtain ⟨h1, h2⟩ := h.defects_nonneg hp
  have h3 : (0 : ℝ) ≤ u.ϱ ^ (2 - (d : ℝ)) := Real.rpow_nonneg (by linarith [h.ϱ_ge]) _
  refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg h.KP_nonneg (sum2_nonneg _ _))
    (mul_nonneg (mul_nonneg h.KC_nonneg (by positivity)) (h.sumN_nonneg hp.nonneg _)))
    (mul_nonneg h.KC_nonneg (mul_nonneg h1 (add_nonneg (mul_nonneg h2 h.kernel_nonneg)
      (mul_nonneg h3 h1)))))

omit [Nonempty B] in
/-- The good rounds of the block `j + 1`, counted from another round. -/
lemma Side.shifted (j i : ℕ) (hi : j + i + 1 < u.m + 1) :
    (∀ r ∈ (G (j + i + 1)).image fun r => r - j * u.n, (i + 1) * u.n ≤ r ∧ r < (i + 2) * u.n ∧
      j * u.n + r ∈ G (j + i + 1) ∧ E.Quiet a b w u.Q u.δ (j * u.n * u.Q + r * u.Q)) ∧
    (u.n / 2 : ℝ) ≤ ((G (j + i + 1)).image fun r => r - j * u.n).card := by
  constructor
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h1, h2, h3, -⟩ := h.run.good _ hi r' hr'
    have h4 : (j + i + 1) * u.n = j * u.n + (i + 1) * u.n := by ring
    have h5 : (j + i + 1 + 1) * u.n = j * u.n + (i + 2) * u.n := by ring
    have h6 : j * u.n + (r' - j * u.n) = r' := by omega
    refine ⟨by omega, by omega, by rwa [h6], ?_⟩
    have h7 : j * u.n * u.Q + (r' - j * u.n) * u.Q = (0 + r') * u.Q := by
      rw [← add_mul, h6, zero_add]
    rwa [h7]
  · rw [Finset.card_image_of_injOn]
    · exact h.run.many _ hi
    · intro r hr r' hr' heq
      have h1 := (h.run.good _ hi r (Finset.mem_coe.mp hr)).1
      have h2 := (h.run.good _ hi r' (Finset.mem_coe.mp hr')).1
      have h4 : (j + i + 1) * u.n = j * u.n + (i + 1) * u.n := by ring
      simp only at heq
      omega

/-- **The blocks `j, ..., j + k - 1` against a test function on good slices.** -/
lemma Side.pairs {φ : ℕ → Slots (B := B) Λ → ℝ} {g : ℕ → (Fin d → ℤ) → ℝ} {r₁ rs : ℝ}
    {j i : ℕ} (hji : j + i < u.m)
    (hp : ProfileBlock E st x₀ φ ((j + i) * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g (j + i)) r₁ rs)
    {r : ℕ} (hr : r ∈ (G (j + i + 1)).image fun r => r - j * u.n) (Y : Slots (B := B) Λ → ℝ)
    (hY : ∀ x, |Y x| ≤ 1) (hYs : ∀ x, x ∉ E.H (j * u.n * u.Q + (r + 1) * u.Q) ∩ E.I → Y x = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (E.T (j * u.n * u.Q + (i + 1) * (u.n * u.Q))
        ((r + 1) * u.Q - (i + 1) * (u.n * u.Q)) *ᵥ
          E.dev φ (j * u.n * u.Q + i * (u.n * u.Q)) (u.n * u.Q)) x * Y x| ≤
        e + blockErr C E x₀ u (g (j + i)) r₁ (j + i) ∧
      e ^ 2 ≤ blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i) *
        Env.form a b w u.Q (E.H (j * u.n * u.Q + (r + 1) * u.Q)) Y := by
  obtain ⟨h1, h2, h3, -⟩ := (h.shifted j i (by omega)).1 r hr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  have e1 : j * u.n + ((i + 1) * u.n + t) = (j + i) * u.n + u.n + t := by ring
  have e2 : j * u.n * u.Q + ((i + 1) * u.n + t + 1) * u.Q =
      (j + i) * u.n * u.Q + (u.n * u.Q + (t + 1) * u.Q) := by ring
  have e3 : j * u.n * u.Q + (i + 1) * (u.n * u.Q) = (j + i) * u.n * u.Q + u.n * u.Q := by ring
  have e4 : ((i + 1) * u.n + t + 1) * u.Q - (i + 1) * (u.n * u.Q) = (t + 1) * u.Q := by
    have : ((i + 1) * u.n + t + 1) * u.Q = (i + 1) * (u.n * u.Q) + (t + 1) * u.Q := by ring
    rw [this, Nat.add_sub_cancel_left]
  have e5 : j * u.n * u.Q + i * (u.n * u.Q) = (j + i) * u.n * u.Q := by ring
  rw [e1] at h3
  rw [e2] at hYs
  rw [e2, e3, e4, e5]
  exact h.pair_round hji hp h3 Y hY hYs

/-- **The square norm of the deviation over `k + 1` blocks.** -/
theorem Side.interval {φ : ℕ → Slots (B := B) Λ → ℝ} {g : ℕ → (Fin d → ℤ) → ℝ} {r₁ rs : ℝ}
    (hp : ∀ j < u.m, ProfileBlock E st x₀ φ (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g j) r₁ rs)
    {j k : ℕ} (hjk : j + k < u.m) :
    sqn (E.dev φ (j * u.n * u.Q) ((k + 1) * (u.n * u.Q))) ≤
      4 * ((∑ i ∈ Finset.range k, blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i)) /
        (u.δ * (u.n / 2))) + 4 * ∑ i ∈ Finset.range k, blockErr C E x₀ u (g (j + i)) r₁ (j + i) +
          2 * blockSq C E x₀ u (g (j + k)) r₁ rs (j + k) := by
  have hn : (0 : ℝ) < u.n / 2 := by have := h.n_pos; positivity
  have hεδ : 0 ≤ u.ε * u.δ := mul_nonneg h.ε_nonneg h.δ_pos.le
  have hsmall : u.ε * u.δ * (k * u.n) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hεδ) h.ε_small
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ u.m + 1)) (Nat.cast_nonneg _)
  refine E.sqn_dev_le φ (h.vanish (hp j (by omega)).supp) (hp j (by omega)).unit a b w u.Q u.n k
    (j * u.n * u.Q) h.δ_pos h.ε_nonneg hsmall h.covers.nonneg (fun l hl v hv => (h.energy l hl v hv).2)
    (fun i => (G (j + i + 1)).image fun r => r - j * u.n) ?_ hn ?_
    (fun i => blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i))
    (fun i => blockErr C E x₀ u (g (j + i)) r₁ (j + i)) ?_ ?_ ?_
  · intro i hi r hr
    obtain ⟨h1, h2, -, h4⟩ := (h.shifted j i (by omega)).1 r hr
    exact ⟨h1, h2, h4⟩
  · intro i hi
    exact (h.shifted j i (by omega)).2
  · intro i hi
    exact h.price_nonneg (hp (j + i) (by omega)) _
  · intro i hi r hr Y hY hYs
    exact h.pairs (by omega) (hp (j + i) (by omega)) hr Y hY hYs
  · have e1 : j * u.n * u.Q + k * (u.n * u.Q) = (j + k) * u.n * u.Q := by ring
    rw [e1]
    exact (h.norms hjk (hp _ hjk)).2

end Facts

end HeisenbergDyson
