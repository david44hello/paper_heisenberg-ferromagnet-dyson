-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Side

@[expose] public section

/-!
# The deviation over one period against a test vector

For a vector `y` at the end of the period the pairing with the deviation is bounded by the root of
`⟨y, (1 - U) y⟩`, where `U` is the matrix of the period. The sources of a block are read in the good
rounds of the next block; those of the last block are read in the first block of the next period. The
sources of early times are read late in the period, when their mass has spread.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

section General
variable {V : Type} [Fintype V]

/-- The first two periods of `p` layers of the picture agree. -/
structure Env.Periodic (E : Env V) (p : ℕ) : Prop where
  T : ∀ i n, i + n ≤ p → E.T (p + i) n = E.T i n
  H : ∀ l ≤ p, E.H (p + l) = E.H l

/-- `⟨y, (1 - U) y⟩` for the matrix `U` of the first `p` layers. -/
def Env.loss (E : Env V) (p : ℕ) (y : V → ℝ) : ℝ := sqn y - ∑ x, y x * E.back 0 p y x

lemma Env.loss_bounds (E : Env V) (p : ℕ) (y : V → ℝ) :
    sqn y - sqn (E.back 0 p y) ≤ 2 * E.loss p y ∧
      sqn (fun x => y x - E.back 0 p y x) ≤ 2 * E.loss p y := by
  have h1 := E.sqn_back_le 0 p y
  have h2 : sqn (fun x => y x - E.back 0 p y x) =
      sqn y - 2 * ∑ x, y x * E.back 0 p y x + sqn (E.back 0 p y) := by
    unfold sqn
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 := sqn_nonneg (fun x => y x - E.back 0 p y x)
  unfold Env.loss
  constructor <;> linarith

lemma Env.loss_nonneg (E : Env V) (p : ℕ) (y : V → ℝ) : 0 ≤ E.loss p y := by
  have h1 := (E.loss_bounds p y).2
  have h2 := sqn_nonneg (fun x => y x - E.back 0 p y x)
  linarith

lemma pair_sq_le (f y : V → ℝ) : (∑ x, f x * y x) ^ 2 ≤ sqn f * sqn y :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end General

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B]
  {Λ : Finset (Fin d → ℤ)} {E : Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ}
  {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {u : Nums} {G : ℕ → Finset ℕ}

/-- The part of the loss that comes from the mesh. -/
def Nums.tin (u : Nums) (s : ℝ) : ℝ := u.ε * u.δ * ((u.m + 1 : ℕ) * u.n) * s

/-- The blocks `j, ..., j + k - 1` against a vector at the end of the block `j + k`. -/
lemma Side.dual (h : Side C E x₀ a b w u G) {φ : ℕ → Slots (B := B) Λ → ℝ}
    {g : ℕ → (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j k : ℕ} (hjk : j + k ≤ u.m) (hk : k ≤ u.m + 1)
    (hp : ∀ i < k, ProfileBlock E st x₀ φ ((j + i) * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g (j + i)) r₁ rs)
    (y : Slots (B := B) Λ → ℝ) (hy : ∀ x, |y x| ≤ 1)
    (hys : ∀ x, x ∉ E.H (j * u.n * u.Q + (k + 1) * (u.n * u.Q)) ∩ E.I → y x = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (E.T (j * u.n * u.Q + k * (u.n * u.Q)) (u.n * u.Q) *ᵥ
        E.dev φ (j * u.n * u.Q) (k * (u.n * u.Q))) x * y x| ≤
        e + ∑ i ∈ Finset.range k, blockErr C E x₀ u (g (j + i)) r₁ (j + i) ∧
      e ^ 2 ≤ (∑ i ∈ Finset.range k, blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i)) /
        (u.δ * (u.n / 2)) * (sqn y - sqn (E.back (j * u.n * u.Q + u.n * u.Q) (k * (u.n * u.Q)) y) +
          u.tin (sqn y)) := by
  have hn : (0 : ℝ) < u.n / 2 := by have := h.n_pos; positivity
  have hεδ : 0 ≤ u.ε * u.δ := mul_nonneg h.ε_nonneg h.δ_pos.le
  obtain ⟨e, he0, he1, he2⟩ := E.dual_blocks φ a b w u.Q u.n k (j * u.n * u.Q) h.δ_pos h.ε_nonneg
    h.covers.nonneg (fun l hl v hv => (h.energy l hl v hv).2) y hy hys
    (fun i => (G (j + i + 1)).image fun r => r - j * u.n)
    (fun i hi r hr => by
      obtain ⟨h1, h2, -, h4⟩ := (h.shifted j i (by omega)).1 r hr
      exact ⟨h1, h2, h4⟩) hn (fun i hi => (h.shifted j i (by omega)).2)
    (fun i => blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i))
    (fun i => blockErr C E x₀ u (g (j + i)) r₁ (j + i))
    (fun i hi => h.price_nonneg (hp i hi) _)
    (fun i hi r hr Y hY hYs => h.pairs (by omega) (hp i hi) hr Y hY hYs)
  refine ⟨e, he0, he1, he2.trans ?_⟩
  have hsum : 0 ≤ ∑ i ∈ Finset.range k, blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i) :=
    Finset.sum_nonneg fun i hi => h.price_nonneg (hp i (Finset.mem_range.mp hi)) _
  rw [div_div, mul_div_assoc', div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (mul_pos h.δ_pos hn).le
  apply mul_le_mul_of_nonneg_left _ hsum
  apply add_le_add le_rfl
  unfold Nums.tin
  apply mul_le_mul_of_nonneg_right _ (sqn_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hεδ
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Nat.cast_nonneg _)

/-- **The deviation of the blocks `j, ..., m - 1` against a vector at the end of the period.** -/
theorem Side.late (h : Side C E x₀ a b w u G) (hper : E.Periodic (u.m * u.n * u.Q))
    {φ : ℕ → Slots (B := B) Λ → ℝ} {g : ℕ → (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j k : ℕ}
    (hjk : j + k + 1 = u.m)
    (hp : ∀ i < k + 1, ProfileBlock E st x₀ φ ((j + i) * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g (j + i))
      r₁ rs)
    (y : Slots (B := B) Λ → ℝ) (hy : ∀ x, |y x| ≤ 1) (hys : ∀ x, x ∉ E.H 0 ∩ E.I → y x = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, E.dev φ (j * u.n * u.Q) ((k + 1) * (u.n * u.Q)) x * y x| ≤
        e + ∑ i ∈ Finset.range (k + 1), blockErr C E x₀ u (g (j + i)) r₁ (j + i) ∧
      e ^ 2 ≤ 3 * ((∑ i ∈ Finset.range (k + 1), blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i)) /
        (u.δ * (u.n / 2)) + blockSq C E x₀ u (g (j + k)) r₁ rs (j + k)) *
          (2 * E.loss (u.m * u.n * u.Q) y + u.tin (sqn y)) := by
  set mm := u.n * u.Q with hmm
  set p := u.m * u.n * u.Q with hpdef
  set c := j * u.n * u.Q with hc
  have hcp : c + (k + 1) * mm = p := by rw [hc, hmm, hpdef, ← hjk]; ring
  have hck : c + k * mm = (j + k) * u.n * u.Q := by rw [hc, hmm]; ring
  have hH0 : E.H p = E.H 0 := hper.H 0 (Nat.zero_le _)
  have hn : (0 : ℝ) < u.n / 2 := by have := h.n_pos; positivity
  have hδn : 0 < u.δ * (u.n / 2) := mul_pos h.δ_pos hn
  have hprice : ∀ i ∈ Finset.range (k + 1), 0 ≤ blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i) :=
    fun i hi => h.price_nonneg (hp i (Finset.mem_range.mp hi)) _
  have htin : 0 ≤ u.tin (sqn y) := mul_nonneg (mul_nonneg (mul_nonneg h.ε_nonneg h.δ_pos.le)
    (by positivity)) (sqn_nonneg _)
  obtain ⟨hl1, hl2⟩ := E.loss_bounds p y
  have hloss := E.loss_nonneg p y
  -- the blocks before the last one
  obtain ⟨e₁, he₁0, he₁1, he₁2⟩ := h.dual (j := j) (k := k) (by omega) (by omega)
    (fun i hi => hp i (by omega)) y hy (by rw [← hmm, ← hc, hcp, hH0]; exact hys)
  rw [← hmm, ← hc] at he₁1 he₁2
  -- the last block, read in the next period
  set v := E.dev φ (c + k * mm) mm with hv
  set y' := E.back (p + mm) ((u.m - 1) * mm) y with hy'
  have hpm : p = mm + (u.m - 1) * mm := by
    rw [hpdef, hmm]
    obtain ⟨q, hq⟩ : ∃ q, u.m = q + 1 := ⟨j + k, hjk.symm⟩
    rw [hq, Nat.add_sub_cancel]
    ring
  have hback : E.back 0 p y = E.back p mm y' := by
    have h1 : E.back p p y = E.back 0 p y := by
      unfold Env.back
      rw [show E.T p p = E.T 0 p from hper.T 0 p (by omega)]
    rw [← h1]
    conv_lhs => rw [show E.back p p y = E.back p (mm + (u.m - 1) * mm) y by rw [← hpm], E.back_add]
  have hy's : ∀ x, x ∉ E.H ((j + k) * u.n * u.Q + (1 + 1) * mm) ∩ E.I → y' x = 0 := by
    intro x hx
    apply E.back_support _ _ _ (x := x)
    · rwa [← hck, show c + k * mm + (1 + 1) * mm = p + mm by rw [← hcp]; ring] at hx
    · have h2 : p + mm + (u.m - 1) * mm = p + p := by omega
      rw [h2, hper.H _ le_rfl, hH0]
      exact hys
  obtain ⟨e₂, he₂0, he₂1, he₂2⟩ := h.dual (j := j + k) (k := 1) (by omega) (by omega)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hp k (by omega)) y' (E.back_abs _ _ hy) (by rw [← hmm]; exact hy's)
  simp only [← hmm, Finset.sum_range_one, one_mul, add_zero] at he₂1 he₂2
  rw [← hck] at he₂1 he₂2
  have hpk : c + k * mm + mm = p := by rw [← hcp]; ring
  rw [hpk] at he₂1 he₂2
  -- the last block against `y - U^T y`
  set e₃ := |∑ x, v x * (y x - E.back 0 p y x)| with he₃
  have he₃2 : e₃ ^ 2 ≤ blockSq C E x₀ u (g (j + k)) r₁ rs (j + k) * (2 * E.loss p y) := by
    rw [he₃, sq_abs]
    refine (pair_sq_le v _).trans ?_
    have h1 : sqn v ≤ blockSq C E x₀ u (g (j + k)) r₁ rs (j + k) := by
      rw [hv, hck]
      exact (h.norms (by omega) (hp k (by omega))).2
    exact mul_le_mul h1 hl2 (sqn_nonneg _) ((sqn_nonneg _).trans h1)
  have hsplit : ∑ x, E.dev φ c ((k + 1) * mm) x * y x =
      ∑ x, (E.T (c + k * mm) mm *ᵥ E.dev φ c (k * mm)) x * y x +
        (∑ x, v x * (y x - E.back 0 p y x) + ∑ x, (E.T p mm *ᵥ v) x * y' x) := by
    have h1 : (k + 1) * mm = k * mm + mm := by ring
    have h2 : ∑ x, (E.T p mm *ᵥ v) x * y' x = ∑ x, v x * E.back 0 p y x := by
      rw [pairing_transpose, hback]
      rfl
    rw [h1, E.dev_add, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.add_apply, ← hv]
    ring
  refine ⟨e₁ + e₃ + e₂, by positivity, ?_, ?_⟩
  · rw [hsplit, Finset.sum_range_succ]
    have h1 := abs_add_le (∑ x, (E.T (c + k * mm) mm *ᵥ E.dev φ c (k * mm)) x * y x)
      (∑ x, v x * (y x - E.back 0 p y x) + ∑ x, (E.T p mm *ᵥ v) x * y' x)
    have h2 := abs_add_le (∑ x, v x * (y x - E.back 0 p y x)) (∑ x, (E.T p mm *ᵥ v) x * y' x)
    have h3 : |∑ x, (E.T p mm *ᵥ v) x * y' x| ≤ e₂ + blockErr C E x₀ u (g (j + k)) r₁ (j + k) := he₂1
    linarith
  · have hF₁ : 0 ≤ (∑ i ∈ Finset.range k, blockPrice C E x₀ u (g (j + i)) r₁ rs (j + i)) /
        (u.δ * (u.n / 2)) := div_nonneg (Finset.sum_nonneg fun i hi => hprice i
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))) hδn.le
    have hF₂ : 0 ≤ blockPrice C E x₀ u (g (j + k)) r₁ rs (j + k) / (u.δ * (u.n / 2)) :=
      div_nonneg (hprice k (Finset.mem_range.mpr (by omega))) hδn.le
    have hSq : 0 ≤ blockSq C E x₀ u (g (j + k)) r₁ rs (j + k) := by
      have h1 := (h.norms (by omega : j + k < u.m) (hp k (by omega))).2
      exact (sqn_nonneg _).trans h1
    have hL₁ : sqn y - sqn (E.back (c + mm) (k * mm) y) + u.tin (sqn y) ≤
        2 * E.loss p y + u.tin (sqn y) := by
      have h1 : E.back 0 p y = E.back 0 (c + mm) (E.back (c + mm) (k * mm) y) := by
        have h2 : p = (c + mm) + k * mm := by rw [← hcp]; ring
        conv_lhs => rw [h2, E.back_add, zero_add]
      have h2 := E.sqn_back_le 0 (c + mm) (E.back (c + mm) (k * mm) y)
      rw [← h1] at h2
      linarith
    have hL₂ : sqn y' - sqn (E.back p mm y') + u.tin (sqn y') ≤
        2 * E.loss p y + u.tin (sqn y) := by
      have h1 : sqn y' ≤ sqn y := E.sqn_back_le _ _ _
      have h2 : u.tin (sqn y') ≤ u.tin (sqn y) := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (mul_nonneg h.ε_nonneg h.δ_pos.le) (by positivity))
      rw [← hback]
      linarith
    have hX : 0 ≤ 2 * E.loss p y + u.tin (sqn y) := by linarith
    have b1 := he₁2.trans (mul_le_mul_of_nonneg_left hL₁ hF₁)
    have b2 := he₂2.trans (mul_le_mul_of_nonneg_left hL₂ hF₂)
    have b3 : e₃ ^ 2 ≤ blockSq C E x₀ u (g (j + k)) r₁ rs (j + k) *
        (2 * E.loss p y + u.tin (sqn y)) :=
      he₃2.trans (mul_le_mul_of_nonneg_left (by linarith) hSq)
    rw [Finset.sum_range_succ, add_div]
    nlinarith [sq_nonneg (e₁ - e₂), sq_nonneg (e₂ - e₃), sq_nonneg (e₁ - e₃)]

end HeisenbergDyson
