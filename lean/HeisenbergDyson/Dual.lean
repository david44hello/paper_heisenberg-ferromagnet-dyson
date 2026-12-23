-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.EnvRev
public import HeisenbergDyson.BlockSources

@[expose] public section

/-!
# The dual estimate for many blocks

The sources of the `k` blocks after the cut `c` are paired with a test vector `y`, one block after
their end. Every block is read on the best of the good rounds of the next block. There the pairing
costs a Dirichlet form of the vector that the true evolution carries back from `y`, and the sum of
these forms over all rounds is at most the loss of the square norm of `y`.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

variable {V : Type} [Fintype V]

/-- The sum of squares. -/
def sqn (v : V → ℝ) : ℝ := ∑ x, v x ^ 2

lemma sqn_nonneg (v : V → ℝ) : 0 ≤ sqn v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqn_mulVec_le {A : Matrix V V ℝ} (hA : DoublySubstochastic A) (v : V → ℝ) :
    sqn (A *ᵥ v) ≤ sqn v := by
  calc sqn (A *ᵥ v) ≤ ∑ x, ∑ y, A x y * v y ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => Real.sqrt (A x y))
          (fun y => Real.sqrt (A x y) * v y)
        have h1 : ∀ y, Real.sqrt (A x y) * (Real.sqrt (A x y) * v y) = A x y * v y := fun y => by
          rw [← mul_assoc, Real.mul_self_sqrt (hA.nonneg x y)]
        have h2 : ∀ y, (Real.sqrt (A x y) * v y) ^ 2 = A x y * v y ^ 2 := fun y => by
          rw [mul_pow, Real.sq_sqrt (hA.nonneg x y)]
        simp only [h1, h2, Real.sq_sqrt (hA.nonneg x _)] at h
        refine h.trans (mul_le_of_le_one_left ?_ (hA.row x))
        exact Finset.sum_nonneg fun y _ => mul_nonneg (hA.nonneg x y) (sq_nonneg _)
    _ = ∑ y, (∑ x, A x y) * v y ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ ≤ sqn v := Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (sq_nonneg _) (hA.col y)

lemma pairing_transpose (A : Matrix V V ℝ) (f y : V → ℝ) :
    ∑ x, (A *ᵥ f) x * y x = ∑ x, f x * (Aᵀ *ᵥ y) x := by
  change (A *ᵥ f) ⬝ᵥ y = f ⬝ᵥ (Aᵀ *ᵥ y)
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **Averaging over good times.** Each of the numbers `P i` has one bound for every time in `G i`,
and `G i` has at least `g` times. -/
theorem averaged_sum {ι κ : Type} (J : Finset ι) (G : ι → Finset κ) (P F err : ι → ℝ)
    (f : ι → κ → ℝ) (hF : ∀ i ∈ J, 0 ≤ F i) (hf : ∀ i ∈ J, ∀ t ∈ G i, 0 ≤ f i t) {g S : ℝ}
    (hg : 0 < g) (hcard : ∀ i ∈ J, g ≤ (G i).card)
    (h : ∀ i ∈ J, ∀ t ∈ G i, ∃ e : ℝ, 0 ≤ e ∧ |P i| ≤ e + err i ∧ e ^ 2 ≤ F i * f i t)
    (hS : ∑ i ∈ J, ∑ t ∈ G i, f i t ≤ S) :
    ∃ e : ℝ, 0 ≤ e ∧ ∑ i ∈ J, |P i| ≤ e + ∑ i ∈ J, err i ∧ e ^ 2 ≤ (∑ i ∈ J, F i) * (S / g) := by
  have h1 : ∀ i ∈ J, ∃ e : ℝ, 0 ≤ e ∧ |P i| ≤ e + err i ∧
      e ^ 2 ≤ F i * ((∑ t ∈ G i, f i t) / g) := by
    intro i hi
    have hne : (G i).Nonempty := by
      rw [← Finset.card_pos]
      have := hcard i hi
      have : (0 : ℝ) < (G i).card := by linarith
      exact_mod_cast this
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (G i) (f i) hne
    obtain ⟨e, he0, he1, he2⟩ := h i hi t ht
    refine ⟨e, he0, he1, he2.trans (mul_le_mul_of_nonneg_left ?_ (hF i hi))⟩
    rw [le_div_iff₀ hg]
    calc f i t * g ≤ f i t * (G i).card := mul_le_mul_of_nonneg_left (hcard i hi) (hf i hi t ht)
      _ = ∑ _s ∈ G i, f i t := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hmin
  choose! e he0 he1 he2 using h1
  refine ⟨∑ i ∈ J, e i, Finset.sum_nonneg he0, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum he1
  · refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J (f := F)
      (g := fun i => (∑ t ∈ G i, f i t) / g) hF (fun i hi =>
        div_nonneg (Finset.sum_nonneg (hf i hi)) hg.le) he2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hF)
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hS hg.le

namespace Env

variable (E : Env V) (φ : ℕ → V → ℝ)

/-- The vector `y` at the cut `t + n`, carried back to the cut `t`. -/
def back (t n : ℕ) (y : V → ℝ) : V → ℝ := (E.T t n)ᵀ *ᵥ y

lemma back_add (t m n : ℕ) (y : V → ℝ) : E.back t (m + n) y = E.back t m (E.back (t + m) n y) := by
  unfold back
  rw [T_add, Matrix.transpose_mul, Matrix.mulVec_mulVec]

lemma back_abs (t n : ℕ) {y : V → ℝ} (hy : ∀ x, |y x| ≤ 1) (x : V) : |E.back t n y x| ≤ 1 :=
  sup_mulVec (E.T_sub t n).transpose zero_le_one hy x

lemma sqn_back_le (t n : ℕ) (y : V → ℝ) : sqn (E.back t n y) ≤ sqn y :=
  sqn_mulVec_le (E.T_sub t n).transpose y

lemma K_support_right {l : ℕ} {x y : V} (hy : y ∉ E.H l ∩ E.I) : E.K l x y = 0 := by
  have h (σ : Equiv.Perm V) : killedBetween (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) σ x y = 0 := by
    rw [killedBetween, if_neg]
    exact fun h => hy h.1
  unfold K residualBetween
  split_ifs
  · exact h _
  · exact h _
  · simp [Matrix.add_apply, h]

lemma back_support (t n : ℕ) {y : V → ℝ} (hy : ∀ x, x ∉ E.H (t + n) ∩ E.I → y x = 0) {x : V}
    (hx : x ∉ E.H t ∩ E.I) : E.back t n y x = 0 := by
  cases n with
  | zero =>
    unfold back
    rw [T_zero, Matrix.transpose_one, Matrix.one_mulVec]
    exact hy x hx
  | succ n =>
    rw [add_comm n 1, back_add]
    have h1 : E.T t 1 = E.K t := by
      rw [T_succ, T_zero, Matrix.mul_one, add_zero]
    unfold back
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [E.K_support_right hx, zero_mul]

/-- The deviation over `k` blocks of `m` layers is the sum of the deviations of the blocks, each
carried to the end. -/
theorem dev_blocks (c m k : ℕ) : E.dev φ c (k * m) = ∑ i ∈ Finset.range k,
    E.T (c + (i + 1) * m) ((k - (i + 1)) * m) *ᵥ E.dev φ (c + i * m) m := by
  induction k with
  | zero => rw [zero_mul, dev_zero, Finset.sum_range_zero]
  | succ k ih =>
    rw [add_mul, one_mul, dev_add, ih, Finset.sum_range_succ, Nat.sub_self, zero_mul, T_zero,
      Matrix.one_mulVec, Matrix.mulVec_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hik := Finset.mem_range.mp hi
    have h1 : (k + 1 - (i + 1)) * m = (k - (i + 1)) * m + m := by
      rw [show k + 1 - (i + 1) = (k - (i + 1)) + 1 by omega, add_mul, one_mul]
    have h2 : c + (i + 1) * m + (k - (i + 1)) * m = c + k * m := by
      rw [add_assoc, ← add_mul, show i + 1 + (k - (i + 1)) = k by omega]
    rw [Matrix.mulVec_mulVec, h1, T_add, h2]

/-- **The energy over all rounds.** `N` rounds of `Q` layers follow the cut `c`. In the rounds of `G`
the square norm drops by `δ` times a form. -/
theorem energy_total (c Q N : ℕ) (y : V → ℝ) (G : Finset ℕ) (hGN : ∀ r ∈ G, r < N) {δ ε : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (f : ℕ → ℝ)
    (hdrop : ∀ r ∈ G, sqn (E.back (c + r * Q) ((N - r) * Q) y) ≤
      sqn (E.back (c + (r + 1) * Q) ((N - (r + 1)) * Q) y) - δ * f r +
        ε * δ * sqn (E.back (c + (r + 1) * Q) ((N - (r + 1)) * Q) y)) :
    δ * ∑ r ∈ G, f r ≤ sqn y - sqn (E.back c (N * Q) y) + ε * δ * N * sqn y := by
  set u : ℕ → ℝ := fun r => sqn (E.back (c + r * Q) ((N - r) * Q) y) with hu
  have hstep : ∀ r < N, u r ≤ u (r + 1) := by
    intro r hr
    have h1 : (N - r) * Q = Q + (N - (r + 1)) * Q := by
      rw [show N - r = (N - (r + 1)) + 1 by omega, add_mul, one_mul, add_comm]
    have h2 : c + r * Q + Q = c + (r + 1) * Q := by ring
    simp only [hu]
    rw [h1, back_add, h2]
    exact E.sqn_back_le _ _ _
  have hterm : ∀ r ∈ Finset.range N, (if r ∈ G then δ * f r else 0) ≤
      u (r + 1) - u r + ε * δ * sqn y := by
    intro r hr
    have hrN := Finset.mem_range.mp hr
    have hle : u (r + 1) ≤ sqn y := E.sqn_back_le _ _ _
    have h0 : 0 ≤ ε * δ := mul_nonneg hε hδ
    split_ifs with h
    · have := hdrop r h
      have h3 := mul_le_mul_of_nonneg_left hle h0
      simp only [hu] at h3 ⊢
      linarith
    · have := hstep r hrN
      have h3 := mul_nonneg h0 (sqn_nonneg y)
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hG : ∑ r ∈ Finset.range N, (if r ∈ G then δ * f r else 0) = δ * ∑ r ∈ G, f r := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hGN r h, h⟩⟩
  rw [hG, Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hN : u N = sqn y := by
    simp only [hu]
    unfold back
    rw [Nat.sub_self, zero_mul, T_zero, Matrix.transpose_one, Matrix.one_mulVec]
  have h0 : u 0 = sqn (E.back c (N * Q) y) := by
    simp only [hu]
    rw [zero_mul, add_zero, Nat.sub_zero]
  rw [hN, h0] at hsum
  linarith

/-- **The dual estimate for `k` blocks** of `n` rounds. The rounds `r` in `G i` belong to the block
`i + 1`. -/
theorem dual_blocks (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q n k c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hw : ∀ i < Q, 0 ≤ w i)
    (henergy : ∀ j, E.Quiet a₀ b₀ w Q δ j → ∀ v : V → ℝ, (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
      sqn ((E.T j Q)ᵀ *ᵥ v) ≤ sqn v - δ * form a₀ b₀ w Q (E.H j) v + ε * δ * sqn v)
    (y : V → ℝ) (hy : ∀ x, |y x| ≤ 1)
    (hysupp : ∀ x, x ∉ E.H (c + (k + 1) * (n * Q)) ∩ E.I → y x = 0)
    (G : ℕ → Finset ℕ) (hG : ∀ i < k, ∀ r ∈ G i, (i + 1) * n ≤ r ∧ r < (i + 2) * n ∧
      E.Quiet a₀ b₀ w Q δ (c + r * Q))
    {g : ℝ} (hg : 0 < g) (hcard : ∀ i < k, g ≤ (G i).card) (F err : ℕ → ℝ) (hF : ∀ i < k, 0 ≤ F i)
    (hpair : ∀ i < k, ∀ r ∈ G i, ∀ Y : V → ℝ, (∀ x, |Y x| ≤ 1) →
      (∀ x, x ∉ E.H (c + (r + 1) * Q) ∩ E.I → Y x = 0) → ∃ e : ℝ, 0 ≤ e ∧
        |∑ x, (E.T (c + (i + 1) * (n * Q)) ((r + 1) * Q - (i + 1) * (n * Q)) *ᵥ
          E.dev φ (c + i * (n * Q)) (n * Q)) x * Y x| ≤ e + err i ∧
        e ^ 2 ≤ F i * form a₀ b₀ w Q (E.H (c + (r + 1) * Q)) Y) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (E.T (c + k * (n * Q)) (n * Q) *ᵥ E.dev φ c (k * (n * Q))) x * y x| ≤
        e + ∑ i ∈ Finset.range k, err i ∧
      e ^ 2 ≤ (∑ i ∈ Finset.range k, F i) * ((sqn y - sqn (E.back (c + n * Q) (k * (n * Q)) y) +
        ε * δ * (k * n) * sqn y) / δ / g) := by
  set m := n * Q with hm
  set N := (k + 1) * n with hN
  -- the vector carried back to the end of the round `r`
  set X : ℕ → V → ℝ := fun r => E.back (c + (r + 1) * Q) ((N - (r + 1)) * Q) y with hX
  have hNQ : N * Q = (k + 1) * m := by rw [hN, hm]; ring
  set P : ℕ → ℝ := fun i => ∑ x, (E.T (c + (i + 1) * m) ((k - i) * m) *ᵥ
    E.dev φ (c + i * m) m) x * y x with hP
  have hsplit : ∑ x, (E.T (c + k * m) m *ᵥ E.dev φ c (k * m)) x * y x =
      ∑ i ∈ Finset.range k, P i := by
    rw [dev_blocks, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hik := Finset.mem_range.mp hi
    simp only [hP]
    have h1 : (k - i) * m = (k - (i + 1)) * m + m := by
      rw [show k - i = (k - (i + 1)) + 1 by omega, add_mul, one_mul]
    have h2 : c + (i + 1) * m + (k - (i + 1)) * m = c + k * m := by
      rw [add_assoc, ← add_mul, show i + 1 + (k - (i + 1)) = k by omega]
    rw [Matrix.mulVec_mulVec, h1, T_add, h2]
  -- the good rounds lie in different blocks
  have hrange : ∀ i < k, ∀ r ∈ G i, (r + 1) * Q ≤ N * Q ∧ (i + 1) * m ≤ (r + 1) * Q := by
    intro i hi r hr
    obtain ⟨h1, h2, _⟩ := hG i hi r hr
    constructor
    · apply Nat.mul_le_mul_right
      have : (i + 2) * n ≤ (k + 1) * n := Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [hm, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint G := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro r hri hrj
    obtain ⟨h1, h2, _⟩ := hG i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) r hri
    obtain ⟨h3, h4, _⟩ := hG j (Finset.mem_range.mp (Finset.mem_coe.mp hj)) r hrj
    apply hij
    have h5 : i + 1 < j + 2 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4) (Nat.zero_le n)
    have h6 : j + 1 < i + 2 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2) (Nat.zero_le n)
    omega
  have hXabs (r : ℕ) (x : V) : |X r x| ≤ 1 := E.back_abs _ _ hy x
  have hXsupp : ∀ i < k, ∀ r ∈ G i, ∀ x, x ∉ E.H (c + (r + 1) * Q) ∩ E.I → X r x = 0 := by
    intro i hi r hr x hx
    apply E.back_support _ _ _ hx
    have h1 := (hrange i hi r hr).1
    have h2 : c + (r + 1) * Q + (N - (r + 1)) * Q = c + (k + 1) * m := by
      rw [← hNQ, Nat.sub_mul]
      omega
    rw [h2]
    exact hysupp
  have hformnn (H : Set V) (v : V → ℝ) : 0 ≤ form a₀ b₀ w Q H v := by
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact mul_nonneg (hw i (Finset.mem_range.mp hi)) (sq_nonneg _)
    · exact le_rfl
  set f : ℕ → ℝ := fun r => form a₀ b₀ w Q (E.H (c + (r + 1) * Q)) (X r) with hf
  -- the sum of the forms
  have htotal : δ * ∑ r ∈ (Finset.range k).biUnion (fun i => (G i).image fun r => r - n),
      f (r + n) ≤ sqn y - sqn (E.back (c + n * Q) ((k * n) * Q) y) + ε * δ * (k * n : ℕ) * sqn y := by
    apply E.energy_total (c + n * Q) Q (k * n) y _ _ hε hδ.le
    · intro r hr
      obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
      have hik := Finset.mem_range.mp hi
      obtain ⟨h1, h2, h3⟩ := hG i hik r' hr'
      have hn1 : n ≤ r' := le_trans (by nlinarith) h1
      have hNk : N = k * n + n := by rw [hN]; ring
      have e1 : c + n * Q + (r' - n) * Q = c + r' * Q := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right Q hn1
        omega
      have e2 : c + n * Q + (r' - n + 1) * Q = c + (r' + 1) * Q := by
        rw [show r' - n + 1 = (r' + 1) - n by omega, Nat.sub_mul]
        have : n * Q ≤ (r' + 1) * Q := Nat.mul_le_mul_right Q (by omega)
        omega
      have e3 : k * n - (r' - n) = N - r' := by omega
      have e4 : k * n - (r' - n + 1) = N - (r' + 1) := by omega
      have e5 : r' - n + n = r' := by omega
      rw [e1, e2, e3, e4, e5]
      have h4 := h3.holes le_rfl
      have h5 : c + r' * Q + Q = c + (r' + 1) * Q := by ring
      rw [h5] at h4
      have h6 := henergy _ h3 (X r') (by
        intro x hx
        exact hXsupp i hik r' hr' x (by rwa [h4]))
      have hr1 : r' + 1 ≤ N := by
        have : (i + 2) * n ≤ (k + 1) * n := Nat.mul_le_mul_right _ (by omega)
        omega
      have h7 : (E.T (c + r' * Q) Q)ᵀ *ᵥ X r' = E.back (c + r' * Q) ((N - r') * Q) y := by
        have h8 : (N - r') * Q = Q + (N - (r' + 1)) * Q := by
          rw [show N - r' = (N - (r' + 1)) + 1 by omega, add_mul, one_mul, add_comm]
        rw [h8, back_add, h5]
        rfl
      rw [h7, ← h4] at h6
      exact h6
    · intro r hr
      obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
      have hik := Finset.mem_range.mp hi
      obtain ⟨h1, h2, h3⟩ := hG i hik r' hr'
      have hn1 : n ≤ r' := le_trans (by nlinarith) h1
      have : (i + 2) * n ≤ (k + 1) * n := Nat.mul_le_mul_right _ (by omega)
      have h9 : (k + 1) * n = k * n + n := by ring
      omega
  have hre : ∑ r ∈ (Finset.range k).biUnion (fun i => (G i).image fun r => r - n), f (r + n) =
      ∑ i ∈ Finset.range k, ∑ r ∈ G i, f r := by
    have hn1 : ∀ i ∈ Finset.range k, ∀ r ∈ G i, n ≤ r := fun i hi r hr =>
      le_trans (by nlinarith) (hG i (Finset.mem_range.mp hi) r hr).1
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun r hr => by rw [Nat.sub_add_cancel (hn1 i hi r hr)]
      · intro r hr s hs hrs
        have h1 := hn1 i hi r hr
        have h2 := hn1 i hi s hs
        simp only at hrs
        omega
    · intro i hi j hj hij
      have h := hdisj hi hj hij
      rw [Function.onFun, Finset.disjoint_left] at h ⊢
      intro r hr hr'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨s', hs', hss⟩ := Finset.mem_image.mp hr'
      have h1 := hn1 i (Finset.mem_coe.mp hi) s hs
      have h2 := hn1 j (Finset.mem_coe.mp hj) s' hs'
      have : s' = s := by omega
      subst this
      exact h hs hs'
  rw [hre] at htotal
  -- the average over the good rounds
  obtain ⟨e, he0, he1, he2⟩ := averaged_sum (Finset.range k) G P F err (fun _ r => f r)
    (fun i hi => hF i (Finset.mem_range.mp hi)) (fun i _ r _ => hformnn _ _) hg
    (fun i hi => hcard i (Finset.mem_range.mp hi))
    (S := (sqn y - sqn (E.back (c + n * Q) ((k * n) * Q) y) + ε * δ * (k * n : ℕ) * sqn y) / δ) (by
      intro i hi r hr
      have hik := Finset.mem_range.mp hi
      obtain ⟨e, he0, he1, he2⟩ := hpair i hik r hr (X r) (hXabs r) (hXsupp i hik r hr)
      refine ⟨e, he0, ?_, he2⟩
      have hP2 : P i = ∑ x, (E.T (c + (i + 1) * m) ((r + 1) * Q - (i + 1) * m) *ᵥ
          E.dev φ (c + i * m) m) x * X r x := by
        have h1 := hrange i hik r hr
        simp only [hP, hX]
        unfold back
        rw [← pairing_transpose, Matrix.mulVec_mulVec]
        have h2 : (k - i) * m = ((r + 1) * Q - (i + 1) * m) + (N - (r + 1)) * Q := by
          have h3 : (k + 1) * m = (i + 1) * m + (k - i) * m := by
            rw [← add_mul, show i + 1 + (k - i) = k + 1 by omega]
          have h5 := h1.1
          have h6 := h1.2
          rw [hNQ] at h5
          rw [Nat.sub_mul N, hNQ]
          omega
        have h4 : c + (i + 1) * m + ((r + 1) * Q - (i + 1) * m) = c + (r + 1) * Q := by
          have := h1.2
          omega
        rw [h2, T_add, h4]
      rw [hP2]
      exact he1) (by
      rw [le_div_iff₀ hδ, mul_comm]
      exact htotal)
  refine ⟨e, he0, ?_, ?_⟩
  · rw [hsplit]
    exact (Finset.abs_sum_le_sum_abs _ _).trans he1
  · refine he2.trans (le_of_eq ?_)
    rw [show k * n * Q = k * (n * Q) by ring]
    push_cast
    rfl

end Env

end HeisenbergDyson
