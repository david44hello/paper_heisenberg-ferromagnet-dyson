-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Interval

@[expose] public section

/-!
# Splitting the scalar term over a tree of intervals

`F j n` is the forward deviation over the `n` layers after the cut `j`, `B j n` the backward one. The
pairing `D j n` of the forward deviation with the backward profile is additive up to the product
`⟨B, F⟩` of the two halves. So it is a sum over single blocks and over the splittings of a tree.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

/-! ### Additive functions of intervals with an interaction -/

section Abstract
variable {D : ℕ → ℕ → ℝ} {X : ℕ → ℕ → ℕ → ℝ}

/-- **Halving `K` times.** -/
theorem tree_two_pow (h : ∀ j m n, D j (m + n) = D j m + D (j + m) n + X j m n) (K : ℕ) :
    ∀ j : ℕ, D j (2 ^ K) = ∑ i ∈ Finset.range (2 ^ K), D (j + i) 1 +
      ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        X (j + 2 ^ q * (2 * i)) (2 ^ q) (2 ^ q) := by
  induction K with
  | zero => intro j; simp
  | succ K ih =>
    intro j
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    rw [hpow, h, ih, ih, Finset.sum_range_add, Finset.sum_range_succ]
    have hlast : ∑ i ∈ Finset.range (2 ^ (K + 1 - 1 - K)),
        X (j + 2 ^ K * (2 * i)) (2 ^ K) (2 ^ K) = X j (2 ^ K) (2 ^ K) := by simp
    have hlevel : ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K + 1 - 1 - q)),
        X (j + 2 ^ q * (2 * i)) (2 ^ q) (2 ^ q) =
        ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          X (j + 2 ^ q * (2 * i)) (2 ^ q) (2 ^ q) +
        ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          X (j + 2 ^ K + 2 ^ q * (2 * i)) (2 ^ q) (2 ^ q) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      have hqK := Finset.mem_range.mp hq
      have h1 : 2 ^ (K + 1 - 1 - q) = 2 ^ (K - 1 - q) + 2 ^ (K - 1 - q) := by
        rw [show K + 1 - 1 - q = (K - 1 - q) + 1 by omega, pow_succ, mul_two]
      have h2 : 2 ^ q * (2 * 2 ^ (K - 1 - q)) = 2 ^ K := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [h1, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have h3 : j + 2 ^ q * (2 * (2 ^ (K - 1 - q) + i)) = j + 2 ^ K + 2 ^ q * (2 * i) := by
        rw [← h2]; ring
      rw [h3]
    rw [hlast, hlevel]
    simp only [add_assoc]
    ring

/-- **Doubling from the left end**: the pieces `[2 ^ q, 2 ^ (q + 1)]`. -/
theorem chain_left (h : ∀ j m n, D j (m + n) = D j m + D (j + m) n + X j m n) (K₀ n : ℕ) :
    D 0 (2 ^ (K₀ + n)) = D 0 (2 ^ K₀) + ∑ i ∈ Finset.range n,
      (D (2 ^ (K₀ + i)) (2 ^ (K₀ + i)) + X 0 (2 ^ (K₀ + i)) (2 ^ (K₀ + i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 2 ^ (K₀ + (n + 1)) = 2 ^ (K₀ + n) + 2 ^ (K₀ + n) := by ring
    rw [hpow, h, ih, Finset.sum_range_succ, zero_add]
    ring

/-- **Doubling from the right end** `N`. -/
theorem chain_right (h : ∀ j m n, D j (m + n) = D j m + D (j + m) n + X j m n) (K₀ n : ℕ) {N : ℕ}
    (hN : 2 ^ (K₀ + n) ≤ N) :
    D (N - 2 ^ (K₀ + n)) (2 ^ (K₀ + n)) = D (N - 2 ^ K₀) (2 ^ K₀) + ∑ i ∈ Finset.range n,
      (D (N - 2 ^ (K₀ + i + 1)) (2 ^ (K₀ + i)) +
        X (N - 2 ^ (K₀ + i + 1)) (2 ^ (K₀ + i)) (2 ^ (K₀ + i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 2 ^ (K₀ + (n + 1)) = 2 ^ (K₀ + n) + 2 ^ (K₀ + n) := by ring
    have hpos : 0 < 2 ^ (K₀ + n) := by positivity
    have h1 : N - 2 ^ (K₀ + (n + 1)) + 2 ^ (K₀ + n) = N - 2 ^ (K₀ + n) := by omega
    have h2 := h (N - 2 ^ (K₀ + (n + 1))) (2 ^ (K₀ + n)) (2 ^ (K₀ + n))
    rw [← hpow, h1, ih (by omega)] at h2
    rw [h2, Finset.sum_range_succ]
    simp only [add_assoc]
    ring

end Abstract

/-! ### The scalar term of the walk -/

variable {V : Type} [Fintype V]

namespace Env

variable (E : Env V) (φ χ : ℕ → V → ℝ)

/-- The backward deviation: `χ` at the cut `j + n`, carried back by the true evolution, minus `χ` at
the cut `j`. -/
def bdev (j n : ℕ) : V → ℝ := E.back j n (E.cut (j + n) (χ (j + n))) - E.cut j (χ j)

/-- The forward deviation paired with the backward profile. -/
def scalar (j n : ℕ) : ℝ := ∑ x, E.dev φ j n x * E.cut (j + n) (χ (j + n)) x

/-- The backward deviation of an interval paired with the forward deviation of the interval before. -/
def cross (j m n : ℕ) : ℝ := ∑ x, E.dev φ j m x * E.bdev χ (j + m) n x

theorem scalar_add (j m n : ℕ) : E.scalar φ χ j (m + n) =
    E.scalar φ χ j m + E.scalar φ χ (j + m) n + E.cross φ χ j m n := by
  unfold scalar cross bdev
  rw [dev_add]
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← add_assoc]
  rw [pairing_transpose]
  unfold back
  ring

/-- The backward deviation is the forward deviation of the reversed picture. -/
theorem bdev_eq_rev {P j n : ℕ} (h : j + n ≤ P) :
    E.bdev χ j n = (E.rev P).dev (fun l => χ (P - l)) (P - (j + n)) n := by
  have hcut (l : ℕ) (hl : l ≤ P) (f : V → ℝ) : (E.rev P).cut (P - l) f = E.cut l f := by
    unfold cut
    change (fun x => if x ∈ E.H (P - (P - l)) ∩ E.I then f x else 0) = _
    rw [Nat.sub_sub_self hl]
  have h1 : P - (j + n) + n = P - j := by omega
  unfold bdev dev back
  rw [E.rev_T (by omega), h1, hcut (j + n) h, hcut j (by omega)]
  simp only
  rw [Nat.sub_sub_self h, Nat.sub_sub_self (by omega : j ≤ P),
    show j + n - n = j by omega]

/-- A cross term, by the square norms. -/
theorem cross_le_sqn (j m n : ℕ) {θ : ℝ} (hθ : 0 < θ) : |E.cross φ χ j m n| ≤
    (θ * sqn (E.dev φ j m) + θ⁻¹ * sqn (E.bdev χ (j + m) n)) / 2 := by
  unfold cross sqn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul]
  set u := |E.dev φ j m x|
  set v := |E.bdev χ (j + m) n x|
  have h1 : E.dev φ j m x ^ 2 = u ^ 2 := (sq_abs _).symm
  have h2 : E.bdev χ (j + m) n x ^ 2 = v ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  have h3 : 0 ≤ (θ * u - v) ^ 2 * θ⁻¹ := by positivity
  have h4 : (θ * u - v) ^ 2 * θ⁻¹ = θ * u ^ 2 - 2 * (u * v) + θ⁻¹ * v ^ 2 := by
    field_simp
    ring
  linarith

/-- A cross term, by the total mass of the one and the maximum of the other. -/
theorem cross_le_sup (j m n : ℕ) {s : ℝ} (hs : ∀ x, |E.bdev χ (j + m) n x| ≤ s) :
    |E.cross φ χ j m n| ≤ s * ∑ x, |E.dev φ j m x| := by
  unfold cross
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)

theorem cross_le_sup' (j m n : ℕ) {s : ℝ} (hs : ∀ x, |E.dev φ j m x| ≤ s) :
    |E.cross φ χ j m n| ≤ s * ∑ x, |E.bdev χ (j + m) n x| := by
  unfold cross
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)

/-- The total mass of the deviation over `k` blocks. -/
theorem dev_l1_blocks (c m k : ℕ) (M : ℕ → ℝ)
    (hM : ∀ i < k, ∑ x, |E.dev φ (c + i * m) m x| ≤ M i) :
    ∑ x, |E.dev φ c (k * m) x| ≤ ∑ i ∈ Finset.range k, M i := by
  rw [dev_blocks]
  simp only [Finset.sum_apply]
  calc _ ≤ ∑ x, ∑ i ∈ Finset.range k,
        |(E.T (c + (i + 1) * m) ((k - (i + 1)) * m) *ᵥ E.dev φ (c + i * m) m) x| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range k, ∑ x,
        |(E.T (c + (i + 1) * m) ((k - (i + 1)) * m) *ᵥ E.dev φ (c + i * m) m) x| := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
        (l1_mulVec (E.T_sub _ _) _).trans (hM i (Finset.mem_range.mp hi))

/-- The maximum of the deviation over `k` blocks. -/
theorem dev_sup_blocks (c m k : ℕ) (s : ℕ → ℝ) (hs0 : ∀ i < k, 0 ≤ s i)
    (hs : ∀ i < k, ∀ x, |E.dev φ (c + i * m) m x| ≤ s i) (x : V) :
    |E.dev φ c (k * m) x| ≤ ∑ i ∈ Finset.range k, s i := by
  rw [dev_blocks]
  simp only [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hik := Finset.mem_range.mp hi
  exact sup_mulVec (E.T_sub _ _) (hs0 i hik) (hs i hik) x

end Env

end HeisenbergDyson
