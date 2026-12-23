-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Dir

@[expose] public section

/-!
# The scalar term of one period as a sum over single blocks and over pairs of intervals
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson

variable {V : Type} [Fintype V]

namespace Env
variable (E : Env V)

/-- The cut of the reversed picture of two periods. -/
lemma rev_cut_period {P : ℕ} (hE : E.Periodic P) {l : ℕ} (hl : l ≤ P) (f : V → ℝ) :
    (E.rev P).cut l f = (E.rev (2 * P)).cut l f := by
  have h : E.H (P - l) = E.H (2 * P - l) := by
    rw [show 2 * P - l = P + (P - l) by omega, hE.H _ (by omega)]
  unfold cut
  change (fun x => if x ∈ E.H (P - l) ∩ E.I then f x else 0) =
    fun x => if x ∈ E.H (2 * P - l) ∩ E.I then f x else 0
  rw [h]

/-- The reversed picture of one period and that of two periods agree on the first period. -/
lemma rev_dev_period {P : ℕ} (hE : E.Periodic P) {χ χ' : ℕ → V → ℝ} (hχ : ∀ l ≤ P, χ l = χ' l)
    {j n : ℕ} (h : j + n ≤ P) : (E.rev P).dev χ j n = (E.rev (2 * P)).dev χ' j n := by
  have hT : (E.rev P).T j n = (E.rev (2 * P)).T j n := by
    rw [E.rev_T h, E.rev_T (by omega), show 2 * P - j - n = P + (P - j - n) by omega,
      hE.T _ _ (by omega)]
  unfold dev
  rw [hT, E.rev_cut_period hE (by omega), E.rev_cut_period hE h, hχ j (by omega), hχ (j + n) h]

/-- **The scalar term.** `N` layers form a block, a period has `2 ^ K` blocks. The profile `Φ'` belongs
to the reversed picture. -/
theorem scalar_tree {N K : ℕ} (hE : E.Periodic (2 ^ K * N)) (Φ Φ' : ℕ → V → ℝ)
    (hΦ : ∀ l x, x ∉ E.I → Φ l x = 0) :
    ∑ x, E.dev Φ 0 (2 ^ K * N) x * Φ' 0 x =
      ∑ j ∈ Finset.range (2 ^ K), ∑ x, E.dev Φ (j * N) N x * Φ' ((2 ^ K - 1 - j) * N) x +
      ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        ∑ x, E.dev Φ (2 ^ q * (2 * i) * N) (2 ^ q * N) x *
          (E.rev (2 * (2 ^ K * N))).dev Φ' ((2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) * N) (2 ^ q * N) x := by
  set P := 2 ^ K * N with hP
  set χ : ℕ → V → ℝ := fun l => Φ' (P - l) with hχ
  have hsc : ∀ j n, E.scalar Φ χ j n = ∑ x, E.dev Φ j n x * χ (j + n) x := by
    intro j n
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cut
    split_ifs with hx
    · rfl
    · rw [E.dev_support Φ hΦ j n hx, zero_mul, zero_mul]
  have htree := tree_two_pow (D := fun j n => E.scalar Φ χ (j * N) (n * N))
    (X := fun j m n => E.cross Φ χ (j * N) (m * N) (n * N)) (fun j m n => by
      have := E.scalar_add Φ χ (j * N) (m * N) (n * N)
      rw [← add_mul, ← add_mul] at this
      exact this) K 0
  simp only [zero_add, zero_mul, one_mul] at htree
  have h0 : ∑ x, E.dev Φ 0 P x * Φ' 0 x = E.scalar Φ χ 0 P := by
    rw [hsc, zero_add]; simp only [hχ, Nat.sub_self]
  rw [h0, htree]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hsc]
    have h1 : P - (j * N + N) = (2 ^ K - 1 - j) * N := by
      rw [hP, Nat.sub_sub, Nat.sub_mul]; congr 1; ring
    simp only [hχ, h1]
  · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun i hi => ?_
    have hq' := Finset.mem_range.1 hq
    have hi' := Finset.mem_range.1 hi
    have hle : 2 ^ q * (2 * i) + 2 * 2 ^ q ≤ 2 ^ K := by
      have h1 : 2 ^ K = 2 ^ q * (2 * 2 ^ (K - 1 - q)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [h1]
      calc 2 ^ q * (2 * i) + 2 * 2 ^ q = 2 ^ q * (2 * (i + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi')
    have hle' : (2 ^ q * (2 * i) * N + 2 ^ q * N) + 2 ^ q * N ≤ P := by
      rw [hP]
      calc _ = (2 ^ q * (2 * i) + 2 * 2 ^ q) * N := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hle
    have h2 : P - (2 ^ q * (2 * i) * N + 2 ^ q * N + 2 ^ q * N) =
        (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) * N := by
      rw [hP, Nat.sub_sub, Nat.sub_mul]; congr 1; ring
    unfold cross
    rw [E.bdev_eq_rev χ hle', E.rev_dev_period hE (χ' := Φ') (fun l hl => by
      simp only [hχ, Nat.sub_sub_self hl]) (by omega), h2]

end Env

end HeisenbergDyson
