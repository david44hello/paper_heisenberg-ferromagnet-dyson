-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TwoScaleFlow
public import HeisenbergDyson.Pairing

@[expose] public section

/-!
# The energy of signed charges on a regular slice

Charges at free sites near the center of a regular slice are paired with a function at the price of
its Dirichlet form times the energy of the charges for the kernel `(1 + distance) ^ (2 - d)`, here
`d = k + 1 ≥ 3`. Two unit flows overlap at most like this kernel.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.RoutedFlow OAI.Heisenberg.Flow
  OAI.Heisenberg.LatticeRegular

namespace HeisenbergDyson.Charges
open HeisenbergDyson.Nash HeisenbergDyson.TwoScale

variable {k : ℕ}

private lemma nd_triangle (x y z : ZSite k) : nd x z ≤ nd x y + nd y z := by
  have h : (nd x z : ℝ) ≤ (nd x y : ℝ) + (nd y z : ℝ) := by
    rw [← dist_eq_nd, ← dist_eq_nd, ← dist_eq_nd]
    exact dist_triangle x y z
  rw [← Nat.cast_add] at h
  exact Nat.cast_le.mp h

private lemma nd_le_of_mem_ball {x y : ZSite k} {r : ℕ} (h : y ∈ Ball (r : ℤ) x) :
    nd x y ≤ r := by
  have hd : dist x y ≤ (r : ℝ) := (dist_le_iff_mem_ball (r := r) x y).mpr h
  rw [dist_eq_nd] at hd
  exact Nat.cast_le.mp hd

private lemma my_inv_le_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a * b⁻¹ ≤ b * b⁻¹ := mul_le_mul_of_nonneg_right hab (inv_nonneg.mpr hb.le)
  rw [mul_inv_cancel₀ hb.ne', ← mul_inv_cancel₀ ha.ne'] at h1
  exact le_of_mul_le_mul_left h1 ha

private lemma inv_pow_le_mul_inv_pow {a b c : ℝ} {m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ c * a) : (a ^ m)⁻¹ ≤ c ^ m * (b ^ m)⁻¹ := by
  have hpow : b ^ m ≤ c ^ m * a ^ m := by
    simpa only [mul_pow] using pow_le_pow_left₀ hb.le h m
  have ham : 0 < a ^ m := pow_pos ha m
  have hbm : 0 < b ^ m := pow_pos hb m
  have hab : 0 < a ^ m * b ^ m := mul_pos ham hbm
  apply le_of_mul_le_mul_right _ hab
  calc (a ^ m)⁻¹ * (a ^ m * b ^ m)
      = ((a ^ m)⁻¹ * a ^ m) * b ^ m := by ring
    _ = b ^ m := by rw [inv_mul_cancel₀ ham.ne', one_mul]
    _ ≤ c ^ m * a ^ m := hpow
    _ = c ^ m * a ^ m * ((b ^ m)⁻¹ * b ^ m) := by rw [inv_mul_cancel₀ hbm.ne', mul_one]
    _ = c ^ m * (b ^ m)⁻¹ * (a ^ m * b ^ m) := by ring

private lemma ker_le_one (k h : ℕ) : ker k h ≤ 1 := by
  unfold ker
  have h1 : (1 : ℝ) ≤ (1 + (h : ℝ)) ^ k := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) h] : (1 : ℝ) ≤ 1 + (h : ℝ)) k
  simpa using my_inv_le_inv (by norm_num : (0 : ℝ) < 1) h1

private lemma ker_anti (k : ℕ) {a b : ℕ} (hab : a ≤ b) : ker k b ≤ ker k a := by
  unfold ker
  have ha : (0 : ℝ) < 1 + (a : ℝ) := by positivity
  have hab' : 1 + (a : ℝ) ≤ 1 + (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  exact my_inv_le_inv (pow_pos ha k) (pow_le_pow_left₀ ha.le hab' k)

private lemma ker_sq_total (hk : 2 ≤ k) (y : ZSite k) (X : Finset (ZSite k)) :
    ∑ x ∈ X, ker k (nd x y) ^ 2 ≤ 3 * Ashell k := by
  have hsplit : ∑ x ∈ X, ker k (nd x y) ^ 2 =
      (∑ x ∈ X, if nd x y ≤ 1 then ker k (nd x y) ^ 2 else 0) +
      (∑ x ∈ X, if nd x y ≤ 1 then 0 else ker k (nd x y) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hnear : ∑ x ∈ X, (if nd x y ≤ 1 then ker k (nd x y) ^ 2 else 0) ≤ 2 * Ashell k := by
    calc ∑ x ∈ X, (if nd x y ≤ 1 then ker k (nd x y) ^ 2 else 0)
        ≤ ∑ x ∈ X, (if nd x y ≤ 1 then ker k (nd x y) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · have h0 := ker_nonneg k (nd x y)
            have h1 := ker_le_one k (nd x y)
            nlinarith
          · exact le_rfl
      _ ≤ 2 * Ashell k * ((1 : ℕ) : ℝ) := near_sum y X le_rfl
      _ = 2 * Ashell k := by simp
  have hfar : ∑ x ∈ X, (if nd x y ≤ 1 then 0 else ker k (nd x y) ^ 2) ≤ Ashell k := by
    calc ∑ x ∈ X, (if nd x y ≤ 1 then 0 else ker k (nd x y) ^ 2)
        ≤ Ashell k * (((1 : ℕ) : ℝ) ^ (k - 1))⁻¹ := far_sum hk y X le_rfl
      _ = Ashell k := by simp
  linarith

private lemma ker_overlap_half (hk : 2 ≤ k) (y y' : ZSite k) (X : Finset (ZSite k))
    (hb : 2 ≤ nd y y') :
    ∑ x ∈ X, (if nd x y ≤ nd y y' / 2 then ker k (nd x y) * ker k (nd x y') else 0) ≤
      2 ^ (k + 1) * Ashell k * ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹ := by
  set b := nd y y'
  set s := b / 2
  have hs : 1 ≤ s := by omega
  have hsub : b ≤ 2 * (b - s) := by omega
  have hker_bound : ker k (b - s) ≤ 2 ^ k * ((1 + (b : ℝ)) ^ k)⁻¹ := by
    unfold ker
    have h1 : 1 + (b : ℝ) ≤ 2 * (1 + ((b - s : ℕ) : ℝ)) := by
      have hcast : (b : ℝ) ≤ ((2 * (b - s) : ℕ) : ℝ) := Nat.cast_le.mpr hsub
      push_cast at hcast
      linarith
    exact inv_pow_le_mul_inv_pow (by positivity) (by positivity) h1
  have hsum : ∑ x ∈ X, (if nd x y ≤ s then ker k (nd x y) * ker k (nd x y') else 0) ≤
      (∑ x ∈ X, if nd x y ≤ s then ker k (nd x y) else 0) * ker k (b - s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hxy
    · have htri : b ≤ nd x y + nd x y' := by
        have h := nd_triangle y x y'
        rw [nd_comm y x] at h
        exact h
      have hxy' : b - s ≤ nd x y' := by omega
      exact mul_le_mul_of_nonneg_left (ker_anti k hxy') (ker_nonneg k _)
    · simp
  have hu : (0 : ℝ) < 1 + (b : ℝ) := by positivity
  have hs_le : (s : ℝ) * ((1 + (b : ℝ)) ^ k)⁻¹ ≤ ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hsb : (s : ℝ) ≤ 1 + (b : ℝ) := by
      have hcast : (s : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hstep : (1 + (b : ℝ)) * ((1 + (b : ℝ)) ^ k)⁻¹ = ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
      have hpow_pos : 0 < (1 + (b : ℝ)) ^ (k - 1) := pow_pos hu (k - 1)
      have hpowk_pos : 0 < (1 + (b : ℝ)) ^ k := pow_pos hu k
      apply mul_right_cancel₀ hpowk_pos.ne'
      calc (1 + (b : ℝ)) * ((1 + (b : ℝ)) ^ k)⁻¹ * (1 + (b : ℝ)) ^ k
          = (1 + (b : ℝ)) * (((1 + (b : ℝ)) ^ k)⁻¹ * (1 + (b : ℝ)) ^ k) := by ring
        _ = 1 + (b : ℝ) := by rw [inv_mul_cancel₀ hpowk_pos.ne', mul_one]
        _ = ((1 + (b : ℝ)) ^ (k - 1))⁻¹ * (1 + (b : ℝ)) ^ (k - 1) * (1 + (b : ℝ)) := by
            rw [inv_mul_cancel₀ hpow_pos.ne', one_mul]
        _ = ((1 + (b : ℝ)) ^ (k - 1))⁻¹ * ((1 + (b : ℝ)) ^ (k - 1) * (1 + (b : ℝ))) := by ring
        _ = ((1 + (b : ℝ)) ^ (k - 1))⁻¹ * (1 + (b : ℝ)) ^ k := by rw [← pow_succ, ← hk1]
    calc (s : ℝ) * ((1 + (b : ℝ)) ^ k)⁻¹
        ≤ (1 + (b : ℝ)) * ((1 + (b : ℝ)) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hsb (by positivity)
      _ = ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := hstep
  calc ∑ x ∈ X, (if nd x y ≤ s then ker k (nd x y) * ker k (nd x y') else 0)
      ≤ (∑ x ∈ X, if nd x y ≤ s then ker k (nd x y) else 0) * ker k (b - s) := hsum
    _ ≤ (2 * Ashell k * (s : ℝ)) * (2 ^ k * ((1 + (b : ℝ)) ^ k)⁻¹) :=
        mul_le_mul (near_sum y X hs) hker_bound (ker_nonneg k _)
          (mul_nonneg (mul_nonneg (by norm_num) (Ashell_pos k).le) (by positivity))
    _ = 2 ^ (k + 1) * Ashell k * ((s : ℝ) * ((1 + (b : ℝ)) ^ k)⁻¹) := by
        rw [pow_succ]; ring
    _ ≤ 2 ^ (k + 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hs_le (mul_nonneg (by positivity) (Ashell_pos k).le)

/-- The overlap of the kernels `(1 + distance) ^ (1 - d)` at two sites. -/
theorem kernel_overlap (hk : 2 ≤ k) :
    ∃ C ≥ 0, ∀ (y y' : ZSite k) (X : Finset (ZSite k)),
      ∑ x ∈ X, ker k (nd x y) * ker k (nd x y') ≤ C * ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹ := by
  refine ⟨(3 * 2 ^ (k - 1) + 2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k,
    mul_nonneg (by positivity) (Ashell_pos k).le, ?_⟩
  intro y y' X
  set b := nd y y'
  have hA : 0 ≤ Ashell k := (Ashell_pos k).le
  by_cases hb : b ≤ 1
  · have hsum : ∑ x ∈ X, ker k (nd x y) * ker k (nd x y') ≤ 3 * Ashell k := by
      have hpt : ∑ x ∈ X, ker k (nd x y) * ker k (nd x y') ≤
          ((∑ x ∈ X, ker k (nd x y) ^ 2) + (∑ x ∈ X, ker k (nd x y') ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith [sq_nonneg (ker k (nd x y) - ker k (nd x y'))]
      linarith [ker_sq_total hk y X, ker_sq_total hk y' X]
    have hinv : (1 : ℝ) ≤ 2 ^ (k - 1) * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
      have h1b : 1 + (b : ℝ) ≤ 2 * 1 := by
        have hcast : (b : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr hb
        push_cast at hcast
        linarith
      simpa using inv_pow_le_mul_inv_pow (m := k - 1) (by norm_num : (0 : ℝ) < 1)
        (by positivity : (0 : ℝ) < 1 + (b : ℝ)) h1b
    have hstep : 3 * Ashell k ≤
        3 * 2 ^ (k - 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
      calc 3 * Ashell k = 3 * Ashell k * 1 := by ring
        _ ≤ 3 * Ashell k * (2 ^ (k - 1) * ((1 + (b : ℝ)) ^ (k - 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (by linarith)
        _ = 3 * 2 ^ (k - 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by ring
    have hC : 3 * 2 ^ (k - 1) * Ashell k ≤
        (3 * 2 ^ (k - 1) + 2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k := by
      have : (0 : ℝ) ≤ (2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k := by positivity
      linarith
    exact le_trans hsum (le_trans hstep (mul_le_mul_of_nonneg_right hC (by positivity)))
  · have hb2 : 2 ≤ b := by omega
    set s := b / 2
    have hs : 1 ≤ s := by omega
    have hsplit : ∑ x ∈ X, ker k (nd x y) * ker k (nd x y') ≤
        (∑ x ∈ X, if nd x y ≤ s then ker k (nd x y) * ker k (nd x y') else 0) +
        (∑ x ∈ X, if nd x y' ≤ s then ker k (nd x y) * ker k (nd x y') else 0) +
        ((∑ x ∈ X, if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) +
         (∑ x ∈ X, if nd x y' ≤ s then 0 else ker k (nd x y') ^ 2)) / 2 := by
      have hrhs :
          ∑ x ∈ X, ((if nd x y ≤ s then ker k (nd x y) * ker k (nd x y') else 0) +
            (if nd x y' ≤ s then ker k (nd x y) * ker k (nd x y') else 0) +
            ((if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) +
             (if nd x y' ≤ s then 0 else ker k (nd x y') ^ 2)) / 2) =
          (∑ x ∈ X, if nd x y ≤ s then ker k (nd x y) * ker k (nd x y') else 0) +
          (∑ x ∈ X, if nd x y' ≤ s then ker k (nd x y) * ker k (nd x y') else 0) +
          ((∑ x ∈ X, if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) +
           (∑ x ∈ X, if nd x y' ≤ s then 0 else ker k (nd x y') ^ 2)) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
          Finset.sum_add_distrib]
      rw [← hrhs]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ ker k (nd x y) * ker k (nd x y') :=
        mul_nonneg (ker_nonneg k _) (ker_nonneg k _)
      by_cases h1 : nd x y ≤ s <;> by_cases h2 : nd x y' ≤ s
      · simp only [if_pos h1, if_pos h2]; linarith
      · simp only [if_pos h1, if_neg h2]
        have : 0 ≤ ker k (nd x y') ^ 2 := sq_nonneg _
        linarith
      · simp only [if_neg h1, if_pos h2]
        have : 0 ≤ ker k (nd x y) ^ 2 := sq_nonneg _
        linarith
      · simp only [if_neg h1, if_neg h2]
        nlinarith [sq_nonneg (ker k (nd x y) - ker k (nd x y'))]
    have h1 := ker_overlap_half hk y y' X hb2
    have h2 : ∑ x ∈ X, (if nd x y' ≤ s then ker k (nd x y) * ker k (nd x y') else 0) ≤
        2 ^ (k + 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
      have h := ker_overlap_half hk y' y X (by rw [nd_comm]; exact hb2)
      rw [nd_comm y' y] at h
      calc ∑ x ∈ X, (if nd x y' ≤ s then ker k (nd x y) * ker k (nd x y') else 0)
          = ∑ x ∈ X, (if nd x y' ≤ s then ker k (nd x y') * ker k (nd x y) else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        _ ≤ 2 ^ (k + 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := h
    have h3 : ((∑ x ∈ X, if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) +
        (∑ x ∈ X, if nd x y' ≤ s then 0 else ker k (nd x y') ^ 2)) / 2 ≤
        4 ^ (k - 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
      have hfar1 := far_sum hk y X hs
      have hfar2 := far_sum hk y' X hs
      have havg : ((∑ x ∈ X, if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) +
          (∑ x ∈ X, if nd x y' ≤ s then 0 else ker k (nd x y') ^ 2)) / 2 ≤
          Ashell k * ((s : ℝ) ^ (k - 1))⁻¹ := by linarith
      have h4s : 1 + (b : ℝ) ≤ 4 * (s : ℝ) := by
        have hcast1 : (b : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hcast2 : ((1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
        push_cast at hcast1 hcast2
        linarith
      have hinv := inv_pow_le_mul_inv_pow (m := k - 1) (Nat.cast_pos.mpr (by omega : 0 < s))
        (by positivity : (0 : ℝ) < 1 + (b : ℝ)) h4s
      calc ((∑ x ∈ X, if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) +
            (∑ x ∈ X, if nd x y' ≤ s then 0 else ker k (nd x y') ^ 2)) / 2
          ≤ Ashell k * ((s : ℝ) ^ (k - 1))⁻¹ := havg
        _ ≤ Ashell k * (4 ^ (k - 1) * ((1 + (b : ℝ)) ^ (k - 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hinv hA
        _ = 4 ^ (k - 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by ring
    have hcomb : 2 ^ (k + 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ +
        2 ^ (k + 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ +
        4 ^ (k - 1) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ =
        (2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ := by
      rw [show (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring]
      ring
    have hC : (2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k ≤
        (3 * 2 ^ (k - 1) + 2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k := by
      have : (0 : ℝ) ≤ 3 * 2 ^ (k - 1) * Ashell k := by positivity
      linarith
    have hfinal : (2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k * ((1 + (b : ℝ)) ^ (k - 1))⁻¹ ≤
        (3 * 2 ^ (k - 1) + 2 ^ (k + 2) + 4 ^ (k - 1)) * Ashell k *
          ((1 + (b : ℝ)) ^ (k - 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    linarith

private lemma finset_cauchy_schwarz {α : Type*} (S : Finset α) (u v : α → ℝ) :
    (∑ e ∈ S, u e * v e) ^ 2 ≤ (∑ e ∈ S, u e ^ 2) * (∑ e ∈ S, v e ^ 2) := by
  have h : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (u a * v b - u b * v a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEq : ∑ a ∈ S, ∑ b ∈ S, (u a * v b - u b * v a) ^ 2 =
      2 * ((∑ a ∈ S, u a ^ 2) * (∑ b ∈ S, v b ^ 2) - (∑ a ∈ S, u a * v a) ^ 2) := by
    have h1 : ∀ a ∈ S, ∑ b ∈ S, (u a * v b - u b * v a) ^ 2 =
        u a ^ 2 * ∑ b ∈ S, v b ^ 2 + v a ^ 2 * ∑ b ∈ S, u b ^ 2 -
        2 * (u a * v a) * ∑ b ∈ S, u b * v b := by
      intro a _
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ b ∈ S, (u a * v b) ^ 2 = u a ^ 2 * ∑ b ∈ S, v b ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have s2 : ∑ b ∈ S, (u b * v a) ^ 2 = v a ^ 2 * ∑ b ∈ S, u b ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have s3 : ∑ b ∈ S, 2 * (u a * v b) * (u b * v a) =
          2 * (u a * v a) * ∑ b ∈ S, u b * v b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [s1, s2, s3]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private def weakExp (k : ℕ) : ℝ := (k : ℝ) - 1 - 1 / 50

private lemma weakExp_pos (hk : 2 ≤ k) : 0 < weakExp k := by
  unfold weakExp
  have hk2 : ((2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  push_cast at hk2
  linarith

private lemma ker_le_weak (k h : ℕ) : ker k h ≤ HeisenbergDyson.Pairing.weak k h := by
  unfold ker HeisenbergDyson.Pairing.weak
  have hu : (1 : ℝ) ≤ 1 + (h : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hu0 : (0 : ℝ) < 1 + (h : ℝ) := by linarith
  have hker : ((1 + (h : ℝ)) ^ k)⁻¹ = (1 + (h : ℝ)) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hu0.le, Real.rpow_natCast]
  rw [hker]
  exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

private lemma shell_mul_weak_sq (k h : ℕ) :
    2 * (k + 1) * (2 * h + 1) ^ k * HeisenbergDyson.Pairing.weak k h ^ 2 ≤
      Ashell k * (1 + (h : ℝ)) ^ (-(weakExp k + 1)) := by
  have hu : (0 : ℝ) < 1 + (h : ℝ) := by positivity
  have h2h : 2 * (h : ℝ) + 1 ≤ 2 * (1 + (h : ℝ)) := by linarith
  have hpow : (2 * (h : ℝ) + 1) ^ k ≤ 2 ^ k * (1 + (h : ℝ)) ^ k := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (h : ℝ) + 1) h2h k
  have h1 : 2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k ≤
      Ashell k * (1 + (h : ℝ)) ^ k := by
    unfold Ashell
    calc 2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k
        ≤ 2 * ((k : ℝ) + 1) * (2 ^ k * (1 + (h : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * ((k : ℝ) + 1) * 2 ^ k * (1 + (h : ℝ)) ^ k := by ring
  have h2 : (1 + (h : ℝ)) ^ k * HeisenbergDyson.Pairing.weak k h ^ 2 =
      (1 + (h : ℝ)) ^ (-(weakExp k + 1)) := by
    unfold HeisenbergDyson.Pairing.weak weakExp
    rw [sq, ← Real.rpow_natCast (1 + (h : ℝ)) k, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1
    ring
  calc 2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * HeisenbergDyson.Pairing.weak k h ^ 2
      ≤ (Ashell k * (1 + (h : ℝ)) ^ k) * HeisenbergDyson.Pairing.weak k h ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = Ashell k * ((1 + (h : ℝ)) ^ k * HeisenbergDyson.Pairing.weak k h ^ 2) := by ring
    _ = Ashell k * (1 + (h : ℝ)) ^ (-(weakExp k + 1)) := by rw [h2]

private lemma rpow_step_le {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    (x + 1) ^ (-(q + 1)) ≤ (x ^ (-q) - (x + 1) ^ (-q)) / q := by
  have hx1 : 0 < x + 1 := by linarith
  have hdiv_pos : 0 < x / (x + 1) := div_pos hx hx1
  have hlog : Real.log (x / (x + 1)) ≤ -(1 / (x + 1)) := by
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    have h2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by
      have : (x / (x + 1) - 1) * (x + 1) = -(1 / (x + 1)) * (x + 1) := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hx1.ne', neg_mul, div_mul_cancel₀ _ hx1.ne']
        ring
      exact mul_right_cancel₀ hx1.ne' this
    linarith
  have hexp_arg : q / (x + 1) ≤ Real.log (x / (x + 1)) * (-q) := by
    have h1 : 1 / (x + 1) ≤ -Real.log (x / (x + 1)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    rw [mul_one_div] at h2
    linarith
  have hratio : q / (x + 1) + 1 ≤ x ^ (-q) / (x + 1) ^ (-q) := by
    calc q / (x + 1) + 1
        ≤ Real.exp (q / (x + 1)) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log (x / (x + 1)) * (-q)) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (Real.log x * (-q) - Real.log (x + 1) * (-q)) := by
          rw [Real.log_div hx.ne' hx1.ne']; congr 1; ring
      _ = Real.exp (Real.log x * (-q)) / Real.exp (Real.log (x + 1) * (-q)) := Real.exp_sub _ _
      _ = x ^ (-q) / (x + 1) ^ (-q) := by
          rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx1]
  have hpow_pos : 0 < (x + 1) ^ (-q) := Real.rpow_pos_of_pos hx1 _
  have hmul : (q / (x + 1) + 1) * (x + 1) ^ (-q) ≤ x ^ (-q) := by
    have h1 := mul_le_mul_of_nonneg_right hratio hpow_pos.le
    rwa [div_mul_cancel₀ _ hpow_pos.ne'] at h1
  have hpow_step : (x + 1) ^ (-(q + 1)) = (x + 1) ^ (-q) / (x + 1) := by
    rw [Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hx1]
    have h1 : Real.log (x + 1) * -(q + 1) = Real.log (x + 1) * (-q) - Real.log (x + 1) := by ring
    rw [h1, Real.exp_sub, Real.exp_log hx1]
  have hq_mul : q * (x + 1) ^ (-(q + 1)) ≤ x ^ (-q) - (x + 1) ^ (-q) := by
    rw [hpow_step]
    have heq : (q / (x + 1) + 1) * (x + 1) ^ (-q) =
        q * ((x + 1) ^ (-q) / (x + 1)) + (x + 1) ^ (-q) := by ring
    linarith
  rw [le_div_iff₀ hq]
  linarith

private lemma telescoping_rpow {q : ℝ} (hq : 0 < q) (m n : ℕ) :
    ∑ h ∈ Finset.Ico (m + 1) (m + 1 + n), (1 + (h : ℝ)) ^ (-(q + 1)) ≤
      (((m + 1 : ℕ) : ℝ) ^ (-q) - ((m + 1 + n : ℕ) : ℝ) ^ (-q)) / q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : m + 1 ≤ m + 1 + n := by omega
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega, Finset.sum_Ico_succ_top hle]
    have hpos : (0 : ℝ) < ((m + 1 + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := rpow_step_le hq hpos
    have h1 : 1 + ((m + 1 + n : ℕ) : ℝ) = ((m + 1 + n : ℕ) : ℝ) + 1 := by ring
    have h2 : (((m + 1 + n) + 1 : ℕ) : ℝ) = ((m + 1 + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, h2]
    have hadd : (((m + 1 : ℕ) : ℝ) ^ (-q) - ((m + 1 + n : ℕ) : ℝ) ^ (-q)) / q +
        (((m + 1 + n : ℕ) : ℝ) ^ (-q) - (((m + 1 + n : ℕ) : ℝ) + 1) ^ (-q)) / q =
        (((m + 1 : ℕ) : ℝ) ^ (-q) - (((m + 1 + n : ℕ) : ℝ) + 1) ^ (-q)) / q := by
      rw [← add_div]; congr 1; ring
    linarith

private lemma rpow_neg_le_mul_rpow_neg {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : 0 ≤ q) (h : b ≤ c * a) : a ^ (-q) ≤ c ^ q * b ^ (-q) := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log b ≤ Real.log (c * a) := Real.log_le_log hb h
  rw [Real.log_mul hc.ne' ha.ne'] at hlog
  nlinarith

private lemma weak_far_sum (hk : 2 ≤ k) (u : ZSite k) (X : Finset (ZSite k)) (R : ℕ)
    (hR : 1 ≤ R) :
    ∑ x ∈ X, (if nd x u ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd x u) ^ 2) ≤
      (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k) * (R : ℝ) ^ (-weakExp k) := by
  have hα : 0 < weakExp k := weakExp_pos hk
  set m := R / 2
  set N := X.sup (fun x => nd x u)
  have hfilt : ∑ x ∈ X, (if nd x u ≤ m then 0 else HeisenbergDyson.Pairing.weak k (nd x u) ^ 2) =
      ∑ x ∈ X.filter (fun x => nd x u ∈ Finset.Ico (m + 1) (m + 1 + N)),
        HeisenbergDyson.Pairing.weak k (nd x u) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : nd x u ≤ N := Finset.le_sup (f := fun x => nd x u) hx
    by_cases h : nd x u ≤ m
    · have hnot : nd x u ∉ Finset.Ico (m + 1) (m + 1 + N) := by
        simp only [Finset.mem_Ico]; omega
      rw [if_pos h, if_neg hnot]
    · have hmem : nd x u ∈ Finset.Ico (m + 1) (m + 1 + N) := by
        simp only [Finset.mem_Ico]; omega
      rw [if_neg h, if_pos hmem]
  have hRm : (R : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
    have hcast : (R : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hcast ⊢
    linarith
  have hm_rpow : ((m + 1 : ℕ) : ℝ) ^ (-weakExp k) ≤ (2 : ℝ) ^ weakExp k * (R : ℝ) ^ (-weakExp k) :=
    rpow_neg_le_mul_rpow_neg (Nat.cast_pos.mpr (by omega : 0 < m + 1))
      (Nat.cast_pos.mpr (by omega : 0 < R)) (by norm_num) hα.le hRm
  have htail_nn : 0 ≤ ((m + 1 + N : ℕ) : ℝ) ^ (-weakExp k) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ∑ x ∈ X, (if nd x u ≤ m then 0 else HeisenbergDyson.Pairing.weak k (nd x u) ^ 2)
      = ∑ x ∈ X.filter (fun x => nd x u ∈ Finset.Ico (m + 1) (m + 1 + N)),
          HeisenbergDyson.Pairing.weak k (nd x u) ^ 2 := hfilt
    _ ≤ ∑ h ∈ Finset.Ico (m + 1) (m + 1 + N),
          2 * (k + 1) * (2 * h + 1) ^ k * HeisenbergDyson.Pairing.weak k h ^ 2 :=
        sum_by_distance u X (fun h => HeisenbergDyson.Pairing.weak k h ^ 2) (fun _ => sq_nonneg _) _
    _ ≤ ∑ h ∈ Finset.Ico (m + 1) (m + 1 + N),
          Ashell k * (1 + (h : ℝ)) ^ (-(weakExp k + 1)) :=
        Finset.sum_le_sum fun h _ => shell_mul_weak_sq k h
    _ = Ashell k * ∑ h ∈ Finset.Ico (m + 1) (m + 1 + N),
          (1 + (h : ℝ)) ^ (-(weakExp k + 1)) := by rw [← Finset.mul_sum]
    _ ≤ Ashell k * ((((m + 1 : ℕ) : ℝ) ^ (-weakExp k) -
          ((m + 1 + N : ℕ) : ℝ) ^ (-weakExp k)) / weakExp k) :=
        mul_le_mul_of_nonneg_left (telescoping_rpow hα m N) (Ashell_pos k).le
    _ ≤ Ashell k * (((m + 1 : ℕ) : ℝ) ^ (-weakExp k) / weakExp k) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hα.le) (Ashell_pos k).le
    _ ≤ Ashell k * ((2 : ℝ) ^ weakExp k * (R : ℝ) ^ (-weakExp k) / weakExp k) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_rpow hα.le) (Ashell_pos k).le
    _ = (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k) * (R : ℝ) ^ (-weakExp k) := by ring

private lemma rpow_neg_le_of_s_R (hk : 2 ≤ k) {R s d : ℕ} (hR : 1 ≤ R)
    (hd : d ≤ 2 * s) (hsR : (s : ℝ) ^ (k - 1) ≤ (R : ℝ) ^ (weakExp k)) :
    (R : ℝ) ^ (-weakExp k) ≤ 3 ^ (k - 1) * ((1 + (d : ℝ)) ^ (k - 1))⁻¹ := by
  have hα : 0 < weakExp k := weakExp_pos hk
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hs : s = 0
  · subst hs
    have hd0 : d = 0 := by omega
    subst hd0
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
      have hcast : ((1 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
      push_cast at hcast
      exact hcast
    have hRle : (R : ℝ) ^ (-weakExp k) ≤ 1 := by
      rw [Real.rpow_def_of_pos hRpos]
      have hlog : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
      have hexp : Real.log (R : ℝ) * (-weakExp k) ≤ 0 := by nlinarith
      calc Real.exp (Real.log (R : ℝ) * (-weakExp k))
          ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp
        _ = 1 := Real.exp_zero
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := by
      have : (1 : ℝ) ^ (k - 1) ≤ (3 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (k - 1)
      simpa using this
    simpa using le_trans hRle h3
  · have hs1 : 1 ≤ s := by omega
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1d : 1 + (d : ℝ) ≤ 3 * (s : ℝ) := by
      have hcast1 : (d : ℝ) ≤ ((2 * s : ℕ) : ℝ) := Nat.cast_le.mpr hd
      have hcast2 : ((1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs1
      push_cast at hcast1 hcast2
      linarith
    have hinv1 : ((R : ℝ) ^ (weakExp k))⁻¹ ≤ ((s : ℝ) ^ (k - 1))⁻¹ :=
      my_inv_le_inv (pow_pos hspos (k - 1)) hsR
    have hinv2 : ((s : ℝ) ^ (k - 1))⁻¹ ≤ 3 ^ (k - 1) * ((1 + (d : ℝ)) ^ (k - 1))⁻¹ :=
      inv_pow_le_mul_inv_pow hspos (by positivity) h1d
    rw [Real.rpow_neg hRpos.le]
    exact le_trans hinv1 hinv2

/-- **The energy of the charges `q i` at the free sites `z i`.** -/
theorem net_charges (hk : 2 ≤ k) :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (Z : Set (ZSite k)) (_ : Z.Finite) (x : ZSite k) (R s : ℕ),
      R₀ ≤ R → 4 * s ≤ R → (s : ℝ) ^ (k - 1) ≤ (R : ℝ) ^ ((k : ℝ) - 1 - 1 / 50) →
      Regular Z x R M (1 / (100 * (k + 1 : ℝ))) →
      ∀ (ι : Type) (J : Finset ι) (q : ι → ℝ) (z : ι → ZSite k),
      (∀ i ∈ J, z i ∈ Ball (s : ℤ) x ∧ z i ∉ Z) → ∀ g : ZSite k →₀ ℝ,
      (∑ i ∈ J, q i * g (z i)) ^ 2 ≤ K * energy Z g *
        ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹ := by
  let ν : ℝ := 1 / (100 * (k + 1 : ℝ))
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have hcast : ((2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    push_cast at hcast
    exact hcast
  have hν0 : 0 ≤ ν := by dsimp only [ν]; positivity
  have hν1 : ν < 1 := by
    dsimp only [ν]
    rw [div_lt_one (by positivity : (0 : ℝ) < 100 * (k + 1 : ℝ))]
    linarith
  have hν_mul : (k + 1 : ℝ) * ν = 1 / 100 := by
    dsimp only [ν]
    have hne : (100 : ℝ) * (k + 1 : ℝ) ≠ 0 := by positivity
    rw [mul_one_div, div_eq_div_iff hne (by norm_num : (100 : ℝ) ≠ 0)]
    ring
  have hq : 0 ≤ (k : ℝ) - (k + 1 : ℝ) * ν := by rw [hν_mul]; linarith
  have hν_sub : (k + 1 : ℝ) * ν - (k : ℝ) = (1 : ℝ) / 100 - (k : ℝ) := by rw [hν_mul]
  obtain ⟨M, B, hB, R₀', hflow⟩ := two_scale_flow (by omega : 1 ≤ k) ν hν0 hν1 hq
  obtain ⟨C_ov, hCov0, hCov⟩ := kernel_overlap hk
  have hα : 0 < weakExp k := weakExp_pos hk
  have hA : 0 < Ashell k := Ashell_pos k
  let K : ℝ := B ^ 2 * 3 ^ (k + 1) *
    (C_ov + Ashell k * (2 : ℝ) ^ weakExp k / weakExp k * 3 ^ (k - 1))
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨M, K, hK_nn, max R₀' 1, ?_⟩
  intro Z hZ x R s hR hsR1 hsR2 hreg ι J q z hz g
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hex : ∀ i, ∃ Fi : (latticeGraph Zᶜ).Dart → ℝ,
      i ∈ J → (net Z).UnitFlow Fi (z i) ∧
        (∀ t, |Fi t| ≤ B * HeisenbergDyson.Pairing.weak k (nd t.fst (z i))) ∧
        (∀ t, nd t.fst (z i) ≤ R → |Fi t| ≤ B * ker k (nd t.fst (z i))) := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨hzs, hzZ⟩ := hz i hi
      have hzR : z i ∈ Ball (R : ℤ) x := ball_mono (by omega : (s : ℤ) ≤ (R : ℤ)) x hzs
      obtain ⟨Fi, hU, hW, hK⟩ :=
        hflow Z hZ x (z i) R (le_trans (le_max_left _ _) hR) hreg hzR hzZ
      refine ⟨Fi, fun _ => ⟨hU, ?_, ?_⟩⟩
      · intro t
        have ht := hW t
        rw [dist_eq_nd, hν_sub] at ht
        exact ht
      · intro t ht
        apply hK t
        rw [dist_eq_nd]
        exact Nat.cast_le.mpr ht
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose F hF using hex
  set E := (net Z).edges g
  have hpair : ∑ i ∈ J, q i * g (z i) =
      ∑ e ∈ E, (net Z).gradient g e * ∑ i ∈ J, q i * F i e := by
    have h1 : ∀ i ∈ J, g (z i) = ∑ e ∈ E, F i e * (net Z).gradient g e := by
      intro i hi
      exact ((hF i hi).1 g).symm
    calc ∑ i ∈ J, q i * g (z i)
        = ∑ i ∈ J, q i * ∑ e ∈ E, F i e * (net Z).gradient g e := by
            refine Finset.sum_congr rfl fun i hi => by rw [h1 i hi]
      _ = ∑ i ∈ J, ∑ e ∈ E, (net Z).gradient g e * (q i * F i e) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e ∈ E, ∑ i ∈ J, (net Z).gradient g e * (q i * F i e) := Finset.sum_comm
      _ = ∑ e ∈ E, (net Z).gradient g e * ∑ i ∈ J, q i * F i e := by
            refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
  have hcs : (∑ e ∈ E, (net Z).gradient g e * ∑ i ∈ J, q i * F i e) ^ 2 ≤
      energy Z g * ∑ e ∈ E, (∑ i ∈ J, q i * F i e) ^ 2 :=
    finset_cauchy_schwarz E (fun e => (net Z).gradient g e) (fun e => ∑ i ∈ J, q i * F i e)
  have hsq_sum : ∑ e ∈ E, (∑ i ∈ J, q i * F i e) ^ 2 ≤
      ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * ∑ e ∈ E, |F i e| * |F j e| := by
    calc ∑ e ∈ E, (∑ i ∈ J, q i * F i e) ^ 2
        ≤ ∑ e ∈ E, ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * (|F i e| * |F j e|) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          calc q i * F i e * (q j * F j e)
              ≤ |q i * F i e * (q j * F j e)| := le_abs_self _
            _ = |q i| * |q j| * (|F i e| * |F j e|) := by
                simp only [abs_mul]; ring
      _ = ∑ i ∈ J, ∑ e ∈ E, ∑ j ∈ J, |q i| * |q j| * (|F i e| * |F j e|) := Finset.sum_comm
      _ = ∑ i ∈ J, ∑ j ∈ J, ∑ e ∈ E, |q i| * |q j| * (|F i e| * |F j e|) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * ∑ e ∈ E, |F i e| * |F j e| := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
  have hpair_bound : ∀ i ∈ J, ∀ j ∈ J,
      ∑ e ∈ E, |F i e| * |F j e| ≤ K * ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹ := by
    intro i hi j hj
    set y := z i
    set y' := z j
    set X := E.image (fun e => e.fst)
    let f : ZSite k → ZSite k → ℝ := fun u v =>
      if nd v u ≤ R then ker k (nd v u) else HeisenbergDyson.Pairing.weak k (nd v u)
    have hf_nn : ∀ u v, 0 ≤ f u v := by
      intro u v
      dsimp only [f]
      split_ifs
      · exact ker_nonneg k _
      · exact HeisenbergDyson.Pairing.weak_nonneg k _
    have hFi : ∀ t, |F i t| ≤ B * f y t.fst := by
      intro t
      dsimp only [f]
      split_ifs with h
      · exact (hF i hi).2.2 t h
      · exact (hF i hi).2.1 t
    have hFj : ∀ t, |F j t| ≤ B * f y' t.fst := by
      intro t
      dsimp only [f]
      split_ifs with h
      · exact (hF j hj).2.2 t h
      · exact (hF j hj).2.1 t
    have hdart : ∑ e ∈ E, |F i e| * |F j e| ≤
        B ^ 2 * (3 ^ (k + 1) * ∑ u ∈ X, f y u * f y' u) := by
      have h1 : ∑ e ∈ E, |F i e| * |F j e| ≤
          B ^ 2 * ∑ e ∈ E, f y e.fst * f y' e.fst := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        have hmul := mul_le_mul (hFi e) (hFj e) (abs_nonneg _)
          (mul_nonneg hB (hf_nn y e.fst))
        have heq : B * f y e.fst * (B * f y' e.fst) = B ^ 2 * (f y e.fst * f y' e.fst) := by ring
        linarith
      have h2 := sum_darts_le Z E (fun u => f y u * f y' u)
        (fun u => mul_nonneg (hf_nn y u) (hf_nn y' u))
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg B))
    have hnd_yy' : nd y y' ≤ 2 * s := by
      have hyx : nd x y ≤ s := nd_le_of_mem_ball (hz i hi).1
      have hy'x : nd x y' ≤ s := nd_le_of_mem_ball (hz j hj).1
      have htri := nd_triangle y x y'
      rw [nd_comm y x] at htri
      omega
    have hpoint : ∀ u : ZSite k, f y u * f y' u ≤
        ker k (nd u y) * ker k (nd u y') +
          ((if nd u y ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y) ^ 2) +
           (if nd u y' ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y') ^ 2)) / 2 := by
      intro u
      by_cases hboth : nd u y ≤ R ∧ nd u y' ≤ R
      · have hfy : f y u = ker k (nd u y) := if_pos hboth.1
        have hfy' : f y' u = ker k (nd u y') := if_pos hboth.2
        rw [hfy, hfy']
        have hnn1 : 0 ≤ if nd u y ≤ R / 2 then (0 : ℝ) else
            HeisenbergDyson.Pairing.weak k (nd u y) ^ 2 := by
          split_ifs <;> positivity
        have hnn2 : 0 ≤ if nd u y' ≤ R / 2 then (0 : ℝ) else
            HeisenbergDyson.Pairing.weak k (nd u y') ^ 2 := by
          split_ifs <;> positivity
        linarith
      · have hfar_y : ¬ nd u y ≤ R / 2 := by
          intro hle
          apply hboth
          refine ⟨by omega, ?_⟩
          have htri := nd_triangle u y y'
          omega
        have hfar_y' : ¬ nd u y' ≤ R / 2 := by
          intro hle
          apply hboth
          refine ⟨?_, by omega⟩
          have htri := nd_triangle u y' y
          rw [nd_comm y' y] at htri
          omega
        rw [if_neg hfar_y, if_neg hfar_y']
        have hle_y : f y u ≤ HeisenbergDyson.Pairing.weak k (nd u y) := by
          dsimp only [f]
          split_ifs
          · exact ker_le_weak k (nd u y)
          · exact le_rfl
        have hle_y' : f y' u ≤ HeisenbergDyson.Pairing.weak k (nd u y') := by
          dsimp only [f]
          split_ifs
          · exact ker_le_weak k (nd u y')
          · exact le_rfl
        have hmul : f y u * f y' u ≤
            HeisenbergDyson.Pairing.weak k (nd u y) * HeisenbergDyson.Pairing.weak k (nd u y') :=
          mul_le_mul hle_y hle_y' (hf_nn y' u) (HeisenbergDyson.Pairing.weak_nonneg k (nd u y))
        have hker_nn : 0 ≤ ker k (nd u y) * ker k (nd u y') :=
          mul_nonneg (ker_nonneg k _) (ker_nonneg k _)
        have ham : HeisenbergDyson.Pairing.weak k (nd u y) * HeisenbergDyson.Pairing.weak k (nd u y') ≤
            (HeisenbergDyson.Pairing.weak k (nd u y) ^ 2 + HeisenbergDyson.Pairing.weak k (nd u y') ^ 2) / 2 := by
          nlinarith [sq_nonneg (HeisenbergDyson.Pairing.weak k (nd u y) -
            HeisenbergDyson.Pairing.weak k (nd u y'))]
        linarith
    have hX : ∑ u ∈ X, f y u * f y' u ≤
        (C_ov + Ashell k * (2 : ℝ) ^ weakExp k / weakExp k * 3 ^ (k - 1)) *
          ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹ := by
      have hsum := Finset.sum_le_sum fun u (_ : u ∈ X) => hpoint u
      rw [Finset.sum_add_distrib] at hsum
      have hhalf : ∑ u ∈ X,
          ((if nd u y ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y) ^ 2) +
           (if nd u y' ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y') ^ 2)) / 2 =
          ((∑ u ∈ X, if nd u y ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y) ^ 2) +
           (∑ u ∈ X, if nd u y' ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y') ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
      rw [hhalf] at hsum
      have h1 := hCov y y' X
      have h2 := weak_far_sum hk y X R hR1
      have h3 := weak_far_sum hk y' X R hR1
      have h4 := rpow_neg_le_of_s_R hk hR1 hnd_yy' hsR2
      have hcw_nn : 0 ≤ Ashell k * (2 : ℝ) ^ weakExp k / weakExp k := by positivity
      have h2' : ∑ u ∈ X, (if nd u y ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y) ^ 2) ≤
          (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k * 3 ^ (k - 1)) *
            ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹ := by
        calc _ ≤ (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k) * (R : ℝ) ^ (-weakExp k) := h2
          _ ≤ (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k) *
                (3 ^ (k - 1) * ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹) :=
              mul_le_mul_of_nonneg_left h4 hcw_nn
          _ = _ := by ring
      have h3' : ∑ u ∈ X, (if nd u y' ≤ R / 2 then 0 else HeisenbergDyson.Pairing.weak k (nd u y') ^ 2) ≤
          (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k * 3 ^ (k - 1)) *
            ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹ := by
        calc _ ≤ (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k) * (R : ℝ) ^ (-weakExp k) := h3
          _ ≤ (Ashell k * (2 : ℝ) ^ weakExp k / weakExp k) *
                (3 ^ (k - 1) * ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹) :=
              mul_le_mul_of_nonneg_left h4 hcw_nn
          _ = _ := by ring
      linarith
    calc ∑ e ∈ E, |F i e| * |F j e|
        ≤ B ^ 2 * (3 ^ (k + 1) * ∑ u ∈ X, f y u * f y' u) := hdart
      _ ≤ B ^ 2 * (3 ^ (k + 1) *
            ((C_ov + Ashell k * (2 : ℝ) ^ weakExp k / weakExp k * 3 ^ (k - 1)) *
              ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (by positivity)) (sq_nonneg B)
      _ = K * ((1 + (nd y y' : ℝ)) ^ (k - 1))⁻¹ := by dsimp only [K]; ring
  have htot : ∑ e ∈ E, (∑ i ∈ J, q i * F i e) ^ 2 ≤
      K * ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹ := by
    calc ∑ e ∈ E, (∑ i ∈ J, q i * F i e) ^ 2
        ≤ ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * ∑ e ∈ E, |F i e| * |F j e| := hsq_sum
      _ ≤ ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * (K * ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left (hpair_bound i hi j hj) (by positivity)
      _ = K * ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| * ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
  calc (∑ i ∈ J, q i * g (z i)) ^ 2
      = (∑ e ∈ E, (net Z).gradient g e * ∑ i ∈ J, q i * F i e) ^ 2 := by rw [hpair]
    _ ≤ energy Z g * ∑ e ∈ E, (∑ i ∈ J, q i * F i e) ^ 2 := hcs
    _ ≤ energy Z g * (K * ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| *
          ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left htot (HeisenbergDyson.Pairing.energy_nonneg Z g)
    _ = K * energy Z g * ∑ i ∈ J, ∑ j ∈ J, |q i| * |q j| *
          ((1 + (nd (z i) (z j) : ℝ)) ^ (k - 1))⁻¹ := by ring

end HeisenbergDyson.Charges
