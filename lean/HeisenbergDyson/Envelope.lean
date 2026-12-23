-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LatticeSums
public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# The envelopes of the point part of the profile

In a block that starts at the time `s` the part of the profile that starts at one slot has the size
`pointValue` and the slope `pointSlope`. The length `wide ρ s` is the diffusive scale `√(1 + s)`, but at
least `ρ`. This file collects their sums over the lattice and over the blocks of a period.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson

variable {d : ℕ}

/-- The length `max (√(1 + s)) ρ`. -/
def wide (ρ s : ℝ) : ℝ := max (Real.sqrt (1 + s)) ρ

/-- The slope of the point part in a block that starts at the time `s`. -/
def pointSlope (d : ℕ) (ρ s : ℝ) (y : Fin d → ℤ) : ℝ :=
  wide ρ s * (1 + s) ^ (-((d : ℝ) + 2) / 2) * Real.exp (-(‖y‖ / (2 * wide ρ s)))

/-- The size of the point part in a block that starts at the time `s`. -/
def pointValue (d : ℕ) (ρ s : ℝ) (y : Fin d → ℤ) : ℝ :=
  (1 + s) ^ (-(d : ℝ) / 2) * Real.exp (-(‖y‖ / (2 * wide ρ s)))

private lemma int_norm_eq_natAbs (n : ℤ) : ‖n‖ = (n.natAbs : ℝ) := by
  rw [Int.norm_eq_abs]
  try rw [Int.cast_abs]
  generalize hk : n.natAbs = k
  rcases Int.natAbs_eq n with h | h
  · rw [hk] at h
    have h' : (n : ℝ) = (k : ℝ) := by rw [h]; push_cast; rfl
    rw [h', abs_of_nonneg (Nat.cast_nonneg k)]
  · rw [hk] at h
    have h' : (n : ℝ) = -(k : ℝ) := by rw [h]; push_cast; rfl
    rw [h', abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

private def linf (x : Fin d → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs

private lemma norm_eq_linf (x : Fin d → ℤ) : ‖x‖ = (linf x : ℝ) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (linf x))]
    intro i
    rw [int_norm_eq_natAbs]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i))
  · have hle : linf x ≤ ⌊‖x‖⌋₊ := Finset.sup_le fun i _ =>
      Nat.le_floor (by rw [← int_norm_eq_natAbs]; exact norm_le_pi_norm x i)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (norm_nonneg x))

private def box (u : Fin d → ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (u i - (N : ℤ)) (u i + (N : ℤ))

private lemma mem_box_iff (u v : Fin d → ℤ) (N : ℕ) :
    v ∈ box u N ↔ linf (v - u) ≤ N := by
  rw [box, Fintype.mem_piFinset, linf, Finset.sup_le_iff]
  constructor
  · intro h i _
    have hi := Finset.mem_Icc.mp (h i)
    change (v i - u i).natAbs ≤ N
    rcases Int.natAbs_eq (v i - u i) with he | he <;> omega
  · intro h i
    rw [Finset.mem_Icc]
    have hi : (v i - u i).natAbs ≤ N := h i (Finset.mem_univ i)
    rcases Int.natAbs_eq (v i - u i) with he | he <;> constructor <;> omega

private lemma card_box (u : Fin d → ℤ) (N : ℕ) : (box u N).card = (2 * N + 1) ^ d := by
  rw [box, Fintype.card_piFinset]
  have h : ∀ i : Fin d, (Finset.Icc (u i - (N : ℤ)) (u i + (N : ℤ))).card = 2 * N + 1 := fun i => by
    rw [Int.card_Icc]
    have heq : u i + (N : ℤ) + 1 - (u i - (N : ℤ)) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq]
    omega
  simp [h]

private lemma pow_sub_pow_le (n : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ n - b ^ n ≤ (n : ℝ) * (a - b) * a ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ha : 0 ≤ a := hb.trans hba
      have h1 : a ^ (m + 2) - b ^ (m + 2) =
          (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1)) := by ring
      rw [h1]
      have hsub : 0 ≤ a ^ (m + 1) - b ^ (m + 1) := sub_nonneg.mpr (by gcongr)
      have h2 : b * (a ^ (m + 1) - b ^ (m + 1)) ≤
          a * (((m + 1 : ℕ) : ℝ) * (a - b) * a ^ m) :=
        (mul_le_mul_of_nonneg_right hba hsub).trans (mul_le_mul_of_nonneg_left ih ha)
      have h3 : (a - b) * a ^ (m + 1) + a * (((m + 1 : ℕ) : ℝ) * (a - b) * a ^ m) =
          (((m + 1 + 1 : ℕ) : ℝ)) * (a - b) * a ^ (m + 1 + 1 - 1) := by
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      linarith

private lemma shell_card_le (hd : 1 ≤ d) (u : Fin d → ℤ) (N k : ℕ) :
    (((box u N).filter fun v => linf (v - u) = k).card : ℝ) ≤
      2 * (d : ℝ) * 2 ^ (d - 1) * (1 + (k : ℝ)) ^ (d - 1) := by
  cases k with
  | zero =>
    have hsub : ((box u N).filter fun v => linf (v - u) = 0) ⊆ box u 0 := by
      intro v hv
      rw [mem_box_iff]
      exact (Finset.mem_filter.mp hv).2.le
    have hc : (((box u N).filter fun v => linf (v - u) = 0).card : ℝ) ≤ 1 := by
      have h1 : ((box u N).filter fun v => linf (v - u) = 0).card ≤ 1 := by
        simpa [card_box] using Finset.card_le_card hsub
      exact_mod_cast h1
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      calc (1 : ℝ) = 1 ^ (d - 1) := (one_pow _).symm
        _ ≤ 2 ^ (d - 1) := by gcongr; norm_num
    calc (((box u N).filter fun v => linf (v - u) = 0).card : ℝ)
        ≤ 1 := hc
      _ ≤ 2 * (d : ℝ) * 2 ^ (d - 1) * (1 + ((0 : ℕ) : ℝ)) ^ (d - 1) := by
          simp only [Nat.cast_zero, add_zero, one_pow, mul_one]
          nlinarith
  | succ m =>
    have hsub1 : ((box u N).filter fun v => linf (v - u) = m + 1) ⊆ box u (m + 1) \ box u m := by
      intro v hv
      have hlinf : linf (v - u) = m + 1 := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_sdiff, mem_box_iff, mem_box_iff]
      omega
    have hsub2 : box u m ⊆ box u (m + 1) := by
      intro v hv
      rw [mem_box_iff] at hv ⊢
      omega
    have hcard_add : (box u (m + 1) \ box u m).card + (box u m).card = (box u (m + 1)).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hsub2]
    set a : ℝ := 2 * ((m : ℝ) + 1) + 1
    set b : ℝ := 2 * (m : ℝ) + 1
    have ha_eq : ((box u (m + 1)).card : ℝ) = a ^ d := by
      rw [card_box]; push_cast; rfl
    have hb_eq : ((box u m).card : ℝ) = b ^ d := by
      rw [card_box]; push_cast; rfl
    have hcard_le : (((box u N).filter fun v => linf (v - u) = m + 1).card : ℝ) ≤ a ^ d - b ^ d := by
      have h1 : (((box u N).filter fun v => linf (v - u) = m + 1).card : ℝ) ≤
          ((box u (m + 1) \ box u m).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub1)
      have h2 : ((box u (m + 1) \ box u m).card : ℝ) + ((box u m).card : ℝ) =
          ((box u (m + 1)).card : ℝ) := by exact_mod_cast hcard_add
      linarith [ha_eq, hb_eq]
    have hpow := pow_sub_pow_le d (a := a) (b := b) (by positivity) (by linarith)
    have hab : a - b = 2 := by ring
    have ha_le : a ≤ 2 * (1 + ((m + 1 : ℕ) : ℝ)) := by push_cast; linarith
    calc (((box u N).filter fun v => linf (v - u) = m + 1).card : ℝ)
        ≤ a ^ d - b ^ d := hcard_le
      _ ≤ (d : ℝ) * (a - b) * a ^ (d - 1) := hpow
      _ = 2 * (d : ℝ) * a ^ (d - 1) := by rw [hab]; ring
      _ ≤ 2 * (d : ℝ) * (2 * (1 + ((m + 1 : ℕ) : ℝ))) ^ (d - 1) := by gcongr
      _ = 2 * (d : ℝ) * 2 ^ (d - 1) * (1 + ((m + 1 : ℕ) : ℝ)) ^ (d - 1) := by
          rw [mul_pow]; ring

private lemma one_le_sqrt_one_add {s : ℝ} (hs : 0 ≤ s) : 1 ≤ Real.sqrt (1 + s) :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)

private lemma one_le_wide {ρ s : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ wide ρ s :=
  hρ.trans (le_max_right _ _)

private lemma wide_le_mul {ρ s : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) :
    wide ρ s ≤ ρ * Real.sqrt (1 + s) := by
  have ha : 1 ≤ Real.sqrt (1 + s) := one_le_sqrt_one_add hs
  exact max_le (by nlinarith) (by nlinarith)

private lemma rpow_eq_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    x ^ p = (Real.sqrt x) ^ (2 * p) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1; ring

private lemma exp_sum_le (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ (c : ℝ) (X : Finset (Fin d → ℤ)),
    1 ≤ c → ∑ y ∈ X, Real.exp (-(‖y‖ / c)) ≤ K * c ^ d := by
  obtain ⟨K, hK, hW⟩ := Sums.pointW_sum hd
  refine ⟨K, hK, fun c X hc => ?_⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨hsum, htsum⟩ := hW c hc
  have hfin : ∑ y ∈ X, Sums.pointW c y ≤ K * c⁻¹ :=
    (hsum.sum_le_tsum X fun y _ => by unfold Sums.pointW; positivity).trans htsum
  have heq : ∀ y : Fin d → ℤ, Real.exp (-(‖y‖ / c)) = c ^ ((d : ℝ) + 1) * Sums.pointW c y := fun y => by
    unfold Sums.pointW
    rw [← mul_assoc, ← Real.rpow_add hc0]
    have : ((d : ℝ) + 1) + (-(d : ℝ) - 1) = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  calc ∑ y ∈ X, Real.exp (-(‖y‖ / c))
      = ∑ y ∈ X, c ^ ((d : ℝ) + 1) * Sums.pointW c y := Finset.sum_congr rfl fun y _ => heq y
    _ = c ^ ((d : ℝ) + 1) * ∑ y ∈ X, Sums.pointW c y := by rw [← Finset.mul_sum]
    _ ≤ c ^ ((d : ℝ) + 1) * (K * c⁻¹) := by gcongr
    _ = K * (c ^ ((d : ℝ) + 1) * c ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = K * c ^ d := by
        rw [← Real.rpow_add hc0]
        have : ((d : ℝ) + 1) + (-1 : ℝ) = (d : ℝ) := by ring
        rw [this, Real.rpow_natCast]

private lemma poly_exp_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ n * Real.exp (-(x / 4)) ≤ Real.exp (1 / 4) * 4 ^ n * (n.factorial : ℝ) := by
  set t : ℝ := (1 + x) / 4
  have ht : 0 ≤ t := by positivity
  have hpow_le : t ^ n / (n.factorial : ℝ) ≤ Real.exp t := by
    have h1 : t ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => t ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : n < n + 1))
    exact h1.trans (Real.sum_le_exp_of_nonneg ht (n + 1))
  have hfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : (1 + x) ^ n ≤ 4 ^ n * (n.factorial : ℝ) * Real.exp t := by
    have ht4 : (1 + x) ^ n = 4 ^ n * t ^ n := by
      rw [← mul_pow]; congr 1; simp only [t]; ring
    rw [ht4]
    have h2 : t ^ n ≤ Real.exp t * (n.factorial : ℝ) := (div_le_iff₀ hfact).mp hpow_le
    calc 4 ^ n * t ^ n ≤ 4 ^ n * (Real.exp t * (n.factorial : ℝ)) := by gcongr
      _ = 4 ^ n * (n.factorial : ℝ) * Real.exp t := by ring
  have hexp_eq : Real.exp (-(x / 4)) = Real.exp (1 / 4) * (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; simp only [t]; ring
  rw [hexp_eq]
  calc (1 + x) ^ n * (Real.exp (1 / 4) * (Real.exp t)⁻¹)
      ≤ (4 ^ n * (n.factorial : ℝ) * Real.exp t) * (Real.exp (1 / 4) * (Real.exp t)⁻¹) := by
        gcongr
    _ = Real.exp (1 / 4) * 4 ^ n * (n.factorial : ℝ) * (Real.exp t * (Real.exp t)⁻¹) := by ring
    _ = Real.exp (1 / 4) * 4 ^ n * (n.factorial : ℝ) := by
        rw [mul_inv_cancel₀ (Real.exp_pos t).ne', mul_one]

private lemma sum_inv_sqrt_le (T : ℝ) (hT : 0 ≤ T) (m : ℕ) :
    ∑ j ∈ Finset.range m, T / Real.sqrt (1 + (j : ℝ) * T) ≤
      T + 3 * Real.sqrt ((m : ℝ) * T) := by
  induction m with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul,
        add_zero, Real.sqrt_one, div_one, Nat.cast_one, one_mul]
      linarith [Real.sqrt_nonneg T]
    | succ k =>
      have hstep : T / Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * T) ≤
          3 * (Real.sqrt (((k + 2 : ℕ) : ℝ) * T) - Real.sqrt (((k + 1 : ℕ) : ℝ) * T)) := by
        have ha : 0 < Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * T) :=
          Real.sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ ha]
        have hsq1 : Real.sqrt (((k + 1 : ℕ) : ℝ) * T) ≤ Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * T) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsq2 : Real.sqrt (((k + 2 : ℕ) : ℝ) * T) ≤
            2 * Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * T) := by
          have hk1 : ((k + 2 : ℕ) : ℝ) * T ≤ 4 * (1 + ((k + 1 : ℕ) : ℝ) * T) := by
            push_cast; nlinarith
          calc Real.sqrt (((k + 2 : ℕ) : ℝ) * T)
              ≤ Real.sqrt (4 * (1 + ((k + 1 : ℕ) : ℝ) * T)) := Real.sqrt_le_sqrt hk1
            _ = Real.sqrt 4 * Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * T) :=
                Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * T) := by
                have h4 : Real.sqrt 4 = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [h4]
        have hdiff_nonneg : 0 ≤ Real.sqrt (((k + 2 : ℕ) : ℝ) * T) -
            Real.sqrt (((k + 1 : ℕ) : ℝ) * T) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; nlinarith))
        have hprod : (Real.sqrt (((k + 2 : ℕ) : ℝ) * T) + Real.sqrt (((k + 1 : ℕ) : ℝ) * T)) *
            (Real.sqrt (((k + 2 : ℕ) : ℝ) * T) - Real.sqrt (((k + 1 : ℕ) : ℝ) * T)) = T := by
          have h1 : Real.sqrt (((k + 2 : ℕ) : ℝ) * T) ^ 2 = ((k + 2 : ℕ) : ℝ) * T :=
            Real.sq_sqrt (by positivity)
          have h2 : Real.sqrt (((k + 1 : ℕ) : ℝ) * T) ^ 2 = ((k + 1 : ℕ) : ℝ) * T :=
            Real.sq_sqrt (by positivity)
          calc (Real.sqrt (((k + 2 : ℕ) : ℝ) * T) + Real.sqrt (((k + 1 : ℕ) : ℝ) * T)) *
                  (Real.sqrt (((k + 2 : ℕ) : ℝ) * T) - Real.sqrt (((k + 1 : ℕ) : ℝ) * T))
              = Real.sqrt (((k + 2 : ℕ) : ℝ) * T) ^ 2 - Real.sqrt (((k + 1 : ℕ) : ℝ) * T) ^ 2 := by
                ring
            _ = ((k + 2 : ℕ) : ℝ) * T - ((k + 1 : ℕ) : ℝ) * T := by rw [h1, h2]
            _ = T := by push_cast; ring
        nlinarith
      linarith

private lemma rpow_step_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) :
    ((k + 1 : ℕ) : ℝ) ^ (-(p + 1)) ≤ (k : ℝ) ^ (-p) - ((k + 1 : ℕ) : ℝ) ^ (-p) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : 1 ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [one_le_div hk0]; push_cast; linarith
  have hber : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio hp
  have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ p - 1 := by
    have h1 : 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self hk0.ne']; ring
    have h2 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk0 (by push_cast; linarith)
    linarith
  have hmul : ((k + 1 : ℕ) : ℝ) ^ (-p) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) ^ (-p) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ p - 1) :=
    mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hk1.le _)
  have hlhs : ((k + 1 : ℕ) : ℝ) ^ (-p) * (1 / ((k + 1 : ℕ) : ℝ)) =
      ((k + 1 : ℕ) : ℝ) ^ (-(p + 1)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk1]
    congr 1; ring
  have hrhs : ((k + 1 : ℕ) : ℝ) ^ (-p) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ p - 1) =
      (k : ℝ) ^ (-p) - ((k + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [Real.div_rpow hk1.le hk0.le, mul_sub, mul_one, ← mul_div_assoc, ← Real.rpow_add hk1,
        neg_add_cancel, Real.rpow_zero, one_div, ← Real.rpow_neg hk0.le]
  linarith

private lemma sum_rpow_tail_le (m j₀ : ℕ) (hj₀ : 1 ≤ j₀) {p : ℝ} (hp : 1 ≤ p) :
    ∑ j ∈ Finset.range m, (if j₀ ≤ j then (j : ℝ) ^ (-(p + 1)) else 0) ≤
      2 * (j₀ : ℝ) ^ (-p) := by
  by_cases hm : m ≤ j₀
  · have hzero : ∑ j ∈ Finset.range m, (if j₀ ≤ j then (j : ℝ) ^ (-(p + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      have := Finset.mem_range.mp hj
      omega
    rw [hzero]
    have hj0 : (0 : ℝ) < (j₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · have haux : ∀ n : ℕ,
        ∑ j ∈ Finset.range (j₀ + 1 + n), (if j₀ ≤ j then (j : ℝ) ^ (-(p + 1)) else 0) ≤
          2 * (j₀ : ℝ) ^ (-p) - ((j₀ + n : ℕ) : ℝ) ^ (-p) := by
      intro n
      induction n with
      | zero =>
        simp only [add_zero]
        rw [Finset.sum_range_succ, if_pos le_rfl]
        have hzero : ∑ j ∈ Finset.range j₀, (if j₀ ≤ j then (j : ℝ) ^ (-(p + 1)) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [if_neg]
          have := Finset.mem_range.mp hj
          omega
        rw [hzero, zero_add]
        have h1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀
        have hle : (j₀ : ℝ) ^ (-(p + 1)) ≤ (j₀ : ℝ) ^ (-p) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        linarith
      | succ k ih =>
        have heq : j₀ + 1 + (k + 1) = (j₀ + 1 + k) + 1 := by omega
        rw [heq, Finset.sum_range_succ, if_pos (by omega : j₀ ≤ j₀ + 1 + k)]
        have hstep := rpow_step_le (k := j₀ + k) (by omega) hp
        have hcast : ((j₀ + 1 + k : ℕ) : ℝ) = ((j₀ + k + 1 : ℕ) : ℝ) := by
          congr 1; omega
        have hcast2 : ((j₀ + (k + 1) : ℕ) : ℝ) = ((j₀ + k + 1 : ℕ) : ℝ) := rfl
        rw [hcast, hcast2]
        linarith
    have hm_eq : m = j₀ + 1 + (m - j₀ - 1) := by omega
    rw [hm_eq]
    have hbound := haux (m - j₀ - 1)
    have hnn : 0 ≤ ((j₀ + (m - j₀ - 1) : ℕ) : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith

/-- The kernel summed over a ball. -/
theorem kern_sum (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ (X : Finset (Fin d → ℤ)) (u : Fin d → ℤ) (R : ℝ),
    1 ≤ R → (∀ v ∈ X, ‖v - u‖ ≤ R) → ∑ v ∈ X, kern v u ≤ K * R ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨8 * (d : ℝ) * 2 ^ (d - 1), by positivity, fun X u R hR hX => ?_⟩
  have hR0 : 0 < R := by linarith
  set N : ℕ := ⌊R⌋₊
  have hN_le : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hsub : X ⊆ box u N := by
    intro v hv
    rw [mem_box_iff]
    exact Nat.le_floor (by rw [← norm_eq_linf]; exact hX v hv)
  have h1 : ∑ v ∈ X, kern v u ≤ ∑ v ∈ box u N, kern v u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => (kern_pos v u).le
  have hmaps : ∀ v ∈ box u N, linf (v - u) ∈ Finset.range (N + 1) := fun v hv => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (mem_box_iff u v N).mp hv
  have hfib : ∑ v ∈ box u N, kern v u =
      ∑ k ∈ Finset.range (N + 1), ∑ v ∈ (box u N).filter (fun v => linf (v - u) = k), kern v u :=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun v => kern v u)).symm
  have hshell : ∀ k ∈ Finset.range (N + 1),
      ∑ v ∈ (box u N).filter (fun v => linf (v - u) = k), kern v u ≤
        2 * (d : ℝ) * 2 ^ (d - 1) * (2 * R) := fun k hk => by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst : ∀ v ∈ (box u N).filter (fun v => linf (v - u) = k),
        kern v u = (1 + (k : ℝ)) ^ (2 - (d : ℝ)) := fun v hv => by
      unfold kern
      rw [norm_eq_linf, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hx : 0 < 1 + (k : ℝ) := by positivity
    have hpow : (1 + (k : ℝ)) ^ (d - 1) * (1 + (k : ℝ)) ^ (2 - (d : ℝ)) = 1 + (k : ℝ) := by
      rw [← Real.rpow_natCast (1 + (k : ℝ)) (d - 1), ← Real.rpow_add hx]
      have hexp : ((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ)) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
      rw [hexp, Real.rpow_one]
    have hcard := shell_card_le (by omega : 1 ≤ d) u N k
    have hkR : 1 + (k : ℝ) ≤ 2 * R := by
      have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
      linarith
    calc (((box u N).filter fun v => linf (v - u) = k).card : ℝ) * (1 + (k : ℝ)) ^ (2 - (d : ℝ))
        ≤ (2 * (d : ℝ) * 2 ^ (d - 1) * (1 + (k : ℝ)) ^ (d - 1)) * (1 + (k : ℝ)) ^ (2 - (d : ℝ)) := by
          gcongr
      _ = 2 * (d : ℝ) * 2 ^ (d - 1) * ((1 + (k : ℝ)) ^ (d - 1) * (1 + (k : ℝ)) ^ (2 - (d : ℝ))) := by
          ring
      _ = 2 * (d : ℝ) * 2 ^ (d - 1) * (1 + (k : ℝ)) := by rw [hpow]
      _ ≤ 2 * (d : ℝ) * 2 ^ (d - 1) * (2 * R) := by gcongr
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∑ v ∈ (box u N).filter (fun v => linf (v - u) = k), kern v u ≤
      ∑ _k ∈ Finset.range (N + 1), (2 * (d : ℝ) * 2 ^ (d - 1) * (2 * R)) :=
    Finset.sum_le_sum hshell
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * R := by push_cast; linarith
  calc ∑ v ∈ X, kern v u
      ≤ ∑ v ∈ box u N, kern v u := h1
    _ = ∑ k ∈ Finset.range (N + 1),
          ∑ v ∈ (box u N).filter (fun v => linf (v - u) = k), kern v u := hfib
    _ ≤ ((N + 1 : ℕ) : ℝ) * (2 * (d : ℝ) * 2 ^ (d - 1) * (2 * R)) := hsum_le
    _ ≤ (2 * R) * (2 * (d : ℝ) * 2 ^ (d - 1) * (2 * R)) := by gcongr
    _ = 8 * (d : ℝ) * 2 ^ (d - 1) * R ^ 2 := by ring

/-- The number of points in a ball. -/
theorem ball_card (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (X : Finset (Fin d → ℤ)) (u : Fin d → ℤ) (R : ℝ),
    1 ≤ R → (∀ v ∈ X, ‖v - u‖ ≤ R) → (X.card : ℝ) ≤ K * R ^ d := by
  refine ⟨(3 : ℝ) ^ d, by positivity, fun X u R hR hX => ?_⟩
  set N : ℕ := ⌊R⌋₊
  have hN_le : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hsub : X ⊆ box u N := by
    intro v hv
    rw [mem_box_iff]
    exact Nat.le_floor (by rw [← norm_eq_linf]; exact hX v hv)
  have hcard : (X.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ d := by
    have h1 : X.card ≤ (2 * N + 1) ^ d := (Finset.card_le_card hsub).trans_eq (card_box u N)
    exact_mod_cast h1
  calc (X.card : ℝ)
      ≤ (2 * (N : ℝ) + 1) ^ d := hcard
    _ ≤ (3 * R) ^ d := by gcongr; linarith
    _ = (3 : ℝ) ^ d * R ^ d := mul_pow 3 R d

theorem pointSlope_le (hd : 3 ≤ d) {ρ s : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) (y : Fin d → ℤ) :
    0 ≤ pointSlope d ρ s y ∧ pointSlope d ρ s y ≤ ρ * (1 + s) ^ (-((d : ℝ) + 1) / 2) ∧
      0 ≤ pointValue d ρ s y ∧ pointValue d ρ s y ≤ (1 + s) ^ (-(d : ℝ) / 2) := by
  have hs1 : 0 < 1 + s := by linarith
  have hb0 : 0 < wide ρ s := by linarith [one_le_wide (s := s) hρ]
  have hexp : Real.exp (-(‖y‖ / (2 * wide ρ s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (norm_nonneg y) (by positivity)))
  refine ⟨by unfold pointSlope; positivity, ?_, by unfold pointValue; positivity, ?_⟩
  · calc pointSlope d ρ s y
        = wide ρ s * (1 + s) ^ (-((d : ℝ) + 2) / 2) * Real.exp (-(‖y‖ / (2 * wide ρ s))) := rfl
      _ ≤ wide ρ s * (1 + s) ^ (-((d : ℝ) + 2) / 2) * 1 := by gcongr
      _ = wide ρ s * (1 + s) ^ (-((d : ℝ) + 2) / 2) := mul_one _
      _ ≤ (ρ * Real.sqrt (1 + s)) * (1 + s) ^ (-((d : ℝ) + 2) / 2) := by
          gcongr; exact wide_le_mul hρ hs
      _ = ρ * (Real.sqrt (1 + s) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by ring
      _ = ρ * (1 + s) ^ (-((d : ℝ) + 1) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs1]
          congr 1; ring
  · calc pointValue d ρ s y
        = (1 + s) ^ (-(d : ℝ) / 2) * Real.exp (-(‖y‖ / (2 * wide ρ s))) := rfl
      _ ≤ (1 + s) ^ (-(d : ℝ) / 2) * 1 := by gcongr
      _ = (1 + s) ^ (-(d : ℝ) / 2) := mul_one _

/-- The sums over the lattice. The factors `ρ ^ …` count only for early times. -/
theorem point_sums (hd : 3 ≤ d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (ρ s : ℝ) (X : Finset (Fin d → ℤ)), 1 ≤ ρ →
    0 ≤ s →
    ∑ y ∈ X, pointSlope d ρ s y ≤ K * (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide ρ s)⁻¹ ∧
    ∑ y ∈ X, pointValue d ρ s y ≤ K * (wide ρ s / Real.sqrt (1 + s)) ^ d ∧
    ∑ y ∈ X, pointSlope d ρ s y ^ 2 ≤ K * ρ ^ (d + 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2) ∧
    ∑ y ∈ X, ∑ y' ∈ X, pointSlope d ρ s y * pointSlope d ρ s y' * kern y y' ≤
      K * ρ ^ (d + 4) * (1 + s) ^ (-(d : ℝ) / 2) := by
  obtain ⟨K1, hK1, hE⟩ := exp_sum_le hd
  obtain ⟨K2, hK2, hW2⟩ := Sums.pointW_energy hd
  set K : ℝ := max 1 (max (K1 * 2 ^ d) (K2 * 2 ^ (d + 2)))
  have hK_one : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hK_1d : K1 * 2 ^ d ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_1 : K1 ≤ K := by
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (1 : ℝ) = 1 ^ d := (one_pow _).symm
        _ ≤ 2 ^ d := by gcongr; norm_num
    nlinarith
  have hK_2 : K2 * 2 ^ (d + 2) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK_one, fun ρ s X hρ hs => ?_⟩
  set a : ℝ := Real.sqrt (1 + s)
  set b : ℝ := wide ρ s
  have hρ0 : 0 < ρ := by linarith
  have hs1 : 0 < 1 + s := by linarith
  have ha1 : 1 ≤ a := one_le_sqrt_one_add hs
  have ha0 : 0 < a := by linarith
  have hb1 : 1 ≤ b := one_le_wide hρ
  have hb0 : 0 < b := by linarith
  have hba : b ≤ ρ * a := wide_le_mul hρ hs
  have h2b1 : 1 ≤ 2 * b := by linarith
  have h2b0 : 0 < 2 * b := by linarith
  have ha_pow2 : (1 + s) ^ (-((d : ℝ) + 2) / 2) = (a ^ (d + 2))⁻¹ := by
    rw [rpow_eq_sqrt_rpow hs1.le]
    change a ^ (2 * (-((d : ℝ) + 2) / 2)) = (a ^ (d + 2))⁻¹
    have hexp : 2 * (-((d : ℝ) + 2) / 2) = -(((d + 2 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg ha0.le, Real.rpow_natCast]
  have ha_pow0 : (1 + s) ^ (-(d : ℝ) / 2) = (a ^ d)⁻¹ := by
    rw [rpow_eq_sqrt_rpow hs1.le]
    change a ^ (2 * (-(d : ℝ) / 2)) = (a ^ d)⁻¹
    have hexp : 2 * (-(d : ℝ) / 2) = -((d : ℝ)) := by ring
    rw [hexp, Real.rpow_neg ha0.le, Real.rpow_natCast]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrew : ∀ y : Fin d → ℤ,
        pointSlope d ρ s y = (b * (a ^ (d + 2))⁻¹) * Real.exp (-(‖y‖ / (2 * b))) := fun y => by
      unfold pointSlope; rw [ha_pow2]
    calc ∑ y ∈ X, pointSlope d ρ s y
        = ∑ y ∈ X, (b * (a ^ (d + 2))⁻¹) * Real.exp (-(‖y‖ / (2 * b))) :=
          Finset.sum_congr rfl fun y _ => hrew y
      _ = (b * (a ^ (d + 2))⁻¹) * ∑ y ∈ X, Real.exp (-(‖y‖ / (2 * b))) := by
          rw [← Finset.mul_sum]
      _ ≤ (b * (a ^ (d + 2))⁻¹) * (K1 * (2 * b) ^ d) := by gcongr; exact hE (2 * b) X h2b1
      _ = (K1 * 2 ^ d) * (b / a) ^ (d + 2) * b⁻¹ := by
          rw [mul_pow, div_pow]
          have hb2 : b ^ (d + 2) = b ^ d * b * b := by ring
          rw [hb2]
          field_simp <;> ring
      _ ≤ K * (b / a) ^ (d + 2) * b⁻¹ := by gcongr
  · have hrew : ∀ y : Fin d → ℤ,
        pointValue d ρ s y = (a ^ d)⁻¹ * Real.exp (-(‖y‖ / (2 * b))) := fun y => by
      unfold pointValue; rw [ha_pow0]
    calc ∑ y ∈ X, pointValue d ρ s y
        = ∑ y ∈ X, (a ^ d)⁻¹ * Real.exp (-(‖y‖ / (2 * b))) :=
          Finset.sum_congr rfl fun y _ => hrew y
      _ = (a ^ d)⁻¹ * ∑ y ∈ X, Real.exp (-(‖y‖ / (2 * b))) := by rw [← Finset.mul_sum]
      _ ≤ (a ^ d)⁻¹ * (K1 * (2 * b) ^ d) := by gcongr; exact hE (2 * b) X h2b1
      _ = (K1 * 2 ^ d) * (b / a) ^ d := by rw [mul_pow, div_pow]; field_simp <;> ring
      _ ≤ K * (b / a) ^ d := by gcongr
  · have hrew : ∀ y : Fin d → ℤ,
        pointSlope d ρ s y ^ 2 = (b ^ 2 * ((a ^ (d + 2))⁻¹) ^ 2) * Real.exp (-(‖y‖ / b)) := fun y => by
      unfold pointSlope
      change (b * (1 + s) ^ (-((d : ℝ) + 2) / 2) * Real.exp (-(‖y‖ / (2 * b)))) ^ 2 = _
      rw [ha_pow2, mul_pow, mul_pow]
      have hexp2 : Real.exp (-(‖y‖ / (2 * b))) ^ 2 = Real.exp (-(‖y‖ / b)) := by
        rw [sq, ← Real.exp_add]
        congr 1; field_simp <;> ring
      rw [hexp2]
    calc ∑ y ∈ X, pointSlope d ρ s y ^ 2
        = ∑ y ∈ X, (b ^ 2 * ((a ^ (d + 2))⁻¹) ^ 2) * Real.exp (-(‖y‖ / b)) :=
          Finset.sum_congr rfl fun y _ => hrew y
      _ = (b ^ 2 * ((a ^ (d + 2))⁻¹) ^ 2) * ∑ y ∈ X, Real.exp (-(‖y‖ / b)) := by
          rw [← Finset.mul_sum]
      _ ≤ (b ^ 2 * ((a ^ (d + 2))⁻¹) ^ 2) * (K1 * b ^ d) := by gcongr; exact hE b X hb1
      _ = K1 * b ^ (d + 2) * ((a ^ (d + 2))⁻¹) ^ 2 := by
          have hb2 : b ^ (d + 2) = b ^ 2 * b ^ d := by ring
          rw [hb2]; ring
      _ ≤ K * (ρ * a) ^ (d + 2) * ((a ^ (d + 2))⁻¹) ^ 2 := by gcongr
      _ = K * ρ ^ (d + 2) * (a ^ (d + 2))⁻¹ := by rw [mul_pow]; field_simp <;> ring
      _ = K * ρ ^ (d + 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2) := by rw [ha_pow2]
  · set C : ℝ := b * (a ^ (d + 2))⁻¹ * (2 * b) ^ (d + 1)
    have hC0 : 0 ≤ C := by simp only [C]; positivity
    have hrew : ∀ y : Fin d → ℤ, pointSlope d ρ s y = C * Sums.pointW (2 * b) y := fun y => by
      unfold pointSlope Sums.pointW
      change b * (1 + s) ^ (-((d : ℝ) + 2) / 2) * Real.exp (-(‖y‖ / (2 * b))) = _
      rw [ha_pow2]
      simp only [C]
      have hcancel : (2 * b) ^ (d + 1) * (2 * b) ^ (-(d : ℝ) - 1) = 1 := by
        rw [← Real.rpow_natCast (2 * b) (d + 1), ← Real.rpow_add h2b0]
        have : ((d + 1 : ℕ) : ℝ) + (-(d : ℝ) - 1) = 0 := by push_cast; ring
        rw [this, Real.rpow_zero]
      calc b * (a ^ (d + 2))⁻¹ * Real.exp (-(‖y‖ / (2 * b)))
          = b * (a ^ (d + 2))⁻¹ * ((2 * b) ^ (d + 1) * (2 * b) ^ (-(d : ℝ) - 1)) *
              Real.exp (-(‖y‖ / (2 * b))) := by rw [hcancel, mul_one]
        _ = b * (a ^ (d + 2))⁻¹ * (2 * b) ^ (d + 1) *
              ((2 * b) ^ (-(d : ℝ) - 1) * Real.exp (-(‖y‖ / (2 * b)))) := by ring
    have hdouble :
        ∑ y ∈ X, ∑ y' ∈ X, pointSlope d ρ s y * pointSlope d ρ s y' * kern y y' =
        C ^ 2 * ∑ y ∈ X, ∑ y' ∈ X,
          Sums.pointW (2 * b) y * Sums.pointW (2 * b) y' * (1 + ‖y - y'‖) ^ (2 - (d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y' _
      rw [hrew y, hrew y']; unfold kern; ring
    have h2b_rpow : (2 * b) ^ (-(d : ℝ)) = ((2 * b) ^ d)⁻¹ := by
      rw [Real.rpow_neg h2b0.le, Real.rpow_natCast]
    calc ∑ y ∈ X, ∑ y' ∈ X, pointSlope d ρ s y * pointSlope d ρ s y' * kern y y'
        = C ^ 2 * ∑ y ∈ X, ∑ y' ∈ X,
            Sums.pointW (2 * b) y * Sums.pointW (2 * b) y' * (1 + ‖y - y'‖) ^ (2 - (d : ℝ)) :=
          hdouble
      _ ≤ C ^ 2 * (K2 * (2 * b) ^ (-(d : ℝ))) := by gcongr; exact hW2 (2 * b) X h2b1
      _ = (K2 * 2 ^ (d + 2)) * b ^ (d + 4) * ((a ^ (d + 2))⁻¹) ^ 2 := by
          rw [h2b_rpow]; simp only [C]
          rw [mul_pow, mul_pow, mul_pow, mul_pow]
          have h21 : (2 : ℝ) ^ (d + 1) = 2 ^ d * 2 := by ring
          have h22 : (2 : ℝ) ^ (d + 2) = 2 ^ d * 4 := by ring
          have hb1' : b ^ (d + 1) = b ^ d * b := by ring
          have hb4 : b ^ (d + 4) = b ^ d * b ^ 4 := by ring
          rw [h21, h22, hb1', hb4]
          field_simp <;> ring
      _ ≤ K * (ρ * a) ^ (d + 4) * ((a ^ (d + 2))⁻¹) ^ 2 := by gcongr
      _ = K * ρ ^ (d + 4) * (a ^ d)⁻¹ := by
          rw [mul_pow]
          have ha4 : a ^ (d + 4) = a ^ d * a ^ 4 := by ring
          have ha2 : a ^ (d + 2) = a ^ d * a ^ 2 := by ring
          rw [ha4, ha2]
          field_simp <;> ring
      _ = K * ρ ^ (d + 4) * (1 + s) ^ (-(d : ℝ) / 2) := by rw [ha_pow0]

/-- For late times the point part is not larger than the part of the later periods. -/
theorem point_late (hd : 3 ≤ d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (β ρ s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 1 ≤ ρ →
    ρ ^ 2 ≤ β → β / 8 ≤ s → s ≤ β →
    pointSlope d ρ s y ≤ K * Sums.smoothW β y ∧ pointValue d ρ s y ≤ K * Sums.smoothG β y := by
  set C1 : ℝ := Real.exp (1 / 4) * 4 ^ (d - 1) * ((d - 1).factorial : ℝ)
  set C2 : ℝ := Real.exp (1 / 4) * 4 ^ (d - 2) * ((d - 2).factorial : ℝ)
  have hC1 : 0 ≤ C1 := by simp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by simp only [C2]; positivity
  set K : ℝ := max 1 (max (2 * 3 ^ (d + 2) * C1) (3 ^ d * C2))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_W : 2 * 3 ^ (d + 2) * C1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_G : 3 ^ d * C2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK1, fun β ρ s y hβ hρ hρβ hs1 hs2 => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hs1_pos : 0 < 1 + s := by linarith
  set r : ℝ := Real.sqrt β
  have hr0 : 0 < r := Real.sqrt_pos.mpr hβ0
  have hr2 : r ^ 2 = β := Real.sq_sqrt hβ0.le
  set a : ℝ := Real.sqrt (1 + s)
  have ha0 : 0 < a := Real.sqrt_pos.mpr hs1_pos
  set b : ℝ := wide ρ s
  have hb0 : 0 < b := by linarith [one_le_wide (s := s) hρ]
  have hr_le_a : r / 3 ≤ a := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, hr2]
    linarith
  have ha_le_2r : a ≤ 2 * r :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, hr2]; linarith⟩
  have hρ_le_r : ρ ≤ r := Real.le_sqrt_of_sq_le hρβ
  have hb_le_2r : b ≤ 2 * r := max_le ha_le_2r (by linarith)
  set x : ℝ := ‖y‖ / r
  have hx : 0 ≤ x := by positivity
  have hexp_le : Real.exp (-(‖y‖ / (2 * b))) ≤ Real.exp (-(x / 4)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hx4 : x / 4 = ‖y‖ / (4 * r) := by simp only [x]; rw [div_div, mul_comm r 4]
    rw [hx4]
    exact div_le_div_of_nonneg_left (norm_nonneg y) (by positivity) (by linarith)
  have ha_pow2 : (1 + s) ^ (-((d : ℝ) + 2) / 2) = (a ^ (d + 2))⁻¹ := by
    rw [rpow_eq_sqrt_rpow hs1_pos.le]
    change a ^ (2 * (-((d : ℝ) + 2) / 2)) = (a ^ (d + 2))⁻¹
    have hexp : 2 * (-((d : ℝ) + 2) / 2) = -(((d + 2 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg ha0.le, Real.rpow_natCast]
  have ha_pow0 : (1 + s) ^ (-(d : ℝ) / 2) = (a ^ d)⁻¹ := by
    rw [rpow_eq_sqrt_rpow hs1_pos.le]
    change a ^ (2 * (-(d : ℝ) / 2)) = (a ^ d)⁻¹
    have hexp : 2 * (-(d : ℝ) / 2) = -((d : ℝ)) := by ring
    rw [hexp, Real.rpow_neg ha0.le, Real.rpow_natCast]
  have hsum_r : Real.sqrt β + ‖y‖ = r * (1 + x) := by
    change r + ‖y‖ = r * (1 + ‖y‖ / r)
    field_simp <;> ring
  have hW_eq : Sums.smoothW β y = (r ^ (d + 1))⁻¹ * ((1 + x) ^ (d - 1))⁻¹ := by
    unfold Sums.smoothW
    have hexp : 1 - (d : ℝ) = -((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
    rw [hsum_r, hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, ← hr2]
    have hpow_d : r ^ (d + 1) = r ^ 2 * r ^ (d - 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow_d, mul_inv_rev, mul_inv_rev]
    ring
  have hG_eq : Sums.smoothG β y = (r ^ d)⁻¹ * ((1 + x) ^ (d - 2))⁻¹ := by
    unfold Sums.smoothG
    have hexp : 2 - (d : ℝ) = -((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
    rw [hsum_r, hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, ← hr2]
    have hpow_d : r ^ d = r ^ 2 * r ^ (d - 2) := by rw [← pow_add]; congr 1; omega
    rw [hpow_d, mul_inv_rev, mul_inv_rev]
    ring
  constructor
  · have hpe1 : Real.exp (-(x / 4)) ≤ C1 * ((1 + x) ^ (d - 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (1 + x) ^ (d - 1)), mul_comm]
      exact poly_exp_le (d - 1) hx
    have ha_inv : (a ^ (d + 2))⁻¹ ≤ 3 ^ (d + 2) * (r ^ (d + 2))⁻¹ := by
      have h1 : (r / 3) ^ (d + 2) ≤ a ^ (d + 2) := by gcongr
      calc (a ^ (d + 2))⁻¹ ≤ ((r / 3) ^ (d + 2))⁻¹ := by gcongr
        _ = 3 ^ (d + 2) * (r ^ (d + 2))⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
    have hba_bound : b * (a ^ (d + 2))⁻¹ ≤ 2 * 3 ^ (d + 2) * (r ^ (d + 1))⁻¹ := by
      calc b * (a ^ (d + 2))⁻¹
          ≤ (2 * r) * (3 ^ (d + 2) * (r ^ (d + 2))⁻¹) := by gcongr
        _ = 2 * 3 ^ (d + 2) * (r * (r ^ (d + 2))⁻¹) := by ring
        _ = 2 * 3 ^ (d + 2) * (r ^ (d + 1))⁻¹ := by
            congr 1
            rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    rw [hW_eq]
    calc pointSlope d ρ s y
        = b * (a ^ (d + 2))⁻¹ * Real.exp (-(‖y‖ / (2 * b))) := by unfold pointSlope; rw [ha_pow2]
      _ ≤ (2 * 3 ^ (d + 2) * (r ^ (d + 1))⁻¹) * (C1 * ((1 + x) ^ (d - 1))⁻¹) := by
          gcongr
          exact hexp_le.trans hpe1
      _ = (2 * 3 ^ (d + 2) * C1) * ((r ^ (d + 1))⁻¹ * ((1 + x) ^ (d - 1))⁻¹) := by ring
      _ ≤ K * ((r ^ (d + 1))⁻¹ * ((1 + x) ^ (d - 1))⁻¹) := by gcongr
  · have hpe2 : Real.exp (-(x / 4)) ≤ C2 * ((1 + x) ^ (d - 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (1 + x) ^ (d - 2)), mul_comm]
      exact poly_exp_le (d - 2) hx
    have ha_inv : (a ^ d)⁻¹ ≤ 3 ^ d * (r ^ d)⁻¹ := by
      have h1 : (r / 3) ^ d ≤ a ^ d := by gcongr
      calc (a ^ d)⁻¹ ≤ ((r / 3) ^ d)⁻¹ := by gcongr
        _ = 3 ^ d * (r ^ d)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
    rw [hG_eq]
    calc pointValue d ρ s y
        = (a ^ d)⁻¹ * Real.exp (-(‖y‖ / (2 * b))) := by unfold pointValue; rw [ha_pow0]
      _ ≤ (3 ^ d * (r ^ d)⁻¹) * (C2 * ((1 + x) ^ (d - 2))⁻¹) := by
          gcongr
          exact hexp_le.trans hpe2
      _ = (3 ^ d * C2) * ((r ^ d)⁻¹ * ((1 + x) ^ (d - 2))⁻¹) := by ring
      _ ≤ K * ((r ^ d)⁻¹ * ((1 + x) ^ (d - 2))⁻¹) := by gcongr

/-- The sums over the blocks: `m` blocks of the length `T`. -/
theorem block_sums (hd : 3 ≤ d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (ρ T : ℝ) (m : ℕ), 1 ≤ T → T ≤ ρ →
    ∑ j ∈ Finset.range m, T * ((wide ρ (j * T) / Real.sqrt (1 + j * T)) ^ (d + 2) *
      (wide ρ (j * T))⁻¹) ≤ K * (Real.sqrt (m * T) + ρ ^ (d + 4)) ∧
    ∑ j ∈ Finset.range m, T * (wide ρ (j * T) / Real.sqrt (1 + j * T)) ^ d ≤
      K * (m * T + ρ ^ (d + 3)) ∧
    ∀ j₀ : ℕ, 1 ≤ j₀ → ∑ j ∈ Finset.range m, (if j₀ ≤ j then (1 + j * T) ^ (-((d : ℝ) + 2) / 2)
      else 0) ≤ K * (j₀ * T) ^ (-(d : ℝ) / 2) := by
  refine ⟨3, by norm_num, fun ρ T m hT hTρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set M : ℕ := ⌊ρ ^ 2 / T⌋₊ + 1
  have hMT : (M : ℝ) * T ≤ 2 * ρ ^ 2 := by
    have hfl : (⌊ρ ^ 2 / T⌋₊ : ℝ) ≤ ρ ^ 2 / T := Nat.floor_le (by positivity)
    have hM_le : (M : ℝ) ≤ ρ ^ 2 / T + 1 := by simp only [M]; push_cast; linarith
    have h1 : (M : ℝ) * T ≤ (ρ ^ 2 / T + 1) * T := mul_le_mul_of_nonneg_right hM_le hT0.le
    have h2 : (ρ ^ 2 / T + 1) * T = ρ ^ 2 + T := by field_simp <;> ring
    nlinarith
  have hcard_lt : ((Finset.range m).filter (· < M)).card ≤ M := by
    have hsub : (Finset.range m).filter (· < M) ⊆ Finset.range M := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hsum_early : ∀ c : ℝ, 0 ≤ c →
      ∑ j ∈ Finset.range m, (if j < M then c else 0) ≤ (M : ℝ) * c := fun c hc => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_lt) hc
  have hlate : ∀ j : ℕ, M ≤ j → ρ ≤ Real.sqrt (1 + (j : ℝ) * T) := fun j hj => by
    have hM_gt : ρ ^ 2 / T < (M : ℝ) := by
      simp only [M]; push_cast; exact Nat.lt_floor_add_one (ρ ^ 2 / T)
    have hj_gt : ρ ^ 2 / T < (j : ℝ) := hM_gt.trans_le (Nat.cast_le.mpr hj)
    have hjT : ρ ^ 2 < (j : ℝ) * T := (div_lt_iff₀ hT0).mp hj_gt
    exact Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hterm1 : ∀ j ∈ Finset.range m,
        T * ((wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ (d + 2) *
          (wide ρ ((j : ℝ) * T))⁻¹) ≤
        T / Real.sqrt (1 + (j : ℝ) * T) + if j < M then T * ρ ^ (d + 1) else 0 := by
      intro j _
      have hsj : 0 ≤ (j : ℝ) * T := by positivity
      have ha1 : 1 ≤ Real.sqrt (1 + (j : ℝ) * T) := one_le_sqrt_one_add hsj
      have ha0 : 0 < Real.sqrt (1 + (j : ℝ) * T) := by linarith
      by_cases hρa : ρ ≤ Real.sqrt (1 + (j : ℝ) * T)
      · have hb : wide ρ ((j : ℝ) * T) = Real.sqrt (1 + (j : ℝ) * T) := max_eq_left hρa
        rw [hb, div_self ha0.ne', one_pow, one_mul, ← div_eq_mul_inv]
        have hnn : 0 ≤ (if j < M then T * ρ ^ (d + 1) else 0) := by split_ifs <;> positivity
        linarith
      · push_neg at hρa
        have hjM : j < M := by
          by_contra h
          push_neg at h
          linarith [hlate j h]
        have hb : wide ρ ((j : ℝ) * T) = ρ := max_eq_right hρa.le
        rw [hb, if_pos hjM]
        have hdiv : ρ / Real.sqrt (1 + (j : ℝ) * T) ≤ ρ := div_le_self hρ0.le ha1
        have h1 : T * ((ρ / Real.sqrt (1 + (j : ℝ) * T)) ^ (d + 2) * ρ⁻¹) ≤
            T * (ρ ^ (d + 2) * ρ⁻¹) := by gcongr
        have h2 : T * (ρ ^ (d + 2) * ρ⁻¹) = T * ρ ^ (d + 1) := by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one]
        have hnn : 0 ≤ T / Real.sqrt (1 + (j : ℝ) * T) := by positivity
        linarith
    calc ∑ j ∈ Finset.range m, T * ((wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ (d + 2) *
            (wide ρ ((j : ℝ) * T))⁻¹)
        ≤ ∑ j ∈ Finset.range m,
            (T / Real.sqrt (1 + (j : ℝ) * T) + if j < M then T * ρ ^ (d + 1) else 0) :=
          Finset.sum_le_sum hterm1
      _ = ∑ j ∈ Finset.range m, T / Real.sqrt (1 + (j : ℝ) * T) +
            ∑ j ∈ Finset.range m, if j < M then T * ρ ^ (d + 1) else 0 := Finset.sum_add_distrib
      _ ≤ (T + 3 * Real.sqrt ((m : ℝ) * T)) + (M : ℝ) * (T * ρ ^ (d + 1)) :=
          add_le_add (sum_inv_sqrt_le T hT0.le m) (hsum_early _ (by positivity))
      _ = T + 3 * Real.sqrt ((m : ℝ) * T) + ((M : ℝ) * T) * ρ ^ (d + 1) := by ring
      _ ≤ T + 3 * Real.sqrt ((m : ℝ) * T) + (2 * ρ ^ 2) * ρ ^ (d + 1) := by gcongr
      _ = T + 3 * Real.sqrt ((m : ℝ) * T) + 2 * ρ ^ (d + 3) := by
          have : ρ ^ 2 * ρ ^ (d + 1) = ρ ^ (d + 3) := by rw [← pow_add]; congr 1; omega
          linarith
      _ ≤ 3 * (Real.sqrt ((m : ℝ) * T) + ρ ^ (d + 4)) := by
          have h1ρ : (1 : ℝ) ≤ ρ ^ (d + 3) := by
            calc (1 : ℝ) = 1 ^ (d + 3) := (one_pow _).symm
              _ ≤ ρ ^ (d + 3) := by gcongr
          have hρ_le : ρ ^ (d + 3) ≤ ρ ^ (d + 4) := by
            have hpow : ρ ^ (d + 4) = ρ ^ (d + 3) * ρ := pow_succ ρ (d + 3)
            nlinarith [pow_nonneg hρ0.le (d + 3)]
          have hT_le : T ≤ ρ ^ (d + 4) := by
            have hpow : ρ ^ (d + 4) = ρ ^ (d + 3) * ρ := pow_succ ρ (d + 3)
            nlinarith
          linarith
  · have hterm2 : ∀ j ∈ Finset.range m,
        T * (wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ d ≤
        T + if j < M then T * ρ ^ d else 0 := by
      intro j _
      have hsj : 0 ≤ (j : ℝ) * T := by positivity
      have ha1 : 1 ≤ Real.sqrt (1 + (j : ℝ) * T) := one_le_sqrt_one_add hsj
      have ha0 : 0 < Real.sqrt (1 + (j : ℝ) * T) := by linarith
      by_cases hρa : ρ ≤ Real.sqrt (1 + (j : ℝ) * T)
      · have hb : wide ρ ((j : ℝ) * T) = Real.sqrt (1 + (j : ℝ) * T) := max_eq_left hρa
        rw [hb, div_self ha0.ne', one_pow, mul_one]
        have hnn : 0 ≤ (if j < M then T * ρ ^ d else 0) := by split_ifs <;> positivity
        linarith
      · push_neg at hρa
        have hjM : j < M := by
          by_contra h
          push_neg at h
          linarith [hlate j h]
        have hb : wide ρ ((j : ℝ) * T) = ρ := max_eq_right hρa.le
        rw [hb, if_pos hjM]
        have hdiv : ρ / Real.sqrt (1 + (j : ℝ) * T) ≤ ρ := div_le_self hρ0.le ha1
        have h1 : T * (ρ / Real.sqrt (1 + (j : ℝ) * T)) ^ d ≤ T * ρ ^ d := by gcongr
        linarith
    calc ∑ j ∈ Finset.range m, T * (wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ d
        ≤ ∑ j ∈ Finset.range m, (T + if j < M then T * ρ ^ d else 0) := Finset.sum_le_sum hterm2
      _ = ∑ _j ∈ Finset.range m, T + ∑ j ∈ Finset.range m, if j < M then T * ρ ^ d else 0 :=
          Finset.sum_add_distrib
      _ ≤ (m : ℝ) * T + (M : ℝ) * (T * ρ ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          gcongr
          exact hsum_early _ (by positivity)
      _ = (m : ℝ) * T + ((M : ℝ) * T) * ρ ^ d := by ring
      _ ≤ (m : ℝ) * T + (2 * ρ ^ 2) * ρ ^ d := by gcongr
      _ = (m : ℝ) * T + 2 * ρ ^ (d + 2) := by
          have : ρ ^ 2 * ρ ^ d = ρ ^ (d + 2) := by rw [← pow_add]; congr 1; omega
          linarith
      _ ≤ 3 * ((m : ℝ) * T + ρ ^ (d + 3)) := by
          have hρnn : 0 ≤ ρ ^ (d + 2) := pow_nonneg hρ0.le (d + 2)
          have hρ_le : ρ ^ (d + 2) ≤ ρ ^ (d + 3) := by
            have hpow : ρ ^ (d + 3) = ρ ^ (d + 2) * ρ := pow_succ ρ (d + 2)
            nlinarith
          have hmT : 0 ≤ (m : ℝ) * T := by positivity
          linarith
  · intro j₀ hj₀
    have hj₀0 : (0 : ℝ) < (j₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp : (1 : ℝ) ≤ (d : ℝ) / 2 := by linarith
    have hterm3 : ∀ j ∈ Finset.range m,
        (if j₀ ≤ j then (1 + (j : ℝ) * T) ^ (-((d : ℝ) + 2) / 2) else 0) ≤
        T ^ (-((d : ℝ) + 2) / 2) * (if j₀ ≤ j then (j : ℝ) ^ (-((d : ℝ) / 2 + 1)) else 0) := by
      intro j _
      split_ifs with hjj
      · have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have hexp_eq : -((d : ℝ) + 2) / 2 = -((d : ℝ) / 2 + 1) := by ring
        rw [← hexp_eq, ← Real.mul_rpow hT0.le hj0.le, mul_comm T (j : ℝ)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      · simp
    calc ∑ j ∈ Finset.range m, (if j₀ ≤ j then (1 + (j : ℝ) * T) ^ (-((d : ℝ) + 2) / 2) else 0)
        ≤ ∑ j ∈ Finset.range m,
            T ^ (-((d : ℝ) + 2) / 2) * (if j₀ ≤ j then (j : ℝ) ^ (-((d : ℝ) / 2 + 1)) else 0) :=
          Finset.sum_le_sum hterm3
      _ = T ^ (-((d : ℝ) + 2) / 2) *
            ∑ j ∈ Finset.range m, (if j₀ ≤ j then (j : ℝ) ^ (-((d : ℝ) / 2 + 1)) else 0) := by
          rw [← Finset.mul_sum]
      _ ≤ T ^ (-((d : ℝ) + 2) / 2) * (2 * (j₀ : ℝ) ^ (-((d : ℝ) / 2))) := by
          gcongr
          exact sum_rpow_tail_le m j₀ hj₀ hp
      _ = 2 * (T ^ (-1 : ℝ) * (T ^ (-(d : ℝ) / 2) * (j₀ : ℝ) ^ (-(d : ℝ) / 2))) := by
          have hTsplit : T ^ (-((d : ℝ) + 2) / 2) = T ^ (-1 : ℝ) * T ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_add hT0]; congr 1; ring
          have hneg : -((d : ℝ) / 2) = -(d : ℝ) / 2 := by ring
          rw [hTsplit, hneg]; ring
      _ = 2 * (T⁻¹ * ((j₀ : ℝ) * T) ^ (-(d : ℝ) / 2)) := by
          rw [Real.rpow_neg_one, ← Real.mul_rpow hT0.le hj₀0.le, mul_comm T (j₀ : ℝ)]
      _ ≤ 2 * (1 * ((j₀ : ℝ) * T) ^ (-(d : ℝ) / 2)) := by
          gcongr
          rw [← one_div, div_le_one hT0]; exact hT
      _ ≤ 3 * ((j₀ : ℝ) * T) ^ (-(d : ℝ) / 2) := by
          rw [one_mul]
          have : 0 ≤ ((j₀ : ℝ) * T) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
          linarith

end HeisenbergDyson
