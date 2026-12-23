-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Dir

@[expose] public section

/-!
# The sum over the tree of intervals

A period of `2 ^ K` blocks is halved `K` times. The pair of neighboring intervals of `2 ^ q` blocks
that starts at the block `j` costs `nodeSize`; the sum over all pairs is smaller than the correction.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The weight of a position that is not close to the end of the period. -/
def gate (β T : ℝ) (j τ : ℕ) : ℝ :=
  if Real.sqrt β ≤ (max j τ : ℕ) * T then ((max j τ : ℕ) * T) ^ (-(5 / 4 : ℝ)) else 0

/-- The mass of the point part for a position close to the end of the period. -/
def early (d : ℕ) (β T ρ : ℝ) (j τ : ℕ) : ℝ :=
  if (max j τ : ℕ) * T < Real.sqrt β then ∑ i ∈ Finset.range τ, massSize d β T ρ (j + i) else 0

/-- The size of one pair of intervals of `τ` blocks. The first one starts at the block `j`, and `j'`
blocks follow after the second one. -/
def nodeSize (d : ℕ) (β T ρ : ℝ) (τ j j' : ℕ) : ℝ :=
  τ * small d β T +
    τ * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) * (gate β T j τ + gate β T j' τ) +
      τ * (T * β ^ (-((d : ℝ) + 1) / 2)) * (early d β T ρ j τ + early d β T ρ j' τ)

private lemma deltaExp_eq (hd : 3 ≤ d) : deltaExp d = 1 / (100 * (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := by omega
    exact_mod_cast this.ne'
  unfold deltaExp
  try push_cast
  field_simp
  all_goals ring

private lemma deltaExp_pos (hd : 3 ≤ d) : 0 < deltaExp d := by
  rw [deltaExp_eq hd]
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

private lemma deltaExp_le (hd : 3 ≤ d) : deltaExp d ≤ 1 / 300 := by
  rw [deltaExp_eq hd]
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < 100 * (d : ℝ) := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hmul : (1 / (100 * (d : ℝ))) * (100 * (d : ℝ)) ≤ (1 / 300 : ℝ) * (100 * (d : ℝ)) := by
    have h1 : (1 / (100 * (d : ℝ))) * (100 * (d : ℝ)) = 1 := by
      field_simp
      all_goals ring
    rw [h1]
    linarith
  exact le_of_mul_le_mul_right hmul hd0

private lemma rpow_mul_le {β e₁ e₂ e₃ : ℝ} (hβ : 1 ≤ β) (he : e₁ + e₂ ≤ e₃) :
    β ^ e₁ * β ^ e₂ ≤ β ^ e₃ := by
  rw [← Real.rpow_add (by linarith : (0 : ℝ) < β)]
  exact Real.rpow_le_rpow_of_exponent_le hβ he

private lemma inv_le_inv_of_pos_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hmul : b⁻¹ * (a * b) ≤ a⁻¹ * (a * b) := by
    have h1 : b⁻¹ * (a * b) = a := by
      have : b ≠ 0 := hb.ne'
      field_simp
      all_goals ring
    have h2 : a⁻¹ * (a * b) = b := by
      have : a ≠ 0 := ha.ne'
      field_simp
      all_goals ring
    rw [h1, h2]
    exact hab
  exact le_of_mul_le_mul_right hmul (mul_pos ha hb)

private lemma rpow_le_rpow_neg {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    y ^ (-p) ≤ x ^ (-p) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg hx.le]
  exact inv_le_inv_of_pos_le (Real.rpow_pos_of_pos hx p) (Real.rpow_le_rpow hx.le hxy hp)

private lemma pow_le_pow_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) n)

private lemma T_pow_le (hd : 3 ≤ d) {β T : ℝ} (hβ : 1 ≤ β) (hT0 : 0 ≤ T)
    (hT : T ≤ 2 * β ^ deltaExp d) :
    T ^ (d + 4) ≤ (2 : ℝ) ^ (d + 4) * β ^ ((7 : ℝ) / 300) := by
  have hβ0 : 0 ≤ β := by linarith
  have hexp : deltaExp d * ((d + 4 : ℕ) : ℝ) ≤ 7 / 300 := by
    rw [deltaExp_eq hd]
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < 100 * (d : ℝ) := by linarith
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    have hmul : (1 / (100 * (d : ℝ)) * ((d + 4 : ℕ) : ℝ)) * (100 * (d : ℝ)) ≤
        (7 / 300 : ℝ) * (100 * (d : ℝ)) := by
      have h1 : (1 / (100 * (d : ℝ)) * ((d + 4 : ℕ) : ℝ)) * (100 * (d : ℝ)) = (d : ℝ) + 4 := by
        push_cast
        field_simp
        all_goals ring
      rw [h1]
      linarith
    exact le_of_mul_le_mul_right hmul hd0
  calc T ^ (d + 4)
      ≤ (2 * β ^ deltaExp d) ^ (d + 4) := pow_le_pow_of_nonneg hT0 hT (d + 4)
    _ = (2 : ℝ) ^ (d + 4) * (β ^ deltaExp d) ^ (d + 4) := mul_pow _ _ _
    _ = (2 : ℝ) ^ (d + 4) * β ^ (deltaExp d * ((d + 4 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (β ^ deltaExp d) (d + 4), ← Real.rpow_mul hβ0]
    _ ≤ (2 : ℝ) ^ (d + 4) * β ^ ((7 : ℝ) / 300) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hβ hexp

private lemma two_pow_split {q K : ℕ} (hq : q < K) :
    2 ^ K = 2 ^ q * (2 * 2 ^ (K - 1 - q)) := by
  have h1 : K = q + (1 + (K - 1 - q)) := by omega
  conv_lhs => rw [h1]
  rw [pow_add, pow_add, pow_one]

private lemma reflect_index {q K i : ℕ} (hq : q < K) (hi : i < 2 ^ (K - 1 - q)) :
    2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q = 2 ^ q * (2 * (2 ^ (K - 1 - q) - 1 - i)) := by
  rw [two_pow_split hq, Nat.sub_sub]
  apply Nat.sub_eq_of_eq_add
  have hN : 2 * (2 ^ (K - 1 - q) - 1 - i) + (2 * i + 2) = 2 * 2 ^ (K - 1 - q) := by omega
  calc 2 ^ q * (2 * 2 ^ (K - 1 - q))
      = 2 ^ q * (2 * (2 ^ (K - 1 - q) - 1 - i) + (2 * i + 2)) := by rw [hN]
    _ = 2 ^ q * (2 * (2 ^ (K - 1 - q) - 1 - i)) + (2 ^ q * (2 * i) + 2 * 2 ^ q) := by ring

private lemma sum_reflect_index {q K : ℕ} (hq : q < K) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 ^ (K - 1 - q)), f (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) =
      ∑ i ∈ Finset.range (2 ^ (K - 1 - q)), f (2 ^ q * (2 * i)) := by
  calc ∑ i ∈ Finset.range (2 ^ (K - 1 - q)), f (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q)
      = ∑ i ∈ Finset.range (2 ^ (K - 1 - q)), f (2 ^ q * (2 * (2 ^ (K - 1 - q) - 1 - i))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [reflect_index hq (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range (2 ^ (K - 1 - q)), f (2 ^ q * (2 * i)) :=
        Finset.sum_range_reflect (fun i => f (2 ^ q * (2 * i))) (2 ^ (K - 1 - q))

private lemma inner_sum_eq {β T ρ : ℝ} {q K : ℕ} (hq : q < K) :
    ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        nodeSize d β T ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) =
      (∑ _i ∈ Finset.range (2 ^ (K - 1 - q)), ((2 ^ q : ℕ) : ℝ) * small d β T) +
      2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
        (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q)) +
      2 * β ^ (-((d : ℝ) + 1) / 2) *
        (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q)) := by
  simp only [nodeSize, Finset.sum_add_distrib]
  have hgate :
      ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        ((2 ^ q : ℕ) : ℝ) * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
          (gate β T (2 ^ q * (2 * i)) (2 ^ q) +
            gate β T (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q)) =
      2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
        ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q) := by
    calc ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
            (gate β T (2 ^ q * (2 * i)) (2 ^ q) +
              gate β T (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q))
        = ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
            ((T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
              (((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q)) +
            (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
              (((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
            (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
              ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q)) +
          (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
            (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
              ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
            ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
              ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q) := by
          rw [sum_reflect_index hq (fun j => ((2 ^ q : ℕ) : ℝ) * gate β T j (2 ^ q))]
          ring
  have hearly :
      ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        ((2 ^ q : ℕ) : ℝ) * (T * β ^ (-((d : ℝ) + 1) / 2)) *
          (early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) +
            early d β T ρ (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q)) =
      2 * β ^ (-((d : ℝ) + 1) / 2) *
        ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) := by
    calc ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * (T * β ^ (-((d : ℝ) + 1) / 2)) *
            (early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) +
              early d β T ρ (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q))
        = ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
            (β ^ (-((d : ℝ) + 1) / 2) *
              (((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q)) +
            β ^ (-((d : ℝ) + 1) / 2) *
              (((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = β ^ (-((d : ℝ) + 1) / 2) *
            (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
              ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q)) +
          β ^ (-((d : ℝ) + 1) / 2) *
            (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
              ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 2 * β ^ (-((d : ℝ) + 1) / 2) *
            ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
              ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) := by
          rw [sum_reflect_index hq (fun j => ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ j (2 ^ q))]
          ring
  rw [hgate, hearly]

private lemma part1_eq {K q : ℕ} {β T : ℝ} (hβ : 1 ≤ β) (hK : (2 ^ K : ℕ) * T = β)
    (hq : q < K) :
    ∑ _i ∈ Finset.range (2 ^ (K - 1 - q)), ((2 ^ q : ℕ) : ℝ) * small d β T =
      β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) / 2 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, small]
  have hsplit : ((2 ^ K : ℕ) : ℝ) = ((2 ^ q : ℕ) : ℝ) * (2 * ((2 ^ (K - 1 - q) : ℕ) : ℝ)) := by
    simpa using congrArg (Nat.cast (R := ℝ)) (two_pow_split hq)
  have hβ0 : β ≠ 0 := by linarith
  have hmul : ((2 ^ (K - 1 - q) : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) * T = β / 2 := by
    have h1 : 2 * (((2 ^ (K - 1 - q) : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) * T) =
        ((2 ^ K : ℕ) : ℝ) * T := by
      rw [hsplit]; ring
    linarith [hK]
  have hdiv : (β / 2) / β = 1 / 2 := by
    field_simp
    all_goals ring
  calc ((2 ^ (K - 1 - q) : ℕ) : ℝ) *
        (((2 ^ q : ℕ) : ℝ) * (T / β * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)))
      = (((2 ^ (K - 1 - q) : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) * T) / β *
          β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by ring
    _ = (β / 2) / β * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by rw [hmul]
    _ = (1 / 2) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by rw [hdiv]
    _ = β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) / 2 := by ring

private lemma rpow_nine_eighths_step (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) ≤
      8 * (((n + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 2)
  have ha : 0 < a := Real.rpow_pos_of_pos hn1 _
  have hb : 0 < b := Real.rpow_pos_of_pos hn2 _
  have hab : a ≤ b := by
    apply Real.rpow_le_rpow hn1.le _ (by norm_num)
    exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have ha8 : a ^ 8 = ((n + 1 : ℕ) : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]
    have h1 : (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hb8 : b ^ 8 = ((n + 2 : ℕ) : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn2.le]
    have h1 : (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hdiff : b ^ 8 - a ^ 8 = 1 := by
    rw [hb8, ha8]; push_cast; ring
  have hsum_le : b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
      b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7 ≤ 8 * b ^ 7 := by
    have h1 : b ^ 6 * a ≤ b ^ 7 := by
      calc b ^ 6 * a ≤ b ^ 6 * b := mul_le_mul_of_nonneg_left hab (pow_nonneg hb.le 6)
        _ = b ^ 7 := by ring
    have h2 : b ^ 5 * a ^ 2 ≤ b ^ 7 := by
      calc b ^ 5 * a ^ 2 ≤ b ^ 5 * b ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_nonneg ha.le hab 2) (pow_nonneg hb.le 5)
        _ = b ^ 7 := by ring
    have h3 : b ^ 4 * a ^ 3 ≤ b ^ 7 := by
      calc b ^ 4 * a ^ 3 ≤ b ^ 4 * b ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_nonneg ha.le hab 3) (pow_nonneg hb.le 4)
        _ = b ^ 7 := by ring
    have h4 : b ^ 3 * a ^ 4 ≤ b ^ 7 := by
      calc b ^ 3 * a ^ 4 ≤ b ^ 3 * b ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_nonneg ha.le hab 4) (pow_nonneg hb.le 3)
        _ = b ^ 7 := by ring
    have h5 : b ^ 2 * a ^ 5 ≤ b ^ 7 := by
      calc b ^ 2 * a ^ 5 ≤ b ^ 2 * b ^ 5 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_nonneg ha.le hab 5) (pow_nonneg hb.le 2)
        _ = b ^ 7 := by ring
    have h6 : b * a ^ 6 ≤ b ^ 7 := by
      calc b * a ^ 6 ≤ b * b ^ 6 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_nonneg ha.le hab 6) hb.le
        _ = b ^ 7 := by ring
    have h7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_of_nonneg ha.le hab 7
    linarith
  have h1_le : 1 ≤ (b - a) * (8 * b ^ 7) := by
    calc (1 : ℝ) = b ^ 8 - a ^ 8 := hdiff.symm
      _ = (b - a) * (b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
            b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7) := by ring
      _ ≤ (b - a) * (8 * b ^ 7) := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hab)
  have hmul : a * b ≤ 8 * (b - a) * b ^ 9 := by
    have h2 : a * b ≤ b ^ 2 := by
      calc a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb.le
        _ = b ^ 2 := by ring
    have h3 : b ^ 2 ≤ 8 * (b - a) * b ^ 9 := by
      calc b ^ 2 = 1 * b ^ 2 := (one_mul _).symm
        _ ≤ ((b - a) * (8 * b ^ 7)) * b ^ 2 := mul_le_mul_of_nonneg_right h1_le (sq_nonneg b)
        _ = 8 * (b - a) * b ^ 9 := by ring
    exact le_trans h2 h3
  have hinv : (b ^ 9)⁻¹ ≤ 8 * (a⁻¹ - b⁻¹) := by
    have hpos : 0 < a * b * b ^ 9 := by positivity
    have hstep : (b ^ 9)⁻¹ * (a * b * b ^ 9) ≤ (8 * (a⁻¹ - b⁻¹)) * (a * b * b ^ 9) := by
      have hl : (b ^ 9)⁻¹ * (a * b * b ^ 9) = a * b := by
        have hb0 : b ≠ 0 := hb.ne'
        field_simp
        all_goals ring
      have hr : (8 * (a⁻¹ - b⁻¹)) * (a * b * b ^ 9) = 8 * (b - a) * b ^ 9 := by
        have ha0 : a ≠ 0 := ha.ne'
        have hb0 : b ≠ 0 := hb.ne'
        field_simp
        all_goals ring
      rw [hl, hr]
      exact hmul
    exact le_of_mul_le_mul_right hstep hpos
  have hblhs : ((n + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) = (b ^ 9)⁻¹ := by
    rw [Real.rpow_neg hn2.le]
    congr 1
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn2.le]
    have h1 : (1 / 8 : ℝ) * ((9 : ℕ) : ℝ) = (9 / 8 : ℝ) := by norm_num
    rw [h1]
  have harhs : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = a⁻¹ := Real.rpow_neg hn1.le (1 / 8 : ℝ)
  have hbrhs : ((n + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = b⁻¹ := Real.rpow_neg hn2.le (1 / 8 : ℝ)
  rw [hblhs, harhs, hbrhs]
  exact hinv

private lemma sum_shift2_nine_eighths_le (M : ℕ) :
    ∑ i ∈ Finset.range M, ((i + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) ≤
      8 * (1 - ((M + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_zero]
    have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = 1 := by simp
    rw [h1]
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := rpow_nine_eighths_step m
    have heq : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
    rw [heq]
    linarith

private lemma sum_ite_nine_eighths_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (if i = 0 then (1 : ℝ) else (i : ℝ) ^ (-(9 / 8 : ℝ))) ≤ 10 := by
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    norm_num
  | succ N₁ =>
    rw [Finset.sum_range_succ', if_pos rfl]
    have hcongr : ∑ k ∈ Finset.range N₁,
        (if k + 1 = 0 then (1 : ℝ) else ((k + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) =
        ∑ k ∈ Finset.range N₁, ((k + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) :=
      Finset.sum_congr rfl fun k _ => if_neg (by omega)
    rw [hcongr]
    cases N₁ with
    | zero =>
      rw [Finset.sum_range_zero]
      norm_num
    | succ M =>
      rw [Finset.sum_range_succ']
      have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) = 1 := by simp
      have heq : ∑ k ∈ Finset.range M, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) =
          ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := rfl
      rw [h1, heq]
      have hsum := sum_shift2_nine_eighths_le M
      have hpos : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith

private lemma gate_term_le {β T : ℝ} (hβ : 1 ≤ β) (hT : 1 ≤ T) {τ : ℕ} (hτ : 1 ≤ τ) (i : ℕ) :
    ((τ : ℕ) : ℝ) * gate β T (τ * (2 * i)) τ ≤
      β ^ (-(1 / 16 : ℝ)) * (if i = 0 then (1 : ℝ) else (i : ℝ) ^ (-(9 / 8 : ℝ))) := by
  unfold gate
  by_cases hge : Real.sqrt β ≤ ((max (τ * (2 * i)) τ : ℕ) : ℝ) * T
  · rw [if_pos hge]
    set x : ℝ := ((max (τ * (2 * i)) τ : ℕ) : ℝ) * T
    have hβ0 : 0 < β := by linarith
    have hsqrt_ge : 1 ≤ Real.sqrt β := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hβ
    have hsqrt_pos : 0 < Real.sqrt β := by linarith
    have hx_pos : 0 < x := lt_of_lt_of_le hsqrt_pos hge
    have hsplit_exp : x ^ (-(5 / 4 : ℝ)) = x ^ (-(1 / 8 : ℝ)) * x ^ (-(9 / 8 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      norm_num
    have hpartA : x ^ (-(1 / 8 : ℝ)) ≤ β ^ (-(1 / 16 : ℝ)) := by
      calc x ^ (-(1 / 8 : ℝ))
          ≤ (Real.sqrt β) ^ (-(1 / 8 : ℝ)) :=
            rpow_le_rpow_neg hsqrt_pos hge (by norm_num)
        _ = (β ^ (1 / 2 : ℝ)) ^ (-(1 / 8 : ℝ)) := by rw [Real.sqrt_eq_rpow]
        _ = β ^ ((1 / 2 : ℝ) * -(1 / 8 : ℝ)) := by rw [← Real.rpow_mul hβ0.le]
        _ = β ^ (-(1 / 16 : ℝ)) := by congr 1; norm_num
    have hτ_ge : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
    have hτ_prod : (τ : ℝ) * (τ : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 1 := by
      calc (τ : ℝ) * (τ : ℝ) ^ (-(9 / 8 : ℝ))
          = (τ : ℝ) ^ (1 : ℝ) * (τ : ℝ) ^ (-(9 / 8 : ℝ)) := by rw [Real.rpow_one]
        _ ≤ (τ : ℝ) ^ (0 : ℝ) := rpow_mul_le hτ_ge (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hpartB : (τ : ℝ) * x ^ (-(9 / 8 : ℝ)) ≤
        if i = 0 then (1 : ℝ) else (i : ℝ) ^ (-(9 / 8 : ℝ)) := by
      by_cases hi : i = 0
      · rw [if_pos hi]
        have hτx : (τ : ℝ) ≤ x := by
          have h1 : (τ : ℝ) ≤ ((max (τ * (2 * i)) τ : ℕ) : ℝ) := by
            exact_mod_cast le_max_right (τ * (2 * i)) τ
          calc (τ : ℝ) = (τ : ℝ) * 1 := (mul_one _).symm
            _ ≤ ((max (τ * (2 * i)) τ : ℕ) : ℝ) * T :=
                mul_le_mul h1 hT (by norm_num) (Nat.cast_nonneg _)
        calc (τ : ℝ) * x ^ (-(9 / 8 : ℝ))
            ≤ (τ : ℝ) * (τ : ℝ) ^ (-(9 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left (rpow_le_rpow_neg hτ_pos hτx (by norm_num)) hτ_pos.le
          _ ≤ 1 := hτ_prod
      · rw [if_neg hi]
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        have hτix : (τ : ℝ) * (i : ℝ) ≤ x := by
          have h1 : τ * i ≤ max (τ * (2 * i)) τ := by
            calc τ * i ≤ τ * (2 * i) := Nat.mul_le_mul_left τ (by omega)
              _ ≤ max (τ * (2 * i)) τ := le_max_left _ _
          have h2 : (τ : ℝ) * (i : ℝ) ≤ ((max (τ * (2 * i)) τ : ℕ) : ℝ) := by
            exact_mod_cast h1
          calc (τ : ℝ) * (i : ℝ) = ((τ : ℝ) * (i : ℝ)) * 1 := (mul_one _).symm
            _ ≤ ((max (τ * (2 * i)) τ : ℕ) : ℝ) * T :=
                mul_le_mul h2 hT (by norm_num) (Nat.cast_nonneg _)
        have hprod_pos : 0 < (τ : ℝ) * (i : ℝ) := mul_pos hτ_pos hi_pos
        calc (τ : ℝ) * x ^ (-(9 / 8 : ℝ))
            ≤ (τ : ℝ) * ((τ : ℝ) * (i : ℝ)) ^ (-(9 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left (rpow_le_rpow_neg hprod_pos hτix (by norm_num)) hτ_pos.le
          _ = ((τ : ℝ) * (τ : ℝ) ^ (-(9 / 8 : ℝ))) * (i : ℝ) ^ (-(9 / 8 : ℝ)) := by
              rw [Real.mul_rpow hτ_pos.le hi_pos.le]; ring
          _ ≤ 1 * (i : ℝ) ^ (-(9 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right hτ_prod (Real.rpow_nonneg hi_pos.le _)
          _ = (i : ℝ) ^ (-(9 / 8 : ℝ)) := one_mul _
    calc (τ : ℝ) * x ^ (-(5 / 4 : ℝ))
        = x ^ (-(1 / 8 : ℝ)) * ((τ : ℝ) * x ^ (-(9 / 8 : ℝ))) := by rw [hsplit_exp]; ring
      _ ≤ β ^ (-(1 / 16 : ℝ)) * (if i = 0 then (1 : ℝ) else (i : ℝ) ^ (-(9 / 8 : ℝ))) :=
          mul_le_mul hpartA hpartB (mul_nonneg hτ_pos.le (Real.rpow_nonneg hx_pos.le _))
            (Real.rpow_nonneg hβ0.le _)
  · rw [if_neg hge, mul_zero]
    have hβ0 : 0 ≤ β := by linarith
    refine mul_nonneg (Real.rpow_nonneg hβ0 _) ?_
    split_ifs
    · norm_num
    · exact Real.rpow_nonneg (Nat.cast_nonneg i) _

private lemma part2_le (hd : 3 ≤ d) {β T : ℝ} (hβ : 1 ≤ β) (hT1 : 1 ≤ T)
    (hT_le : T ≤ 2 * β ^ deltaExp d) (q N : ℕ) :
    2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
        (∑ i ∈ Finset.range N, ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q)) ≤
      (20 * (2 : ℝ) ^ (d + 4)) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
  have hβ0 : 0 < β := by linarith
  have hT0 : 0 < T := by linarith
  have hτ1 : 1 ≤ 2 ^ q := Nat.succ_le_of_lt (pow_pos (by omega : 0 < 2) q)
  have hgate_sum : ∑ i ∈ Finset.range N, ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q) ≤
      10 * β ^ (-(1 / 16 : ℝ)) := by
    calc ∑ i ∈ Finset.range N, ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q)
        ≤ ∑ i ∈ Finset.range N,
            β ^ (-(1 / 16 : ℝ)) * (if i = 0 then (1 : ℝ) else (i : ℝ) ^ (-(9 / 8 : ℝ))) :=
          Finset.sum_le_sum fun i _ => gate_term_le hβ hT1 hτ1 i
      _ = β ^ (-(1 / 16 : ℝ)) *
            ∑ i ∈ Finset.range N, (if i = 0 then (1 : ℝ) else (i : ℝ) ^ (-(9 / 8 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ β ^ (-(1 / 16 : ℝ)) * 10 :=
          mul_le_mul_of_nonneg_left (sum_ite_nine_eighths_le N) (Real.rpow_nonneg hβ0.le _)
      _ = 10 * β ^ (-(1 / 16 : ℝ)) := by ring
  have hgate_nn : 0 ≤ ∑ i ∈ Finset.range N, ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ?_
    unfold gate
    split_ifs
    · exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hT0.le) _
    · exact le_rfl
  have hT_pow := T_pow_le hd hβ hT0.le hT_le
  have hfac_le : 2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) ≤
      2 * ((2 : ℝ) ^ (d + 4) * β ^ ((7 : ℝ) / 300) * β ^ (-((d : ℝ) + 2) / 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hT_pow (Real.rpow_nonneg hβ0.le _)
  have hexp2 : (7 : ℝ) / 300 + -((d : ℝ) + 2) / 2 + -(1 / 16 : ℝ) ≤
      -((d : ℝ) + 2) / 2 - deltaExp d / 4 := by
    have hε : deltaExp d ≤ 1 / 300 := deltaExp_le hd
    linarith
  have hpow2 : β ^ ((7 : ℝ) / 300) * β ^ (-((d : ℝ) + 2) / 2) * β ^ (-(1 / 16 : ℝ)) ≤
      β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
    rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ hexp2
  calc 2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
        (∑ i ∈ Finset.range N, ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q))
      ≤ 2 * ((2 : ℝ) ^ (d + 4) * β ^ ((7 : ℝ) / 300) * β ^ (-((d : ℝ) + 2) / 2)) *
          (10 * β ^ (-(1 / 16 : ℝ))) :=
        mul_le_mul hfac_le hgate_sum hgate_nn (by positivity)
    _ = (20 * (2 : ℝ) ^ (d + 4)) *
          (β ^ ((7 : ℝ) / 300) * β ^ (-((d : ℝ) + 2) / 2) * β ^ (-(1 / 16 : ℝ))) := by ring
    _ ≤ (20 * (2 : ℝ) ^ (d + 4)) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)

private lemma massSize_nonneg' {β T ρ : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (i : ℕ) :
    0 ≤ massSize d β T ρ i := by
  unfold massSize
  have hw : 0 ≤ wide ρ ((i : ℝ) * T) := by
    unfold wide
    exact le_trans hρ (le_max_right _ _)
  have hs : 0 ≤ Real.sqrt (1 + (i : ℝ) * T) := Real.sqrt_nonneg _
  have h1 : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hβ _
  have h2 : 0 ≤ (wide ρ ((i : ℝ) * T) / Real.sqrt (1 + (i : ℝ) * T)) ^ (d + 2) :=
    pow_nonneg (div_nonneg hw hs) _
  have h3 : 0 ≤ (wide ρ ((i : ℝ) * T))⁻¹ := inv_nonneg.mpr hw
  exact mul_nonneg h1 (mul_nonneg hT (mul_nonneg h2 h3))

private lemma early_mul_le {β T ρ : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (j τ : ℕ) :
    ((τ : ℕ) : ℝ) * T * early d β T ρ j τ ≤ Real.sqrt β * early d β T ρ j τ := by
  unfold early
  split_ifs with hlt
  · have hτ : ((τ : ℕ) : ℝ) * T ≤ Real.sqrt β := by
      have h1 : ((τ : ℕ) : ℝ) ≤ ((max j τ : ℕ) : ℝ) := by exact_mod_cast le_max_right j τ
      have h2 : ((τ : ℕ) : ℝ) * T ≤ ((max j τ : ℕ) : ℝ) * T := mul_le_mul_of_nonneg_right h1 hT
      exact le_trans h2 hlt.le
    have hsum : 0 ≤ ∑ i ∈ Finset.range τ, massSize d β T ρ (j + i) :=
      Finset.sum_nonneg fun i _ => massSize_nonneg' hβ hT hρ (j + i)
    exact mul_le_mul_of_nonneg_right hτ hsum
  · simp

private lemma early_le_cutoff_sum {β T ρ : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hρ : 0 ≤ ρ)
    (j τ : ℕ) :
    early d β T ρ j τ ≤ ∑ r ∈ Finset.range τ,
      (if ((j + r : ℕ) : ℝ) * T < 2 * Real.sqrt β then massSize d β T ρ (j + r) else 0) := by
  unfold early
  split_ifs with hlt
  · refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r < τ := Finset.mem_range.mp hr
    have hj : (j : ℝ) * T < Real.sqrt β := by
      have h1 : (j : ℝ) ≤ ((max j τ : ℕ) : ℝ) := by exact_mod_cast le_max_left j τ
      have h2 : (j : ℝ) * T ≤ ((max j τ : ℕ) : ℝ) * T := mul_le_mul_of_nonneg_right h1 hT.le
      linarith
    have hτ : (r : ℝ) * T < Real.sqrt β := by
      have h1 : (r : ℝ) ≤ ((max j τ : ℕ) : ℝ) := by
        exact_mod_cast le_trans hr'.le (le_max_right j τ)
      have h2 : (r : ℝ) * T ≤ ((max j τ : ℕ) : ℝ) * T := mul_le_mul_of_nonneg_right h1 hT.le
      linarith
    have hjr : ((j + r : ℕ) : ℝ) * T < 2 * Real.sqrt β := by
      rw [Nat.cast_add, add_mul]
      linarith
    rw [if_pos hjr]
  · refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact massSize_nonneg' hβ hT.le hρ (j + r)
    · exact le_rfl

private lemma sum_even_blocks_le (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) (N τ : ℕ) :
    ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range τ, g (τ * (2 * i) + r) ≤
      ∑ l ∈ Finset.range (2 * N * τ), g l := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlen : 2 * (n + 1) * τ = (2 * n * τ + τ) + τ := by ring
    rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
    have heq : ∑ r ∈ Finset.range τ, g (τ * (2 * n) + r) =
        ∑ r ∈ Finset.range τ, g (2 * n * τ + r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; ring
    have hnn : 0 ≤ ∑ x ∈ Finset.range τ, g (2 * n * τ + τ + x) :=
      Finset.sum_nonneg fun x _ => hg _
    rw [heq]
    linarith

private lemma sum_range_cutoff_le (M m₁ : ℕ) (f g : ℕ → ℝ)
    (hg : ∀ l, 0 ≤ g l) (hfg : ∀ l, g l ≤ f l) (hzero : ∀ l, m₁ ≤ l → g l = 0) :
    ∑ l ∈ Finset.range M, g l ≤ ∑ l ∈ Finset.range m₁, f l := by
  have h1 : ∑ l ∈ Finset.range M, g l ≤ ∑ l ∈ Finset.range m₁, g l := by
    by_cases hM : M ≤ m₁
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => hg l)
      intro x hx
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hM)
    · have hm : M = m₁ + (M - m₁) := by omega
      rw [hm, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range (M - m₁), g (m₁ + x) = 0 :=
        Finset.sum_eq_zero fun x _ => hzero (m₁ + x) (by omega)
      rw [htail, add_zero]
  exact le_trans h1 (Finset.sum_le_sum fun l _ => hfg l)

private lemma part3_le (hd : 3 ≤ d) {c K₀ β T ρ : ℝ} (hK₀ : 1 ≤ K₀)
    (hblk : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, T * ((wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ (d + 2) *
        (wide ρ ((j : ℝ) * T))⁻¹) ≤ K₀ * (Real.sqrt ((m : ℝ) * T) + ρ ^ (d + 4)))
    (hβ : 1 ≤ β) (hT1 : 1 ≤ T) (hT_le : T ≤ 2 * β ^ deltaExp d)
    (hρ1 : 1 ≤ ρ) (hρc : ρ ≤ c * T) (q N : ℕ) :
    2 * β ^ (-((d : ℝ) + 1) / 2) *
        (∑ i ∈ Finset.range N,
          ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q)) ≤
      (2 * K₀ * (2 + (2 * max c 1) ^ (d + 4))) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
  have hβ0 : 0 < β := by linarith
  have hT0 : 0 < T := by linarith
  have hρ0 : 0 < ρ := by linarith
  set m₁ : ℕ := Nat.ceil (2 * Real.sqrt β / T)
  set g : ℕ → ℝ := fun l =>
    if (l : ℝ) * T < 2 * Real.sqrt β then massSize d β T ρ l else 0
  have hg_nn : ∀ l, 0 ≤ g l := by
    intro l
    dsimp only [g]
    split_ifs
    · exact massSize_nonneg' hβ0.le hT0.le hρ0.le l
    · exact le_rfl
  have hgf : ∀ l, g l ≤ massSize d β T ρ l := by
    intro l
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · exact massSize_nonneg' hβ0.le hT0.le hρ0.le l
  have hzero : ∀ l, m₁ ≤ l → g l = 0 := by
    intro l hl
    dsimp only [g]
    apply if_neg
    apply not_lt.mpr
    have h1 : 2 * Real.sqrt β / T ≤ (l : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hl)
    have h2 : (2 * Real.sqrt β / T) * T ≤ (l : ℝ) * T := mul_le_mul_of_nonneg_right h1 hT0.le
    have h3 : (2 * Real.sqrt β / T) * T = 2 * Real.sqrt β := by
      have hTne : T ≠ 0 := hT0.ne'
      field_simp
      all_goals ring
    rw [h3] at h2
    exact h2
  have hearly_sum : ∑ i ∈ Finset.range N,
        ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) ≤
      Real.sqrt β * ∑ l ∈ Finset.range m₁, massSize d β T ρ l := by
    calc ∑ i ∈ Finset.range N,
          ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q)
        ≤ ∑ i ∈ Finset.range N,
            Real.sqrt β * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) :=
          Finset.sum_le_sum fun i _ => early_mul_le hβ0.le hT0.le hρ0.le _ _
      _ = Real.sqrt β * ∑ i ∈ Finset.range N, early d β T ρ (2 ^ q * (2 * i)) (2 ^ q) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt β * ∑ i ∈ Finset.range N,
            ∑ r ∈ Finset.range (2 ^ q), g (2 ^ q * (2 * i) + r) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact Finset.sum_le_sum fun i _ => early_le_cutoff_sum hβ0.le hT0 hρ0.le _ _
      _ ≤ Real.sqrt β * ∑ l ∈ Finset.range (2 * N * 2 ^ q), g l :=
          mul_le_mul_of_nonneg_left (sum_even_blocks_le g hg_nn N (2 ^ q)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt β * ∑ l ∈ Finset.range m₁, massSize d β T ρ l :=
          mul_le_mul_of_nonneg_left
            (sum_range_cutoff_le (2 * N * 2 ^ q) m₁ (massSize d β T ρ) g hg_nn hgf hzero)
            (Real.sqrt_nonneg _)
  have hdiv_nn : 0 ≤ 2 * Real.sqrt β / T :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hT0.le
  have hm1_le : (m₁ : ℝ) ≤ 2 * Real.sqrt β / T + 1 := (Nat.ceil_lt_add_one hdiv_nn).le
  have hT_le_sqrt : T ≤ 2 * Real.sqrt β := by
    calc T ≤ 2 * β ^ deltaExp d := hT_le
      _ ≤ 2 * β ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hβ (le_trans (deltaExp_le hd) (by norm_num))
      _ = 2 * Real.sqrt β := by rw [Real.sqrt_eq_rpow]
  have hm1T : (m₁ : ℝ) * T ≤ 4 * Real.sqrt β := by
    have h1 : (m₁ : ℝ) * T ≤ (2 * Real.sqrt β / T + 1) * T :=
      mul_le_mul_of_nonneg_right hm1_le hT0.le
    have h2 : (2 * Real.sqrt β / T + 1) * T = 2 * Real.sqrt β + T := by
      have hTne : T ≠ 0 := hT0.ne'
      field_simp
      all_goals ring
    linarith
  have hsqrt_m1T : Real.sqrt ((m₁ : ℝ) * T) ≤ 2 * β ^ (1 / 4 : ℝ) := by
    calc Real.sqrt ((m₁ : ℝ) * T)
        ≤ Real.sqrt (4 * Real.sqrt β) := Real.sqrt_le_sqrt hm1T
      _ = Real.sqrt 4 * Real.sqrt (Real.sqrt β) := Real.sqrt_mul (by norm_num) _
      _ = 2 * β ^ (1 / 4 : ℝ) := by
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hsq : Real.sqrt (Real.sqrt β) = β ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ0.le]
            congr 1; norm_num
          rw [h4, hsq]
  have hc0 : 1 ≤ max c 1 := le_max_right c 1
  have hρ_le' : ρ ≤ max c 1 * T :=
    le_trans hρc (mul_le_mul_of_nonneg_right (le_max_left c 1) hT0.le)
  have hρ_pow : ρ ^ (d + 4) ≤ (2 * max c 1) ^ (d + 4) * β ^ (1 / 4 : ℝ) := by
    calc ρ ^ (d + 4)
        ≤ (max c 1 * T) ^ (d + 4) := pow_le_pow_of_nonneg hρ0.le hρ_le' (d + 4)
      _ = (max c 1) ^ (d + 4) * T ^ (d + 4) := mul_pow _ _ _
      _ ≤ (max c 1) ^ (d + 4) * ((2 : ℝ) ^ (d + 4) * β ^ ((7 : ℝ) / 300)) :=
          mul_le_mul_of_nonneg_left (T_pow_le hd hβ hT0.le hT_le) (pow_nonneg (by linarith) _)
      _ = (2 * max c 1) ^ (d + 4) * β ^ ((7 : ℝ) / 300) := by rw [mul_pow]; ring
      _ ≤ (2 * max c 1) ^ (d + 4) * β ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          exact Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
  have hmass_sum : ∑ l ∈ Finset.range m₁, massSize d β T ρ l ≤
      β ^ (-(d : ℝ) / 2) * (K₀ * ((2 + (2 * max c 1) ^ (d + 4)) * β ^ (1 / 4 : ℝ))) := by
    have heq : ∑ l ∈ Finset.range m₁, massSize d β T ρ l =
        β ^ (-(d : ℝ) / 2) * ∑ j ∈ Finset.range m₁,
          T * ((wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ (d + 2) *
            (wide ρ ((j : ℝ) * T))⁻¹) := by
      rw [Finset.mul_sum]
      rfl
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hβ0.le _)
    calc ∑ j ∈ Finset.range m₁,
          T * ((wide ρ ((j : ℝ) * T) / Real.sqrt (1 + (j : ℝ) * T)) ^ (d + 2) *
            (wide ρ ((j : ℝ) * T))⁻¹)
        ≤ K₀ * (Real.sqrt ((m₁ : ℝ) * T) + ρ ^ (d + 4)) := hblk m₁
      _ ≤ K₀ * ((2 + (2 * max c 1) ^ (d + 4)) * β ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [add_mul]
          exact add_le_add hsqrt_m1T hρ_pow
  have hexp3 : -((d : ℝ) + 1) / 2 + 1 / 2 + -(d : ℝ) / 2 + 1 / 4 ≤
      -((d : ℝ) + 2) / 2 - deltaExp d / 4 := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hε : deltaExp d ≤ 1 / 300 := deltaExp_le hd
    linarith
  have hpow3 : β ^ (-((d : ℝ) + 1) / 2) * Real.sqrt β * β ^ (-(d : ℝ) / 2) * β ^ (1 / 4 : ℝ) ≤
      β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ hexp3
  have hconst_nn : 0 ≤ 2 * K₀ * (2 + (2 * max c 1) ^ (d + 4)) := by
    have h1 : 0 ≤ max c 1 := by linarith
    have h2 : 0 ≤ K₀ := by linarith
    positivity
  calc 2 * β ^ (-((d : ℝ) + 1) / 2) *
        (∑ i ∈ Finset.range N,
          ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q))
      ≤ 2 * β ^ (-((d : ℝ) + 1) / 2) *
          (Real.sqrt β * (β ^ (-(d : ℝ) / 2) *
            (K₀ * ((2 + (2 * max c 1) ^ (d + 4)) * β ^ (1 / 4 : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Real.rpow_nonneg hβ0.le _))
        exact le_trans hearly_sum (mul_le_mul_of_nonneg_left hmass_sum (Real.sqrt_nonneg _))
    _ = (2 * K₀ * (2 + (2 * max c 1) ^ (d + 4))) *
          (β ^ (-((d : ℝ) + 1) / 2) * Real.sqrt β * β ^ (-(d : ℝ) / 2) * β ^ (1 / 4 : ℝ)) := by
        ring
    _ ≤ (2 * K₀ * (2 + (2 * max c 1) ^ (d + 4))) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) :=
        mul_le_mul_of_nonneg_left hpow3 hconst_nn

private lemma nat_le_log_div {β T : ℝ} {K : ℕ} (hT : 1 ≤ T) (hK : (2 ^ K : ℕ) * T = β) :
    (K : ℝ) ≤ Real.log β / Real.log 2 := by
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
  have h2K_le : (2 : ℝ) ^ K ≤ β := by
    have hcast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
    calc (2 : ℝ) ^ K = ((2 ^ K : ℕ) : ℝ) * 1 := by rw [hcast, mul_one]
      _ ≤ ((2 ^ K : ℕ) : ℝ) * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
      _ = β := hK
  have hlog : (K : ℝ) * Real.log 2 ≤ Real.log β := by
    calc (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) := (Real.log_pow 2 K).symm
      _ ≤ Real.log β := Real.log_le_log h2K_pos h2K_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (K : ℝ) * Real.log 2 ≤ (Real.log β / Real.log 2) * Real.log 2 := by
    have hdiv : (Real.log β / Real.log 2) * Real.log 2 = Real.log β := by
      have hne : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
      all_goals ring
    rw [hdiv]
    exact hlog
  exact le_of_mul_le_mul_right hmul hlog2

private lemma log_mul_rpow_neg_le {β e : ℝ} (hβ : 0 < β) (he : 0 < e) :
    Real.log β * β ^ (-e) ≤ 1 / e := by
  have h1 : e * Real.log β ≤ β ^ e := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hβ e)
    rw [Real.log_rpow hβ e] at h
    linarith
  have h2 : Real.log β ≤ β ^ e / e := by
    have hmul : Real.log β * e ≤ (β ^ e / e) * e := by
      have hdiv : (β ^ e / e) * e = β ^ e := by
        have hne : e ≠ 0 := he.ne'
        field_simp
        all_goals ring
      rw [hdiv, mul_comm]
      exact h1
    exact le_of_mul_le_mul_right hmul he
  have h3 : Real.log β * β ^ (-e) ≤ (β ^ e / e) * β ^ (-e) :=
    mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβ.le (-e))
  have h4 : (β ^ e / e) * β ^ (-e) = 1 / e := by
    have hprod : β ^ e * β ^ (-e) = 1 := by
      rw [← Real.rpow_add hβ]
      have : e + -e = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (β ^ e / e) * β ^ (-e)
        = (β ^ e * β ^ (-e)) / e := by ring
      _ = 1 / e := by rw [hprod]
  rw [h4] at h3
  exact h3

/-- **The sum over the tree.** -/
theorem tree_sum (hd : 3 ≤ d) (c : ℝ) : ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (β T ρ : ℝ) (K : ℕ), 1 ≤ β →
    β ^ deltaExp d ≤ T → T ≤ 2 * β ^ deltaExp d → 1 ≤ ρ → T ≤ ρ → ρ ≤ c * T →
    (2 ^ K : ℕ) * T = β →
      ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        nodeSize d β T ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) ≤
          c' * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
  obtain ⟨K₀, hK₀, hblk⟩ := block_sums hd
  set C₁ : ℝ := 1 + 20 * (2 : ℝ) ^ (d + 4) + 2 * K₀ * (2 + (2 * max c 1) ^ (d + 4))
  set C₂ : ℝ := (Real.log 2)⁻¹ * (1 / (deltaExp d / 8))
  refine ⟨max 1 (C₁ * C₂), le_max_left _ _, ?_⟩
  intro β T ρ K hβ hT_ge hT_le hρ1 hTρ hρc hK
  have hβ0 : 0 < β := by linarith
  have hT1 : 1 ≤ T := by
    calc (1 : ℝ) = β ^ (0 : ℝ) := (Real.rpow_zero β).symm
      _ ≤ β ^ deltaExp d := Real.rpow_le_rpow_of_exponent_le hβ (deltaExp_pos hd).le
      _ ≤ T := hT_ge
  have hC₁_nn : 0 ≤ C₁ := by
    have hc0 : 0 ≤ max c 1 := le_trans (by norm_num) (le_max_right c 1)
    have hK0 : 0 ≤ K₀ := by linarith
    positivity
  have hterm : ∀ q ∈ Finset.range K,
      ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        nodeSize d β T ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) ≤
          C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
    intro q hq
    have hqK : q < K := Finset.mem_range.mp hq
    rw [inner_sum_eq hqK]
    have hp1 : ∑ _i ∈ Finset.range (2 ^ (K - 1 - q)), ((2 ^ q : ℕ) : ℝ) * small d β T ≤
        1 * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
      rw [part1_eq hβ hK hqK, one_mul]
      have : 0 ≤ β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := Real.rpow_nonneg hβ0.le _
      linarith
    have hp2 : 2 * (T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2)) *
        (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * gate β T (2 ^ q * (2 * i)) (2 ^ q)) ≤
        (20 * (2 : ℝ) ^ (d + 4)) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) :=
      part2_le hd hβ hT1 hT_le q (2 ^ (K - 1 - q))
    have hp3 : 2 * β ^ (-((d : ℝ) + 1) / 2) *
        (∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          ((2 ^ q : ℕ) : ℝ) * T * early d β T ρ (2 ^ q * (2 * i)) (2 ^ q)) ≤
        (2 * K₀ * (2 + (2 * max c 1) ^ (d + 4))) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) :=
      part3_le hd hK₀ (fun m => (hblk ρ T m hT1 hTρ).1) hβ hT1 hT_le hρ1 hρc q (2 ^ (K - 1 - q))
    have hsum_eq :
        1 * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) +
        (20 * (2 : ℝ) ^ (d + 4)) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) +
        (2 * K₀ * (2 + (2 * max c 1) ^ (d + 4))) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) =
        C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) := by
      dsimp only [C₁]; ring
    linarith
  have hsumK :
      ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        nodeSize d β T ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) ≤
      (K : ℝ) * (C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)) := by
    calc ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          nodeSize d β T ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q)
        ≤ ∑ _q ∈ Finset.range K, C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) :=
          Finset.sum_le_sum hterm
      _ = (K : ℝ) * (C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK_exp : (K : ℝ) * β ^ (-(deltaExp d / 8)) ≤ C₂ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKlog : (K : ℝ) ≤ Real.log β / Real.log 2 := nat_le_log_div hT1 hK
    have hlog_pow : Real.log β * β ^ (-(deltaExp d / 8)) ≤ 1 / (deltaExp d / 8) :=
      log_mul_rpow_neg_le hβ0 (by have := deltaExp_pos hd; linarith)
    calc (K : ℝ) * β ^ (-(deltaExp d / 8))
        ≤ (Real.log β / Real.log 2) * β ^ (-(deltaExp d / 8)) :=
          mul_le_mul_of_nonneg_right hKlog (Real.rpow_nonneg hβ0.le _)
      _ = (Real.log 2)⁻¹ * (Real.log β * β ^ (-(deltaExp d / 8))) := by ring
      _ ≤ (Real.log 2)⁻¹ * (1 / (deltaExp d / 8)) :=
          mul_le_mul_of_nonneg_left hlog_pow (inv_nonneg.mpr hlog2.le)
  have hsplit_β : β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) =
      β ^ (-(deltaExp d / 8)) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
    rw [← Real.rpow_add hβ0]
    congr 1; ring
  calc ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        nodeSize d β T ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q)
      ≤ (K : ℝ) * (C₁ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)) := hsumK
    _ = C₁ * ((K : ℝ) * β ^ (-(deltaExp d / 8))) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
        rw [hsplit_β]; ring
    _ ≤ C₁ * C₂ * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβ0.le _)
        exact mul_le_mul_of_nonneg_left hK_exp hC₁_nn
    _ ≤ max 1 (C₁ * C₂) * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hβ0.le _)

end HeisenbergDyson
