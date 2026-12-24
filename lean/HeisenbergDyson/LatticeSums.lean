-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Sums of the profile weights over the lattice

The weights `smoothG`, `smoothW` bound the free potential of all later periods and its differences,
`pointW` bounds the differences of the kernel of the first period on the scale `a = √(1 + s)`.
All bounds are uniform in `β ≥ 1` and `a ≥ 1`.
-/

noncomputable section
open scoped BigOperators Topology

namespace HeisenbergDyson.Sums

variable {d : ℕ}

/-- `β⁻¹ (√β + ‖y‖) ^ (2 - d)`. -/
def smoothG (β : ℝ) (y : Fin d → ℤ) : ℝ :=
  β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))

/-- `β⁻¹ (√β + ‖y‖) ^ (1 - d)`. -/
def smoothW (β : ℝ) (y : Fin d → ℤ) : ℝ :=
  β⁻¹ * (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ))

/-- `a ^ (-d - 1) exp (-‖y‖ / a)`. -/
def pointW (a : ℝ) (y : Fin d → ℤ) : ℝ :=
  a ^ (-(d : ℝ) - 1) * Real.exp (-(‖y‖ / a))

/-- The radius-zero shell contains at most its centre. -/
private theorem zero_shell_card
    (X : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    (X.filter (fun y => ‖y - x‖ = (0 : ℝ))).card ≤ 1 := by
  classical
  have hsub :
      X.filter (fun y => ‖y - x‖ = (0 : ℝ)) ⊆
        ({x} : Finset (Fin d → ℤ)) := by
    intro y hy
    have hzero : y - x = 0 :=
      norm_eq_zero.mp (Finset.mem_filter.mp hy).2
    exact Finset.mem_singleton.mpr (sub_eq_zero.mp hzero)
  simpa only [Finset.card_singleton] using Finset.card_le_card hsub

/-- Convert bounds on finite shell cardinalities into a weighted sum bound. -/
private theorem sum_le_of_radius_card
    {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (ρ : ι → ℕ) (N p : ℕ) (A : ℝ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hN : ∀ y ∈ X, ρ y ≤ N)
    (hcard : ∀ n ≤ N,
      ((X.filter (fun y => ρ y = n)).card : ℝ) ≤
        A * (1 + (n : ℝ)) ^ p) :
    ∑ y ∈ X, f (ρ y) ≤
      A * ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ)) ^ p * f n := by
  classical
  have hpartition :
      (∑ y ∈ X, f (ρ y)) =
        ∑ n ∈ Finset.range (N + 1), ∑ y ∈ X,
          if ρ y = n then f n else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    have hmem : ρ y ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hN y hy))
    simp [hmem, eq_comm]
  calc
    ∑ y ∈ X, f (ρ y) =
        ∑ n ∈ Finset.range (N + 1), ∑ y ∈ X,
          if ρ y = n then f n else 0 := hpartition
    _ = ∑ n ∈ Finset.range (N + 1),
        ((X.filter (fun y => ρ y = n)).card : ℝ) * f n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range (N + 1),
        (A * (1 + (n : ℝ)) ^ p) * f n := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right
        (hcard n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hf n)
    _ = A * ∑ n ∈ Finset.range (N + 1),
        (1 + (n : ℝ)) ^ p * f n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring

/-- A coordinate face of an integer cube. -/
private def boxFace (n : ℕ) (i : Fin d) (z : ℤ) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j =>
    if j = i then {z} else Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem boxFace_card (n : ℕ) (i : Fin d) (z : ℤ) :
    (boxFace n i z).card = (2 * n + 1) ^ (d - 1) := by
  classical
  have hI :
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  unfold boxFace
  rw [Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_pos rfl, ite_true, Finset.card_singleton, one_mul]
  calc
    (∏ j ∈ Finset.univ.erase i,
        (if j = i then ({z} : Finset ℤ)
          else Finset.Icc (-(n : ℤ)) (n : ℤ)).card) =
        ∏ _j ∈ Finset.univ.erase i, (2 * n + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1, hI]
    _ = (2 * n + 1) ^ (d - 1) := by simp

/-- Cover a coordinate shell by its `2d` coordinate faces. -/
private theorem coordinate_shell_card
    (X : Finset (Fin d → ℤ)) (n : ℕ) :
    (X.filter (fun y =>
      (∀ i, -(n : ℤ) ≤ y i ∧ y i ≤ (n : ℤ)) ∧
        ∃ i, y i = (n : ℤ) ∨ y i = -(n : ℤ))).card ≤
      2 * d * (2 * n + 1) ^ (d - 1) := by
  classical
  let B : Fin d → Finset (Fin d → ℤ) := fun i =>
    boxFace n i (n : ℤ) ∪ boxFace n i (-(n : ℤ))
  have hface (y : Fin d → ℤ) (i : Fin d) (z : ℤ)
      (hb : ∀ j, -(n : ℤ) ≤ y j ∧ y j ≤ (n : ℤ))
      (hyi : y i = z) : y ∈ boxFace n i z := by
    unfold boxFace
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [if_pos rfl, ite_true, Finset.mem_singleton] using hyi
    · simpa only [if_neg hj, Finset.mem_Icc] using hb j
  have hsub :
      X.filter (fun y =>
        (∀ i, -(n : ℤ) ≤ y i ∧ y i ≤ (n : ℤ)) ∧
          ∃ i, y i = (n : ℤ) ∨ y i = -(n : ℤ)) ⊆
        Finset.univ.biUnion B := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hb, i, hi⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    change y ∈ boxFace n i (n : ℤ) ∪ boxFace n i (-(n : ℤ))
    rcases hi with hi | hi
    · exact Finset.mem_union.mpr (Or.inl (hface y i _ hb hi))
    · exact Finset.mem_union.mpr (Or.inr (hface y i _ hb hi))
  calc
    _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin d, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 * (2 * n + 1) ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      dsimp [B]
      calc
        _ ≤ (boxFace n i (n : ℤ)).card +
            (boxFace n i (-(n : ℤ))).card := Finset.card_union_le _ _
        _ = 2 * (2 * n + 1) ^ (d - 1) := by
          rw [boxFace_card, boxFace_card]
          omega
    _ = 2 * d * (2 * n + 1) ^ (d - 1) := by
      simp [nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

private theorem norm_shell_coordinates
    (hd : 0 < d) (y : Fin d → ℤ) (n : ℕ)
    (hy : ‖y‖ = (n : ℝ)) :
    (∀ i, -(n : ℤ) ≤ y i ∧ y i ≤ (n : ℤ)) ∧
      ∃ i, y i = (n : ℤ) ∨ y i = -(n : ℤ) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  constructor
  · intro i
    have hi : |(y i : ℝ)| ≤ (n : ℝ) := by
      simpa only [Int.norm_eq_abs, hy] using norm_le_pi_norm y i
    rcases abs_le.mp hi with ⟨hlo, hhi⟩
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm y).1
    refine ⟨i, ?_⟩
    have habs : |(y i : ℝ)| = (n : ℝ) := by
      simpa only [Int.norm_eq_abs, hy] using hi
    by_cases h : 0 ≤ (y i : ℝ)
    · left
      rw [abs_of_nonneg h] at habs
      exact_mod_cast habs
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at habs
      have heq : (y i : ℝ) = -(n : ℝ) := by linarith
      exact_mod_cast heq

/-- The uniform shell bound, including translated shells and radius zero. -/
private theorem lattice_shell_card
    (hd : 0 < d) (X : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (n : ℕ) :
    ((X.filter (fun y => ‖y - x‖ = (n : ℝ))).card : ℝ) ≤
      (2 * (d : ℝ) * 3 ^ (d - 1)) * (1 + (n : ℝ)) ^ (d - 1) := by
  classical
  let S := X.filter (fun y => ‖y - x‖ = (n : ℝ))
  let Y := S.image (fun y => y - x)
  have hinj : Function.Injective (fun y : Fin d → ℤ => y - x) := by
    intro a b hab
    have h := congrArg (fun z : Fin d → ℤ => z + x) hab
    simpa only [sub_add_cancel] using h
  have hYcard : Y.card = S.card :=
    Finset.card_image_of_injective S hinj
  have hY :
      Y.filter (fun y =>
        (∀ i, -(n : ℤ) ≤ y i ∧ y i ≤ (n : ℤ)) ∧
          ∃ i, y i = (n : ℤ) ∨ y i = -(n : ℤ)) = Y := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact norm_shell_coordinates hd (y - x) n (Finset.mem_filter.mp hy).2
  have hc := coordinate_shell_card Y n
  rw [hY, hYcard] at hc
  have hp :
      (2 * n + 1) ^ (d - 1) ≤ (3 * (1 + n)) ^ (d - 1) := by
    gcongr <;> omega
  have hc' :
      S.card ≤ 2 * d * 3 ^ (d - 1) * (1 + n) ^ (d - 1) := by
    calc
      S.card ≤ 2 * d * (2 * n + 1) ^ (d - 1) := hc
      _ ≤ 2 * d * (3 * (1 + n)) ^ (d - 1) :=
        Nat.mul_le_mul_left (2 * d) hp
      _ = 2 * d * 3 ^ (d - 1) * (1 + n) ^ (d - 1) := by
        rw [mul_pow]
        ring
  exact_mod_cast hc'

private theorem norm_eq_natCast
    (hd : 0 < d) (y : Fin d → ℤ) :
    ∃ n : ℕ, ‖y‖ = (n : ℝ) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm y).1
  refine ⟨(y i).natAbs, ?_⟩
  calc
    ‖y‖ = ‖y i‖ := hi.symm
    _ = ((y i).natAbs : ℝ) := by
      rw [Int.norm_eq_abs]
      simpa only [Int.cast_abs, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (y i)).symm

private def latticeRadius (hd : 0 < d) (y : Fin d → ℤ) : ℕ :=
  Classical.choose (norm_eq_natCast hd y)

private theorem latticeRadius_cast
    (hd : 0 < d) (y : Fin d → ℤ) :
    (latticeRadius hd y : ℝ) = ‖y‖ :=
  (Classical.choose_spec (norm_eq_natCast hd y)).symm

/-- Shell summation for any nonnegative function of the lattice radius. -/
private theorem lattice_sum_le_shells
    (hd : 0 < d) (X : Finset (Fin d → ℤ)) (N : ℕ)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hN : ∀ y ∈ X, latticeRadius hd y ≤ N) :
    ∑ y ∈ X, f (latticeRadius hd y) ≤
      (2 * (d : ℝ) * 3 ^ (d - 1)) *
        ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ)) ^ (d - 1) * f n := by
  classical
  apply sum_le_of_radius_card X (latticeRadius hd) N (d - 1)
    (2 * (d : ℝ) * 3 ^ (d - 1)) f hf hN
  intro n hn
  have hfilter :
      X.filter (fun y => latticeRadius hd y = n) =
        X.filter (fun y => ‖y‖ = (n : ℝ)) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hρ⟩
      refine ⟨hy, ?_⟩
      rw [← latticeRadius_cast hd y, hρ]
    · rintro ⟨hy, hnorm⟩
      refine ⟨hy, ?_⟩
      have hc : (latticeRadius hd y : ℝ) = (n : ℝ) :=
        (latticeRadius_cast hd y).trans hnorm
      exact_mod_cast hc
  rw [hfilter]
  simpa only [sub_zero] using
    lattice_shell_card hd X (0 : Fin d → ℤ) n

/-- A summable shell majorant gives summability and a bound for the lattice sum. -/
private theorem lattice_summable_of_shells
    (hd : 0 < d) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (d - 1) * f n)) :
    Summable (fun y : Fin d → ℤ => f (latticeRadius hd y)) ∧
      ∑' y : Fin d → ℤ, f (latticeRadius hd y) ≤
        (2 * (d : ℝ) * 3 ^ (d - 1)) *
          ∑' n : ℕ, (1 + (n : ℝ)) ^ (d - 1) * f n := by
  classical
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hw (n : ℕ) : 0 ≤ (1 + (n : ℝ)) ^ (d - 1) * f n :=
    mul_nonneg (by positivity) (hf n)
  have hfinite (X : Finset (Fin d → ℤ)) :
      ∑ y ∈ X, f (latticeRadius hd y) ≤
        A * ∑' n : ℕ, (1 + (n : ℝ)) ^ (d - 1) * f n := by
    have hN : ∀ y ∈ X, latticeRadius hd y ≤ X.sup (latticeRadius hd) := by
      intro y hy
      exact Finset.le_sup (f := latticeRadius hd) hy
    have hsum := lattice_sum_le_shells hd X (X.sup (latticeRadius hd)) f hf hN
    have htail :
        (∑ n ∈ Finset.range (X.sup (latticeRadius hd) + 1),
          (1 + (n : ℝ)) ^ (d - 1) * f n) ≤
          ∑' n : ℕ, (1 + (n : ℝ)) ^ (d - 1) * f n :=
      Summable.sum_le_tsum _ (fun n _ => hw n) hs
    exact hsum.trans (mul_le_mul_of_nonneg_left htail hA)
  have hB :
      0 ≤ A * ∑' n : ℕ, (1 + (n : ℝ)) ^ (d - 1) * f n :=
    mul_nonneg hA (tsum_nonneg hw)
  exact ⟨summable_of_sum_le (fun y => hf (latticeRadius hd y)) hfinite,
    tsum_le_of_sum_le' hB hfinite⟩

private theorem cast_sup_le
    {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (ρ : ι → ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hX : ∀ y ∈ X, (ρ y : ℝ) ≤ R) :
    ((X.sup ρ : ℕ) : ℝ) ≤ R := by
  classical
  by_cases hne : X.Nonempty
  · obtain ⟨y, hy, hmax⟩ := X.exists_mem_eq_sup hne ρ
    have heq : X.sup ρ = ρ y := by
      first
      | exact hmax
      | exact hmax.symm
    rw [heq]
    exact hX y hy
  · have he : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa [he] using hR

private theorem radial_factor_cancel (hd : 1 ≤ d) (n : ℕ) :
    (1 + (n : ℝ)) ^ (d - 1) *
        (1 + (n : ℝ)) ^ (1 - (d : ℝ)) = 1 := by
  have he : ((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ)) = 0 := by
    rw [Nat.cast_sub hd]
    norm_num <;> ring
  calc
    (1 + (n : ℝ)) ^ (d - 1) *
        (1 + (n : ℝ)) ^ (1 - (d : ℝ)) =
        (1 + (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ))) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    _ = 1 := by rw [he, Real.rpow_zero]

private theorem radial_weight_sum_le
    (hd : 3 ≤ d) (X : Finset (Fin d → ℤ)) (R : ℝ)
    (hR : 1 ≤ R) (hX : ∀ y ∈ X, ‖y‖ ≤ R) :
    ∑ y ∈ X, (1 + ‖y‖) ^ (1 - (d : ℝ)) ≤
      (2 * (2 * (d : ℝ) * 3 ^ (d - 1))) * R := by
  classical
  have hd0 : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
  let ρ := latticeRadius hd0
  let N := X.sup ρ
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN : ∀ y ∈ X, latticeRadius hd0 y ≤ N := by
    intro y hy
    exact Finset.le_sup (f := ρ) hy
  have hNR : (N : ℝ) ≤ R := by
    apply cast_sup_le X ρ R (by linarith)
    intro y hy
    change (latticeRadius hd0 y : ℝ) ≤ R
    rw [latticeRadius_cast]
    exact hX y hy
  have hsum := lattice_sum_le_shells hd0 X N
    (fun n => (1 + (n : ℝ)) ^ (1 - (d : ℝ)))
    (fun n => Real.rpow_nonneg (by positivity) _) hN
  simp_rw [radial_factor_cancel (show 1 ≤ d by omega)] at hsum
  have hsum' :
      ∑ y ∈ X, (1 + ‖y‖) ^ (1 - (d : ℝ)) ≤
        A * ((N + 1 : ℕ) : ℝ) := by
    simpa only [latticeRadius_cast, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] using hsum
  have hcount : ((N + 1 : ℕ) : ℝ) ≤ 2 * R := by
    push_cast
    linarith
  calc
    ∑ y ∈ X, (1 + ‖y‖) ^ (1 - (d : ℝ)) ≤
        A * ((N + 1 : ℕ) : ℝ) := hsum'
    _ ≤ A * (2 * R) := mul_le_mul_of_nonneg_left hcount hA
    _ = (2 * (2 * (d : ℝ) * 3 ^ (d - 1))) * R := by
      dsimp [A]
      ring

private theorem smoothW_le_unscaled
    (hd : 1 ≤ d) (β : ℝ) (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    smoothW β y ≤ β⁻¹ * (1 + ‖y‖) ^ (1 - (d : ℝ)) := by
  have hb : 0 ≤ β := by linarith
  have hroot : 1 ≤ Real.sqrt β := by
    nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg β]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold smoothW
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb)
  exact Real.rpow_le_rpow_of_nonpos
    (by positivity) (by linarith) (by linarith)

/-- Summability of the period series follows by dropping its exponential. -/
private theorem period_series_summable
    (hd : 3 ≤ d) (j : ℕ) (β s r : ℝ)
    (hβ : 1 ≤ β) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Summable (fun n : ℕ =>
      (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s))))) := by
  let p : ℝ := -((d : ℝ) + j) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hp : p < -1 := by
    dsimp [p]
    linarith
  have hb : 0 ≤ β := by linarith
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ p) :=
    Real.summable_nat_rpow.mpr hp
  have hinj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b hab
    change a + 1 = b + 1 at hab
    exact Nat.add_right_cancel hab
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p) :=
    hbase.comp_injective hinj
  have hnonneg (n : ℕ) :
      0 ≤ (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) := by
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le hnonneg ?_ hshift
  intro n
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have ht :
      ((n + 1 : ℕ) : ℝ) ≤ 1 + ((n + 1 : ℕ) * β + s) := by
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hβ)]
  have ht0 : 0 ≤ 1 + ((n + 1 : ℕ) * β + s) := hn.le.trans ht
  have hpow :
      (1 + ((n + 1 : ℕ) * β + s)) ^ p ≤
        ((n + 1 : ℕ) : ℝ) ^ p :=
    Real.rpow_le_rpow_of_nonpos hn ht (by linarith)
  have hexp :
      Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (div_nonneg hr (Real.sqrt_nonneg _))
  change (1 + ((n + 1 : ℕ) * β + s)) ^ p *
      Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) ≤
    ((n + 1 : ℕ) : ℝ) ^ p
  calc
    _ ≤ (1 + ((n + 1 : ℕ) * β + s)) ^ p * 1 :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht0 _)
    _ = (1 + ((n + 1 : ℕ) * β + s)) ^ p := mul_one _
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ p := hpow

/-- Each quotient block contains at most `N` natural numbers. -/
private theorem quotient_fiber_card
    (S : Finset ℕ) (N m : ℕ) (hN : 0 < N) :
    (S.filter (fun n => n / N = m)).card ≤ N := by
  classical
  let T := (Finset.range N).image (fun k => m * N + k)
  have hsub : S.filter (fun n => n / N = m) ⊆ T := by
    intro n hn
    have hquot : n / N = m := (Finset.mem_filter.mp hn).2
    apply Finset.mem_image.mpr
    refine ⟨n % N, Finset.mem_range.mpr (Nat.mod_lt n hN), ?_⟩
    calc
      m * N + n % N = n % N + N * (n / N) := by
        rw [hquot]
        ring
      _ = n := Nat.mod_add_div n N
  have hinj : Function.Injective (fun k : ℕ => m * N + k) := by
    intro a b hab
    exact Nat.add_left_cancel hab
  calc
    (S.filter (fun n => n / N = m)).card ≤ T.card :=
      Finset.card_le_card hsub
    _ = N := by
      dsimp [T]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

private theorem shifted_nat_rpow_summable
    (p : ℝ) (hp : p < -1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ p) :=
    Real.summable_nat_rpow.mpr hp
  have hinj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b hab
    exact Nat.add_right_cancel hab
  exact hs.comp_injective hinj

/-- Bound a shifted power sum by grouping indices into blocks of length `⌈b⌉₊`. -/
private theorem shifted_power_sum_bound
    (p : ℝ) (hp : p < -1) (b : ℝ) (hb : 1 ≤ b) (S : Finset ℕ) :
    ∑ n ∈ S, (b + (n : ℝ)) ^ p ≤
      (2 * ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p) + 1)) * b ^ (p + 1) := by
  classical
  let g : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ p
  let C : ℝ := ∑' n : ℕ, g n
  let N : ℕ := ⌈b⌉₊
  have hb0 : 0 < b := by linarith
  have hbN : b ≤ (N : ℝ) := Nat.le_ceil b
  have hN0 : 0 < N := by
    have h : (0 : ℝ) < (N : ℝ) := hb0.trans_le hbN
    exact_mod_cast h
  have hNb : (N : ℝ) ≤ 2 * b := by
    have h : (N : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hg (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    positivity
  have hC : 0 ≤ C := tsum_nonneg hg
  have hs : Summable g := shifted_nat_rpow_summable p hp
  have hcard (m : ℕ) (_hm : m ≤ S.sup (fun n => n / N)) :
      ((S.filter (fun n => n / N = m)).card : ℝ) ≤
        (N : ℝ) * (1 + (m : ℝ)) ^ 0 := by
    simpa only [pow_zero, mul_one] using
      (show ((S.filter (fun n => n / N = m)).card : ℝ) ≤ (N : ℝ) by
        exact_mod_cast quotient_fiber_card S N m hN0)
  have hsum :
      ∑ n ∈ S, g (n / N) ≤ (N : ℝ) * C := by
    have hbound := sum_le_of_radius_card S (fun n => n / N)
      (S.sup (fun n => n / N)) 0 (N : ℝ) g hg
      (fun n hn => Finset.le_sup (f := fun k => k / N) hn) hcard
    simp only [pow_zero, one_mul] at hbound
    have htail :
        (∑ n ∈ Finset.range (S.sup (fun k => k / N) + 1), g n) ≤ C :=
      Summable.sum_le_tsum _ (fun n _ => hg n) hs
    exact hbound.trans
      (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg N))
  have hmin (n : ℕ) :
      b * ((n / N + 1 : ℕ) : ℝ) ≤ b + (n : ℝ) := by
    have he :
        ((n % N : ℕ) : ℝ) + (N : ℝ) * ((n / N : ℕ) : ℝ) =
          (n : ℝ) := by
      exact_mod_cast Nat.mod_add_div n N
    have hm : (0 : ℝ) ≤ ((n % N : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbN
      (show (0 : ℝ) ≤ ((n / N : ℕ) : ℝ) by positivity)
    push_cast
    nlinarith
  have hpoint (n : ℕ) :
      (b + (n : ℝ)) ^ p ≤ b ^ p * g (n / N) := by
    calc
      (b + (n : ℝ)) ^ p ≤
          (b * ((n / N + 1 : ℕ) : ℝ)) ^ p :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hmin n) (by linarith)
      _ = b ^ p * g (n / N) := by
        rw [Real.mul_rpow hb0.le (by positivity)]
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb0.le _
  change _ ≤ (2 * (C + 1)) * b ^ (p + 1)
  calc
    ∑ n ∈ S, (b + (n : ℝ)) ^ p ≤
        ∑ n ∈ S, b ^ p * g (n / N) :=
      Finset.sum_le_sum (fun n _ => hpoint n)
    _ = b ^ p * ∑ n ∈ S, g (n / N) := by rw [Finset.mul_sum]
    _ ≤ b ^ p * ((N : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hsum hbp
    _ = ((N : ℝ) * b ^ p) * C := by ring
    _ ≤ (2 * b * b ^ p) * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNb hbp) hC
    _ = (2 * C) * b ^ (p + 1) := by
      rw [Real.rpow_add hb0, Real.rpow_one]
      ring
    _ ≤ (2 * (C + 1)) * b ^ (p + 1) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hb0.le _)
      linarith

/-- A uniform power-series estimate on every scale `b ≥ 1`. -/
private theorem shifted_power_tsum_bound
    (p : ℝ) (hp : p < -1) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 1 ≤ b →
      Summable (fun n : ℕ => (b + (n : ℝ)) ^ p) ∧
        ∑' n : ℕ, (b + (n : ℝ)) ^ p ≤ K * b ^ (p + 1) := by
  let C : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p
  have hC : 0 ≤ C := by
    apply tsum_nonneg
    intro n
    exact Real.rpow_nonneg (by positivity) _
  refine ⟨2 * (C + 1), by positivity, ?_⟩
  intro b hb
  have hb0 : 0 < b := by linarith
  have hf (n : ℕ) : 0 ≤ (b + (n : ℝ)) ^ p :=
    Real.rpow_nonneg (by positivity) _
  have hfinite (S : Finset ℕ) :
      ∑ n ∈ S, (b + (n : ℝ)) ^ p ≤
        (2 * (C + 1)) * b ^ (p + 1) :=
    shifted_power_sum_bound p hp b hb S
  have hB : 0 ≤ (2 * (C + 1)) * b ^ (p + 1) := by positivity
  exact ⟨summable_of_sum_le hf hfinite, tsum_le_of_sum_le' hB hfinite⟩

/-- Absorb the exponential into a shift of the power profile. -/
private theorem period_profile_regularization
    (p : ℝ) (hp : p < -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t r : ℝ, 0 < t → 0 ≤ r →
      t ^ p * Real.exp (-(r / Real.sqrt t)) ≤ C * (t + r ^ 2) ^ p := by
  let k : ℝ := -2 * p
  have hk0 : 0 < k := by dsimp [k]; linarith
  have hk1 : 1 ≤ k := by dsimp [k]; linarith
  refine ⟨k ^ k, Real.rpow_pos_of_pos hk0 _, ?_⟩
  intro t r ht hr
  let x : ℝ := r / Real.sqrt t
  let b : ℝ := 1 + x ^ 2
  have hx : 0 ≤ x := div_nonneg hr (Real.sqrt_nonneg t)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hlin : 1 + x ≤ k * Real.exp (x / k) := by
    have hdiv : k * (x / k) = x := by
      field_simp [ne_of_gt hk0] <;> ring
    calc
      1 + x ≤ k + x := by linarith
      _ = k * (x / k + 1) := by
        rw [mul_add, hdiv, mul_one]
        ring
      _ ≤ k * Real.exp (x / k) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / k)) hk0.le
  have hbase : b ≤ (1 + x) ^ 2 := by
    dsimp [b]
    nlinarith
  have hpoly : b ^ (-p) ≤ k ^ k * Real.exp x := by
    calc
      b ^ (-p) ≤ ((1 + x) ^ 2) ^ (-p) :=
        Real.rpow_le_rpow hb0.le hbase (by linarith)
      _ = (1 + x) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1 <;> norm_num [k] <;> ring
      _ ≤ (k * Real.exp (x / k)) ^ k :=
        Real.rpow_le_rpow (by positivity) hlin hk0.le
      _ = k ^ k * (Real.exp (x / k)) ^ k :=
        Real.mul_rpow hk0.le (Real.exp_pos _).le
      _ = k ^ k * Real.exp x := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        have hdiv : x / k * k = x := by
          field_simp [ne_of_gt hk0] <;> ring
        rw [hdiv]
  have hcancel : b ^ (-p) * b ^ p = 1 := by
    rw [← Real.rpow_add hb0]
    simp
  have hexpcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp : Real.exp (-x) ≤ k ^ k * b ^ p := by
    calc
      Real.exp (-x) = b ^ (-p) * (b ^ p * Real.exp (-x)) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (k ^ k * Real.exp x) * (b ^ p * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_right hpoly
          (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.exp_pos _).le)
      _ = (k ^ k * b ^ p) * (Real.exp x * Real.exp (-x)) := by ring
      _ = k ^ k * b ^ p := by rw [hexpcancel, mul_one]
  have htb : t * b = t + r ^ 2 := by
    dsimp only [b, x]
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp [ne_of_gt ht] <;> ring
  change t ^ p * Real.exp (-x) ≤ k ^ k * (t + r ^ 2) ^ p
  calc
    t ^ p * Real.exp (-x) ≤ t ^ p * (k ^ k * b ^ p) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.le _)
    _ = k ^ k * (t * b) ^ p := by
      rw [Real.mul_rpow ht.le hb0.le]
      ring
    _ = k ^ k * (t + r ^ 2) ^ p := by rw [htb]

/-- The remaining quantitative estimate for the period series. -/
private theorem period_series_bound (hd : 3 ≤ d) (j : ℕ) (hj : j ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ β s r : ℝ, 1 ≤ β → 0 ≤ s → s ≤ β → 0 ≤ r →
      ∑' n : ℕ, (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) ≤
          K * β⁻¹ * (Real.sqrt β + r) ^ (2 - (d : ℝ) - j) := by
  let p : ℝ := -((d : ℝ) + j) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hp : p < -1 := by dsimp [p]; linarith
  obtain ⟨C, hC, hreg⟩ := period_profile_regularization p hp
  obtain ⟨K, hK, hpower⟩ := shifted_power_tsum_bound p hp
  let c : ℝ := (1 / 2 : ℝ) ^ (p + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C * K * c, by positivity, ?_⟩
  intro β s r hβ hs hsβ hr
  have hβ0 : 0 < β := by linarith
  let b : ℝ := 1 + r ^ 2 / β
  have hb : 1 ≤ b := by
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg r) hβ0.le)
  have hb0 : 0 < b := by linarith
  have hBb : β * b = β + r ^ 2 := by
    dsimp only [b]
    field_simp [ne_of_gt hβ0] <;> ring
  obtain ⟨hsp, hbp⟩ := hpower b hb
  have hpoint (n : ℕ) :
      (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) ≤
          (C * β ^ p) * (b + (n : ℝ)) ^ p := by
    let t : ℝ := 1 + ((n + 1 : ℕ) * β + s)
    have ht0 : 0 < t := by dsimp [t]; positivity
    have htmin : β * (b + (n : ℝ)) ≤ t + r ^ 2 := by
      rw [mul_add, hBb]
      dsimp only [t]
      push_cast
      nlinarith
    change t ^ p * Real.exp (-(r / Real.sqrt t)) ≤ _
    calc
      t ^ p * Real.exp (-(r / Real.sqrt t)) ≤ C * (t + r ^ 2) ^ p :=
        hreg t r ht0 hr
      _ ≤ C * (β * (b + (n : ℝ))) ^ p :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) htmin (by linarith)) hC.le
      _ = (C * β ^ p) * (b + (n : ℝ)) ^ p := by
        rw [Real.mul_rpow hβ0.le (by positivity)]
        ring
  have hscale :
      β ^ p * b ^ (p + 1) = β⁻¹ * (β + r ^ 2) ^ (p + 1) := by
    calc
      β ^ p * b ^ (p + 1) =
          (β ^ (-1 : ℝ) * β ^ (p + 1)) * b ^ (p + 1) := by
        rw [← Real.rpow_add hβ0]
        have he : (-1 : ℝ) + (p + 1) = p := by ring
        rw [he]
      _ = β⁻¹ * (β * b) ^ (p + 1) := by
        rw [Real.rpow_neg_one, Real.mul_rpow hβ0.le hb0.le]
        ring
      _ = β⁻¹ * (β + r ^ 2) ^ (p + 1) := by rw [hBb]
  let u : ℝ := Real.sqrt β + r
  have hu0 : 0 < u := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hβ0) hr
  have hBu : (1 / 2 : ℝ) * u ^ 2 ≤ β + r ^ 2 := by
    dsimp only [u]
    nlinarith [Real.sq_sqrt hβ0.le, sq_nonneg (Real.sqrt β - r)]
  have hcomp :
      (β + r ^ 2) ^ (p + 1) ≤ c * u ^ (2 - (d : ℝ) - j) := by
    calc
      (β + r ^ 2) ^ (p + 1) ≤
          ((1 / 2 : ℝ) * u ^ 2) ^ (p + 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hBu (by linarith)
      _ = c * u ^ (2 - (d : ℝ) - j) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg u)]
        change c * (u ^ 2) ^ (p + 1) = c * u ^ (2 - (d : ℝ) - j)
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        congr 1 <;> norm_num [p] <;> ring
  calc
    ∑' n : ℕ, (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) ≤
        ∑' n : ℕ, (C * β ^ p) * (b + (n : ℝ)) ^ p :=
      Summable.tsum_le_tsum hpoint
        (period_series_summable hd j β s r hβ hs hr)
        (hsp.mul_left (C * β ^ p))
    _ = (C * β ^ p) * ∑' n : ℕ, (b + (n : ℝ)) ^ p := by
      rw [tsum_mul_left]
    _ ≤ (C * β ^ p) * (K * b ^ (p + 1)) :=
      mul_le_mul_of_nonneg_left hbp
        (mul_nonneg hC.le (Real.rpow_nonneg hβ0.le _))
    _ = (C * K) * (β ^ p * b ^ (p + 1)) := by ring
    _ = (C * K) * β⁻¹ * (β + r ^ 2) ^ (p + 1) := by
      rw [hscale]
      ring
    _ ≤ (C * K) * β⁻¹ * (c * u ^ (2 - (d : ℝ) - j)) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = (C * K * c) * β⁻¹ * (Real.sqrt β + r) ^ (2 - (d : ℝ) - j) := by
      dsimp only [u]
      ring

/-- The series over all later periods, for `j = 0, 1, 2` differences. -/
theorem period_series (hd : 3 ≤ d) (j : ℕ) (hj : j ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ β s r : ℝ, 1 ≤ β → 0 ≤ s → s ≤ β → 0 ≤ r →
      Summable (fun n : ℕ => (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s))))) ∧
      ∑' n : ℕ, (1 + ((n + 1 : ℕ) * β + s)) ^ (-((d : ℝ) + j) / 2) *
        Real.exp (-(r / Real.sqrt (1 + ((n + 1 : ℕ) * β + s)))) ≤
          K * β⁻¹ * (Real.sqrt β + r) ^ (2 - (d : ℝ) - j) := by
  obtain ⟨K, hK, hbound⟩ := period_series_bound hd j hj
  refine ⟨K, hK, ?_⟩
  intro β s r hβ hs hsβ hr
  exact ⟨period_series_summable hd j β s r hβ hs hr,
    hbound β s r hβ hs hsβ hr⟩

private theorem square_profile_shell_bound
    (hd : 1 ≤ d) (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    (1 + (n : ℝ)) ^ (d - 1) *
        (b + (n : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤
      (b + (n : ℝ)) ^ (1 - (d : ℝ)) := by
  have hb0 : 0 < b := by linarith
  have hbase : 1 + (n : ℝ) ≤ b + (n : ℝ) := by linarith
  have hpow :
      (1 + (n : ℝ)) ^ (d - 1) ≤ (b + (n : ℝ)) ^ (d - 1) := by
    gcongr
  calc
    (1 + (n : ℝ)) ^ (d - 1) *
        (b + (n : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤
      (b + (n : ℝ)) ^ (d - 1) *
        (b + (n : ℝ)) ^ (2 - 2 * (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
    _ = (b + (n : ℝ)) ^ (1 - (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      congr 1
      rw [Nat.cast_sub hd]
      push_cast
      ring

private theorem smoothW_sq_eq (β : ℝ) (y : Fin d → ℤ) :
    smoothW β y ^ 2 =
      β⁻¹ ^ 2 * (Real.sqrt β + ‖y‖) ^ (2 - 2 * (d : ℝ)) := by
  have hbase : 0 ≤ Real.sqrt β + ‖y‖ :=
    add_nonneg (Real.sqrt_nonneg β) (norm_nonneg y)
  unfold smoothW
  rw [mul_pow]
  congr 1
  calc
    ((Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ))) ^ 2 =
        (Real.sqrt β + ‖y‖) ^ ((1 - (d : ℝ)) * (2 : ℝ)) := by
      norm_num [Real.rpow_mul hbase]
    _ = (Real.sqrt β + ‖y‖) ^ (2 - 2 * (d : ℝ)) := by
      congr 1
      ring

private theorem smoothW_sq_scaling (β : ℝ) (hβ : 0 < β) :
    β⁻¹ ^ 2 * (Real.sqrt β) ^ (2 - (d : ℝ)) =
      β ^ (-1 - (d : ℝ) / 2) := by
  have hinv : β⁻¹ ^ 2 = β ^ (-2 : ℝ) := by
    calc
      β⁻¹ ^ 2 = β ^ (-1 : ℝ) * β ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, pow_two]
      _ = β ^ ((-1 : ℝ) + (-1 : ℝ)) := by
        rw [Real.rpow_add hβ]
      _ = β ^ (-2 : ℝ) := by norm_num
  rw [hinv, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]
  congr 1
  ring

theorem smoothW_sq (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 1 ≤ β →
    Summable (fun y : Fin d → ℤ => smoothW β y ^ 2) ∧
      ∑' y : Fin d → ℤ, smoothW β y ^ 2 ≤ K * β ^ (-1 - (d : ℝ) / 2) := by
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdR0 : 0 < (d : ℝ) := by linarith
  obtain ⟨K, hK, hpower⟩ :=
    shifted_power_tsum_bound (1 - (d : ℝ)) (by linarith)
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hApos : 0 < A := by dsimp [A]; positivity
  refine ⟨A * K, mul_pos hApos hK, ?_⟩
  intro β hβ
  let b : ℝ := Real.sqrt β
  have hβ0 : 0 < β := by linarith
  have hb : 1 ≤ b := by
    dsimp [b]
    nlinarith [Real.sq_sqrt hβ0.le, Real.sqrt_nonneg β]
  have hb0 : 0 < b := by linarith
  let f : ℕ → ℝ := fun n => (b + (n : ℝ)) ^ (2 - 2 * (d : ℝ))
  have hf (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (by positivity) _
  obtain ⟨hsp, hbp⟩ := hpower b hb
  rw [show 1 - (d : ℝ) + 1 = 2 - (d : ℝ) by ring] at hbp
  have hrad (n : ℕ) :
      (1 + (n : ℝ)) ^ (d - 1) * f n ≤
        (b + (n : ℝ)) ^ (1 - (d : ℝ)) :=
    square_profile_shell_bound (by omega) b hb n
  have hss :
      Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (d - 1) * f n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (hf n)) hrad hsp
  obtain ⟨hsL, hbL⟩ := lattice_summable_of_shells hd0 f hf hss
  have hLbound :
      ∑' y : Fin d → ℤ, f (latticeRadius hd0 y) ≤
        A * (K * b ^ (2 - (d : ℝ))) := by
    exact hbL.trans (mul_le_mul_of_nonneg_left
      ((Summable.tsum_le_tsum hrad hss hsp).trans hbp) hApos.le)
  have heq (y : Fin d → ℤ) :
      smoothW β y ^ 2 = β⁻¹ ^ 2 * f (latticeRadius hd0 y) := by
    rw [smoothW_sq_eq]
    dsimp [f, b]
    rw [latticeRadius_cast]
  refine ⟨?_, ?_⟩
  · simpa only [heq] using hsL.mul_left (β⁻¹ ^ 2)
  · calc
      ∑' y : Fin d → ℤ, smoothW β y ^ 2 =
          β⁻¹ ^ 2 * ∑' y : Fin d → ℤ, f (latticeRadius hd0 y) := by
        simp_rw [heq]
        rw [tsum_mul_left]
      _ ≤ β⁻¹ ^ 2 * (A * (K * b ^ (2 - (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hLbound (sq_nonneg _)
      _ = (A * K) * (β⁻¹ ^ 2 * b ^ (2 - (d : ℝ))) := by ring
      _ = (A * K) * β ^ (-1 - (d : ℝ) / 2) := by
        congr 1
        exact smoothW_sq_scaling β hβ0

private theorem shifted_harmonic_sum_le
    (N : ℕ) (R : ℝ) (hR : 1 ≤ R) (hNR : (N : ℝ) ≤ R) :
    ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ))⁻¹ ≤
      2 * (1 + Real.log R) := by
  by_cases hN : N = 0
  · simpa [hN] using
      (show (1 : ℝ) ≤ 2 * (1 + Real.log R) by
        linarith [Real.log_nonneg hR])
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hcast :
      (∑ n ∈ Finset.range N, (1 + (n : ℝ))⁻¹) = (harmonic N : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add,
      Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, add_comm]
  have hH : (harmonic N : ℝ) ≤ 1 + Real.log R := by
    have hlog : Real.log (N : ℝ) ≤ Real.log R :=
      Real.log_le_log hNpos hNR
    have hh := harmonic_le_one_add_log N
    linarith
  have hi : (1 + (N : ℝ))⁻¹ ≤ 1 := by
    have hle : (1 : ℝ) ≤ 1 + (N : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg N)
    have hinv :=
      one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hle
    simpa only [one_div, inv_one] using hinv
  calc
    ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ))⁻¹ =
        (harmonic N : ℝ) + (1 + (N : ℝ))⁻¹ := by
      rw [Finset.sum_range_succ, hcast]
    _ ≤ (1 + Real.log R) + 1 := add_le_add hH hi
    _ ≤ 2 * (1 + Real.log R) := by
      linarith [Real.log_nonneg hR]

private theorem mixed_profile_shell_bound
    (hd : 3 ≤ d) (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    (1 + (n : ℝ)) ^ (d - 1) *
        (b + (n : ℝ)) ^ (3 - 2 * (d : ℝ)) ≤
      b ^ (3 - (d : ℝ)) * (1 + (n : ℝ))⁻¹ := by
  have hb0 : 0 < b := by linarith
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase : 1 + (n : ℝ) ≤ b + (n : ℝ) := by linarith
  have hpow :
      (1 + (n : ℝ)) ^ (d - 1) ≤
        (b + (n : ℝ)) ^ (d - 1) := by
    gcongr
  have hdec :
      (b + (n : ℝ)) ^ (3 - (d : ℝ)) ≤ b ^ (3 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hb0
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by linarith)
  have hinv :
      (b + (n : ℝ)) ^ (-1 : ℝ) ≤ (1 + (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using
      (one_div_le_one_div_of_le
        (show (0 : ℝ) < 1 + (n : ℝ) by positivity) hbase)
  calc
    (1 + (n : ℝ)) ^ (d - 1) *
        (b + (n : ℝ)) ^ (3 - 2 * (d : ℝ)) ≤
      (b + (n : ℝ)) ^ (d - 1) *
        (b + (n : ℝ)) ^ (3 - 2 * (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
    _ = (b + (n : ℝ)) ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      congr 1
      rw [Nat.cast_sub hd1]
      push_cast
      ring
    _ = (b + (n : ℝ)) ^ (3 - (d : ℝ)) *
        (b + (n : ℝ)) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    _ ≤ b ^ (3 - (d : ℝ)) * (1 + (n : ℝ))⁻¹ :=
      mul_le_mul hdec hinv
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hb0.le _)

private theorem smoothW_mul_G_eq
    (β : ℝ) (hβ : 0 < β) (y : Fin d → ℤ) :
    smoothW β y * smoothG β y =
      β⁻¹ ^ 2 * (Real.sqrt β + ‖y‖) ^ (3 - 2 * (d : ℝ)) := by
  have hprod :
      (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) *
          (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) =
        (Real.sqrt β + ‖y‖) ^ (3 - 2 * (d : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  unfold smoothW smoothG
  calc
    (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ))) *
        (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))) =
      β⁻¹ ^ 2 *
        ((Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) *
          (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))) := by ring
    _ = _ := by rw [hprod]

private theorem smoothW_mul_G_scaling (β : ℝ) (hβ : 0 < β) :
    β⁻¹ ^ 2 * (Real.sqrt β) ^ (3 - (d : ℝ)) =
      β ^ (-((d : ℝ) + 1) / 2) := by
  have hinv : β⁻¹ ^ 2 = β ^ (-2 : ℝ) := by
    calc
      β⁻¹ ^ 2 = β ^ (-1 : ℝ) * β ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, pow_two]
      _ = β ^ ((-1 : ℝ) + (-1 : ℝ)) := by
        rw [Real.rpow_add hβ]
      _ = β ^ (-2 : ℝ) := by norm_num
  rw [hinv, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]
  congr 1
  ring

theorem smoothW_mul_G (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ) (X : Finset (Fin d → ℤ)) (R : ℝ),
    1 ≤ β → 1 ≤ R → (∀ y ∈ X, ‖y‖ ≤ R) →
      ∑ y ∈ X, smoothW β y * smoothG β y ≤ K * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log R) := by
  classical
  have hd0 : 0 < d := by omega
  have hdR0 : 0 < (d : ℝ) := by exact_mod_cast hd0
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * A, by positivity, ?_⟩
  intro β X R hβ hR hX
  have hβ0 : 0 < β := by linarith
  let b : ℝ := Real.sqrt β
  have hb : 1 ≤ b := by
    dsimp [b]
    nlinarith [Real.sq_sqrt hβ0.le, Real.sqrt_nonneg β]
  have hb0 : 0 < b := by linarith
  let ρ := latticeRadius hd0
  let N := X.sup ρ
  have hN : ∀ y ∈ X, latticeRadius hd0 y ≤ N := by
    intro y hy
    exact Finset.le_sup (f := ρ) hy
  have hNR : (N : ℝ) ≤ R := by
    apply cast_sup_le X ρ R (by linarith)
    intro y hy
    change (latticeRadius hd0 y : ℝ) ≤ R
    rw [latticeRadius_cast]
    exact hX y hy
  let f : ℕ → ℝ := fun n => (b + (n : ℝ)) ^ (3 - 2 * (d : ℝ))
  have hf (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (by positivity) _
  have hsum := lattice_sum_le_shells hd0 X N f hf hN
  have hsum' :
      ∑ y ∈ X, (b + ‖y‖) ^ (3 - 2 * (d : ℝ)) ≤
        A * ∑ n ∈ Finset.range (N + 1),
          (1 + (n : ℝ)) ^ (d - 1) *
            (b + (n : ℝ)) ^ (3 - 2 * (d : ℝ)) := by
    simpa only [f, latticeRadius_cast] using hsum
  have hshell :
      (∑ n ∈ Finset.range (N + 1),
        (1 + (n : ℝ)) ^ (d - 1) *
          (b + (n : ℝ)) ^ (3 - 2 * (d : ℝ))) ≤
        b ^ (3 - (d : ℝ)) * (2 * (1 + Real.log R)) := by
    calc
      _ ≤ ∑ n ∈ Finset.range (N + 1),
          b ^ (3 - (d : ℝ)) * (1 + (n : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun n _ => mixed_profile_shell_bound hd b hb n)
      _ = b ^ (3 - (d : ℝ)) *
          ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
      _ ≤ b ^ (3 - (d : ℝ)) * (2 * (1 + Real.log R)) :=
        mul_le_mul_of_nonneg_left
          (shifted_harmonic_sum_le N R hR hNR) (Real.rpow_nonneg hb0.le _)
  have hprof :
      ∑ y ∈ X, (b + ‖y‖) ^ (3 - 2 * (d : ℝ)) ≤
        A * (b ^ (3 - (d : ℝ)) * (2 * (1 + Real.log R))) :=
    hsum'.trans (mul_le_mul_of_nonneg_left hshell hA.le)
  calc
    ∑ y ∈ X, smoothW β y * smoothG β y =
        β⁻¹ ^ 2 * ∑ y ∈ X, (b + ‖y‖) ^ (3 - 2 * (d : ℝ)) := by
      dsimp only [b]
      simp_rw [smoothW_mul_G_eq β hβ0]
      rw [Finset.mul_sum]
    _ ≤ β⁻¹ ^ 2 *
        (A * (b ^ (3 - (d : ℝ)) * (2 * (1 + Real.log R)))) :=
      mul_le_mul_of_nonneg_left hprof (sq_nonneg _)
    _ = (2 * A) * (β⁻¹ ^ 2 * b ^ (3 - (d : ℝ))) *
        (1 + Real.log R) := by ring
    _ = (2 * A) * β ^ (-((d : ℝ) + 1) / 2) * (1 + Real.log R) := by
      rw [show β⁻¹ ^ 2 * b ^ (3 - (d : ℝ)) =
        β ^ (-((d : ℝ) + 1) / 2) from smoothW_mul_G_scaling β hβ0]

theorem smoothW_sum (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ) (X : Finset (Fin d → ℤ)) (R : ℝ),
    1 ≤ β → 1 ≤ R → (∀ y ∈ X, ‖y‖ ≤ R) → ∑ y ∈ X, smoothW β y ≤ K * β⁻¹ * R := by
  have hd0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  refine ⟨2 * (2 * (d : ℝ) * 3 ^ (d - 1)), by positivity, ?_⟩
  intro β X R hβ hR hX
  have hb : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  calc
    ∑ y ∈ X, smoothW β y ≤
        ∑ y ∈ X, β⁻¹ * (1 + ‖y‖) ^ (1 - (d : ℝ)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact smoothW_le_unscaled (by omega) β hβ y
    _ = β⁻¹ * ∑ y ∈ X, (1 + ‖y‖) ^ (1 - (d : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ β⁻¹ * ((2 * (2 * (d : ℝ) * 3 ^ (d - 1))) * R) :=
      mul_le_mul_of_nonneg_left (radial_weight_sum_le hd X R hR hX) hb
    _ = (2 * (2 * (d : ℝ) * 3 ^ (d - 1))) * β⁻¹ * R := by ring

/-- A finite exponential shell sum, obtained by shifting the supplied power-exponential bound. -/
private theorem exp_shell_finite_sum_bound
    (k : ℕ) (a : ℝ) (ha : 1 ≤ a) (S : Finset ℕ) :
    ∑ n ∈ S, (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a)) ≤
      Real.exp 2 * (k.factorial : ℝ) * a ^ (k + 1) := by
  classical
  have ha0 : 0 < a := by linarith
  have hc : 0 < a⁻¹ := inv_pos.mpr ha0
  have hinv : a⁻¹ ≤ 1 := by
    have hh := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) ha
    simpa only [one_div, inv_one] using hh
  let h : ℕ → ℝ :=
    fun n => (n : ℝ) ^ k * Real.exp (-(a⁻¹ * (n : ℝ)))
  let T := S.image (fun n : ℕ => n + 1)
  let M := S.sup id + 2
  have hh (n : ℕ) : 0 ≤ h n := by
    dsimp [h]
    positivity
  have hsub : T ⊆ Finset.range M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    have hmle : m ≤ S.sup id := Finset.le_sup (f := id) hm
    apply Finset.mem_range.mpr
    dsimp [M]
    omega
  have hpartial :
      ∑ n ∈ T, h n ≤ ∑ n ∈ Finset.range M, h n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnot
    exact hh n
  have hfull :
      ∑ n ∈ Finset.range M, h n ≤
        Real.exp a⁻¹ * (k.factorial : ℝ) / (a⁻¹) ^ (k + 1) := by
    have hraw := sum_Ico_pow_mul_exp_neg_le (k := k) (M := M) hc
    have hI : Finset.Ico 0 M = Finset.range M := by
      ext n
      simp
    simpa only [hI, h] using hraw
  have himage :
      (∑ n ∈ T, h n) = ∑ n ∈ S, h (n + 1) := by
    dsimp only [T]
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact Nat.add_right_cancel hxy
  have hshift (n : ℕ) :
      (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a)) =
        Real.exp a⁻¹ * h (n + 1) := by
    have he :
        -((n : ℝ) / a) =
          a⁻¹ + -(a⁻¹ * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      simp only [div_eq_mul_inv]
      ring
    rw [he, Real.exp_add]
    simp only [h, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1]
    ring
  have hE : Real.exp a⁻¹ ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hinv
  have hEE : Real.exp a⁻¹ * Real.exp a⁻¹ ≤ Real.exp 2 := by
    calc
      Real.exp a⁻¹ * Real.exp a⁻¹ ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul hE hE (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
  calc
    ∑ n ∈ S, (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a)) =
        ∑ n ∈ S, Real.exp a⁻¹ * h (n + 1) :=
      Finset.sum_congr rfl (fun n _ => hshift n)
    _ = Real.exp a⁻¹ * ∑ n ∈ S, h (n + 1) := by
      rw [Finset.mul_sum]
    _ = Real.exp a⁻¹ * ∑ n ∈ T, h n := by
      rw [himage]
    _ ≤ Real.exp a⁻¹ *
        (Real.exp a⁻¹ * (k.factorial : ℝ) / (a⁻¹) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (hpartial.trans hfull) (Real.exp_pos _).le
    _ = (Real.exp a⁻¹ * Real.exp a⁻¹) *
        (k.factorial : ℝ) * a ^ (k + 1) := by
      rw [inv_pow, div_inv_eq_mul]
      ring
    _ ≤ Real.exp 2 * (k.factorial : ℝ) * a ^ (k + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hEE (by positivity)) (by positivity)

/-- Exponential shell summability, with a constant independent of the scale. -/
private theorem exp_shell_summable_bound
    (k : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    Summable (fun n : ℕ =>
      (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a))) ∧
      ∑' n : ℕ, (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a)) ≤
        Real.exp 2 * (k.factorial : ℝ) * a ^ (k + 1) := by
  have ha0 : 0 < a := by linarith
  have hf (n : ℕ) :
      0 ≤ (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a)) := by
    positivity
  have hfinite (S : Finset ℕ) :
      ∑ n ∈ S, (1 + (n : ℝ)) ^ k * Real.exp (-((n : ℝ) / a)) ≤
        Real.exp 2 * (k.factorial : ℝ) * a ^ (k + 1) :=
    exp_shell_finite_sum_bound k a ha S
  have hB : 0 ≤ Real.exp 2 * (k.factorial : ℝ) * a ^ (k + 1) := by
    positivity
  exact ⟨summable_of_sum_le hf hfinite, tsum_le_of_sum_le' hB hfinite⟩

theorem pointW_sum (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 1 ≤ a →
    Summable (fun y : Fin d → ℤ => pointW a y) ∧ ∑' y : Fin d → ℤ, pointW a y ≤ K * a⁻¹ := by
  have hd0 : 0 < d := by omega
  have hdR0 : 0 < (d : ℝ) := by exact_mod_cast hd0
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  let C : ℝ := Real.exp 2 * ((d - 1).factorial : ℝ)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro a ha
  have ha0 : 0 < a := by linarith
  let c : ℝ := a ^ (-(d : ℝ) - 1)
  let f : ℕ → ℝ := fun n => Real.exp (-((n : ℝ) / a))
  have hc : 0 ≤ c := Real.rpow_nonneg ha0.le _
  have hf (n : ℕ) : 0 ≤ f n := (Real.exp_pos _).le
  obtain ⟨hss, hbs⟩ := exp_shell_summable_bound (d - 1) a ha
  have hdsub : d - 1 + 1 = d := by omega
  rw [hdsub] at hbs
  obtain ⟨hsL, hbL⟩ := lattice_summable_of_shells hd0 f hf hss
  have hL :
      ∑' y : Fin d → ℤ, f (latticeRadius hd0 y) ≤
        A * (C * a ^ d) := by
    exact hbL.trans (mul_le_mul_of_nonneg_left hbs hA.le)
  have heq (y : Fin d → ℤ) :
      pointW a y = c * f (latticeRadius hd0 y) := by
    simp only [pointW, c, f, latticeRadius_cast]
  have hscale : c * a ^ d = a⁻¹ := by
    dsimp only [c]
    calc
      a ^ (-(d : ℝ) - 1) * a ^ d =
          a ^ ((-(d : ℝ) - 1) + (d : ℝ)) := by
        rw [Real.rpow_add ha0, Real.rpow_natCast]
      _ = a ^ (-1 : ℝ) := by
        congr 1
        ring
      _ = a⁻¹ := by rw [Real.rpow_neg_one]
  refine ⟨?_, ?_⟩
  · simpa only [heq] using hsL.mul_left c
  · calc
      ∑' y : Fin d → ℤ, pointW a y =
          c * ∑' y : Fin d → ℤ, f (latticeRadius hd0 y) := by
        simp_rw [heq]
        rw [tsum_mul_left]
      _ ≤ c * (A * (C * a ^ d)) :=
        mul_le_mul_of_nonneg_left hL hc
      _ = (A * C) * (c * a ^ d) := by ring
      _ = (A * C) * a⁻¹ := by rw [hscale]

theorem pointW_sq (hd : 3 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 1 ≤ a →
    Summable (fun y : Fin d → ℤ => pointW a y ^ 2) ∧
      ∑' y : Fin d → ℤ, pointW a y ^ 2 ≤ K * a ^ (-(d : ℝ) - 2) := by
  obtain ⟨K, hK, hsum⟩ := pointW_sum hd
  refine ⟨K, hK, ?_⟩
  intro a ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let c : ℝ := a ^ (-(d : ℝ) - 1)
  have hc : 0 ≤ c := Real.rpow_nonneg ha0.le _
  have hp (y : Fin d → ℤ) : 0 ≤ pointW a y := by
    change 0 ≤ c * Real.exp (-(‖y‖ / a))
    exact mul_nonneg hc (Real.exp_pos _).le
  have hbound (y : Fin d → ℤ) : pointW a y ≤ c := by
    have hexp : Real.exp (-(‖y‖ / a)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (div_nonneg (norm_nonneg y) ha0.le)
    change c * Real.exp (-(‖y‖ / a)) ≤ c
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc
  have hsq (y : Fin d → ℤ) : pointW a y ^ 2 ≤ c * pointW a y := by
    simpa only [pow_two] using
      mul_le_mul_of_nonneg_right (hbound y) (hp y)
  obtain ⟨hs, hts⟩ := hsum a ha
  have hcs : Summable (fun y : Fin d → ℤ => c * pointW a y) :=
    hs.mul_left c
  have hs2 : Summable (fun y : Fin d → ℤ => pointW a y ^ 2) :=
    Summable.of_nonneg_of_le (fun y => sq_nonneg (pointW a y)) hsq hcs
  have hc_mul : c * a⁻¹ = a ^ (-(d : ℝ) - 2) := by
    change a ^ (-(d : ℝ) - 1) * a⁻¹ = a ^ (-(d : ℝ) - 2)
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha0]
    congr 1 <;> ring
  refine ⟨hs2, ?_⟩
  calc
    ∑' y : Fin d → ℤ, pointW a y ^ 2 ≤
        ∑' y : Fin d → ℤ, c * pointW a y :=
      Summable.tsum_le_tsum hsq hs2 hcs
    _ = c * ∑' y : Fin d → ℤ, pointW a y := by
      rw [tsum_mul_left]
    _ ≤ c * (K * a⁻¹) := mul_le_mul_of_nonneg_left hts hc
    _ = K * (c * a⁻¹) := by ring
    _ = K * a ^ (-(d : ℝ) - 2) := by rw [hc_mul]

/-- Shell summation about an arbitrary lattice centre. -/
private theorem lattice_sum_le_shells_at
    (hd : 0 < d) (X : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (N : ℕ)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hN : ∀ y ∈ X, latticeRadius hd (y - x) ≤ N) :
    ∑ y ∈ X, f (latticeRadius hd (y - x)) ≤
      (2 * (d : ℝ) * 3 ^ (d - 1)) *
        ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ)) ^ (d - 1) * f n := by
  classical
  apply sum_le_of_radius_card X (fun y => latticeRadius hd (y - x)) N (d - 1)
    (2 * (d : ℝ) * 3 ^ (d - 1)) f hf hN
  intro n hn
  have hfilter :
      X.filter (fun y => latticeRadius hd (y - x) = n) =
        X.filter (fun y => ‖y - x‖ = (n : ℝ)) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hρ⟩
      refine ⟨hy, ?_⟩
      rw [← latticeRadius_cast hd (y - x), hρ]
    · rintro ⟨hy, hnorm⟩
      refine ⟨hy, ?_⟩
      have hc : (latticeRadius hd (y - x) : ℝ) = (n : ℝ) :=
        (latticeRadius_cast hd (y - x)).trans hnorm
      exact_mod_cast hc
  rw [hfilter]
  exact lattice_shell_card hd X x n

/-- The kernel has at most quadratic mass in any ball, uniformly in its centre. -/
private theorem kernel_ball_sum_le
    (hd : 3 ≤ d) (X : Finset (Fin d → ℤ)) (x : Fin d → ℤ)
    (R : ℝ) (hR : 1 ≤ R) (hX : ∀ y ∈ X, ‖y - x‖ ≤ R) :
    ∑ y ∈ X, (1 + ‖y - x‖) ^ (2 - (d : ℝ)) ≤
      (4 * (2 * (d : ℝ) * 3 ^ (d - 1))) * R ^ 2 := by
  classical
  have hd0 : 0 < d := by omega
  let ρ : (Fin d → ℤ) → ℕ := fun y => latticeRadius hd0 (y - x)
  let N := X.sup ρ
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN : ∀ y ∈ X, latticeRadius hd0 (y - x) ≤ N := by
    intro y hy
    exact Finset.le_sup (f := ρ) hy
  have hNR : (N : ℝ) ≤ R := by
    apply cast_sup_le X ρ R (by linarith)
    intro y hy
    change (latticeRadius hd0 (y - x) : ℝ) ≤ R
    rw [latticeRadius_cast]
    exact hX y hy
  have hcancel (n : ℕ) :
      (1 + (n : ℝ)) ^ (d - 1) *
          (1 + (n : ℝ)) ^ (2 - (d : ℝ)) = 1 + (n : ℝ) := by
    have he : ((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ)) = 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega)]
      norm_num <;> ring
    calc
      (1 + (n : ℝ)) ^ (d - 1) *
          (1 + (n : ℝ)) ^ (2 - (d : ℝ)) =
          (1 + (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ))) := by
        rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      _ = 1 + (n : ℝ) := by rw [he, Real.rpow_one]
  have hsum := lattice_sum_le_shells_at hd0 X x N
    (fun n => (1 + (n : ℝ)) ^ (2 - (d : ℝ)))
    (fun n => Real.rpow_nonneg (by positivity) _) hN
  simp_rw [hcancel] at hsum
  have hsum' :
      ∑ y ∈ X, (1 + ‖y - x‖) ^ (2 - (d : ℝ)) ≤
        A * ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ)) := by
    simpa only [latticeRadius_cast] using hsum
  have hpartial :
      (∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ))) ≤
        (((N + 1 : ℕ) : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ Finset.range (N + 1), ((N + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        have hnc : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        push_cast
        linarith
      _ = (((N + 1 : ℕ) : ℝ)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]
  have hcount : ((N + 1 : ℕ) : ℝ) ≤ 2 * R := by
    push_cast
    linarith
  have hsqcount : (((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * R) ^ 2 := by
    gcongr
  calc
    ∑ y ∈ X, (1 + ‖y - x‖) ^ (2 - (d : ℝ)) ≤
        A * ∑ n ∈ Finset.range (N + 1), (1 + (n : ℝ)) := hsum'
    _ ≤ A * (((N + 1 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hpartial hA
    _ ≤ A * (2 * R) ^ 2 := mul_le_mul_of_nonneg_left hsqcount hA
    _ = (4 * (2 * (d : ℝ) * 3 ^ (d - 1))) * R ^ 2 := by
      dsimp [A]
      ring

/-- A symmetric nonnegative double sum is bounded by twice its lower triangle. -/
private theorem symmetric_sum_le_twice_restricted
    {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (r : ι → ℝ) (F : ι → ι → ℝ)
    (hF : ∀ x y, 0 ≤ F x y)
    (hsymm : ∀ x y, F x y = F y x) :
    (∑ x ∈ X, ∑ y ∈ X, F x y) ≤
      2 * ∑ x ∈ X, ∑ y ∈ X.filter (fun y => r y ≤ r x), F x y := by
  classical
  let T : ι → ι → ℝ := fun x y => if r y ≤ r x then F x y else 0
  have hT (x y : ι) : 0 ≤ T x y := by
    dsimp only [T]
    split_ifs
    · exact hF x y
    · exact le_rfl
  have hpoint (x y : ι) : F x y ≤ T x y + T y x := by
    by_cases hxy : r y ≤ r x
    · have he : T x y = F x y := if_pos hxy
      rw [he]
      exact le_add_of_nonneg_right (hT y x)
    · have he₁ : T x y = 0 := if_neg hxy
      have he₂ : T y x = F y x := if_pos (le_of_lt (lt_of_not_ge hxy))
      rw [he₁, he₂, zero_add]
      exact (hsymm x y).le
  have hswap :
      (∑ x ∈ X, ∑ y ∈ X, T y x) =
        ∑ x ∈ X, ∑ y ∈ X, T x y := by
    rw [Finset.sum_comm]
  calc
    (∑ x ∈ X, ∑ y ∈ X, F x y) ≤
        ∑ x ∈ X, ∑ y ∈ X, (T x y + T y x) :=
      Finset.sum_le_sum (fun x _ =>
        Finset.sum_le_sum (fun y _ => hpoint x y))
    _ = (∑ x ∈ X, ∑ y ∈ X, T x y) +
        (∑ x ∈ X, ∑ y ∈ X, T y x) := by
      simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ x ∈ X, ∑ y ∈ X, T x y := by
      rw [hswap]
      ring
    _ = 2 * ∑ x ∈ X, ∑ y ∈ X.filter (fun y => r y ≤ r x), F x y := by
      simp only [T, Finset.sum_filter]

/-- The radial convolution truncated at the radius of its evaluation point is uniform. -/
private theorem truncated_radial_convolution_bound (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (X : Finset (Fin d → ℤ)) (y : Fin d → ℤ),
        (∀ z ∈ X, ‖z‖ ≤ ‖y‖) →
        ∑ z ∈ X,
          (1 + ‖z‖) ^ (1 - (d : ℝ)) *
            (1 + ‖z - y‖) ^ (2 - (d : ℝ)) ≤ K := by
  classical
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdR0 : 0 < (d : ℝ) := by linarith
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  let c₁ : ℝ := (1 / 2 : ℝ) ^ (2 - (d : ℝ))
  let c₂ : ℝ := (1 / 2 : ℝ) ^ (1 - (d : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨2 * A * c₁ + 16 * A * c₂, by positivity, ?_⟩
  intro X y hX
  let t : ℝ := 1 + ‖y‖
  let w : (Fin d → ℤ) → ℝ := fun z => (1 + ‖z‖) ^ (1 - (d : ℝ))
  let k : (Fin d → ℤ) → ℝ := fun z => (1 + ‖z‖) ^ (2 - (d : ℝ))
  let L := X.filter (fun z => ‖z‖ ≤ ‖y‖ / 2)
  let H := X.filter (fun z => ¬ ‖z‖ ≤ ‖y‖ / 2)
  have ht : 1 ≤ t := by dsimp [t]; linarith [norm_nonneg y]
  have ht0 : 0 < t := by linarith
  have hw (z : Fin d → ℤ) : 0 ≤ w z :=
    Real.rpow_nonneg (by positivity) _
  have hk (z : Fin d → ℤ) : 0 ≤ k z :=
    Real.rpow_nonneg (by positivity) _
  have hhalf (p v : ℝ) (hp : p ≤ 0) (hv : t / 2 ≤ v) :
      v ^ p ≤ (1 / 2 : ℝ) ^ p * t ^ p := by
    calc
      v ^ p ≤ ((1 / 2 : ℝ) * t) ^ p :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
      _ = (1 / 2 : ℝ) ^ p * t ^ p :=
        Real.mul_rpow (by norm_num) ht0.le
  have hdec : t ^ (3 - (d : ℝ)) ≤ 1 := by
    simpa using
      (Real.rpow_le_rpow_of_nonpos
        (show (0 : ℝ) < 1 by norm_num) ht
        (show 3 - (d : ℝ) ≤ 0 by linarith))
  have hscale₁ :
      t ^ (2 - (d : ℝ)) * t = t ^ (3 - (d : ℝ)) := by
    calc
      t ^ (2 - (d : ℝ)) * t =
          t ^ (2 - (d : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (3 - (d : ℝ)) := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring
  have hscale₂ :
      t ^ (1 - (d : ℝ)) * t ^ 2 = t ^ (3 - (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
    congr 1 <;> norm_num <;> ring
  have hrad : (∑ z ∈ L, w z) ≤ (2 * A) * t := by
    apply radial_weight_sum_le hd L t ht
    intro z hz
    have hzsmall := (Finset.mem_filter.mp hz).2
    dsimp only [t]
    linarith [norm_nonneg y]
  have hLpoint (z : Fin d → ℤ) (hz : z ∈ L) :
      k (z - y) ≤ c₁ * t ^ (2 - (d : ℝ)) := by
    have hzsmall := (Finset.mem_filter.mp hz).2
    have htri : ‖y‖ ≤ ‖z - y‖ + ‖z‖ := by
      calc
        ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - y‖ + ‖z‖ := by rw [norm_sub_rev y z]
    apply hhalf (2 - (d : ℝ)) (1 + ‖z - y‖) (by linarith)
    dsimp only [t]
    linarith
  have hL : (∑ z ∈ L, w z * k (z - y)) ≤ 2 * A * c₁ := by
    calc
      (∑ z ∈ L, w z * k (z - y)) ≤
          ∑ z ∈ L, w z * (c₁ * t ^ (2 - (d : ℝ))) :=
        Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_left (hLpoint z hz) (hw z))
      _ = (c₁ * t ^ (2 - (d : ℝ))) * ∑ z ∈ L, w z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ ≤ (c₁ * t ^ (2 - (d : ℝ))) * ((2 * A) * t) :=
        mul_le_mul_of_nonneg_left hrad
          (mul_nonneg hc₁.le (Real.rpow_nonneg ht0.le _))
      _ = (2 * A * c₁) * (t ^ (2 - (d : ℝ)) * t) := by ring
      _ = (2 * A * c₁) * t ^ (3 - (d : ℝ)) := by rw [hscale₁]
      _ ≤ 2 * A * c₁ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 2 * A * c₁)
  have hkernel :
      (∑ z ∈ H, k (z - y)) ≤ (4 * A) * (2 * t) ^ 2 := by
    apply kernel_ball_sum_le hd H y (2 * t) (by linarith)
    intro z hz
    have hzy : ‖z‖ ≤ ‖y‖ := hX z (Finset.mem_filter.mp hz).1
    calc
      ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 2 * t := by dsimp only [t]; linarith
  have hHpoint (z : Fin d → ℤ) (hz : z ∈ H) :
      w z ≤ c₂ * t ^ (1 - (d : ℝ)) := by
    have hzlarge := lt_of_not_ge (Finset.mem_filter.mp hz).2
    apply hhalf (1 - (d : ℝ)) (1 + ‖z‖) (by linarith)
    dsimp only [t]
    linarith
  have hH : (∑ z ∈ H, w z * k (z - y)) ≤ 16 * A * c₂ := by
    calc
      (∑ z ∈ H, w z * k (z - y)) ≤
          ∑ z ∈ H, (c₂ * t ^ (1 - (d : ℝ))) * k (z - y) :=
        Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_right (hHpoint z hz) (hk (z - y)))
      _ = (c₂ * t ^ (1 - (d : ℝ))) * ∑ z ∈ H, k (z - y) := by
        rw [Finset.mul_sum]
      _ ≤ (c₂ * t ^ (1 - (d : ℝ))) * ((4 * A) * (2 * t) ^ 2) :=
        mul_le_mul_of_nonneg_left hkernel
          (mul_nonneg hc₂.le (Real.rpow_nonneg ht0.le _))
      _ = (16 * A * c₂) * (t ^ (1 - (d : ℝ)) * t ^ 2) := by ring
      _ = (16 * A * c₂) * t ^ (3 - (d : ℝ)) := by rw [hscale₂]
      _ ≤ 16 * A * c₂ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 16 * A * c₂)
  have hsplit :
      (∑ z ∈ X, w z * k (z - y)) =
        (∑ z ∈ L, w z * k (z - y)) +
          (∑ z ∈ H, w z * k (z - y)) := by
    dsimp only [L, H]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hzsmall : ‖z‖ ≤ ‖y‖ / 2 <;> simp [hzsmall]
  change (∑ z ∈ X, w z * k (z - y)) ≤ _
  rw [hsplit]
  exact add_le_add hL hH

/-- The double sum (6.9). -/
theorem smoothW_energy (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ) (X : Finset (Fin d → ℤ)) (R : ℝ),
      1 ≤ β → 1 ≤ R → (∀ y ∈ X, ‖y‖ ≤ R) →
        ∑ y ∈ X, ∑ y' ∈ X, smoothW β y * smoothW β y' * (1 + ‖y - y'‖) ^ (2 - (d : ℝ)) ≤
          K * β⁻¹ ^ 2 * R := by
  classical
  obtain ⟨C, hC, hconv⟩ := truncated_radial_convolution_bound hd
  have hdR0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  let A : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * C * (2 * A), by positivity, ?_⟩
  intro β X R hβ hR hX
  have hb : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  let w : (Fin d → ℤ) → ℝ := fun y => (1 + ‖y‖) ^ (1 - (d : ℝ))
  let F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun y z =>
    smoothW β y * smoothW β z * (1 + ‖y - z‖) ^ (2 - (d : ℝ))
  have hw (y : Fin d → ℤ) : 0 ≤ w y :=
    Real.rpow_nonneg (by positivity) _
  have hp (y : Fin d → ℤ) : 0 ≤ smoothW β y := by
    unfold smoothW
    exact mul_nonneg hb (Real.rpow_nonneg (by positivity) _)
  have hF (y z : Fin d → ℤ) : 0 ≤ F y z :=
    mul_nonneg (mul_nonneg (hp y) (hp z))
      (Real.rpow_nonneg (by positivity) _)
  have hsymm (y z : Fin d → ℤ) : F y z = F z y := by
    dsimp only [F]
    rw [norm_sub_rev y z]
    ring
  have hmajor (y z : Fin d → ℤ) :
      F y z ≤ (β⁻¹ ^ 2 * w y) *
        (w z * (1 + ‖z - y‖) ^ (2 - (d : ℝ))) := by
    have hprod :
        smoothW β y * smoothW β z ≤
          (β⁻¹ * w y) * (β⁻¹ * w z) :=
      mul_le_mul
        (smoothW_le_unscaled (by omega) β hβ y)
        (smoothW_le_unscaled (by omega) β hβ z)
        (hp z) (mul_nonneg hb (hw y))
    calc
      F y z ≤
          ((β⁻¹ * w y) * (β⁻¹ * w z)) *
            (1 + ‖y - z‖) ^ (2 - (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod
          (Real.rpow_nonneg (by positivity) _)
      _ = (β⁻¹ ^ 2 * w y) *
          (w z * (1 + ‖z - y‖) ^ (2 - (d : ℝ))) := by
        rw [norm_sub_rev y z]
        ring
  have hinner (y : Fin d → ℤ) :
      (∑ z ∈ X.filter (fun z => ‖z‖ ≤ ‖y‖), F y z) ≤
        (β⁻¹ ^ 2 * w y) * C := by
    calc
      (∑ z ∈ X.filter (fun z => ‖z‖ ≤ ‖y‖), F y z) ≤
          ∑ z ∈ X.filter (fun z => ‖z‖ ≤ ‖y‖),
            (β⁻¹ ^ 2 * w y) *
              (w z * (1 + ‖z - y‖) ^ (2 - (d : ℝ))) :=
        Finset.sum_le_sum (fun z _ => hmajor y z)
      _ = (β⁻¹ ^ 2 * w y) *
          ∑ z ∈ X.filter (fun z => ‖z‖ ≤ ‖y‖),
            w z * (1 + ‖z - y‖) ^ (2 - (d : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (β⁻¹ ^ 2 * w y) * C :=
        mul_le_mul_of_nonneg_left
          (hconv (X.filter (fun z => ‖z‖ ≤ ‖y‖)) y
            (fun z hz => (Finset.mem_filter.mp hz).2))
          (mul_nonneg (sq_nonneg _) (hw y))
  have hfactor :
      (∑ y ∈ X, (β⁻¹ ^ 2 * w y) * C) =
        (β⁻¹ ^ 2 * C) * ∑ y ∈ X, w y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    ring
  have hrad : (∑ y ∈ X, w y) ≤ (2 * A) * R :=
    radial_weight_sum_le hd X R hR hX
  change (∑ y ∈ X, ∑ z ∈ X, F y z) ≤ _
  calc
    (∑ y ∈ X, ∑ z ∈ X, F y z) ≤
        2 * ∑ y ∈ X, ∑ z ∈ X.filter (fun z => ‖z‖ ≤ ‖y‖), F y z :=
      symmetric_sum_le_twice_restricted X (fun y => ‖y‖) F hF hsymm
    _ ≤ 2 * ∑ y ∈ X, (β⁻¹ ^ 2 * w y) * C :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun y _ => hinner y)) (by norm_num)
    _ = (2 * C * β⁻¹ ^ 2) * ∑ y ∈ X, w y := by
      rw [hfactor]
      ring
    _ ≤ (2 * C * β⁻¹ ^ 2) * ((2 * A) * R) :=
      mul_le_mul_of_nonneg_left hrad
        (mul_nonneg (by positivity) (sq_nonneg _))
    _ = (2 * C * (2 * A)) * β⁻¹ ^ 2 * R := by ring

/-- Split a point-weight convolution into distances at most `a` and greater than `a`. -/
private theorem pointW_convolution_bound (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a : ℝ) (X : Finset (Fin d → ℤ)) (x : Fin d → ℤ), 1 ≤ a →
        ∑ z ∈ X, pointW a z * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) ≤
          K * a ^ (1 - (d : ℝ)) := by
  classical
  obtain ⟨P, hP, hPsum⟩ := pointW_sum hd
  let B : ℝ := 4 * (2 * (d : ℝ) * 3 ^ (d - 1))
  have hdR0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B + P, add_pos hB hP, ?_⟩
  intro a X x ha
  have ha0 : 0 < a := by linarith
  let c : ℝ := a ^ (-(d : ℝ) - 1)
  have hc : 0 ≤ c := Real.rpow_nonneg ha0.le _
  have hp (z : Fin d → ℤ) : 0 ≤ pointW a z := by
    change 0 ≤ c * Real.exp (-(‖z‖ / a))
    exact mul_nonneg hc (Real.exp_pos _).le
  have hpref (z : Fin d → ℤ) : pointW a z ≤ c := by
    have hexp : Real.exp (-(‖z‖ / a)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (div_nonneg (norm_nonneg z) ha0.le)
    change c * Real.exp (-(‖z‖ / a)) ≤ c
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc
  have htail : 0 ≤ a ^ (2 - (d : ℝ)) := Real.rpow_nonneg ha0.le _
  obtain ⟨hs, hts⟩ := hPsum a ha
  have hfinite : (∑ z ∈ X, pointW a z) ≤ P * a⁻¹ :=
    (Summable.sum_le_tsum X (fun z _ => hp z) hs).trans hts
  have hsmall :
      (∑ z ∈ X,
        if ‖z - x‖ ≤ a then c * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) else 0) ≤
        c * (B * a ^ 2) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    exact kernel_ball_sum_le hd (X.filter (fun z => ‖z - x‖ ≤ a)) x a ha
      (fun z hz => (Finset.mem_filter.mp hz).2)
  have hpoint (z : Fin d → ℤ) :
      pointW a z * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) ≤
        (if ‖z - x‖ ≤ a then c * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) else 0) +
          a ^ (2 - (d : ℝ)) * pointW a z := by
    by_cases hz : ‖z - x‖ ≤ a
    · rw [if_pos hz]
      exact (mul_le_mul_of_nonneg_right (hpref z)
        (Real.rpow_nonneg (by positivity) _)).trans
        (le_add_of_nonneg_right (mul_nonneg htail (hp z)))
    · rw [if_neg hz, zero_add]
      have hdist : a ≤ 1 + ‖z - x‖ := by
        linarith [lt_of_not_ge hz]
      have hk :
          (1 + ‖z - x‖) ^ (2 - (d : ℝ)) ≤ a ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha0 hdist (by linarith)
      calc
        pointW a z * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) ≤
            pointW a z * a ^ (2 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hk (hp z)
        _ = a ^ (2 - (d : ℝ)) * pointW a z := mul_comm _ _
  have hscale₁ : c * a ^ 2 = a ^ (1 - (d : ℝ)) := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_add ha0]
    congr 1 <;> norm_num <;> ring
  have hscale₂ :
      a ^ (2 - (d : ℝ)) * a⁻¹ = a ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha0]
    congr 1 <;> ring
  calc
    ∑ z ∈ X, pointW a z * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) ≤
        ∑ z ∈ X,
          ((if ‖z - x‖ ≤ a then
              c * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) else 0) +
            a ^ (2 - (d : ℝ)) * pointW a z) :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = (∑ z ∈ X,
          if ‖z - x‖ ≤ a then c * (1 + ‖z - x‖) ^ (2 - (d : ℝ)) else 0) +
        a ^ (2 - (d : ℝ)) * ∑ z ∈ X, pointW a z := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ c * (B * a ^ 2) + a ^ (2 - (d : ℝ)) * (P * a⁻¹) :=
      add_le_add hsmall (mul_le_mul_of_nonneg_left hfinite htail)
    _ = B * (c * a ^ 2) + P * (a ^ (2 - (d : ℝ)) * a⁻¹) := by ring
    _ = (B + P) * a ^ (1 - (d : ℝ)) := by
      rw [hscale₁, hscale₂]
      ring

theorem pointW_energy (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ) (X : Finset (Fin d → ℤ)), 1 ≤ a →
      ∑ y ∈ X, ∑ y' ∈ X, pointW a y * pointW a y' * (1 + ‖y - y'‖) ^ (2 - (d : ℝ)) ≤
        K * a ^ (-(d : ℝ)) := by
  obtain ⟨P, hP, hPsum⟩ := pointW_sum hd
  obtain ⟨Q, hQ, hconv⟩ := pointW_convolution_bound hd
  refine ⟨Q * P, mul_pos hQ hP, ?_⟩
  intro a X ha
  have ha0 : 0 < a := by linarith
  have hp (y : Fin d → ℤ) : 0 ≤ pointW a y := by
    unfold pointW
    exact mul_nonneg (Real.rpow_nonneg ha0.le _) (Real.exp_pos _).le
  obtain ⟨hs, hts⟩ := hPsum a ha
  have hfinite : (∑ y ∈ X, pointW a y) ≤ P * a⁻¹ :=
    (Summable.sum_le_tsum X (fun y _ => hp y) hs).trans hts
  have hscale :
      a ^ (1 - (d : ℝ)) * a⁻¹ = a ^ (-(d : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha0]
    congr 1 <;> ring
  calc
    ∑ y ∈ X, ∑ y' ∈ X,
        pointW a y * pointW a y' * (1 + ‖y - y'‖) ^ (2 - (d : ℝ)) =
        ∑ y ∈ X, pointW a y *
          ∑ y' ∈ X, pointW a y' * (1 + ‖y' - y‖) ^ (2 - (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [norm_sub_rev y z]
      ring
    _ ≤ ∑ y ∈ X, pointW a y * (Q * a ^ (1 - (d : ℝ))) :=
      Finset.sum_le_sum (fun y _ =>
        mul_le_mul_of_nonneg_left (hconv a X y ha) (hp y))
    _ = (Q * a ^ (1 - (d : ℝ))) * ∑ y ∈ X, pointW a y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ ≤ (Q * a ^ (1 - (d : ℝ))) * (P * a⁻¹) :=
      mul_le_mul_of_nonneg_left hfinite
        (mul_nonneg hQ.le (Real.rpow_nonneg ha0.le _))
    _ = (Q * P) * (a ^ (1 - (d : ℝ)) * a⁻¹) := by ring
    _ = (Q * P) * a ^ (-(d : ℝ)) := by rw [hscale]

end HeisenbergDyson.Sums
