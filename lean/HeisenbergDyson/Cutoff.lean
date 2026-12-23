-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# A smooth cutoff on the lattice
-/

noncomputable section
open scoped BigOperators

namespace HeisenbergDyson

private lemma int_norm_eq_abs_cast (n : ℤ) : ‖n‖ = |(n : ℝ)| := by
  simp only [Int.norm_eq_abs, Int.cast_abs]

private lemma abs_abs_sub_le (s t : ℝ) : |(|s| - |t|)| ≤ |s - t| := by
  rw [abs_le]
  have h1 := abs_add_le (s - t) t
  have h2 := abs_add_le (t - s) s
  rw [sub_add_cancel] at h1 h2
  have h3 : |t - s| = |s - t| := by rw [← abs_neg (t - s), neg_sub]
  constructor <;> linarith

private def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_max_left 0 _

private lemma clamp_le_one (x : ℝ) : clamp x ≤ 1 := max_le zero_le_one (min_le_left 1 x)

private lemma clamp_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp x = 0 := by
  unfold clamp
  rw [min_eq_right (by linarith), max_eq_left hx]

private lemma clamp_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  unfold clamp
  rw [min_eq_right h1, max_eq_right h0]

private lemma clamp_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp x = 1 := by
  unfold clamp
  rw [min_eq_left hx, max_eq_right zero_le_one]

private lemma clamp_one_sub (x : ℝ) : clamp (1 - x) = 1 - clamp x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [clamp_eq_zero hx0, clamp_eq_one (by linarith)]; ring
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [clamp_eq_self hx0.le hx1, clamp_eq_self (by linarith) (by linarith)]
    · rw [clamp_eq_one hx1.le, clamp_eq_zero (by linarith)]; ring

private lemma clamp_sub_clamp_le (x y : ℝ) : clamp y - clamp x ≤ |y - x| := by
  rcases le_or_gt y x with hyx | hxy
  · have hle : clamp y ≤ clamp x := max_le_max_left 0 (min_le_min_left 1 hyx)
    have habs : 0 ≤ |y - x| := abs_nonneg _
    linarith
  · have hle : clamp y ≤ clamp x + (y - x) := by
      change max 0 (min 1 y) ≤ clamp x + (y - x)
      apply max_le
      · have := clamp_nonneg x; linarith
      · rcases le_or_gt x 1 with hx1 | hx1
        · have h1 : x ≤ clamp x := by
            unfold clamp; rw [min_eq_right hx1]; exact le_max_right 0 x
          have h2 : min 1 y ≤ y := min_le_right 1 y
          linarith
        · have h1 : 1 ≤ clamp x := by rw [clamp_eq_one hx1.le]
          have h2 : min 1 y ≤ 1 := min_le_left 1 y
          linarith
    have habs : y - x ≤ |y - x| := le_abs_self (y - x)
    linarith

private lemma abs_clamp_sub_clamp_le (x y : ℝ) : |clamp y - clamp x| ≤ |y - x| := by
  rw [abs_le]
  refine ⟨?_, clamp_sub_clamp_le x y⟩
  have h := clamp_sub_clamp_le y x
  have habs : |x - y| = |y - x| := by rw [← abs_neg (x - y), neg_sub]
  linarith

private def poly (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

private lemma poly_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ poly s ∧ poly s ≤ 1 := by
  unfold poly
  constructor
  · have h1 : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
    have h2 : 3 * s ^ 2 - 2 * s ^ 3 = s ^ 2 * (3 - 2 * s) := by ring
    linarith
  · have h1 : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) := mul_nonneg (sq_nonneg (1 - s)) (by linarith)
    have h2 : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    linarith

private lemma abs_poly_sub_poly_le {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |poly v - poly u| ≤ (3 / 2) * |v - u| := by
  have hfac : poly v - poly u = (v - u) * (3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2)) := by
    unfold poly; ring
  have hq0 : 0 ≤ 3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2) := by
    have h1 : 0 ≤ u * (3 - 2 * u - v) := mul_nonneg hu0 (by linarith)
    have h2 : 0 ≤ v * (3 - 2 * v - u) := mul_nonneg hv0 (by linarith)
    have h3 : 3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2) =
        u * (3 - 2 * u - v) + v * (3 - 2 * v - u) := by ring
    linarith
  have hq1 : 3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2) ≤ 3 / 2 := by
    have h1 : 0 ≤ (3 / 2) * (u + v - 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h2 : 0 ≤ (1 / 2) * (u - v) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h3 : 3 / 2 - (3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2)) =
        (3 / 2) * (u + v - 1) ^ 2 + (1 / 2) * (u - v) ^ 2 := by ring
    linarith
  rw [hfac, abs_mul, abs_of_nonneg hq0]
  have hmul := mul_le_mul_of_nonneg_left hq1 (abs_nonneg (v - u))
  linarith

private def ramp (x : ℝ) : ℝ := poly (clamp x)

private def ramp' (x : ℝ) : ℝ := 6 * clamp x * (1 - clamp x)

private lemma ramp_bounds (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  poly_bounds (clamp_nonneg x) (clamp_le_one x)

private lemma ramp_eq_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  unfold ramp poly; rw [clamp_eq_zero hx]; ring

private lemma ramp_eq_one {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by
  unfold ramp poly; rw [clamp_eq_one hx]; ring

private lemma ramp'_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : ramp' x = 0 := by
  unfold ramp'; rw [clamp_eq_zero hx]; ring

private lemma ramp'_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : ramp' x = 0 := by
  unfold ramp'; rw [clamp_eq_one hx]; ring

private lemma abs_ramp'_le (x : ℝ) : |ramp' x| ≤ 3 / 2 := by
  unfold ramp'
  have h0 : 0 ≤ 6 * clamp x * (1 - clamp x) :=
    mul_nonneg (mul_nonneg (by norm_num) (clamp_nonneg x)) (by linarith [clamp_le_one x])
  have hsq : 0 ≤ 6 * (clamp x - 1 / 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have heq : 3 / 2 - 6 * clamp x * (1 - clamp x) = 6 * (clamp x - 1 / 2) ^ 2 := by ring
  rw [abs_of_nonneg h0]
  linarith

private lemma abs_ramp_sub_ramp_le (x y : ℝ) : |ramp y - ramp x| ≤ (3 / 2) * |y - x| := by
  have h1 := abs_poly_sub_poly_le (clamp_nonneg x) (clamp_le_one x) (clamp_nonneg y) (clamp_le_one y)
  have h2 := abs_clamp_sub_clamp_le x y
  unfold ramp
  linarith

private lemma ramp_symm (x : ℝ) : ramp (1 - x) = 1 - ramp x := by
  unfold ramp poly
  rw [clamp_one_sub]
  ring

private lemma ramp'_symm (x : ℝ) : ramp' (1 - x) = ramp' x := by
  unfold ramp'
  rw [clamp_one_sub]
  ring

private lemma ramp_taylor_le_zero {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    |ramp y - ramp x - ramp' x * (y - x)| ≤ 3 * (y - x) ^ 2 := by
  rw [ramp_eq_zero hx, ramp'_eq_zero_of_le_zero hx]
  have heq : ramp y - 0 - 0 * (y - x) = ramp y := by ring
  rw [heq]
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [ramp_eq_zero hy0, abs_zero]
    positivity
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [abs_of_nonneg (ramp_bounds y).1]
      have hry : ramp y = 3 * y ^ 2 - 2 * y ^ 3 := by
        unfold ramp poly; rw [clamp_eq_self hy0.le hy1]
      rw [hry]
      have h1 : 0 ≤ (-x) * y := mul_nonneg (by linarith) hy0.le
      have h2 : 0 ≤ x ^ 2 := sq_nonneg x
      have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
      have hdiff : 3 * (y - x) ^ 2 - (3 * y ^ 2 - 2 * y ^ 3) =
          6 * ((-x) * y) + 3 * x ^ 2 + 2 * y ^ 3 := by ring
      linarith
    · rw [ramp_eq_one hy1.le]
      have h1 : 0 ≤ (y - x - 1) * (y - x + 1) := mul_nonneg (by linarith) (by linarith)
      have hdiff : (y - x) ^ 2 - 1 = (y - x - 1) * (y - x + 1) := by ring
      have habs : |(1 : ℝ)| = 1 := by norm_num
      rw [habs]
      linarith

private lemma ramp_taylor (x y : ℝ) :
    |ramp y - ramp x - ramp' x * (y - x)| ≤ 3 * (y - x) ^ 2 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact ramp_taylor_le_zero hx0 y
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hrx : ramp x = 3 * x ^ 2 - 2 * x ^ 3 := by
        unfold ramp poly; rw [clamp_eq_self hx0.le hx1]
      have hrpx : ramp' x = 6 * x * (1 - x) := by
        unfold ramp'; rw [clamp_eq_self hx0.le hx1]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [ramp_eq_zero hy0, hrx, hrpx, abs_le]
        constructor
        · have h1 : 0 ≤ x ^ 2 * (6 - 4 * x) := mul_nonneg (sq_nonneg x) (by linarith)
          have h2 : 0 ≤ 6 * x * (2 - x) * (-y) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (by linarith)) (by linarith)
          have h3 : 0 ≤ 3 * y ^ 2 := mul_nonneg (by norm_num) (sq_nonneg y)
          have heq : (0 - (3 * x ^ 2 - 2 * x ^ 3) - 6 * x * (1 - x) * (y - x)) +
              3 * (y - x) ^ 2 =
              x ^ 2 * (6 - 4 * x) + 6 * x * (2 - x) * (-y) + 3 * y ^ 2 := by ring
          linarith
        · have h1 : 0 ≤ 3 * y ^ 2 := mul_nonneg (by norm_num) (sq_nonneg y)
          have h2 : 0 ≤ 4 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0.le 3)
          have h3 : 0 ≤ 6 * x ^ 2 * (-y) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) (by linarith)
          have heq : 3 * (y - x) ^ 2 -
              (0 - (3 * x ^ 2 - 2 * x ^ 3) - 6 * x * (1 - x) * (y - x)) =
              3 * y ^ 2 + 4 * x ^ 3 + 6 * x ^ 2 * (-y) := by ring
          linarith
      · rcases le_or_gt y 1 with hy1 | hy1
        · have hry : ramp y = 3 * y ^ 2 - 2 * y ^ 3 := by
            unfold ramp poly; rw [clamp_eq_self hy0.le hy1]
          rw [hry, hrx, hrpx]
          have hfac : (3 * y ^ 2 - 2 * y ^ 3) - (3 * x ^ 2 - 2 * x ^ 3) -
              6 * x * (1 - x) * (y - x) = (y - x) ^ 2 * (3 - 4 * x - 2 * y) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg (y - x))]
          have hbd : |3 - 4 * x - 2 * y| ≤ 3 := by rw [abs_le]; constructor <;> linarith
          have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg (y - x))
          linarith
        · rw [ramp_eq_one hy1.le, hrx, hrpx, abs_le]
          constructor
          · have h1 : 0 ≤ 3 * (y - 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
            have h2 : 0 ≤ 4 * (1 - x) ^ 3 :=
              mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
            have h3 : 0 ≤ 6 * (1 - x) ^ 2 * (y - 1) :=
              mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
            have heq : (1 - (3 * x ^ 2 - 2 * x ^ 3) - 6 * x * (1 - x) * (y - x)) +
                3 * (y - x) ^ 2 =
                3 * (y - 1) ^ 2 + 4 * (1 - x) ^ 3 + 6 * (1 - x) ^ 2 * (y - 1) := by ring
            linarith
          · have h1 : 0 ≤ (1 - x) ^ 2 * (6 - 4 * (1 - x)) :=
              mul_nonneg (sq_nonneg _) (by linarith)
            have h2 : 0 ≤ 6 * (1 - x) * (2 - (1 - x)) * (y - 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
                (by linarith)
            have h3 : 0 ≤ 3 * (y - 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
            have heq : 3 * (y - x) ^ 2 -
                (1 - (3 * x ^ 2 - 2 * x ^ 3) - 6 * x * (1 - x) * (y - x)) =
                (1 - x) ^ 2 * (6 - 4 * (1 - x)) +
                  6 * (1 - x) * (2 - (1 - x)) * (y - 1) + 3 * (y - 1) ^ 2 := by ring
            linarith
    · have h := ramp_taylor_le_zero (x := 1 - x) (by linarith) (1 - y)
      rw [ramp_symm, ramp_symm, ramp'_symm] at h
      have heq : 1 - ramp y - (1 - ramp x) - ramp' x * (1 - y - (1 - x)) =
          -(ramp y - ramp x - ramp' x * (y - x)) := by ring
      have hsq : (1 - y - (1 - x)) ^ 2 = (y - x) ^ 2 := by ring
      rw [heq, abs_neg, hsq] at h
      exact h

private def rho (t : ℝ) : ℝ := ramp (2 - 2 * |t|)

private def rho' (t : ℝ) : ℝ :=
  if 0 ≤ t then -2 * ramp' (2 - 2 * t) else 2 * ramp' (2 + 2 * t)

private lemma rho_bounds (t : ℝ) : 0 ≤ rho t ∧ rho t ≤ 1 := ramp_bounds _

private lemma rho_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : rho t = 1 :=
  ramp_eq_one (by linarith)

private lemma rho_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : rho t = 0 :=
  ramp_eq_zero (by linarith)

private lemma rho_neg (t : ℝ) : rho (-t) = rho t := by
  unfold rho; rw [abs_neg]

private lemma rho'_neg (t : ℝ) : rho' (-t) = -rho' t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · unfold rho'
    rw [if_pos (by linarith), if_neg (by linarith)]
    have harg : 2 - 2 * (-t) = 2 + 2 * t := by ring
    rw [harg]
    ring
  · have h2 : ramp' 2 = 0 := ramp'_eq_zero_of_one_le (by norm_num)
    simp [rho', h2]
  · unfold rho'
    rw [if_neg (by linarith), if_pos ht.le]
    have harg : 2 + 2 * (-t) = 2 - 2 * t := by ring
    rw [harg]
    ring

private lemma abs_rho'_le (t : ℝ) : |rho' t| ≤ 3 := by
  unfold rho'
  split_ifs
  · rw [abs_mul]
    have h1 : |(-2 : ℝ)| = 2 := by norm_num
    have h2 := abs_ramp'_le (2 - 2 * t)
    rw [h1]; linarith
  · rw [abs_mul]
    have h1 : |(2 : ℝ)| = 2 := by norm_num
    have h2 := abs_ramp'_le (2 + 2 * t)
    rw [h1]; linarith

private lemma abs_rho_sub_rho_le (t s : ℝ) : |rho s - rho t| ≤ 3 * |s - t| := by
  have h1 : |rho s - rho t| ≤ (3 / 2) * |(2 - 2 * |s|) - (2 - 2 * |t|)| :=
    abs_ramp_sub_ramp_le (2 - 2 * |t|) (2 - 2 * |s|)
  have h2 : (2 - 2 * |s|) - (2 - 2 * |t|) = (-2) * (|s| - |t|) := by ring
  rw [h2, abs_mul] at h1
  have h3 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h3] at h1
  have h4 := abs_abs_sub_le s t
  linarith

private lemma rho_taylor_nonneg {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    |rho s - rho t - rho' t * (s - t)| ≤ 12 * (s - t) ^ 2 := by
  have hrpt : rho' t = -2 * ramp' (2 - 2 * t) := by unfold rho'; rw [if_pos ht]
  have hrt : rho t = ramp (2 - 2 * t) := by unfold rho; rw [abs_of_nonneg ht]
  rcases le_or_gt 0 s with hs | hs
  · have hrs : rho s = ramp (2 - 2 * s) := by unfold rho; rw [abs_of_nonneg hs]
    rw [hrs, hrt, hrpt]
    have h := ramp_taylor (2 - 2 * t) (2 - 2 * s)
    have heq : ramp (2 - 2 * s) - ramp (2 - 2 * t) - (-2 * ramp' (2 - 2 * t)) * (s - t) =
        ramp (2 - 2 * s) - ramp (2 - 2 * t) -
          ramp' (2 - 2 * t) * (2 - 2 * s - (2 - 2 * t)) := by ring
    have hsq : 3 * (2 - 2 * s - (2 - 2 * t)) ^ 2 = 12 * (s - t) ^ 2 := by ring
    rw [heq]
    linarith
  · rcases le_or_gt (t - s) (1 / 2) with hd | hd
    · have hts : |t| ≤ 1 / 2 := by rw [abs_of_nonneg ht]; linarith
      have hss : |s| ≤ 1 / 2 := by rw [abs_of_neg hs]; linarith
      rw [rho_eq_one hss, rho_eq_one hts, hrpt, ramp'_eq_zero_of_one_le (by linarith)]
      have h0 : (1 : ℝ) - 1 - (-2 * 0) * (s - t) = 0 := by ring
      rw [h0, abs_zero]
      positivity
    · have hdiff : |rho s - rho t| ≤ 1 := by
        have hs01 := rho_bounds s
        have ht01 := rho_bounds t
        rw [abs_le]; constructor <;> linarith
      have hterm : |rho' t * (s - t)| ≤ 3 * (t - s) := by
        rw [abs_mul]
        have hst : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
        rw [hst]
        exact mul_le_mul_of_nonneg_right (abs_rho'_le t) (by linarith)
      have htri : |rho s - rho t - rho' t * (s - t)| ≤
          |rho s - rho t| + |rho' t * (s - t)| := by
        have heq : rho s - rho t - rho' t * (s - t) =
            (rho s - rho t) + -(rho' t * (s - t)) := by ring
        rw [heq]
        calc |(rho s - rho t) + -(rho' t * (s - t))|
            ≤ |rho s - rho t| + |-(rho' t * (s - t))| := abs_add_le _ _
          _ = |rho s - rho t| + |rho' t * (s - t)| := by rw [abs_neg]
      have hquad : 12 * (s - t) ^ 2 - (1 + 3 * (t - s)) =
          12 * (t - s - 1 / 2) ^ 2 + 9 * (t - s - 1 / 2) + 1 / 2 := by ring
      have hsq : 0 ≤ (t - s - 1 / 2) ^ 2 := sq_nonneg _
      linarith

private lemma rho_taylor (t s : ℝ) :
    |rho s - rho t - rho' t * (s - t)| ≤ 12 * (s - t) ^ 2 := by
  rcases le_or_gt 0 t with ht | ht
  · exact rho_taylor_nonneg ht s
  · have h := rho_taylor_nonneg (t := -t) (by linarith) (-s)
    rw [rho_neg, rho_neg, rho'_neg] at h
    have heq : rho s - rho t - (-rho' t) * (-s - -t) =
        rho s - rho t - rho' t * (s - t) := by ring
    have hsq : (-s - -t) ^ 2 = (s - t) ^ 2 := by ring
    rw [heq, hsq] at h
    exact h

private lemma abs_rho_second_diff_le (t h : ℝ) :
    |rho (t + h) + rho (t - h) - 2 * rho t| ≤ 24 * h ^ 2 := by
  have h1 := rho_taylor t (t + h)
  have h2 := rho_taylor t (t - h)
  have hsq1 : (t + h - t) ^ 2 = h ^ 2 := by ring
  have hsq2 : (t - h - t) ^ 2 = h ^ 2 := by ring
  have heq : rho (t + h) + rho (t - h) - 2 * rho t =
      (rho (t + h) - rho t - rho' t * (t + h - t)) +
      (rho (t - h) - rho t - rho' t * (t - h - t)) := by ring
  have htri := abs_add_le
    (rho (t + h) - rho t - rho' t * (t + h - t))
    (rho (t - h) - rho t - rho' t * (t - h - t))
  rw [heq]
  linarith

private lemma prod_le_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  revert h0 h1
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro i s hi ih h0 h1
    rw [Finset.prod_insert hi]
    have h1i : f i ≤ 1 := h1 i (Finset.mem_insert_self i s)
    have h0s : ∀ j ∈ s, 0 ≤ f j := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h1s : ∀ j ∈ s, f j ≤ 1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have hprod0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg h0s
    have hprod1 : ∏ j ∈ s, f j ≤ 1 := ih h0s h1s
    calc f i * ∏ j ∈ s, f j ≤ 1 * 1 := mul_le_mul h1i hprod1 hprod0 zero_le_one
      _ = 1 := one_mul 1

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (δ : ℝ) (hdiff : ∀ i ∈ s, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * δ := by
  revert ha hb hdiff
  refine Finset.induction_on s ?_ ?_
  · intro _ _ _
    simp
  · intro i s hi ih ha hb hdiff
    have hbi := hb i (Finset.mem_insert_self i s)
    have hdi := hdiff i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hbs : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hds : ∀ j ∈ s, |a j - b j| ≤ δ := fun j hj => hdiff j (Finset.mem_insert_of_mem hj)
    have hIH := ih has hbs hds
    have hA0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg (fun j hj => (has j hj).1)
    have hA1 : ∏ j ∈ s, a j ≤ 1 :=
      prod_le_one (fun j hj => (has j hj).1) (fun j hj => (has j hj).2)
    have hcard : ((insert i s).card : ℝ) = (s.card : ℝ) + 1 := by simp [hi]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, hcard]
    have heq : a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
        (a i - b i) * (∏ j ∈ s, a j) + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [heq]
    have h1 : |(a i - b i) * ∏ j ∈ s, a j| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hA0]
      have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hdi
      calc |a i - b i| * ∏ j ∈ s, a j ≤ δ * 1 := mul_le_mul hdi hA1 hA0 hδ0
        _ = δ := mul_one δ
    have h2 : |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| ≤ (s.card : ℝ) * δ := by
      rw [abs_mul, abs_of_nonneg hbi.1]
      calc b i * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ 1 * ((s.card : ℝ) * δ) :=
            mul_le_mul hbi.2 hIH (abs_nonneg _) zero_le_one
        _ = (s.card : ℝ) * δ := one_mul _
    calc |(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
        ≤ |(a i - b i) * ∏ j ∈ s, a j| + |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := abs_add_le _ _
      _ ≤ δ + (s.card : ℝ) * δ := add_le_add h1 h2
      _ = ((s.card : ℝ) + 1) * δ := by ring

private lemma abs_prod_second_diff_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ap am a0 : ι → ℝ)
    (hap : ∀ i ∈ s, 0 ≤ ap i ∧ ap i ≤ 1)
    (ham : ∀ i ∈ s, 0 ≤ am i ∧ am i ≤ 1)
    (ha0 : ∀ i ∈ s, 0 ≤ a0 i ∧ a0 i ≤ 1)
    (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hdp : ∀ i ∈ s, |ap i - a0 i| ≤ δ)
    (hdm : ∀ i ∈ s, |am i - a0 i| ≤ δ)
    (hd2 : ∀ i ∈ s, |ap i + am i - 2 * a0 i| ≤ η) :
    |∏ i ∈ s, ap i + ∏ i ∈ s, am i - 2 * ∏ i ∈ s, a0 i| ≤
      (s.card : ℝ) * η + (s.card : ℝ) ^ 2 * δ ^ 2 := by
  revert hap ham ha0 hdp hdm hd2
  refine Finset.induction_on s ?_ ?_
  · intro _ _ _ _ _ _
    simp
    norm_num
  · intro i s hi ih hap ham ha0 hdp hdm hd2
    have ha0i := ha0 i (Finset.mem_insert_self i s)
    have hdpi := hdp i (Finset.mem_insert_self i s)
    have hdmi := hdm i (Finset.mem_insert_self i s)
    have hd2i := hd2 i (Finset.mem_insert_self i s)
    have haps : ∀ j ∈ s, 0 ≤ ap j ∧ ap j ≤ 1 := fun j hj => hap j (Finset.mem_insert_of_mem hj)
    have hams : ∀ j ∈ s, 0 ≤ am j ∧ am j ≤ 1 := fun j hj => ham j (Finset.mem_insert_of_mem hj)
    have ha0s : ∀ j ∈ s, 0 ≤ a0 j ∧ a0 j ≤ 1 := fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have hdps : ∀ j ∈ s, |ap j - a0 j| ≤ δ := fun j hj => hdp j (Finset.mem_insert_of_mem hj)
    have hdms : ∀ j ∈ s, |am j - a0 j| ≤ δ := fun j hj => hdm j (Finset.mem_insert_of_mem hj)
    have hd2s : ∀ j ∈ s, |ap j + am j - 2 * a0 j| ≤ η :=
      fun j hj => hd2 j (Finset.mem_insert_of_mem hj)
    have hIH := ih haps hams ha0s hdps hdms hd2s
    have hB0_0 : 0 ≤ ∏ j ∈ s, a0 j := Finset.prod_nonneg (fun j hj => (ha0s j hj).1)
    have hB0_1 : ∏ j ∈ s, a0 j ≤ 1 :=
      prod_le_one (fun j hj => (ha0s j hj).1) (fun j hj => (ha0s j hj).2)
    have hBp := abs_prod_sub_prod_le s ap a0 haps ha0s δ hdps
    have hBm := abs_prod_sub_prod_le s am a0 hams ha0s δ hdms
    have hcard : ((insert i s).card : ℝ) = (s.card : ℝ) + 1 := by simp [hi]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, hcard]
    have heq : ap i * (∏ j ∈ s, ap j) + am i * (∏ j ∈ s, am j) - 2 * (a0 i * ∏ j ∈ s, a0 j) =
        ((ap i + am i - 2 * a0 i) * ∏ j ∈ s, a0 j +
          a0 i * (∏ j ∈ s, ap j + ∏ j ∈ s, am j - 2 * ∏ j ∈ s, a0 j)) +
        ((ap i - a0 i) * (∏ j ∈ s, ap j - ∏ j ∈ s, a0 j) +
          (am i - a0 i) * (∏ j ∈ s, am j - ∏ j ∈ s, a0 j)) := by ring
    rw [heq]
    have t1 : |(ap i + am i - 2 * a0 i) * ∏ j ∈ s, a0 j| ≤ η := by
      rw [abs_mul, abs_of_nonneg hB0_0]
      calc |ap i + am i - 2 * a0 i| * ∏ j ∈ s, a0 j ≤ η * 1 :=
            mul_le_mul hd2i hB0_1 hB0_0 hη
        _ = η := mul_one η
    have t2 : |a0 i * (∏ j ∈ s, ap j + ∏ j ∈ s, am j - 2 * ∏ j ∈ s, a0 j)| ≤
        (s.card : ℝ) * η + (s.card : ℝ) ^ 2 * δ ^ 2 := by
      rw [abs_mul, abs_of_nonneg ha0i.1]
      calc a0 i * |∏ j ∈ s, ap j + ∏ j ∈ s, am j - 2 * ∏ j ∈ s, a0 j|
          ≤ 1 * ((s.card : ℝ) * η + (s.card : ℝ) ^ 2 * δ ^ 2) :=
            mul_le_mul ha0i.2 hIH (abs_nonneg _) zero_le_one
        _ = (s.card : ℝ) * η + (s.card : ℝ) ^ 2 * δ ^ 2 := one_mul _
    have t3 : |(ap i - a0 i) * (∏ j ∈ s, ap j - ∏ j ∈ s, a0 j)| ≤ (s.card : ℝ) * δ ^ 2 := by
      rw [abs_mul]
      calc |ap i - a0 i| * |∏ j ∈ s, ap j - ∏ j ∈ s, a0 j|
          ≤ δ * ((s.card : ℝ) * δ) := mul_le_mul hdpi hBp (abs_nonneg _) hδ
        _ = (s.card : ℝ) * δ ^ 2 := by ring
    have t4 : |(am i - a0 i) * (∏ j ∈ s, am j - ∏ j ∈ s, a0 j)| ≤ (s.card : ℝ) * δ ^ 2 := by
      rw [abs_mul]
      calc |am i - a0 i| * |∏ j ∈ s, am j - ∏ j ∈ s, a0 j|
          ≤ δ * ((s.card : ℝ) * δ) := mul_le_mul hdmi hBm (abs_nonneg _) hδ
        _ = (s.card : ℝ) * δ ^ 2 := by ring
    have htri1 := abs_add_le
      ((ap i + am i - 2 * a0 i) * ∏ j ∈ s, a0 j +
        a0 i * (∏ j ∈ s, ap j + ∏ j ∈ s, am j - 2 * ∏ j ∈ s, a0 j))
      ((ap i - a0 i) * (∏ j ∈ s, ap j - ∏ j ∈ s, a0 j) +
        (am i - a0 i) * (∏ j ∈ s, am j - ∏ j ∈ s, a0 j))
    have htri2 := abs_add_le
      ((ap i + am i - 2 * a0 i) * ∏ j ∈ s, a0 j)
      (a0 i * (∏ j ∈ s, ap j + ∏ j ∈ s, am j - 2 * ∏ j ∈ s, a0 j))
    have htri3 := abs_add_le
      ((ap i - a0 i) * (∏ j ∈ s, ap j - ∏ j ∈ s, a0 j))
      ((am i - a0 i) * (∏ j ∈ s, am j - ∏ j ∈ s, a0 j))
    have hfinal : ((s.card : ℝ) + 1) * η + ((s.card : ℝ) + 1) ^ 2 * δ ^ 2 -
        (η + ((s.card : ℝ) * η + (s.card : ℝ) ^ 2 * δ ^ 2) +
          (s.card : ℝ) * δ ^ 2 + (s.card : ℝ) * δ ^ 2) = δ ^ 2 := by ring
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    linarith

/-- A cutoff that is `1` in the ball of radius `R / 2` and `0` outside the ball of radius `R`, with
first differences of order `1 / R` and second differences of order `1 / R ^ 2`. -/
theorem exists_cutoff (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∃ χ : (Fin d → ℤ) → ℝ,
    (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y, ‖y‖ ≤ R / 2 → χ y = 1) ∧ (∀ y, R ≤ ‖y‖ → χ y = 0) ∧
    (∀ y v, |χ (y + v) - χ y| ≤ K * ‖v‖ / R) ∧
    ∀ y v, |χ (y + v) + χ (y - v) - 2 * χ y| ≤ K * ‖v‖ ^ 2 / R ^ 2 := by
  refine ⟨1 + 24 * (d : ℝ) + 9 * (d : ℝ) ^ 2, by positivity, ?_⟩
  intro R hR
  have hRpos : 0 < R := by linarith
  refine ⟨fun y => ∏ j : Fin d, rho ((y j : ℝ) / R), ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨Finset.prod_nonneg (fun j _ => (rho_bounds _).1),
      prod_le_one (fun j _ => (rho_bounds _).1) (fun j _ => (rho_bounds _).2)⟩
  · intro y hy
    apply Finset.prod_eq_one
    intro j _
    apply rho_eq_one
    have hj : |(y j : ℝ)| ≤ R / 2 := by
      have h1 : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
      rw [int_norm_eq_abs_cast] at h1
      linarith
    rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
    linarith
  · intro y hy
    have hex : ∃ j : Fin d, R ≤ |(y j : ℝ)| := by
      by_contra h
      push_neg at h
      have hlt : ‖y‖ < R :=
        (pi_norm_lt_iff hRpos).2 (fun j => by rw [int_norm_eq_abs_cast]; exact h j)
      linarith
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    apply rho_eq_zero
    rw [abs_div, abs_of_pos hRpos, le_div_iff₀ hRpos]
    linarith
  · intro y v
    have hbound := abs_prod_sub_prod_le (Finset.univ : Finset (Fin d))
      (fun j => rho (((y + v) j : ℝ) / R))
      (fun j => rho ((y j : ℝ) / R))
      (fun j _ => rho_bounds _)
      (fun j _ => rho_bounds _)
      (3 * ‖v‖ / R)
      (fun j _ => by
        have hstep := abs_rho_sub_rho_le ((y j : ℝ) / R) (((y + v) j : ℝ) / R)
        have hsub : ((y + v) j : ℝ) / R - (y j : ℝ) / R = (v j : ℝ) / R := by
          simp only [Pi.add_apply, Int.cast_add]; ring
        rw [hsub, abs_div, abs_of_pos hRpos] at hstep
        have hvj : |(v j : ℝ)| ≤ ‖v‖ := by
          rw [← int_norm_eq_abs_cast]; exact norm_le_pi_norm v j
        have hdiv : |(v j : ℝ)| / R ≤ ‖v‖ / R := div_le_div_of_nonneg_right hvj hRpos.le
        calc |rho (((y + v) j : ℝ) / R) - rho ((y j : ℝ) / R)|
            ≤ 3 * (|(v j : ℝ)| / R) := hstep
          _ ≤ 3 * (‖v‖ / R) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ = 3 * ‖v‖ / R := by ring)
    simp only [Finset.card_univ, Fintype.card_fin] at hbound
    have hnv : 0 ≤ ‖v‖ / R := div_nonneg (norm_nonneg v) hRpos.le
    have hK : 3 * (d : ℝ) ≤ 1 + 24 * (d : ℝ) + 9 * (d : ℝ) ^ 2 := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
      linarith
    calc |∏ j : Fin d, rho (((y + v) j : ℝ) / R) - ∏ j : Fin d, rho ((y j : ℝ) / R)|
        ≤ (d : ℝ) * (3 * ‖v‖ / R) := hbound
      _ = (3 * (d : ℝ)) * (‖v‖ / R) := by ring
      _ ≤ (1 + 24 * (d : ℝ) + 9 * (d : ℝ) ^ 2) * (‖v‖ / R) :=
          mul_le_mul_of_nonneg_right hK hnv
      _ = (1 + 24 * (d : ℝ) + 9 * (d : ℝ) ^ 2) * ‖v‖ / R := by ring
  · intro y v
    have hδ : 0 ≤ 3 * ‖v‖ / R := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) hRpos.le
    have hη : 0 ≤ 24 * (‖v‖ / R) ^ 2 := by positivity
    have hbound := abs_prod_second_diff_le (Finset.univ : Finset (Fin d))
      (fun j => rho (((y + v) j : ℝ) / R))
      (fun j => rho (((y - v) j : ℝ) / R))
      (fun j => rho ((y j : ℝ) / R))
      (fun j _ => rho_bounds _)
      (fun j _ => rho_bounds _)
      (fun j _ => rho_bounds _)
      (3 * ‖v‖ / R)
      (24 * (‖v‖ / R) ^ 2)
      hδ hη
      (fun j _ => by
        have hstep := abs_rho_sub_rho_le ((y j : ℝ) / R) (((y + v) j : ℝ) / R)
        have hsub : ((y + v) j : ℝ) / R - (y j : ℝ) / R = (v j : ℝ) / R := by
          simp only [Pi.add_apply, Int.cast_add]; ring
        rw [hsub, abs_div, abs_of_pos hRpos] at hstep
        have hvj : |(v j : ℝ)| ≤ ‖v‖ := by
          rw [← int_norm_eq_abs_cast]; exact norm_le_pi_norm v j
        have hdiv : |(v j : ℝ)| / R ≤ ‖v‖ / R := div_le_div_of_nonneg_right hvj hRpos.le
        calc |rho (((y + v) j : ℝ) / R) - rho ((y j : ℝ) / R)|
            ≤ 3 * (|(v j : ℝ)| / R) := hstep
          _ ≤ 3 * (‖v‖ / R) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ = 3 * ‖v‖ / R := by ring)
      (fun j _ => by
        have hstep := abs_rho_sub_rho_le ((y j : ℝ) / R) (((y - v) j : ℝ) / R)
        have hsub : ((y - v) j : ℝ) / R - (y j : ℝ) / R = -((v j : ℝ) / R) := by
          simp only [Pi.sub_apply, Int.cast_sub]; ring
        rw [hsub, abs_neg, abs_div, abs_of_pos hRpos] at hstep
        have hvj : |(v j : ℝ)| ≤ ‖v‖ := by
          rw [← int_norm_eq_abs_cast]; exact norm_le_pi_norm v j
        have hdiv : |(v j : ℝ)| / R ≤ ‖v‖ / R := div_le_div_of_nonneg_right hvj hRpos.le
        calc |rho (((y - v) j : ℝ) / R) - rho ((y j : ℝ) / R)|
            ≤ 3 * (|(v j : ℝ)| / R) := hstep
          _ ≤ 3 * (‖v‖ / R) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ = 3 * ‖v‖ / R := by ring)
      (fun j _ => by
        have hp : ((y + v) j : ℝ) / R = (y j : ℝ) / R + (v j : ℝ) / R := by
          simp only [Pi.add_apply, Int.cast_add]; ring
        have hm : ((y - v) j : ℝ) / R = (y j : ℝ) / R - (v j : ℝ) / R := by
          simp only [Pi.sub_apply, Int.cast_sub]; ring
        rw [hp, hm]
        have hstep := abs_rho_second_diff_le ((y j : ℝ) / R) ((v j : ℝ) / R)
        have hvj : |(v j : ℝ)| ≤ ‖v‖ := by
          rw [← int_norm_eq_abs_cast]; exact norm_le_pi_norm v j
        have hdiv : |(v j : ℝ)| / R ≤ ‖v‖ / R := div_le_div_of_nonneg_right hvj hRpos.le
        have hsq : ((v j : ℝ) / R) ^ 2 ≤ (‖v‖ / R) ^ 2 := by
          rw [← sq_abs ((v j : ℝ) / R), abs_div, abs_of_pos hRpos, sq, sq]
          exact mul_le_mul hdiv hdiv (div_nonneg (abs_nonneg _) hRpos.le)
            (div_nonneg (norm_nonneg _) hRpos.le)
        linarith)
    simp only [Finset.card_univ, Fintype.card_fin] at hbound
    have hnv2 : 0 ≤ ‖v‖ ^ 2 / R ^ 2 := by positivity
    calc |∏ j : Fin d, rho (((y + v) j : ℝ) / R) +
          ∏ j : Fin d, rho (((y - v) j : ℝ) / R) -
          2 * ∏ j : Fin d, rho ((y j : ℝ) / R)|
        ≤ (d : ℝ) * (24 * (‖v‖ / R) ^ 2) + (d : ℝ) ^ 2 * (3 * ‖v‖ / R) ^ 2 := hbound
      _ = (24 * (d : ℝ) + 9 * (d : ℝ) ^ 2) * (‖v‖ ^ 2 / R ^ 2) := by ring
      _ ≤ (1 + 24 * (d : ℝ) + 9 * (d : ℝ) ^ 2) * (‖v‖ ^ 2 / R ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hnv2
      _ = (1 + 24 * (d : ℝ) + 9 * (d : ℝ) ^ 2) * ‖v‖ ^ 2 / R ^ 2 := by ring

end HeisenbergDyson
