-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Logarithms of finite sums of exponentials

For positive weights `w` the function `h ↦ log (∑ w k * exp (a k * h))` is convex, and it is
Lipschitz with the constant `M` if `|a k| ≤ M`. Both properties pass to pointwise limits, and a
convex function on the line has a right derivative everywhere.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace HeisenbergDyson.LogSum

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `log (∑ w k * exp (a k * h))`. -/
def logSum (w a : ι → ℝ) (h : ℝ) : ℝ := Real.log (∑ k, w k * Real.exp (a k * h))

lemma sum_pos {w : ι → ℝ} (hw : ∀ k, 0 < w k) (a : ι → ℝ) (h : ℝ) :
    0 < ∑ k, w k * Real.exp (a k * h) :=
  Finset.sum_pos (fun k _ => mul_pos (hw k) (Real.exp_pos _)) Finset.univ_nonempty

theorem logSum_convex {w : ι → ℝ} (hw : ∀ k, 0 < w k) (a : ι → ℝ) :
    ConvexOn ℝ Set.univ (logSum w a) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  set u := logSum w a x with hu
  set v := logSum w a y with hv
  have hux : ∑ k, w k * Real.exp (a k * x) = Real.exp u :=
    (Real.exp_log (sum_pos hw a x)).symm
  have hvy : ∑ k, w k * Real.exp (a k * y) = Real.exp v :=
    (Real.exp_log (sum_pos hw a y)).symm
  have hterm : ∀ k, w k * Real.exp (a k * (s * x + t * y)) ≤
      Real.exp (s * u + t * v) * (s * (w k * Real.exp (a k * x) * Real.exp (-u)) +
        t * (w k * Real.exp (a k * y) * Real.exp (-v))) := by
    intro k
    have h1 := convexOn_exp.2 (Set.mem_univ (a k * x - u)) (Set.mem_univ (a k * y - v)) hs ht hst
    simp only [smul_eq_mul] at h1
    have h2 : Real.exp (a k * (s * x + t * y)) =
        Real.exp (s * u + t * v) * Real.exp (s * (a k * x - u) + t * (a k * y - v)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left h1
      (mul_pos (hw k) (Real.exp_pos (s * u + t * v))).le
    calc w k * Real.exp (a k * (s * x + t * y)) = w k * Real.exp (s * u + t * v) *
          Real.exp (s * (a k * x - u) + t * (a k * y - v)) := by rw [h2]; ring
      _ ≤ _ := h3
      _ = _ := by rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add (a k * x),
        Real.exp_add (a k * y)]; ring
  have hsum : ∑ k, w k * Real.exp (a k * (s * x + t * y)) ≤ Real.exp (s * u + t * v) := by
    refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, hux, hvy, ← Real.exp_add, ← Real.exp_add]
    simp [hst]
  exact (Real.log_le_iff_le_exp (sum_pos hw a _)).mpr hsum

lemma logSum_le {w : ι → ℝ} (hw : ∀ k, 0 < w k) {a : ι → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M)
    (x y : ℝ) : logSum w a x ≤ logSum w a y + M * |x - y| := by
  have h1 : ∑ k, w k * Real.exp (a k * x) ≤
      Real.exp (M * |x - y|) * ∑ k, w k * Real.exp (a k * y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h2 : a k * x ≤ M * |x - y| + a k * y := by
      have : a k * (x - y) ≤ M * |x - y| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)))
      linarith
    calc w k * Real.exp (a k * x) ≤ w k * Real.exp (M * |x - y| + a k * y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (hw k).le
      _ = _ := by rw [Real.exp_add]; ring
  have h3 := Real.log_le_log (sum_pos hw a x) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (sum_pos hw a y).ne', Real.log_exp] at h3
  unfold logSum
  linarith

theorem logSum_lipschitz {w : ι → ℝ} (hw : ∀ k, 0 < w k) {a : ι → ℝ} {M : ℝ}
    (ha : ∀ k, |a k| ≤ M) (x y : ℝ) : |logSum w a x - logSum w a y| ≤ M * |x - y| := by
  rw [abs_le]
  have h1 := logSum_le hw ha x y
  have h2 := logSum_le hw ha y x
  rw [abs_sub_comm y x] at h2
  constructor <;> linarith

/-! ### Limits -/

theorem convexOn_of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, ConvexOn ℝ Set.univ (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  refine le_of_tendsto_of_tendsto' (h _) (((h x).const_smul s).add ((h y).const_smul t)) ?_
  intro n
  exact (hf n).2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst

theorem lipschitz_of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ}
    (hf : ∀ n x y, |f n x - f n y| ≤ M * |x - y|)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x y : ℝ) :
    |g x - g y| ≤ M * |x - y| :=
  le_of_tendsto' ((h x).sub (h y)).abs fun n => hf n x y

theorem right_differentiable {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : ℝ) :
    DifferentiableWithinAt ℝ g (Set.Ici x) x := by
  have h := hg.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)
  exact (hasDerivWithinAt_Ioi_iff_Ici.mp h).differentiableWithinAt

end HeisenbergDyson.LogSum
