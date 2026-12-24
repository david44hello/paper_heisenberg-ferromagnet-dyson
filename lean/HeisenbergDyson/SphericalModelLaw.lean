-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# A uniform level of a random total spin

`W j` is the probability of the total spin `j / 2`, for `j ≤ N`. Given `j`, the third component is
uniform on the `j + 1` levels `i - j / 2`. Everything is divided by the volume `V`. This file has the
finite law of the pair (total spin, third component), its exponential tilts, and the limit laws when the
total spin per volume concentrates at a radius `m > 0`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open MeasureTheory Set Filter

namespace HeisenbergDyson.Spherical

/-! ### Measures with finitely many atoms -/

section Atoms
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

/-- The law of `x` under the weights `w`. -/
def atoms (w x : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

lemma atoms_apply (w x : ι → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    atoms w x s = ∑ i, ENNReal.ofReal (if x i ∈ s then w i else 0) := by
  rw [atoms, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, indicator_apply]
  split_ifs <;> simp

lemma atoms_toReal (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (atoms w x s).toReal = ∑ i, if x i ∈ s then w i else 0 := by
  rw [atoms_apply w x hs, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal ?_
  split_ifs
  exacts [hw i, le_rfl]

lemma atoms_prob (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (x : ι → ℝ) :
    IsProbabilityMeasure (atoms w x) := by
  refine ⟨?_⟩
  rw [atoms_apply w x MeasurableSet.univ]
  simp only [mem_univ, if_true]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, h1, ENNReal.ofReal_one]

lemma atoms_eq_zero (w : ι → ℝ) {x : ι → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ i, x i ∉ s) : atoms w x s = 0 := by
  rw [atoms_apply w x hs]
  simp [h]

lemma atoms_integral (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(atoms w x) = ∑ i, w i * f (x i) := by
  rw [atoms, integral_finset_sum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

lemma atoms_setIntegral (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) (f : ℝ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫ t in s, f t ∂(atoms w x) = ∑ i, (if x i ∈ s then w i else 0) * f (x i) := by
  rw [← integral_indicator hs, atoms_integral hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_apply]
  split_ifs <;> simp

end Atoms

/-! ### The levels -/

/-- The pairs `(j, i)` with `i ≤ j ≤ N`: the total spin `j / 2` and the level `i - j / 2`. -/
abbrev Level (N : ℕ) := Σ j : Fin (N + 1), Fin (j.val + 1)

variable {N : ℕ}

/-- The probability of a level. -/
def wt (W : ℕ → ℝ) (i : Level N) : ℝ := W i.1.val / ((i.1.val : ℝ) + 1)

/-- The total spin per volume. -/
def rad (V : ℝ) (i : Level N) : ℝ := (i.1.val : ℝ) / 2 / V

/-- The third component per volume. -/
def comp (V : ℝ) (i : Level N) : ℝ := ((i.2.val : ℝ) - (i.1.val : ℝ) / 2) / V

lemma level_sum {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∑ i : Level N, F i.1.val i.2.val =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), F j i := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun j => ∑ i ∈ Finset.range (j + 1), F j i) (N + 1)]
  exact Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (F j.val) (j.val + 1)

/-- A mean over the levels, first over the level and then over the total spin. -/
lemma level_mean (W : ℕ → ℝ) (V : ℝ) (F : ℝ → ℝ → ℝ) :
    ∑ i : Level N, wt W i * F (rad V i) (comp V i) =
      ∑ j ∈ Finset.range (N + 1), W j * (((j : ℝ) + 1)⁻¹ *
        ∑ i ∈ Finset.range (j + 1), F ((j : ℝ) / 2 / V) (((i : ℝ) - (j : ℝ) / 2) / V)) := by
  refine (level_sum (fun j i => W j / ((j : ℝ) + 1) *
    F ((j : ℝ) / 2 / V) (((i : ℝ) - (j : ℝ) / 2) / V))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

lemma level_mean_rad (W : ℕ → ℝ) (V : ℝ) (F : ℝ → ℝ) :
    ∑ i : Level N, wt W i * F (rad V i) =
      ∑ j ∈ Finset.range (N + 1), W j * F ((j : ℝ) / 2 / V) := by
  rw [level_mean W V fun r _ => F r]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- A law of the total spin on `0, …, N`. -/
structure SpinLaw (N : ℕ) (W : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ W j
  total : ∑ j ∈ Finset.range (N + 1), W j = 1

section Fixed
variable {W : ℕ → ℝ} {V S : ℝ}

lemma wt_nonneg (h : SpinLaw N W) (i : Level N) : 0 ≤ wt W i :=
  div_nonneg (h.nonneg _) (by positivity)

lemma wt_total (h : SpinLaw N W) : ∑ i : Level N, wt W i = 1 := by
  have h1 := level_mean_rad (N := N) W 1 fun _ => 1
  simpa [h.total] using h1

lemma rad_nonneg (hV : 0 < V) (i : Level N) : 0 ≤ rad V i := by unfold rad; positivity

lemma rad_le (hV : 0 < V) (hN : (N : ℝ) = 2 * S * V) (i : Level N) : rad V i ≤ S := by
  have h1 : ((i.1.val : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 i.1.isLt
  rw [rad, div_le_iff₀ hV]
  linarith

lemma abs_comp_le (hV : 0 < V) (i : Level N) : |comp V i| ≤ rad V i := by
  have h1 : ((i.2.val : ℕ) : ℝ) ≤ i.1.val := by exact_mod_cast Nat.lt_succ_iff.1 i.2.isLt
  have h2 : (0 : ℝ) ≤ (i.2.val : ℕ) := Nat.cast_nonneg _
  rw [comp, rad, abs_div, abs_of_pos hV]
  gcongr
  rw [abs_le]
  constructor <;> linarith

lemma abs_comp_le_spin (hV : 0 < V) (hN : (N : ℝ) = 2 * S * V) (i : Level N) : |comp V i| ≤ S :=
  (abs_comp_le hV i).trans (rad_le hV hN i)

/-- Reversing the levels of each total spin. -/
def reverse (N : ℕ) : Level N ≃ Level N := Equiv.sigmaCongrRight fun _ => Fin.revPerm

lemma wt_reverse (W : ℕ → ℝ) (i : Level N) : wt W (reverse N i) = wt W i := rfl
lemma rad_reverse (V : ℝ) (i : Level N) : rad V (reverse N i) = rad V i := rfl

lemma comp_reverse (V : ℝ) (i : Level N) : comp V (reverse N i) = -comp V i := by
  have h1 : ((reverse N i).2.val : ℝ) = (i.1.val : ℝ) - i.2.val := by
    have h2 : (reverse N i).2.val = (Fin.rev i.2).val := rfl
    have h3 : (Fin.rev i.2).val + i.2.val = i.1.val := by
      have := i.2.isLt
      rw [Fin.val_rev]
      omega
    have h4 : ((Fin.rev i.2).val : ℝ) + i.2.val = i.1.val := by exact_mod_cast h3
    rw [h2]
    linarith
  have h2 : ((reverse N i).1.val : ℝ) = i.1.val := rfl
  rw [comp, comp, h1, h2]
  ring

/-! ### The partition ratio -/

/-- `Φ (t)`, the mean of `exp (t y)`. -/
def phi (N : ℕ) (W : ℕ → ℝ) (V : ℝ) (t : ℂ) : ℂ :=
  ∑ i : Level N, (wt W i : ℂ) * Complex.exp (t * comp V i)

/-- `Φ` on the real line. -/
def rphi (N : ℕ) (W : ℕ → ℝ) (V : ℝ) (x : ℝ) : ℝ :=
  ∑ i : Level N, wt W i * Real.exp (x * comp V i)

lemma phi_ofReal (N : ℕ) (W : ℕ → ℝ) (V x : ℝ) : phi N W V x = (rphi N W V x : ℂ) := by
  simp [phi, rphi]

lemma phi_ofReal_re (N : ℕ) (W : ℕ → ℝ) (V x : ℝ) : (phi N W V x).re = rphi N W V x := by
  rw [phi_ofReal, Complex.ofReal_re]

lemma phi_differentiable (N : ℕ) (W : ℕ → ℝ) (V : ℝ) : Differentiable ℂ (phi N W V) := by
  unfold phi
  fun_prop

lemma phi_neg (N : ℕ) (W : ℕ → ℝ) (V : ℝ) (t : ℂ) : phi N W V (-t) = phi N W V t := by
  unfold phi
  rw [← (reverse N).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wt_reverse, comp_reverse]
  congr 2
  push_cast
  ring

lemma rphi_neg (N : ℕ) (W : ℕ → ℝ) (V x : ℝ) : rphi N W V (-x) = rphi N W V x := by
  rw [← phi_ofReal_re, ← phi_ofReal_re, Complex.ofReal_neg, phi_neg]

lemma phi_imag (N : ℕ) (W : ℕ → ℝ) (V y : ℝ) : (phi N W V (Complex.I * y)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  conv_rhs => rw [← phi_neg]
  unfold phi
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, neg_mul]

lemma phi_bound (h : SpinLaw N W) (hV : 0 < V) (hN : (N : ℝ) = 2 * S * V) (t : ℂ) :
    ‖phi N W V t‖ ≤ Real.exp (S * |t.re|) := by
  have h1 : ∀ i : Level N, ‖(wt W i : ℂ) * Complex.exp (t * comp V i)‖ ≤
      wt W i * Real.exp (S * |t.re|) := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h i), Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (wt_nonneg h i)
    have h2 : (t * (comp V i : ℂ)).re = t.re * comp V i := by simp
    rw [h2]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_comp_le_spin hV hN i) (abs_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
  rw [← Finset.sum_mul, wt_total h, one_mul]

lemma phi_series (N : ℕ) (W : ℕ → ℝ) (V : ℝ) (t : ℂ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) *
      ((∑ i : Level N, wt W i * comp V i ^ k : ℝ) : ℂ)) (phi N W V t) := by
  have h1 : HasSum (fun k : ℕ => ∑ i : Level N, (wt W i : ℂ) *
      ((t * comp V i) ^ k / (k.factorial : ℂ))) (phi N W V t) := by
    refine hasSum_sum fun i _ => HasSum.mul_left _ ?_
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (t * comp V i)
    rwa [← Complex.exp_eq_exp_ℂ] at this
  refine h1.congr_fun fun k => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma one_le_rphi (h : SpinLaw N W) (V x : ℝ) : 1 ≤ rphi N W V x := by
  have h1 : 2 * rphi N W V x = ∑ i : Level N, wt W i *
      (Real.exp (x * comp V i) + Real.exp (-(x * comp V i))) := by
    rw [two_mul]
    nth_rw 2 [← rphi_neg]
    unfold rphi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_mul]
    ring
  have h2 : 2 * ∑ i : Level N, wt W i ≤ 2 * rphi N W V x := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := Real.one_le_cosh (x * comp V i)
    rw [Real.cosh_eq] at h3
    nlinarith [wt_nonneg h i]
  rw [wt_total h] at h2
  linarith

lemma rphi_pos (h : SpinLaw N W) (V x : ℝ) : 0 < rphi N W V x :=
  one_pos.trans_le (one_le_rphi h V x)

lemma rphi_zero (h : SpinLaw N W) (V : ℝ) : rphi N W V 0 = 1 := by simp [rphi, wt_total h]

/-! ### Exponential tilts -/

/-- The weights tilted by `exp (ξ y)`. -/
def tilt (N : ℕ) (W : ℕ → ℝ) (V ξ : ℝ) (i : Level N) : ℝ :=
  wt W i * Real.exp (ξ * comp V i) / rphi N W V ξ

lemma tilt_nonneg (h : SpinLaw N W) (V ξ : ℝ) (i : Level N) : 0 ≤ tilt N W V ξ i :=
  div_nonneg (mul_nonneg (wt_nonneg h i) (Real.exp_pos _).le) (rphi_pos h V ξ).le

lemma tilt_total (h : SpinLaw N W) (V ξ : ℝ) : ∑ i : Level N, tilt N W V ξ i = 1 := by
  unfold tilt
  rw [← Finset.sum_div]
  exact div_self (rphi_pos h V ξ).ne'

lemma tilt_zero (h : SpinLaw N W) (V : ℝ) (i : Level N) : tilt N W V 0 i = wt W i := by
  rw [tilt, rphi_zero h]
  simp

/-- The probability of a large total spin after the tilt. -/
def tiltUpper (N : ℕ) (W : ℕ → ℝ) (V ξ a : ℝ) : ℝ :=
  ∑ i : Level N, if a < rad V i then tilt N W V ξ i else 0

lemma tiltUpper_nonneg (h : SpinLaw N W) (V ξ a : ℝ) : 0 ≤ tiltUpper N W V ξ a := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  exacts [tilt_nonneg h V ξ i, le_rfl]

lemma tiltUpper_zero (h : SpinLaw N W) (V a : ℝ) : tiltUpper N W V 0 a =
    ∑ i : Level N, if a < rad V i then wt W i else 0 := by
  simp only [tiltUpper, tilt_zero h]

lemma tiltUpper_le_one (h : SpinLaw N W) (V ξ a : ℝ) : tiltUpper N W V ξ a ≤ 1 := by
  rw [← tilt_total h V ξ]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  exacts [le_rfl, tilt_nonneg h V ξ i]

/-- The tilt changes a probability at most by the factor `exp (S ξ)`. -/
lemma tiltUpper_le (h : SpinLaw N W) (hV : 0 < V) (hN : (N : ℝ) = 2 * S * V) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (a : ℝ) : tiltUpper N W V ξ a ≤ Real.exp (S * ξ) * tiltUpper N W V 0 a := by
  rw [tiltUpper_zero h, tiltUpper, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · rw [tilt, div_le_iff₀ (rphi_pos h V ξ)]
    have h1 : Real.exp (ξ * comp V i) ≤ Real.exp (S * ξ) := by
      rw [Real.exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_comp_le_spin hV hN i)) hξ
    have h2 := wt_nonneg h i
    calc _ ≤ wt W i * Real.exp (S * ξ) := by gcongr
      _ = Real.exp (S * ξ) * wt W i * 1 := by ring
      _ ≤ _ := by
        gcongr
        exact one_le_rphi h V ξ
  · simp

/-- The mean square of the total spin after the tilt. -/
lemma tilt_square_le (h : SpinLaw N W) (hV : 0 < V) (hS : 0 ≤ S) (hN : (N : ℝ) = 2 * S * V)
    (ξ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i : Level N, tilt N W V ξ i * (rad V i ^ 2 + rad V i / V) ≤
      a ^ 2 + S ^ 2 * tiltUpper N W V ξ a + S / V := by
  have h1 : ∀ i : Level N, tilt N W V ξ i * (rad V i ^ 2 + rad V i / V) ≤
      tilt N W V ξ i * (a ^ 2 + S / V) + S ^ 2 * if a < rad V i then tilt N W V ξ i else 0 := by
    intro i
    have h2 := tilt_nonneg h V ξ i
    have h3 := rad_nonneg hV i
    have h4 := rad_le hV hN i
    have h5 : rad V i / V ≤ S / V := by gcongr
    split_ifs with h6
    · have h7 : rad V i ^ 2 ≤ S ^ 2 := by gcongr
      nlinarith [mul_nonneg h2 (sq_nonneg a)]
    · have h7 : rad V i ^ 2 ≤ a ^ 2 := by
        have := not_lt.1 h6
        gcongr
      nlinarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tilt_total h, ← Finset.mul_sum, tiltUpper]
  ring

/-- The square of the third component is at most the square of the total spin. -/
lemma tilt_transverse_nonneg (h : SpinLaw N W) (hV : 0 < V) (ξ : ℝ) :
    0 ≤ ∑ i : Level N, tilt N W V ξ i * (rad V i ^ 2 + rad V i / V - comp V i ^ 2) := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (tilt_nonneg h V ξ i) ?_
  have h1 : comp V i ^ 2 ≤ rad V i ^ 2 := sq_le_sq' (abs_le.1 (abs_comp_le hV i)).1
    (abs_le.1 (abs_comp_le hV i)).2
  have h2 : 0 ≤ rad V i / V := div_nonneg (rad_nonneg hV i) hV.le
  linarith

/-- **The bound for a large total spin** by the partition ratio: only the top level is used. -/
lemma upper_le_rphi (h : SpinLaw N W) (V : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℝ) :
    tiltUpper N W V 0 a ≤ ((N : ℝ) + 1) * Real.exp (-(ξ * a)) * rphi N W V ξ := by
  have h1 : tiltUpper N W V 0 a =
      ∑ j ∈ Finset.range (N + 1), W j * if a < (j : ℝ) / 2 / V then 1 else 0 := by
    rw [tiltUpper_zero h, ← level_mean_rad W V fun r => if a < r then (1 : ℝ) else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h2 : rphi N W V ξ = ∑ j ∈ Finset.range (N + 1), W j * (((j : ℝ) + 1)⁻¹ *
      ∑ i ∈ Finset.range (j + 1), Real.exp (ξ * (((i : ℝ) - (j : ℝ) / 2) / V))) :=
    level_mean W V fun _ y => Real.exp (ξ * y)
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h3 : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h4 : Real.exp (ξ * ((j : ℝ) / 2 / V)) ≤
      ∑ i ∈ Finset.range (j + 1), Real.exp (ξ * (((i : ℝ) - (j : ℝ) / 2) / V)) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun i : ℕ => Real.exp (ξ * (((i : ℝ) - (j : ℝ) / 2) / V)))
      (fun i _ => (Real.exp_pos _).le) (Finset.self_mem_range_succ j))
    congr 2
    ring
  have h5 := h.nonneg j
  split_ifs with h6
  · have h7 : Real.exp (ξ * a) ≤ Real.exp (ξ * ((j : ℝ) / 2 / V)) := by gcongr
    have h8 : (1 : ℝ) ≤ ((N : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    have h9 : 1 ≤ Real.exp (-(ξ * a)) *
        ∑ i ∈ Finset.range (j + 1), Real.exp (ξ * (((i : ℝ) - (j : ℝ) / 2) / V)) := by
      calc (1 : ℝ) = Real.exp (-(ξ * a)) * Real.exp (ξ * a) := by rw [← Real.exp_add]; simp
        _ ≤ _ := by
          gcongr
          exact h7.trans h4
    calc W j * 1 ≤ W j * ((((N : ℝ) + 1) * ((j : ℝ) + 1)⁻¹) * (Real.exp (-(ξ * a)) *
          ∑ i ∈ Finset.range (j + 1), Real.exp (ξ * (((i : ℝ) - (j : ℝ) / 2) / V)))) := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le h8 h9
      _ = _ := by ring
  · rw [mul_zero]
    positivity

end Fixed

end HeisenbergDyson.Spherical
