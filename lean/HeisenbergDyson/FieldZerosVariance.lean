-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.SlotTrace
import HeisenbergDyson.SpinRotation
import HeisenbergDyson.TorusLimit
import HeisenbergDyson.HoloLog

/-!
# The variance of a longitudinal sum from a region without zeros

A finite probability vector `p` with values `t` of mean zero has a variance of at most `64 M / b`, if
`|t| ≤ M` and the exponential moment `∑ p exp (z t)` has no zero for `|z| < b`. For a Hermitian matrix
that commutes with the total spin, and whose trace against fields of positive real part does not vanish,
this bounds the mean square of `∑ g_x S_x³` in the Gibbs state with the field `h`.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter Topology

namespace HeisenbergDyson.Variance

open private quotient_bound complex_exp_intertwines from HeisenbergDyson.TorusLimit
open private exp_conj_unitary totalSpin_isHermitian exp_isHermitian_posSemidef_and_trace_pos
  from HeisenbergDyson.SpinRotation

/-! ### Exponential moments of a finite probability vector -/

lemma one_add_sq_div_two_le_cosh (u : ℝ) :
    1 + u ^ 2 / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
  have h1 : (Real.exp u + Real.exp (-u)) / 2 = 1 + 2 * Real.sinh (u / 2) ^ 2 := by
    rw [← Real.cosh_eq, show u = 2 * (u / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring_nf
  have h2 : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 := by
    refine sq_le_sq.2 ?_
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  rw [h1]
  linarith

section Moments
variable {I : Type*} [Fintype I] {p u : I → ℝ}

/-- The exponential moment. -/
def moment (p u : I → ℝ) (z : ℂ) : ℂ := ∑ i, (p i : ℂ) * Complex.exp (z * (u i : ℂ))

lemma moment_deriv (p u : I → ℝ) (z : ℂ) : HasDerivAt (moment p u)
    (∑ i, (p i : ℂ) * (Complex.exp (z * (u i : ℂ)) * (u i : ℂ))) z := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hd := (((hasDerivAt_id z).mul_const (u i : ℂ)).cexp).const_mul (p i : ℂ)
  simpa only [id, one_mul] using hd

lemma moment_zero (hsum : ∑ i, p i = 1) : moment p u 0 = 1 := by
  simp only [moment, zero_mul, Complex.exp_zero, mul_one]
  exact_mod_cast hsum

lemma moment_deriv_zero (hmean : ∑ i, p i * u i = 0) : HasDerivAt (moment p u) 0 0 := by
  have h := moment_deriv p u 0
  simp only [zero_mul, Complex.exp_zero, one_mul] at h
  have h0 : ∑ i, (p i : ℂ) * (u i : ℂ) = 0 := by exact_mod_cast hmean
  rwa [h0] at h

lemma moment_norm_le (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {B : ℝ} (hu : ∀ i, |u i| ≤ B)
    (z : ℂ) : ‖moment p u z‖ ≤ Real.exp (‖z‖ * B) := by
  have h1 (i : I) : ‖(p i : ℂ) * Complex.exp (z * (u i : ℂ))‖ ≤ p i * Real.exp (‖z‖ * B) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i), Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp i)
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
  rw [← Finset.sum_mul, hsum, one_mul]

/-- Without zeros in the unit disc the moment is `1 + O(|z|²)` with a constant linear in the bound. -/
lemma moment_le (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hmean : ∑ i, p i * u i = 0) {B : ℝ}
    (hB : 0 < B) (hu : ∀ i, |u i| ≤ B) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, moment p u z ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1 / 2) :
    ‖moment p u z‖ ≤ Real.exp (16 * B * ‖z‖ ^ 2) := by
  obtain ⟨g, hg, hg0, hexp⟩ := Disc.exists_log
    (fun w _ => (moment_deriv p u w).differentiableAt.differentiableWithinAt) (moment_zero hsum) hne
  have hre : ∀ w ∈ Metric.ball (0 : ℂ) 1, (g w).re ≤ B := by
    intro w hw
    refine Real.exp_le_exp.1 ?_
    rw [← Complex.norm_exp, hexp w hw]
    refine (moment_norm_le hp hsum hu w).trans (Real.exp_le_exp.2 ?_)
    rw [mem_ball_zero_iff] at hw
    exact mul_le_of_le_one_left hB.le hw.le
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd0 : deriv g 0 = 0 := by
    have h1 := (hg.differentiableAt hball).hasDerivAt.cexp
    rw [hg0, Complex.exp_zero, one_mul] at h1
    have h2 : HasDerivAt (moment p u) (deriv g 0) 0 := h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem hball fun w hw => (hexp w hw).symm)
    exact h2.unique (moment_deriv_zero hmean)
  have hq := quotient_bound hB hg hg0 hre hz hz1
  rw [hd0, sub_zero, norm_div, div_le_iff₀ (norm_pos_iff.2 hz)] at hq
  have hz2 : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  rw [← hexp z hz2, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hq.trans_eq ?_))
  ring

lemma moment_ofReal (hp : ∀ i, 0 ≤ p i) (r : ℝ) :
    ‖moment p u (r : ℂ)‖ = ∑ i, p i * Real.exp (r * u i) := by
  have h1 : moment p u (r : ℂ) = ((∑ i, p i * Real.exp (r * u i) : ℝ) : ℂ) := by
    simp only [moment, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [h1, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le

lemma second_moment_le (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (r : ℝ) :
    1 + r ^ 2 / 2 * ∑ i, p i * u i ^ 2 ≤
      (‖moment p u (r : ℂ)‖ + ‖moment p u ((-r : ℝ) : ℂ)‖) / 2 := by
  rw [moment_ofReal hp, moment_ofReal hp, ← Finset.sum_add_distrib, Finset.sum_div, ← hsum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (one_add_sq_div_two_le_cosh (r * u i)) (hp i)
  rw [neg_mul]
  calc p i + r ^ 2 / 2 * (p i * u i ^ 2) = p i * (1 + (r * u i) ^ 2 / 2) := by ring
    _ ≤ _ := h1
    _ = _ := by ring

lemma exp_le_one_add {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1 - 2 * x)]

/-- The variance, if there are no zeros in the unit disc. -/
lemma variance_unit (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hmean : ∑ i, p i * u i = 0) {B : ℝ}
    (hB : 0 < B) (hu : ∀ i, |u i| ≤ B) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, moment p u z ≠ 0) :
    ∑ i, p i * u i ^ 2 ≤ 64 * B := by
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ 16 * B * r ^ 2 ≤ 1 / 2 := by
    have hd : 0 < 4 + 32 * B := by linarith
    have h1 : (4 + 32 * B)⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have h2 : (4 + 32 * B) * (4 + 32 * B)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    have h3 : 0 < (4 + 32 * B)⁻¹ := inv_pos.2 hd
    refine ⟨(4 + 32 * B)⁻¹, h3, by linarith, ?_⟩
    nlinarith [mul_pos hB h3]
  have hb (s : ℝ) (hs : |s| = r) : ‖moment p u (s : ℂ)‖ ≤ 1 + 2 * (16 * B * r ^ 2) := by
    have hsn : ‖(s : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, hs]
    have h1 := moment_le hp hsum hmean hB hu hne (z := (s : ℂ))
      (norm_pos_iff.1 (by rw [hsn]; exact hr)) (by rw [hsn]; exact hr1)
    rw [hsn] at h1
    exact h1.trans (exp_le_one_add (by positivity) hr2)
  have h1 := second_moment_le (u := u) hp hsum r
  have h2 := hb r (abs_of_pos hr)
  have h3 := hb (-r) (by rw [abs_neg, abs_of_pos hr])
  have h4 : r ^ 2 * ∑ i, p i * u i ^ 2 ≤ r ^ 2 * (64 * B) := by linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **The variance of a finite probability vector** whose exponential moment has no zero for
`|z| < b`. -/
theorem variance_le {t : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hmean : ∑ i, p i * t i = 0) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (ht : ∀ i, |t i| ≤ M)
    (hne : ∀ z : ℂ, ‖z‖ < b → moment p t z ≠ 0) : ∑ i, p i * t i ^ 2 ≤ 64 * M / b := by
  rcases hM.eq_or_lt with rfl | hM
  · have h0 : ∑ i, p i * t i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      rw [abs_nonpos_iff.1 (ht i)]; ring
    rw [h0]; simp
  have h1 : ∑ i, p i * (b * t i) ^ 2 ≤ 64 * (b * M) := by
    refine variance_unit hp hsum ?_ (mul_pos hb hM) (fun i => ?_) fun z hz => ?_
    · rw [← mul_zero b, ← hmean, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [abs_mul, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left (ht i) hb.le
    · have h2 : moment p (fun i => b * t i) z = moment p t (z * b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_mul, mul_assoc]
      rw [h2]
      refine hne _ ?_
      rw [mem_ball_zero_iff] at hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      exact mul_lt_of_lt_one_left hb hz
  have h2 : ∑ i, p i * (b * t i) ^ 2 = b * (b * ∑ i, p i * t i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [le_div_iff₀ hb, mul_comm]
  exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hb

end Moments

/-! ### The diagonal of the exponential of a Hermitian matrix -/

section Diagonal
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The diagonal of `exp A`, divided by the trace. -/
def weight (A : Matrix I I ℂ) (i : I) : ℝ :=
  (NormedSpace.exp A i i).re / (NormedSpace.exp A).trace.re

open scoped ComplexOrder in
lemma exp_diag_nonneg [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (i : I) :
    0 ≤ (NormedSpace.exp A i i).re ∧ NormedSpace.exp A i i = ((NormedSpace.exp A i i).re : ℂ) := by
  have h := Complex.nonneg_iff.1 ((exp_isHermitian_posSemidef_and_trace_pos hA).1.diag_nonneg (i := i))
  exact ⟨h.1, Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.2.symm)⟩

lemma exp_trace_pos [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    0 < (NormedSpace.exp A).trace.re := (exp_isHermitian_posSemidef_and_trace_pos hA).2

lemma exp_trace_real [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ((NormedSpace.exp A).trace.re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, (exp_diag_nonneg hA i).2, Complex.ofReal_im]

lemma weight_nonneg [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (i : I) :
    0 ≤ weight A i := div_nonneg (exp_diag_nonneg hA i).1 (exp_trace_pos hA).le

lemma weight_sum [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) : ∑ i, weight A i = 1 := by
  simp only [weight]
  rw [← Finset.sum_div, div_eq_one_iff_eq (exp_trace_pos hA).ne', Matrix.trace, Complex.re_sum]
  rfl

/-- The normalized trace against a diagonal matrix. -/
lemma trace_diagonal_div [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (d : I → ℂ) :
    (Matrix.diagonal d * NormedSpace.exp A).trace / (NormedSpace.exp A).trace =
      ∑ i, (weight A i : ℂ) * d i := by
  rw [exp_trace_real hA, Matrix.trace, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, (exp_diag_nonneg hA i).2, weight, Complex.ofReal_div]
  ring

lemma exp_diagonal (d : I → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal fun i => Complex.exp (d i) := by
  have h := complex_exp_intertwines (Matrix.diagonal d) d (1 : Matrix I I ℂ)
    (by rw [Matrix.mul_one, Matrix.one_mul])
  simpa only [Matrix.mul_one, Matrix.one_mul] using h

end Diagonal

/-! ### Longitudinal sums are diagonal -/

section Spins
variable {X : Type} [Fintype X]

lemma atSite_spin3_eq_diag (ℓ : ℕ) (x : X) : atSite x (spinMatrix ℓ 2) =
    Matrix.diagonal fun σ : X → Fin (ℓ + 1) => (((σ x).val : ℝ) - (ℓ : ℝ) / 2 : ℂ) := by
  have hsm : spinMatrix ℓ 2 = spin3 ℓ := rfl
  ext σ τ
  rw [hsm]
  simp only [atSite, spin3, Matrix.diagonal_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp only [hστ, ite_false]
    split_ifs with h1 h2
    · exfalso; apply hστ; funext y
      by_cases hy : y = x
      · subst hy; exact h2
      · exact h1 y hy
    · rfl
    · rfl

/-- The value of `∑ g_x S_x³` at a configuration. -/
def level (ℓ : ℕ) (g : X → ℝ) (σ : X → Fin (ℓ + 1)) : ℝ := ∑ x, g x * (((σ x).val : ℝ) - (ℓ : ℝ) / 2)

lemma field_eq_diagonal (ℓ : ℕ) (g : X → ℝ) : ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2) =
    Matrix.diagonal fun σ : X → Fin (ℓ + 1) => (level ℓ g σ : ℂ) := by
  simp only [atSite_spin3_eq_diag]
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  split_ifs
  · simp only [level]
    push_cast
    rfl
  · simp

lemma level_abs_le (ℓ : ℕ) {g : X → ℝ} {A : Finset X} (hg : ∀ x, |g x| ≤ 1)
    (hgA : ∀ x, x ∉ A → g x = 0) (σ : X → Fin (ℓ + 1)) : |level ℓ g σ| ≤ (ℓ : ℝ) / 2 * A.card := by
  have hsub : level ℓ g σ = ∑ x ∈ A, g x * (((σ x).val : ℝ) - (ℓ : ℝ) / 2) :=
    (Finset.sum_subset (Finset.subset_univ A) fun x _ hx => by rw [hgA x hx, zero_mul]).symm
  have h1 (x : X) : |g x * (((σ x).val : ℝ) - (ℓ : ℝ) / 2)| ≤ (ℓ : ℝ) / 2 := by
    have hlt : ((σ x).val : ℝ) ≤ ℓ := by exact_mod_cast Nat.lt_succ_iff.1 (σ x).isLt
    have hnn : (0 : ℝ) ≤ ((σ x).val : ℝ) := Nat.cast_nonneg _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans
      (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### The core for a general set of sites -/

/-- The exponent of the Gibbs state in the field `h`. -/
def exponent {ℓ : ℕ} (H : Observable X ℓ) (β h : ℝ) : Observable X ℓ :=
  -(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2)

lemma exponent_isHermitian {ℓ : ℕ} {H : Observable X ℓ} (hH : H.IsHermitian) (β h : ℝ) :
    (exponent H β h).IsHermitian := by
  have hM : (totalSpin (X := X) ℓ 2).IsHermitian := totalSpin_isHermitian 2
  rw [Matrix.IsHermitian, exponent, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, hH.eq, hM.eq]
  simp

lemma gibbs_diagonal {ℓ : ℕ} {H : Observable X ℓ} (hH : H.IsHermitian) (β h : ℝ)
    (d : (X → Fin (ℓ + 1)) → ℝ) :
    gibbsExpectation H β h (Matrix.diagonal fun σ => (d σ : ℂ)) =
      ∑ σ, weight (exponent H β h) σ * d σ := by
  have h1 := trace_diagonal_div (exponent_isHermitian hH β h) fun σ => (d σ : ℂ)
  have h2 : ∑ σ, (weight (exponent H β h) σ : ℂ) * (d σ : ℂ) =
      ((∑ σ, weight (exponent H β h) σ * d σ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2] at h1
  exact (congrArg Complex.re h1).trans (Complex.ofReal_re _)

lemma level_mean {ℓ : ℕ} {H : Observable X ℓ} (hH : H.IsHermitian) (β h : ℝ)
    (heq : ∀ x y, gibbsExpectation H β h (atSite x (spinMatrix ℓ 2)) =
      gibbsExpectation H β h (atSite y (spinMatrix ℓ 2))) {g : X → ℝ} (hg : ∑ x, g x = 0) :
    ∑ σ, weight (exponent H β h) σ * level ℓ g σ = 0 := by
  have h1 (x : X) : gibbsExpectation H β h (atSite x (spinMatrix ℓ 2)) =
      ∑ σ : X → Fin (ℓ + 1), weight (exponent H β h) σ * (((σ x).val : ℝ) - (ℓ : ℝ) / 2) := by
    rw [← gibbs_diagonal hH, atSite_spin3_eq_diag]
    congr 2
    funext σ
    push_cast
    rfl
  have h2 : ∑ σ, weight (exponent H β h) σ * level ℓ g σ =
      ∑ x, g x * gibbsExpectation H β h (atSite x (spinMatrix ℓ 2)) := by
    simp only [h1, level, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [h2]
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp
  · rw [Finset.sum_congr rfl fun x _ => by rw [heq x x₀], ← Finset.sum_mul, hg, zero_mul]

lemma exp_exponent {ℓ : ℕ} {H : Observable X ℓ} (hc : Commute H (totalSpin ℓ 2)) (β h : ℝ) :
    NormedSpace.exp (exponent H β h) = NormedSpace.exp (-(β : ℂ) • H) *
      NormedSpace.exp (((β * h : ℝ) : ℂ) • totalSpin ℓ 2) := by
  rw [← Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _), exponent, smul_sub, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 3
  push_cast
  ring

lemma exp_field_mul (ℓ : ℕ) (b z : ℂ) (g : X → ℝ) :
    NormedSpace.exp (b • totalSpin (X := X) ℓ 2) *
      NormedSpace.exp (z • ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) =
        NormedSpace.exp (spinField ℓ 2 fun x : X => b + z * (g x : ℂ)) := by
  have h1 : (totalSpin (X := X) ℓ 2) =
      Matrix.diagonal fun σ : X → Fin (ℓ + 1) => (level ℓ (fun _ : X => 1) σ : ℂ) := by
    rw [← field_eq_diagonal]
    simp [totalSpin]
  have h2 : spinField ℓ 2 (fun x : X => b + z * (g x : ℂ)) =
      b • totalSpin (X := X) ℓ 2 + z • ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2) := by
    simp only [spinField, totalSpin, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  have hc : Commute (totalSpin (X := X) ℓ 2) (∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) := by
    rw [h1, field_eq_diagonal]
    exact Matrix.commute_diagonal _ _
  rw [h2, Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)]

/-- The exponential moment of the levels is a quotient of traces. -/
lemma moment_eq {ℓ : ℕ} {H : Observable X ℓ} (hH : H.IsHermitian) (hc : Commute H (totalSpin ℓ 2))
    (β h : ℝ) (g : X → ℝ) (z : ℂ) : moment (weight (exponent H β h)) (level ℓ g) z =
      (NormedSpace.exp (-(β : ℂ) • H) *
        NormedSpace.exp (spinField ℓ 2 fun x : X => ((β * h : ℝ) : ℂ) + z * (g x : ℂ))).trace /
          (NormedSpace.exp (exponent H β h)).trace := by
  have h1 := trace_diagonal_div (exponent_isHermitian hH β h)
    fun σ => Complex.exp (z * (level ℓ g σ : ℂ))
  have h2 : (Matrix.diagonal fun σ => Complex.exp (z * (level ℓ g σ : ℂ))) =
      NormedSpace.exp (z • ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) := by
    rw [field_eq_diagonal, ← Matrix.diagonal_smul, exp_diagonal]
    rfl
  rw [moment, ← h1, h2, Matrix.trace_mul_comm, exp_exponent hc, Matrix.mul_assoc, exp_field_mul]

/-- **The variance of a longitudinal sum**, for a matrix whose trace against fields of positive real
part does not vanish and which gives the same mean to the spin at every site. -/
theorem longitudinal_core [Nonempty X] {ℓ : ℕ} {H : Observable X ℓ} (hH : H.IsHermitian)
    (hc : Commute H (totalSpin ℓ 2)) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hne : ∀ v : X → ℂ, (∀ x, 0 < (v x).re) →
      (NormedSpace.exp (-(β : ℂ) • H) * NormedSpace.exp (spinField ℓ 2 v)).trace ≠ 0)
    (heq : ∀ x y, gibbsExpectation H β h (atSite x (spinMatrix ℓ 2)) =
      gibbsExpectation H β h (atSite y (spinMatrix ℓ 2)))
    {g : X → ℝ} {A : Finset X} (hg : ∀ x, |g x| ≤ 1) (hgA : ∀ x, x ∉ A → g x = 0)
    (hg0 : ∑ x, g x = 0) :
    gibbsExpectation H β h ((∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) *
      ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) ≤ (32 * (ℓ : ℝ) + 1) * A.card / (β * h) := by
  have hE := exponent_isHermitian hH β h
  have hb : 0 < β * h := mul_pos hβ hh
  have h1 : (∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) *
      ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2) =
        Matrix.diagonal fun σ : X → Fin (ℓ + 1) => ((level ℓ g σ ^ 2 : ℝ) : ℂ) := by
    rw [field_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext σ
    push_cast
    ring
  rw [h1, gibbs_diagonal hH]
  refine (variance_le (weight_nonneg hE) (weight_sum hE) (level_mean hH β h heq hg0) hb
    (by positivity) (level_abs_le ℓ hg hgA) fun z hz => ?_).trans ?_
  · rw [moment_eq hH hc]
    refine div_ne_zero (hne _ fun x => ?_) ?_
    · have h2 : |(z * (g x : ℂ)).re| ≤ ‖z‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (hg x)
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [(abs_le.1 h2).1]
    · intro h0
      have h2 := exp_trace_pos hE
      rw [h0, Complex.zero_re] at h2
      exact h2.false
  · refine div_le_div_of_nonneg_right ?_ hb.le
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

/-- The same for any way to decide equality of sites. -/
theorem longitudinal_core' [Nonempty X] [inst : DecidableEq X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : H.IsHermitian) (hc : Commute H (totalSpin ℓ 2)) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hne : ∀ v : X → ℂ, (∀ x, 0 < (v x).re) →
      (NormedSpace.exp (-(β : ℂ) • H) * NormedSpace.exp (spinField ℓ 2 v)).trace ≠ 0)
    (heq : ∀ x y, gibbsExpectation H β h (atSite x (spinMatrix ℓ 2)) =
      gibbsExpectation H β h (atSite y (spinMatrix ℓ 2)))
    {g : X → ℝ} {A : Finset X} (hg : ∀ x, |g x| ≤ 1) (hgA : ∀ x, x ∉ A → g x = 0)
    (hg0 : ∑ x, g x = 0) :
    gibbsExpectation H β h ((∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) *
      ∑ x, (g x : ℂ) • atSite x (spinMatrix ℓ 2)) ≤ (32 * (ℓ : ℝ) + 1) * A.card / (β * h) := by
  have hi : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hi
  exact longitudinal_core hH hc hβ hh hne heq hg hgA hg0

/-! ### Symmetries of the Gibbs state -/

/-- A unitary matrix that fixes `H` and the third component of the total spin does not change the
expectations. -/
theorem gibbs_conj {ℓ : ℕ} {H U : Observable X ℓ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hH : U * H * Uᴴ = H) (hM : U * totalSpin ℓ 2 * Uᴴ = totalSpin ℓ 2) (β h : ℝ)
    (O : Observable X ℓ) : gibbsExpectation H β h (U * O * Uᴴ) = gibbsExpectation H β h O := by
  have h1 : U * exponent H β h * Uᴴ = exponent H β h := by
    simp only [exponent, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hH, hM]
  have h2 : U * NormedSpace.exp (exponent H β h) * Uᴴ = NormedSpace.exp (exponent H β h) := by
    rw [exp_conj_unitary hU hU', h1]
  have h3 : (U * O * Uᴴ * NormedSpace.exp (exponent H β h)).trace =
      (O * NormedSpace.exp (exponent H β h)).trace := by
    calc (U * O * Uᴴ * NormedSpace.exp (exponent H β h)).trace
        = (U * O * Uᴴ * (U * NormedSpace.exp (exponent H β h) * Uᴴ)).trace := by rw [h2]
      _ = (U * (O * (Uᴴ * U) * NormedSpace.exp (exponent H β h)) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (O * NormedSpace.exp (exponent H β h)).trace := by
          rw [hU', Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  exact congrArg (fun w => (w / (NormedSpace.exp (exponent H β h)).trace).re) h3

theorem gibbs_conj' [inst : DecidableEq X] {ℓ : ℕ} {H U : Observable X ℓ} (hU : U * Uᴴ = 1)
    (hU' : Uᴴ * U = 1) (hH : U * H * Uᴴ = H) (hM : U * totalSpin ℓ 2 * Uᴴ = totalSpin ℓ 2) (β h : ℝ)
    (O : Observable X ℓ) : gibbsExpectation H β h (U * O * Uᴴ) = gibbsExpectation H β h O := by
  have hi : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hi
  exact gibbs_conj hU hU' hH hM β h O

end Spins

end HeisenbergDyson.Variance
