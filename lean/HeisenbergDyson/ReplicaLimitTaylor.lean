-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Powers of factors close to one

A family `φ s i = 1 + s g i + O(s²)` in a Banach algebra, uniformly in the parameter `i`. Such families are
stable under products and under continuous linear maps that keep the unit. Exponentials `exp (s a)` and
the mean of `exp (± √(2 t s) a)` over the sign are examples, with `g = a` and `g = t a²`. The power
`φ (1 / k) i ^ k` tends to `exp (g i)`, uniformly in `i`.
-/

noncomputable section
open Filter Topology

namespace HeisenbergDyson.Replica

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
variable {ι : Type*}

/-! ### The remainder of the exponential series -/

omit [CompleteSpace 𝔸] in
lemma norm_term_le (x : 𝔸) (N n : ℕ) :
    ‖(((n + N).factorial : ℂ)⁻¹) • x ^ (n + N)‖ ≤ ‖x‖ ^ N * (‖x‖ ^ n / n.factorial) := by
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have h1 : ‖x ^ (n + N)‖ ≤ ‖x‖ ^ (n + N) := norm_pow_le x _
  have h2 : ((n + N).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
    have h3 : n.factorial ≤ (n + N).factorial := Nat.factorial_le (Nat.le_add_right n N)
    have h4 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    exact inv_anti₀ h4 (by exact_mod_cast h3)
  calc _ ≤ (n.factorial : ℝ)⁻¹ * ‖x‖ ^ (n + N) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- The exponential minus its Taylor polynomial of degree `N - 1`. -/
theorem norm_exp_sub_taylor (x : 𝔸) (N : ℕ) :
    ‖NormedSpace.exp x - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • x ^ n‖ ≤
      ‖x‖ ^ N * Real.exp ‖x‖ := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  have h2 := (hasSum_nat_add_iff' N).2 h1
  have h3 : HasSum (fun n : ℕ => ‖x‖ ^ N * (‖x‖ ^ n / n.factorial)) (‖x‖ ^ N * Real.exp ‖x‖) := by
    have h4 := NormedSpace.expSeries_div_hasSum_exp ‖x‖
    rw [← Real.exp_eq_exp_ℝ] at h4
    exact h4.mul_left _
  exact h2.norm_le_of_bounded h3 fun n => norm_term_le x N n

lemma norm_exp_le (x : 𝔸) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  simpa using norm_exp_sub_taylor x 0

lemma norm_exp_sub_linear (x : 𝔸) : ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have h := norm_exp_sub_taylor x 2
  simpa [Finset.sum_range_succ, sub_sub] using h

/-- The mean of the exponentials of `x` and `-x`. -/
def cosh (x : 𝔸) : 𝔸 := (2⁻¹ : ℂ) • (NormedSpace.exp x + NormedSpace.exp (-x))

lemma norm_cosh_sub_quadratic (x : 𝔸) :
    ‖cosh x - 1 - (2⁻¹ : ℂ) • x ^ 2‖ ≤ ‖x‖ ^ 4 * Real.exp ‖x‖ := by
  have h1 := norm_exp_sub_taylor x 4
  have h2 := norm_exp_sub_taylor (-x) 4
  rw [norm_neg] at h2
  have h3 : cosh x - 1 - (2⁻¹ : ℂ) • x ^ 2 =
      (2⁻¹ : ℂ) • ((NormedSpace.exp x - ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • x ^ n) +
        (NormedSpace.exp (-x) - ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • (-x) ^ n)) := by
    have h4 : (-x) ^ 3 = -x ^ 3 := Odd.neg_pow (by decide) x
    have h5 : (-x) ^ 2 = x ^ 2 := neg_sq x
    simp only [cosh, Finset.sum_range_succ, Finset.sum_range_zero, h4, h5, pow_zero, pow_one,
      Nat.factorial]
    push_cast
    module
  rw [h3, norm_smul]
  have h6 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
  rw [h6]
  have h7 := (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

/-! ### Families that are close to one to first order -/

/-- `φ s i = 1 + s g i + O(s²)` for `0 ≤ s ≤ 1`, uniformly in `i`, with bounded `g`. -/
def Linearizes (φ : ℝ → ι → 𝔸) (g : ι → 𝔸) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ i, ‖g i‖ ≤ C) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i, ‖φ s i - 1 - (s : ℂ) • g i‖ ≤ C * s ^ 2

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] in
lemma norm_real_smul {s : ℝ} (hs : 0 ≤ s) (x : 𝔸) : ‖(s : ℂ) • x‖ = s * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]

omit [CompleteSpace 𝔸] in
lemma linearizes_one : Linearizes (fun _ _ => 1 : ℝ → ι → 𝔸) fun _ => 0 :=
  ⟨0, le_rfl, by simp, by simp⟩

omit [CompleteSpace 𝔸] in
/-- The norm of a member of such a family. -/
lemma norm_le_of_close {x g : 𝔸} {C s : ℝ} (hs : 0 ≤ s) (hg : ‖g‖ ≤ C)
    (hx : ‖x - 1 - (s : ℂ) • g‖ ≤ C * s ^ 2) : ‖x‖ ≤ 1 + C * s + C * s ^ 2 := by
  have h1 : x = 1 + (s : ℂ) • g + (x - 1 - (s : ℂ) • g) := by abel
  have h2 : ‖(s : ℂ) • g‖ ≤ C * s := by
    rw [norm_real_smul hs, mul_comm]; exact mul_le_mul_of_nonneg_right hg hs
  calc ‖x‖ = ‖1 + (s : ℂ) • g + (x - 1 - (s : ℂ) • g)‖ := by rw [← h1]
    _ ≤ ‖(1 : 𝔸)‖ + ‖(s : ℂ) • g‖ + ‖x - 1 - (s : ℂ) • g‖ := norm_add₃_le
    _ ≤ 1 + C * s + C * s ^ 2 := by rw [norm_one]; gcongr

omit [CompleteSpace 𝔸] in
/-- The product of two factors close to one. -/
lemma norm_mul_close {x y g h : 𝔸} {C D s : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hg : ‖g‖ ≤ C) (hh : ‖h‖ ≤ D) (hx : ‖x - 1 - (s : ℂ) • g‖ ≤ C * s ^ 2)
    (hy : ‖y - 1 - (s : ℂ) • h‖ ≤ D * s ^ 2) :
    ‖x * y - 1 - (s : ℂ) • (g + h)‖ ≤ (C * (1 + 2 * D) + (1 + C) * D + C * D) * s ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
  have h1 : x * y - 1 - (s : ℂ) • (g + h) = (x - 1 - (s : ℂ) • g) * y +
      (1 + (s : ℂ) • g) * (y - 1 - (s : ℂ) • h) + ((s : ℂ) • g) * ((s : ℂ) • h) := by
    rw [smul_add]
    generalize (s : ℂ) • g = a
    generalize (s : ℂ) • h = b
    noncomm_ring
  have h2 : ‖y‖ ≤ 1 + 2 * D := by
    have := norm_le_of_close hs hh hy
    nlinarith
  have h3 : ‖(s : ℂ) • g‖ ≤ s * C := by rw [norm_real_smul hs]; gcongr
  have h4 : ‖(s : ℂ) • h‖ ≤ s * D := by rw [norm_real_smul hs]; gcongr
  have h5 : ‖1 + (s : ℂ) • g‖ ≤ 1 + C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    nlinarith
  rw [h1]
  calc _ ≤ ‖(x - 1 - (s : ℂ) • g) * y‖ + ‖(1 + (s : ℂ) • g) * (y - 1 - (s : ℂ) • h)‖ +
        ‖((s : ℂ) • g) * ((s : ℂ) • h)‖ := norm_add₃_le
    _ ≤ ‖x - 1 - (s : ℂ) • g‖ * ‖y‖ + ‖1 + (s : ℂ) • g‖ * ‖y - 1 - (s : ℂ) • h‖ +
        ‖(s : ℂ) • g‖ * ‖(s : ℂ) • h‖ := by gcongr <;> exact norm_mul_le _ _
    _ ≤ (C * s ^ 2) * (1 + 2 * D) + (1 + C) * (D * s ^ 2) + (s * C) * (s * D) := by gcongr
    _ = _ := by ring

omit [CompleteSpace 𝔸] in
theorem Linearizes.mul {φ ψ : ℝ → ι → 𝔸} {g h : ι → 𝔸} (hφ : Linearizes φ g)
    (hψ : Linearizes ψ h) : Linearizes (fun s i => φ s i * ψ s i) fun i => g i + h i := by
  obtain ⟨C, hC, hg, hφ⟩ := hφ
  obtain ⟨D, hD, hh, hψ⟩ := hψ
  refine ⟨C * (1 + 2 * D) + (1 + C) * D + C * D, by positivity, fun i => ?_, fun s hs hs1 i =>
    norm_mul_close hC hD hs hs1 (hg i) (hh i) (hφ s hs hs1 i) (hψ s hs hs1 i)⟩
  have h1 := (norm_add_le (g i) (h i)).trans (add_le_add (hg i) (hh i))
  nlinarith [mul_nonneg hC hD]

omit [CompleteSpace 𝔸] in
/-- The ordered product of finitely many such families. -/
theorem linearizes_prod {n : ℕ} {φ : Fin n → ℝ → ι → 𝔸} {g : Fin n → ι → 𝔸}
    (h : ∀ μ, Linearizes (φ μ) (g μ)) :
    Linearizes (fun s i => (List.ofFn fun μ => φ μ s i).prod) fun i => ∑ μ, g μ i := by
  induction n with
  | zero => simpa using linearizes_one
  | succ n ih =>
    have h1 := (h 0).mul (ih fun μ => h μ.succ)
    simpa only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] using h1

/-- Exponentials of a bounded family. -/
theorem linearizes_exp {a : ι → 𝔸} {K : ℝ} (hK : ∀ i, ‖a i‖ ≤ K) :
    Linearizes (fun s i => NormedSpace.exp ((s : ℂ) • a i)) a := by
  have h0 : 0 ≤ max K 0 := le_max_right _ _
  set M := max K 0
  have hM : ∀ i, ‖a i‖ ≤ M := fun i => (hK i).trans (le_max_left _ _)
  refine ⟨M + M ^ 2 * Real.exp M, by positivity, fun i => (hM i).trans ?_, fun s hs hs1 i => ?_⟩
  · have : 0 ≤ M ^ 2 * Real.exp M := by positivity
    linarith
  · have h1 := norm_exp_sub_linear ((s : ℂ) • a i)
    rw [norm_real_smul hs] at h1
    have h2 : s * ‖a i‖ ≤ s * M := by gcongr; exact hM i
    have h3 : s * M ≤ M := mul_le_of_le_one_left h0 hs1
    calc _ ≤ (s * ‖a i‖) ^ 2 * Real.exp (s * ‖a i‖) := h1
      _ ≤ (s * M) ^ 2 * Real.exp M := by gcongr; exact h2.trans h3
      _ = M ^ 2 * Real.exp M * s ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- **The mean over a fair sign** of `exp (± √(2 t s) a)`. -/
theorem linearizes_cosh (a : 𝔸) {t : ℝ} (ht : 0 ≤ t) :
    Linearizes (fun s (_ : ι) => cosh (((√(2 * t * s) : ℝ) : ℂ) • a)) fun _ => (t : ℂ) • a ^ 2 := by
  set R := ‖a‖
  have hR : 0 ≤ R := norm_nonneg a
  have hb : ‖(t : ℂ) • a ^ 2‖ ≤ t * R ^ 2 := by
    rw [norm_real_smul ht]; gcongr; exact norm_pow_le a 2
  refine ⟨t * R ^ 2 + (2 * t) ^ 2 * R ^ 4 * Real.exp (√(2 * t) * R), by positivity,
    fun _ => hb.trans (le_add_of_nonneg_right (by positivity)), fun s hs hs1 _ => ?_⟩
  set r := √(2 * t * s) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * t * s := Real.sq_sqrt (by positivity)
  have hr4 : r ^ 4 = (2 * t) ^ 2 * s ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; ring
  have hr1 : r ≤ √(2 * t) := Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) hs1)
  have h1 := norm_cosh_sub_quadratic ((r : ℂ) • a)
  have h2 : (2⁻¹ : ℂ) • ((r : ℂ) • a) ^ 2 = (s : ℂ) • (t : ℂ) • a ^ 2 := by
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_pow, hr2]
    push_cast
    ring
  rw [h2, norm_real_smul hr0] at h1
  calc _ ≤ (r * R) ^ 4 * Real.exp (r * R) := h1
    _ ≤ (r * R) ^ 4 * Real.exp (√(2 * t) * R) := by gcongr
    _ = (2 * t) ^ 2 * R ^ 4 * Real.exp (√(2 * t) * R) * s ^ 2 := by rw [mul_pow, hr4]; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- Linear maps that keep the unit, in finite dimension. -/
theorem Linearizes.map {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [FiniteDimensional ℂ 𝔸]
    {φ : ℝ → ι → 𝔸} {g : ι → 𝔸} (hφ : Linearizes φ g) (T : 𝔸 →ₗ[ℂ] 𝔹) (hT : T 1 = 1) :
    Linearizes (fun s i => T (φ s i)) fun i => T (g i) := by
  obtain ⟨C, hC, hg, hφ⟩ := hφ
  let S : 𝔸 →L[ℂ] 𝔹 := LinearMap.toContinuousLinearMap T
  refine ⟨‖S‖ * C, by positivity, fun i => S.le_opNorm_of_le (hg i), fun s hs hs1 i => ?_⟩
  have h1 : T (φ s i) - 1 - (s : ℂ) • T (g i) = S (φ s i - 1 - (s : ℂ) • g i) := by
    change _ = T _
    rw [map_sub, map_sub, map_smul, hT]
  rw [h1, mul_assoc]
  exact S.le_opNorm_of_le (hφ s hs hs1 i)

/-! ### Powers -/

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
lemma norm_pow_sub_pow {x y : 𝔸} {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * M ^ n * ‖x - y‖ := by
  have hM0 : 0 ≤ M := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h2 : ‖x ^ n‖ ≤ M ^ n := (norm_pow_le x n).trans (by gcongr)
    have h3 : M ^ n ≤ M ^ (n + 1) := pow_le_pow_right₀ hM n.le_succ
    rw [h1]
    calc _ ≤ ‖x ^ n * (x - y)‖ + ‖(x ^ n - y ^ n) * y‖ := norm_add_le _ _
      _ ≤ ‖x ^ n‖ * ‖x - y‖ + ‖x ^ n - y ^ n‖ * ‖y‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ M ^ (n + 1) * ‖x - y‖ + (n * M ^ n * ‖x - y‖) * M := by gcongr; exact h2.trans h3
      _ = _ := by push_cast; ring

/-- One power against the exponential. -/
lemma norm_pow_sub_exp {x g : 𝔸} {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 0 < k) (hg : ‖g‖ ≤ C)
    (hx : ‖x - 1 - (((1 / k : ℝ)) : ℂ) • g‖ ≤ C * (1 / k : ℝ) ^ 2) :
    ‖x ^ k - NormedSpace.exp g‖ ≤ Real.exp (2 * C) * (C + C ^ 2 * Real.exp C) / k := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s : ℝ := 1 / k with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hk0]; exact hk1
  set y := NormedSpace.exp ((s : ℂ) • g) with hy
  have hsg : ‖(s : ℂ) • g‖ ≤ s * C := by rw [norm_real_smul hs0.le]; gcongr
  have hpow : y ^ k = NormedSpace.exp g := by
    rw [hy, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have : (k : ℂ) * ((s : ℝ) : ℂ) = 1 := by
      rw [hs, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_one_div_cancel hk0.ne',
        Complex.ofReal_one]
    rw [this, one_smul]
  have hM : (1 : ℝ) ≤ Real.exp (2 * C * s) := Real.one_le_exp (by positivity)
  have hxM : ‖x‖ ≤ Real.exp (2 * C * s) := by
    refine (norm_le_of_close hs0.le hg hx).trans (le_trans ?_ (Real.add_one_le_exp _))
    nlinarith [mul_nonneg hC hs0.le]
  have hyM : ‖y‖ ≤ Real.exp (2 * C * s) := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.2 (hsg.trans ?_))
    nlinarith [mul_nonneg hC hs0.le]
  have hy1 : ‖y - 1 - (s : ℂ) • g‖ ≤ C ^ 2 * Real.exp C * s ^ 2 := by
    refine (norm_exp_sub_linear _).trans ?_
    calc _ ≤ (s * C) ^ 2 * Real.exp C := by
          gcongr
          exact hsg.trans (mul_le_of_le_one_left hC hs1)
      _ = _ := by ring
  have hxy : ‖x - y‖ ≤ (C + C ^ 2 * Real.exp C) * s ^ 2 := by
    have h1 : x - y = (x - 1 - (s : ℂ) • g) - (y - 1 - (s : ℂ) • g) := by abel
    rw [h1, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hx hy1)
  have hMk : Real.exp (2 * C * s) ^ k = Real.exp (2 * C) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hs]; field_simp
  rw [← hpow]
  refine (norm_pow_sub_pow hM hxM hyM k).trans ?_
  rw [hMk]
  calc _ ≤ k * Real.exp (2 * C) * ((C + C ^ 2 * Real.exp C) * s ^ 2) := by gcongr
    _ = _ := by rw [hs]; field_simp

/-- **Powers of factors close to one converge to the exponential**, uniformly. -/
theorem Linearizes.eventually_pow {φ : ℝ → ι → 𝔸} {g : ι → 𝔸} (hφ : Linearizes φ g) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ i, ‖φ (1 / k) i ^ k - NormedSpace.exp (g i)‖ ≤ ε := by
  obtain ⟨C, hC, hg, hφ⟩ := hφ
  have h1 : Tendsto (fun k : ℕ => Real.exp (2 * C) * (C + C ^ 2 * Real.exp C) / (k : ℝ)) atTop
      (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with k hk hk0 i
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  refine (norm_pow_sub_exp hC hk0 (hg i) (hφ _ (by positivity) ?_ i)).trans hk.le
  rw [div_le_one (by linarith)]
  exact hk1

/-- The same for the values of a linear functional, in finite dimension. -/
theorem Linearizes.eventually_functional [FiniteDimensional ℂ 𝔸] {φ : ℝ → ι → 𝔸} {g : ι → 𝔸}
    (hφ : Linearizes φ g) (D : 𝔸 →ₗ[ℂ] ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ i, ‖D (φ (1 / k) i ^ k) - D (NormedSpace.exp (g i))‖ ≤ ε := by
  let S : 𝔸 →L[ℂ] ℂ := LinearMap.toContinuousLinearMap D
  have hS : 0 < ‖S‖ + 1 := by positivity
  filter_upwards [hφ.eventually_pow (div_pos hε hS)] with k hk i
  rw [← map_sub]
  refine (S.le_opNorm_of_le (hk i)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hS]
  nlinarith

end HeisenbergDyson.Replica
