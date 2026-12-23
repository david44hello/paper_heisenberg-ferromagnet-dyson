-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalModelTorus

@[expose] public section

/-!
# The torus as a model of the spherical law

All fields of `SphericalKMSModel` for the even tori of side `evenSide (n + n₀)`. The fields on infinite
volume states are filled by one point, they are not used.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet MeasureTheory Set

namespace HeisenbergDyson.Spherical

/-- A vector of three coordinates as a point of Euclidean space. -/
abbrev euc (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 u

lemma norm_euc {u : Fin 3 → ℝ} (hu : ∑ a : Fin 3, u a ^ 2 = 1) : ‖euc u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow]
  exact hu

section General
variable {X : Type} [Fintype X] [Nonempty X] {ℓ : ℕ} {G : Observable X ℓ} {W : ℕ → ℝ}

/-- The powers of the third component are functions of the levels. -/
lemma momentOp_third (k : ℕ) :
    momentOp X ℓ (euc ![0, 0, 1]) k = levelFn X ℓ fun x => ((vol X)⁻¹ * x) ^ k := by
  have h0 : spinAlong X ℓ (euc ![0, 0, 1]) = totalSpin ℓ 2 := by
    rw [spinAlong, Fin.sum_univ_three]
    simp
  have h1 : spinAlong X ℓ (euc ![0, 0, 1]) = levelFn X ℓ fun x => x := h0.trans totalSpin_diag
  have h2 (c : ℝ) : (c : ℂ) • levelFn X ℓ (fun x => x) = levelFn X ℓ fun x => c * x := by
    rw [levelFn_eq, levelFn_eq, ← Matrix.diagonal_smul]
    congr 1
    funext j
    simp
  rw [momentOp, meanSpin_eq, h1, h2, levelFn_eq, Matrix.diagonal_pow, levelFn_eq]
  congr 1
  funext j
  simp

lemma zero_moment_third (hG : SpinInvariant G) (hW : LevelLaw G W) (k : ℕ) :
    spinMean (tilted G 0) (momentOp X ℓ (euc ![0, 0, 1]) k) =
      ∑ i : Level (top X ℓ), wt W i * comp (vol X) i ^ k := by
  rw [momentOp_third, tilted_level hG hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tilt_zero hW.law, ← mul_assoc, inv_mul_cancel₀ vol_pos.ne', one_mul]

/-- Without field all components have the same moments. -/
lemma zero_moment (hG : SpinInvariant G) (hW : LevelLaw G W) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (k : ℕ) :
    spinMean (tilted G 0) (momentOp X ℓ u k) =
      ∑ i : Level (top X ℓ), wt W i * comp (vol X) i ^ k := by
  have h1 (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
      spinMean (tilted G 0) (momentOp X ℓ v k) =
        (vol X)⁻¹ ^ k * spinMean G (totalSpin ℓ 2 ^ k) := by
    rw [tilted_zero, momentOp, meanSpin_pow, spinMean_smul, moment_rotation hG, hv, one_pow, one_mul]
  rw [← zero_moment_third hG hW, h1 u hu, h1 _ (norm_euc (by simp [Fin.sum_univ_three]))]

/-- The exponential of a component of the total spin per volume. -/
def expOp (X : Type) [Fintype X] (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Observable X ℓ := NormedSpace.exp ((t : ℂ) • meanSpin ℓ u)

lemma expOp_bound (hG : SpinInvariant G) (hW : LevelLaw G W) (ξ t : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    |spinMean (tilted G ξ) (expOp X ℓ u t) -
      rphi (top X ℓ) W (vol X) (tiltLength ξ t u) / rphi (top X ℓ) W (vol X) ξ| ≤
      (ℓ : ℝ) / 4 * |ξ * t| * Real.exp ((ℓ : ℝ) / 2 * (|ξ| + |t|)) / vol X :=
  exp_moment_bound hG hW ξ t hu

lemma expOp_series (hG : SpinInvariant G) (hW : LevelLaw G W) (ξ t : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ) * spinMean (tilted G ξ) (momentOp X ℓ u n))
      (spinMean (tilted G ξ) (expOp X ℓ u t)) :=
  mean_series (tilted_pos hG ξ) (tilted_trace_pos hG hW ξ) hu t

lemma abs_momentOp_le (hG : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (n : ℕ) :
    |spinMean (tilted G ξ) (momentOp X ℓ u n)| ≤ ((ℓ : ℝ) / 2) ^ n :=
  abs_moment_le (tilted_pos hG ξ) (tilted_trace_pos hG hW ξ) hu n

end General

/-- The interval of integration as a set. -/
lemma integral_Icc_pow (k : ℕ) :
    ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k = ∫ y in (-1 : ℝ)..1, y ^ k := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

variable {d : ℕ} (C : FiniteRangeCoupling d)

section Fields
variable {β : ℝ} {W : ℕ → ℕ → ℝ} (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n))
include hW

lemma field_prob (n : ℕ) : IsProbabilityMeasure (atoms (wt (N := levels C n) (W n))
    (rad (evenVolume d n))) :=
  atoms_prob (wt_nonneg (hW n).law) (wt_total (hW n).law) _

omit hW in
lemma field_supp (n : ℕ) : atoms (wt (N := levels C n) (W n)) (rad (evenVolume d n))
    (Set.Icc 0 C.spin)ᶜ = 0 :=
  atoms_eq_zero _ measurableSet_Icc.compl fun i h =>
    h ⟨rad_nonneg (evenVolume_pos d n) i, rad_le (evenVolume_pos d n) (levels_eq C n) i⟩

lemma field_upper {m ε A c : ℝ}
    (hA : ∀ n, tiltUpper (levels C n) (W n) (evenVolume d n) 0 (m + ε) ≤
      A * Real.exp (-c * evenVolume d n)) (n : ℕ) :
    (atoms (wt (N := levels C n) (W n)) (rad (evenVolume d n)) (Set.Ioi (m + ε))).toReal ≤
      A * Real.exp (-c * evenVolume d n) := by
  rw [atoms_toReal (wt_nonneg (hW n).law) _ measurableSet_Ioi]
  refine le_trans (le_of_eq ?_) (hA n)
  rw [tiltUpper_zero (hW n).law]
  simp only [mem_Ioi]

/-- The moments without field. -/
lemma field_zeroMoment (n : ℕ) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (k : ℕ) :
    torusExpectation C n β 0 (momentOp (Site d n) C.S_twice u k) =
      ∑ i : Level (levels C n), wt (W n) i * comp (evenVolume d n) i ^ k := by
  rw [torusExpectation_eq, mul_zero, zero_moment (torusGibbs_invariant C β n) (hW n) hu, torus_vol]

lemma field_su2 {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (k : ℕ) :
    Tendsto (fun n => torusExpectation C n β 0 (momentOp (Site d n) C.S_twice u k) -
      ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) *
        ∫ x, x ^ k ∂(atoms (wt (N := levels C n) (W n)) (rad (evenVolume d n)))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    ((evenVolume_top C).const_div_atTop ((k : ℝ) * C.spin ^ (k - 1)))
  rw [field_zeroMoment C hW n hu, atoms_integral (wt_nonneg (hW n).law), integral_Icc_pow,
    Real.norm_eq_abs]
  exact moment_component (hW n).law (evenVolume_pos d n) (spin_nonneg C) (levels_eq C n) k

lemma field_series (n : ℕ) (t : ℂ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) * ((torusExpectation C n β 0
      (momentOp (Site d n) C.S_twice (euc ![0, 0, 1]) k) : ℝ) : ℂ))
      (phi (levels C n) (W n) (evenVolume d n) t) := by
  have h1 := phi_series (levels C n) (W n) (evenVolume d n) t
  refine h1.congr_fun fun k => ?_
  rw [field_zeroMoment C hW n (norm_euc (by simp [Fin.sum_univ_three]))]

lemma field_radon (n : ℕ) (ξ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (atoms (tilt (levels C n) (W n) (evenVolume d n) ξ) (comp (evenVolume d n)) s).toReal *
        (phi (levels C n) (W n) (evenVolume d n) (ξ : ℂ)).re =
      ∫ x in s, Real.exp (ξ * x)
        ∂(atoms (tilt (levels C n) (W n) (evenVolume d n) 0) (comp (evenVolume d n))) := by
  have h1 := rphi_pos (hW n).law (evenVolume d n) ξ
  rw [atoms_toReal (tilt_nonneg (hW n).law _ _) _ hs, phi_ofReal_re,
    atoms_setIntegral (tilt_nonneg (hW n).law _ _) _ _ hs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [tilt_zero (hW n).law, tilt, div_mul_cancel₀ _ h1.ne']
  · simp

lemma field_weak {m : ℝ} (hc : Concentrates C.spin m (levels C) W (evenVolume d)) {ε : ℝ}
    (hε : 0 < ε) (hεm : ε < m) :
    Tendsto (fun n => (atoms (tilt (levels C n) (W n) (evenVolume d n) 0) (comp (evenVolume d n))
      (Set.Ioi (m - ε / 2))).toReal) atTop (𝓝 (ε / (4 * m))) := by
  refine (hc.upper_level hε hεm).congr fun n => ?_
  rw [atoms_toReal (tilt_nonneg (hW n).law _ _) _ measurableSet_Ioi]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ioi, tilt_zero (hW n).law]

lemma field_tilted_upper (n : ℕ) (ξ a : ℝ) :
    (atoms (tilt (levels C n) (W n) (evenVolume d n) ξ) (comp (evenVolume d n))
      (Set.Ioi a)).toReal ≤ tiltUpper (levels C n) (W n) (evenVolume d n) ξ a := by
  rw [atoms_toReal (tilt_nonneg (hW n).law _ _) _ measurableSet_Ioi, tiltUpper]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (le_abs_self _).trans (abs_comp_le (evenVolume_pos d n) i)
  have h2 := tilt_nonneg (hW n).law (evenVolume d n) ξ i
  simp only [mem_Ioi]
  split_ifs with h3 h4
  · exact le_rfl
  · exact absurd (h3.trans_le h1) h4
  · exact h2
  · exact le_rfl

lemma field_mgf (n : ℕ) (ξ t : ℝ) {u : Fin 3 → ℝ} (hu : ∑ a : Fin 3, u a ^ 2 = 1) :
    |spinMean (tilted (torusGibbs C β n) ξ) (expOp (Site d n) C.S_twice (euc u) t) -
      (phi (levels C n) (W n) (evenVolume d n) (√((t * u 0) ^ 2 + (t * u 1) ^ 2 +
        (ξ + t * u 2) ^ 2) : ℂ)).re / (phi (levels C n) (W n) (evenVolume d n) (ξ : ℂ)).re| ≤
      C.spin / 2 * |ξ * t| * Real.exp (C.spin * (|ξ| + |t|)) / evenVolume d n := by
  have h1 := expOp_bound (torusGibbs_invariant C β n) (hW n) ξ t (norm_euc hu)
  rw [torus_vol] at h1
  rw [phi_ofReal_re, phi_ofReal_re]
  refine h1.trans (le_of_eq ?_)
  rw [FiniteRangeCoupling.spin]
  ring

lemma field_casimir (n : ℕ) (ξ : ℝ) :
    ∑ i, tilt (levels C n) (W n) (evenVolume d n) ξ i * (rad (evenVolume d n) i ^ 2 +
        rad (evenVolume d n) i / evenVolume d n - comp (evenVolume d n) i ^ 2) =
      ∑ i, tilt (levels C n) (W n) (evenVolume d n) ξ i * (rad (evenVolume d n) i ^ 2 +
        rad (evenVolume d n) i / evenVolume d n) -
      ∫ x, x ^ 2 ∂(atoms (tilt (levels C n) (W n) (evenVolume d n) ξ) (comp (evenVolume d n))) := by
  rw [atoms_integral (tilt_nonneg (hW n).law _ _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma field_lipschitz (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (hmS : m ≤ C.spin) (h : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (k : ℕ) :
    |torusExpectation C n β h (momentOp (Site d n) C.S_twice u k) - (m * u 2) ^ k| ≤
      (k : ℝ) * C.spin ^ (k - 1) * √(∑ i, tilt (levels C n) (W n) (evenVolume d n)
        (β * evenVolume d n * h) i * (rad (evenVolume d n) i ^ 2 +
          rad (evenVolume d n) i / evenVolume d n - comp (evenVolume d n) i ^ 2) +
        ∫ x, (x - m) ^ 2 ∂(atoms (tilt (levels C n) (W n) (evenVolume d n)
          (β * evenVolume d n * h)) (comp (evenVolume d n)))) := by
  have h1 := moment_lipschitz (torusGibbs_invariant C β n) (hW n) (β * evenVolume d n * h) hm hmS hu k
  rw [torusExpectation_eq]
  refine h1.trans (le_of_eq ?_)
  rw [torus_vol, atoms_integral (tilt_nonneg (hW n).law _ _), ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- All zeros of the partition ratio are imaginary. -/
lemma field_zeros (hβ : 0 < β) {n : ℕ} (hn : C.range < evenSide n) {t : ℂ}
    (ht : phi (levels C n) (W n) (evenVolume d n) t = 0) : t.re = 0 := by
  have hV := evenVolume_pos d n
  have hneg : ∀ s : ℂ, phi (levels C n) (W n) (evenVolume d n) s = 0 → s.re ≤ 0 := by
    intro s hs
    by_contra hpos
    have h0 : torusPartition C n β 0 ≠ 0 := by
      intro h0
      have h1 := torus_ratio C hβ (hW n) 0
      rw [h0, div_zero] at h1
      have h2 := phi_ofReal (levels C n) (W n) (evenVolume d n) 0
      rw [rphi_zero (hW n).law, Complex.ofReal_zero, Complex.ofReal_one, ← h1] at h2
      exact zero_ne_one h2
    rw [← torus_ratio C hβ (hW n), div_eq_zero_iff, or_iff_left h0,
      Main.torusPartition_eq C hβ n hn, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at hs
    refine LeeYang.partitionPoly_ne_zero _ _ ?_ hs
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have h3 : -(β : ℂ) * (s / (β * evenVolume d n)) = ((-(evenVolume d n)⁻¹ : ℝ) : ℂ) * s := by
      have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have hV' : (evenVolume d n : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
      push_cast
      field_simp
    rw [h3, Complex.re_ofReal_mul]
    have h4 : 0 < (evenVolume d n)⁻¹ := inv_pos.2 hV
    nlinarith [not_le.1 hpos, mul_pos h4 (not_le.1 hpos)]
  refine le_antisymm (hneg t ht) ?_
  have h5 := hneg (-t) (by rw [phi_neg, ht])
  rw [Complex.neg_re] at h5
  linarith

end Fields

/-- **The model of the even tori** with the sides `evenSide (n + n₀)`. -/
def torusModel {β : ℝ} (hβ : 0 < β) (hm : 0 < magnetization C β 0) {W : ℕ → ℕ → ℝ}
    (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n))
    (hc : Concentrates C.spin (magnetization C β 0) (levels C) W (evenVolume d)) (n₀ : ℕ)
    (hn₀ : C.range ≤ n₀) : SphericalKMSModel d C where
  β := β
  hβ_pos := hβ
  m := magnetization C β 0
  hm_pos := hm
  hm_le := magnetization_le C hβ
  State := Unit
  isErgodic := fun _ => True
  magVec := fun _ => ![0, magnetization C β 0, 0]
  hmag_le := fun _ => by simp [Fin.sum_univ_three, Real.sqrt_sq hm.le]
  ω_max := ()
  hω_max_erg := trivial
  hω_max_val := rfl
  hharmonic_ext := fun _ _ => by
    refine ⟨fun x => x * magnetization C β 0 - magnetization C β 0 ^ 2, fun x _ => by fun_prop,
      fun x _ => rfl, fun x _ => ?_⟩
    simp [Fin.sum_univ_three, Real.sqrt_sq hm.le]
  L_seq n := evenSide (n + n₀)
  hL_even n := even_two_mul _
  hL_gt n := by simp only [evenSide]; omega
  hL_tendsto := tendsto_atTop_mono (fun n => by simp only [evenSide, id]; omega) tendsto_id
  spinDist n := atoms (wt (N := levels C (n + n₀)) (W (n + n₀))) (rad (evenVolume d (n + n₀)))
  hspin_prob n := field_prob C hW (n + n₀)
  hspin_supp n := field_supp C (n + n₀)
  hspin_lower r hr := by
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually (hc.lower r hr)] with n hn
    rw [atoms_integral (wt_nonneg (hW _).law)]
    exact hn
  hspin_upper_tail ε hε := by
    obtain ⟨A, c, hA, hc, hAc⟩ := torus_tail C hβ hW hε
    exact ⟨A, c, hA, hc, fun n => field_upper C hW hAc (n + n₀)⟩
  zeroMoment n u k := torusExpectation C (n + n₀) β 0 (momentOp (Site d (n + n₀)) C.S_twice (euc u) k)
  hzeroMoment_su2 u hu k := (field_su2 C hW (norm_euc hu) k).comp (tendsto_add_atTop_nat n₀)
  Phi n := phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀))
  hPhi_entire n := phi_differentiable _ _ _
  hPhi_even n t := phi_neg _ _ _ t
  hPhi_real_imag n y := phi_imag _ _ _ y
  hPhi_zeros_imag n t ht := field_zeros C hW hβ (by simp only [evenSide]; omega) ht
  hPhi_bound n t := phi_bound (hW _).law (evenVolume_pos d _) (levels_eq C _) t
  hPhi_series n t := field_series C hW (n + n₀) t
  tiltedMGF n ξ t u := spinMean (tilted (torusGibbs C β (n + n₀)) ξ)
    (expOp (Site d (n + n₀)) C.S_twice (euc u) t)
  htiltedMGF_approx := ⟨C.spin / 2, by
    have : (0 : ℝ) < C.S_twice := by exact_mod_cast C.hS_pos
    rw [FiniteRangeCoupling.spin]; positivity, fun n ξ t u hu => field_mgf C hW (n + n₀) ξ t hu⟩
  tiltedMoment n h u k :=
    torusExpectation C (n + n₀) β h (momentOp (Site d (n + n₀)) C.S_twice (euc u) k)
  tiltedLaw3 n h := atoms (tilt (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀))
    (β * evenVolume d (n + n₀) * h)) (comp (evenVolume d (n + n₀)))
  htiltedLaw3_prob n h := atoms_prob (tilt_nonneg (hW _).law _ _) (tilt_total (hW _).law _ _) _
  htiltedLaw3_supp n h := atoms_eq_zero _ measurableSet_Icc.compl fun i hi =>
    hi (abs_le.1 (abs_comp_le_spin (evenVolume_pos d _) (levels_eq C _) i))
  htiltedLaw3_radon n h _ s hs := by
    have h1 := field_radon C hW (n + n₀) (β * evenVolume d (n + n₀) * h) hs
    rw [mul_zero]
    exact h1
  htiltedLaw3_zero_weak ε hε hεm := by
    simp only [mul_zero]
    exact (field_weak C hW hc hε hεm).comp (tendsto_add_atTop_nat n₀)
  tiltedSpinUpper n h ε := tiltUpper (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀))
    (β * evenVolume d (n + n₀) * h) (magnetization C β 0 + ε)
  htiltedSpinUpper_bound ε hε := by
    obtain ⟨A, c, hA, hc, hAc⟩ := torus_tail C hβ hW hε
    refine ⟨A, c, hA, hc, fun n h hh => ⟨tiltUpper_nonneg (hW _).law _ _ _,
      field_tilted_upper C hW (n + n₀) _ _, ?_⟩⟩
    have hV := evenVolume_pos d (n + n₀)
    refine (tiltUpper_le (hW (n + n₀)).law hV (levels_eq C _) (by positivity) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hAc (n + n₀)) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    rw [neg_mul, ← sub_eq_add_neg]
    rfl
  tiltedSecondTrans n h := ∑ i, tilt (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀))
    (β * evenVolume d (n + n₀) * h) i * (rad (evenVolume d (n + n₀)) i ^ 2 +
      rad (evenVolume d (n + n₀)) i / evenVolume d (n + n₀) - comp (evenVolume d (n + n₀)) i ^ 2)
  tiltedSpinSq n h := ∑ i, tilt (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀))
    (β * evenVolume d (n + n₀) * h) i * (rad (evenVolume d (n + n₀)) i ^ 2 +
      rad (evenVolume d (n + n₀)) i / evenVolume d (n + n₀))
  htilted_casimir_eq n h _ := ⟨tilt_transverse_nonneg (hW _).law (evenVolume_pos d _) _,
    field_casimir C hW (n + n₀) _⟩
  htilted_spinSq_le n h ε _ hε := tilt_square_le (hW _).law (evenVolume_pos d _) (spin_nonneg C)
    (levels_eq C _) _ (by linarith)
  htilted_moment_lip n h u hu k _ :=
    field_lipschitz C hW (n + n₀) hm.le (magnetization_le C hβ) h (norm_euc hu) k

end HeisenbergDyson.Spherical
