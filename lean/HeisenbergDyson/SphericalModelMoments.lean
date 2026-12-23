-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalModelSphere
public import HeisenbergFerromagnet.Spherical.ZerosAndLangevin

@[expose] public section

/-!
# Moments from exponential moments, and the tilted uniform law of the sphere

If two families of moments are bounded by `S ^ k` and their exponential generating functions come
together at every small positive argument, then all moments come together. The limit law of the
direction in a scaled field has the density proportional to `exp (ξ m v₃)` on the sphere.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet MeasureTheory Set

namespace HeisenbergDyson.Spherical

/-! ### Moments from exponential moments -/

/-- The series of the moments behind the term `k`. -/
lemma tail_le {S : ℝ} (hS : 0 ≤ S) {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 2 * S ^ k) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (k : ℕ) :
    |∑' j : ℕ, t ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ) * c (j + (k + 1))| ≤
      t ^ (k + 1) * (2 * Real.exp S) := by
  have h1 : Summable fun j : ℕ => 2 * (S ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial S).mul_left 2
  have h2 : Summable fun j : ℕ => 2 * (S ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ)) :=
    (summable_nat_add_iff (k + 1)).2 h1
  have h3 : ∑' j : ℕ, 2 * (S ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ)) ≤ 2 * Real.exp S := by
    have h4 := h1.sum_add_tsum_nat_add (k + 1)
    have h5 : ∑' j : ℕ, 2 * (S ^ j / (j.factorial : ℝ)) = 2 * Real.exp S := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have h6 : 0 ≤ ∑ j ∈ Finset.range (k + 1), 2 * (S ^ j / (j.factorial : ℝ)) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  have h4 : ∀ j : ℕ, ‖t ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ) * c (j + (k + 1))‖ ≤
      t ^ (k + 1) * (2 * (S ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ))) := by
    intro j
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h5 : t ^ (j + (k + 1)) ≤ t ^ (k + 1) := pow_le_pow_of_le_one ht.le ht1 (by omega)
    calc _ ≤ t ^ (k + 1) / ((j + (k + 1)).factorial : ℝ) * (2 * S ^ (j + (k + 1))) := by
          have := hc (j + (k + 1))
          gcongr
      _ = _ := by ring
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (h2.mul_left _).hasSum h4).trans ?_
  rw [tsum_mul_left]
  gcongr

/-- **All moments come together** if the exponential moments do. -/
theorem moments_tendsto {ι : Type*} {l : Filter ι} {S : ℝ} (hS : 0 ≤ S) {c : ι → ℕ → ℝ}
    (hc : ∀ i k, |c i k| ≤ 2 * S ^ k)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Tendsto (fun i => ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * c i k) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => c i k) l (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [Metric.tendsto_nhds]
    intro η hη
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    set T := (k.factorial : ℝ) * (2 * Real.exp S) with hT
    have hTpos : 0 < T := by positivity
    obtain ⟨t, ht, ht1, htT⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * T ≤ η / 2 :=
      ⟨min 1 (η / (2 * T)), lt_min one_pos (by positivity), min_le_left _ _, by
        have h1 : min 1 (η / (2 * T)) ≤ η / (2 * T) := min_le_right _ _
        calc _ ≤ η / (2 * T) * T := by gcongr
          _ = η / 2 := by field_simp⟩
    have h1 : Tendsto (fun i => (k.factorial : ℝ) / t ^ k *
        ((∑' j : ℕ, t ^ j / (j.factorial : ℝ) * c i j) -
          ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) * c i j)) l (𝓝 0) := by
      have h2 : Tendsto (fun i => ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) * c i j) l
          (𝓝 (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) * 0)) :=
        tendsto_finset_sum _ fun j hj => (ih j (Finset.mem_range.1 hj)).const_mul _
      have h3 := ((h t ht ht1).sub h2).const_mul ((k.factorial : ℝ) / t ^ k)
      simpa using h3
    rw [Metric.tendsto_nhds] at h1
    filter_upwards [h1 (η / 2) (by positivity)] with i hi
    have hsum : Summable fun j : ℕ => t ^ j / (j.factorial : ℝ) * c i j := by
      refine Summable.of_norm_bounded
        ((Real.summable_pow_div_factorial (t * S)).mul_left 2) fun j => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      calc _ ≤ t ^ j / (j.factorial : ℝ) * (2 * S ^ j) := by
            have := hc i j
            gcongr
        _ = _ := by rw [mul_pow]; ring
    have h4 := hsum.sum_add_tsum_nat_add (k + 1)
    have h5 := tail_le hS (hc i) ht ht1 k
    rw [Finset.sum_range_succ] at h4
    set R := ∑' j : ℕ, t ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ) * c i (j + (k + 1))
    have h6 : c i k = (k.factorial : ℝ) / t ^ k *
        ((∑' j : ℕ, t ^ j / (j.factorial : ℝ) * c i j) -
          ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) * c i j) -
        (k.factorial : ℝ) / t ^ k * R := by
      rw [← h4]
      field_simp
      ring
    have h7 : |(k.factorial : ℝ) / t ^ k * R| ≤ η / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (k.factorial : ℝ) / t ^ k * (t ^ (k + 1) * (2 * Real.exp S)) := by gcongr
        _ = t * T := by rw [hT, pow_succ]; field_simp
        _ ≤ _ := htT
    rw [Real.dist_eq, sub_zero] at hi ⊢
    rw [h6]
    exact (abs_sub _ _).trans_lt (by linarith)

/-! ### The tilted uniform law -/

open Sphere

/-- `sinh (m x) / (m x)` as a mean over an interval. -/
lemma sinhSinc_real {m : ℝ} (hm : 0 < m) (x : ℝ) :
    (sinhSinc m (x : ℂ)).re = 1 / 2 * ∫ y in (-1 : ℝ)..1, Real.exp (m * x * y) := by
  have h1 := ((t09_spherical_law_lee_yang_zeros_and_langevin_crossover.1 m hm).2.1 (x : ℂ))
  have h2 : ∫ y in Set.Icc (-1 : ℝ) 1, Complex.exp ((m : ℂ) * x * (y : ℂ)) =
      ((∫ y in (-1 : ℝ)..1, Real.exp (m * x * y) : ℝ) : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num),
      ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Complex.ofReal_exp, Complex.ofReal_mul]
  rw [h1, h2]
  have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h3, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma inner_third (v : E3) : inner ℝ (EuclideanSpace.single 2 1 : E3) v = v 2 := by
  simp [EuclideanSpace.inner_single_left]

/-- The generating function of the tilted uniform law without its normalization. -/
lemma sphere_mgf {m : ℝ} (hm : 0 < m) (ξ t : ℝ) (u : E3) :
    sphereAverage (fun v => Real.exp (t * m * inner ℝ u v) * Real.exp (ξ * m * v 2)) =
      (sinhSinc m ((√((t * u 0) ^ 2 + (t * u 1) ^ 2 + (ξ + t * u 2) ^ 2) : ℝ) : ℂ)).re := by
  let w : E3 := m • (t • u + ξ • EuclideanSpace.single 2 1)
  have h1 (v : E3) : Real.exp (t * m * inner ℝ u v) * Real.exp (ξ * m * v 2) =
      Real.exp (inner ℝ w v) := by
    rw [← Real.exp_add]
    congr 1
    simp only [w, inner_smul_left, inner_add_left, inner_third, RCLike.conj_to_real]
    ring
  have h2 : ‖w‖ = m * √((t * u 0) ^ 2 + (t * u 1) ^ 2 + (ξ + t * u 2) ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hm.le, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 2
    simp only [Real.norm_eq_abs, sq_abs]
    simp [add_comm]
  simp only [h1]
  rw [sphereAverage_exp, h2, sinhSinc_real hm]

/-- The normalization of the tilted uniform law. -/
lemma sphere_norm {m : ℝ} (hm : 0 < m) (ξ : ℝ) :
    sphereAverage (fun v => Real.exp (ξ * m * v 2)) = (sinhSinc m (ξ : ℂ)).re := by
  have h1 := sphere_mgf hm ξ 0 0
  simp only [zero_mul, Real.exp_zero, one_mul, zero_pow (two_ne_zero), zero_add, add_zero,
    Real.sqrt_sq_eq_abs] at h1
  rw [h1]
  rcases abs_choice ξ with h | h
  · rw [h]
  · have h2 := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      fun y : ℝ => Real.exp (m * ξ * y)
    rw [neg_neg] at h2
    rw [h, sinhSinc_real hm, sinhSinc_real hm, ← h2]
    congr 2
    funext y
    ring_nf

lemma sphere_norm_pos {m : ℝ} (hm : 0 < m) (ξ : ℝ) : 0 < (sinhSinc m (ξ : ℂ)).re := by
  rw [sinhSinc_real hm]
  have h1 : 0 < ∫ y in (-1 : ℝ)..1, Real.exp (m * ξ * y) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (m * ξ * y)).intervalIntegrable _ _)
      (fun y => Real.exp_pos _) (by norm_num)
  positivity

/-- The moments of the limit law of the direction. -/
def tiltedMoment (m ξ : ℝ) (u : E3) (k : ℕ) : ℝ :=
  m ^ k * ((sphereAverage fun v => inner ℝ u v ^ k * Real.exp (ξ * m * v 2)) /
    sphereAverage fun v => Real.exp (ξ * m * v 2))

lemma abs_tiltedMoment_le {m : ℝ} (hm : 0 < m) (ξ : ℝ) {u : E3} (hu : ‖u‖ = 1) (k : ℕ) :
    |tiltedMoment m ξ u k| ≤ m ^ k := by
  have hA : 0 < sphereAverage fun v => Real.exp (ξ * m * v 2) := by
    rw [sphere_norm hm]; exact sphere_norm_pos hm ξ
  have h1 : |sphereAverage fun v => inner ℝ u v ^ k * Real.exp (ξ * m * v 2)| ≤
      sphereAverage fun v => Real.exp (ξ * m * v 2) := by
    refine sphereAverage_abs_le (by fun_prop) (by fun_prop) fun v hv => ?_
    rw [abs_mul, abs_pow, Real.abs_exp]
    have h2 : |inner ℝ u v| ≤ 1 := by
      have := abs_real_inner_le_norm u v
      rwa [hu, hv, one_mul] at this
    exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (abs_nonneg _) h2)
  rw [tiltedMoment, abs_mul, abs_of_pos (pow_pos hm k), abs_div, abs_of_pos hA]
  exact mul_le_of_le_one_right (pow_pos hm k).le ((div_le_one hA).2 h1)

lemma tiltedMoment_hasSum {m : ℝ} (hm : 0 < m) (ξ t : ℝ) (u : E3) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) * tiltedMoment m ξ u k)
      ((sinhSinc m ((√((t * u 0) ^ 2 + (t * u 1) ^ 2 + (ξ + t * u 2) ^ 2) : ℝ) : ℂ)).re /
        (sinhSinc m (ξ : ℂ)).re) := by
  have h1 := sphereAverage_exp_hasSum (a := fun v => t * m * inner ℝ u v)
    (g := fun v => Real.exp (ξ * m * v 2)) (by fun_prop) (by fun_prop)
  rw [sphere_mgf hm] at h1
  refine (h1.div_const (sinhSinc m (ξ : ℂ)).re).congr_fun fun k => ?_
  have h2 : (sphereAverage fun v => (t * m * inner ℝ u v) ^ k * Real.exp (ξ * m * v 2)) =
      (t * m) ^ k * sphereAverage fun v => inner ℝ u v ^ k * Real.exp (ξ * m * v 2) := by
    rw [← sphereAverage_const_mul]
    congr 1
    funext v
    rw [mul_pow]
    ring
  rw [tiltedMoment, h2, sphere_norm hm, mul_pow]
  ring

end HeisenbergDyson.Spherical
