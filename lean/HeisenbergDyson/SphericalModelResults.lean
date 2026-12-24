-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalModelFill
public import HeisenbergDyson.SphericalModelMoments

@[expose] public section

/-!
# The results on the torus from the results on the model

The conclusions of the general theorem for the model of the even tori, in the terms of the partition
function and the Gibbs expectations of the torus.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet MeasureTheory Set

namespace HeisenbergDyson.Spherical

/-! ### Shifts and locally uniform limits -/

lemma eventually_shift {P : ℕ → Prop} (n₀ : ℕ) (h : ∀ᶠ n in atTop, P (n + n₀)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + n₀, fun n hn => ?_⟩
  have h1 := hN (n - n₀) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h1

lemma locally_of_balls {E Y : Type*} [SeminormedAddCommGroup E] [PseudoMetricSpace Y]
    {F : ℕ → E → Y} {g : E → Y} (n₀ : ℕ)
    (h : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun n => F (n + n₀)) g atTop (Metric.closedBall 0 R)) :
    TendstoLocallyUniformly F g atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.closedBall 0 (‖x‖ + 1), ?_, ?_⟩
  · refine mem_of_superset (Metric.closedBall_mem_nhds x one_pos) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall_iff_norm] at hy
    linarith [norm_sub_norm_le y x]
  · refine eventually_shift n₀ ?_
    exact Metric.tendstoUniformlyOn_iff.1 (h (‖x‖ + 1) (by positivity)) ε hε

section Torus
variable {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) {W : ℕ → ℕ → ℝ}
  (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n))
include hβ hW

omit hβ hW in
lemma sum_coords {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) : ∑ a : Fin 3, u.ofLp a ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]

/-! ### The partition function -/

omit hW in
lemma scale_ne (n : ℕ) : ((β * evenVolume d n : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (mul_pos hβ (evenVolume_pos d n)).ne'

lemma partition_zero_ne (n : ℕ) : torusPartition C n β 0 ≠ 0 := by
  intro h0
  have h1 := torus_ratio C hβ (hW n) 0
  rw [h0, div_zero] at h1
  have h2 := phi_ofReal (levels C n) (W n) (evenVolume d n) 0
  rw [rphi_zero (hW n).law, Complex.ofReal_zero, Complex.ofReal_one, ← h1] at h2
  exact zero_ne_one h2

/-- The partition function is a scaled `Φ`. -/
lemma partition_eq (n : ℕ) : torusPartition C n β = fun h : ℂ =>
    torusPartition C n β 0 *
      phi (levels C n) (W n) (evenVolume d n) (((β * evenVolume d n : ℝ) : ℂ) * h) := by
  funext h
  have h1 := scale_ne (d := d) hβ n
  rw [← torus_ratio C hβ (hW n), mul_div_cancel₀ _ (partition_zero_ne C hβ hW n)]
  congr 1
  push_cast at h1 ⊢
  rw [mul_div_cancel_left₀ _ h1]

lemma partition_eq_zero_iff (n : ℕ) (h : ℂ) : torusPartition C n β h = 0 ↔
    phi (levels C n) (W n) (evenVolume d n) (((β * evenVolume d n : ℝ) : ℂ) * h) = 0 := by
  rw [partition_eq C hβ hW n]
  exact mul_eq_zero_iff_left (partition_zero_ne C hβ hW n)

lemma partition_deriv (n : ℕ) (h : ℂ) : deriv (torusPartition C n β) h =
    torusPartition C n β 0 * (((β * evenVolume d n : ℝ) : ℂ) *
      deriv (phi (levels C n) (W n) (evenVolume d n)) (((β * evenVolume d n : ℝ) : ℂ) * h)) := by
  have h0 : phi (levels C n) (W n) (evenVolume d n) 0 = 1 := by
    rw [← Complex.ofReal_zero, phi_ofReal, rphi_zero (hW n).law, Complex.ofReal_one]
  rw [partition_eq C hβ hW n, deriv_const_mul_field]
  simp only [mul_zero]
  rw [deriv_comp_mul_left, smul_eq_mul, h0, mul_one]

/-- The zeros of the partition function from the zeros of `Φ`. -/
lemma zeros_of_phi (n : ℕ) {m : ℝ} (hm : 0 < m) {K : ℕ} {ε : ℝ} (hε : ε ≤ Real.pi / (4 * m))
    {y : Fin K → ℝ}
    (hy : ∀ j : Fin K, |y j - Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m| < ε ∧
      phi (levels C n) (W n) (evenVolume d n) (Complex.I * (y j : ℂ)) = 0 ∧
      phi (levels C n) (W n) (evenVolume d n) (-Complex.I * (y j : ℂ)) = 0 ∧
      deriv (phi (levels C n) (W n) (evenVolume d n)) (Complex.I * (y j : ℂ)) ≠ 0 ∧
      deriv (phi (levels C n) (W n) (evenVolume d n)) (-Complex.I * (y j : ℂ)) ≠ 0)
    (hall : ∀ t : ℂ, ‖t‖ ≤ ((K : ℝ) + 1 / 2) * Real.pi / m →
      phi (levels C n) (W n) (evenVolume d n) t = 0 →
        ∃ j : Fin K, t = Complex.I * (y j : ℂ) ∨ t = -Complex.I * (y j : ℂ)) (hε0 : 0 < ε) :
    ∃ y : ℕ → ℝ, 0 < y 0 ∧ StrictMono y ∧
      (∀ j < K, ∀ s ∈ ({1, -1} : Set ℂ), torusPartition C n β (s * Complex.I * y j) = 0 ∧
        deriv (torusPartition C n β) (s * Complex.I * y j) ≠ 0) ∧
      (∀ j < K, |β * evenVolume d n * y j - Real.pi * (j + 1) / m| ≤ ε) ∧
      ∀ h : ℂ, torusPartition C n β h = 0 →
        (∃ j < K, h = Complex.I * y j ∨ h = -(Complex.I * y j)) ∨ ∀ j < K, y j < ‖h‖ := by
  set c := β * evenVolume d n with hc
  have hc0 : 0 < c := mul_pos hβ (evenVolume_pos d n)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  let z : ℕ → ℝ := fun j => if hj : j < K then y ⟨j, hj⟩ else Real.pi * (j + 1) / m
  have hz (j : ℕ) : |z j - Real.pi * (j + 1) / m| < ε := by
    by_cases hj : j < K
    · have h1 := (hy ⟨j, hj⟩).1
      simp only [z, dif_pos hj]
      push_cast at h1
      exact h1
    · simp only [z, dif_neg hj, sub_self, abs_zero]
      exact hε0
  have hstep (j : ℕ) : Real.pi * ((j : ℝ) + 1) / m = Real.pi / m * j + Real.pi / m := by ring
  have hp : 0 < Real.pi / m := by positivity
  have hq : Real.pi / (4 * m) = Real.pi / m / 4 := by field_simp
  have hzK (j : ℕ) (hj : j < K) : z j = y ⟨j, hj⟩ := dif_pos hj
  have hcz (j : ℕ) : (c : ℂ) * ((z j / c : ℝ) : ℂ) = z j := by
    push_cast
    field_simp
  refine ⟨fun j => z j / c, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_lt.1 (hz 0)
    rw [hstep] at h1
    have h2 : 0 < z 0 := by
      push_cast at h1
      linarith [h1.1]
    positivity
  · refine strictMono_nat_of_lt_succ fun j => ?_
    have h1 := abs_lt.1 (hz j)
    have h2 := abs_lt.1 (hz (j + 1))
    rw [hstep] at h1 h2
    push_cast at h2
    have h3 : z j < z (j + 1) := by linarith [h1.2, h2.1]
    gcongr
  · intro j hj s hs
    obtain ⟨-, h1, h2, h3, h4⟩ := hy ⟨j, hj⟩
    rw [← hzK j hj] at h1 h2 h3 h4
    have h5 : (c : ℂ) * (s * Complex.I * ((z j / c : ℝ) : ℂ)) = s * Complex.I * z j := by
      rw [← hcz j]; ring
    rw [partition_eq_zero_iff C hβ hW, partition_deriv C hβ hW, ← hc, h5]
    have h6 : ∀ v : ℂ, v ≠ 0 → torusPartition C n β 0 * ((c : ℂ) * v) ≠ 0 := fun v hv =>
      mul_ne_zero (partition_zero_ne C hβ hW n) (mul_ne_zero hcC hv)
    rcases hs with rfl | hs
    · rw [one_mul]
      exact ⟨h1, h6 _ h3⟩
    · rw [mem_singleton_iff] at hs
      rw [hs, neg_one_mul]
      exact ⟨h2, h6 _ h4⟩
  · intro j _
    rw [mul_div_cancel₀ _ hc0.ne']
    exact (hz j).le
  · intro h hh
    rw [partition_eq_zero_iff C hβ hW, ← hc] at hh
    by_cases hR : ‖(c : ℂ) * h‖ ≤ ((K : ℝ) + 1 / 2) * Real.pi / m
    · left
      obtain ⟨j, hj⟩ := hall _ hR hh
      refine ⟨j.1, j.2, ?_⟩
      have h1 : z j.1 = y j := hzK j.1 j.2
      rw [← h1, ← hcz j.1] at hj
      rcases hj with hj | hj
      · left
        apply mul_left_cancel₀ hcC
        rw [hj]; ring
      · right
        apply mul_left_cancel₀ hcC
        rw [hj]; ring
    · right
      intro j hj
      rw [not_le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at hR
      have h1 := abs_lt.1 (hz j)
      rw [hstep] at h1
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast hj
      have h3 : ((K : ℝ) + 1 / 2) * Real.pi / m = Real.pi / m * K + Real.pi / m / 2 := by ring
      have h4 : Real.pi / m * ((j : ℝ) + 1) ≤ Real.pi / m * K := by gcongr
      rw [div_lt_iff₀ hc0, mul_comm]
      linarith [h1.2]

/-! ### The magnetization in the scaled field -/

omit hβ in
/-- The mean of the third component is the logarithmic derivative of the partition ratio. -/
lemma mean_third (n : ℕ) (h : ℝ) :
    (evenVolume d n)⁻¹ * torusExpectation C n β h (totalSpin C.S_twice 2) =
      deriv (fun x : ℝ => (phi (levels C n) (W n) (evenVolume d n) (x : ℂ)).re)
          (β * evenVolume d n * h) /
        (phi (levels C n) (W n) (evenVolume d n) ((β * evenVolume d n * h : ℝ) : ℂ)).re := by
  have hV := evenVolume_pos d n
  set ξ := β * evenVolume d n * h with hξ
  have h1 : torusExpectation C n β h (totalSpin C.S_twice 2) =
      ∑ i : Level (levels C n), tilt (levels C n) (W n) (evenVolume d n) ξ i *
        (evenVolume d n * comp (evenVolume d n) i) := by
    rw [torusExpectation_eq, totalSpin_diag]
    have h2 := tilted_level (torusGibbs_invariant C β n) (hW n) ξ fun x => x
    rw [torus_vol] at h2
    exact h2
  have h3 : HasDerivAt (fun x : ℝ => (phi (levels C n) (W n) (evenVolume d n) (x : ℂ)).re)
      (∑ i : Level (levels C n), wt (W n) i * (Real.exp (ξ * comp (evenVolume d n) i) *
        comp (evenVolume d n) i)) ξ := by
    simp only [phi_ofReal_re, rphi]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
    have h4 := ((hasDerivAt_id ξ).mul_const (comp (evenVolume d n) i)).exp
    simpa using h4
  rw [h1, h3.deriv, phi_ofReal_re, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tilt]
  field_simp

lemma mean_third_scaled (n : ℕ) (ξ : ℝ) :
    (evenVolume d n)⁻¹ * torusExpectation C n β (ξ / (β * evenVolume d n)) (totalSpin C.S_twice 2) =
      deriv (fun x : ℝ => (phi (levels C n) (W n) (evenVolume d n) (x : ℂ)).re) ξ /
        (phi (levels C n) (W n) (evenVolume d n) (ξ : ℂ)).re := by
  rw [mean_third C hW, mul_div_cancel₀ _ (mul_pos hβ (evenVolume_pos d n)).ne']

lemma susceptibility_scaled (n : ℕ) (ξ : ℝ) :
    (β * evenVolume d n)⁻¹ * deriv (fun h => (evenVolume d n)⁻¹ *
        torusExpectation C n β h (totalSpin C.S_twice 2)) (ξ / (β * evenVolume d n)) =
      deriv (fun y : ℝ =>
        deriv (fun x : ℝ => (phi (levels C n) (W n) (evenVolume d n) (x : ℂ)).re) y /
          (phi (levels C n) (W n) (evenVolume d n) (y : ℂ)).re) ξ := by
  have hc := (mul_pos hβ (evenVolume_pos d n)).ne'
  simp only [mean_third C hW]
  have h1 := deriv_comp_mul_left (β * evenVolume d n) (fun y : ℝ =>
    deriv (fun x : ℝ => (phi (levels C n) (W n) (evenVolume d n) (x : ℂ)).re) y /
      (phi (levels C n) (W n) (evenVolume d n) (y : ℂ)).re) (ξ / (β * evenVolume d n))
  rw [h1, smul_eq_mul, mul_div_cancel₀ _ hc, inv_mul_cancel_left₀ hc]

/-! ### The moments in the scaled field -/

/-- The moments in the scaled field, from the exponential moments. -/
lemma tilted_moments {m : ℝ} (hm : 0 < m) (hmS : m ≤ C.spin) (n₀ : ℕ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hmgf : ∀ R : ℝ, 0 < R → TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => spinMean (tilted (torusGibbs C β (n + n₀)) p.1)
        (expOp (Site d (n + n₀)) C.S_twice u p.2))
      (fun p : ℝ × ℝ => (sinhSinc m
        (√((p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2) : ℂ)).re /
          (sinhSinc m (p.1 : ℂ)).re) atTop (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) (k : ℕ) :
    TendstoLocallyUniformly (fun (n : ℕ) (ξ : ℝ) =>
      torusExpectation C (n + n₀) β (ξ / (β * evenVolume d (n + n₀)))
        (momentOp (Site d (n + n₀)) C.S_twice u k)) (fun ξ => tiltedMoment m ξ u k) atTop := by
  have hS := spin_nonneg C
  have hscale (n : ℕ) (ξ : ℝ) : β * evenVolume d n * (ξ / (β * evenVolume d n)) = ξ :=
    mul_div_cancel₀ _ (mul_pos hβ (evenVolume_pos d n)).ne'
  simp only [torusExpectation_eq, hscale]
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro ξ₀
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  let c : ℕ × ℝ → ℕ → ℝ := fun p j => spinMean (tilted (torusGibbs C β (p.1 + n₀)) p.2)
    (momentOp (Site d (p.1 + n₀)) C.S_twice u j) - tiltedMoment m p.2 u j
  have hbound (p : ℕ × ℝ) (j : ℕ) : |c p j| ≤ 2 * C.spin ^ j := by
    have h1 : |spinMean (tilted (torusGibbs C β (p.1 + n₀)) p.2)
        (momentOp (Site d (p.1 + n₀)) C.S_twice u j)| ≤ C.spin ^ j :=
      abs_momentOp_le (torusGibbs_invariant C β (p.1 + n₀)) (hW (p.1 + n₀)) p.2 hu j
    have h2 := abs_tiltedMoment_le hm p.2 hu j
    have h3 : m ^ j ≤ C.spin ^ j := by gcongr
    exact (abs_sub _ _).trans (by linarith)
  have hgen (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      Tendsto (fun p => ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * c p j) (atTop ×ˢ 𝓝 ξ₀) (𝓝 0) := by
    have hsum (p : ℕ × ℝ) : ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * c p j =
        spinMean (tilted (torusGibbs C β (p.1 + n₀)) p.2)
          (expOp (Site d (p.1 + n₀)) C.S_twice u t) -
        (sinhSinc m (√((t * u 0) ^ 2 + (t * u 1) ^ 2 + (p.2 + t * u 2) ^ 2) : ℂ)).re /
          (sinhSinc m (p.2 : ℂ)).re := by
      have h1 := expOp_series (torusGibbs_invariant C β (p.1 + n₀)) (hW (p.1 + n₀)) p.2 t hu
      refine HasSum.tsum_eq ((h1.sub (tiltedMoment_hasSum hm p.2 t u)).congr_fun fun j => ?_)
      simp only [c]
      ring
    simp only [hsum]
    rw [Metric.tendsto_nhds]
    intro η hη
    have hR : 0 < |ξ₀| + 1 := by positivity
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hmgf (|ξ₀| + 1) hR) η hη
    have h2 : ∀ᶠ ξ in 𝓝 ξ₀, ξ ∈ Set.Icc (-(|ξ₀| + 1)) (|ξ₀| + 1) :=
      Icc_mem_nhds (by linarith [neg_abs_le ξ₀]) (by linarith [le_abs_self ξ₀])
    filter_upwards [h1.prod_mk h2] with p hp
    have h3 := hp.1 (p.2, t) ⟨hp.2, by linarith [abs_nonneg ξ₀], by linarith [abs_nonneg ξ₀]⟩
    rw [dist_comm] at h3
    rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have h1 := moments_tendsto hS hbound hgen k
  refine (tendsto_zero_iff_abs_tendsto_zero _).1 h1 |>.congr fun p => ?_
  rw [Function.comp_apply, dist_comm, Real.dist_eq]

end Torus

end HeisenbergDyson.Spherical
