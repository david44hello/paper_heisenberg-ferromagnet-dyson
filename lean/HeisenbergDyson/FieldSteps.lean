-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPressure
public import HeisenbergDyson.FromComparison
public import HeisenbergDyson.LaterPeriods

@[expose] public section

/-!
# Steps from the mesh to the comparison with the ideal magnon gas

The potential of the later periods at its source is `u` times the rate of the ideal magnon gas; the
boundary of a large cube is small against its volume; and a limit theorem for integrals.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet HeisenbergDyson.LeeYang HeisenbergDyson.Main

namespace HeisenbergDyson

variable {d : ℕ}

theorem siteKernel_origin (C : FiniteRangeCoupling d) (t : ℝ) :
    Heat.siteKernel C t 0 = C.heatKernelOrigin t := by
  simp [Heat.siteKernel, FiniteRangeCoupling.heatKernelOrigin,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.rpow_natCast, neg_mul]

theorem later_origin (C : FiniteRangeCoupling d) (β u : ℝ) :
    Heat.later C β u 0 0 = u * magnonRate C β u := by
  unfold Heat.later magnonRate
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [add_zero, siteKernel_origin, pow_succ]
  ring

/-- The rate of the ideal magnon gas is bounded and continuous up to the fugacity `1`. -/
theorem magnonRate_bounds (C : FiniteRangeCoupling d) : ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 1 ≤ β →
    ContinuousOn (magnonRate C β) (Set.Icc 0 1) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ magnonRate C β u ∧ magnonRate C β u ≤ K := by
  obtain ⟨K₁, hK₁, hker⟩ := Heat.siteKernel_le C
  have hker0 : ∀ t : ℝ, 0 ≤ t → C.heatKernelOrigin t ≤ K₁ * (1 + t) ^ (-(d : ℝ) / 2) := by
    intro t ht
    have h := hker t 0 ht
    rw [siteKernel_origin, Heat.decay] at h
    simp only [norm_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h
    exact (le_abs_self _).trans h
  let bound : ℕ → ℝ := fun n => K₁ * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹
  have hbound_nonneg : ∀ n, 0 ≤ bound n := fun n => by dsimp only [bound]; positivity
  have hbound_sum : Summable bound :=
    (summable_succ_rpow_inv (by norm_num : (1 : ℝ) < 3 / 2)).mul_left K₁
  have htsum_nonneg : 0 ≤ ∑' n, bound n := tsum_nonneg hbound_nonneg
  refine ⟨(∑' n, bound n) + 1, by linarith, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  have hterm_nonneg : ∀ n (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := by
    intro n u hu
    have ht0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * β := by positivity
    exact mul_nonneg (pow_nonneg hu.1 n) (heatKernelOrigin_bounds C ht0).1
  have hterm_le : ∀ n (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) ≤ bound n := by
    intro n u hu
    have hun1 : u ^ n ≤ 1 := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right ih hu.1).trans (by linarith [hu.2])
    have ht0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * β := by positivity
    have hp0 : 0 ≤ C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) :=
      (heatKernelOrigin_bounds C ht0).1
    have h1 : u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) ≤
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := by nlinarith
    have h2 : C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) ≤
        K₁ * (1 + ((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2) := hker0 _ ht0
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
    have hbase1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbase2 : (n : ℝ) + 1 ≤ 1 + ((n + 1 : ℕ) : ℝ) * β := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤
        (1 + ((n + 1 : ℕ) : ℝ) * β) ^ ((d : ℝ) / 2) :=
      (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)).trans
        (Real.rpow_le_rpow (by positivity) hbase2 (by positivity))
    have hinv : (1 + ((n + 1 : ℕ) : ℝ) * β) ^ (-(d : ℝ) / 2) ≤
        (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) hpow
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hinv hK₁.le)
  unfold magnonRate
  refine ⟨?_, fun u hu => ⟨?_, ?_⟩⟩
  · refine continuousOn_tsum (fun n => ((continuous_pow n).mul continuous_const).continuousOn)
      hbound_sum fun n u hu => ?_
    rw [Real.norm_of_nonneg (hterm_nonneg n u hu)]
    exact hterm_le n u hu
  · exact tsum_nonneg fun n => hterm_nonneg n u hu
  · have hsum_u : Summable (fun n : ℕ => u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) :=
      Summable.of_nonneg_of_le (fun n => hterm_nonneg n u hu) (fun n => hterm_le n u hu) hbound_sum
    have hle : (∑' n : ℕ, u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) ≤ ∑' n, bound n :=
      hasSum_le (fun n => hterm_le n u hu) hsum_u.hasSum hbound_sum.hasSum
    linarith

/-- The sites of the cube whose ball of radius `r` is not inside the cube. -/
def rim (d N : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  (cube d N).filter fun x => ¬ ∀ v, ‖v - x‖ ≤ r → v ∈ cube d N

private lemma cube_card (d N : ℕ) : (cube d N).card = (2 * N + 1) ^ d := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

private lemma mem_cube_iff {N : ℕ} {x : Fin d → ℤ} :
    x ∈ cube d N ↔ ∀ j : Fin d, -(N : ℤ) ≤ x j ∧ x j ≤ (N : ℤ) := by
  simp [cube, Fintype.mem_piFinset, Finset.mem_Icc]

theorem rim_density (hd : 1 ≤ d) (r : ℝ) :
    Tendsto (fun N : ℕ => ((rim d N r).card : ℝ) / (cube d N).card) atTop (𝓝 0) := by
  let q : ℕ := ⌈r⌉₊
  have hcard_le : ∀ N : ℕ, q ≤ N →
      ((rim d N r).card : ℝ) / (cube d N).card ≤
        1 - (1 - (2 * (q : ℝ)) / ((2 * N + 1 : ℕ) : ℝ)) ^ d := by
    intro N hqN
    have hcsub : cube d (N - q) ⊆ cube d N := by
      intro x hx
      rw [mem_cube_iff] at hx ⊢
      intro j
      have hj := hx j
      omega
    have hdisj : Disjoint (rim d N r) (cube d (N - q)) := by
      rw [Finset.disjoint_left]
      intro x hxr hxin
      rw [rim, Finset.mem_filter] at hxr
      apply hxr.2
      intro v hv
      rw [mem_cube_iff] at hxin ⊢
      intro j
      have h1 : ‖v j - x j‖ ≤ (q : ℝ) :=
        (norm_le_pi_norm (v - x) j).trans (hv.trans (Nat.le_ceil r))
      simp only [Int.norm_eq_abs, Int.cast_abs, abs_le] at h1
      push_cast at h1
      have h2l : -(q : ℤ) ≤ v j - x j := by
        rw [← Int.cast_le (R := ℝ)]; push_cast; exact h1.1
      have h2r : v j - x j ≤ (q : ℤ) := by
        rw [← Int.cast_le (R := ℝ)]; push_cast; exact h1.2
      have hxj := hxin j
      omega
    have hsum : (rim d N r).card + (cube d (N - q)).card ≤ (cube d N).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hcsub)
    have hpos : (0 : ℝ) < ((cube d N).card : ℝ) := by
      rw [cube_card]; positivity
    have hdiv : ((rim d N r).card : ℝ) / (cube d N).card ≤
        1 - ((cube d (N - q)).card : ℝ) / (cube d N).card := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hpos]
      exact_mod_cast hsum
    have hratio : ((cube d (N - q)).card : ℝ) / (cube d N).card =
        (1 - (2 * (q : ℝ)) / ((2 * N + 1 : ℕ) : ℝ)) ^ d := by
      rw [cube_card, cube_card, Nat.cast_pow, Nat.cast_pow, ← div_pow]
      congr 1
      have hsubN : 2 * (N - q) + 1 + 2 * q = 2 * N + 1 := by omega
      have hsubR : ((2 * (N - q) + 1 : ℕ) : ℝ) + 2 * (q : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by
        have h : ((2 * (N - q) + 1 + 2 * q : ℕ) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by
          exact_mod_cast hsubN
        push_cast at h ⊢
        linarith
      have hden : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    linarith
  have h1 : Tendsto (fun N : ℕ => (2 * (q : ℝ)) / ((2 * N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (q : ℝ))).comp
      (tendsto_atTop_mono (fun N => by change N ≤ 2 * N + 1; omega) tendsto_id)
  have hlim : Tendsto (fun N : ℕ => 1 - (1 - (2 * (q : ℝ)) / ((2 * N + 1 : ℕ) : ℝ)) ^ d)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow d)
    simpa only [sub_zero, one_pow, sub_self] using h
  exact squeeze_zero' (Eventually.of_forall fun N => by positivity)
    (eventually_atTop.mpr ⟨q, hcard_le⟩) hlim

theorem surface_density (C : FiniteRangeCoupling d) :
    Tendsto (fun N : ℕ => (surface C (cube d N) : ℝ) / (cube d N).card) atTop (𝓝 0) := by
  let r : ℝ := ∑ v ∈ C.support, ‖v‖
  have hle : ∀ N : ℕ, (surface C (cube d N) : ℝ) / (cube d N).card ≤
      (C.support.card : ℝ) * (((rim d N r).card : ℝ) / (cube d N).card) := by
    intro N
    have hsub : ((cube d N ×ˢ C.support).filter fun e => e.1 + e.2 ∉ cube d N) ⊆
        rim d N r ×ˢ C.support := by
      intro e he
      rw [Finset.mem_filter, Finset.mem_product] at he
      rw [Finset.mem_product, rim, Finset.mem_filter]
      refine ⟨⟨he.1.1, fun hall => he.2 ?_⟩, he.1.2⟩
      apply hall (e.1 + e.2)
      rw [add_sub_cancel_left]
      exact Finset.single_le_sum (fun w _ => norm_nonneg w) he.1.2
    have hcard : surface C (cube d N) ≤ (rim d N r).card * C.support.card := by
      simpa only [surface, Finset.card_product] using Finset.card_le_card hsub
    rw [← mul_div_assoc, mul_comm (C.support.card : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hlim : Tendsto (fun N : ℕ =>
      (C.support.card : ℝ) * (((rim d N r).card : ℝ) / (cube d N).card)) atTop (𝓝 0) := by
    have hd1 : 1 ≤ d := by have := C.hd; omega
    have h := (rim_density hd1 r).const_mul (C.support.card : ℝ)
    simpa only [mul_zero] using h
  exact squeeze_zero (fun N => by positivity) hle hlim

/-- **A limit theorem.** The functions are bounded, and at every point eventually at most `q`. -/
theorem eventually_integral_le {x y q M : ℝ} (hxy : x ≤ y) (F : ℕ → ℝ → ℝ)
    (hF : ∀ n, ContinuousOn (F n) (Set.Icc x y)) (hM : ∀ n, ∀ u ∈ Set.Icc x y, |F n u| ≤ M)
    (hq : ∀ u ∈ Set.Ioo x y, ∀ᶠ n in atTop, F n u ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ u in x..y, F n u ≤ q * (y - x) + ε := by
  let H : ℕ → ℝ → ℝ := fun n u => max (F n u - q) 0
  have hH_cont : ∀ n, ContinuousOn (H n) (Set.Icc x y) := by
    intro n
    have hg : ContinuousOn (fun u => F n u - q) (Set.Icc x y) :=
      (hF n).sub continuousOn_const
    have hgn : ContinuousOn (fun u => ‖F n u - q‖) (Set.Icc x y) :=
      continuous_norm.comp_continuousOn hg
    have hcomb : ContinuousOn (fun u => ((F n u - q) + ‖F n u - q‖) * (2 : ℝ)⁻¹) (Set.Icc x y) :=
      (hg.add hgn).mul continuousOn_const
    have hH_eq : H n = fun u => ((F n u - q) + ‖F n u - q‖) * (2 : ℝ)⁻¹ := by
      funext u
      dsimp only [H]
      rcases le_total (F n u - q) 0 with h | h
      · have hn : ‖F n u - q‖ = -(F n u - q) := by
          rw [← norm_neg, Real.norm_of_nonneg (by linarith)]
        rw [max_eq_right h, hn]
        ring
      · rw [max_eq_left h, Real.norm_of_nonneg h]
        ring
    rw [hH_eq]
    exact hcomb
  have hHi : ∀ n, IntervalIntegrable (H n) MeasureTheory.volume x y := fun n =>
    (hH_cont n).intervalIntegrable_of_Icc hxy
  have hBi : IntervalIntegrable (fun _ : ℝ => |M| + |q|) MeasureTheory.volume x y :=
    continuousOn_const.intervalIntegrable_of_Icc hxy
  have hH_bound : ∀ n, ∀ u ∈ Set.Icc x y, ‖H n u‖ ≤ |M| + |q| := by
    intro n u hu
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have h1 : F n u ≤ M := (le_abs_self _).trans (hM n u hu)
    have h2 : M ≤ |M| := le_abs_self M
    have h3 : -q ≤ |q| := neg_le_abs q
    linarith
  have hae_ne : ∀ᶠ u in MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioc x y)), u ≠ y := by
    refine MeasureTheory.ae_restrict_of_ae ?_
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.measure_singleton]
  have hH_tendsto : ∀ᶠ u in MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioc x y)),
      Tendsto (fun n => H n u) atTop (𝓝 (0 : ℝ)) := by
    refine ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).and hae_ne).mono fun u ⟨hu, huy⟩ => ?_
    have hu_oo : u ∈ Set.Ioo x y := ⟨hu.1, lt_of_le_of_ne hu.2 huy⟩
    have hzero : ∀ᶠ n in atTop, H n u = 0 :=
      (hq u hu_oo).mono fun n hn => max_eq_right (sub_nonpos.mpr hn)
    exact tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm)
  have hH_int_lim : Tendsto (fun n => ∫ u in x..y, H n u) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ∫ u in Set.Ioc x y, H n u) atTop
        (𝓝 (∫ u in Set.Ioc x y, (0 : ℝ))) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ => |M| + |q|)
        (fun n => (hHi n).1.aestronglyMeasurable)
        hBi.1
        (fun n => (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
          hH_bound n u (Set.Ioc_subset_Icc_self hu))
        hH_tendsto
    simp only [MeasureTheory.integral_zero] at hlim
    simpa only [intervalIntegral.integral_of_le hxy] using hlim
  have hH_small : ∀ᶠ n in atTop, ∫ u in x..y, H n u < ε :=
    hH_int_lim.eventually (Iio_mem_nhds hε)
  refine hH_small.mono fun n hn => ?_
  have hFi : IntervalIntegrable (F n) MeasureTheory.volume x y :=
    (hF n).intervalIntegrable_of_Icc hxy
  have hqi : IntervalIntegrable (fun _ : ℝ => q) MeasureTheory.volume x y :=
    continuousOn_const.intervalIntegrable_of_Icc hxy
  have hmono : ∫ u in x..y, F n u ≤ ∫ u in x..y, (q + H n u) :=
    intervalIntegral.integral_mono_on hxy hFi (hqi.add (hHi n)) fun u _ => by
      dsimp only [H]
      linarith [le_max_left (F n u - q) 0]
  rw [intervalIntegral.integral_add hqi (hHi n), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (y - x) q] at hmono
  linarith

end HeisenbergDyson
