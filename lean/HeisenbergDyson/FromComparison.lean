-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.AnalyticPressure
public import HeisenbergFerromagnet.Analyticity.MainThermodynamics

@[expose] public section

/-!
# From the comparison with free magnons to Theorems 1.1 and 1.3

The comparison bounds the increments of the logarithm of the partition polynomial per site, as a
function of the fugacity, against those of the ideal magnon gas. Together with the one-magnon
coefficient it gives the expansions of the free energy, the internal energy, the magnetization and
the susceptibility.
-/

noncomputable section
open scoped BigOperators Topology
open Filter HeisenbergFerromagnet Metric

namespace HeisenbergDyson.Main

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- `n(u) / u = ∑_{n ≥ 0} u ^ n p_{(n+1)β}(0)`, the ideal magnon density divided by the fugacity. -/
def magnonRate (β u : ℝ) : ℝ := ∑' n : ℕ, u ^ n * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)

/-- The comparison with the ideal magnon gas, uniformly in the fugacity. -/
def Comparison : Prop :=
  ∃ β₀ K : ℝ, 1 ≤ β₀ ∧ 0 < K ∧ ∀ β : ℝ, β₀ ≤ β → ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 →
    |siteLog C β y - siteLog C β x - ∫ u in x..y, magnonRate C β u| ≤
      K * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * (y - x)

/-- The one-magnon coefficient: the derivative at `z = 0` of the holomorphic limit. -/
def OneMagnonCoefficient : Prop :=
  ∀ β : ℝ, 0 < β → ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) →
    (∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) → deriv G 0 = (C.heatKernelOrigin β : ℂ)

/-! ### The partition polynomial: high fields, the temperature, the logarithmic derivative -/

section Poly
open scoped Classical Matrix Matrix.Norms.Operator NNReal
open HeisenbergDyson.LeeYang

variable {X : Type} [Fintype X]

/-- The partition polynomial is at most `(1 + ℓ z) ^ |X|`: exchange lowers it, and without exchange
it is a product over the sites. -/
private lemma realPoly_le_linear (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    realPoly ℓ c z ≤ (1 + ℓ * z) ^ Fintype.card X := by
  refine (realPoly_anti ℓ (c := fun _ _ => 0) (fun _ _ => zero_le) hz).trans ?_
  have h1 : realPoly ℓ (fun _ _ : X => (0 : ℝ≥0)) z =
      ∑ k : X → Fin (ℓ + 1), ∏ x, z ^ (ℓ - (k x).val) := by
    unfold realPoly
    rw [spinExchange_zero, NormedSpace.exp_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.one_apply_eq, one_mul, Finset.prod_pow_eq_pow_sum]
    rfl
  have h2 : ∑ k : X → Fin (ℓ + 1), ∏ x, z ^ (ℓ - (k x).val) =
      ∏ _x : X, ∑ j : Fin (ℓ + 1), z ^ (ℓ - j.val) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∑ j : Fin (ℓ + 1), z ^ (ℓ - j.val) ≤ 1 + ℓ * z := by
    rw [Fin.sum_univ_castSucc, add_comm]
    have h4 : ∑ j : Fin ℓ, z ^ (ℓ - (Fin.castSucc j).val) ≤ ∑ _j : Fin ℓ, z := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : ℓ - (Fin.castSucc j).val ≠ 0 := by
        have := j.isLt
        simp only [Fin.val_castSucc]
        omega
      exact pow_le_of_le_one hz.le hz1 hj
    have h5 : z ^ (ℓ - (Fin.last ℓ).val) = 1 := by simp
    rw [h5]
    simpa using h4
  rw [h1, h2, Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h3 _

/-- At `z = 1` the partition polynomial is a sum of exponentials in the inverse temperature. -/
private lemma realPoly_one_sum (ℓ : ℕ) (c : X → X → ℝ≥0) :
    ∃ a : (X → Fin (ℓ + 1)) → ℝ, ∀ (t : ℝ) (c' : X → X → ℝ≥0),
      (∀ x y, (c' x y : ℝ) = t * c x y) → realPoly ℓ c' 1 = ∑ k, Real.exp (a k * t) := by
  obtain ⟨U, a, hU, hU', hA⟩ :=
    TraceExp.exists_diagonalization (A := spinExchange ℓ c) (spinExchange_transpose ℓ c)
  refine ⟨a, fun t c' hc => ?_⟩
  have h1 : spinExchange ℓ c' = t • spinExchange ℓ c := by
    unfold spinExchange
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · simp
    · rw [hc, smul_smul]
  have h2 : realPoly ℓ c' 1 = (NormedSpace.exp (spinExchange ℓ c')).trace := by
    simp [realPoly, Matrix.trace]
  have h3 : t • (U * Matrix.diagonal a * Uᵀ) = U * Matrix.diagonal (fun k => a k * t) * Uᵀ := by
    have h4 : Matrix.diagonal (fun k => a k * t) = t • Matrix.diagonal a := by
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_comm]
      · simp [h]
    rw [h4, Matrix.mul_smul, Matrix.smul_mul]
  rw [h2, h1, hA, h3, TraceExp.trace_exp_eq hU hU']

/-- The partition polynomial as a polynomial. -/
private def polyOf (ℓ : ℕ) (c : X → X → ℝ≥0) : Polynomial ℂ :=
  ∑ k : X → Fin (ℓ + 1),
    Polynomial.C ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * Polynomial.X ^ deviations ℓ k

private lemma polyOf_eval (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℂ) :
    (polyOf ℓ c).eval z = partitionPoly ℓ c z := by
  simp [polyOf, partitionPoly, Polynomial.eval_finsetSum]

private lemma polyOf_natDegree (ℓ : ℕ) (c : X → X → ℝ≥0) :
    (polyOf ℓ c).natDegree ≤ ℓ * Fintype.card X := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => Nat.sub_le ℓ _).trans ?_
  simp [mul_comm]

/-- The holomorphic logarithm of the partition polynomial, with the bound on its derivative that
follows from the absence of zeros in the unit disc. -/
private lemma poly_log_deriv [Nonempty X] (ℓ : ℕ) (c : X → X → ℝ≥0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ Fintype.card X * Real.log ((ℓ : ℝ) + 1)) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → g x = (Real.log (realPoly ℓ c x) : ℂ)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ Fintype.card X * (ℓ / (1 - ‖z‖)) := by
  obtain ⟨g, hg, hg0, hexp⟩ := Disc.exists_log (partitionPoly_differentiable ℓ c).differentiableOn
    (partitionPoly_zero ℓ c) fun z hz => partitionPoly_ne_zero ℓ c (mem_ball_zero_iff.mp hz)
  refine ⟨g, hg, hg0, fun z hz => ?_, fun x hx hx1 => ?_, fun z hz => ?_⟩
  · have h1 : Real.exp (g z).re ≤ ((ℓ : ℝ) + 1) ^ Fintype.card X := by
      rw [← Complex.norm_exp, hexp z hz]
      exact partitionPoly_norm_le ℓ c (mem_ball_zero_iff.mp hz).le
    rw [← Real.log_pow]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  · exact Disc.log_real hg hg0 hexp
      (fun t ht _ => ⟨realPoly_pos ℓ c ht, partitionPoly_ofReal ℓ c t⟩) hx hx1
  · have hcard : 0 < Fintype.card X := Fintype.card_pos
    have hcard' : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
    have hz' := mem_ball_zero_iff.mp hz
    have hP0 : polyOf ℓ c ≠ 0 := by
      intro h
      have h1 := polyOf_eval ℓ c 0
      rw [h, partitionPoly_zero] at h1
      simp at h1
    obtain ⟨hne, hbd⟩ := t06_part1_poly_logderiv ℓ (Fintype.card X) (polyOf ℓ c) z hcard hP0
      (polyOf_natDegree ℓ c) (fun w hw => by
        by_contra! h
        exact partitionPoly_ne_zero ℓ c h ((polyOf_eval ℓ c w).symm.trans hw)) hz'
    have h1 : HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
      ((hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have h2 : HasDerivAt (fun w => Complex.exp (g w)) ((polyOf ℓ c).derivative.eval z) z := by
      refine ((polyOf ℓ c).hasDerivAt z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [hexp w hw, polyOf_eval]
    have h3 : (polyOf ℓ c).derivative.eval z / ((Fintype.card X : ℂ) * (polyOf ℓ c).eval z) =
        (Fintype.card X : ℂ)⁻¹ * deriv g z := by
      rw [← h1.unique h2, hexp z hz, ← polyOf_eval]
      field_simp
    rw [h3, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hcard)]
      at hbd
    exact hbd

end Poly

/-! ### The limit per site -/

section SiteLog
open HeisenbergDyson.LeeYang HeisenbergDyson.Ground

private lemma siteLog_nonneg (β : ℝ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ siteLog C β z :=
  ge_of_tendsto' (siteLog_tendsto C β hz hz1) fun _ =>
    div_nonneg (logPoly_nonneg _ _ hz.le _) (Nat.cast_nonneg _)

private lemma siteLog_le (β : ℝ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    siteLog C β z ≤ C.S_twice * z := by
  refine le_of_tendsto' (siteLog_tendsto C β hz hz1) fun N => ?_
  have hcard : (0 : ℝ) < (cube d N).card := by exact_mod_cast card_cube_pos d N
  rw [div_le_iff₀ hcard]
  have h1 := Real.log_le_log (realPoly_pos C.S_twice (fun x y : cube d N => pairWeight C β x y) hz.le)
    (realPoly_le_linear C.S_twice (fun x y : cube d N => pairWeight C β x y) hz hz1)
  rw [Real.log_pow, Fintype.card_coe] at h1
  have h2 : Real.log (1 + C.S_twice * z) ≤ C.S_twice * z := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (C.S_twice : ℝ) * z by positivity)
    linarith
  calc logPoly C.S_twice (pairWeight C β) z (cube d N)
      ≤ (cube d N).card * Real.log (1 + C.S_twice * z) := h1
    _ ≤ (cube d N).card * (C.S_twice * z) := mul_le_mul_of_nonneg_left h2 hcard.le
    _ = _ := mul_comm _ _

private lemma fugacity_zero (β : ℝ) : fugacity β 0 = 1 := by simp [fugacity]

private lemma logPoly_one_convex (N : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      fun β => logPoly C.S_twice (pairWeight C β) 1 (cube d N) / (cube d N).card := by
  obtain ⟨a, ha⟩ := realPoly_one_sum C.S_twice (fun x y : cube d N => pairWeight C 1 x y)
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (LogSum.logSum (fun _ => 1) a) :=
    (LogSum.logSum_convex (fun _ => one_pos) a).subset (Set.subset_univ _) (convex_Ioi 0)
  refine (h1.smul (inv_nonneg.mpr (Nat.cast_nonneg (cube d N).card))).congr fun β hβ => ?_
  have h2 := ha β (fun x y : cube d N => pairWeight C β x y) fun x y => by
    rw [pairWeight_coe C hβ, pairWeight_coe C one_pos]
    ring
  simp only [smul_eq_mul, LogSum.logSum, one_mul, logPoly, h2]
  rw [div_eq_inv_mul]
  congr!

/-- `β p(β, 0)` is convex in the inverse temperature. -/
lemma pressure_convex_beta :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun β => β * pressure C β 0 := by
  have hlim : ∀ β ∈ Set.Ioi (0 : ℝ), Tendsto (fun N : ℕ => -β * C.e₀ +
      logPoly C.S_twice (pairWeight C β) 1 (cube d N) / (cube d N).card) atTop
        (𝓝 (β * pressure C β 0)) := by
    intro β hβ
    have hβ' : β ≠ 0 := ne_of_gt hβ
    have h1 : β * pressure C β 0 = -β * C.e₀ + siteLog C β 1 := by
      rw [pressure_eq C hβ le_rfl, fugacity_zero]
      field_simp
      ring
    rw [h1]
    exact (siteLog_tendsto C β one_pos le_rfl).const_add _
  have hlin : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun β : ℝ => -β * C.e₀ :=
    ⟨convex_Ioi 0, fun x _ y _ s t _ _ _ => by
      simp only [smul_eq_mul]
      apply le_of_eq
      ring⟩
  refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
  refine le_of_tendsto_of_tendsto' (hlim _ ((convex_Ioi (0 : ℝ)) hx hy hs ht hst))
    (((hlim x hx).const_smul s).add ((hlim y hy).const_smul t)) fun N => ?_
  exact (hlin.add (logPoly_one_convex C N)).2 hx hy hs ht hst

private lemma cube_nonempty (d N : ℕ) : Nonempty (cube d N) :=
  Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (card_cube_pos d N))

/-- The holomorphic limit, with the bound `ℓ / (1 - |z|)` on its derivative. -/
private lemma siteLog_limit (β : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖deriv G z‖ ≤ C.S_twice / (1 - ‖z‖) := by
  have hne (N : ℕ) := cube_nonempty d N
  choose g hg hg0 hre hreal hder using fun N : ℕ =>
    poly_log_deriv C.S_twice (fun x y : cube d N => pairWeight C β x y)
  have hcard (N : ℕ) : (0 : ℝ) < (cube d N).card := by exact_mod_cast card_cube_pos d N
  let f : ℕ → ℂ → ℂ := fun N z => (((cube d N).card : ℝ)⁻¹ : ℂ) * g N z
  have hf (N : ℕ) : DifferentiableOn ℂ (f N) (ball 0 1) := (hg N).const_mul _
  have hf0 (N : ℕ) : f N 0 = 0 := by simp [f, hg0]
  have hfre (N : ℕ) : ∀ z ∈ ball (0 : ℂ) 1, (f N z).re ≤ Real.log ((C.S_twice : ℝ) + 1) := by
    intro z hz
    have h1 := hre N z hz
    rw [Fintype.card_coe] at h1
    have h2 : (f N z).re = ((cube d N).card : ℝ)⁻¹ * (g N z).re := by
      simp only [f, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [h2, inv_mul_le_iff₀ (hcard N)]
    exact h1
  have hfder (N : ℕ) : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f N) z‖ ≤ C.S_twice / (1 - ‖z‖) := by
    intro z hz
    have h1 := hder N z hz
    rw [Fintype.card_coe] at h1
    have h2 : deriv (f N) z = (((cube d N).card : ℝ)⁻¹ : ℂ) * deriv (g N) z :=
      deriv_const_mul _ ((hg N z hz).differentiableAt (isOpen_ball.mem_nhds hz))
    rw [h2, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (hcard N).le), inv_mul_le_iff₀ (hcard N)]
    exact h1
  have hflim : ∀ x : ℝ, 0 < x → x < 1 →
      Tendsto (fun N => f N x) atTop (𝓝 (siteLog C β x : ℂ)) := by
    intro x hx hx1
    refine ((Complex.continuous_ofReal.tendsto _).comp
      (siteLog_tendsto C β hx hx1.le)).congr fun N => ?_
    simp only [Function.comp_apply, f, hreal N x hx.le hx1]
    rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rfl
  have hM : 0 < Real.log ((C.S_twice : ℝ) + 1) := by
    apply Real.log_pos
    have : (0 : ℝ) < C.S_twice := by exact_mod_cast C.hS_pos
    linarith
  obtain ⟨G, hG, hlim⟩ := Disc.holomorphic_limit hM hf hf0 hfre
    fun x hx hx1 => ⟨_, hflim x hx hx1⟩
  refine ⟨G, hG, fun x hx hx1 => ?_, fun z hz => ?_⟩
  · refine tendsto_nhds_unique (hlim x ?_) (hflim x hx hx1)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact hx1
  · have hz' := mem_ball_zero_iff.mp hz
    have hstep : ∀ R : ℝ, ‖z‖ < R → R < 1 → ‖deriv G z‖ ≤ C.S_twice / (1 - R) := by
      intro R hzR hR1
      have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
      have hzR' : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hzR
      refine norm_deriv_le_of_lip' (div_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
      filter_upwards [isOpen_ball.mem_nhds hzR'] with w hw
      refine le_of_tendsto' ((hlim w (hsub hw)).sub (hlim z hz)).norm fun N => ?_
      refine (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => (hf N v (hsub hv)).differentiableAt (isOpen_ball.mem_nhds (hsub hv)))
        (fun v hv => (hfder N v (hsub hv)).trans ?_) hzR' hw
      have hv' := mem_ball_zero_iff.mp hv
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
    have hcont : Tendsto (fun R : ℝ => (C.S_twice : ℝ) / (1 - R)) (𝓝[>] ‖z‖)
        (𝓝 (C.S_twice / (1 - ‖z‖))) := by
      have h1 : ContinuousAt (fun R : ℝ => (C.S_twice : ℝ) / (1 - R)) ‖z‖ :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using by linarith)
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsGT hz'] with R hR using hstep R hR.1 hR.2

end SiteLog

/-! ### The ideal gas as a function of the fugacity -/

private lemma ofReal_mem_ball {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx]
  exact hx1

private lemma idealMagnonDensity_eq {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    C.idealMagnonDensity β h = fugacity β h * magnonRate C β (fugacity β h) := by
  have h1 := ((t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β h hβ hh).2.1
  rw [← h1.tsum_eq, magnonRate, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [pow_succ', mul_assoc]
  rfl

private lemma idealMagnonDensity_continuous {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (C.idealMagnonDensity β) (Set.Ici 0) := by
  have h0 := ((t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β 0 hβ le_rfl).2.1
  have h1 : ContinuousOn (fun h : ℝ => ∑' n : ℕ, Real.exp (-β * h) ^ (n + 1) *
      C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) (Set.Ici 0) := by
    refine continuousOn_tsum (fun n => Continuous.continuousOn (by fun_prop)) h0.summable
      fun n h hh => ?_
    have hp := (heatKernelOrigin_bounds C (t := ((n + 1 : ℕ) : ℝ) * β) (by positivity)).1
    have hz1 : Real.exp (-β * h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hh])
    rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ hp
    simpa using pow_le_one₀ (n := n + 1) (Real.exp_pos _).le hz1
  refine h1.congr fun h hh => ?_
  exact ((t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β h hβ hh).2.1.tsum_eq.symm

private lemma magnonRate_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (magnonRate C β) (Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun u : ℝ => (C.shiftedSpinWaveSeries β (u : ℂ)).re) (Set.Ioo 0 1) :=
    Complex.continuous_re.comp_continuousOn
      ((shiftedSpinWaveSeries_differentiableOn C hβ).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun u hu => ofReal_mem_ball hu.1.le hu.2)
  refine h1.congr fun u hu => ?_
  simp only [shiftedSpinWaveSeries_ofReal_eq C hβ hu.1.le hu.2, Complex.ofReal_re]
  rfl

/-! ### The derivatives of the pressure -/

section Derivative
variable {C} {β : ℝ} {G : ℂ → ℂ}

private lemma siteLog_hasDerivAt (hG : DifferentiableOn ℂ G (ball 0 1))
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) {x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) : HasDerivAt (siteLog C β) (deriv G x).re x := by
  have hmem := ofReal_mem_ball hx.le hx1
  have h1 : HasDerivAt (fun t : ℝ => (G t).re) (deriv G x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hG _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.comp_ofReal
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx hx1] with t ht
  rw [hreal t ht.1 ht.2, Complex.ofReal_re]

private lemma deriv_im_eq_zero (hG : DifferentiableOn ℂ G (ball 0 1))
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) {x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) : (deriv G x).im = 0 := by
  have hmem := ofReal_mem_ball hx.le hx1
  have h1 : HasDerivAt (fun t : ℝ => (G t).im) (deriv G x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      ((hG _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.comp_ofReal
  refine h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hx hx1] with t ht
  rw [hreal t ht.1 ht.2, Complex.ofReal_im]

private lemma fugacity_pos (β h : ℝ) : 0 < fugacity β h := Real.exp_pos _

private lemma fugacity_lt_one (hβ : 0 < β) {h : ℝ} (hh : 0 < h) : fugacity β h < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith)

private lemma pressure_hasDerivAt (hβ : 0 < β) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (pressure C β) (C.spin - fugacity β h * (deriv G (fugacity β h)).re) h := by
  have hexp : HasDerivAt (fugacity β) (fugacity β h * -β) h := by
    have h1 : HasDerivAt (fun u : ℝ => -β * u) (-β) h := by
      simpa using (hasDerivAt_id h).const_mul (-β)
    exact h1.exp
  have h2 := (siteLog_hasDerivAt hG hreal (fugacity_pos β h) (fugacity_lt_one hβ hh)).comp h hexp
  have h3 : HasDerivAt (fun u : ℝ => -C.e₀ + C.spin * u) C.spin h := by
    simpa using ((hasDerivAt_id h).const_mul C.spin).const_add (-C.e₀)
  have h4 := h3.add (h2.const_mul β⁻¹)
  have h5 : C.spin + β⁻¹ * ((deriv G (fugacity β h)).re * (fugacity β h * -β)) =
      C.spin - fugacity β h * (deriv G (fugacity β h)).re := by
    field_simp
    ring
  rw [h5] at h4
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hh] with u hu
  exact pressure_eq C hβ (le_of_lt hu)

/-- The comparison of the increments bounds the derivatives. -/
private lemma deriv_comparison (hβ : 0 < β) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → G x = (siteLog C β x : ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hcmp : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 →
      |siteLog C β y - siteLog C β x - ∫ u in x..y, magnonRate C β u| ≤ K * (y - x))
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : |(deriv G x).re - magnonRate C β x| ≤ K := by
  have hmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx, hx1⟩
  have hcont := magnonRate_continuousOn C hβ
  have h1 : HasDerivAt (fun t => ∫ u in x..t, magnonRate C β u) (magnonRate C β x) x :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hmem)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hmem))
  have h2 := (siteLog_hasDerivAt hG hreal hx hx1).sub h1
  rw [← h2.deriv, ← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' hK ?_
  filter_upwards [Ioo_mem_nhds hx hx1] with t ht
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs]
  rcases le_total x t with h | h
  · have h3 := hcmp x t hx h ht.2.le
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    convert h3 using 2
    ring
  · have h3 := hcmp t x ht.1 h hx1.le
    rw [abs_sub_comm t x, abs_of_nonneg (sub_nonneg.mpr h), ← abs_neg]
    convert h3 using 2
    rw [intervalIntegral.integral_symm t x]
    ring

end Derivative

/-! ### The magnetization at and near zero field -/

private lemma magnetization_pos_eq (β : ℝ) {h : ℝ} (hh : 0 < h) :
    magnetization C β h = deriv (pressure C β) h := by
  rw [magnetization, if_neg hh.ne']

/-- The derivative of the pressure is continuous from the right at zero field, by convexity. -/
private lemma magnetization_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (magnetization C β) (Set.Ici 0) := by
  have hana := (analyticity C β hβ).1
  obtain ⟨-, -, hconv, -, hright⟩ := pressureBasics C β hβ
  intro h hh
  rcases (Set.mem_Ici.mp hh).eq_or_lt with rfl | hpos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    have hm0 : magnetization C β 0 = derivWithin (pressure C β) (Set.Ici 0) 0 := by
      rw [magnetization, if_pos rfl]
    have hd : HasDerivWithinAt (pressure C β) (magnetization C β 0) (Set.Ioi 0) 0 := by
      rw [hm0]
      exact hasDerivWithinAt_Ioi_iff_Ici.mpr hright.hasDerivWithinAt
    have hs : Tendsto (slope (pressure C β) 0) (𝓝[>] 0) (𝓝 (magnetization C β 0)) :=
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hd
    have htwo : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun u : ℝ => 2 * u) (𝓝 0) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_pos two_pos (Set.mem_Ioi.mp hu)
    have hup : Tendsto (fun u => 2 * slope (pressure C β) 0 (2 * u) - slope (pressure C β) 0 u)
        (𝓝[>] 0) (𝓝 (magnetization C β 0)) := by
      have h1 := ((hs.comp htwo).const_mul 2).sub hs
      have h2 : 2 * magnetization C β 0 - magnetization C β 0 = magnetization C β 0 := by ring
      rw [h2] at h1
      exact h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [magnetization_pos_eq C β hu]
      exact hconv.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) hu (hana u hu).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : (0 : ℝ) < u := hu
      rw [magnetization_pos_eq C β hu]
      refine (hconv.deriv_le_slope (Set.mem_univ _) (Set.mem_univ (2 * u)) (by linarith)
        (hana u hu).differentiableAt).trans (le_of_eq ?_)
      simp only [slope_def_field]
      field_simp
      ring
  · have h1 : ContinuousAt (deriv (pressure C β)) h := (hana h hpos).deriv.continuousAt
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds hpos] with u hu
    exact (magnetization_pos_eq C β hu).symm

/-- The magnetization against the ideal magnon density, linearly in the fugacity. -/
lemma magnetization_comparison {β : ℝ} (hβ : 0 < β) {K : ℝ} (hK : 0 ≤ K)
    (hcmp : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 →
      |siteLog C β y - siteLog C β x - ∫ u in x..y, magnonRate C β u| ≤ K * (y - x))
    {h : ℝ} (hh : 0 ≤ h) :
    |C.spin - magnetization C β h - C.idealMagnonDensity β h| ≤ K * fugacity β h := by
  obtain ⟨G, hG, hreal, -⟩ := siteLog_limit C β
  have hpos : ∀ u : ℝ, 0 < u →
      |C.spin - magnetization C β u - C.idealMagnonDensity β u| ≤ K * fugacity β u := by
    intro u hu
    have hz := fugacity_pos β u
    rw [magnetization_pos_eq C β hu, (pressure_hasDerivAt hβ hG hreal hu).deriv,
      idealMagnonDensity_eq C hβ hu.le, sub_sub_cancel, ← mul_sub, abs_mul, abs_of_pos hz,
      mul_comm K]
    exact mul_le_mul_of_nonneg_left
      (deriv_comparison hβ hG hreal hK hcmp hz (fugacity_lt_one hβ hu)) hz.le
  rcases hh.eq_or_lt with rfl | hh'
  · have h1 : ContinuousWithinAt
        (fun u => |C.spin - magnetization C β u - C.idealMagnonDensity β u|) (Set.Ioi 0) 0 :=
      (((continuousOn_const.sub (magnetization_continuousOn C hβ)).sub
        (idealMagnonDensity_continuous C hβ)).abs 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
    have h2 : ContinuousWithinAt (fun u => K * fugacity β u) (Set.Ioi 0) 0 := by
      unfold fugacity
      exact Continuous.continuousWithinAt (by fun_prop)
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using hpos u hu
  · exact hpos h hh'

/-! ### The model of the package for the pressure of the ferromagnet -/

/-- The pressure satisfies all the hypotheses of the thermodynamic part of the package. -/
theorem exists_model (hcmp : Comparison C) (hone : OneMagnonCoefficient C) :
    ∃ M : ThermodynamicLeeYangModel d C, M.pressure = pressure C := by
  obtain ⟨β₁, K, hβ₁, hK, hcmp⟩ := hcmp
  choose G hG hreal hbound using siteLog_limit C
  have hb {β : ℝ} (hβ : max β₁ 2 ≤ β) : 0 < β :=
    two_pos.trans_le ((le_max_right _ _).trans hβ)
  refine ⟨{ β₀ := max β₁ 2
            hβ₀_pos := le_max_right _ _
            pressure := pressure C
            hp_even := fun β _ h => pressure_neg C β h
            hp_convex_h := fun β hβ => (pressureBasics C β (hb hβ)).2.2.1
            hp_convex_beta := pressure_convex_beta C
            hp_high_field := ?_
            pPlus := fun _ β h => if max β₁ 2 ≤ β then pressure C β h else C.spin * h
            dPlusAvg := fun _ β h => if max β₁ 2 ≤ β then C.spin - magnetization C β h else 0
            hpPlus_cont := ?_
            hpPlus_deriv := ?_
            hdPlus_cont := ?_
            hpPlus_tendsto := ?_
            hdeep_comp := ?_
            gHol := fun β => deriv (G β)
            hgHol_diff := fun β _ => (hG β).deriv isOpen_ball
            hgHol_bound := fun β _ => hbound β
            hgHol_zero := fun β hβ => hone β hβ (G β) (hG β) (hreal β)
            hgHol_real := ?_
            hgHol_pressure := fun β hβ h hh => pressure_hasDerivAt hβ (hG β) (hreal β) hh }, rfl⟩
  · intro β hβ h hh
    have hβ' := hb hβ
    have hz := fugacity_pos β h
    have hz1 : fugacity β h ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : pressure C β h - C.spin * h + C.e₀ = β⁻¹ * siteLog C β (fugacity β h) := by
      rw [pressure_eq C hβ' hh]
      ring
    rw [h1]
    refine ⟨mul_nonneg (inv_nonneg.mpr hβ'.le) (siteLog_nonneg C β hz hz1), ?_⟩
    refine (mul_le_mul_of_nonneg_left (siteLog_le C β hz hz1)
      (inv_nonneg.mpr hβ'.le)).trans (le_of_eq ?_)
    rw [FiniteRangeCoupling.spin, fugacity]
    ring
  · intro _ β hβ
    split_ifs
    · have h1 : Continuous (pressure C β) := by
        have h2 := (pressureBasics C β hβ).2.2.1.continuousOn_interior
        rwa [interior_univ, continuousOn_univ] at h2
      exact h1.continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
  · intro _ β h hβ hh
    split_ifs
    · rw [sub_sub_cancel, magnetization_pos_eq C β hh]
      exact ((analyticity C β hβ).1 h hh).differentiableAt.hasDerivAt
    · simpa using (hasDerivAt_id h).const_mul C.spin
  · intro _ β hβ
    split_ifs
    · exact continuousOn_const.sub (magnetization_continuousOn C hβ)
    · exact continuousOn_const
  · intro β hβ h _
    simp only [if_pos hβ]
    exact tendsto_const_nhds
  · refine ⟨K, 1, hK, one_pos, fun β hβ => ⟨0, le_rfl, fun N _ h hh => ?_⟩⟩
    have hβ' := hb hβ
    have h1 := magnetization_comparison C hβ'
      (K := K * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) (by positivity)
      (hcmp β ((le_max_left _ _).trans hβ)) hh
    simp only [if_pos hβ, zero_div, mul_zero, add_zero]
    refine h1.trans (le_of_eq ?_)
    rw [fugacity]
    ring
  · intro β hβ z hz hz1
    rcases hz.eq_or_lt with rfl | hz'
    · have h1 := hone β hβ (G β) (hG β) (hreal β)
      rw [Complex.ofReal_zero, h1, Complex.ofReal_im]
    · exact deriv_im_eq_zero (hG β) (hreal β) hz' hz1

private lemma model_magnetization {M : ThermodynamicLeeYangModel d C} (hM : M.pressure = pressure C)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) : M.magnetization β h = magnetization C β h := by
  rcases hh.eq_or_lt with rfl | hh'
  · rw [ThermodynamicLeeYangModel.magnetization, if_pos rfl, magnetization, if_pos rfl, hM]
  · rw [ThermodynamicLeeYangModel.magnetization, if_neg hh'.ne', magnetization_pos_eq C β hh', ← hM,
      (M.hgHol_pressure β hβ h hh').deriv]

lemma model_freeEnergy {M : ThermodynamicLeeYangModel d C} (hM : M.pressure = pressure C)
    (β h : ℝ) : M.freeEnergy β h = freeEnergy C β h := by
  rw [ThermodynamicLeeYangModel.freeEnergy, freeEnergy, hM]

/-! ### The theorems -/

theorem idealIntegralsConverge : IdealIntegralsConverge C := by
  intro β h hβ hh
  have h1 := (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β h hβ hh
  exact ⟨h1.1, h1.2.2.1⟩

theorem freeEnergyExpansion (hcmp : Comparison C) (hone : OneMagnonCoefficient C) :
    FreeEnergyExpansion C := by
  obtain ⟨M, hM⟩ := exists_model C hcmp hone
  obtain ⟨β₁, hβ₁, hexp, -⟩ := (t07_main_free_energy_bloch_dyson_and_susceptibility.1 d C M).2
  refine ⟨β₁, by linarith [M.hβ₀_pos], fun σ' hσ hσ' => ?_⟩
  obtain ⟨K, _, -, -, hK⟩ := hexp σ' hσ hσ'
  have h2 : ((d : ℝ) + 2) / 2 + 1 = ((d : ℝ) + 4) / 2 := by ring
  refine ⟨K, fun β h hβ hh => ?_, fun β h hβ hh => ?_, fun β hβ => ?_⟩
  · have h1 := (hK β hβ h hh).1
    rw [model_freeEnergy C hM] at h1
    exact h1
  · have h1 := (hK β hβ h hh).2.1
    rw [model_freeEnergy C hM] at h1
    rw [twoTerm, h2, ← neg_div, ← neg_div]
    exact h1
  · have h1 := (hK β hβ 0 le_rfl).2.1
    rw [model_freeEnergy C hM] at h1
    simpa only [mul_zero, Real.exp_zero, sub_zero, mul_one, polylog_one_eq_zetaReal] using h1

theorem internalEnergy (hcmp : Comparison C) (hone : OneMagnonCoefficient C) :
    InternalEnergy C := by
  obtain ⟨M, hM⟩ := exists_model C hcmp hone
  obtain ⟨β₁, hβ₁, -, ⟨K, -, hK⟩, -⟩ :=
    (t07_main_free_energy_bloch_dyson_and_susceptibility.1 d C M).2
  have hpos : 0 < β₁ := by linarith [M.hβ₀_pos]
  refine ⟨β₁, K, hpos, fun β hβ => ?_⟩
  have hint : β ∈ interior (Set.Ioi (0 : ℝ)) := by
    rw [interior_Ioi]
    exact hpos.trans_le hβ
  have hneg : (fun b => b * freeEnergy C b 0) = fun b => -(b * pressure C b 0) := by
    funext b
    rw [freeEnergy, mul_neg]
  have hconv := pressure_convex_beta C
  have hr : DifferentiableWithinAt ℝ (fun b => b * pressure C b 0) (Set.Ici β) β :=
    (hasDerivWithinAt_Ioi_iff_Ici.mp
      (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hint)).differentiableWithinAt
  have hl : DifferentiableWithinAt ℝ (fun b => b * pressure C b 0) (Set.Iic β) β :=
    (hasDerivWithinAt_Iio_iff_Iic.mp
      (hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hint)).differentiableWithinAt
  have h1 := hK β hβ
  simp only [hM] at h1
  refine ⟨_, _, by rw [hneg]; exact hr.hasDerivWithinAt.neg,
    by rw [hneg]; exact hl.hasDerivWithinAt.neg, ?_⟩
  rintro u (rfl | rfl)
  · exact h1.1
  · exact h1.2

theorem magnetizationExpansion (hcmp : Comparison C) (hone : OneMagnonCoefficient C) :
    MagnetizationExpansion C := by
  obtain ⟨M, hM⟩ := exists_model C hcmp hone
  obtain ⟨β₁, hβ₁, hexp, -⟩ := (t07_main_free_energy_bloch_dyson_and_susceptibility.1 d C M).2
  have hpos : 0 < β₁ := by linarith [M.hβ₀_pos]
  refine ⟨β₁, hpos, fun σ' hσ hσ' => ?_⟩
  obtain ⟨_, K, -, -, hK⟩ := hexp σ' hσ hσ'
  have h2 : (d : ℝ) / 2 + 1 = ((d : ℝ) + 2) / 2 := by ring
  refine ⟨K, fun β h hβ hh => ?_, fun β h hβ hh => ?_, fun β hβ => ?_⟩
  · have h1 := (hK β hβ h hh).2.2.1
    rw [model_magnetization C hM (hpos.trans_le hβ) hh] at h1
    exact h1
  · have h1 := (hK β hβ h hh).2.2.2
    rw [model_magnetization C hM (hpos.trans_le hβ) hh] at h1
    rw [twoTerm, h2, ← neg_div, ← neg_div]
    exact h1
  · have h1 := (hK β hβ 0 le_rfl).2.2.2
    rw [model_magnetization C hM (hpos.trans_le hβ) le_rfl] at h1
    simpa only [mul_zero, Real.exp_zero, mul_one, polylog_one_eq_zetaReal] using h1

theorem susceptibilityExpansion (hcmp : Comparison C) (hone : OneMagnonCoefficient C) :
    SusceptibilityExpansion C := by
  obtain ⟨M, hM⟩ := exists_model C hcmp hone
  obtain ⟨β₁, hβ₁, -, -, ⟨K, -, hK⟩, hsmall⟩ :=
    (t07_main_free_energy_bloch_dyson_and_susceptibility.1 d C M).2
  have hχ (β h : ℝ) : M.susceptibility β h = susceptibility C β h := by
    rw [ThermodynamicLeeYangModel.susceptibility, susceptibility, hM]
  refine ⟨⟨β₁, K, by linarith [M.hβ₀_pos], fun β h hβ hh => ?_⟩, fun a ha ha' ε hε => ?_⟩
  · have h1 := hK β hβ h hh
    simp only [hχ] at h1
    exact h1
  · obtain ⟨β₂, -, h2⟩ := hsmall a ha ha' ε hε
    refine ⟨β₂, fun β h hβ hh hz => ?_⟩
    have h1 := h2 β hβ h hh hz
    simp only [hχ] at h1
    rw [← mul_assoc]
    exact h1

end HeisenbergDyson.Main
