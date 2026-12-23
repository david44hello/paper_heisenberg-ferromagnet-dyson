-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SphericalModelTilt
public import HeisenbergDyson.TorusLimit
public import HeisenbergDyson.MainStatements

@[expose] public section

/-!
# The total spin on the torus

The Gibbs state of the torus is invariant under rotations, and a field along the third axis is an
exponential tilt. The pressure of the torus bounds the growth of the partition ratio, so the total spin
per volume concentrates at the magnetization `m` if the mean square of the total spin does not lie
below `m²`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson.Spherical

/-! ### The field as a tilt -/

section General
variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- The operator is Hermitian and commutes with the total spin. -/
def SpinSymmetric (H : Observable X ℓ) : Prop :=
  H.IsHermitian ∧ ∀ a, Commute H (totalSpin ℓ a)

/-- The powers of a component of the total spin per volume. -/
def momentOp (X : Type) [Fintype X] (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    Observable X ℓ := meanSpin ℓ u ^ k

/-- The Gibbs matrix without field. -/
def gibbsMatrix (H : Observable X ℓ) (β : ℝ) : Observable X ℓ := NormedSpace.exp (-(β : ℂ) • H)

lemma gibbsMatrix_invariant [Nonempty X] {H : Observable X ℓ} (hH : SpinSymmetric H) (β : ℝ) :
    SpinInvariant (gibbsMatrix H β) :=
  gibbs_invariant hH.1 hH.2 β

/-- The density in a complex field. -/
lemma density_eq {H : Observable X ℓ} (hc : Commute H (totalSpin ℓ 2)) (β : ℝ) (h : ℂ) :
    NormedSpace.exp (-(β : ℂ) • (H - h • totalSpin ℓ 2)) =
      (Matrix.diagonal fun k : X → Fin (ℓ + 1) => Complex.exp (β * h * mag k)) *
        gibbsMatrix H β := by
  have h1 : -(β : ℂ) • (H - h • totalSpin ℓ 2) =
      ((β * h : ℂ) • totalSpin ℓ 2) + -(β : ℂ) • H := by
    module
  have h2 : (NormedSpace.exp ((β * h : ℂ) • totalSpin ℓ 2) : Observable X ℓ) =
        Matrix.diagonal fun k => Complex.exp (β * h * mag k) := by
    rw [totalSpin_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  rw [h1, Matrix.exp_add_of_commute _ _ ((hc.symm.smul_left _).smul_right _), h2]
  rfl

lemma density_real [Nonempty X] {H : Observable X ℓ} (hc : Commute H (totalSpin ℓ 2)) (β h : ℝ) :
    NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2)) =
      tilted (gibbsMatrix H β) (β * vol X * h) := by
  rw [density_eq hc, tilted, levelFn_eq]
  congr 2
  funext k
  have hV := (vol_pos (X := X)).ne'
  rw [Complex.ofReal_exp]
  congr 1
  have h1 : β * vol X * h / vol X = β * h := by field_simp
  rw [h1]
  push_cast
  ring

/-- The Gibbs expectation in a field is the mean in a tilted state. -/
lemma gibbsExpectation_eq [Nonempty X] {H : Observable X ℓ} (hH : SpinSymmetric H) (β h : ℝ)
    (O : Observable X ℓ) :
    gibbsExpectation H β h O = spinMean (tilted (gibbsMatrix H β) (β * vol X * h)) O := by
  rw [← density_real (hH.2 2)]
  rfl

/-- The partition ratio in a scaled complex field. -/
lemma partitionFunction_ratio [Nonempty X] {H : Observable X ℓ} (hH : SpinSymmetric H) {β : ℝ}
    (hβ : 0 < β) {W : ℕ → ℝ} (hW : LevelLaw (gibbsMatrix H β) W) (t : ℂ) :
    partitionFunction H β (t / (β * vol X)) / partitionFunction H β 0 =
      phi (top X ℓ) W (vol X) t := by
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hz : partitionFunction H β 0 = (gibbsMatrix H β).trace := by
    rw [partitionFunction, zero_smul, sub_zero]
    rfl
  rw [← partition_ratio (gibbsMatrix_invariant hH β) hW t, hz, partitionFunction,
    density_eq (hH.2 2)]
  congr 4
  funext k
  congr 2
  field_simp

lemma tilted_zero (G : Observable X ℓ) : tilted G 0 = G := by
  simp only [tilted, zero_div, zero_mul, Real.exp_zero, levelFn_one, Matrix.one_mul]

end General

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The sites of the `n`-th even torus. -/
abbrev Site (d n : ℕ) : Type := TorusSite d (evenSide n)

/-- The Gibbs matrix of the torus without field. -/
def torusGibbs (β : ℝ) (n : ℕ) : Observable (Site d n) C.S_twice :=
  gibbsMatrix (torusHamiltonian C (evenSide n)) β

lemma torus_symmetric (n : ℕ) :
    SpinSymmetric (torusHamiltonian C (evenSide n) : Observable (Site d n) C.S_twice) := by
  obtain ⟨h1, h2⟩ := torus_invariant C (evenSide n)
  refine ⟨h1, fun a => ?_⟩
  convert h2 a

lemma torusGibbs_invariant (β : ℝ) (n : ℕ) : SpinInvariant (torusGibbs C β n) :=
  gibbsMatrix_invariant (torus_symmetric C n) β

/-- The powers on the torus, whatever decision procedure for the equality of sites is used. -/
lemma momentOp_eq (n : ℕ) (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    (meanSpin C.S_twice u ^ k : Observable (TorusSite d (evenSide n)) C.S_twice) =
      momentOp (Site d n) C.S_twice u k := by
  unfold momentOp
  congr!

lemma torus_vol (d n : ℕ) : vol (Site d n) = evenVolume d n := by
  rw [vol, Fintype.card_fun, ZMod.card, Fintype.card_fin, evenVolume]
  push_cast
  rfl

lemma evenVolume_pos (d n : ℕ) : 0 < evenVolume d n := by
  rw [← torus_vol]
  exact vol_pos

lemma evenVolume_top (C : FiniteRangeCoupling d) : Tendsto (evenVolume d) atTop atTop := by
  have hd : d ≠ 0 := by have := C.hd; omega
  have h1 : Tendsto (fun n : ℕ => ((evenSide n : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => ?_) tendsto_id)
    simp only [evenSide, id]
    omega
  exact (tendsto_pow_atTop hd).comp h1

/-- Twice the largest total spin of the torus. -/
abbrev levels (n : ℕ) : ℕ := top (Site d n) C.S_twice

lemma levels_eq (n : ℕ) : (levels C n : ℝ) = 2 * C.spin * evenVolume d n := by
  rw [levels, top_eq, torus_vol, FiniteRangeCoupling.spin]

lemma spin_nonneg : 0 ≤ C.spin := by unfold FiniteRangeCoupling.spin; positivity

/-- The Gibbs expectation in a field is the mean in a tilted state. -/
theorem torusExpectation_eq (n : ℕ) (β h : ℝ) (O : Observable (Site d n) C.S_twice) :
    torusExpectation C n β h O =
      spinMean (tilted (torusGibbs C β n) (β * evenVolume d n * h)) O := by
  rw [← torus_vol]
  exact gibbsExpectation_eq (torus_symmetric C n) β h O

/-- **The scaled partition ratio.** -/
theorem torus_ratio {β : ℝ} (hβ : 0 < β) {n : ℕ} {W : ℕ → ℝ} (hW : LevelLaw (torusGibbs C β n) W)
    (t : ℂ) :
    torusPartition C n β (t / (β * evenVolume d n)) / torusPartition C n β 0 =
      phi (levels C n) W (evenVolume d n) t := by
  rw [← torus_vol]
  exact partitionFunction_ratio (torus_symmetric C n) hβ hW t

/-! ### The growth of the partition ratio -/

/-- The logarithm of the partition ratio per site tends to the difference of the pressures. -/
theorem growth {β : ℝ} (hβ : 0 < β) {W : ℕ → ℕ → ℝ} (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n))
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => (β * evenVolume d n)⁻¹ *
      Real.log (rphi (levels C n) (W n) (evenVolume d n) (β * h * evenVolume d n))) atTop
      (𝓝 (pressure C β h - pressure C β 0)) := by
  have hz1 : Main.fugacity β h ≤ 1 := by
    rw [Main.fugacity, Real.exp_le_one_iff]
    nlinarith [mul_pos hβ hh]
  have h1 := Main.torus_siteLog_tendsto C hβ (Real.exp_pos (-β * h)) hz1
  have h2 := Main.torus_siteLog_tendsto C hβ one_pos le_rfl
  have h3 := ((h1.sub h2).const_mul β⁻¹).const_add (C.spin * h)
  have hlim : C.spin * h + β⁻¹ * (Main.siteLog C β (Real.exp (-β * h)) - Main.siteLog C β 1) =
      pressure C β h - pressure C β 0 := by
    rw [Main.pressure_eq C hβ hh.le, Main.pressure_eq C hβ le_rfl]
    simp only [Main.fugacity, mul_zero, Real.exp_zero]
    ring
  rw [hlim] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop C.range] with n hn
  have hrange : C.range < evenSide n := by simp only [evenSide]; omega
  have hV := evenVolume_pos d n
  set V := evenVolume d n with hVdef
  set c := Main.torusWeight C β (evenSide n) with hc
  have hp0 : 0 < LeeYang.realPoly C.S_twice c 1 :=
    one_pos.trans_le (LeeYang.one_le_realPoly _ _ zero_le_one)
  have hp1 : 0 < LeeYang.realPoly C.S_twice c (Real.exp (-β * h)) :=
    one_pos.trans_le (LeeYang.one_le_realPoly _ _ (Real.exp_pos _).le)
  have h4 : rphi (levels C n) (W n) V (β * h * V) = Real.exp (β * h * (V * C.spin)) *
      LeeYang.realPoly C.S_twice c (Real.exp (-β * h)) / LeeYang.realPoly C.S_twice c 1 := by
    have h5 := torus_ratio C hβ (hW n) ((β * h * V : ℝ) : ℂ)
    have h6 : ((β * h * V : ℝ) : ℂ) / (β * V) = (h : ℂ) := by
      have hV' : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
      have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast
      field_simp
    rw [← hVdef, h6, Main.torusPartition_eq C hβ n hrange, Main.torusPartition_eq C hβ n hrange,
      phi_ofReal, ← hVdef, ← hc] at h5
    have h7 : Complex.exp (-(β : ℂ) * h) = ((Real.exp (-β * h) : ℝ) : ℂ) := by push_cast; rfl
    have h8 : Complex.exp (-(β : ℂ) * 0) = ((1 : ℝ) : ℂ) := by simp
    rw [h7, h8, LeeYang.partitionPoly_ofReal, LeeYang.partitionPoly_ofReal, mul_zero, zero_mul,
      add_zero, Complex.exp_add, mul_assoc, mul_div_mul_left _ _ (Complex.exp_ne_zero _)] at h5
    exact_mod_cast h5.symm
  have h9 : 0 < Real.exp (β * h * (V * C.spin)) := Real.exp_pos _
  rw [h4, Real.log_div (mul_pos h9 hp1).ne' hp0.ne', Real.log_mul h9.ne' hp1.ne', Real.log_exp]
  field_simp
  ring

/-- The slopes of the pressure at zero field tend to the magnetization. -/
lemma slope_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (slope (pressure C β) 0) (𝓝[>] 0) (𝓝 (magnetization C β 0)) := by
  have h1 := (Main.pressureBasics C β hβ).2.2.2.2.hasDerivWithinAt
  have h2 : magnetization C β 0 = derivWithin (pressure C β) (Set.Ici 0) 0 := if_pos rfl
  rw [← h2] at h1
  exact (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 h1.Ioi_of_Ici

lemma magnetization_le {β : ℝ} (hβ : 0 < β) : magnetization C β 0 ≤ C.spin := by
  refine le_of_tendsto (slope_tendsto C hβ) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (0 : ℝ) < h := hh
  have h1 := (Main.pressureBasics C β hβ).2.2.2.1 h 0
  rw [sub_zero, abs_of_pos hh'] at h1
  rw [slope_def_field, sub_zero, div_le_iff₀ hh']
  exact (le_abs_self _).trans h1

/-- For one small field the partition ratio grows at most with the rate `m + ε / 4`. -/
theorem growth_bound {β : ℝ} (hβ : 0 < β) {W : ℕ → ℕ → ℝ}
    (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, rphi (levels C n) (W n) (evenVolume d n) (κ * evenVolume d n) ≤
      Real.exp (κ * evenVolume d n * (magnetization C β 0 + ε / 4)) := by
  have h1 := (slope_tendsto C hβ).eventually_lt_const
    (show magnetization C β 0 < magnetization C β 0 + ε / 4 by linarith)
  obtain ⟨h, hlt, hh⟩ := (h1.and self_mem_nhdsWithin).exists
  have hh' : (0 : ℝ) < h := hh
  rw [slope_def_field, sub_zero, div_lt_iff₀ hh'] at hlt
  refine ⟨β * h, mul_pos hβ hh', ?_⟩
  filter_upwards [(growth C hβ hW hh').eventually_lt_const hlt] with n hn
  have hV := evenVolume_pos d n
  rw [← Real.log_le_iff_le_exp (rphi_pos (hW n).law _ _)]
  rw [inv_mul_lt_iff₀ (mul_pos hβ hV)] at hn
  refine hn.le.trans (le_of_eq ?_)
  ring

/-- **The exponential bound (9.34) on the torus.** -/
theorem torus_tail {β : ℝ} (hβ : 0 < β) {W : ℕ → ℕ → ℝ}
    (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ n, tiltUpper (levels C n) (W n) (evenVolume d n) 0
      (magnetization C β 0 + ε) ≤ A * Real.exp (-c * evenVolume d n) := by
  obtain ⟨κ, hκ, hP⟩ := growth_bound C hβ hW hε
  exact exists_tail (spin_nonneg C) (fun n => (hW n).law) (evenVolume_pos d) (levels_eq C) hκ hε hP

/-- **The total spin per volume concentrates at the magnetization.** -/
theorem torus_concentrates {β : ℝ} (hβ : 0 < β) (hm : 0 < magnetization C β 0)
    (horder : ∀ r : ℝ, r < magnetization C β 0 ^ 2 → ∀ᶠ n : ℕ in atTop,
      r ≤ torusExpectation C n β 0 (casimir _ C.S_twice) / evenVolume d n ^ 2)
    {W : ℕ → ℕ → ℝ} (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n)) :
    Concentrates C.spin (magnetization C β 0) (levels C) W (evenVolume d) where
  law n := (hW n).law
  V_pos := evenVolume_pos d
  V_top := evenVolume_top C
  size := levels_eq C
  m_pos := hm
  m_le := magnetization_le C hβ
  lower r hr := by
    obtain ⟨r', h1, h2⟩ := exists_between hr
    have h3 : Tendsto (fun n => C.spin / evenVolume d n) atTop (𝓝 0) :=
      (evenVolume_top C).const_div_atTop _
    filter_upwards [horder r' h2, h3.eventually_lt_const (show 0 < r' - r by linarith)] with n h4 h5
    have hV := evenVolume_pos d n
    rw [torusExpectation_eq, mul_zero, tilted_casimir (torusGibbs_invariant C β n) (hW n),
      torus_vol] at h4
    have h6 : (∑ i : Level (levels C n), tilt (levels C n) (W n) (evenVolume d n) 0 i *
        (evenVolume d n ^ 2 * (rad (evenVolume d n) i ^ 2 + rad (evenVolume d n) i / evenVolume d n))) /
          evenVolume d n ^ 2 ≤
        ∑ i : Level (levels C n), wt (W n) i * rad (evenVolume d n) i ^ 2 + C.spin / evenVolume d n := by
      have h7 : ∀ i : Level (levels C n), wt (W n) i * (rad (evenVolume d n) i / evenVolume d n) ≤
          wt (W n) i * (C.spin / evenVolume d n) := fun i => by
        have h8 := rad_le hV (levels_eq C n) i
        have h9 := wt_nonneg (hW n).law i
        gcongr
      have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h7 i
      rw [← Finset.sum_mul, wt_total (hW n).law, one_mul] at h8
      refine le_trans (le_of_eq ?_) (add_le_add_right h8 _)
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tilt_zero (hW n).law]
      field_simp
    linarith [h4.trans h6]
  upper ε hε := by
    obtain ⟨A, c, _, hc, hA⟩ := torus_tail C hβ hW hε
    refine squeeze_zero (fun n => tiltUpper_nonneg (hW n).law _ _ _) hA ?_
    have h1 : Tendsto (fun n => -c * evenVolume d n) atTop atBot :=
      (evenVolume_top C).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A

/-- The laws of the total spin on all even tori. -/
theorem exists_torus_laws (β : ℝ) :
    ∃ W : ℕ → ℕ → ℝ, ∀ n, LevelLaw (torusGibbs C β n) (W n) := by
  choose W hW using fun n => exists_levelLaw (torusGibbs_invariant C β n)
  exact ⟨W, hW⟩

end HeisenbergDyson.Spherical
