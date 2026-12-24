-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MainStatements
public import HeisenbergFerromagnet.Analyticity.MainThermodynamics

@[expose] public section

/-!
# Three and four dimensions, and the constants of Section 1.1

Dyson's correction for nearest neighbors in three dimensions, the divergence of the susceptibility
in dimensions three and four, and the facts on the constants that are stated with their definitions.
-/

noncomputable section
open scoped BigOperators Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson.Main

/-! ### Polylogarithms -/

/-- The polylogarithm converges for `0 ≤ z < 1`, and at `z = 1` for `s > 1`. -/
theorem polylog_summable {s z : ℝ} (hz : 0 ≤ z) (h : z < 1 ∨ z = 1 ∧ 1 < s) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ s) := by
  rcases h with h | ⟨rfl, hs⟩
  · -- `(n + 1) ^ (-s) ≤ (n + 1) ^ k` for a natural number `k ≥ -s`
    obtain ⟨k, hk⟩ := exists_nat_ge (-s)
    have hnorm : ‖z‖ < 1 := by rwa [Real.norm_of_nonneg hz]
    have hgeom := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k hnorm)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have hone : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ (-s) ≤ ((n : ℝ) + 1) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hone hk
    rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith), mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hz _)
  · exact (summable_succ_rpow_inv hs).congr fun n => by rw [one_pow, one_div]

/-- `zetaReal` is Riemann's zeta function for `s > 1`, and the polylogarithm at `z = 1`. -/
theorem zetaReal_eq {s : ℝ} (hs : 1 < s) :
    ((zetaReal s : ℝ) : ℂ) = riemannZeta s ∧ polylog s 1 = zetaReal s := by
  refine ⟨?_, polylog_one_eq_zetaReal s⟩
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), zetaReal, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_inv, Complex.ofReal_cpow (by positivity), one_div]
  push_cast
  rfl

private lemma polylog_nonneg {s z : ℝ} (hz : 0 ≤ z) : 0 ≤ polylog s z :=
  tsum_nonneg fun n => by positivity

/-- For `s > 1` the polylogarithm on `[0, 1]` is at most `ζ(s)`. -/
private lemma polylog_le_zetaReal {s z : ℝ} (hs : 1 < s) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    polylog s z ≤ zetaReal s := by
  rw [← polylog_one_eq_zetaReal]
  refine Summable.tsum_le_tsum (fun n => ?_)
    (polylog_summable hz (hz1.lt_or_eq.imp_right fun h => ⟨h, hs⟩))
    (polylog_summable zero_le_one (Or.inr ⟨rfl, hs⟩))
  gcongr

/-! ### The constants -/

/-- `D` is positive definite and the quartic constant is positive, see (1.7). -/
theorem constants_positive {d : ℕ} (C : FiniteRangeCoupling d) :
    C.stiffnessMatrix.PosDef ∧ 0 < C.quarticConst ∧ 0 < C.kappa :=
  ⟨C.stiffnessMatrix_posDef, C.quarticConst_pos, C.kappa_pos⟩

/-! ### The free energy in three dimensions -/

theorem dysonThreeDimensions (ℓ : ℕ) (hℓ : 0 < ℓ) (h : FreeEnergyExpansion (nn3D ℓ hℓ)) :
    DysonThreeDimensions ℓ hℓ := by
  obtain ⟨β₀, hβ₀, hall⟩ := h
  refine ⟨β₀, hβ₀, fun σ' hσ hσ' => ?_⟩
  obtain ⟨K, -, -, hK⟩ := hall σ' hσ hσ'
  refine ⟨K, fun β hβ => ?_⟩
  obtain ⟨he, -, -, hkappa, -, hprod⟩ := nn3D_dyson_constants ℓ hℓ
  have hspin : (nn3D ℓ hℓ).spin = (ℓ : ℝ) / 2 := rfl
  rw [hspin] at he hkappa hprod
  have hbound := hK β hβ
  have e1 : (((3 : ℕ) : ℝ) + 2) / 2 = 5 / 2 := by norm_num
  have e2 : (((3 : ℕ) : ℝ) + 4) / 2 = 7 / 2 := by norm_num
  have e3 : -(((3 : ℕ) : ℝ) + 2) / 2 = -(5 / 2) := by norm_num
  have e4 : -(((3 : ℕ) : ℝ) + 4) / 2 = -(7 / 2) := by norm_num
  rw [e1, e2, e3, e4, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hprod, he, hkappa] at hbound
  convert hbound using 2
  ring

/-! ### The susceptibility for small fields -/

/-- `u / 2 ≤ 1 - exp (-u) ≤ u` for `0 ≤ u ≤ 1`. -/
lemma one_sub_exp_bounds {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-u)]⟩
  have hexp : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have hinv : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

/-- For `β h` in `[β^{-a}, 1]` with `a < σ` the remainder of (1.19) is at most `β^{-d/2}`: the
second clause of the expansion applies with an exponent between `a` and `σ`. -/
private lemma susceptibility_remainder {d : ℕ} {C : FiniteRangeCoupling d}
    (h : SusceptibilityExpansion C) {a : ℝ} (ha : 0 < a) (haσ : a < sigmaExp d) :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h → β ^ (-a) ≤ β * h → β * h ≤ 1 →
      |susceptibility C β h - susceptibilityTerms C β h| ≤ β ^ (-(d : ℝ) / 2) := by
  obtain ⟨b, hab, hbσ⟩ := exists_between haσ
  obtain ⟨β₁, hβ₁⟩ := h.2 b (ha.trans hab) hbσ 1 one_pos
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max 1 (max β₁ β₂), le_max_left _ _, fun β h hβ hh hlow hup => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβpos : 0 < β := one_pos.trans_le hβ1
  have hsmall : β ^ (-(b - a)) ≤ 1 / 2 :=
    hβ₂ β ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hfug : fugacity β h = Real.exp (-(β * h)) := by rw [fugacity, neg_mul]
  have hfug1 : fugacity β h ≤ 1 := by
    rw [hfug]; exact Real.exp_le_one_iff.mpr (by linarith [mul_pos hβpos hh])
  have hgap : β ^ (-b) ≤ 1 - fugacity β h := by
    calc β ^ (-b) = β ^ (-a) * β ^ (-(b - a)) := by rw [← Real.rpow_add hβpos]; ring_nf
      _ ≤ (β * h) * (1 / 2) :=
          mul_le_mul hlow hsmall (Real.rpow_nonneg hβpos.le _) (mul_pos hβpos hh).le
      _ ≤ 1 - fugacity β h := by
          rw [hfug]; linarith [(one_sub_exp_bounds (mul_pos hβpos hh).le hup).1]
  refine (hβ₁ β h ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)) hh hgap).trans ?_
  rw [one_mul]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hβpos.le _) hfug1

/-- The two terms of (1.19) with a leading polylogarithm `L` close to `main`, and a bounded second
one: the common estimate of the dimensions three and four. -/
private lemma two_terms_close {κ γ b β L main second A Z : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hb : 0 ≤ b) (hβ : 1 ≤ β) (hL : |L - main| ≤ A) (h0 : 0 ≤ second) (hZ : second ≤ Z) :
    |κ * b * (L + γ * β⁻¹ * second) - κ * b * main| ≤ κ * (A + γ * Z) * b := by
  have hinv : β⁻¹ * second ≤ Z :=
    (mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ hβ)).trans hZ
  have hnn : 0 ≤ β⁻¹ * second := mul_nonneg (inv_nonneg.mpr (by linarith)) h0
  have hin : |L - main + γ * (β⁻¹ * second)| ≤ A + γ * Z := by
    refine (abs_add_le _ _).trans (add_le_add hL ?_)
    rw [abs_of_nonneg (mul_nonneg hγ.le hnn)]
    exact mul_le_mul_of_nonneg_left hinv hγ.le
  have heq : κ * b * (L + γ * β⁻¹ * second) - κ * b * main =
      κ * b * (L - main + γ * (β⁻¹ * second)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hκ.le hb)]
  calc κ * b * |L - main + γ * (β⁻¹ * second)| ≤ κ * b * (A + γ * Z) :=
        mul_le_mul_of_nonneg_left hin (mul_nonneg hκ.le hb)
    _ = κ * (A + γ * Z) * b := by ring

theorem susceptibilityDivergenceThree (C : FiniteRangeCoupling 3) (h : SusceptibilityExpansion C) :
    SusceptibilityDivergenceThree C := by
  intro a ha haσ
  obtain ⟨β₁, hβ₁, hrem⟩ := susceptibility_remainder h ha haσ
  obtain ⟨A, -, hA⟩ := t04_gaussian_dispersion_and_ideal_magnon_asymptotics.2.1
  refine ⟨β₁, C.kappa * (A + C.quarticConst * zetaReal (3 / 2)) + 1, by linarith,
    fun β h hβ hh hlow hup => ?_⟩
  have hβ1 : 1 ≤ β := hβ₁.trans hβ
  have hβpos : 0 < β := by linarith
  have hu : 0 < β * h := mul_pos hβpos hh
  have hfug : fugacity β h = Real.exp (-(β * h)) := by rw [fugacity, neg_mul]
  have hz0 : 0 ≤ fugacity β h := (Real.exp_pos _).le
  have hz1 : fugacity β h ≤ 1 := by rw [hfug]; exact Real.exp_le_one_iff.mpr (by linarith)
  -- `β^{-1/2} √(π / (β h)) = √π / (β √h)`
  have hmain : C.kappa * Real.sqrt Real.pi / (β * Real.sqrt h) =
      C.kappa * β ^ (-(1 / 2) : ℝ) * Real.sqrt (Real.pi / (β * h)) := by
    rw [Real.rpow_neg hβpos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul hβpos.le]
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβpos.le
    have h1 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβpos).ne'
    have h2 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    nth_rewrite 1 [← hsq]
    field_simp
  have hterms : susceptibilityTerms C β h = C.kappa * β ^ (-(1 / 2) : ℝ) *
      (polylog (1 / 2) (fugacity β h) +
        C.quarticConst * β⁻¹ * polylog (3 / 2) (fugacity β h)) := by
    have e1 : 1 - ((3 : ℕ) : ℝ) / 2 = -(1 / 2) := by norm_num
    have e2 : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
    have e3 : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
    rw [susceptibilityTerms, e1, e2, e3]
  have hclose := two_terms_close C.kappa_pos C.quarticConst_pos
    (Real.rpow_nonneg hβpos.le (-(1 / 2))) hβ1 (hfug ▸ hA (β * h) ⟨hu, hup⟩)
    (polylog_nonneg hz0) (polylog_le_zetaReal (s := 3 / 2) (by norm_num) hz0 hz1)
  rw [← hterms, ← hmain] at hclose
  have hexp : β ^ (-((3 : ℕ) : ℝ) / 2) ≤ β ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
  have hsum := (abs_sub_le _ _ _).trans
    (add_le_add ((hrem β h hβ hh hlow hup).trans hexp) hclose)
  linarith

theorem susceptibilityDivergenceFour (C : FiniteRangeCoupling 4) (h : SusceptibilityExpansion C) :
    SusceptibilityDivergenceFour C := by
  intro a ha haσ
  obtain ⟨β₁, hβ₁, hrem⟩ := susceptibility_remainder h ha haσ
  refine ⟨β₁, C.kappa * (Real.log 2 + C.quarticConst * zetaReal 2) + 1, by linarith,
    fun β h hβ hh hlow hup => ?_⟩
  have hβ1 : 1 ≤ β := hβ₁.trans hβ
  have hβpos : 0 < β := by linarith
  have hu : 0 < β * h := mul_pos hβpos hh
  have hfug : fugacity β h = Real.exp (-(β * h)) := by rw [fugacity, neg_mul]
  have hz0 : 0 ≤ fugacity β h := (Real.exp_pos _).le
  have hz1 : fugacity β h < 1 := by rw [hfug]; exact Real.exp_lt_one_iff.mpr (by linarith)
  -- `Li_1 (exp (-u)) = -log (1 - exp (-u))` and `u / 2 ≤ 1 - exp (-u) ≤ u`
  have hlog : |polylog 1 (fugacity β h) - Real.log (1 / (β * h))| ≤ Real.log 2 := by
    obtain ⟨hlo, hhi⟩ := one_sub_exp_bounds hu.le hup
    rw [← hfug] at hlo hhi
    have h1 := Real.log_le_log (by linarith) hlo
    have h2 := Real.log_le_log (by linarith) hhi
    rw [Real.log_div hu.ne' two_ne_zero] at h1
    rw [t04_gaussian_dispersion_and_ideal_magnon_asymptotics.2.2 _ ⟨hz0, hz1⟩, one_div,
      Real.log_inv, abs_le]
    constructor <;> linarith [Real.log_nonneg one_le_two]
  have hterms : susceptibilityTerms C β h = C.kappa * β⁻¹ *
      (polylog 1 (fugacity β h) + C.quarticConst * β⁻¹ * polylog 2 (fugacity β h)) := by
    have e1 : 1 - ((4 : ℕ) : ℝ) / 2 = -1 := by norm_num
    have e2 : (((4 : ℕ) : ℝ) - 2) / 2 = 1 := by norm_num
    have e3 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [susceptibilityTerms, e1, e2, e3, Real.rpow_neg_one]
  have hclose := two_terms_close C.kappa_pos C.quarticConst_pos (inv_nonneg.mpr hβpos.le) hβ1 hlog
    (polylog_nonneg hz0) (polylog_le_zetaReal (s := 2) one_lt_two hz0 hz1.le)
  rw [← hterms] at hclose
  have hexp : β ^ (-((4 : ℕ) : ℝ) / 2) ≤ β⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
  have hsum := (abs_sub_le _ _ _).trans
    (add_le_add ((hrem β h hβ hh hlow hup).trans hexp) hclose)
  linarith

end HeisenbergDyson.Main
