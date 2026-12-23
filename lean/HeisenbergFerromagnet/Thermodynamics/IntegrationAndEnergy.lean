-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
import HeisenbergFerromagnet.Spectral.GaussianDispersion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-!
# Thermodynamic Integration and Internal-Energy Difference-Quotient Engine (`t05`)

Proves:
1. Unconditional finite-volume cycle-product high-field binomial sandwich & log bound
   (ingredient of Prop. 7.1(2), eqs. (7.3)–(7.4)).
2. Unconditional convex difference-quotient internal-energy theorem with optimal step
   `Δ = β^{(1 - σ)/2}` (Corollary 1.2 engine, eqs. (7.22)–(7.23)).
3. Proposition 7.2 (eqs. (7.7)–(7.9)) and Corollary 1.2 (eq. (1.15)) on
   `ThermodynamicLeeYangModel`, consuming `t04`.
-/

/-! ## 1. Finite-Volume Cycle-Product High-Field Binomial Sandwich (Prop. 7.1(2)) -/

private lemma one_add_pow_le_pow_one_add {z : ℝ} (hz : 0 ≤ z) :
    ∀ n : ℕ, 1 ≤ n → 1 + z ^ n ≤ (1 + z) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk := ih (by omega)
      have h1z : 0 ≤ 1 + z := by linarith
      have hzpow : 0 ≤ z ^ (k + 1) := pow_nonneg hz _
      calc 1 + z ^ (k + 2)
          ≤ 1 + z ^ (k + 1) + z + z ^ (k + 1) * z := by
            rw [pow_succ]; linarith
        _ = (1 + z ^ (k + 1)) * (1 + z) := by ring
        _ ≤ (1 + z) ^ (k + 1) * (1 + z) := mul_le_mul_of_nonneg_right hk h1z
        _ = (1 + z) ^ (k + 2) := by ring

private lemma cycle_product_high_field_sandwich
    (ι : Type) [Fintype ι] (a : ι → ℕ) (M : ℕ) (z : ℝ)
    (ha : ∀ c, 1 ≤ a c) (hM : ∑ c, a c = M) (hz0 : 0 ≤ z) (_hz1 : z ≤ 1) :
    1 ≤ ∏ c, (1 + z ^ (a c)) ∧
    ∏ c, (1 + z ^ (a c)) ≤ (1 + z) ^ M ∧
    Real.log (∏ c, (1 + z ^ (a c))) ≤ (M : ℝ) * z := by
  have hprod_mono : ∀ (s : Finset ι) (f g : ι → ℝ),
      (∀ c ∈ s, 0 ≤ f c) → (∀ c ∈ s, f c ≤ g c) → ∏ c ∈ s, f c ≤ ∏ c ∈ s, g c := fun s f g hf hfg => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      exact mul_le_mul (hfg x (Finset.mem_insert_self _ _))
        (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))
          (fun c hc => hfg c (Finset.mem_insert_of_mem hc)))
        (Finset.prod_nonneg fun c hc => hf c (Finset.mem_insert_of_mem hc))
        (le_trans (hf x (Finset.mem_insert_self _ _)) (hfg x (Finset.mem_insert_self _ _)))
  have hge1 : 1 ≤ ∏ c, (1 + z ^ (a c)) := by
    simpa using hprod_mono Finset.univ (fun _ => (1 : ℝ)) (fun c => 1 + z ^ (a c))
      (fun _ _ => zero_le_one) (fun c _ => by linarith [pow_nonneg hz0 (a c)])
  have hle_pow : ∏ c, (1 + z ^ (a c)) ≤ (1 + z) ^ M := by
    calc ∏ c, (1 + z ^ (a c))
        ≤ ∏ c, (1 + z) ^ (a c) :=
          hprod_mono Finset.univ (fun c => 1 + z ^ (a c)) (fun c => (1 + z) ^ (a c))
            (fun c _ => by linarith [pow_nonneg hz0 (a c)])
            (fun c _ => one_add_pow_le_pow_one_add hz0 (a c) (ha c))
      _ = (1 + z) ^ (∑ c, a c) := Finset.prod_pow_eq_pow_sum Finset.univ a (1 + z)
      _ = (1 + z) ^ M := by rw [hM]
  have hlog : Real.log (∏ c, (1 + z ^ (a c))) ≤ (M : ℝ) * z := by
    have hprod_pos : 0 < ∏ c, (1 + z ^ (a c)) := by linarith
    have h1z_pos : 0 < 1 + z := by linarith
    calc Real.log (∏ c, (1 + z ^ (a c)))
        ≤ Real.log ((1 + z) ^ M) := Real.log_le_log hprod_pos hle_pow
      _ = (M : ℝ) * Real.log (1 + z) := Real.log_pow (1 + z) M
      _ ≤ (M : ℝ) * z := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
          linarith [Real.log_le_sub_one_of_pos h1z_pos]
  exact ⟨hge1, hle_pow, hlog⟩

/-! ## 2. Convex Difference-Quotient Internal-Energy Engine (Cor. 1.2) -/

private lemma convex_derivWithin_Ici_Iic_sandwich {S : Set ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ S g) {a x b : ℝ} (hxs : x ∈ interior S)
    (haS : a ∈ S) (hbS : b ∈ S) (hax : a < x) (hxb : x < b) :
    slope g x a ≤ derivWithin g (Set.Iic x) x ∧
    derivWithin g (Set.Iic x) x ≤ derivWithin g (Set.Ici x) x ∧
    derivWithin g (Set.Ici x) x ≤ slope g x b := by
  have hR_has : HasDerivWithinAt g (derivWithin g (Set.Ioi x) x) (Set.Ioi x) x :=
    hg.hasDerivWithinAt_rightDeriv_of_mem_interior hxs
  have hL_has : HasDerivWithinAt g (derivWithin g (Set.Iio x) x) (Set.Iio x) x :=
    hg.hasDerivWithinAt_leftDeriv_of_mem_interior hxs
  have hIci_eq : derivWithin g (Set.Ici x) x = derivWithin g (Set.Ioi x) x :=
    (hasDerivWithinAt_Ioi_iff_Ici.mp hR_has).derivWithin (uniqueDiffWithinAt_Ici x)
  have hIic_eq : derivWithin g (Set.Iic x) x = derivWithin g (Set.Iio x) x :=
    (hasDerivWithinAt_Iio_iff_Iic.mp hL_has).derivWithin (uniqueDiffWithinAt_Iic x)
  rw [hIci_eq, hIic_eq,
    hg.rightDeriv_eq_sInf_slope_of_mem_interior hxs,
    hg.leftDeriv_eq_sSup_slope_of_mem_interior hxs]
  have hbddA : BddAbove (slope g x '' {y | y ∈ S ∧ y < x}) :=
    bddAbove_slope_gt_of_mem_interior hg hxs
  have hbddB : BddBelow (slope g x '' {y | y ∈ S ∧ x < y}) :=
    bddBelow_slope_lt_of_mem_interior hg hxs
  have h1 : slope g x a ≤ sSup (slope g x '' {y | y ∈ S ∧ y < x}) :=
    le_csSup hbddA ⟨a, ⟨haS, hax⟩, rfl⟩
  have h3 : sInf (slope g x '' {y | y ∈ S ∧ x < y}) ≤ slope g x b :=
    csInf_le hbddB ⟨b, ⟨hbS, hxb⟩, rfl⟩
  have h2 : sSup (slope g x '' {y | y ∈ S ∧ y < x}) ≤
      sInf (slope g x '' {y | y ∈ S ∧ x < y}) := by
    refine csSup_le ⟨slope g x a, ⟨a, ⟨haS, hax⟩, rfl⟩⟩ ?_
    rintro _ ⟨y₁, ⟨hy₁S, hy₁x⟩, rfl⟩
    refine le_csInf ⟨slope g x b, ⟨b, ⟨hbS, hxb⟩, rfl⟩⟩ ?_
    rintro _ ⟨y₂, ⟨hy₂S, hy₂x⟩, rfl⟩
    exact hg.slope_mono (interior_subset hxs) ⟨hy₁S, hy₁x.ne⟩ ⟨hy₂S, hy₂x.ne'⟩ (hy₁x.trans hy₂x).le
  exact ⟨h1, h2, h3⟩

private lemma rpow_slope_first_order_bound_neg {α β s : ℝ} (hα : α ≤ 0) (hβ : 0 < β)
    (hs_ne : s ≠ 0) (hs_le : |s| ≤ β / 2) :
    |((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1)| ≤
      |α * (α - 1)| * (β / 2) ^ (α - 2) * |s| := by
  have hpos_seg : ∀ u : ℝ, u ∈ Set.uIcc β (β + s) → β / 2 ≤ u := by
    intro u hu
    have h1 : β - β / 2 ≤ β + s := by linarith [(abs_le.mp hs_le).1]
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hpos_u : ∀ u ∈ Set.uIcc β (β + s), 0 < u := fun u hu => by
    have := hpos_seg u hu; linarith
  have hderiv1 : ∀ u ∈ Set.uIcc β (β + s),
      HasDerivAt (fun x : ℝ => x ^ α) (α * u ^ (α - 1)) u := fun u hu =>
    Real.hasDerivAt_rpow_const (Or.inl (hpos_u u hu).ne')
  have hderiv2 : ∀ u ∈ Set.uIcc β (β + s),
      HasDerivAt (fun x : ℝ => α * x ^ (α - 1)) (α * (α - 1) * u ^ (α - 2)) u := fun u hu => by
    have h := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (hpos_u u hu).ne')).const_mul α
    exact h.congr_deriv (by rw [show α - 1 - 1 = α - 2 by ring]; ring)
  have hmvt1 : ∃ c ∈ Set.uIcc β (β + s), ((β + s) ^ α - β ^ α) / s = α * c ^ (α - 1) := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hab : β + s < β := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α)
        (fun x => α * x ^ (α - 1)) hab
        (fun x hx => (hderiv1 x (Set.uIcc_of_ge hab.le ▸ hx)).continuousAt.continuousWithinAt)
        (fun x hx => hderiv1 x (Set.uIcc_of_ge hab.le ▸ Set.Ioo_subset_Icc_self hx))
      refine ⟨c, Set.uIcc_of_ge hab.le ▸ Set.Ioo_subset_Icc_self hc_mem, ?_⟩
      have hrew : (β ^ α - (β + s) ^ α) / (β - (β + s)) = ((β + s) ^ α - β ^ α) / s := by
        have hden : β - (β + s) = -s := by ring
        rw [hden]; field_simp [hs_ne]; ring
      rw [← hrew, ← hc_eq]
    · have hab : β < β + s := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α)
        (fun x => α * x ^ (α - 1)) hab
        (fun x hx => (hderiv1 x (Set.uIcc_of_le hab.le ▸ hx)).continuousAt.continuousWithinAt)
        (fun x hx => hderiv1 x (Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hx))
      refine ⟨c, Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hc_mem, ?_⟩
      have hden : β + s - β = s := by ring
      rw [hden] at hc_eq
      exact hc_eq.symm
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt1
  rw [hc_eq]
  by_cases hcb : c = β
  · subst hcb; simp; positivity
  · have hmvt2 : ∃ ξ ∈ Set.uIcc β c,
        α * c ^ (α - 1) - α * β ^ (α - 1) = (α * (α - 1) * ξ ^ (α - 2)) * (c - β) := by
      have hsub : Set.uIcc β c ⊆ Set.uIcc β (β + s) :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_mem
      rcases lt_or_gt_of_ne hcb with hlt | hgt
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
          (fun x : ℝ => α * x ^ (α - 1)) (fun x => α * (α - 1) * x ^ (α - 2)) hlt
          (fun x hx => (hderiv2 x (hsub (Set.uIcc_of_ge hlt.le ▸ hx))).continuousAt.continuousWithinAt)
          (fun x hx => hderiv2 x (hsub (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hx)))
        refine ⟨ξ, Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hξ_mem, ?_⟩
        have hne : β - c ≠ 0 := by linarith
        have h1 := (eq_div_iff hne).mp hξ_eq
        linarith
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
          (fun x : ℝ => α * x ^ (α - 1)) (fun x => α * (α - 1) * x ^ (α - 2)) hgt
          (fun x hx => (hderiv2 x (hsub (Set.uIcc_of_le hgt.le ▸ hx))).continuousAt.continuousWithinAt)
          (fun x hx => hderiv2 x (hsub (Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self hx)))
        refine ⟨ξ, Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self hξ_mem, ?_⟩
        have hne : c - β ≠ 0 := by linarith
        exact ((eq_div_iff hne).mp hξ_eq).symm
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt2
    have hξ_in : ξ ∈ Set.uIcc β (β + s) :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_mem hξ_mem
    have hξ_ge : β / 2 ≤ ξ := hpos_seg ξ hξ_in
    have hξ_pow : ξ ^ (α - 2) ≤ (β / 2) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hξ_ge (by linarith)
    have hc_dist : |c - β| ≤ |s| := by
      rw [Set.mem_uIcc] at hc_mem
      rcases hc_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    rw [hξ_eq, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos_u ξ hξ_in) _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hξ_pow (abs_nonneg _)) hc_dist
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))

private lemma rpow_slope_zero_order_bound_neg {γ β s : ℝ} (hγ : γ ≤ 0) (hβ : 0 < β)
    (hs_ne : s ≠ 0) (hs_le : |s| ≤ β / 2) :
    |((β + s) ^ γ - β ^ γ) / s| ≤ |γ| * (β / 2) ^ (γ - 1) := by
  have hpos_seg : ∀ u : ℝ, u ∈ Set.uIcc β (β + s) → β / 2 ≤ u := by
    intro u hu
    have h1 : β - β / 2 ≤ β + s := by linarith [(abs_le.mp hs_le).1]
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hpos_u : ∀ u ∈ Set.uIcc β (β + s), 0 < u := fun u hu => by
    have := hpos_seg u hu; linarith
  have hderiv1 : ∀ u ∈ Set.uIcc β (β + s),
      HasDerivAt (fun x : ℝ => x ^ γ) (γ * u ^ (γ - 1)) u := fun u hu =>
    Real.hasDerivAt_rpow_const (Or.inl (hpos_u u hu).ne')
  have hmvt1 : ∃ c ∈ Set.uIcc β (β + s), ((β + s) ^ γ - β ^ γ) / s = γ * c ^ (γ - 1) := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hab : β + s < β := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ γ)
        (fun x => γ * x ^ (γ - 1)) hab
        (fun x hx => (hderiv1 x (Set.uIcc_of_ge hab.le ▸ hx)).continuousAt.continuousWithinAt)
        (fun x hx => hderiv1 x (Set.uIcc_of_ge hab.le ▸ Set.Ioo_subset_Icc_self hx))
      refine ⟨c, Set.uIcc_of_ge hab.le ▸ Set.Ioo_subset_Icc_self hc_mem, ?_⟩
      have hrew : (β ^ γ - (β + s) ^ γ) / (β - (β + s)) = ((β + s) ^ γ - β ^ γ) / s := by
        have hden : β - (β + s) = -s := by ring
        rw [hden]; field_simp [hs_ne]; ring
      rw [← hrew, ← hc_eq]
    · have hab : β < β + s := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ γ)
        (fun x => γ * x ^ (γ - 1)) hab
        (fun x hx => (hderiv1 x (Set.uIcc_of_le hab.le ▸ hx)).continuousAt.continuousWithinAt)
        (fun x hx => hderiv1 x (Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hx))
      refine ⟨c, Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hc_mem, ?_⟩
      have hden : β + s - β = s := by ring
      rw [hden] at hc_eq
      exact hc_eq.symm
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt1
  rw [hc_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos_u c hc_mem) _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) (hpos_seg c hc_mem) (by linarith)) (abs_nonneg _)

private lemma convex_internal_energy_engine
    (d : ℕ) (e₀ A₀ A₁ C_err β₀ : ℝ) (g : ℝ → ℝ)
    (hd : 3 ≤ d) (hC_err : 0 < C_err) (hβ₀ : 1 ≤ β₀)
    (hg_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g)
    (hg_asym : ∀ β ≥ β₀,
      |g β - (-β * e₀ + A₀ * β ^ (-(d : ℝ) / 2) + A₁ * β ^ (-((d : ℝ) + 2) / 2))| ≤
        C_err * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) :
    ∃ C_u β₁ : ℝ, 0 < C_u ∧ β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
      |(-derivWithin g (Set.Ici β) β) - e₀ -
        ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
      |(-derivWithin g (Set.Iic β) β) - e₀ -
        ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) := by
  let σ : ℝ := sigmaExp d
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hσ_pos : 0 < σ := by unfold σ sigmaExp; positivity
  have hσ_lt1 : σ < 1 := by
    unfold σ sigmaExp
    rw [div_lt_one (by positivity)]; linarith
  let α : ℝ := -(d : ℝ) / 2
  let γ : ℝ := -((d : ℝ) + 2) / 2
  let C_A₀ : ℝ := |A₀| * |α * (α - 1)| * (2 : ℝ) ^ (-(α - 2))
  let C_A₁ : ℝ := |A₁| * |γ| * (2 : ℝ) ^ (-(γ - 1))
  let C_rem : ℝ := C_err * ((2 : ℝ) ^ (-(γ - σ)) + 1)
  let C_u : ℝ := C_A₀ + C_A₁ + C_rem + 1
  let β₁ : ℝ := max (2 * β₀) 4
  refine ⟨C_u, β₁, by positivity, le_trans (by linarith) (le_max_left _ _), fun β hβ => ?_⟩
  have hβ4 : 4 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hβ_half_ge : β₀ ≤ β / 2 := by
    have : 2 * β₀ ≤ β := le_trans (le_max_left _ _) hβ
    linarith
  let Δ : ℝ := β ^ ((1 - σ) / 2)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hβ0 _
  have hΔ_le : Δ ≤ β / 2 := by
    have h1 : Δ ≤ β ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have h2 : β ^ (1 / 2 : ℝ) = Real.sqrt β := (Real.sqrt_eq_rpow β).symm
    have h3 : Real.sqrt β ≤ β / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  -- Key slope bound for both `s = Δ` and `s = -Δ`
  have hslope_bound : ∀ s : ℝ, s = Δ ∨ s = -Δ →
      |slope g β (β + s) - (-e₀ - ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2))| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
    intro s hs
    have hs_abs : |s| = Δ := by
      rcases hs with rfl | rfl
      · exact abs_of_pos hΔ_pos
      · rw [abs_neg, abs_of_pos hΔ_pos]
    have hs_ne : s ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hs_abs; linarith
    have hs_le : |s| ≤ β / 2 := hs_abs ▸ hΔ_le
    have hβs_ge_half : β / 2 ≤ β + s := by linarith [(abs_le.mp hs_le).1]
    have hβs_ge_β₀ : β₀ ≤ β + s := le_trans hβ_half_ge hβs_ge_half
    have hβ_ge_β₀ : β₀ ≤ β := le_trans hβ_half_ge (by linarith)
    have hslope_eq : slope g β (β + s) = (g (β + s) - g β) / s := by
      rw [slope_def_field]; ring_nf
    rw [hslope_eq]
    let f (x : ℝ) : ℝ := -x * e₀ + A₀ * x ^ α + A₁ * x ^ γ
    let R (x : ℝ) : ℝ := g x - f x
    have hdecomp : (g (β + s) - g β) / s - (-e₀ - ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)) =
        A₀ * (((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1)) +
        A₁ * (((β + s) ^ γ - β ^ γ) / s) +
        (R (β + s) - R β) / s := by
      have hα1 : α - 1 = -((d : ℝ) + 2) / 2 := by dsimp only [α]; ring
      have hg1 : g (β + s) = f (β + s) + R (β + s) := by simp [R]
      have hg2 : g β = f β + R β := by simp [R]
      rw [hg1, hg2, hα1]
      dsimp only [f, α]
      field_simp [hs_ne]; ring
    rw [hdecomp]
    -- Bound each of the 3 pieces
    have hp1 : |A₀ * (((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1))| ≤
        C_A₀ * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
      rw [abs_mul]
      have h1 := rpow_slope_first_order_bound_neg (α := α) (by dsimp only [α]; linarith) hβ0 hs_ne hs_le
      have hhalf : (β / 2) ^ (α - 2) = (2 : ℝ) ^ (-(α - 2)) * β ^ (α - 2) := by
        rw [div_eq_mul_inv, Real.mul_rpow hβ0.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        ring
      have hpow : β ^ (α - 2) * Δ = β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
        dsimp only [Δ, α]
        rw [← Real.rpow_add hβ0]; congr 1; ring
      calc |A₀| * |((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1)|
          ≤ |A₀| * (|α * (α - 1)| * (β / 2) ^ (α - 2) * |s|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |A₀| * |α * (α - 1)| * (2 : ℝ) ^ (-(α - 2)) * (β ^ (α - 2) * Δ) := by
            rw [hhalf, hs_abs]; ring
        _ = C_A₀ * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by rw [hpow]
    have hp2 : |A₁ * (((β + s) ^ γ - β ^ γ) / s)| ≤
        C_A₁ * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
      rw [abs_mul]
      have h1 := rpow_slope_zero_order_bound_neg (γ := γ) (by dsimp only [γ]; linarith) hβ0 hs_ne hs_le
      have hhalf : (β / 2) ^ (γ - 1) = (2 : ℝ) ^ (-(γ - 1)) * β ^ (γ - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hβ0.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        ring
      have hpow : β ^ (γ - 1) ≤ β ^ (-((d : ℝ) + 3) / 2 - σ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by dsimp only [γ]; linarith)
      calc |A₁| * |((β + s) ^ γ - β ^ γ) / s|
          ≤ |A₁| * (|γ| * (β / 2) ^ (γ - 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = C_A₁ * β ^ (γ - 1) := by rw [hhalf]; simp only [C_A₁]; ring
        _ ≤ C_A₁ * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hp3 : |(R (β + s) - R β) / s| ≤ C_rem * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
      rw [abs_div, hs_abs]
      have hR1 : |R (β + s)| ≤ C_err * (β / 2) ^ (γ - σ) := by
        have h1 := hg_asym (β + s) hβs_ge_β₀
        have h2 : (β + s) ^ (γ - σ) ≤ (β / 2) ^ (γ - σ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hβs_ge_half (by dsimp only [γ]; linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_err.le)
      have hR2 : |R β| ≤ C_err * β ^ (γ - σ) := hg_asym β hβ_ge_β₀
      have hhalf : (β / 2) ^ (γ - σ) = (2 : ℝ) ^ (-(γ - σ)) * β ^ (γ - σ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hβ0.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        ring
      have hpow : β ^ (γ - σ) / Δ = β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
        dsimp only [Δ, γ]
        rw [div_eq_mul_inv, ← Real.rpow_neg hβ0.le, ← Real.rpow_add hβ0]
        congr 1; ring
      calc |R (β + s) - R β| / Δ
          ≤ (|R (β + s)| + |R β|) / Δ := div_le_div_of_nonneg_right (abs_sub _ _) hΔ_pos.le
        _ ≤ (C_err * (β / 2) ^ (γ - σ) + C_err * β ^ (γ - σ)) / Δ :=
            div_le_div_of_nonneg_right (add_le_add hR1 hR2) hΔ_pos.le
        _ = C_rem * (β ^ (γ - σ) / Δ) := by rw [hhalf]; simp only [C_rem]; ring
        _ = C_rem * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by rw [hpow]
    have htri : |A₀ * (((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1)) +
        A₁ * (((β + s) ^ γ - β ^ γ) / s) + (R (β + s) - R β) / s| ≤
        |A₀ * (((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1))| +
        |A₁ * (((β + s) ^ γ - β ^ γ) / s)| + |(R (β + s) - R β) / s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hpow_nn : 0 ≤ β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := Real.rpow_nonneg hβ0.le _
    calc |A₀ * (((β + s) ^ α - β ^ α) / s - α * β ^ (α - 1)) +
            A₁ * (((β + s) ^ γ - β ^ γ) / s) + (R (β + s) - R β) / s|
        ≤ (C_A₀ + C_A₁ + C_rem) * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by linarith
      _ ≤ C_u * β ^ (-((d : ℝ) + 3) / 2 - σ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hpow_nn
          dsimp only [C_u]; linarith
  -- Apply convex slope sandwich at `a = β - Δ < β < β + Δ = b`
  have hβ_int : β ∈ interior (Set.Ioi (0 : ℝ)) := by
    rw [interior_Ioi]; exact Set.mem_Ioi.mpr hβ0
  have ha_mem : β - Δ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hb_mem : β + Δ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hsand := convex_derivWithin_Ici_Iic_sandwich hg_conv hβ_int ha_mem hb_mem
    (by linarith) (by linarith)
  have hL := abs_le.mp (hslope_bound (-Δ) (Or.inr rfl))
  have hR := abs_le.mp (hslope_bound Δ (Or.inl rfl))
  rw [show β + -Δ = β - Δ by ring] at hL
  constructor
  · rw [abs_le]
    constructor <;> linarith [hsand.1, hsand.2.1, hsand.2.2, hL.1, hR.2]
  · rw [abs_le]
    constructor <;> linarith [hsand.1, hsand.2.1, hsand.2.2, hL.1, hR.2]

/-! ## 3. Prop. 7.2 & Cor. 1.2 on `ThermodynamicLeeYangModel` -/

private lemma continuousOn_idealMagnonDensity {d : ℕ} (C : FiniteRangeCoupling d)
    {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (C.idealMagnonDensity β) (Set.Ici 0) := by
  have hton := (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1
  have h0_sum : Summable (fun n : ℕ => C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) := by
    have h0 := (hton β 0 hβ le_rfl).2.1.summable
    simpa [mul_zero, Real.exp_zero] using h0
  have hp_nn : ∀ n : ℕ, 0 ≤ C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := fun n => by
    unfold FiniteRangeCoupling.heatKernelOrigin
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  -- Prove `ContinuousOn` directly via ε/3 tail truncation!
  rw [Metric.continuousOn_iff]
  intro h hh ε hε
  -- Choose `N` so tail `∑_{n ≥ N} p_{(n+1)β}(0) < ε / 3`
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
      atTop (nhds (∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))) :=
    h0_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 3) (by linarith)
  have htail_lt : (∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
      ∑ n ∈ Finset.range N, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) < ε / 3 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h0_sum.sum_le_tsum _ fun _ _ => hp_nn _))] at h1
    exact h1
  -- Finite partial sum is continuous at `h`
  let F_N (u : ℝ) : ℝ := ∑ n ∈ Finset.range N, Real.exp (-β * u) ^ (n + 1) *
    C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)
  have hFN_cont : Continuous F_N := by
    unfold F_N; fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hFN_cont h (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun u hu hdist => ?_⟩
  have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
  have hh0 : 0 ≤ h := Set.mem_Ici.mp hh
  have hsum_u := (hton β u hβ hu0).2.1
  have hsum_h := (hton β h hβ hh0).2.1
  have htail_bound : ∀ v : ℝ, 0 ≤ v →
      |C.idealMagnonDensity β v - F_N v| ≤
        (∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
        ∑ n ∈ Finset.range N, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := by
    intro v hv
    have hsv := (hton β v hβ hv).2.1
    rw [← hsv.tsum_eq]
    have hle_pt : ∀ n : ℕ,
        Real.exp (-β * v) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) ≤
        C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) := fun n =>
      mul_le_of_le_one_left (hp_nn n) (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hnn_pt : ∀ n : ℕ, 0 ≤ Real.exp (-β * v) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) :=
      fun n => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (hp_nn n)
    have hdiff_nn : 0 ≤ (∑' n : ℕ, Real.exp (-β * v) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) - F_N v :=
      sub_nonneg.mpr (hsv.summable.sum_le_tsum (Finset.range N) fun _ _ => hnn_pt _)
    rw [abs_of_nonneg hdiff_nn]
    have hshift1 : (∑' n : ℕ, Real.exp (-β * v) ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) - F_N v =
        ∑' k : ℕ, Real.exp (-β * v) ^ (k + N + 1) * C.heatKernelOrigin (((k + N + 1 : ℕ) : ℝ) * β) := by
      have h1 := hsv.summable.sum_add_tsum_nat_add N
      linarith
    have hshift2 : (∑' n : ℕ, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β)) -
        ∑ n ∈ Finset.range N, C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) =
        ∑' k : ℕ, C.heatKernelOrigin (((k + N + 1 : ℕ) : ℝ) * β) := by
      have h1 := h0_sum.sum_add_tsum_nat_add N
      linarith
    rw [hshift1, hshift2]
    exact Summable.tsum_le_tsum (fun k => hle_pt (k + N))
      ((summable_nat_add_iff N).mpr hsv.summable) ((summable_nat_add_iff N).mpr h0_sum)
  have h1 := htail_bound u hu0
  have h2 := htail_bound h hh0
  have h3 : |F_N u - F_N h| < ε / 3 := by simpa [Real.dist_eq] using hδ u hdist
  rw [Real.dist_eq]
  have htri : |C.idealMagnonDensity β u - C.idealMagnonDensity β h| ≤
      |C.idealMagnonDensity β u - F_N u| + |F_N u - F_N h| + |C.idealMagnonDensity β h - F_N h| := by
    have : C.idealMagnonDensity β u - C.idealMagnonDensity β h =
        (C.idealMagnonDensity β u - F_N u) + (F_N u - F_N h) - (C.idealMagnonDensity β h - F_N h) := by ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma thermodynamic_integration_and_cor12
    (d : ℕ) (C : FiniteRangeCoupling d) (M : ThermodynamicLeeYangModel d C) :
    (∃ C_lin : ℝ, 0 < C_lin ∧ ∀ β ≥ M.β₀,
      (∀ h > 0,
        |C.spin - derivWithin (M.pressure β) (Set.Ici h) h - C.idealMagnonDensity β h| ≤
          C_lin * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
        |C.spin - derivWithin (M.pressure β) (Set.Iic h) h - C.idealMagnonDensity β h| ≤
          C_lin * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) ∧
      |C.spin - derivWithin (M.pressure β) (Set.Ici 0) 0 - C.idealMagnonDensity β 0| ≤
        C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
      (∀ h₀ ≥ 0,
        |M.freeEnergy β h₀ - C.idealFreeEnergy β h₀| ≤
          C_lin * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d))) ∧
    (∃ C_u β₁ : ℝ, 0 < C_u ∧ M.β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
      let g : ℝ → ℝ := fun b => b * M.pressure b 0
      |(-derivWithin g (Set.Ici β) β) - C.e₀ -
        ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
      |(-derivWithin g (Set.Iic β) β) - C.e₀ -
        ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hdeep⟩ := M.hdeep_comp
  -- Step 1: Master interval bound for any `β ≥ M.β₀` and `0 ≤ h₁ ≤ h₂`
  have hmaster : ∀ β ≥ M.β₀, ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → h₁ ≤ h₂ →
      |(M.pressure β h₂ - M.pressure β h₁) -
        (C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, C.idealMagnonDensity β u)| ≤
      C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) *
        ((Real.exp (-β * h₁) - Real.exp (-β * h₂)) / β) := by
    intro β hβ h₁ h₂ hh₁ h12
    have hβ0 : 0 < β := by linarith [M.hβ₀_pos]
    obtain ⟨R_deep, hR_nn, hR⟩ := hdeep β hβ
    have hnsw_cont : ContinuousOn (C.idealMagnonDensity β) (Set.Ici 0) :=
      continuousOn_idealMagnonDensity C hβ0
    have hnsw_int : IntervalIntegrable (C.idealMagnonDensity β) volume h₁ h₂ :=
      (hnsw_cont.mono (Set.uIcc_of_le h12 ▸ fun u hu => Set.mem_Ici.mpr (le_trans hh₁ hu.1))).intervalIntegrable
    -- Finite-volume bound for each `N ≥ 1`
    have hfinN : ∀ N : ℕ, 1 ≤ N →
        |(M.pPlus N β h₂ - M.pPlus N β h₁) -
          (C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, C.idealMagnonDensity β u)| ≤
        (C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) + C₂ * (R_deep / (N : ℝ))) *
          ((Real.exp (-β * h₁) - Real.exp (-β * h₂)) / β) := by
      intro N hN
      have hd_int : IntervalIntegrable (M.dPlusAvg N β) volume h₁ h₂ :=
        ((M.hdPlus_cont N β hβ0).mono
          (Set.uIcc_of_le h12 ▸ fun u hu => Set.mem_Ici.mpr (le_trans hh₁ hu.1))).intervalIntegrable
      have hftc : M.pPlus N β h₂ - M.pPlus N β h₁ =
          C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, M.dPlusAvg N β u := by
        have hderiv : ∀ u ∈ Set.Ioo h₁ h₂,
            HasDerivAt (M.pPlus N β) (C.spin - M.dPlusAvg N β u) u := fun u hu =>
          M.hpPlus_deriv N β u hβ0 (lt_of_le_of_lt hh₁ hu.1)
        have hcont : ContinuousOn (M.pPlus N β) (Set.Icc h₁ h₂) :=
          (M.hpPlus_cont N β hβ0).mono fun u hu => Set.mem_Ici.mpr (le_trans hh₁ hu.1)
        have hint : IntervalIntegrable (fun u => C.spin - M.dPlusAvg N β u) volume h₁ h₂ :=
          intervalIntegrable_const.sub hd_int
        have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hcont hderiv hint
        rw [intervalIntegral.integral_sub intervalIntegrable_const hd_int,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (h₂ - h₁)] at hval
        exact hval.symm
      rw [hftc]
      have hdiff_int : (C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, M.dPlusAvg N β u) -
          (C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, C.idealMagnonDensity β u) =
          ∫ u in h₁..h₂, (C.idealMagnonDensity β u - M.dPlusAvg N β u) := by
        rw [intervalIntegral.integral_sub hnsw_int hd_int]; ring
      rw [hdiff_int]
      have hexp_int : ∫ u in h₁..h₂, Real.exp (-β * u) =
          (Real.exp (-β * h₁) - Real.exp (-β * h₂)) / β := by
        have hd : ∀ u ∈ Set.uIcc h₁ h₂,
            HasDerivAt (fun x : ℝ => -Real.exp (-β * x) / β) (Real.exp (-β * u)) u := fun u _ => by
          have h1 : HasDerivAt (fun x : ℝ => -β * x) (-β) u := by
            simpa using (hasDerivAt_id u).const_mul (-β)
          have h2 := (h1.exp.neg).div_const β
          exact h2.congr_deriv (by field_simp [hβ0.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le
        (g := fun u => (C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) + C₂ * (R_deep / (N : ℝ))) *
          Real.exp (-β * u)) h12
        (Filter.Eventually.of_forall fun u hu => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          have hbd := hR N hN u (le_trans hh₁ hu.1.le)
          linarith)
        ((Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _).const_mul _)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hexp_int] at hnorm
      exact hnorm
    -- Pass `N → ∞`
    have htend_lhs : Tendsto (fun N : ℕ =>
        |(M.pPlus N β h₂ - M.pPlus N β h₁) -
          (C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, C.idealMagnonDensity β u)|)
        atTop (nhds |(M.pressure β h₂ - M.pressure β h₁) -
          (C.spin * (h₂ - h₁) - ∫ u in h₁..h₂, C.idealMagnonDensity β u)|) :=
      (((M.hpPlus_tendsto β hβ h₂ (le_trans hh₁ h12)).sub
        (M.hpPlus_tendsto β hβ h₁ hh₁)).sub tendsto_const_nhds).abs
    have htend_rhs : Tendsto (fun N : ℕ =>
        (C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) + C₂ * (R_deep / (N : ℝ))) *
          ((Real.exp (-β * h₁) - Real.exp (-β * h₂)) / β))
        atTop (nhds (C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) *
          ((Real.exp (-β * h₁) - Real.exp (-β * h₂)) / β))) := by
      have hzero : Tendsto (fun N : ℕ => C₂ * (R_deep / (N : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => R_deep / (N : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using h1.const_mul C₂
      have hadd := (tendsto_const_nhds (x := C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d))).add hzero
      rw [add_zero] at hadd
      exact hadd.mul_const _
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Filter.eventually_atTop.mpr ⟨1, fun N hN => hfinN N hN⟩)
  -- Step 2: Prove Prop 7.2 (with `C_lin = C₁`)
  have hprop72 : ∀ β ≥ M.β₀,
      (∀ h > 0,
        |C.spin - derivWithin (M.pressure β) (Set.Ici h) h - C.idealMagnonDensity β h| ≤
          C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
        |C.spin - derivWithin (M.pressure β) (Set.Iic h) h - C.idealMagnonDensity β h| ≤
          C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) ∧
      |C.spin - derivWithin (M.pressure β) (Set.Ici 0) 0 - C.idealMagnonDensity β 0| ≤
        C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
      (∀ h₀ ≥ 0,
        |M.freeEnergy β h₀ - C.idealFreeEnergy β h₀| ≤
          C₁ * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d)) := by
    intro β hβ
    have hβ0 : 0 < β := by linarith [M.hβ₀_pos]
    have hnsw_cont : ContinuousOn (C.idealMagnonDensity β) (Set.Ici 0) :=
      continuousOn_idealMagnonDensity C hβ0
    -- Helper: right derivative bound at any `h ≥ 0`
    have hright : ∀ h ≥ 0,
        |C.spin - derivWithin (M.pressure β) (Set.Ici h) h - C.idealMagnonDensity β h| ≤
          C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
      intro h hh
      have hR_has : HasDerivWithinAt (M.pressure β)
          (derivWithin (M.pressure β) (Set.Ioi h) h) (Set.Ioi h) h :=
        (M.hp_convex_h β hβ).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
      have hIci_eq : derivWithin (M.pressure β) (Set.Ici h) h =
          derivWithin (M.pressure β) (Set.Ioi h) h :=
        (hasDerivWithinAt_Ioi_iff_Ici.mp hR_has).derivWithin (uniqueDiffWithinAt_Ici h)
      rw [hIci_eq]
      -- Slope of `M.pressure β` as `δ ↓ 0`
      have htend_p : Tendsto (fun δ : ℝ => (M.pressure β (h + δ) - M.pressure β h) / δ)
          (𝓝[>] 0) (nhds (derivWithin (M.pressure β) (Set.Ioi h) h)) := by
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hR_has
        rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at hslope
        have hcomp : Tendsto (fun δ : ℝ => h + δ) (𝓝[>] 0) (𝓝[>] h) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h1 : Tendsto (fun δ : ℝ => h + δ) (𝓝 0) (nhds (h + 0)) :=
              (continuous_const.add continuous_id).tendsto 0
            rw [add_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with δ hδ
            exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hδ])
        have h1 := hslope.comp hcomp
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        simp only [Function.comp_def, slope_def_field]
        ring_nf
      -- Average of `C.idealMagnonDensity β` on `[h, h + δ]` tends to `C.idealMagnonDensity β h`
      have htend_n : Tendsto (fun δ : ℝ => (∫ u in h..(h + δ), C.idealMagnonDensity β u) / δ)
          (𝓝[>] 0) (nhds (C.idealMagnonDensity β h)) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hc := Metric.continuousWithinAt_iff.mp (hnsw_cont h (Set.mem_Ici.mpr hh)) (ε / 2) (by linarith)
        obtain ⟨r, hr_pos, hr⟩ := hc
        refine ⟨r, hr_pos, fun δ hδ_pos hδ_dist => ?_⟩
        have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ_pos
        have hδ_lt : δ < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_dist
          exact hδ_dist
        have hint_n : IntervalIntegrable (C.idealMagnonDensity β) volume h (h + δ) :=
          (hnsw_cont.mono (Set.uIcc_of_le (show h ≤ h + δ by linarith) ▸ fun u hu =>
            Set.mem_Ici.mpr (by linarith [hu.1]))).intervalIntegrable
        have hrew : (∫ u in h..(h + δ), C.idealMagnonDensity β u) / δ - C.idealMagnonDensity β h =
            (∫ u in h..(h + δ), (C.idealMagnonDensity β u - C.idealMagnonDensity β h)) / δ := by
          rw [intervalIntegral.integral_sub hint_n intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
          have : h + δ - h = δ := by ring
          rw [this]; field_simp [hδ0.ne']
        rw [Real.dist_eq, hrew, abs_div, abs_of_pos hδ0]
        have hbound : |∫ u in h..(h + δ), (C.idealMagnonDensity β u - C.idealMagnonDensity β h)| ≤
            (ε / 2) * δ := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            (f := fun u => C.idealMagnonDensity β u - C.idealMagnonDensity β h)
            (a := h) (b := h + δ) fun u hu => by
              rw [Set.uIoc_of_le (by linarith)] at hu
              have hdist_u : dist u h < r := by
                rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
              have hlt := hr (Set.mem_Ici.mpr (by linarith [hu.1])) hdist_u
              rw [Real.dist_eq] at hlt
              exact hlt.le
          rw [Real.norm_eq_abs, show h + δ - h = δ by ring, abs_of_pos hδ0] at hnorm
          exact hnorm
        have hdiv : |∫ u in h..(h + δ), (C.idealMagnonDensity β u - C.idealMagnonDensity β h)| / δ ≤ ε / 2 :=
          (div_le_iff₀ hδ0).mpr hbound
        linarith
      -- Pass `δ ↓ 0` in the master bound on `[h, h + δ]`
      have hcomb_tend : Tendsto (fun δ : ℝ =>
          |((M.pressure β (h + δ) - M.pressure β h) / δ) -
            (C.spin - (∫ u in h..(h + δ), C.idealMagnonDensity β u) / δ)|)
          (𝓝[>] 0) (nhds |derivWithin (M.pressure β) (Set.Ioi h) h -
            (C.spin - C.idealMagnonDensity β h)|) :=
        (htend_p.sub (tendsto_const_nhds.sub htend_n)).abs
      have hstep : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          |((M.pressure β (h + δ) - M.pressure β h) / δ) -
            (C.spin - (∫ u in h..(h + δ), C.idealMagnonDensity β u) / δ)| ≤
          C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
        have hm := hmaster β hβ h (h + δ) hh (by linarith)
        have hrew : ((M.pressure β (h + δ) - M.pressure β h) / δ) -
            (C.spin - (∫ u in h..(h + δ), C.idealMagnonDensity β u) / δ) =
            ((M.pressure β (h + δ) - M.pressure β h) -
              (C.spin * ((h + δ) - h) - ∫ u in h..(h + δ), C.idealMagnonDensity β u)) / δ := by
          field_simp [hδ0.ne']; ring
        rw [hrew, abs_div, abs_of_pos hδ0]
        have hexp_le : (Real.exp (-β * h) - Real.exp (-β * (h + δ))) / (β * δ) ≤ Real.exp (-β * h) := by
          have h1 : 1 - Real.exp (-β * δ) ≤ β * δ := by
            linarith [Real.add_one_le_exp (-β * δ)]
          have hfac : Real.exp (-β * h) - Real.exp (-β * (h + δ)) =
              Real.exp (-β * h) * (1 - Real.exp (-β * δ)) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfac, div_le_iff₀ (by positivity)]
          calc Real.exp (-β * h) * (1 - Real.exp (-β * δ))
              ≤ Real.exp (-β * h) * (β * δ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = Real.exp (-β * h) * (β * δ) := rfl
        have hdiv := (div_le_div_of_nonneg_right hm hδ0.le)
        calc |(M.pressure β (h + δ) - M.pressure β h) -
                (C.spin * (h + δ - h) - ∫ u in h..(h + δ), C.idealMagnonDensity β u)| / δ
            ≤ C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) *
                ((Real.exp (-β * h) - Real.exp (-β * (h + δ))) / (β * δ)) := by
              simpa [div_div, mul_div_assoc] using hdiv
          _ ≤ C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * Real.exp (-β * h) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hβ0.le _))
          _ = C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by ring
      have hlim := le_of_tendsto hcomb_tend hstep
      have hrew_abs : |C.spin - derivWithin (M.pressure β) (Set.Ioi h) h - C.idealMagnonDensity β h| =
          |derivWithin (M.pressure β) (Set.Ioi h) h - (C.spin - C.idealMagnonDensity β h)| := by
        rw [← abs_neg]; congr 1; ring
      rwa [hrew_abs]
    -- Helper: left derivative bound at any `h > 0`
    have hleft : ∀ h > 0,
        |C.spin - derivWithin (M.pressure β) (Set.Iic h) h - C.idealMagnonDensity β h| ≤
          C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
      intro h hh
      have hL_has : HasDerivWithinAt (M.pressure β)
          (derivWithin (M.pressure β) (Set.Iio h) h) (Set.Iio h) h :=
        (M.hp_convex_h β hβ).hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
      have hIic_eq : derivWithin (M.pressure β) (Set.Iic h) h =
          derivWithin (M.pressure β) (Set.Iio h) h :=
        (hasDerivWithinAt_Iio_iff_Iic.mp hL_has).derivWithin (uniqueDiffWithinAt_Iic h)
      rw [hIic_eq]
      have htend_p : Tendsto (fun δ : ℝ => (M.pressure β h - M.pressure β (h - δ)) / δ)
          (𝓝[>] 0) (nhds (derivWithin (M.pressure β) (Set.Iio h) h)) := by
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hL_has
        rw [Set.sdiff_singleton_eq_self (Set.notMem_Iio.mpr le_rfl)] at hslope
        have hcomp : Tendsto (fun δ : ℝ => h - δ) (𝓝[>] 0) (𝓝[<] h) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h1 : Tendsto (fun δ : ℝ => h - δ) (𝓝 0) (nhds (h - 0)) :=
              (continuous_const.sub continuous_id).tendsto 0
            rw [sub_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with δ hδ
            exact Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hδ])
        have h1 := hslope.comp hcomp
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ0 : δ ≠ 0 := (Set.mem_Ioi.mp hδ).ne'
        simp only [Function.comp_def, slope_def_field]
        have hden : h - δ - h = -δ := by ring
        rw [hden]; field_simp [hδ0]; ring
      have htend_n : Tendsto (fun δ : ℝ => (∫ u in (h - δ)..h, C.idealMagnonDensity β u) / δ)
          (𝓝[>] 0) (nhds (C.idealMagnonDensity β h)) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hc := Metric.continuousWithinAt_iff.mp (hnsw_cont h (Set.mem_Ici.mpr hh.le)) (ε / 2) (by linarith)
        obtain ⟨r, hr_pos, hr⟩ := hc
        refine ⟨min r h, lt_min hr_pos hh, fun δ hδ_pos hδ_dist => ?_⟩
        have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ_pos
        have hδ_lt : δ < min r h := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_dist
          exact hδ_dist
        have hδ_lt_r : δ < r := lt_of_lt_of_le hδ_lt (min_le_left _ _)
        have hδ_lt_h : δ < h := lt_of_lt_of_le hδ_lt (min_le_right _ _)
        have hint_n : IntervalIntegrable (C.idealMagnonDensity β) volume (h - δ) h :=
          (hnsw_cont.mono (Set.uIcc_of_le (show h - δ ≤ h by linarith) ▸ fun u hu =>
            Set.mem_Ici.mpr (by linarith [hu.1]))).intervalIntegrable
        have hrew : (∫ u in (h - δ)..h, C.idealMagnonDensity β u) / δ - C.idealMagnonDensity β h =
            (∫ u in (h - δ)..h, (C.idealMagnonDensity β u - C.idealMagnonDensity β h)) / δ := by
          rw [intervalIntegral.integral_sub hint_n intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
          have : h - (h - δ) = δ := by ring
          rw [this]; field_simp [hδ0.ne']
        rw [Real.dist_eq, hrew, abs_div, abs_of_pos hδ0]
        have hbound : |∫ u in (h - δ)..h, (C.idealMagnonDensity β u - C.idealMagnonDensity β h)| ≤
            (ε / 2) * δ := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            (f := fun u => C.idealMagnonDensity β u - C.idealMagnonDensity β h)
            (a := h - δ) (b := h) fun u hu => by
              rw [Set.uIoc_of_le (by linarith)] at hu
              have hdist_u : dist u h < r := by
                rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
              have hlt := hr (Set.mem_Ici.mpr (by linarith [hu.1])) hdist_u
              rw [Real.dist_eq] at hlt
              exact hlt.le
          rw [Real.norm_eq_abs, show h - (h - δ) = δ by ring, abs_of_pos hδ0] at hnorm
          exact hnorm
        have hdiv : |∫ u in (h - δ)..h, (C.idealMagnonDensity β u - C.idealMagnonDensity β h)| / δ ≤ ε / 2 :=
          (div_le_iff₀ hδ0).mpr hbound
        linarith
      have hcomb_tend : Tendsto (fun δ : ℝ =>
          |((M.pressure β h - M.pressure β (h - δ)) / δ) -
            (C.spin - (∫ u in (h - δ)..h, C.idealMagnonDensity β u) / δ)|)
          (𝓝[>] 0) (nhds |derivWithin (M.pressure β) (Set.Iio h) h -
            (C.spin - C.idealMagnonDensity β h)|) :=
        (htend_p.sub (tendsto_const_nhds.sub htend_n)).abs
      have hrhs_tend : Tendsto (fun δ : ℝ =>
          C₁ * Real.exp (-β * (h - δ)) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d))
          (𝓝[>] 0) (nhds (C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d))) := by
        have hc : Continuous (fun δ : ℝ =>
            C₁ * Real.exp (-β * (h - δ)) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) := by fun_prop
        simpa [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hstep : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          |((M.pressure β h - M.pressure β (h - δ)) / δ) -
            (C.spin - (∫ u in (h - δ)..h, C.idealMagnonDensity β u) / δ)| ≤
          C₁ * Real.exp (-β * (h - δ)) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
        have hmem : Set.Ioo (0 : ℝ) h ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hh
        filter_upwards [hmem] with δ hδ
        have hδ0 : 0 < δ := hδ.1
        have hhδ : 0 ≤ h - δ := by linarith [hδ.2]
        have hm := hmaster β hβ (h - δ) h hhδ (by linarith)
        have hrew : ((M.pressure β h - M.pressure β (h - δ)) / δ) -
            (C.spin - (∫ u in (h - δ)..h, C.idealMagnonDensity β u) / δ) =
            ((M.pressure β h - M.pressure β (h - δ)) -
              (C.spin * (h - (h - δ)) - ∫ u in (h - δ)..h, C.idealMagnonDensity β u)) / δ := by
          field_simp [hδ0.ne']; ring
        rw [hrew, abs_div, abs_of_pos hδ0]
        have hexp_le : (Real.exp (-β * (h - δ)) - Real.exp (-β * h)) / (β * δ) ≤ Real.exp (-β * (h - δ)) := by
          have h1 : 1 - Real.exp (-β * δ) ≤ β * δ := by
            linarith [Real.add_one_le_exp (-β * δ)]
          have hfac : Real.exp (-β * (h - δ)) - Real.exp (-β * h) =
              Real.exp (-β * (h - δ)) * (1 - Real.exp (-β * δ)) := by
            rw [mul_sub (Real.exp (-β * (h - δ))), mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfac, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        have hdiv := div_le_div_of_nonneg_right hm hδ0.le
        calc |(M.pressure β h - M.pressure β (h - δ)) -
                (C.spin * (h - (h - δ)) - ∫ u in (h - δ)..h, C.idealMagnonDensity β u)| / δ
            ≤ C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) *
                ((Real.exp (-β * (h - δ)) - Real.exp (-β * h)) / (β * δ)) := by
              simpa [div_div, mul_div_assoc] using hdiv
          _ ≤ C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * Real.exp (-β * (h - δ)) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hβ0.le _))
          _ = C₁ * Real.exp (-β * (h - δ)) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by ring
      have hlim := le_of_tendsto_of_tendsto hcomb_tend hrhs_tend hstep
      have hrew_abs : |C.spin - derivWithin (M.pressure β) (Set.Iio h) h - C.idealMagnonDensity β h| =
          |derivWithin (M.pressure β) (Set.Iio h) h - (C.spin - C.idealMagnonDensity β h)| := by
        rw [← abs_neg]; congr 1; ring
      rwa [hrew_abs]
    -- Helper: free energy bound at any `h₀ ≥ 0` by sending `h₂ → ∞` in `hmaster`
    have hfree : ∀ h₀ ≥ 0,
        |M.freeEnergy β h₀ - C.idealFreeEnergy β h₀| ≤
          C₁ * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by
      intro h₀ hh₀
      have hton := (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.1 β h₀ hβ0 hh₀
      have hint_Ioi := hton.2.2.2.2.1
      have hval_Ioi := hton.2.2.2.2.2
      -- `M.pressure β h₂ - C.spin * h₂ → -C.e₀` as `h₂ → ∞`
      have htend_hf : Tendsto (fun h₂ : ℝ => M.pressure β h₂ - C.spin * h₂ + C.e₀) atTop (nhds 0) := by
        have hupper : Tendsto (fun h₂ : ℝ => (2 * C.spin / β) * Real.exp (-β * h₂)) atTop (nhds 0) := by
          have h1 : Tendsto (fun h₂ : ℝ => -β * h₂) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
          simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * C.spin / β)
        refine squeeze_zero' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun h₂ hh₂ =>
            (M.hp_high_field β hβ h₂ hh₂).1)
          (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun h₂ hh₂ =>
            (M.hp_high_field β hβ h₂ hh₂).2) hupper
      -- `∫ u in h₀..h₂, C.idealMagnonDensity β u → C.e₀ - C.spin * h₀ - C.idealFreeEnergy β h₀`
      have htend_int : Tendsto (fun h₂ : ℝ => ∫ u in h₀..h₂, C.idealMagnonDensity β u)
          atTop (nhds (C.e₀ - C.spin * h₀ - C.idealFreeEnergy β h₀)) := by
        rw [← hval_Ioi]
        exact intervalIntegral_tendsto_integral_Ioi h₀ hint_Ioi tendsto_id
      -- Combine LHS of `hmaster β hβ h₀ h₂`
      have htend_lhs : Tendsto (fun h₂ : ℝ =>
          |(M.pressure β h₂ - M.pressure β h₀) -
            (C.spin * (h₂ - h₀) - ∫ u in h₀..h₂, C.idealMagnonDensity β u)|)
          atTop (nhds |M.freeEnergy β h₀ - C.idealFreeEnergy β h₀|) := by
        have heq_f : (fun h₂ : ℝ =>
            (M.pressure β h₂ - M.pressure β h₀) -
              (C.spin * (h₂ - h₀) - ∫ u in h₀..h₂, C.idealMagnonDensity β u)) =
            fun h₂ => (M.pressure β h₂ - C.spin * h₂ + C.e₀) +
              (∫ u in h₀..h₂, C.idealMagnonDensity β u) -
              (M.pressure β h₀ - C.spin * h₀ + C.e₀) := funext fun h₂ => by ring
        have hlim_val : (0 : ℝ) + (C.e₀ - C.spin * h₀ - C.idealFreeEnergy β h₀) -
            (M.pressure β h₀ - C.spin * h₀ + C.e₀) =
            M.freeEnergy β h₀ - C.idealFreeEnergy β h₀ := by
          unfold ThermodynamicLeeYangModel.freeEnergy; ring
        rw [← hlim_val]
        refine ((htend_hf.add htend_int).sub tendsto_const_nhds).abs.congr fun h₂ => ?_
        congr 1
        exact (congr_fun heq_f h₂).symm
      have htend_rhs : Tendsto (fun h₂ : ℝ =>
          C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) *
            ((Real.exp (-β * h₀) - Real.exp (-β * h₂)) / β))
          atTop (nhds (C₁ * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d))) := by
        have hexp0 : Tendsto (fun h₂ : ℝ => Real.exp (-β * h₂)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        have h1 : Tendsto (fun h₂ : ℝ => (Real.exp (-β * h₀) - Real.exp (-β * h₂)) / β)
            atTop (nhds (Real.exp (-β * h₀) / β)) := by
          simpa [sub_zero] using (tendsto_const_nhds.sub hexp0).div_const β
        have h2 := h1.const_mul (C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d))
        have hpow : β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * β⁻¹ =
            β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hβ0]; congr 1; ring
        have heq_lim : C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * (Real.exp (-β * h₀) / β) =
            C₁ * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by
          calc C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * (Real.exp (-β * h₀) / β)
              = C₁ * Real.exp (-β * h₀) * (β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) * β⁻¹) := by ring
            _ = C₁ * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by rw [hpow]
        rwa [heq_lim] at h2
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (Filter.eventually_ge_atTop h₀ |>.mono fun h₂ hh₂ => hmaster β hβ h₀ h₂ hh₀ hh₂)
    exact ⟨fun h hh => ⟨hright h hh.le, hleft h hh⟩,
      by simpa [mul_zero, Real.exp_zero] using hright 0 le_rfl,
      hfree⟩
  -- Step 3: Prove Corollary 1.2 by applying `convex_internal_energy_engine` to `g b = b * M.pressure b 0`
  have hcor12 : ∃ C_u β₁ : ℝ, 0 < C_u ∧ M.β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
      let g : ℝ → ℝ := fun b => b * M.pressure b 0
      |(-derivWithin g (Set.Ici β) β) - C.e₀ -
        ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
      |(-derivWithin g (Set.Iic β) β) - C.e₀ -
        ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
        C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) := by
    obtain ⟨C₂', C₃, _, hC₃_pos, hpoly⟩ := (t04_gaussian_dispersion_and_ideal_magnon_asymptotics.1 d C).2.2
    have hpoly_zeta : ∀ s : ℝ, polylog s 1 = zetaReal s := fun s => by
      unfold polylog zetaReal; simp [one_div]
    let A₀ : ℝ := C.kappa * zetaReal (((d : ℝ) + 2) / 2)
    let A₁ : ℝ := C.kappa * C.quarticConst * zetaReal (((d : ℝ) + 4) / 2)
    have hσ_le1 : sigmaExp d ≤ 1 := by
      unfold sigmaExp
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr C.hd
      rw [div_le_one (by positivity)]; linarith
    have hasym : ∀ β ≥ M.β₀,
        |β * M.pressure β 0 - (-β * C.e₀ + A₀ * β ^ (-(d : ℝ) / 2) + A₁ * β ^ (-((d : ℝ) + 2) / 2))| ≤
          (C₁ + C₃) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
      intro β hβ
      have hβ1 : 1 ≤ β := le_trans (by norm_num) (le_trans M.hβ₀_pos hβ)
      have hβ0 : 0 < β := by linarith
      have hf1 := (hprop72 β hβ).2.2 0 le_rfl
      simp only [ThermodynamicLeeYangModel.freeEnergy, mul_zero, Real.exp_zero, mul_one] at hf1
      have hf2 := (hpoly β 0 hβ1 le_rfl).2
      simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, hpoly_zeta] at hf2
      have htri : |-M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) + A₁ * β ^ (-((d : ℝ) + 4) / 2)))| ≤
          C₁ * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) + C₃ * β ^ (-((d : ℝ) + 6) / 2) := by
        have hrew : -M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) + A₁ * β ^ (-((d : ℝ) + 4) / 2))) =
            (-M.pressure β 0 - C.idealFreeEnergy β 0) +
            (C.idealFreeEnergy β 0 - (C.e₀ - C.kappa * (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)))) := by
          dsimp only [A₀, A₁]; ring
        rw [hrew]
        exact (abs_add_le _ _).trans (add_le_add hf1 hf2)
      have hmul_b : |β * M.pressure β 0 - (-β * C.e₀ + A₀ * β ^ (-(d : ℝ) / 2) + A₁ * β ^ (-((d : ℝ) + 2) / 2))| =
          β * |-M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) + A₁ * β ^ (-((d : ℝ) + 4) / 2)))| := by
        rw [show β * |-M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) + A₁ * β ^ (-((d : ℝ) + 4) / 2)))| =
            |β| * |-M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) + A₁ * β ^ (-((d : ℝ) + 4) / 2)))| by
              rw [abs_of_pos hβ0], ← abs_mul, ← abs_neg]
        congr 1
        have hp1 : β * β ^ (-((d : ℝ) + 2) / 2) = β ^ (-(d : ℝ) / 2) := by
          nth_rw 1 [← Real.rpow_one β]
          rw [← Real.rpow_add hβ0]; congr 1; ring
        have hp2 : β * β ^ (-((d : ℝ) + 4) / 2) = β ^ (-((d : ℝ) + 2) / 2) := by
          nth_rw 1 [← Real.rpow_one β]
          rw [← Real.rpow_add hβ0]; congr 1; ring
        calc -(β * M.pressure β 0 - (-β * C.e₀ + A₀ * β ^ (-(d : ℝ) / 2) + A₁ * β ^ (-((d : ℝ) + 2) / 2)))
            = β * (-M.pressure β 0 - C.e₀) + A₀ * (β * β ^ (-((d : ℝ) + 2) / 2)) +
                A₁ * (β * β ^ (-((d : ℝ) + 4) / 2)) := by rw [hp1, hp2]; ring
          _ = β * (-M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) +
                A₁ * β ^ (-((d : ℝ) + 4) / 2)))) := by ring
      rw [hmul_b]
      have hbp1 : β * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) = β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
        nth_rw 1 [← Real.rpow_one β]
        rw [← Real.rpow_add hβ0]; congr 1; ring
      have hbp2 : β * β ^ (-((d : ℝ) + 6) / 2) ≤ β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
        have heq : β * β ^ (-((d : ℝ) + 6) / 2) = β ^ (-((d : ℝ) + 4) / 2) := by
          nth_rw 1 [← Real.rpow_one β]
          rw [← Real.rpow_add hβ0]; congr 1; ring
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      calc β * |-M.pressure β 0 - (C.e₀ - (A₀ * β ^ (-((d : ℝ) + 2) / 2) + A₁ * β ^ (-((d : ℝ) + 4) / 2)))|
          ≤ β * (C₁ * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) + C₃ * β ^ (-((d : ℝ) + 6) / 2)) :=
            mul_le_mul_of_nonneg_left htri hβ0.le
        _ = C₁ * (β * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d)) + C₃ * (β * β ^ (-((d : ℝ) + 6) / 2)) := by ring
        _ ≤ C₁ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) + C₃ * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) :=
            add_le_add (by rw [hbp1]) (mul_le_mul_of_nonneg_left hbp2 hC₃_pos.le)
        _ = (C₁ + C₃) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by ring
    obtain ⟨C_u, β₁, hC_u_pos, hβ₁_ge, hres⟩ :=
      convex_internal_energy_engine d C.e₀ A₀ A₁ (C₁ + C₃) M.β₀ (fun b => b * M.pressure b 0)
        C.hd (by positivity) (by linarith [M.hβ₀_pos]) M.hp_convex_beta hasym
    refine ⟨C_u, β₁, hC_u_pos, hβ₁_ge, fun β hβ => ?_⟩
    simpa only [A₀, mul_assoc] using hres β hβ
  exact ⟨⟨C₁, hC₁_pos, hprop72⟩, hcor12⟩

theorem t05_thermodynamic_integration_and_internal_energy :
    (∀ (ι : Type) [Fintype ι] (a : ι → ℕ) (M : ℕ) (z : ℝ),
      (∀ c, 1 ≤ a c) → (∑ c, a c = M) → 0 ≤ z → z ≤ 1 →
      1 ≤ ∏ c, (1 + z ^ (a c)) ∧
      ∏ c, (1 + z ^ (a c)) ≤ (1 + z) ^ M ∧
      Real.log (∏ c, (1 + z ^ (a c))) ≤ (M : ℝ) * z) ∧
    (∀ (d : ℕ) (e₀ A₀ A₁ C_err β₀ : ℝ) (g : ℝ → ℝ),
      3 ≤ d → 0 < C_err → 1 ≤ β₀ →
      ConvexOn ℝ (Set.Ioi (0 : ℝ)) g →
      (∀ β ≥ β₀,
        |g β - (-β * e₀ + A₀ * β ^ (-(d : ℝ) / 2) + A₁ * β ^ (-((d : ℝ) + 2) / 2))| ≤
          C_err * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) →
      ∃ C_u β₁ : ℝ, 0 < C_u ∧ β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
        |(-derivWithin g (Set.Ici β) β) - e₀ -
          ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
        |(-derivWithin g (Set.Iic β) β) - e₀ -
          ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : ThermodynamicLeeYangModel d C),
      (∃ C_lin : ℝ, 0 < C_lin ∧ ∀ β ≥ M.β₀,
        (∀ h > 0,
          |C.spin - derivWithin (M.pressure β) (Set.Ici h) h - C.idealMagnonDensity β h| ≤
            C_lin * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
          |C.spin - derivWithin (M.pressure β) (Set.Iic h) h - C.idealMagnonDensity β h| ≤
            C_lin * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) ∧
        |C.spin - derivWithin (M.pressure β) (Set.Ici 0) 0 - C.idealMagnonDensity β 0| ≤
          C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
        (∀ h₀ ≥ 0,
          |M.freeEnergy β h₀ - C.idealFreeEnergy β h₀| ≤
            C_lin * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d))) ∧
      (∃ C_u β₁ : ℝ, 0 < C_u ∧ M.β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
        let g : ℝ → ℝ := fun b => b * M.pressure b 0
        |(-derivWithin g (Set.Ici β) β) - C.e₀ -
          ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
        |(-derivWithin g (Set.Iic β) β) - C.e₀ -
          ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2))) :=
  ⟨fun ι _ a M z ha hM hz0 hz1 => cycle_product_high_field_sandwich ι a M z ha hM hz0 hz1,
   fun d e₀ A₀ A₁ C_err β₀ g hd hC hβ₀ hconv hasym =>
     convex_internal_energy_engine d e₀ A₀ A₁ C_err β₀ g hd hC hβ₀ hconv hasym,
   fun d C M => thermodynamic_integration_and_cor12 d C M⟩

end HeisenbergFerromagnet
