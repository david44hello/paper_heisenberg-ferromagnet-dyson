-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LaterPeriods
public import HeisenbergDyson.Cutoff

@[expose] public section

/-!
# The free profile, cut off, on the infinite lattice

`smoothPart` is the part of the profile that comes from the later periods, `pointPart` the part that
starts at the slot `(0, a₀)`. Both are multiplied by a cutoff on the scale `R`. The estimates are those
of Lemma 4.1 and of the commutator with the cutoff, (4.12).
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet

namespace HeisenbergDyson.Heat

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- The generator of the walk on the sites. -/
def siteGen (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) : ℝ :=
  C.spin * ∑ v ∈ C.support, C.J v * (f (y + v) - f y)

/-- The part of the profile from the later periods, at the time `s`. -/
def smoothPart (β z c s : ℝ) (y : Fin d → ℤ) : ℝ := c / C.S_twice * later C β z s y

/-- The kernel part of the profile that starts at one slot of the origin, at the time `s`. -/
def pointPart (c s : ℝ) (y : Fin d → ℤ) : ℝ := c / C.S_twice * siteKernel C s y

/-- The size of the kernel part on the scale `a = √(1 + s)`, with `j` differences. -/
def pointSize (d j : ℕ) (s : ℝ) (y : Fin d → ℤ) : ℝ :=
  (1 + s) ^ (-((d : ℝ) + j) / 2) * decay s y

/-- What is known of a cutoff on the scale `R`, with the constant `K₀`. -/
structure Cut (K₀ R : ℝ) (χ : (Fin d → ℤ) → ℝ) : Prop where
  unit : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1
  one : ∀ y, ‖y‖ ≤ R / 2 → χ y = 1
  zero : ∀ y, R ≤ ‖y‖ → χ y = 0
  first : ∀ y v, |χ (y + v) - χ y| ≤ K₀ * ‖v‖ / R
  second : ∀ y v, |χ (y + v) + χ (y - v) - 2 * χ y| ≤ K₀ * ‖v‖ ^ 2 / R ^ 2

private lemma int_cast_nat_real (n : ℕ) : ((n : ℤ) : ℝ) = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, ih, Nat.cast_add, Nat.cast_one]

private lemma int_abs_eq_natAbs (a : ℤ) : |(a : ℝ)| = (a.natAbs : ℝ) := by
  rcases le_total 0 a with h | h
  · have h1 : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg h
    have h2 : (a : ℝ) = (a.natAbs : ℝ) :=
      calc (a : ℝ) = (((a.natAbs : ℕ) : ℤ) : ℝ) := by rw [h1]
        _ = (a.natAbs : ℝ) := int_cast_nat_real a.natAbs
    rw [h2, abs_of_nonneg (Nat.cast_nonneg a.natAbs)]
  · have h1 : (((-a).natAbs : ℕ) : ℤ) = -a := Int.natAbs_of_nonneg (neg_nonneg.mpr h)
    rw [Int.natAbs_neg] at h1
    have h3 : (a.natAbs : ℝ) = -(a : ℝ) :=
      calc (a.natAbs : ℝ) = (((a.natAbs : ℕ) : ℤ) : ℝ) := (int_cast_nat_real a.natAbs).symm
        _ = ((-a : ℤ) : ℝ) := by rw [h1]
        _ = -(a : ℝ) := by simp
    have h2 : (a : ℝ) = -(a.natAbs : ℝ) := by linarith
    rw [h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg a.natAbs)]

private lemma norm_le_range {v : Fin d → ℤ} (hv : v ∈ C.support) :
    ‖v‖ ≤ (C.range : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg C.range)]
  intro j
  have hnat : (v j).natAbs ≤ C.range := by
    calc (v j).natAbs
        ≤ Finset.univ.sup (fun i : Fin d => (v i).natAbs) :=
          Finset.le_sup (f := fun i : Fin d => (v i).natAbs) (Finset.mem_univ j)
      _ ≤ C.range :=
          Finset.le_sup (f := fun w : Fin d → ℤ => Finset.univ.sup fun i => (w i).natAbs) hv
  rw [Int.norm_eq_abs, int_abs_eq_natAbs]
  exact Nat.cast_le.mpr hnat

private lemma mem_support_neg {v : Fin d → ℤ} (hv : v ∈ C.support) : -v ∈ C.support := by
  rw [C.hJ_support, C.hJ_symm, ← C.hJ_support]
  exact hv

private lemma sum_support_neg (f : (Fin d → ℤ) → ℝ) :
    (∑ v ∈ C.support, f (-v)) = ∑ v ∈ C.support, f v := by
  refine Finset.sum_equiv (Equiv.neg (Fin d → ℤ)) ?_ ?_
  · intro v
    simp only [Equiv.neg_apply, C.hJ_support, C.hJ_symm]
  · intro v _
    rfl

private lemma wSite_pos : 0 < C.wSite := by
  obtain ⟨v, hv⟩ := C.support_nonempty
  exact lt_of_lt_of_le ((C.hJ_support v).mp hv)
    (Finset.single_le_sum (fun u _ => C.hJ_nonneg u) hv)

private lemma coeff_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ c / (C.S_twice : ℝ) :=
  div_nonneg hc (by exact_mod_cast C.hS_pos.le)

private lemma coeff_le_one {c : ℝ} (hc1 : c ≤ 1) : c / (C.S_twice : ℝ) ≤ 1 := by
  have hS1 : (1 : ℝ) ≤ (C.S_twice : ℝ) := by exact_mod_cast C.hS_pos
  have hS_pos : (0 : ℝ) < (C.S_twice : ℝ) := by linarith
  exact (div_le_one hS_pos).mpr (le_trans hc1 hS1)

private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le a (-b)).trans_eq (by rw [abs_neg])

private lemma cut_first_le {K₀ R : ℝ} (hR : 0 < R) {χ : (Fin d → ℤ) → ℝ} (hχ : Cut K₀ R χ)
    (y : Fin d → ℤ) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    |χ (y + v) - χ y| ≤ |K₀| * (C.range : ℝ) / R := by
  calc |χ (y + v) - χ y|
      ≤ K₀ * ‖v‖ / R := hχ.first y v
    _ ≤ |K₀| * ‖v‖ / R := by
        refine div_le_div_of_nonneg_right ?_ hR.le
        exact mul_le_mul_of_nonneg_right (le_abs_self K₀) (norm_nonneg v)
    _ ≤ |K₀| * (C.range : ℝ) / R := by
        refine div_le_div_of_nonneg_right ?_ hR.le
        exact mul_le_mul_of_nonneg_left (norm_le_range C hv) (abs_nonneg K₀)

private lemma cut_first_neg_le {K₀ R : ℝ} (hR : 0 < R) {χ : (Fin d → ℤ) → ℝ} (hχ : Cut K₀ R χ)
    (y : Fin d → ℤ) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    |χ (y - v) - χ y| ≤ |K₀| * (C.range : ℝ) / R := by
  rw [sub_eq_add_neg]
  exact cut_first_le C hR hχ y (mem_support_neg C hv)

private lemma cut_second_le {K₀ R : ℝ} (hR : 0 < R) {χ : (Fin d → ℤ) → ℝ} (hχ : Cut K₀ R χ)
    (y : Fin d → ℤ) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    |χ (y + v) + χ (y - v) - 2 * χ y| ≤ |K₀| * (C.range : ℝ) ^ 2 / R ^ 2 := by
  calc |χ (y + v) + χ (y - v) - 2 * χ y|
      ≤ K₀ * ‖v‖ ^ 2 / R ^ 2 := hχ.second y v
    _ ≤ |K₀| * ‖v‖ ^ 2 / R ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self K₀) (sq_nonneg _)
    _ ≤ |K₀| * (C.range : ℝ) ^ 2 / R ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg v) (norm_le_range C hv) 2) (abs_nonneg K₀)

private lemma siteGen_smul (a : ℝ) (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    siteGen C (fun x => a * f x) y = a * siteGen C f y := by
  simp only [siteGen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

private lemma siteGen_symm (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    siteGen C f y =
      (C.spin / 2) * ∑ v ∈ C.support, C.J v * (f (y + v) + f (y - v) - 2 * f y) := by
  have hneg :
      (∑ v ∈ C.support, C.J v * (f (y - v) - f y)) =
        ∑ v ∈ C.support, C.J v * (f (y + v) - f y) := by
    rw [← sum_support_neg C (fun v => C.J v * (f (y + v) - f y))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [C.hJ_symm, ← sub_eq_add_neg y v]
  have hsum :
      (∑ v ∈ C.support, C.J v * (f (y + v) + f (y - v) - 2 * f y)) =
        2 * ∑ v ∈ C.support, C.J v * (f (y + v) - f y) := by
    calc (∑ v ∈ C.support, C.J v * (f (y + v) + f (y - v) - 2 * f y))
        = ∑ v ∈ C.support, (C.J v * (f (y + v) - f y) + C.J v * (f (y - v) - f y)) := by
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ v ∈ C.support, C.J v * (f (y + v) - f y)) +
            ∑ v ∈ C.support, C.J v * (f (y - v) - f y) := Finset.sum_add_distrib
      _ = 2 * ∑ v ∈ C.support, C.J v * (f (y + v) - f y) := by rw [hneg]; ring
  rw [siteGen, hsum]
  ring

private lemma siteGen_commutator_eq (χ f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    siteGen C (fun x => χ x * f x) y - χ y * siteGen C f y =
      C.spin * ∑ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v)) := by
  simp only [siteGen, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

private lemma siteGen_commutator_symm (χ f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    siteGen C (fun x => χ x * f x) y - χ y * siteGen C f y =
      (C.spin / 2) * ∑ v ∈ C.support, C.J v *
        ((χ (y + v) + χ (y - v) - 2 * χ y) * f y +
          (χ (y + v) - χ y) * (f (y + v) - f y) +
          (χ (y - v) - χ y) * (f (y - v) - f y)) := by
  rw [siteGen_commutator_eq]
  have hneg :
      (∑ v ∈ C.support, C.J v * ((χ (y - v) - χ y) * f (y - v))) =
        ∑ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v)) := by
    rw [← sum_support_neg C (fun v => C.J v * ((χ (y + v) - χ y) * f (y + v)))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [C.hJ_symm, ← sub_eq_add_neg y v]
  have hsum :
      (∑ v ∈ C.support, C.J v *
        ((χ (y + v) + χ (y - v) - 2 * χ y) * f y +
          (χ (y + v) - χ y) * (f (y + v) - f y) +
          (χ (y - v) - χ y) * (f (y - v) - f y))) =
        2 * ∑ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v)) := by
    calc (∑ v ∈ C.support, C.J v *
            ((χ (y + v) + χ (y - v) - 2 * χ y) * f y +
              (χ (y + v) - χ y) * (f (y + v) - f y) +
              (χ (y - v) - χ y) * (f (y - v) - f y)))
        = ∑ v ∈ C.support,
            (C.J v * ((χ (y + v) - χ y) * f (y + v)) +
              C.J v * ((χ (y - v) - χ y) * f (y - v))) := by
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v))) +
            ∑ v ∈ C.support, C.J v * ((χ (y - v) - χ y) * f (y - v)) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v)) := by
          rw [hneg]; ring
  rw [hsum]
  ring

private lemma siteGen_commutator_eq_zero_of_gt {K₀ R : ℝ} {χ f : (Fin d → ℤ) → ℝ}
    (hχ : Cut K₀ R χ) {y : Fin d → ℤ} (hy : R + (C.range : ℝ) < ‖y‖) :
    siteGen C (fun x => χ x * f x) y - χ y * siteGen C f y = 0 := by
  rw [siteGen_commutator_eq]
  have h0 : ∀ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v)) = 0 := by
    intro v hv
    have hv_le : ‖v‖ ≤ (C.range : ℝ) := norm_le_range C hv
    have hy_ge : R ≤ ‖y‖ := by
      have : (0 : ℝ) ≤ (C.range : ℝ) := Nat.cast_nonneg _
      linarith
    have hyv_ge : R ≤ ‖y + v‖ := by
      have htri : ‖y‖ ≤ ‖y + v‖ + ‖v‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (y + v) v
      linarith
    rw [hχ.zero y hy_ge, hχ.zero (y + v) hyv_ge]
    ring
  rw [Finset.sum_eq_zero h0, mul_zero]

private lemma siteGen_commutator_eq_zero_of_lt {K₀ R : ℝ} {χ f : (Fin d → ℤ) → ℝ}
    (hχ : Cut K₀ R χ) {y : Fin d → ℤ} (hy : ‖y‖ + (C.range : ℝ) < R / 2) :
    siteGen C (fun x => χ x * f x) y - χ y * siteGen C f y = 0 := by
  rw [siteGen_commutator_eq]
  have h0 : ∀ v ∈ C.support, C.J v * ((χ (y + v) - χ y) * f (y + v)) = 0 := by
    intro v hv
    have hv_le : ‖v‖ ≤ (C.range : ℝ) := norm_le_range C hv
    have hy_le : ‖y‖ ≤ R / 2 := by
      have : (0 : ℝ) ≤ (C.range : ℝ) := Nat.cast_nonneg _
      linarith
    have hyv_le : ‖y + v‖ ≤ R / 2 := by
      have htri : ‖y + v‖ ≤ ‖y‖ + ‖v‖ := norm_add_le y v
      linarith
    rw [hχ.one y hy_le, hχ.one (y + v) hyv_le]
    ring
  rw [Finset.sum_eq_zero h0, mul_zero]

private lemma siteGen_sub_abs_le {g₁ g₂ : (Fin d → ℤ) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, |g₁ x - g₂ x| ≤ B) (y : Fin d → ℤ) :
    |siteGen C g₁ y - siteGen C g₂ y| ≤ 2 * C.spin * C.wSite * B := by
  have heq : siteGen C g₁ y - siteGen C g₂ y =
      C.spin * ∑ v ∈ C.support, C.J v * ((g₁ (y + v) - g₂ (y + v)) - (g₁ y - g₂ y)) := by
    simp only [siteGen, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [heq, abs_mul, abs_of_pos C.spin_pos]
  calc C.spin * |∑ v ∈ C.support, C.J v * ((g₁ (y + v) - g₂ (y + v)) - (g₁ y - g₂ y))|
      ≤ C.spin * ∑ v ∈ C.support, |C.J v * ((g₁ (y + v) - g₂ (y + v)) - (g₁ y - g₂ y))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) C.spin_pos.le
    _ ≤ C.spin * ∑ v ∈ C.support, C.J v * (2 * B) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) C.spin_pos.le
        rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
        refine mul_le_mul_of_nonneg_left ?_ (C.hJ_nonneg v)
        have h1 := hg (y + v)
        have h2 := hg y
        have h3 := abs_sub_le_abs_add_abs (g₁ (y + v) - g₂ (y + v)) (g₁ y - g₂ y)
        linarith
    _ = 2 * C.spin * C.wSite * B := by
        rw [← Finset.sum_mul]
        simp only [FiniteRangeCoupling.wSite]
        ring

private lemma siteGen_abs_le {g : (Fin d → ℤ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x, |g x| ≤ M) (y : Fin d → ℤ) :
    |siteGen C g y| ≤ 2 * C.spin * C.wSite * M := by
  have h0 : siteGen C (fun _ => 0) y = 0 := by simp [siteGen]
  have h := siteGen_sub_abs_le C hM (g₁ := g) (g₂ := fun _ => 0)
    (fun x => by simpa using hg x) y
  simpa [h0] using h

private lemma mvt_abs_sub_le_of_le {g g' : ℝ → ℝ} {a b u v L : ℝ}
    (hL : 0 ≤ L) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Set.Ioo u v, |g' t| ≤ L) :
    |g v - g u| ≤ L * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hsub_cc : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hsub_oo : Set.Ioo u v ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (hcont.mono hsub_cc) (fun t ht => hderiv t (hsub_oo ht))
    have hvu_pos : 0 < v - u := sub_pos.mpr hlt
    have heq : g v - g u = g' c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hvu_pos.ne']
    rw [heq, abs_mul, abs_of_pos hvu_pos]
    exact mul_le_mul_of_nonneg_right (hbound c hc) hvu_pos.le

private lemma mvt_abs_sub_le {g g' : ℝ → ℝ} {a b u v L : ℝ}
    (hL : 0 ≤ L) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Set.Ioo (min u v) (max u v), |g' t| ≤ L) :
    |g v - g u| ≤ L * |v - u| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine mvt_abs_sub_le_of_le hL hu hv h hcont hderiv ?_
    intro t ht
    exact hbound t ⟨by rw [min_eq_left h]; exact ht.1, by rw [max_eq_right h]; exact ht.2⟩
  · rw [abs_sub_comm (g v) (g u), abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr h)]
    refine mvt_abs_sub_le_of_le hL hv hu h hcont hderiv ?_
    intro t ht
    exact hbound t ⟨by rw [min_eq_right h]; exact ht.1, by rw [max_eq_left h]; exact ht.2⟩

private lemma heat_taylor {f : ℝ → (Fin d → ℤ) → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ∀ y, ContinuousOn (fun u => f u y) (Set.Icc a b))
    (hf_deriv : ∀ u ∈ Set.Ioo a b, ∀ y, HasDerivAt (fun t => f t y) (siteGen C (f u) y) u)
    (hf_bound : ∀ u ∈ Set.Icc a b, ∀ y, |f u y| ≤ M)
    {s s' : ℝ} (hs : s ∈ Set.Icc a b) (hs' : s' ∈ Set.Icc a b) (y : Fin d → ℤ) :
    |f s' y - f s y - (s' - s) * siteGen C (f s) y| ≤
      (2 * C.spin * C.wSite) ^ 2 * M * (s' - s) ^ 2 := by
  have hL_nn : 0 ≤ 2 * C.spin * C.wSite * M := by
    have := C.spin_pos; have := wSite_pos C; positivity
  have hlip : ∀ u ∈ Set.Icc a b, ∀ x, |f u x - f s x| ≤ (2 * C.spin * C.wSite * M) * |u - s| := by
    intro u hu x
    refine mvt_abs_sub_le hL_nn hs hu (hf_cont x) (fun t ht => hf_deriv t ht x) ?_
    intro t ht
    have ht_cc : t ∈ Set.Icc a b :=
      ⟨le_trans (le_min hs.1 hu.1) ht.1.le, le_trans ht.2.le (max_le hs.2 hu.2)⟩
    exact siteGen_abs_le C hM (hf_bound t ht_cc) x
  let g : ℝ → ℝ := fun u => f u y - u * siteGen C (f s) y
  let g' : ℝ → ℝ := fun u => siteGen C (f u) y - siteGen C (f s) y
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (hf_cont y).sub (continuousOn_id.mul continuousOn_const)
  have hg_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt g (g' u) u := by
    intro u hu
    have h1 := hf_deriv u hu y
    have h2 : HasDerivAt (fun t : ℝ => t * siteGen C (f s) y) (siteGen C (f s) y) u := by
      simpa using (hasDerivAt_id u).mul_const (siteGen C (f s) y)
    exact h1.sub h2
  have hL2_nn : 0 ≤ (2 * C.spin * C.wSite) ^ 2 * M * |s' - s| := by
    have := C.spin_pos; have := wSite_pos C; positivity
  have hg_bound : ∀ u ∈ Set.Ioo (min s s') (max s s'),
      |g' u| ≤ (2 * C.spin * C.wSite) ^ 2 * M * |s' - s| := by
    intro u hu
    have hu_cc : u ∈ Set.Icc a b :=
      ⟨le_trans (le_min hs.1 hs'.1) hu.1.le, le_trans hu.2.le (max_le hs.2 hs'.2)⟩
    have hus : |u - s| ≤ |s' - s| := by
      rw [abs_le]
      rcases le_total s s' with hss' | hss'
      · rw [min_eq_left hss', max_eq_right hss'] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hss')]
        constructor <;> linarith [hu.1, hu.2]
      · rw [min_eq_right hss', max_eq_left hss'] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hss')]
        constructor <;> linarith [hu.1, hu.2]
    have hB : ∀ x, |f u x - f s x| ≤ (2 * C.spin * C.wSite * M) * |s' - s| := fun x =>
      le_trans (hlip u hu_cc x) (mul_le_mul_of_nonneg_left hus hL_nn)
    have hsub := siteGen_sub_abs_le C (mul_nonneg hL_nn (abs_nonneg _)) hB y
    calc |g' u| = |siteGen C (f u) y - siteGen C (f s) y| := rfl
      _ ≤ 2 * C.spin * C.wSite * (2 * C.spin * C.wSite * M * |s' - s|) := hsub
      _ = (2 * C.spin * C.wSite) ^ 2 * M * |s' - s| := by ring
  have hmvt := mvt_abs_sub_le hL2_nn hs hs' hg_cont hg_deriv hg_bound
  have hg_eq : g s' - g s = f s' y - f s y - (s' - s) * siteGen C (f s) y := by
    simp only [g]; ring
  rw [hg_eq] at hmvt
  calc |f s' y - f s y - (s' - s) * siteGen C (f s) y|
      ≤ (2 * C.spin * C.wSite) ^ 2 * M * |s' - s| * |s' - s| := hmvt
    _ = (2 * C.spin * C.wSite) ^ 2 * M * |s' - s| ^ 2 := by ring
    _ = (2 * C.spin * C.wSite) ^ 2 * M * (s' - s) ^ 2 := by rw [sq_abs]

section IntegralHelpers
open MeasureTheory

private lemma continuous_dispersion : Continuous C.dispersion := by
  unfold FiniteRangeCoupling.dispersion
  refine continuous_const.mul (continuous_finset_sum _ fun v _ => continuous_const.mul ?_)
  refine continuous_const.sub (Real.continuous_cos.comp ?_)
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const

private lemma continuous_siteKernel_integrand (t : ℝ) (y : Fin d → ℤ) :
    Continuous (fun k : Fin d → ℝ =>
      Real.exp (-t * C.dispersion k) * Real.cos (∑ j : Fin d, k j * (y j : ℝ))) := by
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_dispersion C))).mul ?_
  exact Real.continuous_cos.comp
    (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const)

private lemma isCompact_brillouinZone : IsCompact (brillouinZone d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma integrableOn_brillouinZone_of_cont {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (brillouinZone d) :=
  hf.continuousOn.integrableOn_compact isCompact_brillouinZone

private lemma siteKernel_le_origin_of_le (t' t : ℝ) (ht't : t' ≤ t) (y : Fin d → ℤ) :
    siteKernel C t y ≤ siteKernel C t' 0 := by
  simp only [siteKernel]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono
    (integrableOn_brillouinZone_of_cont (continuous_siteKernel_integrand C t y))
    (integrableOn_brillouinZone_of_cont (continuous_siteKernel_integrand C t' 0)) ?_
  intro k
  dsimp only
  have hcos0 : Real.cos (∑ j : Fin d, k j * ((0 : Fin d → ℤ) j : ℝ)) = 1 := by simp
  rw [hcos0, mul_one]
  have hexp : Real.exp (-t * C.dispersion k) ≤ Real.exp (-t' * C.dispersion k) := by
    apply Real.exp_le_exp.mpr
    nlinarith [C.dispersion_nonneg k]
  calc Real.exp (-t * C.dispersion k) * Real.cos (∑ j : Fin d, k j * (y j : ℝ))
      ≤ Real.exp (-t * C.dispersion k) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_nonneg _)
    _ = Real.exp (-t * C.dispersion k) := mul_one _
    _ ≤ Real.exp (-t' * C.dispersion k) := hexp

private lemma siteKernel_le_one {s : ℝ} (hs : 0 ≤ s) (y : Fin d → ℤ) :
    siteKernel C s y ≤ 1 := by
  have h := siteKernel_le_origin_of_le C 0 s hs y
  simpa [siteKernel_zero] using h

include C in
private lemma integral_brillouinZone_cos_eq_zero {v : Fin d → ℤ} (hv : v ≠ 0) :
    (∫ k in brillouinZone d, Real.cos (∑ j : Fin d, k j * (v j : ℝ))) = 0 := by
  have h0 := siteKernel_zero C v
  rw [if_neg hv, siteKernel] at h0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h0
  have hpi : 0 < ((2 * Real.pi) ^ d)⁻¹ := by positivity
  exact (mul_eq_zero.mp h0).resolve_left hpi.ne'

include C in
private lemma inv_two_pi_mul_integral_one :
    ((2 * Real.pi) ^ d)⁻¹ * (∫ _k in brillouinZone d, (1 : ℝ)) = 1 := by
  have h0 := siteKernel_zero C 0
  rw [if_pos rfl, siteKernel] at h0
  simpa using h0

private lemma exp_neg_le_siteKernel_origin (s : ℝ) :
    Real.exp (-(s * (C.spin * C.wSite))) ≤ siteKernel C s 0 := by
  let X : (Fin d → ℝ) → ℝ := fun k =>
    s * C.spin * ∑ v ∈ C.support, C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ))
  have hX_cont : Continuous X := by
    refine continuous_const.mul (continuous_finset_sum _ fun v _ => continuous_const.mul ?_)
    exact Real.continuous_cos.comp
      (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const)
  have hdisp : ∀ k, -s * C.dispersion k = -(s * (C.spin * C.wSite)) + X k := by
    intro k
    simp only [FiniteRangeCoupling.dispersion, FiniteRangeCoupling.wSite, X]
    have hsplit : (∑ v ∈ C.support, C.J v * (1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ)))) =
        (∑ v ∈ C.support, C.J v) -
          ∑ v ∈ C.support, C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    ring
  have hX_int : (∫ k in brillouinZone d, X k) = 0 := by
    simp only [X]
    have hint : ∀ v ∈ C.support,
        IntegrableOn (fun k : Fin d → ℝ => C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ)))
          (brillouinZone d) := fun v _ =>
      integrableOn_brillouinZone_of_cont <| by
        refine continuous_const.mul (Real.continuous_cos.comp ?_)
        exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
    rw [integral_const_mul, integral_finset_sum C.support hint]
    have hzero : ∀ v ∈ C.support,
        (∫ k in brillouinZone d, C.J v * Real.cos (∑ j : Fin d, k j * (v j : ℝ))) = 0 := by
      intro v hv
      have hv0 : v ≠ 0 := by
        intro h
        subst h
        have hpos := (C.hJ_support 0).mp hv
        linarith [C.hJ_zero]
      rw [integral_const_mul, integral_brillouinZone_cos_eq_zero C hv0, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hmono :
      (∫ k in brillouinZone d, Real.exp (-(s * (C.spin * C.wSite))) * (X k + 1)) ≤
        ∫ k in brillouinZone d,
          Real.exp (-s * C.dispersion k) *
            Real.cos (∑ j : Fin d, k j * ((0 : Fin d → ℤ) j : ℝ)) := by
    refine integral_mono
      (integrableOn_brillouinZone_of_cont (continuous_const.mul (hX_cont.add continuous_const)))
      (integrableOn_brillouinZone_of_cont (continuous_siteKernel_integrand C s 0)) ?_
    intro k
    dsimp only
    have hcos0 : Real.cos (∑ j : Fin d, k j * ((0 : Fin d → ℤ) j : ℝ)) = 1 := by simp
    rw [hcos0, mul_one, hdisp k, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X k)) (Real.exp_nonneg _)
  have hlhs :
      (∫ k in brillouinZone d, Real.exp (-(s * (C.spin * C.wSite))) * (X k + 1)) =
        Real.exp (-(s * (C.spin * C.wSite))) * (∫ _k in brillouinZone d, (1 : ℝ)) := by
    rw [integral_const_mul,
      integral_add
        (integrableOn_brillouinZone_of_cont hX_cont)
        (integrableOn_brillouinZone_of_cont continuous_const),
      hX_int, zero_add]
  rw [hlhs] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹)
  calc Real.exp (-(s * (C.spin * C.wSite)))
      = Real.exp (-(s * (C.spin * C.wSite))) *
          (((2 * Real.pi) ^ d)⁻¹ * ∫ _k in brillouinZone d, (1 : ℝ)) := by
        rw [inv_two_pi_mul_integral_one C, mul_one]
    _ = ((2 * Real.pi) ^ d)⁻¹ *
          (Real.exp (-(s * (C.spin * C.wSite))) * ∫ _k in brillouinZone d, (1 : ℝ)) := by ring
    _ ≤ siteKernel C s 0 := hmul

end IntegralHelpers

private lemma pow_mul_exp_neg_le (m : ℕ) (hm : 1 ≤ m) {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 + x) ^ m * Real.exp (-(α * x)) ≤ (max 1 ((m : ℝ) / α)) ^ m := by
  set B : ℝ := max 1 ((m : ℝ) / α)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBm : (m : ℝ) / α ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith
  have h1 : 1 + x ≤ B * (α * x / (m : ℝ) + 1) := by
    have hmul : ((m : ℝ) / α) * (α * x / (m : ℝ)) = x := by
      calc ((m : ℝ) / α) * (α * x / (m : ℝ))
          = ((m : ℝ) * (α * x)) / (α * (m : ℝ)) := div_mul_div_comm _ _ _ _
        _ = (α * (m : ℝ) * x) / (α * (m : ℝ)) := by ring
        _ = x := mul_div_cancel_left₀ x (mul_ne_zero hα.ne' hm_pos.ne')
    have hx_le : x ≤ B * (α * x / (m : ℝ)) := by
      calc x = ((m : ℝ) / α) * (α * x / (m : ℝ)) := hmul.symm
        _ ≤ B * (α * x / (m : ℝ)) := mul_le_mul_of_nonneg_right hBm (by positivity)
    linarith
  have h2 : α * x / (m : ℝ) + 1 ≤ Real.exp (α * x / (m : ℝ)) :=
    Real.add_one_le_exp _
  have h3 : (1 + x) ^ m ≤ B ^ m * Real.exp (α * x) := by
    calc (1 + x) ^ m
        ≤ (B * (α * x / (m : ℝ) + 1)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
      _ = B ^ m * (α * x / (m : ℝ) + 1) ^ m := mul_pow _ _ _
      _ ≤ B ^ m * (Real.exp (α * x / (m : ℝ))) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 m) (by positivity)
      _ = B ^ m * Real.exp ((m : ℝ) * (α * x / (m : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = B ^ m * Real.exp (α * x) := by
            rw [mul_div_cancel₀ (α * x) hm_pos.ne']
  calc (1 + x) ^ m * Real.exp (-(α * x))
      ≤ (B ^ m * Real.exp (α * x)) * Real.exp (-(α * x)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = B ^ m * (Real.exp (α * x) * Real.exp (-(α * x))) := by ring
    _ = B ^ m := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma exp_decay_rpow_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 ≤ s →
      Real.exp (-(s * (C.spin * C.wSite))) ≤ K * (1 + s) ^ (-((d : ℝ) + 2) / 2) := by
  let α : ℝ := C.spin * C.wSite
  have hα : 0 < α := mul_pos C.spin_pos (wSite_pos C)
  let m : ℕ := d + 2
  have hm : 1 ≤ m := by omega
  let B : ℝ := max 1 ((m : ℝ) / α)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B ^ m, by positivity, ?_⟩
  intro s hs
  have h1s : 0 < 1 + s := by linarith
  have hmain := pow_mul_exp_neg_le m hm hα hs
  have hpow_le : (1 + s) ^ (((d : ℝ) + 2) / 2) ≤ (1 + s) ^ m := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hm_cast : (m : ℝ) = (d : ℝ) + 2 := by dsimp [m]; push_cast; ring
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hprod : (1 + s) ^ (((d : ℝ) + 2) / 2) * Real.exp (-(s * α)) ≤ B ^ m := by
    calc (1 + s) ^ (((d : ℝ) + 2) / 2) * Real.exp (-(s * α))
        ≤ (1 + s) ^ m * Real.exp (-(s * α)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
      _ = (1 + s) ^ m * Real.exp (-(α * s)) := by rw [mul_comm s α]
      _ ≤ B ^ m := hmain
  have hcancel : (1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ (((d : ℝ) + 2) / 2) = 1 := by
    rw [← Real.rpow_add h1s]
    have h0 : -((d : ℝ) + 2) / 2 + ((d : ℝ) + 2) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  calc Real.exp (-(s * α))
      = ((1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ (((d : ℝ) + 2) / 2)) *
          Real.exp (-(s * α)) := by rw [hcancel, one_mul]
    _ = ((1 + s) ^ (((d : ℝ) + 2) / 2) * Real.exp (-(s * α))) *
          (1 + s) ^ (-((d : ℝ) + 2) / 2) := by ring
    _ ≤ B ^ m * (1 + s) ^ (-((d : ℝ) + 2) / 2) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg h1s.le _)

private lemma later_le_zero_origin {β z s : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 ≤ s) (hsβ : s ≤ β) (y : Fin d → ℤ) :
    later C β z s y ≤ later C β z 0 0 := by
  unfold later
  refine hasSum_le (fun n => ?_)
    (later_summable C hβ hz hz1 hs hsβ y).hasSum
    (later_summable C hβ hz hz1 le_rfl (by linarith) 0).hasSum
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz _)
  exact siteKernel_le_origin_of_le C _ _ (by linarith) y

private lemma later_continuousOn {β z : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (y : Fin d → ℤ) :
    ContinuousOn (fun u => later C β z u y) (Set.Icc 0 β) := by
  have hk_cont : Continuous (fun t => siteKernel C t y) :=
    continuous_iff_continuousAt.mpr fun t => (siteKernel_hasDerivAt C t y).continuousAt
  unfold later
  refine continuousOn_tsum ?_ (later_summable C hβ hz hz1 le_rfl (by linarith) 0) ?_
  · intro n
    exact (continuous_const.mul
      (hk_cont.comp (continuous_const.add continuous_id))).continuousOn
  · intro n u hu
    have ht_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * β + u := by
      have : 0 ≤ u := hu.1
      have : 0 ≤ β := by linarith
      positivity
    have hnn : 0 ≤ z ^ (n + 1) * siteKernel C (((n + 1 : ℕ) : ℝ) * β + u) y :=
      mul_nonneg (pow_nonneg hz _) (siteKernel_nonneg C ht_nn y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz _)
    exact siteKernel_le_origin_of_le C _ _ (by linarith [hu.1]) y

private lemma smoothPart_hasDerivAt {β z c s : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 < s) (hsβ : s < β) (y : Fin d → ℤ) :
    HasDerivAt (fun u => smoothPart C β z c u y) (siteGen C (smoothPart C β z c s) y) s := by
  have h := (later_hasDerivAt C hβ hz hz1 hs hsβ y).const_mul (c / (C.S_twice : ℝ))
  have hgen : c / (C.S_twice : ℝ) *
      (C.spin * ∑ v ∈ C.support, C.J v * (later C β z s (y + v) - later C β z s y)) =
      siteGen C (smoothPart C β z c s) y := by
    change c / (C.S_twice : ℝ) * siteGen C (later C β z s) y =
      siteGen C (fun x => c / (C.S_twice : ℝ) * later C β z s x) y
    exact (siteGen_smul C (c / (C.S_twice : ℝ)) (later C β z s) y).symm
  rw [hgen] at h
  exact h

private lemma pointPart_hasDerivAt (c s : ℝ) (y : Fin d → ℤ) :
    HasDerivAt (fun u => pointPart C c u y) (siteGen C (pointPart C c s) y) s := by
  have h := (siteKernel_hasDerivAt C s y).const_mul (c / (C.S_twice : ℝ))
  have hgen : c / (C.S_twice : ℝ) *
      (C.spin * ∑ v ∈ C.support, C.J v * (siteKernel C s (y + v) - siteKernel C s y)) =
      siteGen C (pointPart C c s) y := by
    change c / (C.S_twice : ℝ) * siteGen C (siteKernel C s) y =
      siteGen C (fun x => c / (C.S_twice : ℝ) * siteKernel C s x) y
    exact (siteGen_smul C (c / (C.S_twice : ℝ)) (siteKernel C s) y).symm
  rw [hgen] at h
  exact h

private lemma smoothG_nonneg {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    0 ≤ Sums.smoothG β y := by
  have hβ_pos : 0 < β := by linarith
  have hA : 0 ≤ Real.sqrt β + ‖y‖ := by linarith [Real.sqrt_nonneg β, norm_nonneg y]
  exact mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg hA _)

private lemma smoothW_nonneg {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    0 ≤ Sums.smoothW β y := by
  have hβ_pos : 0 < β := by linarith
  have hA : 0 ≤ Real.sqrt β + ‖y‖ := by linarith [Real.sqrt_nonneg β, norm_nonneg y]
  exact mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg hA _)

private lemma smoothG_le_one (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    Sums.smoothG β y ≤ 1 := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβ_inv : β⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hβ
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  have hA1 : 1 ≤ Real.sqrt β + ‖y‖ := by linarith [norm_nonneg y]
  have hrpow : (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)
  simp only [Sums.smoothG]
  have hrpow_nn : 0 ≤ (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  calc β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))
      ≤ 1 * 1 := mul_le_mul hβ_inv hrpow hrpow_nn zero_le_one
    _ = 1 := one_mul 1

private lemma smoothG_eq_smoothW_mul {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    Sums.smoothG β y = Sums.smoothW β y * (Real.sqrt β + ‖y‖) := by
  have hA_pos : 0 < Real.sqrt β + ‖y‖ := by
    have : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
    linarith [norm_nonneg y]
  have hexp : 2 - (d : ℝ) = (1 - (d : ℝ)) + 1 := by ring
  simp only [Sums.smoothG, Sums.smoothW]
  rw [hexp, Real.rpow_add hA_pos, Real.rpow_one]
  ring

private lemma smoothG_shift_le {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ)
    {v : Fin d → ℤ} (hv : v ∈ C.support) :
    Sums.smoothG β (y + v) ≤ (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * Sums.smoothG β y := by
  have hd : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
  have hβ_pos : 0 < β := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  have hr_nn : (0 : ℝ) ≤ (C.range : ℝ) := Nat.cast_nonneg _
  have hr1_pos : 0 < 1 + (C.range : ℝ) := by linarith
  have htri : ‖y‖ ≤ ‖y + v‖ + (C.range : ℝ) := by
    have h1 : ‖y‖ ≤ ‖y + v‖ + ‖v‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (y + v) v
    linarith [norm_le_range C hv]
  have hA_le : Real.sqrt β + ‖y‖ ≤ (1 + (C.range : ℝ)) * (Real.sqrt β + ‖y + v‖) := by
    nlinarith [norm_nonneg (y + v)]
  have hdiv_le : (Real.sqrt β + ‖y‖) / (1 + (C.range : ℝ)) ≤ Real.sqrt β + ‖y + v‖ :=
    (div_le_iff₀ hr1_pos).mpr (by rw [mul_comm]; exact hA_le)
  have hnum_pos : 0 < (Real.sqrt β + ‖y‖) / (1 + (C.range : ℝ)) := by
    have : 0 < Real.sqrt β + ‖y‖ := by linarith [norm_nonneg y]
    positivity
  have hrpow : (Real.sqrt β + ‖y + v‖) ^ (2 - (d : ℝ)) ≤
      (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) := by
    calc (Real.sqrt β + ‖y + v‖) ^ (2 - (d : ℝ))
        ≤ ((Real.sqrt β + ‖y‖) / (1 + (C.range : ℝ))) ^ (2 - (d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hnum_pos hdiv_le (by linarith)
      _ = (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) / (1 + (C.range : ℝ)) ^ (2 - (d : ℝ)) :=
          Real.div_rpow (by linarith [norm_nonneg y]) hr1_pos.le _
      _ = ((1 + (C.range : ℝ)) ^ (2 - (d : ℝ)))⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) := by ring
      _ = (1 + (C.range : ℝ)) ^ (-(2 - (d : ℝ))) * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) := by
          rw [← Real.rpow_neg hr1_pos.le]
      _ = (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) := by
          have hexp : -(2 - (d : ℝ)) = (d : ℝ) - 2 := by ring
          rw [hexp]
  simp only [Sums.smoothG]
  calc β⁻¹ * (Real.sqrt β + ‖y + v‖) ^ (2 - (d : ℝ))
      ≤ β⁻¹ * ((1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))) := by ring

private lemma smooth_second_le_smoothW_div_sqrt {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)) ≤ Sums.smoothW β y / Real.sqrt β := by
  have hβ_pos : 0 < β := by linarith
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hA_pos : 0 < Real.sqrt β + ‖y‖ := by linarith [norm_nonneg y]
  have hA_ge : Real.sqrt β ≤ Real.sqrt β + ‖y‖ := by linarith [norm_nonneg y]
  have hpow : (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)) =
      (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / (Real.sqrt β + ‖y‖) := by
    have hexp : 1 - (d : ℝ) = -(d : ℝ) + 1 := by ring
    rw [hexp, Real.rpow_add hA_pos, Real.rpow_one, mul_div_cancel_right₀ _ hA_pos.ne']
  have hdiv : (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / (Real.sqrt β + ‖y‖) ≤
      (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / Real.sqrt β := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_pos hA_ge) (Real.rpow_nonneg hA_pos.le _)
  simp only [Sums.smoothW]
  calc β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))
      = β⁻¹ * ((Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / (Real.sqrt β + ‖y‖)) := by rw [hpow]
    _ ≤ β⁻¹ * ((Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / Real.sqrt β) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = β⁻¹ * (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / Real.sqrt β := by ring

private lemma smoothG_div_sq_le (hd : 3 ≤ d) {β R : ℝ} (hβ : 1 ≤ β) (hR : 1 ≤ R)
    {y : Fin d → ℤ} (hy : R / 4 ≤ ‖y‖) :
    Sums.smoothG β y / R ^ 2 ≤ (4 : ℝ) ^ ((d : ℝ) - 2) * (β⁻¹ * R ^ (-(d : ℝ))) := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβ_pos : 0 < β := by linarith
  have hR_pos : 0 < R := by linarith
  have hA : R / 4 ≤ Real.sqrt β + ‖y‖ := by linarith [Real.sqrt_nonneg β]
  have hrpow : (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) ≤
      (4 : ℝ) ^ ((d : ℝ) - 2) * R ^ (2 - (d : ℝ)) := by
    calc (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ))
        ≤ (R / 4) ^ (2 - (d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hA (by linarith)
      _ = R ^ (2 - (d : ℝ)) / (4 : ℝ) ^ (2 - (d : ℝ)) :=
          Real.div_rpow (by linarith) (by norm_num) _
      _ = ((4 : ℝ) ^ (2 - (d : ℝ)))⁻¹ * R ^ (2 - (d : ℝ)) := by ring
      _ = (4 : ℝ) ^ (-(2 - (d : ℝ))) * R ^ (2 - (d : ℝ)) := by
          rw [← Real.rpow_neg (by norm_num)]
      _ = (4 : ℝ) ^ ((d : ℝ) - 2) * R ^ (2 - (d : ℝ)) := by
          have hexp : -(2 - (d : ℝ)) = (d : ℝ) - 2 := by ring
          rw [hexp]
  have hR2 : R ^ (2 - (d : ℝ)) / R ^ 2 = R ^ (-(d : ℝ)) := by
    have hexp : 2 - (d : ℝ) = -(d : ℝ) + 2 := by ring
    rw [hexp, Real.rpow_add hR_pos, Real.rpow_two, mul_div_cancel_right₀ _ (by positivity)]
  simp only [Sums.smoothG]
  calc β⁻¹ * (Real.sqrt β + ‖y‖) ^ (2 - (d : ℝ)) / R ^ 2
      ≤ β⁻¹ * ((4 : ℝ) ^ ((d : ℝ) - 2) * R ^ (2 - (d : ℝ))) / R ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (4 : ℝ) ^ ((d : ℝ) - 2) * (β⁻¹ * (R ^ (2 - (d : ℝ)) / R ^ 2)) := by ring
    _ = (4 : ℝ) ^ ((d : ℝ) - 2) * (β⁻¹ * R ^ (-(d : ℝ))) := by rw [hR2]

private lemma smoothW_div_le (hd : 3 ≤ d) {β R : ℝ} (hβ : 1 ≤ β) (hR : 1 ≤ R)
    {y : Fin d → ℤ} (hy : R / 4 ≤ ‖y‖) :
    Sums.smoothW β y / R ≤ (4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * R ^ (-(d : ℝ))) := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβ_pos : 0 < β := by linarith
  have hR_pos : 0 < R := by linarith
  have hA : R / 4 ≤ Real.sqrt β + ‖y‖ := by linarith [Real.sqrt_nonneg β]
  have hrpow : (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) ≤
      (4 : ℝ) ^ ((d : ℝ) - 1) * R ^ (1 - (d : ℝ)) := by
    calc (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ))
        ≤ (R / 4) ^ (1 - (d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hA (by linarith)
      _ = R ^ (1 - (d : ℝ)) / (4 : ℝ) ^ (1 - (d : ℝ)) :=
          Real.div_rpow (by linarith) (by norm_num) _
      _ = ((4 : ℝ) ^ (1 - (d : ℝ)))⁻¹ * R ^ (1 - (d : ℝ)) := by ring
      _ = (4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (1 - (d : ℝ)) := by
          rw [← Real.rpow_neg (by norm_num)]
      _ = (4 : ℝ) ^ ((d : ℝ) - 1) * R ^ (1 - (d : ℝ)) := by
          have hexp : -(1 - (d : ℝ)) = (d : ℝ) - 1 := by ring
          rw [hexp]
  have hR1 : R ^ (1 - (d : ℝ)) / R = R ^ (-(d : ℝ)) := by
    have hexp : 1 - (d : ℝ) = -(d : ℝ) + 1 := by ring
    rw [hexp, Real.rpow_add hR_pos, Real.rpow_one, mul_div_cancel_right₀ _ hR_pos.ne']
  simp only [Sums.smoothW]
  calc β⁻¹ * (Real.sqrt β + ‖y‖) ^ (1 - (d : ℝ)) / R
      ≤ β⁻¹ * ((4 : ℝ) ^ ((d : ℝ) - 1) * R ^ (1 - (d : ℝ))) / R := by
        refine div_le_div_of_nonneg_right ?_ hR_pos.le
        exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * (R ^ (1 - (d : ℝ)) / R)) := by ring
    _ = (4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * R ^ (-(d : ℝ))) := by rw [hR1]

private lemma smoothPart_cut_step {K₀ K₁ K_step : ℝ} (hK₁ : 0 < K₁) (hKstep : 0 < K_step)
    (hle : ∀ (β z s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ s → s ≤ β →
      later C β z s y ≤ K₁ * z * Sums.smoothG β y)
    (hstep : ∀ (β z s : ℝ) (y v : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ s → s ≤ β →
      v ∈ C.support → |later C β z s (y + v) - later C β z s y| ≤ K_step * z * Sums.smoothW β y)
    {β z c R s : ℝ} {χ : (Fin d → ℤ) → ℝ}
    (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hβR : β ≤ R) (hRrange : 4 * (C.range : ℝ) ≤ R) (hχ : Cut K₀ R χ)
    (hs : 0 ≤ s) (hsβ : s ≤ β) (y : Fin d → ℤ) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    |χ (y + v) * smoothPart C β z c s (y + v) - χ y * smoothPart C β z c s y| ≤
      (3 * |K₀| * (C.range : ℝ) * K₁ * (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) + K_step) *
        Sums.smoothW β y := by
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hW_nn : 0 ≤ Sums.smoothW β y := smoothW_nonneg hβ y
  have hsplit : χ (y + v) * smoothPart C β z c s (y + v) - χ y * smoothPart C β z c s y =
      (χ (y + v) - χ y) * smoothPart C β z c s (y + v) +
        χ y * (smoothPart C β z c s (y + v) - smoothPart C β z c s y) := by ring
  rw [hsplit]
  have htri := abs_add_le
    ((χ (y + v) - χ y) * smoothPart C β z c s (y + v))
    (χ y * (smoothPart C β z c s (y + v) - smoothPart C β z c s y))
  have hterm2 : |χ y * (smoothPart C β z c s (y + v) - smoothPart C β z c s y)| ≤
      K_step * Sums.smoothW β y := by
    have hdiff_eq : smoothPart C β z c s (y + v) - smoothPart C β z c s y =
        (c / (C.S_twice : ℝ)) * (later C β z s (y + v) - later C β z s y) := by
      simp only [smoothPart]; ring
    rw [abs_mul, abs_of_nonneg (hχ.unit y).1, hdiff_eq, abs_mul, abs_of_nonneg hq_nn]
    have hst := hstep β z s y v hβ hz hz1 hs hsβ hv
    have hst1 : |later C β z s (y + v) - later C β z s y| ≤ K_step * Sums.smoothW β y := by
      calc |later C β z s (y + v) - later C β z s y|
          ≤ K_step * z * Sums.smoothW β y := hst
        _ ≤ K_step * 1 * Sums.smoothW β y := by
            refine mul_le_mul_of_nonneg_right ?_ hW_nn
            exact mul_le_mul_of_nonneg_left hz1 hKstep.le
        _ = K_step * Sums.smoothW β y := by ring
    calc χ y * (c / (C.S_twice : ℝ) * |later C β z s (y + v) - later C β z s y|)
        ≤ 1 * (1 * (K_step * Sums.smoothW β y)) := by
          refine mul_le_mul (hχ.unit y).2 ?_ (by positivity) zero_le_one
          exact mul_le_mul hq_le hst1 (abs_nonneg _) zero_le_one
      _ = K_step * Sums.smoothW β y := by ring
  have hterm1 : |(χ (y + v) - χ y) * smoothPart C β z c s (y + v)| ≤
      (3 * |K₀| * (C.range : ℝ) * K₁ * (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2)) *
        Sums.smoothW β y := by
    by_cases hy : R + (C.range : ℝ) < ‖y‖
    · have hv_le : ‖v‖ ≤ (C.range : ℝ) := norm_le_range C hv
      have hy_ge : R ≤ ‖y‖ := by
        have : (0 : ℝ) ≤ (C.range : ℝ) := Nat.cast_nonneg _
        linarith
      have hyv_ge : R ≤ ‖y + v‖ := by
        have h1 : ‖y‖ ≤ ‖y + v‖ + ‖v‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (y + v) v
        linarith
      rw [hχ.zero y hy_ge, hχ.zero (y + v) hyv_ge]
      simp only [sub_self, zero_mul, abs_zero]
      have hpow_nn : 0 ≤ (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) :=
        Real.rpow_nonneg (by positivity) _
      positivity
    · push_neg at hy
      have hR_pos : 0 < R := by linarith
      have hsqrt_le : Real.sqrt β ≤ β := by
        nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ β), Real.sqrt_nonneg β]
      have hsum_le : Real.sqrt β + ‖y‖ ≤ 3 * R := by linarith
      have hf_nn : 0 ≤ smoothPart C β z c s (y + v) :=
        mul_nonneg hq_nn (later_nonneg C hβ hz hs (y + v))
      have hf_le : smoothPart C β z c s (y + v) ≤ K₁ * Sums.smoothG β (y + v) := by
        have hl := hle β z s (y + v) hβ hz hz1 hs hsβ
        have hG_nn := smoothG_nonneg hβ (y + v)
        have hl1 : later C β z s (y + v) ≤ K₁ * Sums.smoothG β (y + v) := by
          calc later C β z s (y + v)
              ≤ K₁ * z * Sums.smoothG β (y + v) := hl
            _ ≤ K₁ * 1 * Sums.smoothG β (y + v) := by
                refine mul_le_mul_of_nonneg_right ?_ hG_nn
                exact mul_le_mul_of_nonneg_left hz1 hK₁.le
            _ = K₁ * Sums.smoothG β (y + v) := by ring
        calc smoothPart C β z c s (y + v)
            = c / (C.S_twice : ℝ) * later C β z s (y + v) := rfl
          _ ≤ 1 * (K₁ * Sums.smoothG β (y + v)) :=
              mul_le_mul hq_le hl1 (later_nonneg C hβ hz hs (y + v)) zero_le_one
          _ = K₁ * Sums.smoothG β (y + v) := one_mul _
      have hG_shift := smoothG_shift_le C hβ y hv
      have hG_le : Sums.smoothG β y ≤ Sums.smoothW β y * (3 * R) := by
        rw [smoothG_eq_smoothW_mul hβ y]
        exact mul_le_mul_of_nonneg_left hsum_le hW_nn
      have hf_bound : smoothPart C β z c s (y + v) ≤
          K₁ * ((1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (Sums.smoothW β y * (3 * R))) := by
        have hpow_nn : 0 ≤ (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) :=
          Real.rpow_nonneg (by positivity) _
        calc smoothPart C β z c s (y + v)
            ≤ K₁ * Sums.smoothG β (y + v) := hf_le
          _ ≤ K₁ * ((1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * Sums.smoothG β y) :=
              mul_le_mul_of_nonneg_left hG_shift hK₁.le
          _ ≤ K₁ * ((1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (Sums.smoothW β y * (3 * R))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_le hpow_nn) hK₁.le
      have hcut := cut_first_le C hR_pos hχ y hv
      rw [abs_mul, abs_of_nonneg hf_nn]
      calc |χ (y + v) - χ y| * smoothPart C β z c s (y + v)
          ≤ (|K₀| * (C.range : ℝ) / R) *
              (K₁ * ((1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) * (Sums.smoothW β y * (3 * R)))) :=
            mul_le_mul hcut hf_bound hf_nn (by positivity)
        _ = (3 * |K₀| * (C.range : ℝ) * K₁ * (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2)) *
              Sums.smoothW β y * (R * R⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = (3 * |K₀| * (C.range : ℝ) * K₁ * (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2)) *
              Sums.smoothW β y := by
            rw [mul_inv_cancel₀ hR_pos.ne', mul_one]
  linarith

private lemma smoothPart_time_lip {K₂ : ℝ} (hK₂ : 0 < K₂)
    (hsec : ∀ (β z s : ℝ) (y v : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ s → s ≤ β →
      v ∈ C.support →
        |later C β z s (y + v) + later C β z s (y - v) - 2 * later C β z s y| ≤
          K₂ * z * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))))
    {β z c s s' : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : 0 ≤ s) (hsβ : s ≤ β) (hs' : 0 ≤ s') (hs'β : s' ≤ β) (y : Fin d → ℤ) :
    |smoothPart C β z c s' y - smoothPart C β z c s y| ≤
      ((C.spin / 2) * C.wSite * K₂) * |s' - s| * (Sums.smoothW β y / Real.sqrt β) := by
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hβ_pos : 0 < β := by linarith
  have hW_nn : 0 ≤ Sums.smoothW β y / Real.sqrt β :=
    div_nonneg (smoothW_nonneg hβ y) (Real.sqrt_nonneg β)
  have hL_nn : 0 ≤ (C.spin / 2) * C.wSite * K₂ * (Sums.smoothW β y / Real.sqrt β) := by
    have := C.spin_pos; have := wSite_pos C; positivity
  have hcont : ContinuousOn (fun u => smoothPart C β z c u y) (Set.Icc 0 β) :=
    continuousOn_const.mul (later_continuousOn C hβ hz hz1 y)
  have hderiv : ∀ u ∈ Set.Ioo 0 β,
      HasDerivAt (fun t => smoothPart C β z c t y) (siteGen C (smoothPart C β z c u) y) u :=
    fun u hu => smoothPart_hasDerivAt C hβ hz hz1 hu.1 hu.2 y
  have hbound : ∀ u ∈ Set.Ioo (min s s') (max s s'),
      |siteGen C (smoothPart C β z c u) y| ≤
        (C.spin / 2) * C.wSite * K₂ * (Sums.smoothW β y / Real.sqrt β) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (le_min hs hs') hu.1.le
    have huβ : u ≤ β := le_trans hu.2.le (max_le hsβ hs'β)
    rw [siteGen_symm, abs_mul, abs_of_pos (half_pos C.spin_pos)]
    have hA_nn : 0 ≤ β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)) := by
      have : 0 ≤ Real.sqrt β + ‖y‖ := by linarith [Real.sqrt_nonneg β, norm_nonneg y]
      exact mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg this _)
    have hsum_le : |∑ v ∈ C.support, C.J v *
        (smoothPart C β z c u (y + v) + smoothPart C β z c u (y - v) -
          2 * smoothPart C β z c u y)| ≤
        C.wSite * (K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)))) := by
      calc |∑ v ∈ C.support, C.J v *
            (smoothPart C β z c u (y + v) + smoothPart C β z c u (y - v) -
              2 * smoothPart C β z c u y)|
          ≤ ∑ v ∈ C.support, |C.J v *
            (smoothPart C β z c u (y + v) + smoothPart C β z c u (y - v) -
              2 * smoothPart C β z c u y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ C.support, C.J v * (K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)))) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
            refine mul_le_mul_of_nonneg_left ?_ (C.hJ_nonneg v)
            have hfac : smoothPart C β z c u (y + v) + smoothPart C β z c u (y - v) -
                2 * smoothPart C β z c u y =
                (c / (C.S_twice : ℝ)) *
                  (later C β z u (y + v) + later C β z u (y - v) - 2 * later C β z u y) := by
              simp only [smoothPart]; ring
            rw [hfac, abs_mul, abs_of_nonneg hq_nn]
            have h2 := hsec β z u y v hβ hz hz1 hu0 huβ hv
            have h2' : |later C β z u (y + v) + later C β z u (y - v) - 2 * later C β z u y| ≤
                K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))) := by
              calc _ ≤ K₂ * z * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))) := h2
                _ ≤ K₂ * 1 * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hK₂.le) hA_nn
                _ = K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))) := by ring
            calc c / (C.S_twice : ℝ) *
                  |later C β z u (y + v) + later C β z u (y - v) - 2 * later C β z u y|
                ≤ 1 * (K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)))) :=
                  mul_le_mul hq_le h2' (abs_nonneg _) zero_le_one
              _ = K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))) := one_mul _
        _ = C.wSite * (K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ)))) := by
            rw [← Finset.sum_mul, FiniteRangeCoupling.wSite]
    calc C.spin / 2 * |∑ v ∈ C.support, C.J v *
            (smoothPart C β z c u (y + v) + smoothPart C β z c u (y - v) -
              2 * smoothPart C β z c u y)|
        ≤ C.spin / 2 * (C.wSite * (K₂ * (β⁻¹ * (Real.sqrt β + ‖y‖) ^ (-(d : ℝ))))) :=
          mul_le_mul_of_nonneg_left hsum_le (half_pos C.spin_pos).le
      _ ≤ C.spin / 2 * (C.wSite * (K₂ * (Sums.smoothW β y / Real.sqrt β))) := by
          refine mul_le_mul_of_nonneg_left ?_ (half_pos C.spin_pos).le
          refine mul_le_mul_of_nonneg_left ?_ (wSite_pos C).le
          exact mul_le_mul_of_nonneg_left (smooth_second_le_smoothW_div_sqrt hβ y) hK₂.le
      _ = (C.spin / 2) * C.wSite * K₂ * (Sums.smoothW β y / Real.sqrt β) := by ring
  have hmvt := mvt_abs_sub_le hL_nn ⟨hs, hsβ⟩ ⟨hs', hs'β⟩ hcont hderiv hbound
  linarith [hmvt]

private lemma smoothPart_commutator_bound {K₀ K₁ K_step : ℝ} (hK₁ : 0 < K₁) (hKstep : 0 < K_step)
    (hle : ∀ (β z s : ℝ) (y : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ s → s ≤ β →
      later C β z s y ≤ K₁ * z * Sums.smoothG β y)
    (hstep : ∀ (β z s : ℝ) (y v : Fin d → ℤ), 1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ s → s ≤ β →
      v ∈ C.support → |later C β z s (y + v) - later C β z s y| ≤ K_step * z * Sums.smoothW β y)
    {β z c R s : ℝ} {χ : (Fin d → ℤ) → ℝ}
    (hβ : 1 ≤ β) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hβR : β ≤ R) (hRrange : 4 * (C.range : ℝ) ≤ R) (hχ : Cut K₀ R χ)
    (hs : 0 ≤ s) (hsβ : s ≤ β) (y : Fin d → ℤ) (hy_lo : R / 2 ≤ ‖y‖ + (C.range : ℝ)) :
    |siteGen C (fun x => χ x * smoothPart C β z c s x) y -
      χ y * siteGen C (smoothPart C β z c s) y| ≤
      ((C.spin / 2) * C.wSite *
        (|K₀| * (C.range : ℝ) ^ 2 * K₁ * (4 : ℝ) ^ ((d : ℝ) - 2) +
          2 * |K₀| * (C.range : ℝ) * K_step * (4 : ℝ) ^ ((d : ℝ) - 1))) *
        (β⁻¹ * R ^ (-(d : ℝ))) := by
  have hR1 : 1 ≤ R := le_trans hβ hβR
  have hR_pos : 0 < R := by linarith
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hy_ge : R / 4 ≤ ‖y‖ := by linarith
  have hf_nn : 0 ≤ smoothPart C β z c s y := mul_nonneg hq_nn (later_nonneg C hβ hz hs y)
  have hf_le : smoothPart C β z c s y ≤ K₁ * Sums.smoothG β y := by
    have hl := hle β z s y hβ hz hz1 hs hsβ
    have hG_nn := smoothG_nonneg hβ y
    have hl1 : later C β z s y ≤ K₁ * Sums.smoothG β y := by
      calc later C β z s y ≤ K₁ * z * Sums.smoothG β y := hl
        _ ≤ K₁ * 1 * Sums.smoothG β y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hK₁.le) hG_nn
        _ = K₁ * Sums.smoothG β y := by ring
    calc smoothPart C β z c s y = c / (C.S_twice : ℝ) * later C β z s y := rfl
      _ ≤ 1 * (K₁ * Sums.smoothG β y) := mul_le_mul hq_le hl1 (later_nonneg C hβ hz hs y) zero_le_one
      _ = K₁ * Sums.smoothG β y := one_mul _
  have hdiff_le : ∀ w ∈ C.support,
      |smoothPart C β z c s (y + w) - smoothPart C β z c s y| ≤ K_step * Sums.smoothW β y := by
    intro w hw
    have hW_nn := smoothW_nonneg hβ y
    have heq : smoothPart C β z c s (y + w) - smoothPart C β z c s y =
        c / (C.S_twice : ℝ) * (later C β z s (y + w) - later C β z s y) := by
      simp only [smoothPart]; ring
    rw [heq, abs_mul, abs_of_nonneg hq_nn]
    have hst := hstep β z s y w hβ hz hz1 hs hsβ hw
    have hst1 : |later C β z s (y + w) - later C β z s y| ≤ K_step * Sums.smoothW β y := by
      calc _ ≤ K_step * z * Sums.smoothW β y := hst
        _ ≤ K_step * 1 * Sums.smoothW β y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hKstep.le) hW_nn
        _ = K_step * Sums.smoothW β y := by ring
    calc c / (C.S_twice : ℝ) * |later C β z s (y + w) - later C β z s y|
        ≤ 1 * (K_step * Sums.smoothW β y) := mul_le_mul hq_le hst1 (abs_nonneg _) zero_le_one
      _ = K_step * Sums.smoothW β y := one_mul _
  have hG_div := smoothG_div_sq_le C.hd hβ hR1 hy_ge
  have hW_div := smoothW_div_le C.hd hβ hR1 hy_ge
  let M : ℝ := (|K₀| * (C.range : ℝ) ^ 2 * K₁ * (4 : ℝ) ^ ((d : ℝ) - 2) +
      2 * |K₀| * (C.range : ℝ) * K_step * (4 : ℝ) ^ ((d : ℝ) - 1)) * (β⁻¹ * R ^ (-(d : ℝ)))
  rw [siteGen_commutator_symm, abs_mul, abs_of_pos (half_pos C.spin_pos)]
  have hsum_le : |∑ v ∈ C.support, C.J v *
      ((χ (y + v) + χ (y - v) - 2 * χ y) * smoothPart C β z c s y +
        (χ (y + v) - χ y) * (smoothPart C β z c s (y + v) - smoothPart C β z c s y) +
        (χ (y - v) - χ y) * (smoothPart C β z c s (y - v) - smoothPart C β z c s y))| ≤
      C.wSite * M := by
    calc _ ≤ ∑ v ∈ C.support, |C.J v *
          ((χ (y + v) + χ (y - v) - 2 * χ y) * smoothPart C β z c s y +
            (χ (y + v) - χ y) * (smoothPart C β z c s (y + v) - smoothPart C β z c s y) +
            (χ (y - v) - χ y) * (smoothPart C β z c s (y - v) - smoothPart C β z c s y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ C.support, C.J v * M := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
          refine mul_le_mul_of_nonneg_left ?_ (C.hJ_nonneg v)
          have ht1 : |(χ (y + v) + χ (y - v) - 2 * χ y) * smoothPart C β z c s y| ≤
              |K₀| * (C.range : ℝ) ^ 2 * K₁ * (4 : ℝ) ^ ((d : ℝ) - 2) * (β⁻¹ * R ^ (-(d : ℝ))) := by
            rw [abs_mul, abs_of_nonneg hf_nn]
            calc |χ (y + v) + χ (y - v) - 2 * χ y| * smoothPart C β z c s y
                ≤ (|K₀| * (C.range : ℝ) ^ 2 / R ^ 2) * (K₁ * Sums.smoothG β y) :=
                  mul_le_mul (cut_second_le C hR_pos hχ y hv) hf_le hf_nn (by positivity)
              _ = |K₀| * (C.range : ℝ) ^ 2 * K₁ * (Sums.smoothG β y / R ^ 2) := by ring
              _ ≤ |K₀| * (C.range : ℝ) ^ 2 * K₁ *
                    ((4 : ℝ) ^ ((d : ℝ) - 2) * (β⁻¹ * R ^ (-(d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hG_div (by positivity)
              _ = _ := by ring
          have ht2 : |(χ (y + v) - χ y) *
                (smoothPart C β z c s (y + v) - smoothPart C β z c s y)| ≤
              |K₀| * (C.range : ℝ) * K_step * (4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * R ^ (-(d : ℝ))) := by
            rw [abs_mul]
            calc |χ (y + v) - χ y| * |smoothPart C β z c s (y + v) - smoothPart C β z c s y|
                ≤ (|K₀| * (C.range : ℝ) / R) * (K_step * Sums.smoothW β y) :=
                  mul_le_mul (cut_first_le C hR_pos hχ y hv) (hdiff_le v hv)
                    (abs_nonneg _) (by positivity)
              _ = |K₀| * (C.range : ℝ) * K_step * (Sums.smoothW β y / R) := by ring
              _ ≤ |K₀| * (C.range : ℝ) * K_step *
                    ((4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * R ^ (-(d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hW_div (by positivity)
              _ = _ := by ring
          have ht3 : |(χ (y - v) - χ y) *
                (smoothPart C β z c s (y - v) - smoothPart C β z c s y)| ≤
              |K₀| * (C.range : ℝ) * K_step * (4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * R ^ (-(d : ℝ))) := by
            rw [abs_mul]
            have hdiff_neg : |smoothPart C β z c s (y - v) - smoothPart C β z c s y| ≤
                K_step * Sums.smoothW β y := by
              rw [sub_eq_add_neg y v]
              exact hdiff_le (-v) (mem_support_neg C hv)
            calc |χ (y - v) - χ y| * |smoothPart C β z c s (y - v) - smoothPart C β z c s y|
                ≤ (|K₀| * (C.range : ℝ) / R) * (K_step * Sums.smoothW β y) :=
                  mul_le_mul (cut_first_neg_le C hR_pos hχ y hv) hdiff_neg
                    (abs_nonneg _) (by positivity)
              _ = |K₀| * (C.range : ℝ) * K_step * (Sums.smoothW β y / R) := by ring
              _ ≤ |K₀| * (C.range : ℝ) * K_step *
                    ((4 : ℝ) ^ ((d : ℝ) - 1) * (β⁻¹ * R ^ (-(d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hW_div (by positivity)
              _ = _ := by ring
          have htri1 := abs_add_le
            ((χ (y + v) + χ (y - v) - 2 * χ y) * smoothPart C β z c s y +
              (χ (y + v) - χ y) * (smoothPart C β z c s (y + v) - smoothPart C β z c s y))
            ((χ (y - v) - χ y) * (smoothPart C β z c s (y - v) - smoothPart C β z c s y))
          have htri2 := abs_add_le
            ((χ (y + v) + χ (y - v) - 2 * χ y) * smoothPart C β z c s y)
            ((χ (y + v) - χ y) * (smoothPart C β z c s (y + v) - smoothPart C β z c s y))
          dsimp only [M]
          linarith
      _ = C.wSite * M := by rw [← Finset.sum_mul, FiniteRangeCoupling.wSite]
  calc C.spin / 2 * _ ≤ C.spin / 2 * (C.wSite * M) :=
        mul_le_mul_of_nonneg_left hsum_le (half_pos C.spin_pos).le
    _ = _ := by dsimp only [M]; ring

private lemma pointSize_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (y : Fin d → ℤ) :
    0 ≤ pointSize d j s y :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)

private lemma decay_shift_le {s : ℝ} (hs : 0 ≤ s) (y : Fin d → ℤ)
    {v : Fin d → ℤ} (hv : v ∈ C.support) :
    decay s (y + v) ≤ Real.exp (C.range : ℝ) * decay s y := by
  simp only [decay]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 1 ≤ Real.sqrt (1 + s) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)
  have hsq_pos : 0 < Real.sqrt (1 + s) := by linarith
  have htri : ‖y‖ ≤ ‖y + v‖ + (C.range : ℝ) := by
    have h1 : ‖y‖ ≤ ‖y + v‖ + ‖v‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (y + v) v
    linarith [norm_le_range C hv]
  have hdiv : ‖y‖ / Real.sqrt (1 + s) ≤
      ‖y + v‖ / Real.sqrt (1 + s) + (C.range : ℝ) / Real.sqrt (1 + s) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right htri hsq_pos.le
  have hr : (C.range : ℝ) / Real.sqrt (1 + s) ≤ (C.range : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hsq
  linarith

private lemma decay_mono_time {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (y : Fin d → ℤ) :
    decay s y ≤ decay u y := by
  simp only [decay]
  apply Real.exp_le_exp.mpr
  have h1 : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.sqrt (1 + s) ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
  have hdiv : ‖y‖ / Real.sqrt (1 + u) ≤ ‖y‖ / Real.sqrt (1 + s) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h1 h2) (norm_nonneg y)
  linarith

private lemma pointSize_zero_eq_one_mul {s : ℝ} (hs : 0 ≤ s) (y : Fin d → ℤ) :
    pointSize d 0 s y = pointSize d 1 s y * Real.sqrt (1 + s) := by
  simp only [pointSize, Nat.cast_zero, add_zero, Nat.cast_one]
  have h1s : 0 < 1 + s := by linarith
  have hexp : -(d : ℝ) / 2 = -((d : ℝ) + 1) / 2 + 1 / 2 := by ring
  rw [hexp, Real.rpow_add h1s, ← Real.sqrt_eq_rpow]
  ring

private lemma pointPart_cut_step {K₀ K₁ K_step : ℝ} (hK₁ : 0 < K₁) (hKstep : 0 < K_step)
    (hle : ∀ (t : ℝ) (y : Fin d → ℤ), 0 ≤ t →
      |siteKernel C t y| ≤ K₁ * (1 + t) ^ (-(d : ℝ) / 2) * decay t y)
    (hstep : ∀ (t : ℝ) (y v : Fin d → ℤ), 0 ≤ t → v ∈ C.support →
      |siteKernel C t (y + v) - siteKernel C t y| ≤
        K_step * (1 + t) ^ (-((d : ℝ) + 1) / 2) * decay t y)
    {β c R s : ℝ} {χ : (Fin d → ℤ) → ℝ}
    (hβ : 1 ≤ β) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hβR : β ≤ R) (hχ : Cut K₀ R χ)
    (hs : 0 ≤ s) (hsβ : s ≤ β) (y : Fin d → ℤ) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    |χ (y + v) * pointPart C c s (y + v) - χ y * pointPart C c s y| ≤
      (2 * |K₀| * (C.range : ℝ) * K₁ * Real.exp (C.range : ℝ) + K_step) *
        pointSize d 1 s y := by
  have hR_pos : 0 < R := by linarith
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hp1_nn : 0 ≤ pointSize d 1 s y := pointSize_nonneg 1 hs y
  have hsplit : χ (y + v) * pointPart C c s (y + v) - χ y * pointPart C c s y =
      (χ (y + v) - χ y) * pointPart C c s (y + v) +
        χ y * (pointPart C c s (y + v) - pointPart C c s y) := by ring
  rw [hsplit]
  have htri := abs_add_le
    ((χ (y + v) - χ y) * pointPart C c s (y + v))
    (χ y * (pointPart C c s (y + v) - pointPart C c s y))
  have hterm2 : |χ y * (pointPart C c s (y + v) - pointPart C c s y)| ≤
      K_step * pointSize d 1 s y := by
    have hdiff_eq : pointPart C c s (y + v) - pointPart C c s y =
        c / (C.S_twice : ℝ) * (siteKernel C s (y + v) - siteKernel C s y) := by
      simp only [pointPart]; ring
    rw [abs_mul, abs_of_nonneg (hχ.unit y).1, hdiff_eq, abs_mul, abs_of_nonneg hq_nn]
    have hst : |siteKernel C s (y + v) - siteKernel C s y| ≤ K_step * pointSize d 1 s y := by
      simpa [pointSize, mul_assoc] using hstep s y v hs hv
    calc χ y * (c / (C.S_twice : ℝ) * |siteKernel C s (y + v) - siteKernel C s y|)
        ≤ 1 * (1 * (K_step * pointSize d 1 s y)) := by
          refine mul_le_mul (hχ.unit y).2 ?_ (by positivity) zero_le_one
          exact mul_le_mul hq_le hst (abs_nonneg _) zero_le_one
      _ = K_step * pointSize d 1 s y := by ring
  have hterm1 : |(χ (y + v) - χ y) * pointPart C c s (y + v)| ≤
      (2 * |K₀| * (C.range : ℝ) * K₁ * Real.exp (C.range : ℝ)) * pointSize d 1 s y := by
    have hf_nn : 0 ≤ pointPart C c s (y + v) := mul_nonneg hq_nn (siteKernel_nonneg C hs (y + v))
    have hf_le : pointPart C c s (y + v) ≤ K₁ * pointSize d 0 s (y + v) := by
      have hk : siteKernel C s (y + v) ≤ K₁ * pointSize d 0 s (y + v) := by
        have h1 := le_trans (le_abs_self _) (hle s (y + v) hs)
        simpa [pointSize, mul_assoc] using h1
      calc pointPart C c s (y + v) = c / (C.S_twice : ℝ) * siteKernel C s (y + v) := rfl
        _ ≤ 1 * (K₁ * pointSize d 0 s (y + v)) :=
            mul_le_mul hq_le hk (siteKernel_nonneg C hs (y + v)) zero_le_one
        _ = K₁ * pointSize d 0 s (y + v) := one_mul _
    have hp_shift : pointSize d 0 s (y + v) ≤ Real.exp (C.range : ℝ) * pointSize d 0 s y := by
      simp only [pointSize]
      calc (1 + s) ^ (-((d : ℝ) + (0 : ℕ)) / 2) * decay s (y + v)
          ≤ (1 + s) ^ (-((d : ℝ) + (0 : ℕ)) / 2) * (Real.exp (C.range : ℝ) * decay s y) :=
            mul_le_mul_of_nonneg_left (decay_shift_le C hs y hv) (Real.rpow_nonneg (by linarith) _)
        _ = Real.exp (C.range : ℝ) * ((1 + s) ^ (-((d : ℝ) + (0 : ℕ)) / 2) * decay s y) := by ring
    have hsqrt_le : Real.sqrt (1 + s) ≤ 2 * R := by
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + s), Real.sqrt_nonneg (1 + s)]
    have hp0_le : pointSize d 0 s y ≤ pointSize d 1 s y * (2 * R) := by
      rw [pointSize_zero_eq_one_mul hs y]
      exact mul_le_mul_of_nonneg_left hsqrt_le hp1_nn
    have hf_bound : pointPart C c s (y + v) ≤
        K₁ * (Real.exp (C.range : ℝ) * (pointSize d 1 s y * (2 * R))) := by
      calc pointPart C c s (y + v)
          ≤ K₁ * pointSize d 0 s (y + v) := hf_le
        _ ≤ K₁ * (Real.exp (C.range : ℝ) * pointSize d 0 s y) :=
            mul_le_mul_of_nonneg_left hp_shift hK₁.le
        _ ≤ K₁ * (Real.exp (C.range : ℝ) * (pointSize d 1 s y * (2 * R))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp0_le (Real.exp_nonneg _)) hK₁.le
    rw [abs_mul, abs_of_nonneg hf_nn]
    calc |χ (y + v) - χ y| * pointPart C c s (y + v)
        ≤ (|K₀| * (C.range : ℝ) / R) *
            (K₁ * (Real.exp (C.range : ℝ) * (pointSize d 1 s y * (2 * R)))) :=
          mul_le_mul (cut_first_le C hR_pos hχ y hv) hf_bound hf_nn (by positivity)
      _ = (2 * |K₀| * (C.range : ℝ) * K₁ * Real.exp (C.range : ℝ)) *
            pointSize d 1 s y * (R * R⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = (2 * |K₀| * (C.range : ℝ) * K₁ * Real.exp (C.range : ℝ)) * pointSize d 1 s y := by
          rw [mul_inv_cancel₀ hR_pos.ne', mul_one]
  linarith

private lemma pointPart_time_lip {K₂ : ℝ} (hK₂ : 0 < K₂)
    (hsec : ∀ (t : ℝ) (y v : Fin d → ℤ), 0 ≤ t → v ∈ C.support →
      |siteKernel C t (y + v) + siteKernel C t (y - v) - 2 * siteKernel C t y| ≤
        K₂ * (1 + t) ^ (-((d : ℝ) + 2) / 2) * decay t y)
    {β c s s' : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s) (hss' : s ≤ s') (hs'β : s' ≤ β)
    (y : Fin d → ℤ) :
    |pointPart C c s' y - pointPart C c s y| ≤
      ((C.spin / 2) * C.wSite * K₂) * (s' - s) *
        ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) := by
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hcont : ContinuousOn (fun u => pointPart C c u y) (Set.Icc 0 β) :=
    (continuous_iff_continuousAt.mpr fun t => (pointPart_hasDerivAt C c t y).continuousAt).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo 0 β,
      HasDerivAt (fun t => pointPart C c t y) (siteGen C (pointPart C c u) y) u :=
    fun u _ => pointPart_hasDerivAt C c u y
  have hL_nn : 0 ≤ (C.spin / 2) * C.wSite * K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) := by
    have := C.spin_pos; have := wSite_pos C
    have hpow : 0 ≤ (1 + s) ^ (-((d : ℝ) + 2) / 2) := Real.rpow_nonneg (by linarith) _
    have hdec : 0 ≤ decay s' y := Real.exp_nonneg _
    positivity
  have hbound : ∀ u ∈ Set.Ioo s s',
      |siteGen C (pointPart C c u) y| ≤
        (C.spin / 2) * C.wSite * K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs hu.1.le
    rw [siteGen_symm, abs_mul, abs_of_pos (half_pos C.spin_pos)]
    have hpow_mono : (1 + u) ^ (-((d : ℝ) + 2) / 2) ≤ (1 + s) ^ (-((d : ℝ) + 2) / 2) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.1]) (by linarith)
    have hdec_mono : decay u y ≤ decay s' y := decay_mono_time hu0 hu.2.le y
    have hprod_mono : (1 + u) ^ (-((d : ℝ) + 2) / 2) * decay u y ≤
        (1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y :=
      mul_le_mul hpow_mono hdec_mono (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have hsum_le : |∑ v ∈ C.support, C.J v *
        (pointPart C c u (y + v) + pointPart C c u (y - v) - 2 * pointPart C c u y)| ≤
        C.wSite * (K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y)) := by
      calc _ ≤ ∑ v ∈ C.support, |C.J v *
            (pointPart C c u (y + v) + pointPart C c u (y - v) - 2 * pointPart C c u y)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ C.support, C.J v * (K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
            refine mul_le_mul_of_nonneg_left ?_ (C.hJ_nonneg v)
            have hfac : pointPart C c u (y + v) + pointPart C c u (y - v) -
                2 * pointPart C c u y =
                c / (C.S_twice : ℝ) *
                  (siteKernel C u (y + v) + siteKernel C u (y - v) - 2 * siteKernel C u y) := by
              simp only [pointPart]; ring
            rw [hfac, abs_mul, abs_of_nonneg hq_nn]
            have h2 := hsec u y v hu0 hv
            calc c / (C.S_twice : ℝ) *
                  |siteKernel C u (y + v) + siteKernel C u (y - v) - 2 * siteKernel C u y|
                ≤ 1 * (K₂ * (1 + u) ^ (-((d : ℝ) + 2) / 2) * decay u y) :=
                  mul_le_mul hq_le h2 (abs_nonneg _) zero_le_one
              _ = K₂ * ((1 + u) ^ (-((d : ℝ) + 2) / 2) * decay u y) := by ring
              _ ≤ K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) :=
                  mul_le_mul_of_nonneg_left hprod_mono hK₂.le
        _ = C.wSite * (K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y)) := by
            rw [← Finset.sum_mul, FiniteRangeCoupling.wSite]
    calc C.spin / 2 * _ ≤ C.spin / 2 *
          (C.wSite * (K₂ * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y))) :=
          mul_le_mul_of_nonneg_left hsum_le (half_pos C.spin_pos).le
      _ = _ := by ring
  have hmvt := mvt_abs_sub_le_of_le hL_nn ⟨hs, le_trans hss' hs'β⟩ ⟨le_trans hs hss', hs'β⟩
    hss' hcont hderiv hbound
  linarith [hmvt]

private lemma pointPart_commutator_bound {K₀ K₁ K_step : ℝ} (hK₁ : 0 < K₁) (hKstep : 0 < K_step)
    (hle : ∀ (t : ℝ) (y : Fin d → ℤ), 0 ≤ t →
      |siteKernel C t y| ≤ K₁ * (1 + t) ^ (-(d : ℝ) / 2) * decay t y)
    (hstep : ∀ (t : ℝ) (y v : Fin d → ℤ), 0 ≤ t → v ∈ C.support →
      |siteKernel C t (y + v) - siteKernel C t y| ≤
        K_step * (1 + t) ^ (-((d : ℝ) + 1) / 2) * decay t y)
    {c R s : ℝ} {χ : (Fin d → ℤ) → ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hR_pos : 0 < R) (hχ : Cut K₀ R χ) (hs : 0 ≤ s) (y : Fin d → ℤ) :
    |siteGen C (fun x => χ x * pointPart C c s x) y - χ y * siteGen C (pointPart C c s) y| ≤
      ((C.spin / 2) * C.wSite *
        (2 * |K₀| * (C.range : ℝ) * K_step + |K₀| * (C.range : ℝ) ^ 2 * K₁)) *
        (R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y) := by
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hf_nn : 0 ≤ pointPart C c s y := mul_nonneg hq_nn (siteKernel_nonneg C hs y)
  have hf_le : pointPart C c s y ≤ K₁ * pointSize d 0 s y := by
    have hk : siteKernel C s y ≤ K₁ * pointSize d 0 s y := by
      have h1 := le_trans (le_abs_self _) (hle s y hs)
      simpa [pointSize, mul_assoc] using h1
    calc pointPart C c s y = c / (C.S_twice : ℝ) * siteKernel C s y := rfl
      _ ≤ 1 * (K₁ * pointSize d 0 s y) := mul_le_mul hq_le hk (siteKernel_nonneg C hs y) zero_le_one
      _ = K₁ * pointSize d 0 s y := one_mul _
  have hdiff_le : ∀ w ∈ C.support,
      |pointPart C c s (y + w) - pointPart C c s y| ≤ K_step * pointSize d 1 s y := by
    intro w hw
    have heq : pointPart C c s (y + w) - pointPart C c s y =
        c / (C.S_twice : ℝ) * (siteKernel C s (y + w) - siteKernel C s y) := by
      simp only [pointPart]; ring
    rw [heq, abs_mul, abs_of_nonneg hq_nn]
    have hst : |siteKernel C s (y + w) - siteKernel C s y| ≤ K_step * pointSize d 1 s y := by
      simpa [pointSize, mul_assoc] using hstep s y w hs hw
    calc c / (C.S_twice : ℝ) * |siteKernel C s (y + w) - siteKernel C s y|
        ≤ 1 * (K_step * pointSize d 1 s y) := mul_le_mul hq_le hst (abs_nonneg _) zero_le_one
      _ = K_step * pointSize d 1 s y := one_mul _
  let A : ℝ := 2 * |K₀| * (C.range : ℝ) * K_step
  let B : ℝ := |K₀| * (C.range : ℝ) ^ 2 * K₁
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hX_nn : 0 ≤ R⁻¹ * pointSize d 1 s y :=
    mul_nonneg (inv_nonneg.mpr hR_pos.le) (pointSize_nonneg 1 hs y)
  have hY_nn : 0 ≤ R⁻¹ ^ 2 * pointSize d 0 s y :=
    mul_nonneg (sq_nonneg _) (pointSize_nonneg 0 hs y)
  let M : ℝ := (A + B) * (R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y)
  rw [siteGen_commutator_symm, abs_mul, abs_of_pos (half_pos C.spin_pos)]
  have hsum_le : |∑ v ∈ C.support, C.J v *
      ((χ (y + v) + χ (y - v) - 2 * χ y) * pointPart C c s y +
        (χ (y + v) - χ y) * (pointPart C c s (y + v) - pointPart C c s y) +
        (χ (y - v) - χ y) * (pointPart C c s (y - v) - pointPart C c s y))| ≤
      C.wSite * M := by
    calc _ ≤ ∑ v ∈ C.support, |C.J v *
          ((χ (y + v) + χ (y - v) - 2 * χ y) * pointPart C c s y +
            (χ (y + v) - χ y) * (pointPart C c s (y + v) - pointPart C c s y) +
            (χ (y - v) - χ y) * (pointPart C c s (y - v) - pointPart C c s y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ C.support, C.J v * M := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [abs_mul, abs_of_nonneg (C.hJ_nonneg v)]
          refine mul_le_mul_of_nonneg_left ?_ (C.hJ_nonneg v)
          have ht1 : |(χ (y + v) + χ (y - v) - 2 * χ y) * pointPart C c s y| ≤
              B * (R⁻¹ ^ 2 * pointSize d 0 s y) := by
            rw [abs_mul, abs_of_nonneg hf_nn]
            calc |χ (y + v) + χ (y - v) - 2 * χ y| * pointPart C c s y
                ≤ (|K₀| * (C.range : ℝ) ^ 2 / R ^ 2) * (K₁ * pointSize d 0 s y) :=
                  mul_le_mul (cut_second_le C hR_pos hχ y hv) hf_le hf_nn (by positivity)
              _ = B * (R⁻¹ ^ 2 * pointSize d 0 s y) := by
                  dsimp only [B]; rw [div_eq_mul_inv, inv_pow]; ring
          have ht2 : |(χ (y + v) - χ y) * (pointPart C c s (y + v) - pointPart C c s y)| ≤
              (|K₀| * (C.range : ℝ) * K_step) * (R⁻¹ * pointSize d 1 s y) := by
            rw [abs_mul]
            calc |χ (y + v) - χ y| * |pointPart C c s (y + v) - pointPart C c s y|
                ≤ (|K₀| * (C.range : ℝ) / R) * (K_step * pointSize d 1 s y) :=
                  mul_le_mul (cut_first_le C hR_pos hχ y hv) (hdiff_le v hv)
                    (abs_nonneg _) (by positivity)
              _ = (|K₀| * (C.range : ℝ) * K_step) * (R⁻¹ * pointSize d 1 s y) := by
                  rw [div_eq_mul_inv]; ring
          have ht3 : |(χ (y - v) - χ y) * (pointPart C c s (y - v) - pointPart C c s y)| ≤
              (|K₀| * (C.range : ℝ) * K_step) * (R⁻¹ * pointSize d 1 s y) := by
            rw [abs_mul]
            have hdiff_neg : |pointPart C c s (y - v) - pointPart C c s y| ≤
                K_step * pointSize d 1 s y := by
              rw [sub_eq_add_neg y v]
              exact hdiff_le (-v) (mem_support_neg C hv)
            calc |χ (y - v) - χ y| * |pointPart C c s (y - v) - pointPart C c s y|
                ≤ (|K₀| * (C.range : ℝ) / R) * (K_step * pointSize d 1 s y) :=
                  mul_le_mul (cut_first_neg_le C hR_pos hχ y hv) hdiff_neg
                    (abs_nonneg _) (by positivity)
              _ = (|K₀| * (C.range : ℝ) * K_step) * (R⁻¹ * pointSize d 1 s y) := by
                  rw [div_eq_mul_inv]; ring
          have htri1 := abs_add_le
            ((χ (y + v) + χ (y - v) - 2 * χ y) * pointPart C c s y +
              (χ (y + v) - χ y) * (pointPart C c s (y + v) - pointPart C c s y))
            ((χ (y - v) - χ y) * (pointPart C c s (y - v) - pointPart C c s y))
          have htri2 := abs_add_le
            ((χ (y + v) + χ (y - v) - 2 * χ y) * pointPart C c s y)
            ((χ (y + v) - χ y) * (pointPart C c s (y + v) - pointPart C c s y))
          have hcross : A * (R⁻¹ * pointSize d 1 s y) + B * (R⁻¹ ^ 2 * pointSize d 0 s y) ≤ M := by
            dsimp only [M]
            linarith [mul_nonneg hA_nn hY_nn, mul_nonneg hB_nn hX_nn]
          have hsum3 :
              B * (R⁻¹ ^ 2 * pointSize d 0 s y) +
                (|K₀| * (C.range : ℝ) * K_step) * (R⁻¹ * pointSize d 1 s y) +
                (|K₀| * (C.range : ℝ) * K_step) * (R⁻¹ * pointSize d 1 s y) =
              A * (R⁻¹ * pointSize d 1 s y) + B * (R⁻¹ ^ 2 * pointSize d 0 s y) := by
            dsimp only [A]; ring
          linarith
      _ = C.wSite * M := by rw [← Finset.sum_mul, FiniteRangeCoupling.wSite]
  calc C.spin / 2 * _ ≤ C.spin / 2 * (C.wSite * M) :=
        mul_le_mul_of_nonneg_left hsum_le (half_pos C.spin_pos).le
    _ = _ := by dsimp only [M, A, B]; ring

private lemma pointSize_tail_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (β R s : ℝ) (y : Fin d → ℤ),
      1 ≤ β → β ≤ R → 4 * (C.range : ℝ) ≤ R → 0 ≤ s → s ≤ β →
      R / 2 ≤ ‖y‖ + (C.range : ℝ) →
      R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y ≤
        K * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) := by
  let m : ℕ := 4 * d + 2
  have hm : 1 ≤ m := by omega
  let B : ℝ := max 1 ((m : ℝ) / (1 / 8 : ℝ))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2 * B ^ m, by positivity, ?_⟩
  intro β R s y hβ hβR hRrange hs hsβ hy
  have hR1 : 1 ≤ R := le_trans hβ hβR
  have hR_pos : 0 < R := by linarith
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hy_ge : R / 4 ≤ ‖y‖ := by linarith
  have ha_pos : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  have ha_le : Real.sqrt (1 + s) ≤ 2 * Real.sqrt R := by
    have hsq1 : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
    have hsq2 : (2 * Real.sqrt R) ^ 2 = 4 * R := by
      rw [mul_pow, Real.sq_sqrt hR_pos.le]; norm_num
    nlinarith [Real.sqrt_nonneg (1 + s), Real.sqrt_nonneg R]
  have hratio : Real.sqrt R / 8 ≤ ‖y‖ / Real.sqrt (1 + s) := by
    have h1 : (R / 4) / (2 * Real.sqrt R) ≤ ‖y‖ / Real.sqrt (1 + s) := by
      calc (R / 4) / (2 * Real.sqrt R)
          ≤ (R / 4) / Real.sqrt (1 + s) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ ha_pos ha_le) (by linarith)
        _ ≤ ‖y‖ / Real.sqrt (1 + s) :=
            div_le_div_of_nonneg_right hy_ge ha_pos.le
    have h2 : (R / 4) / (2 * Real.sqrt R) = Real.sqrt R / 8 := by
      have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
      rw [div_div]
      calc R / (4 * (2 * Real.sqrt R))
          = (Real.sqrt R * Real.sqrt R) / (8 * Real.sqrt R) := by rw [hsq]; ring
        _ = (Real.sqrt R / 8) * (Real.sqrt R / Real.sqrt R) := by ring
        _ = Real.sqrt R / 8 := by rw [div_self hsqrtR_pos.ne', mul_one]
    linarith
  have hdecay : decay s y ≤ Real.exp (-(Real.sqrt R / 8)) := by
    simp only [decay]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hp0 : pointSize d 0 s y ≤ decay s y := by
    simp only [pointSize, Nat.cast_zero, add_zero]
    have hpow : (1 + s) ^ (-(d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc (1 + s) ^ (-(d : ℝ) / 2) * decay s y
        ≤ 1 * decay s y := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = decay s y := one_mul _
  have hp1 : pointSize d 1 s y ≤ decay s y := by
    simp only [pointSize, Nat.cast_one]
    have hpow : (1 + s) ^ (-((d : ℝ) + 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc (1 + s) ^ (-((d : ℝ) + 1) / 2) * decay s y
        ≤ 1 * decay s y := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = decay s y := one_mul _
  have hRinv : R⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hR1
  have hRinv2 : R⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hR_pos.le]
  have hsum_le : R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y ≤
      2 * Real.exp (-(Real.sqrt R / 8)) := by
    have h1 : R⁻¹ * pointSize d 1 s y ≤ 1 * decay s y :=
      mul_le_mul hRinv hp1 (pointSize_nonneg 1 hs y) zero_le_one
    have h2 : R⁻¹ ^ 2 * pointSize d 0 s y ≤ 1 * decay s y :=
      mul_le_mul hRinv2 hp0 (pointSize_nonneg 0 hs y) zero_le_one
    linarith
  have hexp_bound : Real.exp (-(Real.sqrt R / 8)) ≤ B ^ m * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) := by
    have hmain := pow_mul_exp_neg_le m hm (α := (1 / 8 : ℝ)) (by norm_num) (Real.sqrt_nonneg R)
    have hpow_le : (Real.sqrt R) ^ m ≤ (1 + Real.sqrt R) ^ m :=
      pow_le_pow_left₀ (Real.sqrt_nonneg R) (by linarith) m
    have hpow_eq : (Real.sqrt R) ^ m = R * R ^ (2 * d) := by
      have hm_eq : m = 2 * (2 * d + 1) := by dsimp [m]; omega
      rw [hm_eq, pow_mul, Real.sq_sqrt hR_pos.le, pow_succ]
      ring
    have hexp_arg : -((1 / 8 : ℝ) * Real.sqrt R) = -(Real.sqrt R / 8) := by ring
    have hprod : (R * R ^ (2 * d)) * Real.exp (-(Real.sqrt R / 8)) ≤ B ^ m := by
      calc (R * R ^ (2 * d)) * Real.exp (-(Real.sqrt R / 8))
          = (Real.sqrt R) ^ m * Real.exp (-((1 / 8 : ℝ) * Real.sqrt R)) := by
            rw [hpow_eq, hexp_arg]
        _ ≤ (1 + Real.sqrt R) ^ m * Real.exp (-((1 / 8 : ℝ) * Real.sqrt R)) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
        _ ≤ B ^ m := hmain
    have hRneg : R ^ (-(2 * (d : ℝ))) = (R ^ (2 * d))⁻¹ := by
      rw [Real.rpow_neg hR_pos.le]
      congr 1
      rw [← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have hdiv : Real.exp (-(Real.sqrt R / 8)) ≤ B ^ m * (R⁻¹ * R ^ (-(2 * (d : ℝ)))) := by
      rw [hRneg]
      have hpos : 0 < R * R ^ (2 * d) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hpos.le)
      calc Real.exp (-(Real.sqrt R / 8))
          = (R * R ^ (2 * d)) * Real.exp (-(Real.sqrt R / 8)) * (R * R ^ (2 * d))⁻¹ := by
            rw [mul_comm (R * R ^ (2 * d)), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        _ ≤ B ^ m * (R * R ^ (2 * d))⁻¹ := hmul
        _ = B ^ m * (R⁻¹ * (R ^ (2 * d))⁻¹) := by
            rw [mul_inv_rev, mul_comm (R ^ (2 * d))⁻¹]
    have hinv_le : R⁻¹ ≤ β⁻¹ := inv_anti₀ (by linarith) hβR
    calc Real.exp (-(Real.sqrt R / 8))
        ≤ B ^ m * (R⁻¹ * R ^ (-(2 * (d : ℝ)))) := hdiv
      _ ≤ B ^ m * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hR_pos.le _)
  calc R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y
      ≤ 2 * Real.exp (-(Real.sqrt R / 8)) := hsum_le
    _ ≤ 2 * (B ^ m * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
    _ = (2 * B ^ m) * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) := by ring

/-- **The part of the later periods.** -/
theorem smooth_space (K₀ : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (β z c R : ℝ) (χ : (Fin d → ℤ) → ℝ),
    1 ≤ β → 0 ≤ z → z ≤ 1 → 0 ≤ c → c ≤ 1 → β ≤ R → 4 * C.range ≤ R → Cut K₀ R χ →
    ∀ s, 0 ≤ s → s ≤ β → ∀ y,
      0 ≤ smoothPart C β z c s y ∧ smoothPart C β z c s y ≤ smoothPart C β z c 0 0 ∧
      smoothPart C β z c s y ≤ K * Sums.smoothG β y ∧
      (∀ v ∈ C.support, |χ (y + v) * smoothPart C β z c s (y + v) - χ y * smoothPart C β z c s y| ≤
        K * Sums.smoothW β y) ∧
      (∀ s', 0 ≤ s' → s' ≤ β → |smoothPart C β z c s' y - smoothPart C β z c s y| ≤
        K * |s' - s| * (Sums.smoothW β y / Real.sqrt β)) ∧
      (∀ s', 0 ≤ s' → s' ≤ β → |smoothPart C β z c s' y - smoothPart C β z c s y -
        (s' - s) * siteGen C (smoothPart C β z c s) y| ≤ K * (s' - s) ^ 2) ∧
      |siteGen C (fun x => χ x * smoothPart C β z c s x) y -
        χ y * siteGen C (smoothPart C β z c s) y| ≤
          if ‖y‖ ≤ R + C.range then K * (β⁻¹ * R ^ (-(d : ℝ))) else 0 := by
  obtain ⟨K₁, hK₁, hle⟩ := later_le C
  obtain ⟨K_step, hKstep, hstep⟩ := later_step C
  obtain ⟨K₂, hK₂, hsec⟩ := later_second C
  let C₂ : ℝ := K₁
  let C₃ : ℝ := 3 * |K₀| * (C.range : ℝ) * K₁ * (1 + (C.range : ℝ)) ^ ((d : ℝ) - 2) + K_step
  let C₄ : ℝ := (C.spin / 2) * C.wSite * K₂
  let C₅ : ℝ := (2 * C.spin * C.wSite) ^ 2 * K₁
  let C₆ : ℝ := (C.spin / 2) * C.wSite *
      (|K₀| * (C.range : ℝ) ^ 2 * K₁ * (4 : ℝ) ^ ((d : ℝ) - 2) +
        2 * |K₀| * (C.range : ℝ) * K_step * (4 : ℝ) ^ ((d : ℝ) - 1))
  let K : ℝ := max 1 (max C₂ (max C₃ (max C₄ (max C₅ C₆))))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKC₂ : C₂ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC₃ : C₃ ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hKC₄ : C₄ ≤ K := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hKC₅ : C₅ ≤ K := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hKC₆ : C₆ ≤ K := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨K, hK1, ?_⟩
  intro β z c R χ hβ hz hz1 hc hc1 hβR hRrange hχ s hs hsβ y
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hβ_pos : 0 < β := by linarith
  have hR_pos : 0 < R := by linarith
  have hpart_le : ∀ u, 0 ≤ u → u ≤ β → ∀ x, smoothPart C β z c u x ≤ K₁ * Sums.smoothG β x := by
    intro u hu huβ x
    have hl := hle β z u x hβ hz hz1 hu huβ
    have hG_nn := smoothG_nonneg hβ x
    have hl1 : later C β z u x ≤ K₁ * Sums.smoothG β x := by
      calc later C β z u x ≤ K₁ * z * Sums.smoothG β x := hl
        _ ≤ K₁ * 1 * Sums.smoothG β x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hK₁.le) hG_nn
        _ = K₁ * Sums.smoothG β x := by ring
    calc smoothPart C β z c u x = c / (C.S_twice : ℝ) * later C β z u x := rfl
      _ ≤ 1 * (K₁ * Sums.smoothG β x) :=
          mul_le_mul hq_le hl1 (later_nonneg C hβ hz hu x) zero_le_one
      _ = K₁ * Sums.smoothG β x := one_mul _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hq_nn (later_nonneg C hβ hz hs y)
  · exact mul_le_mul_of_nonneg_left (later_le_zero_origin C hβ hz hz1 hs hsβ y) hq_nn
  · calc smoothPart C β z c s y ≤ C₂ * Sums.smoothG β y := hpart_le s hs hsβ y
      _ ≤ K * Sums.smoothG β y := mul_le_mul_of_nonneg_right hKC₂ (smoothG_nonneg hβ y)
  · intro v hv
    have h := smoothPart_cut_step C hK₁ hKstep hle hstep hβ hz hz1 hc hc1 hβR hRrange hχ hs hsβ y hv
    exact le_trans h (mul_le_mul_of_nonneg_right hKC₃ (smoothW_nonneg hβ y))
  · intro s' hs' hs'β
    have h := smoothPart_time_lip C hK₂ hsec hβ hz hz1 hc hc1 hs hsβ hs' hs'β y
    have hfac_nn : 0 ≤ |s' - s| * (Sums.smoothW β y / Real.sqrt β) :=
      mul_nonneg (abs_nonneg _) (div_nonneg (smoothW_nonneg hβ y) (Real.sqrt_nonneg β))
    calc |smoothPart C β z c s' y - smoothPart C β z c s y|
        ≤ C₄ * |s' - s| * (Sums.smoothW β y / Real.sqrt β) := h
      _ = C₄ * (|s' - s| * (Sums.smoothW β y / Real.sqrt β)) := by ring
      _ ≤ K * (|s' - s| * (Sums.smoothW β y / Real.sqrt β)) :=
          mul_le_mul_of_nonneg_right hKC₄ hfac_nn
      _ = K * |s' - s| * (Sums.smoothW β y / Real.sqrt β) := by ring
  · intro s' hs' hs'β
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) β, ∀ x, |smoothPart C β z c u x| ≤ K₁ := by
      intro u hu x
      have hnn : 0 ≤ smoothPart C β z c u x := mul_nonneg hq_nn (later_nonneg C hβ hz hu.1 x)
      rw [abs_of_nonneg hnn]
      calc smoothPart C β z c u x ≤ K₁ * Sums.smoothG β x := hpart_le u hu.1 hu.2 x
        _ ≤ K₁ * 1 := mul_le_mul_of_nonneg_left (smoothG_le_one C.hd hβ x) hK₁.le
        _ = K₁ := mul_one _
    have ht := heat_taylor C hK₁.le
      (fun x => continuousOn_const.mul (later_continuousOn C hβ hz hz1 x))
      (fun u hu x => smoothPart_hasDerivAt C hβ hz hz1 hu.1 hu.2 x)
      hbound ⟨hs, hsβ⟩ ⟨hs', hs'β⟩ y
    exact le_trans ht (mul_le_mul_of_nonneg_right hKC₅ (sq_nonneg _))
  · split_ifs with hy
    · by_cases hy_lo : ‖y‖ + (C.range : ℝ) < R / 2
      · rw [siteGen_commutator_eq_zero_of_lt C hχ hy_lo, abs_zero]
        have hK_nn : 0 ≤ K := by linarith
        exact mul_nonneg hK_nn (mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg hR_pos.le _))
      · push_neg at hy_lo
        have h := smoothPart_commutator_bound C hK₁ hKstep hle hstep hβ hz hz1 hc hc1
          hβR hRrange hχ hs hsβ y hy_lo
        exact le_trans h (mul_le_mul_of_nonneg_right hKC₆
          (mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg hR_pos.le _)))
    · push_neg at hy
      rw [siteGen_commutator_eq_zero_of_gt C hχ hy, abs_zero]

/-- **The part that starts at one slot.** -/
theorem point_space (K₀ : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (β c R : ℝ) (χ : (Fin d → ℤ) → ℝ),
    1 ≤ β → 0 ≤ c → c ≤ 1 → β ≤ R → 4 * C.range ≤ R → Cut K₀ R χ →
    ∀ s, 0 ≤ s → s ≤ β → ∀ y,
      0 ≤ pointPart C c s y ∧ pointPart C c s y ≤ c / C.S_twice ∧
      Real.exp (-(s * (C.spin * C.wSite))) ≤ siteKernel C s 0 ∧
      Real.exp (-(s * (C.spin * C.wSite))) ≤ K * (1 + s) ^ (-((d : ℝ) + 2) / 2) ∧
      pointPart C c s y ≤ K * pointSize d 0 s y ∧
      (∀ v ∈ C.support, |χ (y + v) * pointPart C c s (y + v) - χ y * pointPart C c s y| ≤
        K * pointSize d 1 s y) ∧
      (∀ s', s ≤ s' → s' ≤ β → |pointPart C c s' y - pointPart C c s y| ≤
        K * (s' - s) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y)) ∧
      (∀ s', s ≤ s' → s' ≤ β → |pointPart C c s' y - pointPart C c s y -
        (s' - s) * siteGen C (pointPart C c s) y| ≤ K * (s' - s) ^ 2) ∧
      |siteGen C (fun x => χ x * pointPart C c s x) y - χ y * siteGen C (pointPart C c s) y| ≤
          (if R / 2 ≤ ‖y‖ + C.range ∧ ‖y‖ ≤ R + C.range then
            K * (R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y) else 0) ∧
      (if R / 2 ≤ ‖y‖ + C.range then K * (R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y)
        else 0) ≤ K ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) := by
  obtain ⟨K_exp, hKexp, hexp⟩ := exp_decay_rpow_bound C
  obtain ⟨K₁, hK₁, hle⟩ := siteKernel_le C
  obtain ⟨K_step, hKstep, hstep⟩ := siteKernel_step C
  obtain ⟨K₂, hK₂, hsec⟩ := siteKernel_second C
  obtain ⟨K_tail, hKtail, htail⟩ := pointSize_tail_bound C
  let C₃ : ℝ := K_exp
  let C₄ : ℝ := K₁
  let C₅ : ℝ := 2 * |K₀| * (C.range : ℝ) * K₁ * Real.exp (C.range : ℝ) + K_step
  let C₆ : ℝ := (C.spin / 2) * C.wSite * K₂
  let C₇ : ℝ := (2 * C.spin * C.wSite) ^ 2
  let C₈ : ℝ := (C.spin / 2) * C.wSite *
      (2 * |K₀| * (C.range : ℝ) * K_step + |K₀| * (C.range : ℝ) ^ 2 * K₁)
  let C₉ : ℝ := K_tail
  let K : ℝ := max 1 (max C₃ (max C₄ (max C₅ (max C₆ (max C₇ (max C₈ C₉))))))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKC₃ : C₃ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC₄ : C₄ ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hKC₅ : C₅ ≤ K := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hKC₆ : C₆ ≤ K := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hKC₇ : C₇ ≤ K := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hKC₈ : C₈ ≤ K := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
  have hKC₉ : C₉ ≤ K := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
  refine ⟨K, hK1, ?_⟩
  intro β c R χ hβ hc hc1 hβR hRrange hχ s hs hsβ y
  have hq_nn : 0 ≤ c / (C.S_twice : ℝ) := coeff_nonneg C hc
  have hq_le : c / (C.S_twice : ℝ) ≤ 1 := coeff_le_one C hc1
  have hβ_pos : 0 < β := by linarith
  have hR_pos : 0 < R := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hq_nn (siteKernel_nonneg C hs y)
  · calc pointPart C c s y = c / (C.S_twice : ℝ) * siteKernel C s y := rfl
      _ ≤ c / (C.S_twice : ℝ) * 1 := mul_le_mul_of_nonneg_left (siteKernel_le_one C hs y) hq_nn
      _ = c / (C.S_twice : ℝ) := mul_one _
  · exact exp_neg_le_siteKernel_origin C s
  · exact le_trans (hexp s hs) (mul_le_mul_of_nonneg_right hKC₃ (Real.rpow_nonneg (by linarith) _))
  · have hk : siteKernel C s y ≤ K₁ * pointSize d 0 s y := by
      have h1 := le_trans (le_abs_self _) (hle s y hs)
      simpa [pointSize, mul_assoc] using h1
    calc pointPart C c s y = c / (C.S_twice : ℝ) * siteKernel C s y := rfl
      _ ≤ 1 * (C₄ * pointSize d 0 s y) := mul_le_mul hq_le hk (siteKernel_nonneg C hs y) zero_le_one
      _ = C₄ * pointSize d 0 s y := one_mul _
      _ ≤ K * pointSize d 0 s y := mul_le_mul_of_nonneg_right hKC₄ (pointSize_nonneg 0 hs y)
  · intro v hv
    have h := pointPart_cut_step C hK₁ hKstep hle hstep hβ hc hc1 hβR hχ hs hsβ y hv
    exact le_trans h (mul_le_mul_of_nonneg_right hKC₅ (pointSize_nonneg 1 hs y))
  · intro s' hss' hs'β
    have h := pointPart_time_lip C hK₂ hsec hc hc1 hs hss' hs'β y
    have hfac_nn : 0 ≤ (s' - s) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) :=
      mul_nonneg (sub_nonneg.mpr hss')
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _))
    calc |pointPart C c s' y - pointPart C c s y|
        ≤ C₆ * (s' - s) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) := h
      _ = C₆ * ((s' - s) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y)) := by ring
      _ ≤ K * ((s' - s) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y)) :=
          mul_le_mul_of_nonneg_right hKC₆ hfac_nn
      _ = K * (s' - s) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay s' y) := by ring
  · intro s' hss' hs'β
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) β, ∀ x, |pointPart C c u x| ≤ 1 := by
      intro u hu x
      have hnn : 0 ≤ pointPart C c u x := mul_nonneg hq_nn (siteKernel_nonneg C hu.1 x)
      rw [abs_of_nonneg hnn]
      calc pointPart C c u x = c / (C.S_twice : ℝ) * siteKernel C u x := rfl
        _ ≤ 1 * 1 := mul_le_mul hq_le (siteKernel_le_one C hu.1 x) (siteKernel_nonneg C hu.1 x) zero_le_one
        _ = 1 := one_mul 1
    have ht := heat_taylor C zero_le_one
      (fun x => (continuous_iff_continuousAt.mpr fun t =>
        (pointPart_hasDerivAt C c t x).continuousAt).continuousOn)
      (fun u _ x => pointPart_hasDerivAt C c u x)
      hbound ⟨hs, hsβ⟩ ⟨le_trans hs hss', hs'β⟩ y
    rw [mul_one] at ht
    exact le_trans ht (mul_le_mul_of_nonneg_right hKC₇ (sq_nonneg _))
  · split_ifs with hy
    · have h := pointPart_commutator_bound C hK₁ hKstep hle hstep hc hc1 hR_pos hχ hs y
      have hsum_nn : 0 ≤ R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y :=
        add_nonneg (mul_nonneg (inv_nonneg.mpr hR_pos.le) (pointSize_nonneg 1 hs y))
          (mul_nonneg (sq_nonneg _) (pointSize_nonneg 0 hs y))
      exact le_trans h (mul_le_mul_of_nonneg_right hKC₈ hsum_nn)
    · by_cases hy1 : R / 2 ≤ ‖y‖ + (C.range : ℝ)
      · have hy2 : R + (C.range : ℝ) < ‖y‖ := by
          have : ¬ ‖y‖ ≤ R + (C.range : ℝ) := fun h => hy ⟨hy1, h⟩
          linarith
        rw [siteGen_commutator_eq_zero_of_gt C hχ hy2, abs_zero]
      · push_neg at hy1
        rw [siteGen_commutator_eq_zero_of_lt C hχ hy1, abs_zero]
  · split_ifs with hy
    · have h := htail β R s y hβ hβR hRrange hs hsβ hy
      have hK_nn : 0 ≤ K := by linarith
      have hrhs_nn : 0 ≤ β⁻¹ * R ^ (-(2 * (d : ℝ))) :=
        mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg hR_pos.le _)
      calc K * (R⁻¹ * pointSize d 1 s y + R⁻¹ ^ 2 * pointSize d 0 s y)
          ≤ K * (C₉ * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) := mul_le_mul_of_nonneg_left h hK_nn
        _ ≤ K * (K * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKC₉ hrhs_nn) hK_nn
        _ = K ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) := by ring
    · have hK_nn : 0 ≤ K := by linarith
      exact mul_nonneg (sq_nonneg K)
        (mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Real.rpow_nonneg hR_pos.le _))

end HeisenbergDyson.Heat
