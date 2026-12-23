-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Transverse
public import HeisenbergDyson.StripCurvature
public import HeisenbergDyson.TiltField
public import HeisenbergDyson.TiltChoice

@[expose] public section

/-!
# Exponential moments without field

Let `θ = R ^ (-5 / 2)` and `b = -log (1 - θ)`, so `b` is between `θ` and `2 θ`. In the field `b / β` the
transverse estimate bounds the curvature at zero of the logarithm of `⟨exp (b x D)⟩`. This logarithm is
holomorphic on a strip, so its growth up to `|x| ≤ κ log R` is controlled by the curvature at zero. Then
the field is removed at the price of a factor `exp (2 b S V)`, and a rotation of the axes gives the other
two components.
-/

noncomputable section
open scoped Classical BigOperators ComplexOrder
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus

variable {k : ℕ}

open HeisenbergDyson.Tilt

/-- The moment without field of the first component, from the variance in the field `b / β`. -/
private lemma first_component (C : FiniteRangeCoupling (k + 1)) {L : ℕ} [NeZero L]
    (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {a₀ c β b E x : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β) (hb : 0 < b)
    (hgrowth : ∀ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Strip.strip a₀) → (∀ x : ℝ, (F x).im = 0) →
      (∀ x : ℝ, 0 ≤ (F x).re) → (∃ K : ℝ, ∀ x : ℝ, (F x).re ≤ K * (1 + |x|)) →
      (∀ x y : ℝ, |y| < a₀ → (F (x + y * Complex.I)).re ≤ (F x).re) → F 0 = 0 →
        ∀ x : ℝ, (F x).re ≤ x ^ 2 * Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re)
    (hstrip : ∀ ζ : ℂ, |ζ.im| < a₀ →
      (NormedSpace.exp (-(β : ℂ) • torusHamiltonian C L) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin C.S_twice 2) *
        NormedSpace.exp ((b * ζ) • weightedSpin C.S_twice L 0 f) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin C.S_twice 2)).trace ≠ 0)
    (hE : b * gibbsExpectation (torusHamiltonian C L) β (b / β)
      (weightedSpin C.S_twice L 0 f * weightedSpin C.S_twice L 0 f) ≤ E * (L : ℝ) ^ (k + 1))
    (hx : x ^ 2 * Real.exp (c * (1 + |x|)) * E ≤ 1) :
    gibbsExpectation (torusHamiltonian C L) β 0
      (NormedSpace.exp (((b * x : ℝ) : ℂ) • weightedSpin C.S_twice L 0 f)) ≤
        Real.exp ((C.S_twice + 1) * b * (L : ℝ) ^ (k + 1)) := by
  obtain ⟨hH, hHM⟩ := torus_invariant C L
  have h1 := field_moment hH (hHM 2) f hf ha₀ hβ hb hgrowth hstrip hE hx
  haveI : Nonempty (TorusSite (k + 1) L → Fin (C.S_twice + 1)) := ⟨fun _ => 0⟩
  have h2 := zero_field_le_tilted hH (hHM 2)
    (exp_smul_real_posSemidef (weightedSpin_isHermitian C.S_twice L 0 f) (b * x)) hβ hb
  rw [card_site] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← Real.exp_add]
  congr 1
  ring

/-- The variance in the field `b / β`, with the factor `b ≤ 2 θ` in place of `θ`. -/
private lemma variance_factor {b θ G K r V : ℝ} (hG : 0 ≤ G) (hb : b ≤ 2 * θ)
    (h : θ * G ≤ K * r * V) : b * G ≤ 2 * K * r * V := by
  have h1 := mul_le_mul_of_nonneg_right hb hG
  linarith

/-- The mean of the square of the first component is not negative. -/
private lemma square_mean_nonneg (C : FiniteRangeCoupling (k + 1)) {L : ℕ} [NeZero L]
    (f : TorusSite (k + 1) L → ℝ) (β h : ℝ) :
    0 ≤ gibbsExpectation (torusHamiltonian C L) β h
      (weightedSpin C.S_twice L 0 f * weightedSpin C.S_twice L 0 f) := by
  obtain ⟨hH, hHM⟩ := torus_invariant C L
  obtain ⟨hA, hZ, -⟩ := gibbs_facts hH (hHM 2) β h
  rw [gibbsExpectation_eq_dec, div_trace_re hA.1]
  refine div_nonneg (posSemidef_trace_mul_nonneg ?_ hA) hZ.le
  have hD := Matrix.posSemidef_conjTranspose_mul_self (weightedSpin C.S_twice L 0 f)
  rwa [(weightedSpin_isHermitian C.S_twice L 0 f).eq] at hD

/-- **Exponential moments without field** (9.17), for all functions of mean zero in the cells and all
components of the spin. -/
theorem tilt (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ, β₀ ≤ β →
    ∃ (K κ : ℝ) (R₀ : ℕ), 1 ≤ K ∧ 0 < κ ∧ 2 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
      ∀ (cells : Cells (k + 1) L R) (f : TorusSite (k + 1) L → ℝ), (∀ x, |f x| ≤ 1) →
      (∀ c, ∑ x ∈ cells.sites c, f x = 0) → ∀ (a : Fin 3) (s : ℝ),
        |s| ≤ κ * (R : ℝ) ^ (-(5 / 2 : ℝ)) * Real.log R →
        gibbsExpectation (torusHamiltonian C L) β 0
          (NormedSpace.exp ((s : ℂ) • weightedSpin C.S_twice L a f)) ≤
            Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) := by
  obtain ⟨β₀, hβ₀, htrans⟩ := transverse hk C
  obtain ⟨a₀, ha₀, hstrip⟩ := strip_ne_zero C
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hstrip
  obtain ⟨c, hc, hgrowth⟩ := Strip.strip_growth ha₀
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  have hβpos : 0 < β := lt_of_lt_of_le hβ₀ hβ
  obtain ⟨K₁, R₁, hK₁, -, hvar⟩ := htrans β hβ
  obtain ⟨R₂, hR₂, hfac⟩ := growth_factor_le_one hc hK₁
  refine ⟨2 * (C.S_twice + 1), 1 / (160 * c), max (max R₁ R₂) L₀, ?_, by positivity,
    hR₂.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  · have : (0 : ℝ) ≤ C.S_twice := Nat.cast_nonneg _
    linarith
  intro R hR L _ hRL cells f hf hcell a s hs
  have hR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR₂' : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hL : L₀ ≤ L := ((le_max_right _ _).trans hR).trans hRL
  obtain ⟨hθ, -, hθb, hbθ, hb, hb1⟩ := theta_b_bounds (hR₂.trans hR₂')
  have hvarR := hvar R hR₁ L hRL cells f hf hcell
  have hstripL := hL₀ L hL β _ hβpos hb hb1 f hf
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  generalize -Real.log (1 - (R : ℝ) ^ (-(5 / 2 : ℝ))) = b at *
  generalize (R : ℝ) ^ (-(5 / 2 : ℝ)) = θ at *
  have hx : |s / b| ≤ 1 / (160 * c) * Real.log R := by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
    calc |s| ≤ 1 / (160 * c) * θ * Real.log R := hs
      _ = 1 / (160 * c) * Real.log R * θ := by ring
      _ ≤ 1 / (160 * c) * Real.log R * b := mul_le_mul_of_nonneg_left hθb (by positivity)
  have hmain := first_component C f hf ha₀ hβpos hb hgrowth hstripL
    (variance_factor (square_mean_nonneg C f β (b / β)) hbθ hvarR) (hfac R hR₂' (s / b) hx)
  rw [mul_div_cancel₀ s hb.ne'] at hmain
  rw [component_eq (torus_invariant C L).2 β s f a]
  refine hmain.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  calc ((C.S_twice : ℝ) + 1) * b ≤ (C.S_twice + 1) * (2 * θ) :=
        mul_le_mul_of_nonneg_left hbθ (by positivity)
    _ = 2 * (C.S_twice + 1) * θ := by ring

end HeisenbergDyson.Torus
