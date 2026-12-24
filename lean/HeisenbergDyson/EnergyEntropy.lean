-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.StripGlue
public import HeisenbergDyson.DynamicsSeries

@[expose] public section

/-!
# Time invariance and the energy-entropy balance of KMS states
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg

namespace HeisenbergDyson

variable {d : ℕ} {C : FiniteRangeCoupling d} {β : ℝ} {ω : State d C.S_twice}

private lemma dynamics_zero (C : FiniteRangeCoupling d) (A : QuasiLocal d C.S_twice) :
    dynamics C 0 A = A := by
  have h1 := localDynamics_tendsto C 0 A
  have h2 : Tendsto (fun N : ℕ => localDynamics C (cube d N) 0 A) atTop (𝓝 A) := by
    simpa only [localDynamics_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => A) atTop (𝓝 A))
  exact tendsto_nhds_unique h1 h2

/-- **A KMS state is invariant under the dynamics.** -/
theorem kms_invariant (h : IsKMS C β ω) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    ω.functional (dynamics C t A) = ω.functional A := by
  rcases h with ⟨hβ, hKMS⟩
  rcases hKMS 1 A with ⟨F, hc, hd, hb, h0, hβ_eq⟩
  have he : ∀ s : ℝ, F s = F ((s : ℂ) + Complex.I * β) := by
    intro s
    rw [h0 s, hβ_eq s, one_mul, mul_one]
  have hconst := Strip.strip_const hβ hc hd hb he t
  rw [h0 t, one_mul] at hconst
  have h00 := h0 0
  simp only [Complex.ofReal_zero, one_mul, dynamics_zero] at h00
  rw [hconst, h00]

private lemma complex_norm_sq_eq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  let r : ℝ := u.re ^ 2 + u.im ^ 2
  have hr : 0 ≤ r := add_nonneg (sq_nonneg u.re) (sq_nonneg u.im)
  have h1 : star u * u = (r : ℂ) := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      dsimp only [r]
      ring
    · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have h2 : ‖u‖ ^ 2 = ‖(r : ℂ)‖ := by
    rw [← h1, norm_mul, norm_star, sq]
  simpa [Real.norm_eq_abs, abs_of_nonneg hr] using h2

private lemma state_map_add {ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A + B) = ω.functional A + ω.functional B :=
  map_add ω.functional A B

private lemma state_map_sub {ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A - B) = ω.functional A - ω.functional B :=
  map_sub ω.functional A B

private lemma state_map_smul {ℓ : ℕ} (ω : State d ℓ) (c : ℂ) (A : QuasiLocal d ℓ) :
    ω.functional (c • A) = c * ω.functional A := by
  simpa only [smul_eq_mul] using map_smul ω.functional c A

private lemma linear_expand_quad {R : Type*} [NormedRing R] [StarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R]
    (f : R → ℂ) (hf_add : ∀ A B, f (A + B) = f A + f B)
    (hf_smul : ∀ (c : ℂ) A, f (c • A) = c * f A) (X Y : R) (c : ℂ) :
    f (star (X + c • Y) * (X + c • Y)) =
      f (star X * X) + c * f (star X * Y) +
        star c * f (star Y * X) + (star c * c) * f (star Y * Y) := by
  have h : star (X + c • Y) * (X + c • Y) =
      star X * X + c • (star X * Y) + star c • (star Y * X) + (star c * c) • (star Y * Y) := by
    rw [star_add, star_smul, add_mul, mul_add, mul_add,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← add_assoc]
  rw [h, hf_add, hf_add, hf_add, hf_smul, hf_smul, hf_smul]

private lemma state_expand_quad {ℓ : ℕ} (ω : State d ℓ) (X Y : QuasiLocal d ℓ) (c : ℂ) :
    ω.functional (star (X + c • Y) * (X + c • Y)) =
      ω.functional (star X * X) + c * ω.functional (star X * Y) +
        star c * ω.functional (star Y * X) + (star c * c) * ω.functional (star Y * Y) :=
  linear_expand_quad (⇑ω.functional) (state_map_add ω) (state_map_smul ω) X Y c

private lemma state_conj_symm {ℓ : ℕ} (ω : State d ℓ) (X Y : QuasiLocal d ℓ) :
    (ω.functional (star Y * X)).re = (ω.functional (star X * Y)).re ∧
      (ω.functional (star Y * X)).im = -(ω.functional (star X * Y)).im := by
  set p := ω.functional (star X * X)
  set q := ω.functional (star Y * Y)
  set u := ω.functional (star X * Y)
  set v := ω.functional (star Y * X)
  have hp : p.im = 0 := (ω.positive X).1
  have hq : q.im = 0 := (ω.positive Y).1
  have him (c : ℂ) : (p + c * u + star c * v + (star c * c) * q).im = 0 := by
    have hpos := (ω.positive (X + c • Y)).1
    rw [state_expand_quad] at hpos
    exact hpos
  constructor
  · have hI := him Complex.I
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, hp, hq] at hI
    linarith
  · have h1 := him 1
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, hp, hq] at h1
    linarith

private lemma state_cauchy_schwarz {ℓ : ℕ} (ω : State d ℓ) (X Y : QuasiLocal d ℓ) :
    ‖ω.functional (star X * Y)‖ ^ 2 ≤
      (ω.functional (star X * X)).re * (ω.functional (star Y * Y)).re := by
  set p := ω.functional (star X * X)
  set q := ω.functional (star Y * Y)
  set u := ω.functional (star X * Y)
  set v := ω.functional (star Y * X)
  have hq : q.im = 0 ∧ 0 ≤ q.re := ω.positive Y
  obtain ⟨hv_re, hv_im⟩ := state_conj_symm ω X Y
  change v.re = u.re at hv_re
  change v.im = -u.im at hv_im
  set n : ℝ := u.re ^ 2 + u.im ^ 2
  have hquad (t : ℝ) : 0 ≤ p.re + 2 * t * n + t ^ 2 * n * q.re := by
    let c : ℂ := (t : ℂ) * star u
    have hpos := (ω.positive (X + c • Y)).2
    rw [state_expand_quad] at hpos
    change 0 ≤ (p + c * u + star c * v + (star c * c) * q).re at hpos
    have hre : (p + c * u + star c * v + (star c * c) * q).re =
        p.re + 2 * t * n + t ^ 2 * n * q.re := by
      simp only [c, n, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        hv_re, hv_im, hq.1]
      ring
    linarith
  rw [complex_norm_sq_eq]
  change n ≤ p.re * q.re
  by_cases hq0 : q.re = 0
  · rw [hq0, mul_zero]
    by_contra hlt
    push_neg at hlt
    have hn0 : n ≠ 0 := ne_of_gt hlt
    have hneg := hquad (-(p.re + 1) / (2 * n))
    rw [hq0, mul_zero, add_zero] at hneg
    have hcalc : 2 * (-(p.re + 1) / (2 * n)) * n = -(p.re + 1) := by
      calc 2 * (-(p.re + 1) / (2 * n)) * n
          = (-(p.re + 1) / (2 * n)) * (2 * n) := by ring
        _ = -(p.re + 1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn0)
    linarith
  · have hval := hquad (-1 / q.re)
    have hmul : 0 ≤ (p.re + 2 * (-1 / q.re) * n + (-1 / q.re) ^ 2 * n * q.re) * q.re :=
      mul_nonneg hval hq.2
    have hsimp : (p.re + 2 * (-1 / q.re) * n + (-1 / q.re) ^ 2 * n * q.re) * q.re =
        p.re * q.re - n := by
      have h1 : (-1 / q.re) * q.re = -1 := div_mul_cancel₀ _ hq0
      calc (p.re + 2 * (-1 / q.re) * n + (-1 / q.re) ^ 2 * n * q.re) * q.re
          = p.re * q.re + 2 * ((-1 / q.re) * q.re) * n + ((-1 / q.re) * q.re) ^ 2 * n := by ring
        _ = p.re * q.re - n := by rw [h1]; ring
    linarith

private lemma state_cauchy_schwarz_mul {ℓ : ℕ} (ω : State d ℓ) (X Y : QuasiLocal d ℓ) :
    ‖ω.functional (X * Y)‖ ^ 2 ≤
      (ω.functional (X * star X)).re * (ω.functional (star Y * Y)).re := by
  simpa [star_star] using state_cauchy_schwarz ω (star X) Y

private lemma kms_norm_lower_bound (h : IsKMS C β ω) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    ‖ω.functional (star A * dynamics C t A)‖ ≤ (ω.functional (star A * A)).re := by
  set a : ℝ := (ω.functional (star A * A)).re
  have hcs := state_cauchy_schwarz ω A (dynamics C t A)
  have hdyn_alg : dynamics C t (star A * A) = star (dynamics C t A) * dynamics C t A := by
    rw [dynamics_mul C t (star A) A, dynamics_star C t A]
  have hdyn : ω.functional (star (dynamics C t A) * dynamics C t A) =
      ω.functional (star A * A) :=
    (congrArg ω.functional hdyn_alg.symm).trans (kms_invariant h t (star A * A))
  rw [hdyn] at hcs
  change ‖ω.functional (star A * dynamics C t A)‖ ^ 2 ≤ a * a at hcs
  by_contra hlt
  push_neg at hlt
  nlinarith [(ω.positive A).2]

private lemma kms_norm_upper_bound (h : IsKMS C β ω) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    ‖ω.functional (dynamics C t A * star A)‖ ≤ (ω.functional (A * star A)).re := by
  set b : ℝ := (ω.functional (A * star A)).re
  have hb0 : 0 ≤ b := by
    have := (ω.positive (star A)).2
    rwa [star_star] at this
  have hcs := state_cauchy_schwarz_mul ω (dynamics C t A) (star A)
  have hdyn_alg : dynamics C t (A * star A) = dynamics C t A * star (dynamics C t A) := by
    rw [dynamics_mul C t A (star A), dynamics_star C t A]
  have hdyn : ω.functional (dynamics C t A * star (dynamics C t A)) =
      ω.functional (A * star A) :=
    (congrArg ω.functional hdyn_alg.symm).trans (kms_invariant h t (A * star A))
  rw [hdyn, star_star] at hcs
  change ‖ω.functional (dynamics C t A * star A)‖ ^ 2 ≤ b * b at hcs
  by_contra hlt
  push_neg at hlt
  nlinarith [hb0]

private lemma state_comp_hasDerivAt {ℓ : ℕ} (ω : State d ℓ)
    {g : ℂ → QuasiLocal d ℓ} {g' : QuasiLocal d ℓ} {x : ℂ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => ω.functional (g z)) (ω.functional g') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have h := (ω.functional.continuous.tendsto g').comp hg
  change Tendsto (fun t : ℂ => ω.functional (t⁻¹ • (g (x + t) - g x))) (𝓝[≠] 0)
    (𝓝 (ω.functional g')) at h
  have heq : (fun t : ℂ => ω.functional (t⁻¹ • (g (x + t) - g x))) =
      (fun t : ℂ => t⁻¹ • (ω.functional (g (x + t)) - ω.functional (g x))) := by
    funext t
    rw [state_map_smul, state_map_sub, smul_eq_mul]
  rwa [heq] at h

private lemma energy_entropy_zero {Λ : Finset (Fin d → ℤ)} {A : QuasiLocal d C.S_twice}
    (ha0 : (ω.functional (star A * A)).re = 0) :
    ((ω.functional (A * star A)).re = 0 → (ω.functional (star A * A)).re = 0) ∧
      (ω.functional (star A * A)).re *
          Real.log ((ω.functional (star A * A)).re / (ω.functional (A * star A)).re) ≤
        β * (ω.functional (star A * localGenerator C Λ A)).im := by
  refine ⟨fun _ => ha0, ?_⟩
  have hcs := state_cauchy_schwarz ω A (localGenerator C Λ A)
  rw [ha0, zero_mul] at hcs
  have hDnorm : ‖ω.functional (star A * localGenerator C Λ A)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  have hD0 : ω.functional (star A * localGenerator C Λ A) = 0 := norm_eq_zero.mp hDnorm
  rw [ha0, zero_mul, hD0, Complex.zero_im, mul_zero]

private lemma energy_entropy_analytic (ω : State d C.S_twice) {F Λ : Finset (Fin d → ℤ)}
    (hΛ : interactionNeighborhood C F ⊆ Λ) {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localAlgebra d C.S_twice (F : Set (Fin d → ℤ))) :
    ∃ r > 0, ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < r → ω.functional (star A * dynamics C t A) = Φ t) ∧
      HasDerivAt Φ (ω.functional (star A * localGenerator C Λ A)) 0 := by
  rcases dynamics_series C hΛ hA with ⟨r, hr, Φ₀, hΦ₀_diff, hΦ₀_eq, hΦ₀_deriv⟩
  refine ⟨r, hr, fun z => ω.functional (star A * Φ₀ z), ?_, ?_, ?_⟩
  · intro z hz
    have hdz : DifferentiableAt ℂ Φ₀ z :=
      hΦ₀_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    exact (state_comp_hasDerivAt ω
      (hdz.hasDerivAt.const_mul (star A))).differentiableAt.differentiableWithinAt
  · intro t ht
    exact congrArg (fun X => ω.functional (star A * X)) (hΦ₀_eq t ht).symm
  · exact state_comp_hasDerivAt ω (hΦ₀_deriv.const_mul (star A))

private lemma energy_entropy_pos_aux {a b β c : ℝ} (ha_pos : 0 < a) (hb_nonneg : 0 ≤ b)
    (hslope : ∀ b' : ℝ, 0 < b' → b ≤ b' → a * Real.log (a / b') ≤ β * c) :
    (b = 0 → a = 0) ∧ a * Real.log (a / b) ≤ β * c := by
  have hb_ne : b ≠ 0 := by
    intro hb0
    let b' : ℝ := a * Real.exp (-(β * c / a + 1))
    have hb'_pos : 0 < b' := mul_pos ha_pos (Real.exp_pos _)
    have hbb' : b ≤ b' := by rw [hb0]; exact le_of_lt hb'_pos
    have hle := hslope b' hb'_pos hbb'
    have hdiv : a / b' = Real.exp (β * c / a + 1) := by
      dsimp only [b']
      rw [div_mul_eq_div_div, div_self (ne_of_gt ha_pos), one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp] at hle
    have hmul_eq : a * (β * c / a + 1) = β * c + a := by
      rw [mul_add, mul_comm a (β * c / a), div_mul_cancel₀ _ (ne_of_gt ha_pos), mul_one]
    linarith
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb_ne)
  exact ⟨fun hb0 => absurd hb0 hb_ne, hslope b hb_pos le_rfl⟩

/-- **The energy-entropy balance** (9.20). The volume `Λ` contains all bonds that meet the support `F`
of `A`; `localGenerator C Λ A = i [H_Λ, A]`. -/
theorem energy_entropy (h : IsKMS C β ω) {F Λ : Finset (Fin d → ℤ)}
    (hΛ : interactionNeighborhood C F ⊆ Λ) {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localAlgebra d C.S_twice (F : Set (Fin d → ℤ))) :
    ((ω.functional (A * star A)).re = 0 → (ω.functional (star A * A)).re = 0) ∧
      (ω.functional (star A * A)).re *
          Real.log ((ω.functional (star A * A)).re / (ω.functional (A * star A)).re) ≤
        β * (ω.functional (star A * localGenerator C Λ A)).im := by
  by_cases ha0 : (ω.functional (star A * A)).re = 0
  · exact energy_entropy_zero ha0
  · set a : ℝ := (ω.functional (star A * A)).re
    set b : ℝ := (ω.functional (A * star A)).re
    have ha_pos : 0 < a := lt_of_le_of_ne (ω.positive A).2 (Ne.symm ha0)
    have hb_nonneg : 0 ≤ b := by
      have := (ω.positive (star A)).2
      rwa [star_star] at this
    rcases h.2 (star A) A with ⟨G, hc, hd, hK, hG0, hGβ⟩
    have hGa : ∀ t : ℝ, ‖G t‖ ≤ a := fun t => by
      rw [hG0 t]; exact kms_norm_lower_bound h t A
    have hGb : ∀ t : ℝ, ‖G ((t : ℂ) + Complex.I * β)‖ ≤ b := fun t => by
      rw [hGβ t]; exact kms_norm_upper_bound h t A
    have hG_zero : G 0 = (a : ℂ) := by
      have h0 := hG0 0
      simp only [Complex.ofReal_zero, dynamics_zero] at h0
      rw [h0]
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact (ω.positive A).1
    rcases energy_entropy_analytic ω hΛ hA with ⟨r, hr, Φ, hΦ_diff, hΦ_eq, hΦ_deriv⟩
    have heq : ∀ t : ℝ, |t| < r → G t = Φ t := fun t ht => by
      rw [hG0 t, hΦ_eq t ht]
    have hslope : ∀ b' : ℝ, 0 < b' → b ≤ b' →
        a * Real.log (a / b') ≤ β * (ω.functional (star A * localGenerator C Λ A)).im :=
      fun b' hb'_pos hbb' =>
        Strip.strip_slope h.1 hc hd hK ha_pos hb'_pos hGa (fun t => (hGb t).trans hbb')
          hG_zero hr hΦ_diff heq hΦ_deriv
    exact energy_entropy_pos_aux ha_pos hb_nonneg hslope

end HeisenbergDyson
