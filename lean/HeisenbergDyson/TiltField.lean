-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TiltSpectrum
import HeisenbergDyson.TiltStrip
import HeisenbergDyson.TiltTurn

/-!
# Exponential moments in a small field

In the field `b / β` the logarithm of the mean of `exp (b x D)`, `D = ∑ f_x S_x^1`, is at most `b V` as
long as `x² exp (c (1 + |x|))` times the scaled variance of `D` is at most one.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open HeisenbergFerromagnet

namespace HeisenbergDyson.Tilt

open private totalSpin_isHermitian matrix_commute_exp_left matrix_commute_exp_right exp_add_self
  exp_isHermitian_posSemidef_and_trace_pos commute_smul_left from HeisenbergDyson.SpinRotation

variable {k : ℕ}

/-- The Gibbs matrix in the field `b / β`, with half of the field on each side. -/
lemma gibbs_split {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : Commute H (totalSpin ℓ 2)) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    NormedSpace.exp (-(β : ℂ) • (H - ((b / β : ℝ) : ℂ) • totalSpin ℓ 2)) =
      NormedSpace.exp (-(β : ℂ) • H) * (NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2)) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hhalf : (b / 2 : ℂ) • totalSpin (X := X) ℓ 2 + (b / 2 : ℂ) • totalSpin ℓ 2 =
      (b : ℂ) • totalSpin ℓ 2 := by rw [← add_smul, add_halves]
  have harg : -(β : ℂ) • (H - ((b / β : ℝ) : ℂ) • totalSpin ℓ 2) =
      -(β : ℂ) • H + (b : ℂ) • totalSpin ℓ 2 := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    push_cast
    field_simp
  rw [← exp_add_self, hhalf, harg]
  exact exp_add_commute ((commute_smul_left _ hH).smul_right _)

/-- The trace with half of the field on each side is the trace against the Gibbs matrix. -/
lemma split_trace {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : Commute H (totalSpin ℓ 2)) {β : ℝ} (hβ : 0 < β) (b : ℝ) (O : Observable X ℓ) :
    (NormedSpace.exp (-(β : ℂ) • H) * NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2) * O *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2)).trace =
      (O * NormedSpace.exp (-(β : ℂ) • (H - ((b / β : ℝ) : ℂ) • totalSpin ℓ 2))).trace := by
  rw [gibbs_split hH hβ b]
  have hc : Commute (NormedSpace.exp (-(β : ℂ) • H))
      (NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2)) :=
    matrix_commute_exp_right (matrix_commute_exp_left ((commute_smul_left _ hH).smul_right _))
  generalize NormedSpace.exp (-(β : ℂ) • H) = G at hc ⊢
  generalize NormedSpace.exp ((b / 2 : ℂ) • totalSpin (X := X) ℓ 2) = E at hc ⊢
  calc (G * E * O * E).trace = (E * (G * E * O)).trace := Matrix.trace_mul_comm _ _
    _ = (E * G * E * O).trace := by simp only [Matrix.mul_assoc]
    _ = (G * E * E * O).trace := by rw [← hc.eq]
    _ = (O * (G * E * E)).trace := Matrix.trace_mul_comm _ _
    _ = (O * (G * (E * E))).trace := by simp only [Matrix.mul_assoc]

lemma card_site (L : ℕ) [NeZero L] :
    (Fintype.card (TorusSite (k + 1) L) : ℝ) = (L : ℝ) ^ (k + 1) := by
  simp [TorusSite, ZMod.card]

/-- The quadratic form of a weighted sum of spins is at most `S V`. -/
lemma weightedSpin_quad (ℓ L : ℕ) [NeZero L] (a : Fin 3) (f : TorusSite (k + 1) L → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (w : (TorusSite (k + 1) L → Fin (ℓ + 1)) → ℂ) :
    |(star w ⬝ᵥ (Torus.weightedSpin ℓ L a f *ᵥ w)).re| ≤
      ((ℓ : ℝ) / 2) * (L : ℝ) ^ (k + 1) * (star w ⬝ᵥ w).re := by
  rw [← card_site (k := k) L]
  exact weighted_sum_quad_bound a f hf w

/-- The Gibbs matrix in the field `h` is positive, with a positive trace, and commutes with the third
component of the total spin. -/
lemma gibbs_facts {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : H.IsHermitian) (hHM : Commute H (totalSpin ℓ 2)) (β h : ℝ) :
    (NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))).PosSemidef ∧
      0 < (NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))).trace.re ∧
      Commute (NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))) (totalSpin ℓ 2) := by
  haveI : Nonempty (X → Fin (ℓ + 1)) := ⟨fun _ => 0⟩
  have hherm : (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, hH.eq, (totalSpin_isHermitian (X := X) (ℓ := ℓ) 2).eq]
    simp
  have h1 := exp_isHermitian_posSemidef_and_trace_pos hherm
  refine ⟨h1.1, h1.2, matrix_commute_exp_left (commute_smul_left _ ?_)⟩
  exact hHM.sub_left (commute_smul_left _ (Commute.refl _))

/-- **Exponential moments in a small field.** The hypothesis `hgrowth` is the statement of
`Strip.strip_growth` for the constant `c`, and `hstrip` that of `Torus.strip_ne_zero`. -/
theorem field_moment {ℓ L : ℕ} [NeZero L] {H : Observable (TorusSite (k + 1) L) ℓ}
    (hH : H.IsHermitian) (hHM : Commute H (totalSpin ℓ 2))
    (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {a₀ c β b E x : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β) (hb : 0 < b)
    (hgrowth : ∀ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Strip.strip a₀) → (∀ x : ℝ, (F x).im = 0) →
      (∀ x : ℝ, 0 ≤ (F x).re) → (∃ K : ℝ, ∀ x : ℝ, (F x).re ≤ K * (1 + |x|)) →
      (∀ x y : ℝ, |y| < a₀ → (F (x + y * Complex.I)).re ≤ (F x).re) → F 0 = 0 →
        ∀ x : ℝ, (F x).re ≤ x ^ 2 * Real.exp (c * (1 + |x|)) * (deriv (deriv F) 0).re)
    (hstrip : ∀ ζ : ℂ, |ζ.im| < a₀ →
      (NormedSpace.exp (-(β : ℂ) • H) * NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2) *
        NormedSpace.exp ((b * ζ) • Torus.weightedSpin ℓ L 0 f) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2)).trace ≠ 0)
    (hE : b * gibbsExpectation H β (b / β)
      (Torus.weightedSpin ℓ L 0 f * Torus.weightedSpin ℓ L 0 f) ≤ E * (L : ℝ) ^ (k + 1))
    (hx : x ^ 2 * Real.exp (c * (1 + |x|)) * E ≤ 1) :
    gibbsExpectation H β (b / β)
      (NormedSpace.exp (((b * x : ℝ) : ℂ) • Torus.weightedSpin ℓ L 0 f)) ≤
        Real.exp (b * (L : ℝ) ^ (k + 1)) := by
  obtain ⟨hA, hZ, hAM⟩ := gibbs_facts hH hHM β (b / β)
  obtain ⟨p, lam, hp, hsum, hlam, hexp, hsq⟩ := exists_law hA hZ
    (weightedSpin_isHermitian ℓ L 0 f) (weightedSpin_quad ℓ L 0 f hf)
  have hZne : (NormedSpace.exp (-(β : ℂ) • (H - ((b / β : ℝ) : ℂ) • totalSpin ℓ 2))).trace ≠ 0 :=
    fun h => by rw [h, Complex.zero_re] at hZ; exact lt_irrefl 0 hZ
  have hmean : ∀ t : ℝ, gibbsExpectation H β (b / β)
      (NormedSpace.exp (((b * t : ℝ) : ℂ) • Torus.weightedSpin ℓ L 0 f)) =
        ∑ i, p i * Real.exp (b * lam i * t) := by
    intro t
    rw [gibbsExpectation_eq_dec, hexp, mul_div_cancel_left₀ _ hZne, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
    congr 2
    ring
  have hV : 0 < (L : ℝ) ^ (k + 1) := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) _
  rw [hmean]
  refine expSum_growth (u := fun i => b * lam i) (B := b * ((ℓ : ℝ) / 2 * (L : ℝ) ^ (k + 1))) (E := E)
    hp hsum ha₀ (mul_pos hb hV) hgrowth (fun i => ?_) (fun ζ hζ h0 => ?_) (fun t => ?_) ?_ hx
  · rw [abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (hlam i) hb.le
  · refine hstrip ζ hζ ?_
    rw [split_trace hHM hβ, hexp]
    refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0)
    congr 2
    push_cast
    ring
  · rw [← hmean, ← hmean, gibbsExpectation_eq_dec, gibbsExpectation_eq_dec, mul_neg,
      Complex.ofReal_neg, trace_exp_neg ℓ L f hAM]
  · rw [gibbsExpectation_eq_dec, hsq, mul_div_cancel_left₀ _ hZne, Complex.ofReal_re] at hE
    calc ∑ i, p i * (b * lam i) ^ 2 = b * (b * ∑ i, p i * lam i ^ 2) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ b * (E * (L : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left hE hb.le
      _ = b * (L : ℝ) ^ (k + 1) * E := by ring

end HeisenbergDyson.Tilt
