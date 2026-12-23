-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TiltGibbs
import HeisenbergDyson.SlotTrace
import HeisenbergDyson.TorusMesh

/-!
# Two rotations of a weighted sum of spins

The rotation by `π` about the third axis changes the sign of `∑ f_x S_x^1`. So the exponential moments of
this sum are even functions, in each state that commutes with the third component of the total spin.
The cyclic change of the axes shows that without field all three components have the same moments.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open HeisenbergFerromagnet

namespace HeisenbergDyson.Tilt

open private atSite_neg atSite_sub atSite_smul atSite_conjTranspose spinMatrix_isHermitian
  totalSpin_isHermitian matrix_commute_exp_left matrix_commute_exp_right
  exp_unitary_conjTranspose exp_unitary_mul_conjTranspose exp_unitary_conjTranspose_mul exp_conj_rot
  exp_conj_unitary trace_conj_comm commute_smul_left from HeisenbergDyson.SpinRotation

variable {k : ℕ}

lemma weightedSpin_isHermitian (ℓ L : ℕ) [NeZero L] (a : Fin 3) (f : TorusSite (k + 1) L → ℝ) :
    (Torus.weightedSpin ℓ L a f).IsHermitian := by
  change (Torus.weightedSpin ℓ L a f)ᴴ = Torus.weightedSpin ℓ L a f
  simp only [Torus.weightedSpin, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [atSite_conjTranspose, (spinMatrix_isHermitian a).eq, Complex.star_def, Complex.conj_ofReal]

/-! ### The rotation by `π` about the third axis -/

/-- The commutators of the third component of the total spin with the spin at one site. -/
lemma totalSpin2_commutator_atSite {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} (x : X) :
    totalSpin (X := X) ℓ 2 * atSite x (spinMatrix ℓ 0) -
        atSite x (spinMatrix ℓ 0) * totalSpin ℓ 2 =
      Complex.I • atSite x (spinMatrix ℓ 1) ∧
    totalSpin (X := X) ℓ 2 * atSite x (spinMatrix ℓ 1) -
        atSite x (spinMatrix ℓ 1) * totalSpin ℓ 2 =
      -(Complex.I • atSite x (spinMatrix ℓ 0)) := by
  obtain ⟨_, h12, h20⟩ := spinMatrix_commutators ℓ
  have h21 : spinMatrix ℓ 2 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 2 =
      -(Complex.I • spinMatrix ℓ 0) := by rw [← neg_sub, h12]
  have hgen : ∀ B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ,
      totalSpin (X := X) ℓ 2 * atSite x B - atSite x B * totalSpin ℓ 2 =
        atSite x (spinMatrix ℓ 2 * B - B * spinMatrix ℓ 2) := by
    intro B
    simp only [totalSpin, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single x]
    · rw [atSite_mul_dec, atSite_mul_dec, atSite_sub]
    · intro y _ hyx
      rw [atSite_commute_dec hyx (spinMatrix ℓ 2) B, sub_self]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  refine ⟨?_, ?_⟩
  · rw [hgen, h20, atSite_smul]
  · rw [hgen, h21, atSite_neg, atSite_smul]

/-- The rotation by `π` about the third axis. -/
def halfTurn (ℓ L : ℕ) [NeZero L] : Observable (TorusSite (k + 1) L) ℓ :=
  NormedSpace.exp (Real.pi • (Complex.I • totalSpin (X := TorusSite (k + 1) L) ℓ 2))

lemma halfTurn_spin (ℓ L : ℕ) [NeZero L] (f : TorusSite (k + 1) L → ℝ) :
    halfTurn ℓ L * Torus.weightedSpin ℓ L 0 f * (halfTurn ℓ L)ᴴ = -Torus.weightedSpin ℓ L 0 f := by
  have hM : (totalSpin (X := TorusSite (k + 1) L) ℓ 2).IsHermitian := totalSpin_isHermitian 2
  rw [halfTurn, exp_unitary_conjTranspose hM Real.pi]
  simp only [Torus.weightedSpin, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcomm := totalSpin2_commutator_atSite (X := TorusSite (k + 1) L) (ℓ := ℓ) x
  rw [exp_conj_rot hcomm.1 hcomm.2 Real.pi, Real.cos_pi, Real.sin_pi]
  simp

/-- **The exponential moments of the first component are even** in a state that commutes with the third
component of the total spin. -/
theorem trace_exp_neg (ℓ L : ℕ) [NeZero L] (f : TorusSite (k + 1) L → ℝ)
    {A : Observable (TorusSite (k + 1) L) ℓ} (hA : Commute A (totalSpin ℓ 2)) (z : ℂ) :
    (NormedSpace.exp ((-z) • Torus.weightedSpin ℓ L 0 f) * A).trace =
      (NormedSpace.exp (z • Torus.weightedSpin ℓ L 0 f) * A).trace := by
  have hM : (totalSpin (X := TorusSite (k + 1) L) ℓ 2).IsHermitian := totalSpin_isHermitian 2
  have hVV : halfTurn (k := k) ℓ L * (halfTurn ℓ L)ᴴ = 1 := exp_unitary_mul_conjTranspose hM Real.pi
  have hV'V : (halfTurn (k := k) ℓ L)ᴴ * halfTurn ℓ L = 1 := exp_unitary_conjTranspose_mul hM Real.pi
  have hAV : Commute A (halfTurn ℓ L) :=
    matrix_commute_exp_right ((hA.smul_right Complex.I).smul_right Real.pi)
  have h : NormedSpace.exp ((-z) • Torus.weightedSpin ℓ L 0 f) =
      halfTurn ℓ L * NormedSpace.exp (z • Torus.weightedSpin ℓ L 0 f) * (halfTurn ℓ L)ᴴ := by
    rw [exp_conj_unitary hVV hV'V, Matrix.mul_smul, Matrix.smul_mul, halfTurn_spin, neg_smul, smul_neg]
  rw [h, trace_conj_comm hV'V hAV]

/-! ### The cyclic change of the axes -/

lemma exists_axes_dec (X : Type) [Fintype X] [inst : DecidableEq X] (ℓ : ℕ) :
    ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ (x : X) (a : Fin 3), U * atSite x (spinMatrix ℓ (a + 1)) * Uᴴ = atSite x (spinMatrix ℓ a)) ∧
        ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact exists_axes X ℓ

/-- One step of the cyclic change of the axes. -/
lemma component_step {ℓ L : ℕ} [NeZero L] {H : Observable (TorusSite (k + 1) L) ℓ}
    (hH : ∀ a, Commute H (totalSpin ℓ a)) (β s : ℝ) (f : TorusSite (k + 1) L → ℝ) (a : Fin 3) :
    gibbsExpectation H β 0 (NormedSpace.exp ((s : ℂ) • Torus.weightedSpin ℓ L (a + 1) f)) =
      gibbsExpectation H β 0 (NormedSpace.exp ((s : ℂ) • Torus.weightedSpin ℓ L a f)) := by
  obtain ⟨U, hUU, hU'U, hrot, hcomm⟩ := exists_axes_dec (TorusSite (k + 1) L) ℓ
  have hconj : U * Torus.weightedSpin ℓ L (a + 1) f * Uᴴ = Torus.weightedSpin ℓ L a f := by
    simp only [Torus.weightedSpin, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hrot x a]
  have hexp : NormedSpace.exp ((s : ℂ) • Torus.weightedSpin ℓ L a f) =
      U * NormedSpace.exp ((s : ℂ) • Torus.weightedSpin ℓ L (a + 1) f) * Uᴴ := by
    rw [exp_conj_unitary hUU hU'U, Matrix.mul_smul, Matrix.smul_mul, hconj]
  have hG : Commute (NormedSpace.exp (-(β : ℂ) • (H - ((0 : ℝ) : ℂ) • totalSpin ℓ 2))) U := by
    refine hcomm _ fun c => matrix_commute_exp_left (commute_smul_left _ ?_)
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
    exact hH c
  rw [gibbsExpectation_eq_dec, gibbsExpectation_eq_dec, hexp, trace_conj_comm hU'U hG]

/-- **All components have the same exponential moments without field.** -/
theorem component_eq {ℓ L : ℕ} [NeZero L] {H : Observable (TorusSite (k + 1) L) ℓ}
    (hH : ∀ a, Commute H (totalSpin ℓ a)) (β s : ℝ) (f : TorusSite (k + 1) L → ℝ) (a : Fin 3) :
    gibbsExpectation H β 0 (NormedSpace.exp ((s : ℂ) • Torus.weightedSpin ℓ L a f)) =
      gibbsExpectation H β 0 (NormedSpace.exp ((s : ℂ) • Torus.weightedSpin ℓ L 0 f)) := by
  fin_cases a
  · rfl
  · exact component_step hH β s f 0
  · exact (component_step hH β s f 1).trans (component_step hH β s f 0)

end HeisenbergDyson.Tilt
