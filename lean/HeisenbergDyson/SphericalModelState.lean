-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinRotation
public import HeisenbergDyson.SphericalModelTail

@[expose] public section

/-!
# States that are invariant under rotations, and their tilts

For a positive matrix `G` that commutes with the total spin, the state with the density `G`, tilted by
`exp (ξ M³ / V)`, is described by the levels of the total spin: the partition ratio, the third
component, the square of the total spin. The other components are compared with these by the spectral
measure of `u · M`.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg

namespace HeisenbergDyson.Spherical

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- The third component of the total spin of a configuration. -/
abbrev mag (k : X → Fin (ℓ + 1)) : ℝ := ∑ x, (((k x).val : ℝ) - (ℓ : ℝ) / 2)

lemma totalSpin_diag :
    (totalSpin ℓ 2 : Observable X ℓ) = Matrix.diagonal fun k => (mag k : ℂ) :=
  LeeYang.totalSpin_eq ℓ

/-- The volume. -/
abbrev vol (X : Type) [Fintype X] : ℝ := Fintype.card X

/-- Twice the largest total spin. -/
abbrev top (X : Type) [Fintype X] (ℓ : ℕ) : ℕ := Fintype.card X * ℓ

lemma vol_pos [Nonempty X] : 0 < vol X := by exact_mod_cast Fintype.card_pos

lemma top_eq (X : Type) [Fintype X] (ℓ : ℕ) : (top X ℓ : ℝ) = 2 * ((ℓ : ℝ) / 2) * vol X := by
  simp only [top, vol]
  push_cast
  ring

lemma abs_mag_le (k : X → Fin (ℓ + 1)) : |mag k| ≤ (ℓ : ℝ) / 2 * vol X := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ x ∈ Finset.univ, |((k x).val : ℝ) - (ℓ : ℝ) / 2| ≤ (ℓ : ℝ) / 2 := by
    intro x _
    have h2 : ((k x).val : ℝ) ≤ ℓ := by exact_mod_cast Nat.lt_succ_iff.1 (k x).isLt
    have h3 : (0 : ℝ) ≤ (k x).val := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-! ### Traces against a positive matrix -/

lemma trace_real {G : Observable X ℓ} (h : G.PosSemidef) : G.trace = (G.trace.re : ℂ) :=
  Complex.ext rfl (by simpa using (Complex.le_def.1 h.trace_nonneg).2.symm)

lemma spinMean_eq {G : Observable X ℓ} (h : G.PosSemidef) (O : Observable X ℓ) :
    spinMean G O = (O * G).trace.re / G.trace.re := by
  rw [spinMean, trace_real h, Complex.div_ofReal_re, ← trace_real h]

lemma spinMean_add (G O P : Observable X ℓ) : spinMean G (O + P) = spinMean G O + spinMean G P := by
  rw [spinMean, add_mul, Matrix.trace_add, add_div, Complex.add_re]; rfl

lemma spinMean_smul (G O : Observable X ℓ) (c : ℝ) :
    spinMean G ((c : ℂ) • O) = c * spinMean G O := by
  rw [spinMean, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, Complex.re_ofReal_mul]
  rfl

lemma spinMean_sub (G O P : Observable X ℓ) : spinMean G (O - P) = spinMean G O - spinMean G P := by
  rw [spinMean, sub_mul, Matrix.trace_sub, sub_div, Complex.sub_re]; rfl

lemma spinMean_one {G : Observable X ℓ} (h : 0 < G.trace.re) : spinMean G 1 = 1 := by
  have h1 : G.trace ≠ 0 := fun h0 => by simp [h0] at h
  rw [spinMean, one_mul, div_self h1, Complex.one_re]

/-- The mean of the square of a Hermitian matrix is nonnegative. -/
lemma spinMean_sq_nonneg {G : Observable X ℓ} (h : G.PosSemidef) (h0 : 0 < G.trace.re)
    {K : Observable X ℓ} (hK : K.IsHermitian) : 0 ≤ spinMean G (K * K) := by
  rw [spinMean_eq h]
  refine div_nonneg ?_ h0.le
  have h1 : (K * K * G).trace = (K * G * Kᴴ).trace := by
    rw [hK.eq, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.le_def.1 (h.mul_mul_conjTranspose_same K).trace_nonneg).1

/-! ### Diagonal functions -/

lemma levelFn_eq (f : ℝ → ℝ) :
    levelFn X ℓ f = Matrix.diagonal fun k => (f (mag k) : ℂ) := rfl

lemma levelFn_mul (f g : ℝ → ℝ) :
    levelFn X ℓ f * levelFn X ℓ g = levelFn X ℓ fun x => f x * g x := by
  simp only [levelFn_eq, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

lemma levelFn_one : levelFn X ℓ (fun _ => 1) = 1 := by
  simp only [levelFn_eq, Complex.ofReal_one, Matrix.diagonal_one]

lemma levelFn_commute {G : Observable X ℓ} (h : Commute G (totalSpin ℓ 2)) (f : ℝ → ℝ) :
    Commute G (levelFn X ℓ f) := by
  rw [totalSpin_diag] at h
  ext i j
  have h1 := congrFun (congrFun h.eq i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  rw [levelFn_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h2 : G i j = 0
  · rw [h2]; ring
  · have h3 : (mag i : ℂ) = mag j := by
      apply mul_right_cancel₀ h2
      rw [← h1]; ring
    rw [Complex.ofReal_inj.1 h3]
    ring

lemma levelFn_exp (s : ℝ) :
    (NormedSpace.exp ((s : ℂ) • totalSpin ℓ 2) : Observable X ℓ) =
      levelFn X ℓ fun x => Real.exp (s * x) := by
  rw [totalSpin_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal, levelFn_eq]
  congr 1
  funext k
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  congr 1
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-- The density `exp (ξ M³ / V) G`. -/
def tilted (G : Observable X ℓ) (ξ : ℝ) : Observable X ℓ :=
  levelFn X ℓ (fun x => Real.exp (ξ / vol X * x)) * G

lemma tilted_pos {G : Observable X ℓ} (h : SpinInvariant G) (ξ : ℝ) : (tilted G ξ).PosSemidef := by
  set D : Observable X ℓ := levelFn X ℓ fun x => Real.exp (ξ / vol X * x / 2) with hD
  have h1 : tilted G ξ = D * G * Dᴴ := by
    have h2 : Dᴴ = D := by
      rw [hD, levelFn_eq, Matrix.diagonal_conjTranspose]
      congr 1
      funext k
      exact Complex.conj_ofReal _
    rw [h2, Matrix.mul_assoc, (levelFn_commute (h.comm 2) _).eq, ← Matrix.mul_assoc, hD, levelFn_mul,
      tilted]
    congr 2
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1]
  exact h.pos.mul_mul_conjTranspose_same D

/-! ### The levels -/

/-- `W` is the law of the total spin in the state with the density `G`. -/
structure LevelLaw (G : Observable X ℓ) (W : ℕ → ℝ) : Prop where
  law : SpinLaw (top X ℓ) W
  level : ∀ f : ℝ → ℝ, spinMean G (levelFn X ℓ f) =
    ∑ i : Level (top X ℓ), wt W i * f (vol X * comp (vol X) i)
  casimir : ∀ f : ℝ → ℝ, spinMean G (casimir X ℓ * levelFn X ℓ f) =
    ∑ i : Level (top X ℓ), wt W i *
      (vol X ^ 2 * (rad (vol X) i ^ 2 + rad (vol X) i / vol X) * f (vol X * comp (vol X) i))

theorem exists_levelLaw [Nonempty X] {G : Observable X ℓ} (h : SpinInvariant G) :
    ∃ W : ℕ → ℝ, LevelLaw G W := by
  obtain ⟨W, h0, _, h1, h2, h3⟩ := level_law h
  have hV : vol X ≠ 0 := vol_pos.ne'
  refine ⟨W, ⟨h0, h1⟩, fun f => ?_, fun f => ?_⟩
  · rw [h2 f, level_mean W (vol X) fun _ y => f (vol X * y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_div_cancel₀ _ hV]
    ring
  · rw [h3 f, level_mean W (vol X) fun r y => vol X ^ 2 * (r ^ 2 + r / vol X) * f (vol X * y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_div_cancel₀ _ hV]
    rw [← Finset.mul_sum]
    field_simp

section Levels
variable [Nonempty X] {G : Observable X ℓ} {W : ℕ → ℝ}

lemma mean_exp (hW : LevelLaw G W) (s : ℝ) :
    spinMean G (levelFn X ℓ fun x => Real.exp (s * x)) = rphi (top X ℓ) W (vol X) (s * vol X) := by
  rw [hW.level, rphi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]

lemma tilted_trace (h : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ) :
    (tilted G ξ).trace.re = rphi (top X ℓ) W (vol X) ξ * G.trace.re := by
  have h1 := mean_exp hW (ξ / vol X)
  rw [spinMean_eq h.pos, div_mul_cancel₀ _ vol_pos.ne', div_eq_iff h.trace_pos.ne'] at h1
  exact h1

lemma tilted_trace_pos (h : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ) :
    0 < (tilted G ξ).trace.re := by
  rw [tilted_trace h hW]
  exact mul_pos (rphi_pos hW.law _ _) h.trace_pos

/-- The tilted mean as a quotient. -/
lemma tilted_mean (h : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ) (O : Observable X ℓ) :
    spinMean (tilted G ξ) O = spinMean G (O * levelFn X ℓ fun x => Real.exp (ξ / vol X * x)) /
      rphi (top X ℓ) W (vol X) ξ := by
  rw [spinMean_eq (tilted_pos h ξ), tilted_trace h hW, spinMean_eq h.pos, tilted, ← Matrix.mul_assoc,
    div_div, mul_comm (G.trace.re)]

lemma tilted_level (h : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ) (f : ℝ → ℝ) :
    spinMean (tilted G ξ) (levelFn X ℓ f) =
      ∑ i : Level (top X ℓ), tilt (top X ℓ) W (vol X) ξ i * f (vol X * comp (vol X) i) := by
  rw [tilted_mean h hW, levelFn_mul, hW.level, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ξ / vol X * (vol X * comp (vol X) i) = ξ * comp (vol X) i := by
    rw [← mul_assoc, div_mul_cancel₀ _ vol_pos.ne']
  rw [h1, tilt]
  ring

lemma tilted_casimir (h : SpinInvariant G) (hW : LevelLaw G W) (ξ : ℝ) :
    spinMean (tilted G ξ) (casimir X ℓ) = ∑ i : Level (top X ℓ),
      tilt (top X ℓ) W (vol X) ξ i * (vol X ^ 2 * (rad (vol X) i ^ 2 + rad (vol X) i / vol X)) := by
  rw [tilted_mean h hW, hW.casimir, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ξ / vol X * (vol X * comp (vol X) i) = ξ * comp (vol X) i := by
    rw [← mul_assoc, div_mul_cancel₀ _ vol_pos.ne']
  rw [h1, tilt]
  ring

/-- **The partition ratio** for a complex field. -/
theorem partition_ratio (h : SpinInvariant G) (hW : LevelLaw G W) (t : ℂ) :
    ((Matrix.diagonal fun k : X → Fin (ℓ + 1) => Complex.exp (t / vol X * mag k)) * G).trace /
      G.trace = phi (top X ℓ) W (vol X) t := by
  have hV : (vol X : ℂ) ≠ 0 := by exact_mod_cast (vol_pos (X := X)).ne'
  let F : ℝ → ℂ := fun x => Complex.exp (t / vol X * x)
  have hreal (f : ℝ → ℝ) : (levelFn X ℓ f * G).trace / G.trace = (spinMean G (levelFn X ℓ f) : ℂ) := by
    have h1 : (levelFn X ℓ f * G).trace.im = 0 := by
      rw [levelFn_eq, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h2 := (Complex.le_def.1 (h.pos.diag_nonneg (i := k))).2
      rw [Complex.im_ofReal_mul, ← h2]
      simp
    rw [spinMean_eq h.pos, trace_real h.pos, Complex.ofReal_re, Complex.ofReal_div]
    congr 1
    exact Complex.ext rfl (by simpa using h1)
  have h1 : (Matrix.diagonal fun k : X → Fin (ℓ + 1) => F (mag k)) =
      levelFn X ℓ (fun x => (F x).re) + Complex.I • levelFn X ℓ fun x => (F x).im := by
    rw [levelFn_eq, levelFn_eq, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext k
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, Complex.re_add_im]
  change ((Matrix.diagonal fun k : X → Fin (ℓ + 1) => F (mag k)) * G).trace / G.trace = _
  rw [h1, add_mul, Matrix.trace_add, add_div, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc, hreal, hreal, hW.level, hW.level, phi]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : F (vol X * comp (vol X) i) = Complex.exp (t * comp (vol X) i) := by
    simp only [F]
    congr 1
    push_cast
    field_simp
  rw [← h2, mul_left_comm, ← mul_add, mul_comm Complex.I, Complex.re_add_im]

end Levels

/-! ### The spectral measure of a component -/

/-- The law of `u · M` in the state with the density `K`. -/
theorem spectral_law {K : Observable X ℓ} (hK : K.PosSemidef) (h0 : 0 < K.trace.re)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ q : (X → Fin (ℓ + 1)) → ℝ, (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧
      (∀ n : ℕ, spinMean K (spinAlong X ℓ u ^ n) = ∑ k, q k * mag k ^ n) ∧
      ∀ s : ℝ, spinMean K (NormedSpace.exp ((s : ℂ) • spinAlong X ℓ u)) =
        ∑ k, q k * Real.exp (s * mag k) := by
  obtain ⟨U, h1, h2, h3, _⟩ := exists_rotation (X := X) (ℓ := ℓ) u
  rw [hu, Complex.ofReal_one, one_smul] at h3
  let Q : (Observable X ℓ)ˣ := ⟨U, Uᴴ, h1, h2⟩
  have hQ (A : Observable X ℓ) : (Q : Observable X ℓ) * A * ((Q⁻¹ : (Observable X ℓ)ˣ) :
      Observable X ℓ) = U * A * Uᴴ := rfl
  have hK' : (U * K * Uᴴ).PosSemidef := hK.mul_mul_conjTranspose_same U
  have htr : (U * K * Uᴴ).trace = K.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hdiag (O : Observable X ℓ) (f : ℝ → ℝ) (hO : U * O * Uᴴ = levelFn X ℓ f) :
      spinMean K O = ∑ k, ((U * K * Uᴴ) k k).re / K.trace.re * f (mag k) := by
    have h4 : (O * K).trace = (levelFn X ℓ f * (U * K * Uᴴ)).trace := by
      rw [← hO]
      calc (O * K).trace = (Uᴴ * U * O * (Uᴴ * U) * K).trace := by
            rw [h2, Matrix.one_mul, Matrix.mul_one]
        _ = (Uᴴ * (U * O * Uᴴ * (U * K))).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [spinMean_eq hK, h4, levelFn_eq, Matrix.trace, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
    ring
  refine ⟨fun k => ((U * K * Uᴴ) k k).re / K.trace.re, fun k => ?_, ?_, fun n => ?_, fun s => ?_⟩
  · exact div_nonneg (Complex.le_def.1 (hK'.diag_nonneg (i := k))).1 h0.le
  · rw [← Finset.sum_div, ← Complex.re_sum]
    change (U * K * Uᴴ).trace.re / _ = 1
    rw [htr, div_self h0.ne']
  · refine hdiag _ (fun x => x ^ n) ?_
    rw [← hQ, ← Units.conj_pow, hQ, h3, totalSpin_diag, Matrix.diagonal_pow, levelFn_eq]
    congr 1
    funext k
    simp
  · refine hdiag _ (fun x => Real.exp (s * x)) ?_
    rw [← hQ, ← Matrix.exp_units_conj, hQ, Matrix.mul_smul, Matrix.smul_mul, h3, levelFn_exp]

lemma meanSpin_eq (u : EuclideanSpace ℝ (Fin 3)) :
    (meanSpin ℓ u : Observable X ℓ) = (((vol X)⁻¹ : ℝ) : ℂ) • spinAlong X ℓ u := by
  rw [meanSpin, spinAlong, vol]
  push_cast
  rfl

lemma meanSpin_pow (u : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    (meanSpin ℓ u ^ n : Observable X ℓ) = (((vol X)⁻¹ ^ n : ℝ) : ℂ) • spinAlong X ℓ u ^ n := by
  rw [meanSpin_eq, smul_pow, Complex.ofReal_pow]

/-- The law of `u · M / V`: all its atoms lie in `[-S, S]`. -/
theorem mean_law [Nonempty X] {K : Observable X ℓ} (hK : K.PosSemidef) (h0 : 0 < K.trace.re)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ q lam : (X → Fin (ℓ + 1)) → ℝ, (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧
      (∀ k, |lam k| ≤ (ℓ : ℝ) / 2) ∧
      (∀ n : ℕ, spinMean K (meanSpin ℓ u ^ n) = ∑ k, q k * lam k ^ n) ∧
      ∀ s : ℝ, spinMean K (NormedSpace.exp ((s : ℂ) • meanSpin ℓ u)) =
        ∑ k, q k * Real.exp (s * lam k) := by
  obtain ⟨q, h1, h2, h3, h4⟩ := spectral_law hK h0 hu
  refine ⟨q, fun k => (vol X)⁻¹ * mag k, h1, h2, fun k => ?_, fun n => ?_, fun s => ?_⟩
  · have hV := vol_pos (X := X)
    rw [abs_mul, abs_of_pos (inv_pos.2 hV), inv_mul_le_iff₀ hV, mul_comm]
    exact abs_mag_le k
  · rw [meanSpin_pow, spinMean_smul, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  · rw [meanSpin_eq, smul_smul, ← Complex.ofReal_mul, h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]

lemma abs_moment_le [Nonempty X] {K : Observable X ℓ} (hK : K.PosSemidef) (h0 : 0 < K.trace.re)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (n : ℕ) :
    |spinMean K (meanSpin ℓ u ^ n)| ≤ ((ℓ : ℝ) / 2) ^ n := by
  obtain ⟨q, lam, h1, h2, h3, h4, _⟩ := mean_law hK h0 hu
  rw [h4]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ k, q k * ((ℓ : ℝ) / 2) ^ n := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (h1 k), abs_pow]
        have := h1 k
        have := h3 k
        gcongr
    _ = _ := by rw [← Finset.sum_mul, h2, one_mul]

/-- The exponential series of a component. -/
lemma mean_series [Nonempty X] {K : Observable X ℓ} (hK : K.PosSemidef) (h0 : 0 < K.trace.re)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (s : ℝ) :
    HasSum (fun n : ℕ => s ^ n / (n.factorial : ℝ) * spinMean K (meanSpin ℓ u ^ n))
      (spinMean K (NormedSpace.exp ((s : ℂ) • meanSpin ℓ u))) := by
  obtain ⟨q, lam, _, _, _, h4, h5⟩ := mean_law hK h0 hu
  rw [h5]
  have h6 : HasSum (fun n : ℕ => ∑ k, q k * ((s * lam k) ^ n / (n.factorial : ℝ)))
      (∑ k, q k * Real.exp (s * lam k)) := by
    refine hasSum_sum fun k _ => HasSum.mul_left _ ?_
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (s * lam k)
    rwa [← Real.exp_eq_exp_ℝ] at this
  refine h6.congr_fun fun n => ?_
  rw [h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end HeisenbergDyson.Spherical
