-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TiltSpin
import HeisenbergDyson.TorusLimit

/-!
# From a small field to the field zero

The mean of a positive matrix without field is at most `exp (2 b S V)` times its mean in the field `b / β`.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet

namespace HeisenbergDyson.Tilt

open private totalSpin_isHermitian matrix_commute_exp_left matrix_commute_exp_right
  exp_add_self exp_conj_unitary exp_isHermitian_posSemidef_and_trace_pos commute_smul_left
  from HeisenbergDyson.SpinRotation

/-! ### Matrix exponentials, positivity, and zero-field comparison -/

section ExpDiag

open HeisenbergDyson.Main
open private complex_exp_intertwines from HeisenbergDyson.TorusLimit
open scoped Matrix.Norms.Operator

lemma exp_diagonal {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  have h := complex_exp_intertwines (Matrix.diagonal d) d (1 : Matrix I I ℂ) (by simp)
  simpa using h

end ExpDiag

section MatrixExpPos

open scoped Matrix ComplexOrder Matrix.Norms.Operator

lemma exp_add_commute {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute h

lemma quad_eq_double_sum {I : Type} [Fintype I] (M : Matrix I I ℂ) (v : I → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, star (v i) * M i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma finsupp_quad_eq_dotProduct {I : Type} [Fintype I] (M : Matrix I I ℂ) (x : I →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : I → ℂ) ⬝ᵥ (M *ᵥ (x : I → ℂ)) := by
  rw [quad_eq_double_sum]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]

lemma posSemidef_conj {I : Type} [Fintype I] {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) : (Bᴴ * A * B).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change (Bᴴ * A * B)ᴴ = Bᴴ * A * B
    simp [Matrix.conjTranspose_mul, hA.1.eq, Matrix.mul_assoc]
  · rw [finsupp_quad_eq_dotProduct]
    let y : I →₀ ℂ := Finsupp.equivFunOnFinite.symm (B *ᵥ (x : I → ℂ))
    have hy : (y : I → ℂ) = B *ᵥ (x : I → ℂ) := by ext k; simp [y]
    have h := hA.2 y
    rw [finsupp_quad_eq_dotProduct, hy] at h
    have heq : star (x : I → ℂ) ⬝ᵥ ((Bᴴ * A * B) *ᵥ (x : I → ℂ)) =
        star (B *ᵥ (x : I → ℂ)) ⬝ᵥ (A *ᵥ (B *ᵥ (x : I → ℂ))) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec,
        Matrix.mulVec_mulVec]
    rwa [heq]

lemma posSemidef_diagonal_of_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => Complex.le_def.mpr ⟨by simpa using hd i, by simp⟩

lemma posSemidef_diag_re_nonneg_and_im_zero {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) (i : I) :
    0 ≤ (A i i).re ∧ (A i i).im = 0 := by
  have h : (0 : ℂ) ≤ A i i := by simpa using hA.2 (.single i 1)
  have hle := Complex.le_def.mp h
  exact ⟨hle.1, hle.2.symm⟩

lemma trace_conj_mul {I : Type} [Fintype I] (U D Y : Matrix I I ℂ) :
    (U * D * Uᴴ * Y).trace = (D * (Uᴴ * Y * U)).trace := by
  calc (U * D * Uᴴ * Y).trace
      = (U * (D * (Uᴴ * Y))).trace := by simp only [Matrix.mul_assoc]
    _ = (D * (Uᴴ * Y) * U).trace := Matrix.trace_mul_comm _ _
    _ = (D * (Uᴴ * Y * U)).trace := by simp only [Matrix.mul_assoc]

lemma posSemidef_trace_mul_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨U, d, _, hU'U, hspec⟩ := hermitian_spectral hX.1
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    have hdiag := posSemidef_conj (B := U) hX
    have heq : Uᴴ * X * U = Matrix.diagonal (fun j => (d j : ℂ)) := by
      rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun j => (d j : ℂ)) * (Uᴴ * U) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (d j : ℂ)) := by rw [hU'U, one_mul, mul_one]
    rw [heq] at hdiag
    simpa [Matrix.diagonal] using (posSemidef_diag_re_nonneg_and_im_zero hdiag i).1
  let W := Uᴴ * Y * U
  have hW : W.PosSemidef := posSemidef_conj hY
  have htr : (X * Y).trace = ∑ i, (d i : ℂ) * W i i := by
    rw [hspec, trace_conj_mul]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, W]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hWi := posSemidef_diag_re_nonneg_and_im_zero hW i
  have hre : ((d i : ℂ) * W i i).re = d i * (W i i).re := by simp
  rw [hre]
  exact mul_nonneg (hd i) hWi.1

lemma hermitian_trace_im {I : Type} [Fintype I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A.trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hii : star (A i i) = A i i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq i) i
  have him := congr_arg Complex.im hii
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma div_trace_re {I : Type} [Fintype I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (z : ℂ) :
    (z / A.trace).re = z.re / A.trace.re := by
  have h : A.trace = (A.trace.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hermitian_trace_im hA)
  conv_lhs => rw [h, Complex.div_ofReal_re]

lemma exp_smul_real_posSemidef {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) (s : ℝ) :
    (NormedSpace.exp ((s : ℂ) • A)).PosSemidef := by
  have hsA : ((s : ℂ) • A).IsHermitian := by
    change ((s : ℂ) • A)ᴴ = (s : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA.eq]
    simp
  exact (exp_isHermitian_posSemidef_and_trace_pos hsA).1

lemma zero_field_le_tilted {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {H O : Observable X ℓ} (hH : H.IsHermitian)
    (hHM : Commute H (totalSpin ℓ 2)) (hO : O.PosSemidef)
    {β b : ℝ} (hβ : 0 < β) (hb : 0 < b) :
    gibbsExpectation H β 0 O ≤
      Real.exp (2 * b * ((ℓ : ℝ) / 2) * (Fintype.card X : ℝ)) *
        gibbsExpectation H β (b / β) O := by
  let I := X → Fin (ℓ + 1)
  haveI : Nonempty I := ⟨fun _ => 0⟩
  let M : Observable X ℓ := totalSpin ℓ 2
  let S : ℝ := (ℓ : ℝ) / 2
  let V : ℝ := (Fintype.card X : ℝ)
  let c : ℝ := b * S * V
  let G₀ : Observable X ℓ := NormedSpace.exp (-(β : ℂ) • H)
  let G_half : Observable X ℓ := NormedSpace.exp ((-((β / 2 : ℝ) : ℂ)) • H)
  let E_M : Observable X ℓ := NormedSpace.exp ((b : ℂ) • M)
  have hM_herm : M.IsHermitian := totalSpin_isHermitian 2
  have hnegβH_herm : (-(β : ℂ) • H).IsHermitian := by
    change (-(β : ℂ) • H)ᴴ = -(β : ℂ) • H
    rw [Matrix.conjTranspose_smul, hH.eq]; simp
  have hG_half_herm : G_half.IsHermitian := by
    have harg : ((-((β / 2 : ℝ) : ℂ)) • H).IsHermitian := by
      change ((-((β / 2 : ℝ) : ℂ)) • H)ᴴ = (-((β / 2 : ℝ) : ℂ)) • H
      rw [Matrix.conjTranspose_smul, hH.eq]; simp
    exact (exp_isHermitian_posSemidef_and_trace_pos harg).1.1
  have hG₀_pos := exp_isHermitian_posSemidef_and_trace_pos hnegβH_herm
  have hG_half_sq : G_half * G_half = G₀ := by
    dsimp only [G_half, G₀]
    rw [← exp_add_self]
    congr 1
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hHM_comm : Commute (-(β : ℂ) • H) ((b : ℂ) • M) :=
    (commute_smul_left (-(β : ℂ)) hHM).smul_right (b : ℂ)
  have hG₀_EM_eq : NormedSpace.exp (-(β : ℂ) • (H - ((b / β : ℝ) : ℂ) • M)) = G₀ * E_M := by
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβ)
    have hmul : -(β : ℂ) * ((b / β : ℝ) : ℂ) = -(b : ℂ) := by
      push_cast; rw [neg_mul, mul_div_cancel₀ _ hβc]
    have harg : -(β : ℂ) • (H - ((b / β : ℝ) : ℂ) • M) = -(β : ℂ) • H + (b : ℂ) • M := by
      rw [smul_sub, smul_smul, hmul, neg_smul (b : ℂ) M, sub_neg_eq_add]
    rw [harg, exp_add_commute hHM_comm]
  have hG₀EM_pos : (G₀ * E_M).PosSemidef ∧ 0 < (G₀ * E_M).trace.re := by
    dsimp only [G₀, E_M]
    rw [← exp_add_commute hHM_comm]
    have hsum_herm : (-(β : ℂ) • H + (b : ℂ) • M).IsHermitian := by
      change (-(β : ℂ) • H + (b : ℂ) • M)ᴴ = -(β : ℂ) • H + (b : ℂ) • M
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hH.eq, hM_herm.eq]
      simp
    exact exp_isHermitian_posSemidef_and_trace_pos hsum_herm
  -- Spectral bounds on E_M
  obtain ⟨UM, μ, hUMU, hU'UM, hMspec⟩ := hermitian_spectral hM_herm
  have hμ_bound : ∀ i, |μ i| ≤ S * V := by
    refine eigenvalue_abs_le_of_quad_bound hU'UM hMspec ?_
    intro w
    have h1 := weighted_sum_quad_bound (X := X) (ℓ := ℓ) 2 (fun _ => 1) (fun _ => by norm_num) w
    simpa [M, totalSpin, S, V] using h1
  have hEM_spec : E_M = UM * Matrix.diagonal (fun i => (Real.exp (b * μ i) : ℂ)) * UMᴴ := by
    have harg : (b : ℂ) • M = UM * Matrix.diagonal (fun i => ((b * μ i : ℝ) : ℂ)) * UMᴴ := by
      rw [hMspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    calc E_M = NormedSpace.exp (UM * Matrix.diagonal (fun i => ((b * μ i : ℝ) : ℂ)) * UMᴴ) := by
            dsimp only [E_M]; rw [harg]
      _ = UM * NormedSpace.exp (Matrix.diagonal (fun i => ((b * μ i : ℝ) : ℂ))) * UMᴴ :=
            (exp_conj_unitary hUMU hU'UM).symm
      _ = UM * Matrix.diagonal (fun i => (Real.exp (b * μ i) : ℂ)) * UMᴴ := by
            rw [exp_diagonal]
            congr 2
            ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, Complex.ofReal_exp]
  have hEM_lower : (E_M - (Real.exp (-c) : ℂ) • (1 : Observable X ℓ)).PosSemidef := by
    have hdiff : E_M - (Real.exp (-c) : ℂ) • (1 : Observable X ℓ) =
        UM * Matrix.diagonal (fun i => ((Real.exp (b * μ i) - Real.exp (-c) : ℝ) : ℂ)) * UMᴴ := by
      rw [hEM_spec]
      have hdiag1 : Matrix.diagonal (fun _ : I => (Real.exp (-c) : ℂ)) =
          (Real.exp (-c) : ℂ) • (1 : Matrix I I ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
      have h1 : (Real.exp (-c) : ℂ) • (1 : Observable X ℓ) =
          UM * Matrix.diagonal (fun _ => (Real.exp (-c) : ℂ)) * UMᴴ := by
        rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUMU]
      rw [h1, ← sub_mul, ← mul_sub, Matrix.diagonal_sub]
      congr 2; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hdiff]
    have hdiag : (Matrix.diagonal (fun i => ((Real.exp (b * μ i) - Real.exp (-c) : ℝ) : ℂ))).PosSemidef := by
      refine posSemidef_diagonal_of_nonneg fun i => ?_
      have hμi := (abs_le.mp (hμ_bound i)).1
      have hle : -c ≤ b * μ i := by
        have : -(b * (S * V)) ≤ b * μ i := by nlinarith
        simpa [c, mul_assoc] using this
      linarith [Real.exp_le_exp.mpr hle]
    simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj (B := UMᴴ) hdiag
  have hEM_upper : ((Real.exp c : ℂ) • (1 : Observable X ℓ) - E_M).PosSemidef := by
    have hdiff : (Real.exp c : ℂ) • (1 : Observable X ℓ) - E_M =
        UM * Matrix.diagonal (fun i => ((Real.exp c - Real.exp (b * μ i) : ℝ) : ℂ)) * UMᴴ := by
      rw [hEM_spec]
      have hdiag1 : Matrix.diagonal (fun _ : I => (Real.exp c : ℂ)) =
          (Real.exp c : ℂ) • (1 : Matrix I I ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
      have h1 : (Real.exp c : ℂ) • (1 : Observable X ℓ) =
          UM * Matrix.diagonal (fun _ => (Real.exp c : ℂ)) * UMᴴ := by
        rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUMU]
      rw [h1, ← sub_mul, ← mul_sub, Matrix.diagonal_sub]
      congr 2; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hdiff]
    have hdiag : (Matrix.diagonal (fun i => ((Real.exp c - Real.exp (b * μ i) : ℝ) : ℂ))).PosSemidef := by
      refine posSemidef_diagonal_of_nonneg fun i => ?_
      have hμi := (abs_le.mp (hμ_bound i)).2
      have hle : b * μ i ≤ c := by
        have : b * μ i ≤ b * (S * V) := by nlinarith
        simpa [c, mul_assoc] using this
      linarith [Real.exp_le_exp.mpr hle]
    simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj (B := UMᴴ) hdiag
  -- Numerator bound: Tr(O G₀) ≤ exp(c) Tr(O G₀ E_M)
  have hG_half_comm_EM : Commute G_half E_M := by
    have h1 : Commute ((-((β / 2 : ℝ) : ℂ)) • H) ((b : ℂ) • M) :=
      (commute_smul_left _ hHM).smul_right (b : ℂ)
    exact matrix_commute_exp_right (matrix_commute_exp_left h1)
  have hdiff_pos : (G₀ * E_M - (Real.exp (-c) : ℂ) • G₀).PosSemidef := by
    have heq : G₀ * E_M - (Real.exp (-c) : ℂ) • G₀ =
        G_halfᴴ * (E_M - (Real.exp (-c) : ℂ) • (1 : Observable X ℓ)) * G_half := by
      rw [hG_half_herm.eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        Matrix.mul_assoc G_half E_M G_half, ← hG_half_comm_EM.eq, ← Matrix.mul_assoc, hG_half_sq]
    rw [heq]
    exact posSemidef_conj hEM_lower
  have hnum : (O * G₀).trace.re ≤ Real.exp c * (O * (G₀ * E_M)).trace.re := by
    have htr_nonneg := posSemidef_trace_mul_nonneg hO hdiff_pos
    have hexp : (O * (G₀ * E_M - (Real.exp (-c) : ℂ) • G₀)).trace.re =
        (O * (G₀ * E_M)).trace.re - Real.exp (-c) * (O * G₀).trace.re := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp] at htr_nonneg
    have h1 : Real.exp (-c) * (O * G₀).trace.re ≤ (O * (G₀ * E_M)).trace.re := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos c))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
    exact h2
  -- Denominator bound: Tr(G₀ E_M) ≤ exp(c) Tr(G₀)
  have hden : (G₀ * E_M).trace.re ≤ Real.exp c * G₀.trace.re := by
    have htr_nonneg := posSemidef_trace_mul_nonneg hG₀_pos.1 hEM_upper
    have hexp : (G₀ * ((Real.exp c : ℂ) • (1 : Observable X ℓ) - E_M)).trace.re =
        Real.exp c * G₀.trace.re - (G₀ * E_M).trace.re := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, mul_one, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp] at htr_nonneg
    linarith
  -- Assemble the Gibbs expectations
  have hE0 : gibbsExpectation H β 0 O = (O * G₀).trace.re / G₀.trace.re := by
    rw [gibbsExpectation_eq_dec]
    have h0 : -(β : ℂ) • (H - ((0 : ℝ) : ℂ) • totalSpin ℓ 2) = -(β : ℂ) • H := by simp
    rw [h0]
    exact div_trace_re hG₀_pos.1.1 _
  have hEb : gibbsExpectation H β (b / β) O = (O * (G₀ * E_M)).trace.re / (G₀ * E_M).trace.re := by
    rw [gibbsExpectation_eq_dec, hG₀_EM_eq]
    exact div_trace_re hG₀EM_pos.1.1 _
  have hnum_b_nonneg : 0 ≤ (O * (G₀ * E_M)).trace.re := posSemidef_trace_mul_nonneg hO hG₀EM_pos.1
  have hEb_nonneg : 0 ≤ gibbsExpectation H β (b / β) O := by
    rw [hEb]; exact div_nonneg hnum_b_nonneg (le_of_lt hG₀EM_pos.2)
  rw [hE0]
  have hZ0_pos : 0 < G₀.trace.re := hG₀_pos.2
  have hZb_pos : 0 < (G₀ * E_M).trace.re := hG₀EM_pos.2
  have hstep1 : (O * G₀).trace.re / G₀.trace.re ≤
      Real.exp c * (O * (G₀ * E_M)).trace.re / G₀.trace.re :=
    div_le_div_of_nonneg_right hnum (le_of_lt hZ0_pos)
  have hstep2 : Real.exp c * (O * (G₀ * E_M)).trace.re / G₀.trace.re =
      Real.exp c * gibbsExpectation H β (b / β) O * ((G₀ * E_M).trace.re / G₀.trace.re) := by
    rw [hEb]
    have hZ0_ne : G₀.trace.re ≠ 0 := ne_of_gt hZ0_pos
    have hZb_ne : (G₀ * E_M).trace.re ≠ 0 := ne_of_gt hZb_pos
    field_simp
  have hstep3 : (G₀ * E_M).trace.re / G₀.trace.re ≤ Real.exp c :=
    (div_le_iff₀ hZ0_pos).mpr hden
  calc (O * G₀).trace.re / G₀.trace.re
      ≤ Real.exp c * gibbsExpectation H β (b / β) O * ((G₀ * E_M).trace.re / G₀.trace.re) := by
          linarith
    _ ≤ Real.exp c * gibbsExpectation H β (b / β) O * Real.exp c :=
          mul_le_mul_of_nonneg_left hstep3 (mul_nonneg (le_of_lt (Real.exp_pos c)) hEb_nonneg)
    _ = Real.exp (2 * b * ((ℓ : ℝ) / 2) * (Fintype.card X : ℝ)) *
          gibbsExpectation H β (b / β) O := by
          have hexp2 : Real.exp c * Real.exp c =
              Real.exp (2 * b * ((ℓ : ℝ) / 2) * (Fintype.card X : ℝ)) := by
            rw [← Real.exp_add]; congr 1; simp only [c, S, V]; ring
          calc Real.exp c * gibbsExpectation H β (b / β) O * Real.exp c
              = (Real.exp c * Real.exp c) * gibbsExpectation H β (b / β) O := by ring
            _ = Real.exp (2 * b * ((ℓ : ℝ) / 2) * (Fintype.card X : ℝ)) *
                  gibbsExpectation H β (b / β) O := by rw [hexp2]

end MatrixExpPos

end HeisenbergDyson.Tilt
