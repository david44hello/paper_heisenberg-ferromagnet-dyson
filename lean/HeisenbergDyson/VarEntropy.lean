-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib

/-!
# The entropy of a density matrix by its variational formula

`S(ρ)` is the infimum of `log Tr exp K - Tr (ρ K)` over the Hermitian matrices `K`.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open Filter Topology

namespace HeisenbergDyson.Entropy

variable {m n : Type} [Fintype m] [Fintype n]

/-- `log Tr exp K`. -/
def logTr (K : Matrix n n ℂ) : ℝ := Real.log (NormedSpace.exp K).trace.re

/-- A density matrix. -/
structure IsDensity (ρ : Matrix n n ℂ) : Prop where
  pos : ρ.PosSemidef
  one : ρ.trace = 1

/-- The normalized exponential of `H`. -/
def gibbs (H : Matrix n n ℂ) : Matrix n n ℂ := ((NormedSpace.exp H).trace)⁻¹ • NormedSpace.exp H

/-- **The entropy.** -/
def entropy (ρ : Matrix n n ℂ) : ℝ :=
  ⨅ K : {K : Matrix n n ℂ // K.IsHermitian}, (logTr K.val - (ρ * K.val).trace.re)

/-- The first marginal. -/
def fstMarginal (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ := fun i j => ∑ k, ρ (i, k) (j, k)

/-- The second marginal. -/
def sndMarginal (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ := fun i j => ∑ k, ρ (k, i) (k, j)

/-! ### Helper lemmas -/

private lemma nonempty_hermitian {α : Type} : Nonempty {K : Matrix α α ℂ // K.IsHermitian} :=
  ⟨⟨0, Matrix.isHermitian_zero⟩⟩

private lemma logTr_eq {α : Type} [Fintype α] [inst : DecidableEq α] (K : Matrix α α ℂ) :
    logTr K = Real.log (NormedSpace.exp K).trace.re := by
  unfold logTr
  have h : inst = Classical.decEq α := Subsingleton.elim _ _
  subst h
  rfl

private lemma unitary_mul_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2

private lemma conjTranspose_mul_unitary {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1

private lemma unitary_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using unitary_mul_conjTranspose hU
  · simpa [Matrix.star_eq_conjTranspose] using conjTranspose_mul_unitary hU

private lemma unitary_mul {α : Type} [Fintype α] [DecidableEq α]
    {U V : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (hV : V ∈ Matrix.unitaryGroup α ℂ) :
    U * V ∈ Matrix.unitaryGroup α ℂ :=
  Submonoid.mul_mem _ hU hV

private lemma trace_conj_unitary {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α α ℂ) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm (U * A) Uᴴ, ← Matrix.mul_assoc,
    conjTranspose_mul_unitary hU, one_mul]

private lemma conj_diagonal_apply {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (v : α → ℂ) (i j : α) :
    (U * Matrix.diagonal v * Uᴴ) i j = ∑ k, U i k * v k * star (U j k) := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma isHermitian_conj_diagonal {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (d : α → ℝ) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).IsHermitian := by
  have hD : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hD]

private lemma posSemidef_conj_diagonal {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ).PosSemidef := by
  have hD : (Matrix.diagonal (fun i => (p i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hp i
  exact hD.mul_mul_conjTranspose_same U

private lemma isDensity_conj_diagonal {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsDensity (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) where
  pos := posSemidef_conj_diagonal U hp
  one := by
    rw [trace_conj_unitary hU, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1,
      Complex.ofReal_one]

private lemma isHermitian_eq_conj_diagonal {α : Type} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hH.spectral_theorem

/-! ### Exponential helpers -/

private lemma normedSpace_exp_eq_tsum_real (x : ℝ) :
    NormedSpace.exp x = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * x ^ k := by
  have h : NormedSpace.exp x = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • x ^ k :=
    congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) x
  simpa [smul_eq_mul] using h

private lemma real_exp_eq_normedSpace_exp (x : ℝ) : Real.exp x = NormedSpace.exp x :=
  congr_fun Real.exp_eq_exp_ℝ x

open scoped Matrix.Norms.Operator in
private lemma exp_zero_matrix {α : Type} [Fintype α] [DecidableEq α] :
    NormedSpace.exp (0 : Matrix α α ℂ) = 1 :=
  NormedSpace.exp_zero

open scoped Matrix.Norms.Operator in
private lemma exp_conj_unitary {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α α ℂ) :
    NormedSpace.exp (U * A * Uᴴ) = U * NormedSpace.exp A * Uᴴ := by
  let u : (Matrix α α ℂ)ˣ :=
    ⟨U, Uᴴ, unitary_mul_conjTranspose hU, conjTranspose_mul_unitary hU⟩
  change NormedSpace.exp ((u : Matrix α α ℂ) * A * (↑u⁻¹ : Matrix α α ℂ)) =
    (u : Matrix α α ℂ) * NormedSpace.exp A * (↑u⁻¹ : Matrix α α ℂ)
  exact NormedSpace.exp_units_conj u A

open scoped Matrix.Norms.Operator in
private lemma exp_diagonal_ofReal {α : Type} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (fun i => (Real.exp (d i) : ℂ)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  rw [NormedSpace.exp_eq_expSeries_sum (𝕂 := ℂ)]
  simp only [FormalMultilinearSeries.sum, NormedSpace.expSeries_apply_eq]
  apply HasSum.tsum_eq
  rw [HasSum, tendsto_pi_nhds]
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  have hr : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * d i ^ k) (Real.exp (d i)) := by
    have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * d i ^ k) := by
      simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (d i)
    rw [real_exp_eq_normedSpace_exp, normedSpace_exp_eq_tsum_real]
    exact hs.hasSum
  simpa [HasSum, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hr

private lemma exp_conj_diagonal {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) :
    NormedSpace.exp (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (Real.exp (d i) : ℂ)) * Uᴴ := by
  rw [exp_conj_unitary hU, exp_diagonal_ofReal]

private lemma exp_isHermitian {α : Type} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp H = (hH.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  conv_lhs => rw [isHermitian_eq_conj_diagonal hH]
  exact exp_conj_diagonal hH.eigenvectorUnitary.prop hH.eigenvalues

private lemma trace_exp_isHermitian {α : Type} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp H).trace = ∑ i, (Real.exp (hH.eigenvalues i) : ℂ) := by
  rw [exp_isHermitian hH, trace_conj_unitary hH.eigenvectorUnitary.prop, Matrix.trace_diagonal]

private lemma trace_exp_isHermitian_re {α : Type} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp H).trace.re = ∑ i, Real.exp (hH.eigenvalues i) := by
  rw [trace_exp_isHermitian hH]
  simp only [Complex.re_sum, Complex.ofReal_re]

private lemma trace_exp_isHermitian_pos {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    0 < (NormedSpace.exp H).trace.re := by
  rw [trace_exp_isHermitian_re hH]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

private lemma gibbs_eq_conj_diagonal [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    gibbs H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i =>
        ((Real.exp (hH.eigenvalues i) / (NormedSpace.exp H).trace.re : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have htr : (NormedSpace.exp H).trace = ((NormedSpace.exp H).trace.re : ℂ) := by
    rw [trace_exp_isHermitian_re hH, trace_exp_isHermitian hH, Complex.ofReal_sum]
  unfold gibbs
  rw [htr, exp_isHermitian hH, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply, div_eq_inv_mul]
  · simp [Matrix.diagonal_apply, hij]

private lemma trace_conj_diagonal_mul_re {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (_hU : U ∈ Matrix.unitaryGroup α ℂ)
    (p : α → ℝ) (A : Matrix α α ℂ) :
    ((U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) * A).trace.re =
      ∑ i, p i * ((Uᴴ * A * U) i i).re := by
  have htr : ((U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) * A).trace =
      (Matrix.diagonal (fun i => (p i : ℂ)) * (Uᴴ * A * U)).trace := by
    rw [Matrix.mul_assoc U (Matrix.diagonal _) Uᴴ,
      Matrix.mul_assoc U (Matrix.diagonal _ * Uᴴ) A,
      Matrix.trace_mul_comm U,
      Matrix.mul_assoc (Matrix.diagonal _) Uᴴ A,
      Matrix.mul_assoc (Matrix.diagonal _) (Uᴴ * A) U]
  rw [htr, Matrix.trace]
  simp [Matrix.diag, Matrix.diagonal_mul, Complex.mul_re]

/-- Peierls inequality. -/
private lemma peierls {α : Type} [Fintype α] [DecidableEq α]
    {K U : Matrix α α ℂ} (hK : K.IsHermitian) (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    ∑ i, Real.exp ((Uᴴ * K * U) i i).re ≤ (NormedSpace.exp K).trace.re := by
  set V : Matrix α α ℂ := (hK.eigenvectorUnitary : Matrix α α ℂ)
  have hV : V ∈ Matrix.unitaryGroup α ℂ := hK.eigenvectorUnitary.prop
  set k : α → ℝ := hK.eigenvalues
  set W : Matrix α α ℂ := Uᴴ * V
  have hW : W ∈ Matrix.unitaryGroup α ℂ := unitary_mul (unitary_conjTranspose hU) hV
  set P : α → α → ℝ := fun i j => Complex.normSq (W i j)
  have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j => Complex.normSq_nonneg _
  have hP_row : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h1 := congr_arg Complex.re (congr_fun (congr_fun (unitary_mul_conjTranspose hW) i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : W i j * star (W i j) = (P i j : ℂ) := by
      simpa [P, Complex.star_def] using Complex.mul_conj (W i j)
    rw [hmul, Complex.ofReal_re]
  have hP_col : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have h1 := congr_arg Complex.re (congr_fun (congr_fun (conjTranspose_mul_unitary hW) j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : star (W i j) * W i j = (P i j : ℂ) := by
      rw [mul_comm]
      simpa [P, Complex.star_def] using Complex.mul_conj (W i j)
    rw [hmul, Complex.ofReal_re]
  have hdiag : ∀ i, ((Uᴴ * K * U) i i).re = ∑ j, P i j * k j := by
    intro i
    have h1 : Uᴴ * K * U = W * Matrix.diagonal (fun j => (k j : ℂ)) * Wᴴ := by
      conv_lhs => rw [isHermitian_eq_conj_diagonal hK]
      simp only [W, V, k, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, conj_diagonal_apply]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwc : W i j * star (W i j) = (P i j : ℂ) := by
      simpa [P, Complex.star_def] using Complex.mul_conj (W i j)
    have hmul : W i j * (k j : ℂ) * star (W i j) = ((P i j * k j : ℝ) : ℂ) := by
      calc W i j * (k j : ℂ) * star (W i j)
          = (W i j * star (W i j)) * (k j : ℂ) := by ring
        _ = (P i j : ℂ) * (k j : ℂ) := by rw [hwc]
        _ = ((P i j * k j : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul, Complex.ofReal_re]
  calc ∑ i, Real.exp ((Uᴴ * K * U) i i).re
      = ∑ i, Real.exp (∑ j, P i j * k j) := by simp_rw [hdiag]
    _ ≤ ∑ i, ∑ j, P i j * Real.exp (k j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [smul_eq_mul] using
          convexOn_exp.map_sum_le (fun j _ => hP_nonneg i j) (hP_row i)
            (fun j _ => Set.mem_univ (k j))
    _ = ∑ j, (∑ i, P i j) * Real.exp (k j) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ = ∑ j, Real.exp (k j) := by simp_rw [hP_col, one_mul]
    _ = (NormedSpace.exp K).trace.re := (trace_exp_isHermitian_re hK).symm

/-! ### Main theorems -/

theorem gibbs_density [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) : IsDensity (gibbs H) := by
  have hZ : 0 < (NormedSpace.exp H).trace.re := trace_exp_isHermitian_pos hH
  rw [gibbs_eq_conj_diagonal hH]
  refine isDensity_conj_diagonal hH.eigenvectorUnitary.prop
    (fun i => div_nonneg (Real.exp_pos _).le hZ.le) ?_
  rw [← Finset.sum_div, ← trace_exp_isHermitian_re hH, div_self hZ.ne']

/-- **Convexity of `log Tr exp`** (Peierls and Bogoliubov). -/
theorem logTr_ge [Nonempty n] {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    logTr H + (gibbs H * (K - H)).trace.re ≤ logTr K := by
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary.prop
  set h : n → ℝ := hH.eigenvalues
  set Z : ℝ := (NormedSpace.exp H).trace.re
  have hZ : 0 < Z := trace_exp_isHermitian_pos hH
  set p : n → ℝ := fun i => Real.exp (h i) / Z
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (Real.exp_pos _).le hZ.le
  have hp1 : ∑ i, p i = 1 := by
    simp only [p]
    rw [← Finset.sum_div, ← trace_exp_isHermitian_re hH, div_self hZ.ne']
  set d : n → ℝ := fun i => ((Uᴴ * K * U) i i).re - h i
  have htr : (gibbs H * (K - H)).trace.re = ∑ i, p i * d i := by
    rw [gibbs_eq_conj_diagonal hH, trace_conj_diagonal_mul_re hU]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hUH : Uᴴ * H * U = Matrix.diagonal (fun j => (h j : ℂ)) := by
      conv_lhs => rw [isHermitian_eq_conj_diagonal hH]
      simp only [U, h, ← Matrix.mul_assoc, conjTranspose_mul_unitary hU, one_mul]
      rw [Matrix.mul_assoc, conjTranspose_mul_unitary hU, mul_one]
    have hsub : Uᴴ * (K - H) * U = Uᴴ * K * U - Matrix.diagonal (fun j => (h j : ℂ)) := by
      rw [mul_sub, sub_mul, hUH]
    rw [hsub]
    simp [d, Matrix.diagonal_apply]
  have hpeierls : Z * Real.exp (∑ i, p i * d i) ≤ (NormedSpace.exp K).trace.re := by
    have hj : Real.exp (∑ i, p i * d i) ≤ ∑ i, p i * Real.exp (d i) := by
      simpa [smul_eq_mul] using
        convexOn_exp.map_sum_le (fun i _ => hp i) hp1 (fun i _ => Set.mem_univ (d i))
    calc Z * Real.exp (∑ i, p i * d i)
        ≤ Z * ∑ i, p i * Real.exp (d i) := mul_le_mul_of_nonneg_left hj hZ.le
      _ = ∑ i, Z * (p i * Real.exp (d i)) := Finset.mul_sum ..
      _ = ∑ i, Real.exp ((Uᴴ * K * U) i i).re := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hZp : Z * p i = Real.exp (h i) := mul_div_cancel₀ _ hZ.ne'
          calc Z * (p i * Real.exp (d i))
              = (Z * p i) * Real.exp (d i) := by ring
            _ = Real.exp (h i) * Real.exp (d i) := by rw [hZp]
            _ = Real.exp (h i + d i) := (Real.exp_add ..).symm
            _ = Real.exp ((Uᴴ * K * U) i i).re := by simp [d]
      _ ≤ (NormedSpace.exp K).trace.re := peierls hK hU
  have hlog := Real.log_le_log (mul_pos hZ (Real.exp_pos _)) hpeierls
  rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  simpa [logTr, Z, htr] using hlog

private lemma spectral_le_logTr_sub_trace {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {K : Matrix α α ℂ} (hK : K.IsHermitian) :
    -∑ i, p i * Real.log (p i) ≤
      logTr K - ((U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) * K).trace.re := by
  set k : α → ℝ := fun i => ((Uᴴ * K * U) i i).re
  have htr : ((U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) * K).trace.re = ∑ i, p i * k i :=
    trace_conj_diagonal_mul_re hU p K
  set s : Finset α := Finset.univ.filter fun i => 0 < p i
  have hzero : ∀ i, i ∉ s → p i = 0 := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hp i)
  have hs_sum : ∑ i ∈ s, p i = 1 := by
    rw [← hp1]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hzero i hi
  have hs_k : ∑ i ∈ s, p i * k i = ∑ i, p i * k i :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hzero i hi]
  have hs_log : ∑ i ∈ s, p i * Real.log (p i) = ∑ i, p i * Real.log (p i) :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hzero i hi]
  have hj : Real.exp (∑ i ∈ s, p i * (k i - Real.log (p i))) ≤
      (NormedSpace.exp K).trace.re := by
    have h1 : Real.exp (∑ i ∈ s, p i * (k i - Real.log (p i))) ≤
        ∑ i ∈ s, p i * Real.exp (k i - Real.log (p i)) := by
      simpa [smul_eq_mul] using
        convexOn_exp.map_sum_le (fun i _ => hp i) hs_sum
          (fun i _ => Set.mem_univ (k i - Real.log (p i)))
    have h2 : ∑ i ∈ s, p i * Real.exp (k i - Real.log (p i)) = ∑ i ∈ s, Real.exp (k i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
      rw [Real.exp_sub, Real.exp_log hpi, mul_div_cancel₀ _ hpi.ne']
    have h3 : ∑ i ∈ s, Real.exp (k i) ≤ ∑ i, Real.exp (k i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => (Real.exp_pos _).le
    exact h1.trans (h2.le.trans (h3.trans (peierls hK hU)))
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp] at hlog
  have hexpand : ∑ i ∈ s, p i * (k i - Real.log (p i)) =
      (∑ i, p i * k i) - ∑ i, p i * Real.log (p i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hs_k, hs_log]
  rw [hexpand] at hlog
  rw [htr, logTr_eq]
  linarith

private lemma spectral_le_entropy_aux {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (p i) ≤ entropy (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) := by
  haveI := nonempty_hermitian (α := α)
  exact le_ciInf fun K => spectral_le_logTr_sub_trace hU hp hp1 K.prop

/-- The entropy of a mixture of the vectors of an orthonormal basis (the columns of `U`). -/
theorem spectral_le_entropy [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (p i) ≤ entropy (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) :=
  spectral_le_entropy_aux hU hp hp1

private lemma zero_le_neg_sum_mul_log {α : Type} [Fintype α]
    {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ -∑ i, p i * Real.log (p i) := by
  have hle : ∑ i, p i * Real.log (p i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    have hpi1 : p i ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    exact mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.log_nonpos (hp i) hpi1)
  linarith

private lemma density_eigenvalues_sum {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    ∑ i, hρ.pos.isHermitian.eigenvalues i = 1 := by
  have hH := hρ.pos.isHermitian
  have htr : ρ.trace = ((∑ i, hH.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hH]
    rw [trace_conj_unitary hH.eigenvectorUnitary.prop, Matrix.trace_diagonal, Complex.ofReal_sum]
  have hre := congr_arg Complex.re (hρ.one.symm.trans htr)
  simpa using hre.symm

private lemma zero_le_logTr_sub_trace {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {ρ K : Matrix α α ℂ} (hρ : IsDensity ρ) (hK : K.IsHermitian) :
    0 ≤ logTr K - (ρ * K).trace.re := by
  have hH := hρ.pos.isHermitian
  have hp : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.pos.eigenvalues_nonneg i
  have hp1 : ∑ i, hH.eigenvalues i = 1 := density_eigenvalues_sum hρ
  have h1 := zero_le_neg_sum_mul_log hp hp1
  have h2 := spectral_le_logTr_sub_trace hH.eigenvectorUnitary.prop hp hp1 hK
  rw [← isHermitian_eq_conj_diagonal hH] at h2
  exact h1.trans h2

private lemma entropy_bddBelow {α : Type} [Fintype α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    BddBelow (Set.range fun K : {K : Matrix α α ℂ // K.IsHermitian} =>
      logTr K.val - (ρ * K.val).trace.re) :=
  ⟨0, by rintro _ ⟨K, rfl⟩; exact zero_le_logTr_sub_trace hρ K.prop⟩

theorem entropy_nonneg [Nonempty n] {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) : 0 ≤ entropy ρ := by
  haveI := nonempty_hermitian (α := n)
  exact le_ciInf fun K => zero_le_logTr_sub_trace hρ K.prop

/-- **Gibbs' inequality.** -/
theorem entropy_add_le [Nonempty n] {ρ H : Matrix n n ℂ} (hρ : IsDensity ρ) (hH : H.IsHermitian) :
    entropy ρ + (ρ * H).trace.re ≤ logTr H := by
  have h : entropy ρ ≤ logTr H - (ρ * H).trace.re :=
    ciInf_le (entropy_bddBelow hρ) ⟨H, hH⟩
  linarith

theorem entropy_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    entropy (gibbs H) + (gibbs H * H).trace.re = logTr H := by
  apply le_antisymm (entropy_add_le (gibbs_density hH) hH)
  haveI := nonempty_hermitian (α := n)
  have hge : logTr H - (gibbs H * H).trace.re ≤ entropy (gibbs H) := by
    apply le_ciInf
    rintro ⟨K, hK⟩
    have h1 := logTr_ge hH hK
    have hsub : (gibbs H * (K - H)).trace.re =
        (gibbs H * K).trace.re - (gibbs H * H).trace.re := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith
  linarith

theorem entropy_le_log_card [Nonempty n] {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    entropy ρ ≤ Real.log (Fintype.card n) := by
  have h := entropy_add_le hρ (Matrix.isHermitian_zero (n := n) (α := ℂ))
  have h0 : (ρ * 0).trace.re = 0 := by simp
  have hlog0 : logTr (0 : Matrix n n ℂ) = Real.log (Fintype.card n) := by
    simp [logTr, exp_zero_matrix, Matrix.trace_one]
  linarith

/-! ### Exact spectral entropy and block-matrix helpers for `entropy_mix` -/

private lemma entropy_eq_spectral {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    entropy (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) = -∑ i, p i * Real.log (p i) := by
  set ρ := U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ
  have hρ : IsDensity ρ := isDensity_conj_diagonal hU hp hp1
  apply le_antisymm _ (spectral_le_entropy_aux hU hp hp1)
  have hbound : ∀ k : ℕ, entropy ρ ≤
      Real.log (1 + (Fintype.card α : ℝ) * (1 / ((k : ℝ) + 1))) -
        ∑ i, p i * Real.log (p i + 1 / ((k : ℝ) + 1)) := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set d : α → ℝ := fun i => Real.log (p i + δ)
    set K : Matrix α α ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
    have hK : K.IsHermitian := isHermitian_conj_diagonal U d
    have hexp : (NormedSpace.exp K).trace.re = 1 + (Fintype.card α : ℝ) * δ := by
      rw [exp_conj_diagonal hU d, trace_conj_unitary hU, Matrix.trace_diagonal]
      simp only [Complex.re_sum, Complex.ofReal_re, d]
      have hsum : ∑ i : α, Real.exp (Real.log (p i + δ)) = ∑ i : α, (p i + δ) :=
        Finset.sum_congr rfl fun i _ => Real.exp_log (by linarith [hp i])
      rw [hsum, Finset.sum_add_distrib, hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htr : (ρ * K).trace.re = ∑ i, p i * Real.log (p i + δ) := by
      rw [trace_conj_diagonal_mul_re hU]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hUK : Uᴴ * K * U = Matrix.diagonal (fun j => (d j : ℂ)) := by
        simp only [K, ← Matrix.mul_assoc, conjTranspose_mul_unitary hU, one_mul]
        rw [Matrix.mul_assoc, conjTranspose_mul_unitary hU, mul_one]
      rw [hUK]
      simp [d, Matrix.diagonal_apply]
    have hle := entropy_add_le hρ hK
    rw [logTr_eq, hexp, htr] at hle
    linarith
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + (Fintype.card α : ℝ) * (1 / ((k : ℝ) + 1)))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (Fintype.card α : ℝ))).mul h0)
    rw [mul_zero, add_zero] at h
    exact h
  have hlog1 : Tendsto (fun k : ℕ => Real.log (1 + (Fintype.card α : ℝ) * (1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h
    exact h
  have hterm : ∀ i : α, Tendsto (fun k : ℕ => p i * Real.log (p i + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (p i * Real.log (p i))) := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi, tendsto_const_nhds]
    · have hadd : Tendsto (fun k : ℕ => p i + 1 / ((k : ℝ) + 1)) atTop (𝓝 (p i)) := by
        have h := (tendsto_const_nhds (x := p i)).add h0
        rw [add_zero] at h
        exact h
      exact (tendsto_const_nhds (x := p i)).mul ((Real.continuousAt_log hpi).tendsto.comp hadd)
  have hlim : Tendsto (fun k : ℕ =>
      Real.log (1 + (Fintype.card α : ℝ) * (1 / ((k : ℝ) + 1))) -
        ∑ i, p i * Real.log (p i + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (-∑ i, p i * Real.log (p i))) := by
    have h := hlog1.sub (tendsto_finset_sum Finset.univ fun i _ => hterm i)
    rw [zero_sub] at h
    exact h
  exact ge_of_tendsto' hlim hbound

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.roots_mul, Polynomial.roots_X_sub_C, ih]
    · simp [ha]
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)

private lemma charpoly_isHermitian {α : Type} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    H.charpoly = ∏ i, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
  set U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := hH.eigenvectorUnitary.prop
  set D : Matrix α α ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have h1 : H.charpoly = D.charpoly := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hH]
    rw [Matrix.charpoly_mul_comm (U * D) Uᴴ, ← Matrix.mul_assoc,
      conjTranspose_mul_unitary hU, one_mul]
  rw [h1, Matrix.charpoly]
  have hcm : Matrix.charmatrix D =
      Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Matrix.charmatrix_apply_eq, Matrix.diagonal_apply]
    · simp [D, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.diagonal_apply, hij]
  rw [hcm, Matrix.det_diagonal]

private lemma entropy_mul_conjTranspose_eq {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Matrix α α ℂ) (h1 : IsDensity (X * Xᴴ)) (h2 : IsDensity (Xᴴ * X)) :
    entropy (X * Xᴴ) = entropy (Xᴴ * X) := by
  have hA := h1.pos.isHermitian
  have hB := h2.pos.isHermitian
  have hS1 : entropy (X * Xᴴ) = -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hA]
    exact entropy_eq_spectral hA.eigenvectorUnitary.prop
      (fun i => h1.pos.eigenvalues_nonneg i) (density_eigenvalues_sum h1)
  have hS2 : entropy (Xᴴ * X) = -∑ i, hB.eigenvalues i * Real.log (hB.eigenvalues i) := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hB]
    exact entropy_eq_spectral hB.eigenvectorUnitary.prop
      (fun i => h2.pos.eigenvalues_nonneg i) (density_eigenvalues_sum h2)
  have hcp : (∏ i : α, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))) =
      ∏ i : α, (Polynomial.X - Polynomial.C (hB.eigenvalues i : ℂ)) := by
    rw [← charpoly_isHermitian hA, ← charpoly_isHermitian hB]
    exact Matrix.charpoly_mul_comm X Xᴴ
  have hroots : Finset.univ.val.map (fun i => (hA.eigenvalues i : ℂ)) =
      Finset.univ.val.map (fun i => (hB.eigenvalues i : ℂ)) := by
    rw [← roots_prod_X_sub_C, ← roots_prod_X_sub_C, hcp]
  have hre : Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map hB.eigenvalues := by
    have h := congr_arg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using h
  have hsum : ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) =
      ∑ i, hB.eigenvalues i * Real.log (hB.eigenvalues i) := by
    have h := congr_arg (fun s : Multiset ℝ => (s.map (fun x => x * Real.log x)).sum) hre
    rw [Multiset.map_map, Multiset.map_map] at h
    exact h
  rw [hS1, hS2, hsum]

private def blockDiag {α : Type} (A B : Matrix α α ℂ) : Matrix (α × Bool) (α × Bool) ℂ :=
  fun p q =>
    match p.2, q.2 with
    | false, false => A p.1 q.1
    | true, true   => B p.1 q.1
    | _, _         => 0

private lemma blockDiag_mul {α : Type} [Fintype α] (A₁ B₁ A₂ B₂ : Matrix α α ℂ) :
    blockDiag A₁ B₁ * blockDiag A₂ B₂ = blockDiag (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, bi⟩ ⟨j, bj⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, blockDiag]
  cases bi <;> cases bj <;> simp

private lemma blockDiag_conjTranspose {α : Type} (A B : Matrix α α ℂ) :
    (blockDiag A B)ᴴ = blockDiag Aᴴ Bᴴ := by
  ext ⟨i, bi⟩ ⟨j, bj⟩
  cases bi <;> cases bj <;> simp [blockDiag, Matrix.conjTranspose_apply]

private lemma blockDiag_one {α : Type} [DecidableEq α] :
    blockDiag (1 : Matrix α α ℂ) (1 : Matrix α α ℂ) = 1 := by
  ext ⟨i, bi⟩ ⟨j, bj⟩
  cases bi <;> cases bj <;> simp [blockDiag, Matrix.one_apply]

private lemma blockDiag_diagonal {α : Type} [DecidableEq α] (d₁ d₂ : α → ℂ) :
    blockDiag (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal (fun p : α × Bool => if p.2 then d₂ p.1 else d₁ p.1) := by
  ext ⟨i, bi⟩ ⟨j, bj⟩
  cases bi <;> cases bj <;> simp [blockDiag, Matrix.diagonal_apply]

private lemma blockDiag_unitary {α : Type} [Fintype α] [DecidableEq α]
    {U₁ U₂ : Matrix α α ℂ} (hU₁ : U₁ ∈ Matrix.unitaryGroup α ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup α ℂ) :
    blockDiag U₁ U₂ ∈ Matrix.unitaryGroup (α × Bool) ℂ := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, blockDiag_conjTranspose, blockDiag_mul,
      conjTranspose_mul_unitary hU₁, conjTranspose_mul_unitary hU₂, blockDiag_one]
  · rw [Matrix.star_eq_conjTranspose, blockDiag_conjTranspose, blockDiag_mul,
      unitary_mul_conjTranspose hU₁, unitary_mul_conjTranspose hU₂, blockDiag_one]

private lemma blockDiag_trace {α : Type} [Fintype α] (A B : Matrix α α ℂ) :
    (blockDiag A B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fintype.sum_bool, blockDiag,
    Finset.sum_add_distrib, add_comm]

private lemma isHermitian_sub_real_smul_one {α : Type} [DecidableEq α]
    {K : Matrix α α ℂ} (hK : K.IsHermitian) (c : ℝ) :
    (K - (c : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hK, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

private lemma trace_exp_sub_logTr {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {K : Matrix α α ℂ} (hK : K.IsHermitian) :
    (NormedSpace.exp (K - (logTr K : ℂ) • (1 : Matrix α α ℂ))).trace.re = 1 := by
  set U : Matrix α α ℂ := (hK.eigenvectorUnitary : Matrix α α ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := hK.eigenvectorUnitary.prop
  set d : α → ℝ := hK.eigenvalues
  set d' : α → ℝ := fun i => d i - logTr K
  have hK' : K - (logTr K : ℂ) • (1 : Matrix α α ℂ) =
      U * Matrix.diagonal (fun i => (d' i : ℂ)) * Uᴴ := by
    have hone : (logTr K : ℂ) • (1 : Matrix α α ℂ) =
        U * Matrix.diagonal (fun _ => (logTr K : ℂ)) * Uᴴ := by
      have hdiag : Matrix.diagonal (fun _ : α => (logTr K : ℂ)) =
          (logTr K : ℂ) • (1 : Matrix α α ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
      rw [hdiag, mul_smul_comm, smul_mul_assoc, mul_one, unitary_mul_conjTranspose hU]
    have hKeq : K = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ :=
      isHermitian_eq_conj_diagonal hK
    calc K - (logTr K : ℂ) • (1 : Matrix α α ℂ)
        = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ -
            U * Matrix.diagonal (fun _ => (logTr K : ℂ)) * Uᴴ := by rw [← hone, ← hKeq]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) -
            Matrix.diagonal (fun _ => (logTr K : ℂ))) * Uᴴ := by rw [← sub_mul, ← mul_sub]
      _ = U * Matrix.diagonal (fun i => (d' i : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases h : i = j <;> simp [d', Matrix.diagonal_apply, h]
  rw [hK', exp_conj_diagonal hU d', trace_conj_unitary hU, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, d']
  have hpos : 0 < (NormedSpace.exp K).trace.re := trace_exp_isHermitian_pos hK
  calc ∑ i, Real.exp (d i - logTr K)
      = ∑ i, Real.exp (d i) / Real.exp (logTr K) := by simp_rw [Real.exp_sub]
    _ = (∑ i, Real.exp (d i)) / Real.exp (logTr K) := (Finset.sum_div ..).symm
    _ = (NormedSpace.exp K).trace.re / (NormedSpace.exp K).trace.re := by
        rw [← trace_exp_isHermitian_re hK, logTr_eq, Real.exp_log hpos]
    _ = 1 := div_self hpos.ne'

private lemma blockDiag_exp_trace_re {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (blockDiag A B)).trace.re =
      (NormedSpace.exp A).trace.re + (NormedSpace.exp B).trace.re := by
  set U₁ : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  set U₂ : Matrix α α ℂ := (hB.eigenvectorUnitary : Matrix α α ℂ)
  have hU : blockDiag U₁ U₂ ∈ Matrix.unitaryGroup (α × Bool) ℂ :=
    blockDiag_unitary hA.eigenvectorUnitary.prop hB.eigenvectorUnitary.prop
  set d : α × Bool → ℝ := fun p => if p.2 then hB.eigenvalues p.1 else hA.eigenvalues p.1
  have hdiag : Matrix.diagonal (fun p : α × Bool => (d p : ℂ)) =
      blockDiag (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)))
        (Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) := by
    rw [blockDiag_diagonal]
    congr 1; ext ⟨i, b⟩; cases b <;> simp [d]
  have hAeq : U₁ * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * U₁ᴴ = A :=
    (isHermitian_eq_conj_diagonal hA).symm
  have hBeq : U₂ * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * U₂ᴴ = B :=
    (isHermitian_eq_conj_diagonal hB).symm
  have hblk : blockDiag A B =
      blockDiag U₁ U₂ * Matrix.diagonal (fun p => (d p : ℂ)) * (blockDiag U₁ U₂)ᴴ := by
    rw [hdiag, blockDiag_conjTranspose, blockDiag_mul, blockDiag_mul, hAeq, hBeq]
  rw [hblk, exp_conj_diagonal hU d, trace_conj_unitary hU, Matrix.trace_diagonal,
    Complex.re_sum, trace_exp_isHermitian_re hA, trace_exp_isHermitian_re hB]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, d]
  exact add_comm _ _

private lemma conj_diagonal_sqrt_mul_self {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {s : ℝ} (hs : 0 ≤ s) {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) :
    let R := U * Matrix.diagonal (fun i => (Real.sqrt (s * p i) : ℂ)) * Uᴴ
    R * R = (s : ℂ) • (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) := by
  intro R
  set D := Matrix.diagonal (fun i => (Real.sqrt (s * p i) : ℂ))
  have hDD : D * D = Matrix.diagonal (fun i => ((s * p i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hs (hp i))]
  have h1 : R * R = U * Matrix.diagonal (fun i => ((s * p i : ℝ) : ℂ)) * Uᴴ := by
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * (D * ((Uᴴ * U) * D)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [conjTranspose_mul_unitary hU, one_mul]
      _ = U * Matrix.diagonal (fun i => ((s * p i : ℝ) : ℂ)) * Uᴴ := by rw [hDD]
  rw [h1, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply]
  · simp [Matrix.diagonal_apply, hij]

private def mixFactor {α : Type} (R₁ R₂ : Matrix α α ℂ) : Matrix (α × Bool) (α × Bool) ℂ :=
  fun p q =>
    match p.2, q.2 with
    | false, false => R₁ p.1 q.1
    | false, true  => R₂ p.1 q.1
    | true, _      => 0

private lemma mixFactor_mul_conjTranspose {α : Type} [Fintype α]
    {R₁ R₂ : Matrix α α ℂ} (hR₁ : R₁ᴴ = R₁) (hR₂ : R₂ᴴ = R₂) :
    mixFactor R₁ R₂ * (mixFactor R₁ R₂)ᴴ = blockDiag (R₁ * R₁ + R₂ * R₂) 0 := by
  ext ⟨i, bi⟩ ⟨j, bj⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Matrix.conjTranspose_apply]
  cases bi <;> cases bj <;> simp only [mixFactor, blockDiag]
  · rw [Finset.sum_add_distrib]
    have h1 : ∑ k, R₁ i k * star (R₁ j k) = (R₁ * R₁ᴴ) i j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h2 : ∑ k, R₂ i k * star (R₂ j k) = (R₂ * R₂ᴴ) i j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, h2, hR₁, hR₂]
    simp [add_comm]
  · simp
  · simp
  · simp

private lemma mixFactor_conjTranspose_mul_ff {α : Type} [Fintype α]
    {R₁ R₂ : Matrix α α ℂ} (hR₁ : R₁ᴴ = R₁) (i j : α) :
    ((mixFactor R₁ R₂)ᴴ * mixFactor R₁ R₂) (i, false) (j, false) = (R₁ * R₁) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Matrix.conjTranspose_apply]
  simp only [mixFactor, star_zero, mul_zero, zero_mul, zero_add]
  have h : ∑ k, star (R₁ k i) * R₁ k j = (R₁ᴴ * R₁) i j := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h, hR₁]

private lemma mixFactor_conjTranspose_mul_tt {α : Type} [Fintype α]
    {R₁ R₂ : Matrix α α ℂ} (hR₂ : R₂ᴴ = R₂) (i j : α) :
    ((mixFactor R₁ R₂)ᴴ * mixFactor R₁ R₂) (i, true) (j, true) = (R₂ * R₂) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Matrix.conjTranspose_apply]
  simp only [mixFactor, star_zero, mul_zero, zero_mul, zero_add]
  have h : ∑ k, star (R₂ k i) * R₂ k j = (R₂ᴴ * R₂) i j := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h, hR₂]

private lemma entropy_blockDiag_zero {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    entropy ρ = entropy (blockDiag ρ 0) := by
  have hH := hρ.pos.isHermitian
  set W : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hW := hH.eigenvectorUnitary.prop
  set q : α → ℝ := hH.eigenvalues
  have hq : ∀ i, 0 ≤ q i := fun i => hρ.pos.eigenvalues_nonneg i
  have hq1 : ∑ i, q i = 1 := density_eigenvalues_sum hρ
  have hSρ : entropy ρ = -∑ i, q i * Real.log (q i) := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hH]
    exact entropy_eq_spectral hW hq hq1
  have hW1 : blockDiag W 1 ∈ Matrix.unitaryGroup (α × Bool) ℂ :=
    blockDiag_unitary hW (Unitary.mem_iff.mpr ⟨by simp, by simp⟩)
  set q' : α × Bool → ℝ := fun p => if p.2 then 0 else q p.1
  have hdiag' : Matrix.diagonal (fun p : α × Bool => (q' p : ℂ)) =
      blockDiag (Matrix.diagonal (fun i => (q i : ℂ)))
        (Matrix.diagonal (fun _ : α => (0 : ℂ))) := by
    rw [blockDiag_diagonal]
    congr 1; ext ⟨i, b⟩; cases b <;> simp [q']
  have hblk : blockDiag ρ 0 = blockDiag W 1 *
      Matrix.diagonal (fun p : α × Bool => (q' p : ℂ)) *
      (blockDiag W 1)ᴴ := by
    rw [hdiag', blockDiag_conjTranspose, blockDiag_mul, blockDiag_mul]
    have h1' : W * Matrix.diagonal (fun i => (q i : ℂ)) * Wᴴ = ρ :=
      (isHermitian_eq_conj_diagonal hH).symm
    have h2' : (1 : Matrix α α ℂ) * Matrix.diagonal (fun _ : α => (0 : ℂ)) *
        (1 : Matrix α α ℂ)ᴴ = 0 := by simp
    rw [h1', h2']
  have hq'_nonneg : ∀ p : α × Bool, 0 ≤ q' p := by
    rintro ⟨i, b⟩; cases b <;> simp [q', hq i]
  have hq'_sum : ∑ p : α × Bool, q' p = 1 := by
    simp [q', Fintype.sum_prod_type, Fintype.sum_bool, hq1]
  have hSblk : entropy (blockDiag ρ 0) = -∑ p : α × Bool, q' p * Real.log (q' p) := by
    rw [hblk]
    exact entropy_eq_spectral hW1 hq'_nonneg hq'_sum
  rw [hSρ, hSblk]
  simp [q', Fintype.sum_prod_type, Fintype.sum_bool]

private lemma entropy_mix_eq_X {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {ρ₁ ρ₂ : Matrix α α ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ X : Matrix (α × Bool) (α × Bool) ℂ,
      IsDensity (Xᴴ * X) ∧
      entropy ((s : ℂ) • ρ₁ + ((1 - s : ℝ) : ℂ) • ρ₂) = entropy (Xᴴ * X) ∧
      (∀ i j, (Xᴴ * X) (i, false) (j, false) = ((s : ℂ) • ρ₁) i j) ∧
      (∀ i j, (Xᴴ * X) (i, true) (j, true) = (((1 - s : ℝ) : ℂ) • ρ₂) i j) := by
  set ρ := (s : ℂ) • ρ₁ + ((1 - s : ℝ) : ℂ) • ρ₂
  have hH₁ := h₁.pos.isHermitian
  have hH₂ := h₂.pos.isHermitian
  set U₁ : Matrix α α ℂ := (hH₁.eigenvectorUnitary : Matrix α α ℂ)
  set U₂ : Matrix α α ℂ := (hH₂.eigenvectorUnitary : Matrix α α ℂ)
  set R₁ : Matrix α α ℂ :=
    U₁ * Matrix.diagonal (fun i => (Real.sqrt (s * hH₁.eigenvalues i) : ℂ)) * U₁ᴴ
  set R₂ : Matrix α α ℂ :=
    U₂ * Matrix.diagonal (fun i => (Real.sqrt ((1 - s) * hH₂.eigenvalues i) : ℂ)) * U₂ᴴ
  have hR₁_herm : R₁ᴴ = R₁ := isHermitian_conj_diagonal U₁ _
  have hR₂_herm : R₂ᴴ = R₂ := isHermitian_conj_diagonal U₂ _
  have hR₁_sq : R₁ * R₁ = (s : ℂ) • ρ₁ := by
    conv_rhs => rw [isHermitian_eq_conj_diagonal hH₁]
    exact conj_diagonal_sqrt_mul_self hH₁.eigenvectorUnitary.prop h0
      (fun i => h₁.pos.eigenvalues_nonneg i)
  have hR₂_sq : R₂ * R₂ = ((1 - s : ℝ) : ℂ) • ρ₂ := by
    conv_rhs => rw [isHermitian_eq_conj_diagonal hH₂]
    exact conj_diagonal_sqrt_mul_self hH₂.eigenvectorUnitary.prop (sub_nonneg.mpr h1)
      (fun i => h₂.pos.eigenvalues_nonneg i)
  set X : Matrix (α × Bool) (α × Bool) ℂ := mixFactor R₁ R₂
  have hXXh : X * Xᴴ = blockDiag ρ 0 := by
    rw [mixFactor_mul_conjTranspose hR₁_herm hR₂_herm, hR₁_sq, hR₂_sq]
  have hρ_dens : IsDensity ρ := by
    refine ⟨?_, ?_⟩
    · have h1p : ((s : ℂ) • ρ₁).PosSemidef := by
        have h : (s : ℂ) • ρ₁ = R₁ᴴ * R₁ := by rw [hR₁_herm, hR₁_sq]
        rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self R₁
      have h2p : (((1 - s : ℝ) : ℂ) • ρ₂).PosSemidef := by
        have h : ((1 - s : ℝ) : ℂ) • ρ₂ = R₂ᴴ * R₂ := by rw [hR₂_herm, hR₂_sq]
        rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self R₂
      exact h1p.add h2p
    · simp only [ρ, Matrix.trace_add, Matrix.trace_smul, h₁.one, h₂.one, smul_eq_mul, mul_one]
      push_cast; ring
  have hXXh_dens : IsDensity (X * Xᴴ) := by
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose X, ?_⟩
    rw [hXXh, blockDiag_trace, hρ_dens.one, Matrix.trace_zero, add_zero]
  have hXhX_dens : IsDensity (Xᴴ * X) := by
    refine ⟨Matrix.posSemidef_conjTranspose_mul_self X, ?_⟩
    rw [Matrix.trace_mul_comm Xᴴ X, hXXh_dens.one]
  refine ⟨X, hXhX_dens, ?_, ?_, ?_⟩
  · calc entropy ρ
        = entropy (blockDiag ρ 0) := entropy_blockDiag_zero hρ_dens
      _ = entropy (X * Xᴴ) := by rw [hXXh]
      _ = entropy (Xᴴ * X) := entropy_mul_conjTranspose_eq X hXXh_dens hXhX_dens
  · intro i j
    rw [mixFactor_conjTranspose_mul_ff hR₁_herm, hR₁_sq]
  · intro i j
    rw [mixFactor_conjTranspose_mul_tt hR₂_herm, hR₂_sq]

private lemma entropy_mix_upper_step {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {ρ₁ ρ₂ : Matrix α α ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    {s : ℝ} {X : Matrix (α × Bool) (α × Bool) ℂ}
    (hX_dens : IsDensity (Xᴴ * X))
    (hX_ff : ∀ i j, (Xᴴ * X) (i, false) (j, false) = ((s : ℂ) • ρ₁) i j)
    (hX_tt : ∀ i j, (Xᴴ * X) (i, true) (j, true) = (((1 - s : ℝ) : ℂ) • ρ₂) i j)
    {K₁ K₂ : Matrix α α ℂ} (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    entropy (Xᴴ * X) ≤ Real.log 2 +
      s * (logTr K₁ - (ρ₁ * K₁).trace.re) +
      (1 - s) * (logTr K₂ - (ρ₂ * K₂).trace.re) := by
  set K₁' := K₁ - (logTr K₁ : ℂ) • (1 : Matrix α α ℂ)
  set K₂' := K₂ - (logTr K₂ : ℂ) • (1 : Matrix α α ℂ)
  have hK₁' : K₁'.IsHermitian := isHermitian_sub_real_smul_one hK₁ (logTr K₁)
  have hK₂' : K₂'.IsHermitian := isHermitian_sub_real_smul_one hK₂ (logTr K₂)
  have hKblk : (blockDiag K₁' K₂').IsHermitian := by
    rw [Matrix.IsHermitian, blockDiag_conjTranspose, hK₁', hK₂']
  have hlogblk : logTr (blockDiag K₁' K₂') = Real.log 2 := by
    rw [logTr_eq, blockDiag_exp_trace_re hK₁' hK₂',
      trace_exp_sub_logTr hK₁, trace_exp_sub_logTr hK₂]
    norm_num
  have htrblk : ((Xᴴ * X) * blockDiag K₁' K₂').trace.re =
      s * ((ρ₁ * K₁).trace.re - logTr K₁) + (1 - s) * ((ρ₂ * K₂).trace.re - logTr K₂) := by
    have htr : ((Xᴴ * X) * blockDiag K₁' K₂').trace =
        (((s : ℂ) • ρ₁) * K₁').trace + ((((1 - s : ℝ) : ℂ) • ρ₂) * K₂').trace := by
      have haux : ∀ (M : Matrix (α × Bool) (α × Bool) ℂ),
          (∀ i j, M (i, false) (j, false) = ((s : ℂ) • ρ₁) i j) →
          (∀ i j, M (i, true) (j, true) = (((1 - s : ℝ) : ℂ) • ρ₂) i j) →
          (M * blockDiag K₁' K₂').trace =
            (((s : ℂ) • ρ₁) * K₁').trace + ((((1 - s : ℝ) : ℂ) • ρ₂) * K₂').trace := by
        intro M hM_ff hM_tt
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, blockDiag]
        simp only [mul_zero, zero_add, add_zero, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hM_ff]
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hM_tt]
      exact haux (Xᴴ * X) hX_ff hX_tt
    rw [htr, Complex.add_re]
    have h1' : ((((s : ℂ) • ρ₁) * K₁').trace).re = s * ((ρ₁ * K₁).trace.re - logTr K₁) := by
      have hc : (((s : ℂ) • ρ₁) * K₁').trace =
          (s : ℂ) * ((ρ₁ * K₁).trace - (logTr K₁ : ℂ)) := by
        simp only [K₁', smul_mul_assoc, mul_sub, mul_smul_comm, mul_one,
          Matrix.trace_smul, Matrix.trace_sub, h₁.one, smul_eq_mul]
        ring
      rw [hc]
      simp [Complex.mul_re]
    have h2' : (((((1 - s : ℝ) : ℂ) • ρ₂) * K₂').trace).re =
        (1 - s) * ((ρ₂ * K₂).trace.re - logTr K₂) := by
      have hc : ((((1 - s : ℝ) : ℂ) • ρ₂) * K₂').trace =
          ((1 - s : ℝ) : ℂ) * ((ρ₂ * K₂).trace - (logTr K₂ : ℂ)) := by
        simp only [K₂', smul_mul_assoc, mul_sub, mul_smul_comm, mul_one,
          Matrix.trace_smul, Matrix.trace_sub, h₂.one, smul_eq_mul]
        ring
      rw [hc]
      simp [Complex.mul_re]
    rw [h1', h2']
  have hgibbs := entropy_add_le hX_dens hKblk
  rw [hlogblk, htrblk] at hgibbs
  linarith

/-- The entropy is concave, and not much larger than its linear interpolation. -/
theorem entropy_mix [Nonempty n] {ρ₁ ρ₂ : Matrix n n ℂ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    s * entropy ρ₁ + (1 - s) * entropy ρ₂ ≤ entropy ((s : ℂ) • ρ₁ + ((1 - s : ℝ) : ℂ) • ρ₂) ∧
      entropy ((s : ℂ) • ρ₁ + ((1 - s : ℝ) : ℂ) • ρ₂) ≤
        s * entropy ρ₁ + (1 - s) * entropy ρ₂ + Real.log 2 := by
  set ρ := (s : ℂ) • ρ₁ + ((1 - s : ℝ) : ℂ) • ρ₂
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr h1
  constructor
  · haveI := nonempty_hermitian (α := n)
    apply le_ciInf
    rintro ⟨K, hK⟩
    have ha := entropy_add_le h₁ hK
    have hb := entropy_add_le h₂ hK
    have htr : (ρ * K).trace.re = s * (ρ₁ * K).trace.re + (1 - s) * (ρ₂ * K).trace.re := by
      simp [ρ, add_mul, Matrix.trace_add, Matrix.trace_smul, Complex.mul_re]
    rw [htr]
    nlinarith
  · by_cases hs0 : s = 0
    · have hρeq : ρ = ρ₂ := by simp [ρ, hs0]
      rw [hρeq, hs0]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    by_cases hs1' : s = 1
    · have hρeq : ρ = ρ₁ := by simp [ρ, hs1']
      rw [hρeq, hs1']
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hs_pos : 0 < s := lt_of_le_of_ne h0 (Ne.symm hs0)
    have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne h1 hs1')
    obtain ⟨X, hX_dens, hS_eq, hX_ff, hX_tt⟩ := entropy_mix_eq_X h₁ h₂ h0 h1
    have hstep : ∀ (K₁ K₂ : {K : Matrix n n ℂ // K.IsHermitian}),
        entropy ρ ≤ Real.log 2 +
          s * (logTr K₁.val - (ρ₁ * K₁.val).trace.re) +
          (1 - s) * (logTr K₂.val - (ρ₂ * K₂.val).trace.re) := by
      rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
      rw [hS_eq]
      exact entropy_mix_upper_step h₁ h₂ hX_dens hX_ff hX_tt hK₁ hK₂
    haveI := nonempty_hermitian (α := n)
    have hinf2 : ∀ K₁ : {K : Matrix n n ℂ // K.IsHermitian},
        entropy ρ - Real.log 2 - s * (logTr K₁.val - (ρ₁ * K₁.val).trace.re) ≤
          (1 - s) * entropy ρ₂ := by
      intro K₁
      have hdiv : (entropy ρ - Real.log 2 - s * (logTr K₁.val - (ρ₁ * K₁.val).trace.re)) /
          (1 - s) ≤ entropy ρ₂ := by
        apply le_ciInf
        intro K₂
        rw [div_le_iff₀ h1s_pos, mul_comm (logTr K₂.val - (ρ₂ * K₂.val).trace.re) (1 - s)]
        linarith [hstep K₁ K₂]
      have hmul := (div_le_iff₀ h1s_pos).mp hdiv
      rwa [mul_comm (entropy ρ₂) (1 - s)] at hmul
    have hinf1 : (entropy ρ - Real.log 2 - (1 - s) * entropy ρ₂) / s ≤ entropy ρ₁ := by
      apply le_ciInf
      intro K₁
      rw [div_le_iff₀ hs_pos, mul_comm (logTr K₁.val - (ρ₁ * K₁.val).trace.re) s]
      linarith [hinf2 K₁]
    have hfinal := (div_le_iff₀ hs_pos).mp hinf1
    rw [mul_comm (entropy ρ₁) s] at hfinal
    linarith

/-! ### Kronecker helpers for `entropy_subadditive` -/

private def kronProd {α β : Type} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

private def kronSum {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => A p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * B p.2 q.2

private lemma kronProd_unitary {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {U₁ : Matrix α α ℂ} {U₂ : Matrix β β ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup α ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup β ℂ) :
    kronProd U₁ U₂ ∈ Matrix.unitaryGroup (α × β) ℂ := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply]
    simp only [kronProd]
    have hfac : ∑ k₁ : α, ∑ k₂ : β, star (U₁ k₁ i₁ * U₂ k₂ i₂) * (U₁ k₁ j₁ * U₂ k₂ j₂) =
        (∑ k₁ : α, star (U₁ k₁ i₁) * U₁ k₁ j₁) * (∑ k₂ : β, star (U₂ k₂ i₂) * U₂ k₂ j₂) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      rw [star_mul]; ring
    rw [hfac]
    have h1 := congr_fun (congr_fun (conjTranspose_mul_unitary hU₁) i₁) j₁
    have h2 := congr_fun (congr_fun (conjTranspose_mul_unitary hU₂) i₂) j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2]
    by_cases h1eq : i₁ = j₁ <;> by_cases h2eq : i₂ = j₂ <;>
      simp [Matrix.one_apply, h1eq, h2eq]
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply]
    simp only [kronProd]
    have hfac : ∑ k₁ : α, ∑ k₂ : β, (U₁ i₁ k₁ * U₂ i₂ k₂) * star (U₁ j₁ k₁ * U₂ j₂ k₂) =
        (∑ k₁ : α, U₁ i₁ k₁ * star (U₁ j₁ k₁)) * (∑ k₂ : β, U₂ i₂ k₂ * star (U₂ j₂ k₂)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      rw [star_mul]; ring
    rw [hfac]
    have h1 := congr_fun (congr_fun (unitary_mul_conjTranspose hU₁) i₁) j₁
    have h2 := congr_fun (congr_fun (unitary_mul_conjTranspose hU₂) i₂) j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2]
    by_cases h1eq : i₁ = j₁ <;> by_cases h2eq : i₂ = j₂ <;>
      simp [Matrix.one_apply, h1eq, h2eq]

private lemma kronSum_eq_conj_diagonal {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {K₁ : Matrix α α ℂ} {K₂ : Matrix β β ℂ} (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    kronSum K₁ K₂ =
      kronProd (hK₁.eigenvectorUnitary : Matrix α α ℂ) (hK₂.eigenvectorUnitary : Matrix β β ℂ) *
      Matrix.diagonal (fun p : α × β => ((hK₁.eigenvalues p.1 + hK₂.eigenvalues p.2 : ℝ) : ℂ)) *
      (kronProd (hK₁.eigenvectorUnitary : Matrix α α ℂ) (hK₂.eigenvectorUnitary : Matrix β β ℂ))ᴴ := by
  set U₁ : Matrix α α ℂ := (hK₁.eigenvectorUnitary : Matrix α α ℂ)
  set U₂ : Matrix β β ℂ := (hK₂.eigenvectorUnitary : Matrix β β ℂ)
  have hU₁ := hK₁.eigenvectorUnitary.prop
  have hU₂ := hK₂.eigenvectorUnitary.prop
  set d₁ : α → ℝ := hK₁.eigenvalues
  set d₂ : β → ℝ := hK₂.eigenvalues
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [conj_diagonal_apply]
  simp only [Fintype.sum_prod_type, kronProd, Complex.ofReal_add]
  have hsplit :
      ∑ k₁ : α, ∑ k₂ : β, U₁ i₁ k₁ * U₂ i₂ k₂ * ((d₁ k₁ : ℂ) + (d₂ k₂ : ℂ)) *
          star (U₁ j₁ k₁ * U₂ j₂ k₂) =
        (∑ k₁ : α, U₁ i₁ k₁ * (d₁ k₁ : ℂ) * star (U₁ j₁ k₁)) *
          (∑ k₂ : β, U₂ i₂ k₂ * star (U₂ j₂ k₂)) +
        (∑ k₁ : α, U₁ i₁ k₁ * star (U₁ j₁ k₁)) *
          (∑ k₂ : β, U₂ i₂ k₂ * (d₂ k₂ : ℂ) * star (U₂ j₂ k₂)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [star_mul]; ring
  rw [hsplit]
  have hK₁_ij : ∑ k₁ : α, U₁ i₁ k₁ * (d₁ k₁ : ℂ) * star (U₁ j₁ k₁) = K₁ i₁ j₁ := by
    rw [← conj_diagonal_apply U₁ (fun k₁ => (d₁ k₁ : ℂ)) i₁ j₁]
    simp only [U₁, d₁]
    rw [← isHermitian_eq_conj_diagonal hK₁]
  have hK₂_ij : ∑ k₂ : β, U₂ i₂ k₂ * (d₂ k₂ : ℂ) * star (U₂ j₂ k₂) = K₂ i₂ j₂ := by
    rw [← conj_diagonal_apply U₂ (fun k₂ => (d₂ k₂ : ℂ)) i₂ j₂]
    simp only [U₂, d₂]
    rw [← isHermitian_eq_conj_diagonal hK₂]
  have h1 := congr_fun (congr_fun (unitary_mul_conjTranspose hU₁) i₁) j₁
  have h2 := congr_fun (congr_fun (unitary_mul_conjTranspose hU₂) i₂) j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2
  rw [hK₁_ij, hK₂_ij, h1, h2]
  rfl

private lemma isHermitian_kronSum {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {K₁ : Matrix α α ℂ} {K₂ : Matrix β β ℂ} (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    (kronSum K₁ K₂).IsHermitian := by
  rw [kronSum_eq_conj_diagonal hK₁ hK₂]
  exact isHermitian_conj_diagonal _ (fun p : α × β => hK₁.eigenvalues p.1 + hK₂.eigenvalues p.2)

private lemma logTr_kronSum {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq α] [DecidableEq β]
    {K₁ : Matrix α α ℂ} {K₂ : Matrix β β ℂ} (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    logTr (kronSum K₁ K₂) = logTr K₁ + logTr K₂ := by
  set U := kronProd (hK₁.eigenvectorUnitary : Matrix α α ℂ) (hK₂.eigenvectorUnitary : Matrix β β ℂ)
  have hU : U ∈ Matrix.unitaryGroup (α × β) ℂ :=
    kronProd_unitary hK₁.eigenvectorUnitary.prop hK₂.eigenvectorUnitary.prop
  set d : α × β → ℝ := fun p => hK₁.eigenvalues p.1 + hK₂.eigenvalues p.2
  have hK_eq : kronSum K₁ K₂ = U * Matrix.diagonal (fun p => (d p : ℂ)) * Uᴴ :=
    kronSum_eq_conj_diagonal hK₁ hK₂
  have hexpK : (NormedSpace.exp (kronSum K₁ K₂)).trace.re =
      (NormedSpace.exp K₁).trace.re * (NormedSpace.exp K₂).trace.re := by
    rw [hK_eq, exp_conj_diagonal hU d, trace_conj_unitary hU, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re, Fintype.sum_prod_type, d, Real.exp_add]
    rw [← Finset.sum_mul_sum, trace_exp_isHermitian_re hK₁, trace_exp_isHermitian_re hK₂]
  rw [logTr_eq, logTr_eq, logTr_eq, hexpK,
    Real.log_mul (trace_exp_isHermitian_pos hK₁).ne' (trace_exp_isHermitian_pos hK₂).ne']

private lemma trace_mul_kronSum {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (K₁ : Matrix α α ℂ) (K₂ : Matrix β β ℂ) :
    (ρ * kronSum K₁ K₂).trace = (fstMarginal ρ * K₁).trace + (sndMarginal ρ * K₂).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kronSum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [fstMarginal, Finset.sum_mul]
    calc ∑ i₁ : α, ∑ i₂ : β, ∑ j₁ : α, ∑ j₂ : β,
            ρ (i₁, i₂) (j₁, j₂) * (K₁ j₁ i₁ * if j₂ = i₂ then 1 else 0)
        = ∑ i₁ : α, ∑ i₂ : β, ∑ j₁ : α, ρ (i₁, i₂) (j₁, i₂) * K₁ j₁ i₁ := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
              Finset.sum_congr rfl fun j₁ _ => ?_
            simp
      _ = ∑ i₁ : α, ∑ j₁ : α, ∑ i₂ : β, ρ (i₁, i₂) (j₁, i₂) * K₁ j₁ i₁ := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
  · simp only [sndMarginal, Finset.sum_mul]
    calc ∑ i₁ : α, ∑ i₂ : β, ∑ j₁ : α, ∑ j₂ : β,
            ρ (i₁, i₂) (j₁, j₂) * ((if j₁ = i₁ then 1 else 0) * K₂ j₂ i₂)
        = ∑ i₁ : α, ∑ i₂ : β, ∑ j₂ : β, ρ (i₁, i₂) (i₁, j₂) * K₂ j₂ i₂ := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            simp
      _ = ∑ i₂ : β, ∑ j₂ : β, ∑ i₁ : α, ρ (i₁, i₂) (i₁, j₂) * K₂ j₂ i₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm

/-- **Subadditivity.** -/
theorem entropy_subadditive [Nonempty m] [Nonempty n] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : IsDensity ρ) : entropy ρ ≤ entropy (fstMarginal ρ) + entropy (sndMarginal ρ) := by
  have hstep : ∀ (K₁ : {K : Matrix m m ℂ // K.IsHermitian})
      (K₂ : {K : Matrix n n ℂ // K.IsHermitian}),
      entropy ρ ≤ (logTr K₁.val - (fstMarginal ρ * K₁.val).trace.re) +
        (logTr K₂.val - (sndMarginal ρ * K₂.val).trace.re) := by
    rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
    have hgibbs := entropy_add_le hρ (isHermitian_kronSum hK₁ hK₂)
    have htr : (ρ * kronSum K₁ K₂).trace.re =
        (fstMarginal ρ * K₁).trace.re + (sndMarginal ρ * K₂).trace.re := by
      rw [trace_mul_kronSum, Complex.add_re]
    rw [logTr_kronSum hK₁ hK₂, htr] at hgibbs
    linarith
  haveI := nonempty_hermitian (α := m)
  haveI := nonempty_hermitian (α := n)
  have h1 : ∀ K₁ : {K : Matrix m m ℂ // K.IsHermitian},
      entropy ρ - (logTr K₁.val - (fstMarginal ρ * K₁.val).trace.re) ≤
        entropy (sndMarginal ρ) := by
    intro K₁
    apply le_ciInf
    intro K₂
    linarith [hstep K₁ K₂]
  have h2 : entropy ρ - entropy (sndMarginal ρ) ≤ entropy (fstMarginal ρ) := by
    apply le_ciInf
    intro K₁
    linarith [h1 K₁]
  linarith

/-! ### Reindexing helpers and `entropy_reindex` -/

private lemma reindex_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]

private lemma reindex_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k => A (e.symm i) k * B k (e.symm j)

private lemma reindex_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma reindex_diagonal {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (v : α → ℂ) :
    Matrix.reindex e e (Matrix.diagonal v) = Matrix.diagonal (v ∘ e.symm) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]

private lemma reindex_trace {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k => A k k

private lemma reindex_unitary {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup β ℂ := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, reindex_conjTranspose, reindex_mul,
      conjTranspose_mul_unitary hU, reindex_one]
  · rw [Matrix.star_eq_conjTranspose, reindex_conjTranspose, reindex_mul,
      unitary_mul_conjTranspose hU, reindex_one]

private lemma isHermitian_reindex {α β : Type} (e : α ≃ β)
    {K : Matrix α α ℂ} (hK : K.IsHermitian) :
    (Matrix.reindex e e K).IsHermitian := by
  rw [Matrix.IsHermitian, reindex_conjTranspose, hK]

private lemma reindex_logTr_sub_trace {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ρ : Matrix α α ℂ) {K : Matrix α α ℂ} (hK : K.IsHermitian) :
    logTr (Matrix.reindex e e K) - (Matrix.reindex e e ρ * Matrix.reindex e e K).trace.re =
      logTr K - (ρ * K).trace.re := by
  have hexp : NormedSpace.exp (Matrix.reindex e e K) =
      Matrix.reindex e e (NormedSpace.exp K) := by
    set U : Matrix α α ℂ := (hK.eigenvectorUnitary : Matrix α α ℂ)
    have hU := hK.eigenvectorUnitary.prop
    set d : α → ℝ := hK.eigenvalues
    set d' : β → ℝ := d ∘ e.symm
    have hKe : Matrix.reindex e e K = Matrix.reindex e e U *
        Matrix.diagonal (fun j => (d' j : ℂ)) * (Matrix.reindex e e U)ᴴ := by
      conv_lhs => rw [isHermitian_eq_conj_diagonal hK]
      rw [← reindex_mul, ← reindex_mul, reindex_conjTranspose, reindex_diagonal]
      rfl
    rw [hKe, exp_conj_diagonal (reindex_unitary e hU) d', exp_isHermitian hK,
      ← reindex_mul, ← reindex_mul, reindex_conjTranspose, reindex_diagonal]
    rfl
  have hlog : logTr (Matrix.reindex e e K) = logTr K := by
    rw [logTr_eq, logTr_eq, hexp, reindex_trace]
  have htr : (Matrix.reindex e e ρ * Matrix.reindex e e K).trace.re = (ρ * K).trace.re := by
    rw [reindex_mul, reindex_trace]
  rw [hlog, htr]

theorem entropy_reindex (e : m ≃ n) (ρ : Matrix m m ℂ) :
    entropy (Matrix.reindex e e ρ) = entropy ρ := by
  unfold entropy
  change sInf (Set.range _) = sInf (Set.range _)
  congr 1
  ext x
  constructor
  · rintro ⟨⟨K, hK⟩, rfl⟩
    refine ⟨⟨Matrix.reindex e.symm e.symm K, isHermitian_reindex e.symm hK⟩, ?_⟩
    have hK' : Matrix.reindex e e (Matrix.reindex e.symm e.symm K) = K := by
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have h := reindex_logTr_sub_trace e ρ (isHermitian_reindex e.symm hK)
    rw [hK'] at h
    exact h.symm
  · rintro ⟨⟨K, hK⟩, rfl⟩
    refine ⟨⟨Matrix.reindex e e K, isHermitian_reindex e hK⟩, ?_⟩
    exact reindex_logTr_sub_trace e ρ hK

/-- The entropy is upper semicontinuous. -/
theorem entropy_limit [Nonempty n] {ρ : ℕ → Matrix n n ℂ} {ρ₀ : Matrix n n ℂ}
    (hρ : ∀ k, IsDensity (ρ k)) (h : ∀ i j, Tendsto (fun k => ρ k i j) atTop (𝓝 (ρ₀ i j)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, entropy (ρ k) ≤ entropy ρ₀ + ε := by
  haveI := nonempty_hermitian (α := n)
  have ⟨⟨K, hK⟩, hKlt⟩ : ∃ K : {K : Matrix n n ℂ // K.IsHermitian},
      logTr K.val - (ρ₀ * K.val).trace.re < entropy ρ₀ + ε / 2 := by
    by_contra hnot
    push_neg at hnot
    have hle : entropy ρ₀ + ε / 2 ≤ entropy ρ₀ := le_ciInf hnot
    linarith
  have htr_tend : Tendsto (fun k => (ρ k * K).trace) atTop (𝓝 (ρ₀ * K).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact tendsto_finset_sum Finset.univ fun i _ =>
      tendsto_finset_sum Finset.univ fun j _ => (h i j).mul_const (K j i)
  have hval_tend : Tendsto (fun k => logTr K - (ρ k * K).trace.re)
      atTop (𝓝 (logTr K - (ρ₀ * K).trace.re)) :=
    tendsto_const_nhds.sub (Complex.continuous_re.continuousAt.tendsto.comp htr_tend)
  have hev : ∀ᶠ k in atTop, logTr K - (ρ k * K).trace.re < entropy ρ₀ + ε :=
    hval_tend.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hev] with k hk
  have hgibbs := entropy_add_le (hρ k) hK
  linarith

end HeisenbergDyson.Entropy
