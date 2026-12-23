-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.SpinRotation

/-!
# Bounds for the spin matrices

The three spin matrices of spin `ℓ / 2` have the norm `ℓ / 2`, also as matrices of one site of many. So a
sum over the sites with coefficients of size one is at most `ℓ / 2` times the number of sites.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Tilt

open private atSite_sub atSite_smul atSite_mul atSite_commute spinMatrix_isHermitian
  from HeisenbergDyson.SpinRotation

/-! ### Eigenvalue and quadratic-form bounds for spin operators -/

section SpinBounds

open scoped Matrix

lemma mulVec_finset_sum {ι m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (s : Finset ι) (f : ι → n → ℂ) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.mulVec_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.mulVec_add, ih]

lemma smul_mulVec_eq {m n : Type} [Fintype n] (c : ℂ) (A : Matrix m n ℂ) (v : n → ℂ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

lemma linearIndependent_of_eigenvectors {m d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → Fin d → ℂ) (μ : Fin m → ℂ)
    (hf : ∀ i, f i ≠ 0) (heig : ∀ i, A *ᵥ f i = μ i • f i) (hμ : Function.Injective μ) :
    LinearIndependent ℂ f := by
  have haux : ∀ (s : Finset (Fin m)) (g : Fin m → ℂ),
      ∑ i ∈ s, g i • f i = 0 → ∀ i ∈ s, g i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ i hi; exact absurd hi (Finset.notMem_empty i)
    | @insert a s ha ih =>
      intro g hsum
      rw [Finset.sum_insert ha] at hsum
      have hact : A *ᵥ (g a • f a + ∑ i ∈ s, g i • f i) -
          μ a • (g a • f a + ∑ i ∈ s, g i • f i) = 0 := by
        rw [hsum, Matrix.mulVec_zero, smul_zero, sub_self]
      have hred : ∑ i ∈ s, (g i * (μ i - μ a)) • f i = 0 := by
        have h1 : A *ᵥ (g a • f a + ∑ i ∈ s, g i • f i) =
            (g a * μ a) • f a + ∑ i ∈ s, (g i * μ i) • f i := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, heig a, smul_smul, mulVec_finset_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, heig i, smul_smul]
        have h2 : μ a • (g a • f a + ∑ i ∈ s, g i • f i) =
            (g a * μ a) • f a + ∑ i ∈ s, (g i * μ a) • f i := by
          rw [smul_add, smul_smul, mul_comm (μ a) (g a), Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm (μ a) (g i)]
        rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hact
        simpa [sub_smul, mul_sub] using hact
      have hs0 : ∀ i ∈ s, g i = 0 := by
        intro i hi
        have hgi := ih (fun j => g j * (μ j - μ a)) hred i hi
        rcases mul_eq_zero.mp hgi with h0 | hdiff
        · exact h0
        · exfalso
          exact ha ((hμ (sub_eq_zero.mp hdiff)) ▸ hi)
      have ha0 : g a = 0 := by
        have hsum_s : ∑ i ∈ s, g i • f i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hs0 i hi, zero_smul]
        rw [hsum_s, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hf a)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ha0
      · exact hs0 i hi'
  exact Fintype.linearIndependent_iff.mpr fun g hg i => haux Finset.univ g hg i (Finset.mem_univ i)

lemma su2_eigenvalue_le {ℓ : ℕ}
    {S0 S1 S2 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ}
    (h01 : S0 * S1 - S1 * S0 = Complex.I • S2)
    (h12 : S1 * S2 - S2 * S1 = Complex.I • S0)
    (h20 : S2 * S0 - S0 * S2 = Complex.I • S1)
    {lam : ℝ} {v : Fin (ℓ + 1) → ℂ} (hv : v ≠ 0) (heig : S2 *ᵥ v = (lam : ℂ) • v) :
    lam ≤ (ℓ : ℝ) / 2 := by
  let Sp : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ := S0 + Complex.I • S1
  let Sm : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ := S0 - Complex.I • S1
  have h21 : S2 * S1 - S1 * S2 = -(Complex.I • S0) := by
    rw [← neg_sub, h12]
  have hS2Sp : S2 * Sp = Sp * S2 + Sp := by
    have hdiff : S2 * Sp - Sp * S2 = Sp := by
      calc S2 * Sp - Sp * S2
          = (S2 * S0 - S0 * S2) + Complex.I • (S2 * S1 - S1 * S2) := by
              simp only [Sp, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
              abel
        _ = Complex.I • S1 + Complex.I • (-(Complex.I • S0)) := by rw [h20, h21]
        _ = S0 + Complex.I • S1 := by
              rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
              abel
    calc S2 * Sp = Sp * S2 + (S2 * Sp - Sp * S2) := by abel
      _ = Sp * S2 + Sp := by rw [hdiff]
  have hS2Sm : S2 * Sm = Sm * S2 - Sm := by
    have hdiff : S2 * Sm - Sm * S2 = -Sm := by
      calc S2 * Sm - Sm * S2
          = (S2 * S0 - S0 * S2) - Complex.I • (S2 * S1 - S1 * S2) := by
              simp only [Sm, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
              abel
        _ = Complex.I • S1 - Complex.I • (-(Complex.I • S0)) := by rw [h20, h21]
        _ = -(S0 - Complex.I • S1) := by
              rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
              abel
    calc S2 * Sm = Sm * S2 + (S2 * Sm - Sm * S2) := by abel
      _ = Sm * S2 + (-Sm) := by rw [hdiff]
      _ = Sm * S2 - Sm := by abel
  have hSpSm : Sp * Sm = Sm * Sp + (2 : ℂ) • S2 := by
    have hdiff : Sp * Sm - Sm * Sp = (2 : ℂ) • S2 := by
      calc Sp * Sm - Sm * Sp
          = (-(2 * Complex.I)) • (S0 * S1 - S1 * S0) := by
              ext i j
              simp only [Sp, Sm, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
                smul_eq_mul]
              ring
        _ = (-(2 * Complex.I)) • (Complex.I • S2) := by rw [h01]
        _ = (2 : ℂ) • S2 := by
              rw [smul_smul]
              have hI : -(2 * Complex.I) * Complex.I = (2 : ℂ) := by
                calc -(2 * Complex.I) * Complex.I = -(2 * (Complex.I * Complex.I)) := by ring
                  _ = 2 := by rw [Complex.I_mul_I]; ring
              rw [hI]
    calc Sp * Sm = Sm * Sp + (Sp * Sm - Sm * Sp) := by abel
      _ = Sm * Sp + (2 : ℂ) • S2 := by rw [hdiff]
  -- Raise v to a highest-weight vector u₀
  let w : ℕ → Fin (ℓ + 1) → ℂ := fun n => (Sp ^ n) *ᵥ v
  have hw_eig : ∀ n : ℕ, S2 *ᵥ w n = ((lam + (n : ℝ) : ℝ) : ℂ) • w n := by
    intro n
    induction n with
    | zero => simpa [w] using heig
    | succ n ih =>
      have hw1 : w (n + 1) = Sp *ᵥ w n := by simp [w, pow_succ', Matrix.mulVec_mulVec]
      rw [hw1, Matrix.mulVec_mulVec, hS2Sp, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul]
      push_cast
      simp only [add_smul, one_smul]
      abel
  have hw_ex : ∃ n : ℕ, w n = 0 := by
    by_contra hne
    push_neg at hne
    have hli : LinearIndependent ℂ (fun i : Fin (ℓ + 2) => w i) := by
      refine linearIndependent_of_eigenvectors S2 _
        (fun i : Fin (ℓ + 2) => ((lam + ((i : ℕ) : ℝ) : ℝ) : ℂ))
        (fun i => hne i) (fun i => hw_eig i) ?_
      intro i j hij
      have hreal : lam + ((i : ℕ) : ℝ) = lam + ((j : ℕ) : ℝ) := Complex.ofReal_injective hij
      have hnat : (i : ℕ) = (j : ℕ) := by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ))
      exact Fin.ext hnat
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  let m := Nat.find hw_ex
  have hm_zero : w m = 0 := Nat.find_spec hw_ex
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hm_zero
    exact hv (by simpa [w] using hm_zero)
  let m₀ := m - 1
  have hu0_ne : w m₀ ≠ 0 := Nat.find_min hw_ex (by omega)
  have hu0_top : Sp *ᵥ w m₀ = 0 := by
    have h1 : m₀ + 1 = m := by omega
    have : w (m₀ + 1) = Sp *ᵥ w m₀ := by simp [w, pow_succ', Matrix.mulVec_mulVec]
    rw [← this, h1, hm_zero]
  let u₀ := w m₀
  let μ : ℝ := lam + (m₀ : ℝ)
  have hu0_eig : S2 *ᵥ u₀ = (μ : ℂ) • u₀ := hw_eig m₀
  -- Lower from u₀
  let u : ℕ → Fin (ℓ + 1) → ℂ := fun n => (Sm ^ n) *ᵥ u₀
  have hu_eig : ∀ n : ℕ, S2 *ᵥ u n = ((μ - (n : ℝ) : ℝ) : ℂ) • u n := by
    intro n
    induction n with
    | zero => simpa [u] using hu0_eig
    | succ n ih =>
      have hu1 : u (n + 1) = Sm *ᵥ u n := by simp [u, pow_succ', Matrix.mulVec_mulVec]
      rw [hu1, Matrix.mulVec_mulVec, hS2Sm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul]
      push_cast
      rw [sub_add_eq_sub_sub]
      simp only [sub_smul, one_smul]
  have hu_raise : ∀ n : ℕ,
      Sp *ᵥ u (n + 1) = ((((n : ℝ) + 1) * (2 * μ - (n : ℝ)) : ℝ) : ℂ) • u n := by
    intro n
    induction n with
    | zero =>
      have hu1 : u 1 = Sm *ᵥ u₀ := by simp [u]
      have hu0 : u 0 = u₀ := by simp [u]
      rw [hu1, hu0, Matrix.mulVec_mulVec, hSpSm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        hu0_top, Matrix.mulVec_zero, zero_add, smul_mulVec_eq, hu0_eig, smul_smul]
      congr 1
      push_cast
      ring
    | succ n ih =>
      have hu2 : u (n + 2) = Sm *ᵥ u (n + 1) := by simp [u, pow_succ', Matrix.mulVec_mulVec]
      have hu1 : u (n + 1) = Sm *ᵥ u n := by simp [u, pow_succ', Matrix.mulVec_mulVec]
      rw [hu2, Matrix.mulVec_mulVec, hSpSm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, ← hu1, smul_mulVec_eq, hu_eig (n + 1), smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have hu_ex : ∃ n : ℕ, n < ℓ + 2 ∧ u n = 0 := by
    by_contra hne
    push_neg at hne
    have hli : LinearIndependent ℂ (fun i : Fin (ℓ + 2) => u i) := by
      refine linearIndependent_of_eigenvectors S2 _
        (fun i : Fin (ℓ + 2) => ((μ - ((i : ℕ) : ℝ) : ℝ) : ℂ))
        (fun i => hne i i.isLt) (fun i => hu_eig i) ?_
      intro i j hij
      have hreal : μ - ((i : ℕ) : ℝ) = μ - ((j : ℕ) : ℝ) := Complex.ofReal_injective hij
      have hnat : (i : ℕ) = (j : ℕ) := by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ))
      exact Fin.ext hnat
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  have hu_ex' : ∃ n : ℕ, u n = 0 := let ⟨n, _, hn⟩ := hu_ex; ⟨n, hn⟩
  let p := Nat.find hu_ex'
  have hp_zero : u p = 0 := Nat.find_spec hu_ex'
  have hp_lt : p < ℓ + 2 := by
    rcases hu_ex with ⟨n, hnlt, hn0⟩
    exact lt_of_le_of_lt (Nat.find_min' hu_ex' hn0) hnlt
  have hp_pos : 0 < p := by
    by_contra hp0
    have h0 : p = 0 := by omega
    rw [h0] at hp_zero
    exact hu0_ne (by simpa [u] using hp_zero)
  let N := p - 1
  have hN_le : N ≤ ℓ := by omega
  have hN_ne : u N ≠ 0 := Nat.find_min hu_ex' (by omega)
  have hN_next : u (N + 1) = 0 := by
    have h1 : N + 1 = p := by omega
    rw [h1, hp_zero]
  have hzero : ((((N : ℝ) + 1) * (2 * μ - (N : ℝ)) : ℝ) : ℂ) • u N = 0 := by
    rw [← hu_raise N, hN_next, Matrix.mulVec_zero]
  have hcoeff : ((N : ℝ) + 1) * (2 * μ - (N : ℝ)) = 0 := by
    have hc := (smul_eq_zero.mp hzero).resolve_right hN_ne
    exact Complex.ofReal_eq_zero.mp hc
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2μ : 2 * μ = (N : ℝ) := by
    have := (mul_eq_zero.mp hcoeff).resolve_left (ne_of_gt hN1_pos)
    linarith
  have hN_le_r : (N : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hN_le
  have hm₀_nonneg : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  linarith

lemma su2_eigenvalue_abs_le {ℓ : ℕ}
    {S0 S1 S2 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ}
    (h01 : S0 * S1 - S1 * S0 = Complex.I • S2)
    (h12 : S1 * S2 - S2 * S1 = Complex.I • S0)
    (h20 : S2 * S0 - S0 * S2 = Complex.I • S1)
    {lam : ℝ} {v : Fin (ℓ + 1) → ℂ} (hv : v ≠ 0) (heig : S2 *ᵥ v = (lam : ℂ) • v) :
    |lam| ≤ (ℓ : ℝ) / 2 := by
  rw [abs_le]
  refine ⟨?_, su2_eigenvalue_le h01 h12 h20 hv heig⟩
  have hneg : -lam ≤ (ℓ : ℝ) / 2 := by
    refine su2_eigenvalue_le (S0 := S0) (S1 := -S1) (S2 := -S2) ?_ ?_ ?_ hv ?_
    · calc S0 * (-S1) - (-S1) * S0 = -(S0 * S1 - S1 * S0) := by simp [mul_neg, neg_mul]; abel
        _ = -(Complex.I • S2) := by rw [h01]
        _ = Complex.I • (-S2) := by rw [smul_neg]
    · rw [neg_mul_neg, neg_mul_neg, h12]
    · calc (-S2) * S0 - S0 * (-S2) = -(S2 * S0 - S0 * S2) := by simp [mul_neg, neg_mul]; abel
        _ = -(Complex.I • S1) := by rw [h20]
        _ = Complex.I • (-S1) := by rw [smul_neg]
    · rw [Matrix.neg_mulVec, heig, Complex.ofReal_neg, neg_smul]
  linarith

lemma spinMatrix_commutators (ℓ : ℕ) :
    spinMatrix ℓ 0 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 0 =
        Complex.I • spinMatrix ℓ 2 ∧
      spinMatrix ℓ 1 * spinMatrix ℓ 2 - spinMatrix ℓ 2 * spinMatrix ℓ 1 =
        Complex.I • spinMatrix ℓ 0 ∧
      spinMatrix ℓ 2 * spinMatrix ℓ 0 - spinMatrix ℓ 0 * spinMatrix ℓ 2 =
        Complex.I • spinMatrix ℓ 1 := by
  obtain ⟨h01, h12, h20⟩ := totalSpin_commutators (X := Unit) (ℓ := ℓ)
  have htot : ∀ a : Fin 3, totalSpin (X := Unit) ℓ a = atSite () (spinMatrix ℓ a) := fun a => by
    simp [totalSpin]
  rw [htot 0, htot 1, htot 2] at h01 h12 h20
  rw [atSite_mul, atSite_mul, ← atSite_sub, ← atSite_smul] at h01 h12 h20
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simpa [atSite] using congr_fun (congr_fun h01 (fun _ => i)) (fun _ => j)
  · ext i j; simpa [atSite] using congr_fun (congr_fun h12 (fun _ => i)) (fun _ => j)
  · ext i j; simpa [atSite] using congr_fun (congr_fun h20 (fun _ => i)) (fun _ => j)

lemma hermitian_spectral {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix I I ℂ) (d : I → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix I I ℂ), hA.eigenvalues, ?_, ?_, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  · exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  · have h := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using h

lemma dotProduct_conjTranspose_mulVec {m n : Type} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (x : n → ℂ) (y : m → ℂ) :
    star x ⬝ᵥ (Bᴴ *ᵥ y) = star (B *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext j; ring

lemma star_mul_self_re_nonneg (z : ℂ) :
    0 ≤ (star z * z).re ∧ (star z * z).im = 0 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  exact ⟨by nlinarith [sq_nonneg z.re, sq_nonneg z.im], by ring⟩

lemma spinMatrix_quad_bound (ℓ : ℕ) (a : Fin 3) (w : Fin (ℓ + 1) → ℂ) :
    |(star w ⬝ᵥ (spinMatrix ℓ a *ᵥ w)).re| ≤ ((ℓ : ℝ) / 2) * (star w ⬝ᵥ w).re := by
  obtain ⟨U, d, hUU, hU'U, hspec⟩ := hermitian_spectral (spinMatrix_isHermitian (ℓ := ℓ) a)
  obtain ⟨h01, h12, h20⟩ := spinMatrix_commutators ℓ
  have hd : ∀ i : Fin (ℓ + 1), |d i| ≤ (ℓ : ℝ) / 2 := by
    intro i
    let e : Fin (ℓ + 1) → ℂ := Pi.single i 1
    let v : Fin (ℓ + 1) → ℂ := U *ᵥ e
    have hv : v ≠ 0 := by
      intro h0
      have h1 : e = 0 := by
        calc e = (Uᴴ * U) *ᵥ e := by rw [hU'U, Matrix.one_mulVec]
          _ = Uᴴ *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have := congr_fun h1 i
      simp [e] at this
    have heig : spinMatrix ℓ a *ᵥ v = (d i : ℂ) • v := by
      calc spinMatrix ℓ a *ᵥ v
          = (U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ * U) *ᵥ e := by
              rw [hspec, Matrix.mulVec_mulVec]
        _ = (U * Matrix.diagonal (fun j => (d j : ℂ)) * (Uᴴ * U)) *ᵥ e := by
              rw [Matrix.mul_assoc]
        _ = (U * Matrix.diagonal (fun j => (d j : ℂ))) *ᵥ e := by
              rw [hU'U, mul_one]
        _ = U *ᵥ (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ e) := by
              rw [Matrix.mulVec_mulVec]
        _ = U *ᵥ ((d i : ℂ) • e) := by
              congr 1; ext j; by_cases hj : j = i <;> simp [e, Matrix.mulVec_diagonal, Pi.single_apply, hj]
        _ = (d i : ℂ) • v := by rw [Matrix.mulVec_smul]
    fin_cases a
    · exact su2_eigenvalue_abs_le h12 h20 h01 hv heig
    · exact su2_eigenvalue_abs_le h20 h01 h12 hv heig
    · exact su2_eigenvalue_abs_le h01 h12 h20 hv heig
  let z : Fin (ℓ + 1) → ℂ := Uᴴ *ᵥ w
  have hnorm : star w ⬝ᵥ w = star z ⬝ᵥ z := by
    calc star w ⬝ᵥ w = star w ⬝ᵥ ((U * Uᴴ) *ᵥ w) := by rw [hUU, Matrix.one_mulVec]
      _ = star w ⬝ᵥ (U *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = star (Uᴴ *ᵥ w) ⬝ᵥ z := by
            have := dotProduct_conjTranspose_mulVec Uᴴ w z
            simpa [Matrix.conjTranspose_conjTranspose] using this
  have hquad : star w ⬝ᵥ (spinMatrix ℓ a *ᵥ w) =
      ∑ i : Fin (ℓ + 1), (d i : ℂ) * (star (z i) * z i) := by
    calc star w ⬝ᵥ (spinMatrix ℓ a *ᵥ w)
        = star w ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ z)) := by
            rw [hspec]; simp [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star z ⬝ᵥ (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ z) := by
            have := dotProduct_conjTranspose_mulVec Uᴴ w (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ z)
            simpa [z, Matrix.conjTranspose_conjTranspose] using this
      _ = ∑ i : Fin (ℓ + 1), (d i : ℂ) * (star (z i) * z i) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ => by ring
  have hre_quad : (star w ⬝ᵥ (spinMatrix ℓ a *ᵥ w)).re =
      ∑ i : Fin (ℓ + 1), d i * (star (z i) * z i).re := by
    rw [hquad, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hre_norm : (star w ⬝ᵥ w).re = ∑ i : Fin (ℓ + 1), (star (z i) * z i).re := by
    rw [hnorm, dotProduct, Complex.re_sum]
    rfl
  rw [hre_quad, hre_norm, Finset.mul_sum]
  calc |∑ i, d i * (star (z i) * z i).re|
      ≤ ∑ i, |d i * (star (z i) * z i).re| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |d i| * (star (z i) * z i).re := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (star_mul_self_re_nonneg (z i)).1]
    _ ≤ ∑ i, ((ℓ : ℝ) / 2) * (star (z i) * z i).re := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hd i) (star_mul_self_re_nonneg (z i)).1

lemma atSite_quad_bound {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (x : X) (a : Fin 3) (w : (X → Fin (ℓ + 1)) → ℂ) :
    |(star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w)).re| ≤
      ((ℓ : ℝ) / 2) * (star w ⬝ᵥ w).re := by
  let e : (X → Fin (ℓ + 1)) ≃ Fin (ℓ + 1) × ({y : X // y ≠ x} → Fin (ℓ + 1)) :=
    { toFun := fun σ => (σ x, fun y => σ y.1)
      invFun := fun p y => if h : y = x then p.1 else p.2 ⟨y, h⟩
      left_inv := fun σ => by ext y; by_cases h : y = x <;> simp [h]
      right_inv := fun ⟨i, η⟩ => by
        ext
        · simp
        · rename_i y; simp [y.2] }
  let v : ({y : X // y ≠ x} → Fin (ℓ + 1)) → Fin (ℓ + 1) → ℂ := fun η i => w (e.symm (i, η))
  have hnorm : star w ⬝ᵥ w = ∑ η, star (v η) ⬝ᵥ v η := by
    simp only [dotProduct, Pi.star_apply]
    rw [← Fintype.sum_equiv e.symm (fun p => star (w (e.symm p)) * w (e.symm p))
      (fun σ => star (w σ) * w σ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hquad : star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w) =
      ∑ η, star (v η) ⬝ᵥ (spinMatrix ℓ a *ᵥ v η) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Fintype.sum_equiv e.symm
      (fun p => star (w (e.symm p)) * ∑ τ, atSite x (spinMatrix ℓ a) (e.symm p) τ * w τ)
      (fun σ => star (w σ) * ∑ τ, atSite x (spinMatrix ℓ a) σ τ * w τ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Fintype.sum_equiv e.symm
      (fun q => atSite x (spinMatrix ℓ a) (e.symm (i, η)) (e.symm q) * w (e.symm q))
      (fun τ => atSite x (spinMatrix ℓ a) (e.symm (i, η)) τ * w τ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single η]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hcond : ∀ y, y ≠ x → e.symm (i, η) y = e.symm (j, η) y := fun y hy => by simp [e, hy]
      rw [atSite, if_pos hcond]
      simp [e, v]
    · intro η' _ hη'
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (∀ y, y ≠ x → e.symm (i, η) y = e.symm (j, η') y) := by
        intro hall
        apply hη'
        funext y
        have hy := hall y.1 y.2
        simpa [e, y.2] using hy.symm
      rw [atSite, if_neg hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ η) h
  rw [hquad, hnorm, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  calc |∑ η, (star (v η) ⬝ᵥ (spinMatrix ℓ a *ᵥ v η)).re|
      ≤ ∑ η, |(star (v η) ⬝ᵥ (spinMatrix ℓ a *ᵥ v η)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ η, ((ℓ : ℝ) / 2) * (star (v η) ⬝ᵥ v η).re :=
          Finset.sum_le_sum fun η _ => spinMatrix_quad_bound ℓ a (v η)

lemma weighted_sum_quad_bound {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (a : Fin 3) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (w : (X → Fin (ℓ + 1)) → ℂ) :
    |(star w ⬝ᵥ ((∑ x : X, (f x : ℂ) • atSite x (spinMatrix ℓ a)) *ᵥ w)).re| ≤
      ((ℓ : ℝ) / 2) * (Fintype.card X : ℝ) * (star w ⬝ᵥ w).re := by
  have hre : (star w ⬝ᵥ ((∑ x : X, (f x : ℂ) • atSite x (spinMatrix ℓ a)) *ᵥ w)).re =
      ∑ x : X, f x * (star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w)).re := by
    have hsum : (∑ x : X, (f x : ℂ) • atSite x (spinMatrix ℓ a)) *ᵥ w =
        ∑ x : X, (f x : ℂ) • (atSite x (spinMatrix ℓ a) *ᵥ w) := by
      ext σ
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hsum]
    have hdot : star w ⬝ᵥ (∑ x : X, (f x : ℂ) • (atSite x (spinMatrix ℓ a) *ᵥ w)) =
        ∑ x : X, (f x : ℂ) * (star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w)) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hre]
  have hnorm_nonneg : 0 ≤ (star w ⬝ᵥ w).re := by
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_nonneg fun σ _ => (star_mul_self_re_nonneg (w σ)).1
  calc |∑ x : X, f x * (star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w)).re|
      ≤ ∑ x : X, |f x * (star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w)).re| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, |f x| * |(star w ⬝ᵥ (atSite x (spinMatrix ℓ a) *ᵥ w)).re| := by
          refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x : X, 1 * (((ℓ : ℝ) / 2) * (star w ⬝ᵥ w).re) := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul (hf x) (atSite_quad_bound x a w) (abs_nonneg _) (by positivity)
    _ = ((ℓ : ℝ) / 2) * (Fintype.card X : ℝ) * (star w ⬝ᵥ w).re := by
          simp; ring

lemma eigenvalue_abs_le_of_quad_bound {I : Type} [Fintype I] [DecidableEq I]
    {A U : Matrix I I ℂ} {d : I → ℝ} {B : ℝ}
    (hU'U : Uᴴ * U = 1) (hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
    (hquad : ∀ w : I → ℂ, |(star w ⬝ᵥ (A *ᵥ w)).re| ≤ B * (star w ⬝ᵥ w).re) :
    ∀ i : I, |d i| ≤ B := by
  intro i
  let e : I → ℂ := Pi.single i 1
  let v : I → ℂ := U *ᵥ e
  have hnorm : star v ⬝ᵥ v = 1 := by
    calc star v ⬝ᵥ v = star e ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ e)) :=
          (dotProduct_conjTranspose_mulVec U e v).symm
      _ = star e ⬝ᵥ ((Uᴴ * U) *ᵥ e) := by rw [Matrix.mulVec_mulVec]
      _ = star e ⬝ᵥ e := by rw [hU'U, Matrix.one_mulVec]
      _ = 1 := by
          rw [dotProduct, Finset.sum_eq_single i]
          · simp [e]
          · intro j _ hj; simp [e, hj]
          · intro h; exact absurd (Finset.mem_univ i) h
  have heig : A *ᵥ v = (d i : ℂ) • v := by
    calc A *ᵥ v = (U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ * U) *ᵥ e := by
            rw [hspec, Matrix.mulVec_mulVec]
      _ = (U * Matrix.diagonal (fun j => (d j : ℂ)) * (Uᴴ * U)) *ᵥ e := by
            rw [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal (fun j => (d j : ℂ))) *ᵥ e := by
            rw [hU'U, mul_one]
      _ = U *ᵥ (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ e) := by
            rw [Matrix.mulVec_mulVec]
      _ = U *ᵥ ((d i : ℂ) • e) := by
            congr 1; ext j; by_cases hj : j = i <;> simp [e, Matrix.mulVec_diagonal, Pi.single_apply, hj]
      _ = (d i : ℂ) • v := by rw [Matrix.mulVec_smul]
  have hq := hquad v
  have hdot : star v ⬝ᵥ (A *ᵥ v) = (d i : ℂ) := by
    rw [heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  simpa [hdot, hnorm] using hq

end SpinBounds

/-! ### Instance bridges between classical and decidable site types -/

section InstanceBridge

open scoped Matrix

def fintypeObsClassical (X : Type) [Fintype X] (ℓ : ℕ) : Fintype (X → Fin (ℓ + 1)) :=
  inferInstance

def decEqObsClassical (X : Type) [Fintype X] (ℓ : ℕ) : DecidableEq (X → Fin (ℓ + 1)) :=
  inferInstance

lemma gibbs_bridge {I : Type} (f₁ f₂ : Fintype I) (d₁ d₂ : DecidableEq I)
    (O M : Matrix I I ℂ) :
    (letI := f₁; letI := d₁; ((O * NormedSpace.exp M).trace / (NormedSpace.exp M).trace).re) =
    (letI := f₂; letI := d₂; ((O * NormedSpace.exp M).trace / (NormedSpace.exp M).trace).re) := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  rfl

lemma gibbsExpectation_eq_dec {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (H : Observable X ℓ) (β h : ℝ) (O : Observable X ℓ) :
    gibbsExpectation H β h O =
      ((O * NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))).trace /
        (NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))).trace).re := by
  unfold gibbsExpectation partitionFunction
  exact gibbs_bridge (fintypeObsClassical X ℓ) inferInstance
    (decEqObsClassical X ℓ) inferInstance O (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))

lemma atSite_mul_dec {X : Type} [Fintype X] [inst : DecidableEq X] {ℓ : ℕ} (x : X)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x A * atSite x B = atSite x (A * B) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact atSite_mul x A B

lemma atSite_commute_dec {X : Type} [Fintype X] [inst : DecidableEq X] {ℓ : ℕ}
    {x y : X} (hxy : x ≠ y) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite (X := X) x A * atSite y B = atSite y B * atSite x A := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact (atSite_commute hxy A B).eq

end InstanceBridge

end HeisenbergDyson.Tilt
