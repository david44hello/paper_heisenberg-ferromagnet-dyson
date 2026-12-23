-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Tilt
import HeisenbergDyson.Equilibrium
import HeisenbergDyson.GoldenThompson

/-!
# Products over two copies

On independent copies of the torus the sum of all translates of a product of two local sums of mean zero,
one factor in one copy and one factor in another copy, changes the pressure by less than its coefficient.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet
open HeisenbergDyson.Entropy

open private HeisenbergDyson.Entropy.unitary_mul from HeisenbergDyson.VarEntropy
open private HeisenbergDyson.Entropy.isHermitian_conj_diagonal from HeisenbergDyson.VarEntropy
open private HeisenbergDyson.Entropy.isHermitian_eq_conj_diagonal from HeisenbergDyson.VarEntropy
open private HeisenbergDyson.Entropy.exp_conj_diagonal from HeisenbergDyson.VarEntropy
open private HeisenbergDyson.Entropy.exp_isHermitian from HeisenbergDyson.VarEntropy
open private HeisenbergDyson.Entropy.trace_exp_isHermitian from HeisenbergDyson.VarEntropy
open private HeisenbergDyson.Entropy.trace_exp_isHermitian_pos from HeisenbergDyson.VarEntropy

namespace HeisenbergDyson

/-- The sum of the copies of `A` on `j` copies of the sites `X`. -/
def copies {X : Type} [Fintype X] {ℓ : ℕ} (j : ℕ) (A : Observable X ℓ) : Observable (X × Fin j) ℓ :=
  ∑ a : Fin j, placed (fun x => (x, a)) A

/-- The coefficients `g` on the lattice sites `S`, moved to the torus by `y`, in the copy `a`. -/
def siteCoef {d L : ℕ} (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (y : TorusSite d L) {j : ℕ}
    (a : Fin j) : TorusSite d L × Fin j → ℂ := fun p =>
  if p.2 = a then ((∑ u ∈ S, if y + (fun i => (u i : ZMod L)) = p.1 then g u else 0 : ℝ) : ℂ) else 0

section PrivateHelpers

open scoped Matrix
open HeisenbergDyson.Torus

/-! ### Hermitian matrices, trace linearity, and convexity of `logTr` -/

private lemma isHermitian_real_smul {n : Type} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  ext p q
  have h : star (A q p) = A p q := congr_fun (congr_fun hA p) q
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul, h]
  rw [Complex.star_def, Complex.conj_ofReal, mul_comm]

private lemma isHermitian_add {n : Type} {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A + B).IsHermitian := by
  ext p q
  have h1 : star (A q p) = A p q := congr_fun (congr_fun hA p) q
  have h2 : star (B q p) = B p q := congr_fun (congr_fun hB p) q
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, star_add, h1, h2]

private lemma isHermitian_sum {ι n : Type} (s : Finset ι) (A : ι → Matrix n n ℂ)
    (hA : ∀ z ∈ s, (A z).IsHermitian) : (∑ z ∈ s, A z).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl fun z hz => congr_fun (congr_fun (hA z hz) p) q

private lemma isHermitian_mul_commute {n : Type} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    (A * B).IsHermitian := by
  change (A * B)ᴴ = A * B
  rw [Matrix.conjTranspose_mul, hB, hA, ← hcomm]

private lemma trace_sum_eq {ι n : Type} [Fintype n] (s : Finset ι) (A : ι → Matrix n n ℂ) :
    (∑ z ∈ s, A z).trace = ∑ z ∈ s, (A z).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma logTr_convex_comb {ι n : Type} [Fintype n] [Nonempty n] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hw1 : ∑ z ∈ s, w z = 1)
    (K : ι → Matrix n n ℂ) (hK : ∀ z ∈ s, (K z).IsHermitian) :
    logTr (∑ z ∈ s, (w z : ℂ) • K z) ≤ ∑ z ∈ s, w z * logTr (K z) := by
  let M : Matrix n n ℂ := ∑ z ∈ s, (w z : ℂ) • K z
  have hM : M.IsHermitian :=
    isHermitian_sum s _ fun z hz => isHermitian_real_smul (w z) (hK z hz)
  have hstep : ∀ z ∈ s, w z * logTr M + w z * (gibbs M * (K z - M)).trace.re ≤ w z * logTr (K z) := by
    intro z hz
    have hge := logTr_ge hM (hK z hz)
    have hmul := mul_le_mul_of_nonneg_left hge (hw z hz)
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul] at hsum
  have hzero : ∑ z ∈ s, w z * (gibbs M * (K z - M)).trace.re = 0 := by
    have hre : ∑ z ∈ s, w z * (gibbs M * (K z - M)).trace.re =
        (∑ z ∈ s, (w z : ℂ) * (gibbs M * (K z - M)).trace).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [Complex.mul_re]
    rw [hre]
    have hmat : ∑ z ∈ s, (w z : ℂ) * (gibbs M * (K z - M)).trace =
        (gibbs M * ∑ z ∈ s, (w z : ℂ) • (K z - M)).trace := by
      rw [Finset.mul_sum, trace_sum_eq]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [hmat]
    have hdiff : ∑ z ∈ s, (w z : ℂ) • (K z - M) = 0 := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hw1c : (∑ z ∈ s, (w z : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one]
      rw [hw1c, one_smul]
      exact sub_self M
    rw [hdiff, mul_zero, Matrix.trace_zero, Complex.zero_re]
  linarith

private lemma logTr_scale_le {n : Type} [Fintype n] [Nonempty n]
    {H O : Matrix n n ℂ} (hH : H.IsHermitian) (hO : O.IsHermitian)
    {u₀ B s : ℝ} (hu₀ : 0 < u₀) (hs : |s| ≤ u₀)
    (hbound : ∀ u : ℝ, |u| = u₀ → logTr (H + (u : ℂ) • O) ≤ logTr H + B) :
    logTr (H + (s : ℂ) • O) ≤ logTr H + (|s| / u₀) * B := by
  let t : ℝ := |s| / u₀
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg s) hu₀.le
  have ht1 : t ≤ 1 := (div_le_one hu₀).mpr hs
  let σ : ℝ := if 0 ≤ s then 1 else -1
  have hσ_abs : |σ * u₀| = u₀ := by
    by_cases h : 0 ≤ s <;> simp [σ, h, abs_of_pos hu₀]
  have hs_eq : s = t * (σ * u₀) := by
    dsimp only [t, σ]
    by_cases h : 0 ≤ s
    · simp only [h, ↓reduceIte, one_mul, abs_of_nonneg h]
      exact (div_mul_cancel₀ s hu₀.ne').symm
    · push_neg at h
      simp only [not_le.mpr h, ↓reduceIte, abs_of_neg h]
      have : (-s) / u₀ * (-1 * u₀) = s := by field_simp [hu₀.ne'] <;> ring
      exact this.symm
  let w : Bool → ℝ := fun b => if b then t else 1 - t
  let K : Bool → Matrix n n ℂ := fun b => if b then H + ((σ * u₀ : ℝ) : ℂ) • O else H
  have hw : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ w b := by
    intro b _; cases b <;> simp [w] <;> linarith
  have hw1 : ∑ b : Bool, w b = 1 := by
    simp [w]
  have hK : ∀ b ∈ (Finset.univ : Finset Bool), (K b).IsHermitian := by
    intro b _
    cases b
    · simpa [K] using hH
    · simpa [K] using isHermitian_add hH (isHermitian_real_smul (σ * u₀) hO)
  have hcomb : ∑ b : Bool, (w b : ℂ) • K b = H + (s : ℂ) • O := by
    simp only [Fintype.sum_bool, w, K, ↓reduceIte, Bool.false_eq_true]
    rw [smul_add, smul_smul, add_right_comm, ← add_smul]
    have h1 : (t : ℂ) + ((1 - t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add]
      norm_num
    have h2 : (t : ℂ) * ((σ * u₀ : ℝ) : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_mul, ← hs_eq]
    rw [h1, one_smul, h2]
  have hconv := logTr_convex_comb Finset.univ w hw hw1 K hK
  rw [hcomb, Fintype.sum_bool] at hconv
  simp only [w, K, ↓reduceIte, Bool.false_eq_true] at hconv
  have hb := hbound (σ * u₀) hσ_abs
  have hmul : t * logTr (H + ((σ * u₀ : ℝ) : ℂ) • O) ≤ t * (logTr H + B) :=
    mul_le_mul_of_nonneg_left hb ht0
  linarith

private lemma logTr_add_le_golden_thompson {n : Type} [Fintype n] [Nonempty n] [inst : DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {C : ℝ}
    (hApos : 0 < (NormedSpace.exp A).trace.re)
    (hABpos : 0 < (NormedSpace.exp (A + B)).trace.re)
    (hbound : (NormedSpace.exp A * NormedSpace.exp B).trace.re ≤
      Real.exp C * (NormedSpace.exp A).trace.re) :
    logTr (A + B) ≤ logTr A + C := by
  have heq : inst = Classical.decEq n := Subsingleton.elim _ _
  cases heq
  have hgt := golden_thompson hA hB
  have hle : (NormedSpace.exp (A + B)).trace.re ≤ Real.exp C * (NormedSpace.exp A).trace.re :=
    hgt.trans hbound
  have hlog := Real.log_le_log hABpos hle
  rw [Real.log_mul (Real.exp_pos C).ne' hApos.ne', Real.log_exp] at hlog
  dsimp only [logTr]
  linarith

/-! ### Complex real-part arithmetic helpers -/

private lemma complex_prod_of_im_zero {ι : Type} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, (f x).im = 0) :
    (∏ x ∈ s, f x).re = ∏ x ∈ s, (f x).re ∧ (∏ x ∈ s, f x).im = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : (f a).im = 0 := hf a (Finset.mem_cons_self a s)
    have ih' := ih fun x hx => hf x (Finset.mem_cons_of_mem hx)
    exact ⟨by simp [Complex.mul_re, ha0, ih'.1, ih'.2],
           by simp [Complex.mul_im, ha0, ih'.2]⟩

private lemma complex_div_re_of_im_zero {z w : ℂ} (hw : w.im = 0) (hw_ne : w.re ≠ 0) :
    (z / w).re * w.re = z.re := by
  have hw_ne' : w ≠ 0 := fun h => hw_ne (by rw [h]; rfl)
  have hmul : (z / w) * w = z := div_mul_cancel₀ z hw_ne'
  have hre := congr_arg Complex.re hmul
  rw [Complex.mul_re, hw, mul_zero, sub_zero] at hre
  exact hre

private lemma trace_mul_exp_eq_gibbsExpectation {X : Type} [Fintype X] [instX : DecidableEq X] {ℓ : ℕ}
    (H O : Observable X ℓ) (β : ℝ)
    (him : (NormedSpace.exp (-(β : ℂ) • H)).trace.im = 0)
    (hre : (NormedSpace.exp (-(β : ℂ) • H)).trace.re ≠ 0) :
    (NormedSpace.exp (-(β : ℂ) • H) * O).trace.re =
      gibbsExpectation H β 0 O * (NormedSpace.exp (-(β : ℂ) • H)).trace.re := by
  have heq : instX = Classical.decEq X := Subsingleton.elim _ _
  cases heq
  dsimp only [gibbsExpectation, partitionFunction]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  rw [Matrix.trace_mul_comm (NormedSpace.exp (-(β : ℂ) • H)) O]
  exact (complex_div_re_of_im_zero him hre).symm

/-! ### Spin matrices, `atSite`, `torusHamiltonian`, and `copies` -/

private lemma spin3_isHermitian (ℓ : ℕ) : (spin3 ℓ).IsHermitian := by
  ext m k
  simp only [spin3, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : m = k
  · subst h
    simp [Complex.star_def]
  · have h' : k ≠ m := Ne.symm h
    simp [h, h']

private lemma spinMatrix_isHermitian (ℓ : ℕ) (a : Fin 3) : (spinMatrix ℓ a).IsHermitian := by
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
        (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm (spinRaise ℓ)ᴴ (spinRaise ℓ)]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [hhalf]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
        (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hi : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I,
        mul_neg, div_neg]
    rw [hi, neg_smul, ← smul_neg, neg_sub]
  · exact spin3_isHermitian ℓ

private lemma atSite_isHermitian {X : Type} [Fintype X] {ℓ : ℕ} (x : X)
    {A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ} (hA : A.IsHermitian) :
    (atSite x A : Observable X ℓ).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, atSite]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · have h' : ∀ y, y ≠ x → τ y = σ y := fun y hy => (h y hy).symm
    rw [if_pos h', if_pos h]
    exact congr_fun (congr_fun hA (σ x)) (τ x)
  · have h' : ¬ ∀ y, y ≠ x → τ y = σ y := fun h2 => h fun y hy => (h2 y hy).symm
    rw [if_neg h', if_neg h, star_zero]

private lemma atSite_mul_of_ne {X : Type} [Fintype X] {ℓ : ℕ} {x y : X}
    (hxy : x ≠ y) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) (σ τ : X → Fin (ℓ + 1)) :
    (atSite x A * atSite y B : Observable X ℓ) σ τ =
      if ∀ z, z ≠ x → z ≠ y → σ z = τ z then A (σ x) (τ x) * B (σ y) (τ y) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update σ x (τ x))]
    · have h1 : ∀ z, z ≠ x → σ z = Function.update σ x (τ x) z := fun z hz => by
        simp [Function.update, hz]
      have h2 : ∀ z, z ≠ y → Function.update σ x (τ x) z = τ z := fun z hz => by
        by_cases hzx : z = x
        · rw [hzx]; simp [Function.update]
        · simp [Function.update, hzx, h z hzx hz]
      dsimp only [atSite]
      rw [if_pos h1, if_pos h2]
      simp [Function.update, hxy.symm]
    · intro μ _ hμ
      by_cases h1 : ∀ z, z ≠ x → σ z = μ z
      · by_cases h2 : ∀ z, z ≠ y → μ z = τ z
        · exfalso; apply hμ; funext z
          by_cases hzx : z = x
          · rw [hzx]; simp [Function.update]; exact h2 x hxy
          · simp [Function.update, hzx]; exact (h1 z hzx).symm
        · dsimp only [atSite]; rw [if_neg h2, mul_zero]
      · dsimp only [atSite]; rw [if_neg h1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · apply Finset.sum_eq_zero
    intro μ _
    by_cases h1 : ∀ z, z ≠ x → σ z = μ z
    · by_cases h2 : ∀ z, z ≠ y → μ z = τ z
      · exfalso; exact h fun z hzx hzy => (h1 z hzx).trans (h2 z hzy)
      · dsimp only [atSite]; rw [if_neg h2, mul_zero]
    · dsimp only [atSite]; rw [if_neg h1, zero_mul]

private lemma atSite_commute_of_ne {X : Type} [Fintype X] {ℓ : ℕ} {x y : X}
    (hxy : x ≠ y) (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    (atSite x A : Observable X ℓ) * atSite y B = atSite y B * atSite x A := by
  ext σ τ
  rw [atSite_mul_of_ne hxy, atSite_mul_of_ne hxy.symm]
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · have h' : ∀ z, z ≠ y → z ≠ x → σ z = τ z := fun z hzy hzx => h z hzx hzy
    rw [if_pos h, if_pos h', mul_comm]
  · have h' : ¬ ∀ z, z ≠ y → z ≠ x → σ z = τ z := fun h2 => h fun z hzx hzy => h2 z hzy hzx
    rw [if_neg h, if_neg h']

private lemma spinDot_isHermitian {X : Type} [Fintype X] (ℓ : ℕ) (x y : X) :
    (spinDot ℓ x y : Observable X ℓ).IsHermitian := by
  refine isHermitian_sum Finset.univ _ fun a _ => ?_
  have hx := atSite_isHermitian (X := X) x (spinMatrix_isHermitian ℓ a)
  have hy := atSite_isHermitian (X := X) y (spinMatrix_isHermitian ℓ a)
  by_cases hxy : x = y
  · subst hxy
    exact isHermitian_mul_commute hx hy rfl
  · exact isHermitian_mul_commute hx hy (atSite_commute_of_ne hxy _ _)

private lemma torusHamiltonian_isHermitian {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L] :
    (torusHamiltonian C L).IsHermitian := by
  dsimp only [torusHamiltonian]
  rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num]
  refine isHermitian_real_smul _ (isHermitian_sum Finset.univ _ fun x _ =>
    isHermitian_sum C.support _ fun v _ =>
      isHermitian_real_smul (C.J v) (spinDot_isHermitian C.S_twice x _))

private lemma copies_isHermitian {X : Type} [Fintype X] {ℓ : ℕ} (j : ℕ)
    {A : Observable X ℓ} (hA : A.IsHermitian) : (copies j A).IsHermitian :=
  isHermitian_sum Finset.univ _ fun _ _ => placed_isHermitian _ hA

private lemma spinField_real_isHermitian {X : Type} [Fintype X] (ℓ : ℕ) (i : Fin 3)
    (v : X → ℝ) : (spinField ℓ i (fun x => (v x : ℂ))).IsHermitian :=
  isHermitian_sum Finset.univ _ fun x _ =>
    isHermitian_real_smul (v x) (atSite_isHermitian x (spinMatrix_isHermitian ℓ i))

private lemma atSite_spin3_eq_diagonal {X : Type} [Fintype X] [DecidableEq X] (ℓ : ℕ) (x : X) :
    (atSite x (spin3 ℓ) : Observable X ℓ) =
      Matrix.diagonal (fun η : X → Fin (ℓ + 1) => ((((η x).val : ℝ) - (ℓ : ℝ) / 2 : ℝ) : ℂ)) := by
  ext σ τ
  simp only [atSite, spin3, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [if_neg h]
    by_cases h1 : ∀ y, y ≠ x → σ y = τ y
    · rw [if_pos h1]
      have h2 : σ x ≠ τ x := by
        intro hx; apply h; funext z
        by_cases hzx : z = x
        · subst hzx; exact hx
        · exact h1 z hzx
      rw [if_neg h2]
    · rw [if_neg h1]

/-! ### Single-copy coefficients, `tensorCopies`, and `blockOp` -/

private def singleCoef {d L : ℕ} (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ)
    (y x : TorusSite d L) : ℝ :=
  ∑ u ∈ S, if y + (fun m => (u m : ZMod L)) = x then g u else 0

private lemma siteCoef_eq_ofReal {d L j : ℕ} (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ)
    (y : TorusSite d L) (a : Fin j) (p : TorusSite d L × Fin j) :
    siteCoef S g y a p = ((if p.2 = a then singleCoef S g y p.1 else 0 : ℝ) : ℂ) := by
  simp only [siteCoef, singleCoef]
  split_ifs <;> simp

private lemma placed_smul {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    (ι : Y → X) (c : ℂ) (A : Observable Y ℓ) :
    placed ι (c • A) = c • placed ι A := by
  ext σ τ
  simp only [placed, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma placed_sum {ι' Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    (ι : Y → X) (s : Finset ι') (A : ι' → Observable Y ℓ) :
    placed ι (∑ k ∈ s, A k) = ∑ k ∈ s, placed ι (A k) := by
  ext σ τ
  simp only [placed, Matrix.sum_apply]
  split_ifs <;> simp

private lemma atSite_pair_eq_placed {X : Type} [Fintype X] {ℓ j : ℕ} (x : X) (a : Fin j)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    (atSite (x, a) A : Observable (X × Fin j) ℓ) = placed (fun y : X => (y, a)) (atSite x A) := by
  ext σ τ
  simp only [atSite, placed, Function.comp_def]
  by_cases h1 : ∀ p : X × Fin j, p ≠ (x, a) → σ p = τ p
  · have h2 : ∀ p : X × Fin j, p ∉ Set.range (fun y : X => (y, a)) → σ p = τ p :=
      fun p hp => h1 p fun h => hp ⟨x, h.symm⟩
    have h3 : ∀ y : X, y ≠ x → σ (y, a) = τ (y, a) :=
      fun y hy => h1 (y, a) fun h => hy (Prod.mk.inj h).1
    rw [if_pos h1, if_pos h2, if_pos h3]
  · rw [if_neg h1]
    by_cases h2 : ∀ p : X × Fin j, p ∉ Set.range (fun y : X => (y, a)) → σ p = τ p
    · have h3 : ¬ ∀ y : X, y ≠ x → σ (y, a) = τ (y, a) := by
        intro h3; apply h1; rintro ⟨x', b⟩ hp
        by_cases hba : b = a
        · subst hba; exact h3 x' fun h => hp (by rw [h])
        · exact h2 (x', b) fun ⟨y, hy⟩ => hba (Prod.mk.inj hy).2.symm
      rw [if_pos h2, if_neg h3]
    · rw [if_neg h2]

private lemma spinField_siteCoef_eq_placed {d L j : ℕ} [NeZero L] (ℓ : ℕ) (i : Fin 3)
    (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (y : TorusSite d L) (a : Fin j) :
    spinField ℓ i (siteCoef S g y a) =
      placed (fun x : TorusSite d L => (x, a))
        (spinField ℓ i (fun x => (singleCoef S g y x : ℂ))) := by
  dsimp only [spinField]
  rw [placed_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [siteCoef_eq_ofReal, if_pos rfl, atSite_pair_eq_placed, placed_smul]
  · intro b _ hba
    rw [siteCoef_eq_ofReal, if_neg hba, Complex.ofReal_zero, zero_smul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private def copiesEquiv (X : Type) (j ℓ : ℕ) :
    (X × Fin j → Fin (ℓ + 1)) ≃ (Fin j → (X → Fin (ℓ + 1))) where
  toFun σ c x := σ (x, c)
  invFun f p := f p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl

private def tensorCopies {X : Type} [Fintype X] {ℓ j : ℕ}
    (M : Fin j → Observable X ℓ) : Observable (X × Fin j) ℓ :=
  fun σ τ => ∏ c : Fin j, M c (fun x => σ (x, c)) (fun x => τ (x, c))

private lemma tensorCopies_one {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ} :
    tensorCopies (X := X) (ℓ := ℓ) (j := j) (fun _ => 1) = 1 := by
  ext σ τ
  simp only [tensorCopies, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    have hne : ∃ c : Fin j, (fun x => σ (x, c)) ≠ (fun x => τ (x, c)) := by
      by_contra hall
      push_neg at hall
      apply h
      funext ⟨x, c⟩
      exact congr_fun (hall c) x
    rcases hne with ⟨c, hc⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

private lemma tensorCopies_mul {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    (M N : Fin j → Observable X ℓ) :
    tensorCopies M * tensorCopies N = tensorCopies (fun c => M c * N c) := by
  ext σ τ
  simp only [Matrix.mul_apply, tensorCopies]
  rw [← Equiv.sum_comp (copiesEquiv X j ℓ).symm]
  simp only [copiesEquiv, Equiv.coe_fn_symm_mk]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum
    (fun c μ => M c (fun x => σ (x, c)) μ * N c μ (fun x => τ (x, c)))).symm

private lemma tensorCopies_conjTranspose {X : Type} [Fintype X] {ℓ j : ℕ}
    (M : Fin j → Observable X ℓ) :
    (tensorCopies M)ᴴ = tensorCopies (fun c => (M c)ᴴ) := by
  ext σ τ
  simp only [tensorCopies, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

private lemma tensorCopies_trace {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    (M : Fin j → Observable X ℓ) :
    (tensorCopies M).trace = ∏ c : Fin j, (M c).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorCopies]
  rw [← Equiv.sum_comp (copiesEquiv X j ℓ).symm]
  simp only [copiesEquiv, Equiv.coe_fn_symm_mk]
  exact (Fintype.prod_sum (fun c μ => M c μ μ)).symm

private lemma tensorCopies_diagonal {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    (d : Fin j → (X → Fin (ℓ + 1)) → ℂ) :
    tensorCopies (fun c => Matrix.diagonal (d c)) =
      Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) => ∏ c : Fin j, d c (fun x => σ (x, c))) := by
  ext σ τ
  simp only [tensorCopies, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    have hne : ∃ c : Fin j, (fun x => σ (x, c)) ≠ (fun x => τ (x, c)) := by
      by_contra hall
      push_neg at hall
      apply h
      funext ⟨x, c⟩
      exact congr_fun (hall c) x
    rcases hne with ⟨c, hc⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

private lemma placed_copy_eq_tensorCopies {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    (c : Fin j) (A : Observable X ℓ) :
    placed (fun x : X => (x, c)) A = tensorCopies (Function.update (fun _ => 1) c A) := by
  ext σ τ
  simp only [placed, tensorCopies, Set.mem_range]
  by_cases h : ∀ p : X × Fin j, (¬∃ x, (x, c) = p) → σ p = τ p
  · rw [if_pos h]
    rw [Finset.prod_eq_single c]
    · simp [Function.update]; rfl
    · intro b _ hbc
      have heq : (fun x => σ (x, b)) = (fun x => τ (x, b)) := by
        funext x
        exact h (x, b) fun ⟨y, hy⟩ => hbc (Prod.mk.inj hy).2.symm
      simp [Function.update, hbc, heq, Matrix.one_apply]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · rw [if_neg h]
    push_neg at h
    rcases h with ⟨⟨x, b⟩, hnb, hne⟩
    have hbc : b ≠ c := fun h => hnb x (by rw [h])
    have hfun : (fun y => σ (y, b)) ≠ (fun y => τ (y, b)) := fun heq => hne (congr_fun heq x)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ b)
      (by simp [Function.update, hbc, hfun, Matrix.one_apply])

private lemma placed_copy_diagonal {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    (c : Fin j) (d : (X → Fin (ℓ + 1)) → ℂ) :
    placed (fun x : X => (x, c)) (Matrix.diagonal d) =
      Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) => d (fun x => σ (x, c))) := by
  ext σ τ
  simp only [placed, Matrix.diagonal_apply, Function.comp_def]
  by_cases h : σ = τ
  · subst h
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg h]
    by_cases h1 : ∀ p : X × Fin j, p ∉ Set.range (fun x : X => (x, c)) → σ p = τ p
    · have h2 : (fun x : X => σ (x, c)) ≠ (fun x : X => τ (x, c)) := by
        intro h2; apply h; funext ⟨x, b⟩
        by_cases hbc : b = c
        · subst hbc; exact congr_fun h2 x
        · exact h1 (x, b) fun ⟨y, hy⟩ => hbc (Prod.mk.inj hy).2.symm
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

private lemma placed_copy_mul_of_ne {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a') (A B : Observable X ℓ) :
    placed (fun x : X => (x, a)) A * placed (fun x : X => (x, a')) B =
      tensorCopies (Function.update (Function.update (fun _ => 1) a A) a' B) := by
  rw [placed_copy_eq_tensorCopies, placed_copy_eq_tensorCopies, tensorCopies_mul]
  congr 1
  funext c
  by_cases h1 : c = a'
  · subst h1; simp [Function.update, haa'.symm]
  · by_cases h2 : c = a
    · subst h2; simp [Function.update, h1]
    · simp [Function.update, h1, h2]

private lemma placed_copy_commute {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a') (A B : Observable X ℓ) :
    placed (fun x : X => (x, a)) A * placed (fun x : X => (x, a')) B =
      placed (fun x : X => (x, a')) B * placed (fun x : X => (x, a)) A := by
  rw [placed_copy_mul_of_ne haa', placed_copy_mul_of_ne haa'.symm]
  congr 1
  funext c
  by_cases h1 : c = a'
  · subst h1; simp [Function.update, haa'.symm]
  · by_cases h2 : c = a
    · subst h2; simp [Function.update, h1]
    · simp [Function.update, h1, h2]

private lemma cross_term_isHermitian {d L j : ℕ} [NeZero L] (ℓ : ℕ) (i : Fin 3)
    (S : Finset (Fin d → ℤ)) (g g' : (Fin d → ℤ) → ℝ)
    (y : TorusSite d L) {a a' : Fin j} (haa' : a ≠ a') :
    (spinField ℓ i (siteCoef S g y a) * spinField ℓ i (siteCoef S g' y a')).IsHermitian := by
  rw [spinField_siteCoef_eq_placed, spinField_siteCoef_eq_placed]
  let A := spinField ℓ i (fun x => (singleCoef S g y x : ℂ))
  let B := spinField ℓ i (fun x => (singleCoef S g' y x : ℂ))
  exact isHermitian_mul_commute
    (placed_isHermitian _ (spinField_real_isHermitian ℓ i (singleCoef S g y)))
    (placed_isHermitian _ (spinField_real_isHermitian ℓ i (singleCoef S g' y)))
    (placed_copy_commute haa' A B)

private def blockOp {X : Type} [Fintype X] {ℓ j : ℕ} (a a' : Fin j)
    (D : (X → Fin (ℓ + 1)) → Observable X ℓ) : Observable (X × Fin j) ℓ :=
  fun σ τ =>
    if ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => τ (x, c)) then
      D (fun x => σ (x, a')) (fun x => σ (x, a)) (fun x => τ (x, a))
    else 0

private lemma blockOp_smul {X : Type} [Fintype X] {ℓ j : ℕ} (a a' : Fin j)
    (c : ℂ) (D : (X → Fin (ℓ + 1)) → Observable X ℓ) :
    c • blockOp a a' D = blockOp a a' (fun η => c • D η) := by
  ext σ τ
  simp only [blockOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma blockOp_sum {ι X : Type} [Fintype X] {ℓ j : ℕ} (a a' : Fin j)
    (s : Finset ι) (D : ι → (X → Fin (ℓ + 1)) → Observable X ℓ) :
    ∑ k ∈ s, blockOp a a' (D k) = blockOp a a' (fun η => ∑ k ∈ s, D k η) := by
  ext σ τ
  simp only [blockOp, Matrix.sum_apply]
  split_ifs <;> simp

private lemma placed_mul_placed_diagonal_eq_blockOp {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a') (A : Observable X ℓ) (d : (X → Fin (ℓ + 1)) → ℂ) :
    placed (fun x : X => (x, a)) A * placed (fun x : X => (x, a')) (Matrix.diagonal d) =
      blockOp a a' (fun η => d η • A) := by
  rw [placed_copy_mul_of_ne haa']
  ext σ τ
  simp only [tensorCopies, blockOp, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => τ (x, c))
  · rw [if_pos h]
    have ha' : (fun x => σ (x, a')) = (fun x => τ (x, a')) := h a' haa'.symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a')]
    have ha_mem : a ∈ Finset.univ.erase a' := Finset.mem_erase.mpr ⟨haa', Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase a') _ ha_mem]
    have hrest : ∏ c ∈ (Finset.univ.erase a').erase a,
        Function.update (Function.update (fun _ => (1 : Observable X ℓ)) a A) a'
          (Matrix.diagonal d) c (fun x => σ (x, c)) (fun x => τ (x, c)) = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      have hca : c ≠ a := (Finset.mem_erase.mp hc).1
      have hca' : c ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [Function.update, hca, hca', h c hca, Matrix.one_apply]
    rw [hrest, mul_one]
    simp [Function.update, haa', ha', Matrix.diagonal_apply]
  · rw [if_neg h]
    push_neg at h
    rcases h with ⟨c, hca, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    by_cases hca' : c = a'
    · subst hca'; simp [Function.update, Matrix.diagonal_apply, hne]
    · simp [Function.update, hca, hca', hne, Matrix.one_apply]

private lemma sum_ite_update {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (a : ι) (σ : ι → α) (F : (ι → α) → ℂ)
    {inst : ∀ μ : ι → α, Decidable (∀ c, c ≠ a → μ c = σ c)} :
    (∑ μ : ι → α, @ite ℂ (∀ c, c ≠ a → μ c = σ c) (inst μ) (F μ) 0) =
      ∑ ν : α, F (Function.update σ a ν) := by
  have hcongr : (∑ μ : ι → α, @ite ℂ (∀ c, c ≠ a → μ c = σ c) (inst μ) (F μ) 0) =
      ∑ μ : ι → α, if ∀ c, c ≠ a → μ c = σ c then F μ else 0 := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases h : ∀ c, c ≠ a → μ c = σ c
    · rw [if_pos h]
    · rw [if_neg h]
  rw [hcongr, ← Finset.sum_filter]
  refine Finset.sum_bij (fun μ _ => μ a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro μ₁ h₁ μ₂ h₂ heq
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    funext c
    by_cases hca : c = a
    · subst hca; exact heq
    · exact (h₁' c hca).trans (h₂' c hca).symm
  · intro ν _
    exact ⟨Function.update σ a ν,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hca => by simp [Function.update, hca]⟩,
      by simp [Function.update]⟩
  · intro μ hμ
    have hμ' := (Finset.mem_filter.mp hμ).2
    have hupd : Function.update σ a (μ a) = μ := by
      funext c
      by_cases hca : c = a
      · subst hca; simp [Function.update]
      · simp [Function.update, hca, hμ' c hca]
    rw [hupd]

private lemma sum_pi_split {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (a : ι) (F : (ι → α) → ℂ) :
    (∑ σ : ι → α, F σ) =
      ∑ ξ : α, ∑ σ : {c : ι // c ≠ a} → α,
        F (fun c => if h : c = a then ξ else σ ⟨c, h⟩) := by
  let e : (ι → α) ≃ α × ({c : ι // c ≠ a} → α) :=
    { toFun := fun σ => (σ a, fun c => σ c.1)
      invFun := fun p c => if h : c = a then p.1 else p.2 ⟨c, h⟩
      left_inv := fun σ => by
        funext c
        dsimp only
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨ξ, ρ⟩ => by
        ext1
        · simp
        · funext ⟨c, hc⟩; simp [hc] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

private lemma trace_tensorCopies_mul_blockOp {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a')
    (M : Fin j → Observable X ℓ) (E : (X → Fin (ℓ + 1)) → Observable X ℓ) :
    (tensorCopies M * blockOp a a' E).trace =
      (∏ c ∈ (Finset.univ.erase a).erase a', (M c).trace) *
        ∑ η : X → Fin (ℓ + 1), M a' η η * (M a * E η).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorCopies, blockOp]
  rw [← Equiv.sum_comp (copiesEquiv X j ℓ).symm]
  have hinner : ∀ σ : Fin j → (X → Fin (ℓ + 1)),
      (∑ μ : X × Fin j → Fin (ℓ + 1),
        (∏ c : Fin j, M c (σ c) (fun x => μ (x, c))) *
          (if ∀ c, c ≠ a → (fun x => μ (x, c)) = σ c then
            E (fun x => μ (x, a')) (fun x => μ (x, a)) (σ a) else 0)) =
      (∏ c ∈ Finset.univ.erase a, M c (σ c) (σ c)) * (M a * E (σ a')) (σ a) (σ a) := by
    intro σ
    rw [← Equiv.sum_comp (copiesEquiv X j ℓ).symm]
    have heta : (∑ μ : Fin j → (X → Fin (ℓ + 1)),
        (∏ c : Fin j, M c (σ c) (fun x => (copiesEquiv X j ℓ).symm μ (x, c))) *
          (if ∀ c, c ≠ a → (fun x => (copiesEquiv X j ℓ).symm μ (x, c)) = σ c then
            E (fun x => (copiesEquiv X j ℓ).symm μ (x, a'))
              (fun x => (copiesEquiv X j ℓ).symm μ (x, a)) (σ a) else 0)) =
        ∑ μ : Fin j → (X → Fin (ℓ + 1)),
          if ∀ c, c ≠ a → μ c = σ c then
            (∏ c : Fin j, M c (σ c) (μ c)) * E (μ a') (μ a) (σ a) else 0 := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      change (∏ c : Fin j, M c (σ c) (μ c)) *
        (if ∀ c, c ≠ a → μ c = σ c then E (μ a') (μ a) (σ a) else 0) = _
      rw [mul_ite, mul_zero]
    rw [heta]
    refine (sum_ite_update a σ (fun μ =>
      (∏ c : Fin j, M c (σ c) (μ c)) * E (μ a') (μ a) (σ a))).trans ?_
    have hterm : ∀ ν : X → Fin (ℓ + 1),
        (∏ c : Fin j, M c (σ c) (Function.update σ a ν c)) *
          E (Function.update σ a ν a') (Function.update σ a ν a) (σ a) =
        (∏ c ∈ Finset.univ.erase a, M c (σ c) (σ c)) * (M a (σ a) ν * E (σ a') ν (σ a)) := by
      intro ν
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have hrest : ∏ c ∈ Finset.univ.erase a, M c (σ c) (Function.update σ a ν c) =
          ∏ c ∈ Finset.univ.erase a, M c (σ c) (σ c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        simp [Function.update, (Finset.mem_erase.mp hc).1]
      rw [hrest]
      simp only [Function.update, ↓reduceDIte, haa'.symm]
      ring
    rw [Finset.sum_congr rfl fun ν _ => hterm ν, ← Finset.mul_sum, Matrix.mul_apply]
  have houter : (∑ σ : Fin j → (X → Fin (ℓ + 1)),
      ∑ μ : X × Fin j → Fin (ℓ + 1),
        (∏ c : Fin j, M c (fun x => (copiesEquiv X j ℓ).symm σ (x, c)) (fun x => μ (x, c))) *
          (if ∀ c, c ≠ a → (fun x => μ (x, c)) = (fun x => (copiesEquiv X j ℓ).symm σ (x, c)) then
            E (fun x => μ (x, a')) (fun x => μ (x, a)) (fun x => (copiesEquiv X j ℓ).symm σ (x, a))
          else 0)) =
      ∑ σ : Fin j → (X → Fin (ℓ + 1)),
        (∏ c ∈ Finset.univ.erase a, M c (σ c) (σ c)) * (M a * E (σ a')) (σ a) (σ a) :=
    Finset.sum_congr rfl fun σ _ => hinner σ
  rw [houter]
  refine (sum_pi_split a (fun σ =>
    (∏ c ∈ Finset.univ.erase a, M c (σ c) (σ c)) * (M a * E (σ a')) (σ a) (σ a))).trans ?_
  rw [Finset.sum_comm]
  have hstep1 : ∀ ρ : {c : Fin j // c ≠ a} → (X → Fin (ℓ + 1)),
      (∑ ξ : X → Fin (ℓ + 1),
        (∏ c ∈ Finset.univ.erase a,
          M c (if h : c = a then ξ else ρ ⟨c, h⟩) (if h : c = a then ξ else ρ ⟨c, h⟩)) *
          (M a * E (if h : a' = a then ξ else ρ ⟨a', h⟩))
            (if h : a = a then ξ else ρ ⟨a, h⟩) (if h : a = a then ξ else ρ ⟨a, h⟩)) =
      (∏ c : {c : Fin j // c ≠ a}, M c.1 (ρ c) (ρ c)) * (M a * E (ρ ⟨a', haa'.symm⟩)).trace := by
    intro ρ
    have hprod : ∀ ξ : X → Fin (ℓ + 1),
        (∏ c ∈ Finset.univ.erase a,
          M c (if h : c = a then ξ else ρ ⟨c, h⟩) (if h : c = a then ξ else ρ ⟨c, h⟩)) =
        ∏ c : {c : Fin j // c ≠ a}, M c.1 (ρ c) (ρ c) := by
      intro ξ
      symm
      refine Finset.prod_bij (fun c _ => c.1)
        (fun c _ => Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩)
        (fun c₁ _ c₂ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun c _ => by simp [c.2])
    have hterm1 : ∀ ξ : X → Fin (ℓ + 1),
        (∏ c ∈ Finset.univ.erase a,
          M c (if h : c = a then ξ else ρ ⟨c, h⟩) (if h : c = a then ξ else ρ ⟨c, h⟩)) *
          (M a * E (if h : a' = a then ξ else ρ ⟨a', h⟩))
            (if h : a = a then ξ else ρ ⟨a, h⟩) (if h : a = a then ξ else ρ ⟨a, h⟩) =
        (∏ c : {c : Fin j // c ≠ a}, M c.1 (ρ c) (ρ c)) *
          (M a * E (ρ ⟨a', haa'.symm⟩)) ξ ξ := fun ξ => by
      rw [hprod ξ, dif_pos rfl, dif_neg haa'.symm]
    rw [Finset.sum_congr rfl fun ξ _ => hterm1 ξ, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun ρ _ => hstep1 ρ]
  let a'₁ : {c : Fin j // c ≠ a} := ⟨a', haa'.symm⟩
  refine (sum_pi_split a'₁ (fun ρ =>
    (∏ c : {c : Fin j // c ≠ a}, M c.1 (ρ c) (ρ c)) *
      (M a * E (ρ ⟨a', haa'.symm⟩)).trace)).trans ?_
  have hstep2 : ∀ η : X → Fin (ℓ + 1),
      (∑ τ : {c : {c : Fin j // c ≠ a} // c ≠ a'₁} → (X → Fin (ℓ + 1)),
        (∏ c : {c : Fin j // c ≠ a},
          M c.1 (if h : c = a'₁ then η else τ ⟨c, h⟩) (if h : c = a'₁ then η else τ ⟨c, h⟩)) *
          (M a * E (if h : a'₁ = a'₁ then η else τ ⟨a'₁, h⟩)).trace) =
      (∏ c ∈ (Finset.univ.erase a).erase a', (M c).trace) * (M a' η η * (M a * E η).trace) := by
    intro η
    have hsplit : ∀ τ : {c : {c : Fin j // c ≠ a} // c ≠ a'₁} → (X → Fin (ℓ + 1)),
        (∏ c : {c : Fin j // c ≠ a},
          M c.1 (if h : c = a'₁ then η else τ ⟨c, h⟩) (if h : c = a'₁ then η else τ ⟨c, h⟩)) *
          (M a * E (if h : a'₁ = a'₁ then η else τ ⟨a'₁, h⟩)).trace =
        (∏ c : {c : {c : Fin j // c ≠ a} // c ≠ a'₁}, M c.1.1 (τ c) (τ c)) *
          (M a' η η * (M a * E η).trace) := by
      intro τ
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a'₁)]
      have hrest : (∏ c ∈ Finset.univ.erase a'₁,
          M c.1 (if h : c = a'₁ then η else τ ⟨c, h⟩) (if h : c = a'₁ then η else τ ⟨c, h⟩)) =
          ∏ c : {c : {c : Fin j // c ≠ a} // c ≠ a'₁}, M c.1.1 (τ c) (τ c) := by
        symm
        refine Finset.prod_bij (fun c _ => c.1)
          (fun c _ => Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩)
          (fun c₁ _ c₂ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
          (fun c _ => by simp [c.2])
      rw [hrest, dif_pos rfl]
      change (M a' η η * _) * _ = _
      ring
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, ← Finset.sum_mul]
    congr 1
    refine (Fintype.prod_sum
      (fun (c : {c : {c : Fin j // c ≠ a} // c ≠ a'₁}) μ => M c.1.1 μ μ)).symm.trans ?_
    refine Finset.prod_bij (fun c _ => c.1.1)
      (fun c _ => Finset.mem_erase.mpr ⟨fun h => c.2 (Subtype.ext h),
        Finset.mem_erase.mpr ⟨c.1.2, Finset.mem_univ _⟩⟩)
      (fun c₁ _ c₂ _ h => Subtype.ext (Subtype.ext h))
      (fun b hb =>
        ⟨⟨⟨b, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1⟩,
          fun h => (Finset.mem_erase.mp hb).1 (congr_arg Subtype.val h)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_congr rfl fun η _ => hstep2 η, ← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-! ### Translation invariance and shift averaging (Step 6) -/

private lemma relabel_add {m n : Type} (e : m ≃ n) (A B : Matrix m m ℂ) :
    Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := by
  ext i j; rfl

private lemma relabel_smul {m n : Type} (e : m ≃ n) (c : ℂ) (A : Matrix m m ℂ) :
    Matrix.reindex e e (c • A) = c • Matrix.reindex e e A := by
  ext i j; rfl

private lemma relabel_sum {ι m n : Type} (e : m ≃ n) (s : Finset ι) (A : ι → Matrix m m ℂ) :
    Matrix.reindex e e (∑ k ∈ s, A k) = ∑ k ∈ s, Matrix.reindex e e (A k) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]

private lemma logTr_relabel {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) :
    logTr (Matrix.reindex e e A) = logTr A := by
  simp only [logTr, relabel_exp, relabel_trace]

private lemma reindex_atSite {X X' : Type} [Fintype X] [Fintype X'] {ℓ : ℕ}
    (e : X ≃ X') (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    Matrix.reindex (e.arrowCongr (Equiv.refl _)) (e.arrowCongr (Equiv.refl _))
      (atSite x A : Observable X ℓ) = atSite (e x) A := by
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, atSite]
  change (if ∀ y, y ≠ x → σ (e y) = τ (e y) then A (σ (e x)) (τ (e x)) else 0) =
    if ∀ y, y ≠ e x → σ y = τ y then A (σ (e x)) (τ (e x)) else 0
  by_cases h1 : ∀ y, y ≠ x → σ (e y) = τ (e y)
  · have h2 : ∀ y, y ≠ e x → σ y = τ y := fun y hy => by
      have := h1 (e.symm y) (fun heq => hy (by rw [← heq, e.apply_symm_apply]))
      simpa using this
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ ∀ y, y ≠ e x → σ y = τ y := fun h2 =>
      h1 fun y hy => h2 (e y) (fun heq => hy (e.injective heq))
    rw [if_neg h1, if_neg h2]

private lemma reindex_spinDot {X X' : Type} [Fintype X] [Fintype X'] (ℓ : ℕ)
    (e : X ≃ X') (x y : X) :
    Matrix.reindex (e.arrowCongr (Equiv.refl _)) (e.arrowCongr (Equiv.refl _))
      (spinDot ℓ x y : Observable X ℓ) = spinDot ℓ (e x) (e y) := by
  dsimp only [spinDot]
  rw [relabel_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← relabel_mul, reindex_atSite, reindex_atSite]

private lemma torusHamiltonian_shift {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L]
    (z : TorusSite d L) :
    Matrix.reindex (shiftConf C.S_twice z) (shiftConf C.S_twice z) (torusHamiltonian C L) =
      torusHamiltonian C L := by
  dsimp only [torusHamiltonian, shiftConf]
  rw [relabel_smul, relabel_sum]
  congr 1
  symm
  rw [← Equiv.sum_comp (Equiv.addLeft z)]
  symm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [relabel_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [relabel_smul, reindex_spinDot]
  change (C.J v : ℂ) • spinDot C.S_twice (z + x) (z + (x + fun j => (v j : ZMod L))) =
    (C.J v : ℂ) • spinDot C.S_twice (z + x) (z + x + fun j => (v j : ZMod L))
  rw [add_assoc]

private def shiftCopiesSite {d L j : ℕ} (z : TorusSite d L) :
    TorusSite d L × Fin j ≃ TorusSite d L × Fin j :=
  (Equiv.addLeft z).prodCongr (Equiv.refl (Fin j))

private def shiftCopies {d L j : ℕ} (ℓ : ℕ) (z : TorusSite d L) :
    (TorusSite d L × Fin j → Fin (ℓ + 1)) ≃ (TorusSite d L × Fin j → Fin (ℓ + 1)) :=
  (shiftCopiesSite z).arrowCongr (Equiv.refl _)

private lemma copies_shift_hamiltonian {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L]
    (j : ℕ) (β : ℝ) (z : TorusSite d L) :
    Matrix.reindex (shiftCopies C.S_twice z) (shiftCopies C.S_twice z)
        (copies j (-(β : ℂ) • torusHamiltonian C L)) =
      copies j (-(β : ℂ) • torusHamiltonian C L) := by
  dsimp only [copies, shiftCopies]
  rw [relabel_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← placed_comp]
  have hcomp : shiftCopiesSite z ∘ (fun x : TorusSite d L => (x, c)) =
      (fun x : TorusSite d L => (x, c)) ∘ Equiv.addLeft z := by
    funext x; rfl
  rw [hcomp, ← placed_equiv]
  congr 1
  have hinv : (fun σ τ => (-(β : ℂ) • torusHamiltonian C L)
      (σ ∘ Equiv.addLeft z) (τ ∘ Equiv.addLeft z)) =
      Matrix.reindex (shiftConf C.S_twice z) (shiftConf C.S_twice z)
        (-(β : ℂ) • torusHamiltonian C L) := by
    ext σ τ; rfl
  rw [hinv, relabel_smul, torusHamiltonian_shift]

private lemma spinField_siteCoef_shift {d L j : ℕ} [NeZero L] (ℓ : ℕ) (i : Fin 3)
    (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (y z : TorusSite d L) (a : Fin j) :
    Matrix.reindex (shiftCopies ℓ z) (shiftCopies ℓ z) (spinField ℓ i (siteCoef S g y a)) =
      spinField ℓ i (siteCoef S g (z + y) a) := by
  dsimp only [spinField, shiftCopies]
  rw [relabel_sum]
  symm
  rw [← Equiv.sum_comp (shiftCopiesSite z)]
  symm
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [relabel_smul, reindex_atSite]
  congr 1
  rcases p with ⟨x, b⟩
  change siteCoef S g y a (x, b) = siteCoef S g (z + y) a (z + x, b)
  simp only [siteCoef]
  split_ifs with h
  · congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have heq : (y + fun m => (u m : ZMod L)) = x ↔ (z + y + fun m => (u m : ZMod L)) = z + x := by
      rw [add_assoc]
      exact add_left_cancel_iff.symm
    simp only [heq]
  · rfl

private lemma logTr_all_shifts_le {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ) [NeZero L]
    (j : ℕ) (a a' : Fin j) (haa' : a ≠ a') (β : ℝ) (i : Fin 3)
    (S : Finset (Fin d → ℤ)) (g g' : (Fin d → ℤ) → ℝ)
    (T : Finset (TorusSite d L)) (hT : T.Nonempty) (u : ℝ) :
    let H₀ := copies j (-(β : ℂ) • torusHamiltonian C L)
    let O := fun y : TorusSite d L =>
      spinField C.S_twice i (siteCoef S g y a) * spinField C.S_twice i (siteCoef S g' y a')
    logTr (H₀ + (u : ℂ) • ∑ y : TorusSite d L, O y) ≤
      logTr (H₀ + ((u * ((Fintype.card (TorusSite d L) : ℝ) / (T.card : ℝ)) : ℝ) : ℂ) •
        ∑ y ∈ T, O y) := by
  intro H₀ O
  haveI : Nonempty (TorusSite d L × Fin j → Fin (C.S_twice + 1)) := ⟨fun _ => 0⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusSite d L) : ℝ) := by
    haveI : Nonempty (TorusSite d L) := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  let V : ℝ := Fintype.card (TorusSite d L)
  have hV_ne : V ≠ 0 := hcard_pos.ne'
  let u' : ℝ := u * (V / (T.card : ℝ))
  let w : TorusSite d L → ℝ := fun _ => V⁻¹
  let K : TorusSite d L → Observable (TorusSite d L × Fin j) C.S_twice := fun z =>
    H₀ + (u' : ℂ) • ∑ y ∈ T, O (z + y)
  have hH₀ : H₀.IsHermitian := by
    dsimp only [H₀]
    rw [show -(β : ℂ) = ((-β : ℝ) : ℂ) by simp]
    exact copies_isHermitian j (isHermitian_real_smul (-β) (torusHamiltonian_isHermitian C L))
  have hO : ∀ y, (O y).IsHermitian := fun y =>
    cross_term_isHermitian C.S_twice i S g g' y haa'
  have hw : ∀ z ∈ (Finset.univ : Finset (TorusSite d L)), 0 ≤ w z := fun _ _ =>
    inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ z : TorusSite d L, w z = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hK : ∀ z ∈ (Finset.univ : Finset (TorusSite d L)), (K z).IsHermitian := fun z _ =>
    isHermitian_add hH₀ (isHermitian_real_smul u' (isHermitian_sum T _ fun y _ => hO (z + y)))
  have hcomb : ∑ z : TorusSite d L, (w z : ℂ) • K z =
      H₀ + (u : ℂ) • ∑ y : TorusSite d L, O y := by
    simp only [K, w, smul_add, Finset.sum_add_distrib]
    have h1 : ∑ _z : TorusSite d L, ((V⁻¹ : ℝ) : ℂ) • H₀ = H₀ := by
      rw [← Finset.sum_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hV : (Fintype.card (TorusSite d L) : ℂ) * ((V⁻¹ : ℝ) : ℂ) = 1 := by
        dsimp only [V]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hcard_pos.ne',
          Complex.ofReal_one]
      rw [hV, one_smul]
    have h2 : ∑ z : TorusSite d L, ((V⁻¹ : ℝ) : ℂ) • ((u' : ℂ) • ∑ y ∈ T, O (z + y)) =
        (u : ℂ) • ∑ y : TorusSite d L, O y := by
      simp_rw [smul_smul, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hshift : ∀ y ∈ T, ∑ z : TorusSite d L, O (z + y) = ∑ x : TorusSite d L, O x :=
        fun y _ => Equiv.sum_comp (Equiv.addRight y) O
      rw [Finset.sum_congr rfl hshift, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      have hreal : V⁻¹ * u' * (T.card : ℝ) = u := by
        dsimp only [u']
        field_simp [hV_ne, hT_pos.ne'] <;> ring
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]
    rw [h1, h2]
  have hconv := logTr_convex_comb Finset.univ w hw hw1 K hK
  rw [hcomb] at hconv
  have hKz : ∀ z : TorusSite d L, logTr (K z) = logTr (H₀ + (u' : ℂ) • ∑ y ∈ T, O y) := by
    intro z
    symm
    rw [← logTr_relabel (shiftCopies C.S_twice z)]
    congr 1
    dsimp only [K, H₀, O]
    rw [relabel_add, copies_shift_hamiltonian, relabel_smul, relabel_sum]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← relabel_mul, spinField_siteCoef_shift, spinField_siteCoef_shift]
  simp_rw [hKz] at hconv
  rw [← Finset.sum_mul, hw1, one_mul] at hconv
  exact hconv

/-! ### Effective field bounds and cell sums (Step 5 algebra) -/

private def betaCoef {d L ℓ : ℕ} [NeZero L] (S : Finset (Fin d → ℤ)) (g' : (Fin d → ℤ) → ℝ)
    (y : TorusSite d L) (η : TorusSite d L → Fin (ℓ + 1)) : ℝ :=
  ∑ x : TorusSite d L, singleCoef S g' y x * (((η x).val : ℝ) - (ℓ : ℝ) / 2)

private lemma betaCoef_eq {d L ℓ : ℕ} [NeZero L]
    (S : Finset (Fin d → ℤ)) (g' : (Fin d → ℤ) → ℝ)
    (y : TorusSite d L) (η : TorusSite d L → Fin (ℓ + 1)) :
    betaCoef S g' y η =
      ∑ u ∈ S, g' u * (((η (y + fun m => (u m : ZMod L))).val : ℝ) - (ℓ : ℝ) / 2) := by
  dsimp only [betaCoef, singleCoef]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (y + fun m => (u m : ZMod L))]
  · simp
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma abs_betaCoef_le {d L ℓ : ℕ} [NeZero L]
    (S : Finset (Fin d → ℤ)) (g' : (Fin d → ℤ) → ℝ)
    (y : TorusSite d L) (η : TorusSite d L → Fin (ℓ + 1)) :
    |betaCoef S g' y η| ≤ ((ℓ : ℝ) / 2) * ∑ u ∈ S, |g' u| := by
  rw [betaCoef_eq, Finset.mul_sum]
  calc |∑ u ∈ S, g' u * (((η (y + fun m => (u m : ZMod L))).val : ℝ) - (ℓ : ℝ) / 2)|
      ≤ ∑ u ∈ S, |g' u * (((η (y + fun m => (u m : ZMod L))).val : ℝ) - (ℓ : ℝ) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, ((ℓ : ℝ) / 2) * |g' u| := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul, mul_comm ((ℓ : ℝ) / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h0 : (0 : ℝ) ≤ ((η (y + fun m => (u m : ZMod L))).val : ℝ) := Nat.cast_nonneg _
        have h1 : ((η (y + fun m => (u m : ZMod L))).val : ℝ) ≤ (ℓ : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (η (y + fun m => (u m : ZMod L))).isLt
        rw [abs_le]
        constructor <;> linarith

private lemma sum_singleCoef_abs_le {d L : ℕ} [NeZero L]
    (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (x : TorusSite d L) :
    ∑ y : TorusSite d L, |singleCoef S g y x| ≤ ∑ u ∈ S, |g u| := by
  calc ∑ y : TorusSite d L, |singleCoef S g y x|
      ≤ ∑ y : TorusSite d L, ∑ u ∈ S, |if y + (fun m => (u m : ZMod L)) = x then g u else 0| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ S, ∑ y : TorusSite d L, |if y + (fun m => (u m : ZMod L)) = x then g u else 0| :=
        Finset.sum_comm
    _ = ∑ u ∈ S, |g u| := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (x - fun m => (u m : ZMod L))]
        · simp
        · intro y _ hy
          have hne : y + (fun m => (u m : ZMod L)) ≠ x := fun h =>
            hy (eq_sub_iff_add_eq.mpr h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_singleCoef_cell {d L : ℕ} [NeZero L]
    (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (hg : ∑ u ∈ S, g u = 0)
    (y : TorusSite d L) (cell : Finset (TorusSite d L))
    (hcell : (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∈ cell) ∨
             (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∉ cell)) :
    ∑ x ∈ cell, singleCoef S g y x = 0 := by
  dsimp only [singleCoef]
  rw [Finset.sum_comm]
  rcases hcell with hin | hout
  · have hterm : ∀ u ∈ S,
        (∑ x ∈ cell, if y + (fun m => (u m : ZMod L)) = x then g u else 0) = g u := by
      intro u hu
      rw [Finset.sum_eq_single (y + fun m => (u m : ZMod L))]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (hin u hu) h
    rw [Finset.sum_congr rfl hterm, hg]
  · refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun x hx => ?_
    have hne : y + (fun m => (u m : ZMod L)) ≠ x := fun h => hout u hu (h ▸ hx)
    simp [hne]

private def effField {d L ℓ : ℕ} [NeZero L] (S : Finset (Fin d → ℤ)) (g g' : (Fin d → ℤ) → ℝ)
    (T : Finset (TorusSite d L)) (η : TorusSite d L → Fin (ℓ + 1)) (x : TorusSite d L) : ℝ :=
  ∑ y ∈ T, betaCoef S g' y η * singleCoef S g y x

private lemma abs_effField_le {d L ℓ : ℕ} [NeZero L]
    (S : Finset (Fin d → ℤ)) (g g' : (Fin d → ℤ) → ℝ)
    (T : Finset (TorusSite d L)) (η : TorusSite d L → Fin (ℓ + 1)) (x : TorusSite d L) :
    |effField S g g' T η x| ≤ ((ℓ : ℝ) / 2) * (∑ u ∈ S, |g u|) * (∑ u ∈ S, |g' u|) := by
  let B : ℝ := ((ℓ : ℝ) / 2) * ∑ u ∈ S, |g' u|
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  calc |effField S g g' T η x|
      ≤ ∑ y ∈ T, |betaCoef S g' y η * singleCoef S g y x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ T, B * |singleCoef S g y x| := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_betaCoef_le S g' y η) (abs_nonneg _)
    _ = B * ∑ y ∈ T, |singleCoef S g y x| := (Finset.mul_sum _ _ _).symm
    _ ≤ B * ∑ y : TorusSite d L, |singleCoef S g y x| := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => abs_nonneg _)
    _ ≤ B * ∑ u ∈ S, |g u| := mul_le_mul_of_nonneg_left (sum_singleCoef_abs_le S g x) hB
    _ = ((ℓ : ℝ) / 2) * (∑ u ∈ S, |g u|) * (∑ u ∈ S, |g' u|) := by dsimp only [B]; ring

private lemma sum_effField_cell {d L ℓ : ℕ} [NeZero L]
    (S : Finset (Fin d → ℤ)) (g g' : (Fin d → ℤ) → ℝ) (hg : ∑ u ∈ S, g u = 0)
    (T : Finset (TorusSite d L)) (cell : Finset (TorusSite d L))
    (hT_cell : ∀ y ∈ T, (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∈ cell) ∨
                        (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∉ cell))
    (η : TorusSite d L → Fin (ℓ + 1)) :
    ∑ x ∈ cell, effField S g g' T η x = 0 := by
  dsimp only [effField]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [← Finset.mul_sum, sum_singleCoef_cell S g hg y cell (hT_cell y hy), mul_zero]

private lemma card_torusSite {d L : ℕ} [NeZero L] :
    (Fintype.card (TorusSite d L) : ℝ) = (L : ℝ) ^ d := by
  have hcard : Fintype.card (TorusSite d L) = L ^ d := by
    calc Fintype.card (TorusSite d L)
        = Fintype.card (Fin d → ZMod L) := Fintype.card_congr (Equiv.refl _)
      _ = L ^ d := by simp [Fintype.card_fun, ZMod.card]
  exact_mod_cast hcard

/-! ### Matrix exponential, diagonalization, and cell interior helpers -/

private lemma exp_hermitian_props {n : Type} [Fintype n] [Nonempty n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 < (NormedSpace.exp H).trace.re ∧
    (NormedSpace.exp H).trace.im = 0 ∧
    (∀ U : Matrix n n ℂ, U * Uᴴ = 1 → ∀ η : n,
      ((U * NormedSpace.exp H * Uᴴ) η η).im = 0 ∧
      0 ≤ ((U * NormedSpace.exp H * Uᴴ) η η).re) ∧
    (∀ K : Matrix n n ℂ, K.IsHermitian → (NormedSpace.exp H * NormedSpace.exp K).trace.im = 0) := by
  refine ⟨HeisenbergDyson.Entropy.trace_exp_isHermitian_pos hH, ?_, ?_, ?_⟩
  · rw [HeisenbergDyson.Entropy.trace_exp_isHermitian hH, Complex.im_sum]
    exact Finset.sum_eq_zero fun _ _ => Complex.ofReal_im _
  · intro U _ η
    rw [HeisenbergDyson.Entropy.exp_isHermitian hH]
    let V : Matrix n n ℂ := hH.eigenvectorUnitary
    let W : Matrix n n ℂ := U * V
    have hmul : U * (V * Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) * Vᴴ) * Uᴴ =
        W * Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) * Wᴴ := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    rw [hmul]
    have hentry : (W * Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) * Wᴴ) η η =
        ∑ k : n, ((Real.exp (hH.eigenvalues k) * Complex.normSq (W η k) : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hinner : (∑ j : n, W η j * Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) j k) =
          W η k * (Real.exp (hH.eigenvalues k) : ℂ) := by
        rw [Finset.sum_eq_single k]
        · simp [Matrix.diagonal_apply]
        · intro j _ hjk; simp [Matrix.diagonal_apply, hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hinner]
      calc W η k * (Real.exp (hH.eigenvalues k) : ℂ) * star (W η k)
          = (Real.exp (hH.eigenvalues k) : ℂ) * (W η k * starRingEnd ℂ (W η k)) := by
              rw [Complex.star_def]; ring
        _ = (Real.exp (hH.eigenvalues k) : ℂ) * (Complex.normSq (W η k) : ℂ) := by
              rw [Complex.mul_conj]
        _ = ((Real.exp (hH.eigenvalues k) * Complex.normSq (W η k) : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
    rw [hentry]
    refine ⟨?_, ?_⟩
    · rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun _ _ => Complex.ofReal_im _
    · rw [Complex.re_sum]
      exact Finset.sum_nonneg fun k _ => by
        rw [Complex.ofReal_re]
        exact mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
  · intro K hK
    have hA : (NormedSpace.exp H).IsHermitian := by
      rw [HeisenbergDyson.Entropy.exp_isHermitian hH]
      exact HeisenbergDyson.Entropy.isHermitian_conj_diagonal _ _
    have hB : (NormedSpace.exp K).IsHermitian := by
      rw [HeisenbergDyson.Entropy.exp_isHermitian hK]
      exact HeisenbergDyson.Entropy.isHermitian_conj_diagonal _ _
    have hconj : star (NormedSpace.exp H * NormedSpace.exp K).trace =
        (NormedSpace.exp H * NormedSpace.exp K).trace := by
      have h1 : star (NormedSpace.exp H * NormedSpace.exp K).trace =
          (NormedSpace.exp H * NormedSpace.exp K)ᴴ.trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum]
      rw [h1, Matrix.conjTranspose_mul, hB, hA, Matrix.trace_mul_comm]
    have him := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

private lemma exp_conj_unitary_hermitian {n : Type} [Fintype n] [DecidableEq n]
    {U A : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hA : A.IsHermitian) :
    NormedSpace.exp (U * A * Uᴴ) = U * NormedSpace.exp A * Uᴴ := by
  have hU : U ∈ Matrix.unitaryGroup n ℂ := Matrix.mem_unitaryGroup_iff.mpr hU1
  let V : Matrix n n ℂ := hA.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  have hUV : U * V ∈ Matrix.unitaryGroup n ℂ := HeisenbergDyson.Entropy.unitary_mul hU hV
  have hA_eq : A = V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ :=
    HeisenbergDyson.Entropy.isHermitian_eq_conj_diagonal hA
  have hconj : U * A * Uᴴ =
      (U * V) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (U * V)ᴴ := by
    refine (congrArg (fun M => U * M * Uᴴ) hA_eq).trans ?_
    rw [Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  rw [hconj, HeisenbergDyson.Entropy.exp_conj_diagonal hUV, HeisenbergDyson.Entropy.exp_isHermitian hA,
    Matrix.conjTranspose_mul]
  simp only [mul_assoc, V]

private lemma exp_copies_hermitian {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (j : ℕ) {A : Observable X ℓ} (hA : A.IsHermitian) :
    NormedSpace.exp (copies j A) = tensorCopies (fun _ : Fin j => NormedSpace.exp A) := by
  let U : Observable X ℓ := hA.eigenvectorUnitary
  let d : (X → Fin (ℓ + 1)) → ℝ := hA.eigenvalues
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  let W : Observable (X × Fin j) ℓ := tensorCopies (fun _ : Fin j => U)
  have hW_unit : W ∈ Matrix.unitaryGroup (X × Fin j → Fin (ℓ + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [W]
    rw [tensorCopies_conjTranspose, tensorCopies_mul, ← tensorCopies_one]
    congr 1; funext _; exact hU1
  have hterm : ∀ c : Fin j, placed (fun x : X => (x, c)) A =
      W * placed (fun x : X => (x, c)) (Matrix.diagonal (fun ξ => (d ξ : ℂ))) * Wᴴ := by
    intro c
    dsimp only [W]
    rw [placed_copy_eq_tensorCopies, placed_copy_eq_tensorCopies, tensorCopies_conjTranspose,
      tensorCopies_mul, tensorCopies_mul]
    congr 1; funext b
    by_cases hbc : b = c
    · subst hbc
      simp [Function.update]
      exact HeisenbergDyson.Entropy.isHermitian_eq_conj_diagonal hA
    · simp [Function.update, hbc, hU1]
  have hdiag_sum : ∑ c : Fin j, placed (fun x : X => (x, c)) (Matrix.diagonal (fun ξ => (d ξ : ℂ))) =
      Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) =>
        ((∑ c : Fin j, d (fun x => σ (x, c)) : ℝ) : ℂ)) := by
    simp_rw [placed_copy_diagonal]
    ext σ τ
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst h; simp only [↓reduceIte, Complex.ofReal_sum]
    · simp [h]
  have hcopies : copies j A =
      W * Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) =>
        ((∑ c : Fin j, d (fun x => σ (x, c)) : ℝ) : ℂ)) * Wᴴ := by
    dsimp only [copies]
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_mul, ← Finset.mul_sum, hdiag_sum]
  rw [hcopies, HeisenbergDyson.Entropy.exp_conj_diagonal hW_unit]
  have hexp_diag : Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) =>
        (Real.exp (∑ c : Fin j, d (fun x => σ (x, c))) : ℂ)) =
      tensorCopies (fun _ : Fin j => Matrix.diagonal (fun ξ => (Real.exp (d ξ) : ℂ))) := by
    rw [tensorCopies_diagonal]
    congr 1; funext σ
    rw [Real.exp_sum, Complex.ofReal_prod]
  rw [hexp_diag]
  dsimp only [W]
  rw [tensorCopies_conjTranspose, tensorCopies_mul, tensorCopies_mul]
  congr 1; funext _
  exact (HeisenbergDyson.Entropy.exp_isHermitian hA).symm

private lemma blockOp_one {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ} (a a' : Fin j) :
    blockOp (X := X) (ℓ := ℓ) a a' (fun _ => 1) = 1 := by
  ext σ τ
  simp only [blockOp, Matrix.one_apply]
  by_cases h : ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => τ (x, c))
  · rw [if_pos h]
    by_cases ha : (fun x => σ (x, a)) = (fun x => τ (x, a))
    · have hst : σ = τ := by
        funext ⟨x, c⟩
        by_cases hca : c = a
        · subst hca; exact congr_fun ha x
        · exact congr_fun (h c hca) x
      rw [if_pos ha, if_pos hst]
    · have hst : σ ≠ τ := fun heq => ha (by rw [heq])
      rw [if_neg ha, if_neg hst]
  · have hst : σ ≠ τ := fun heq => h fun c _ => by rw [heq]
    rw [if_neg h, if_neg hst]

private lemma blockOp_conjTranspose {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a')
    (D : (X → Fin (ℓ + 1)) → Observable X ℓ) :
    (blockOp a a' D)ᴴ = blockOp a a' (fun η => (D η)ᴴ) := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, blockOp]
  by_cases h : ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => τ (x, c))
  · have h' : ∀ c, c ≠ a → (fun x => τ (x, c)) = (fun x => σ (x, c)) := fun c hc => (h c hc).symm
    have ha' : (fun x => τ (x, a')) = (fun x => σ (x, a')) := h' a' haa'.symm
    rw [if_pos h, if_pos h', ha']
  · have h' : ¬ ∀ c, c ≠ a → (fun x => τ (x, c)) = (fun x => σ (x, c)) :=
      fun h2 => h fun c hc => (h2 c hc).symm
    rw [if_neg h, if_neg h', star_zero]

private lemma blockOp_diagonal {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    (a a' : Fin j) (d : (X → Fin (ℓ + 1)) → (X → Fin (ℓ + 1)) → ℂ) :
    blockOp a a' (fun η => Matrix.diagonal (d η)) =
      Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) =>
        d (fun x => σ (x, a')) (fun x => σ (x, a))) := by
  ext σ τ
  simp only [blockOp, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg h]
    by_cases h1 : ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => τ (x, c))
    · have ha : (fun x => σ (x, a)) ≠ (fun x => τ (x, a)) := by
        intro ha; apply h; funext ⟨x, c⟩
        by_cases hca : c = a
        · subst hca; exact congr_fun ha x
        · exact congr_fun (h1 c hca) x
      rw [if_pos h1, if_neg ha]
    · rw [if_neg h1]

private lemma blockOp_mul {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a')
    (D₁ D₂ : (X → Fin (ℓ + 1)) → Observable X ℓ) :
    blockOp a a' D₁ * blockOp a a' D₂ = blockOp a a' (fun η => D₁ η * D₂ η) := by
  ext σ τ
  rw [Matrix.mul_apply]
  dsimp only [blockOp]
  by_cases h : ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => τ (x, c))
  · rw [if_pos h, ← Equiv.sum_comp (copiesEquiv X j ℓ).symm]
    have hsum : (∑ μ : Fin j → (X → Fin (ℓ + 1)),
        (if ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => (copiesEquiv X j ℓ).symm μ (x, c)) then
          D₁ (fun x => σ (x, a')) (fun x => σ (x, a)) (fun x => (copiesEquiv X j ℓ).symm μ (x, a)) else 0) *
        (if ∀ c, c ≠ a → (fun x => (copiesEquiv X j ℓ).symm μ (x, c)) = (fun x => τ (x, c)) then
          D₂ (fun x => (copiesEquiv X j ℓ).symm μ (x, a'))
            (fun x => (copiesEquiv X j ℓ).symm μ (x, a)) (fun x => τ (x, a)) else 0)) =
        ∑ μ : Fin j → (X → Fin (ℓ + 1)),
          if ∀ c, c ≠ a → μ c = (fun x => σ (x, c)) then
            D₁ (fun x => σ (x, a')) (fun x => σ (x, a)) (μ a) *
              D₂ (fun x => σ (x, a')) (μ a) (fun x => τ (x, a)) else 0 := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      change (if ∀ c, c ≠ a → (fun x => σ (x, c)) = μ c then
          D₁ (fun x => σ (x, a')) (fun x => σ (x, a)) (μ a) else 0) *
        (if ∀ c, c ≠ a → μ c = (fun x => τ (x, c)) then
          D₂ (μ a') (μ a) (fun x => τ (x, a)) else 0) = _
      by_cases hμ : ∀ c, c ≠ a → μ c = (fun x => σ (x, c))
      · have hμ1 : ∀ c, c ≠ a → (fun x => σ (x, c)) = μ c := fun c hc => (hμ c hc).symm
        have hμ2 : ∀ c, c ≠ a → μ c = (fun x => τ (x, c)) := fun c hc => (hμ c hc).trans (h c hc)
        have hμa' : μ a' = (fun x => σ (x, a')) := hμ a' haa'.symm
        rw [if_pos hμ1, if_pos hμ2, if_pos hμ, hμa']
      · have hμ1 : ¬ ∀ c, c ≠ a → (fun x => σ (x, c)) = μ c :=
          fun h1 => hμ fun c hc => (h1 c hc).symm
        rw [if_neg hμ1, if_neg hμ, zero_mul]
    rw [hsum]
    refine (sum_ite_update a (fun c x => σ (x, c)) (fun μ =>
      D₁ (fun x => σ (x, a')) (fun x => σ (x, a)) (μ a) *
        D₂ (fun x => σ (x, a')) (μ a) (fun x => τ (x, a)))).trans ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [Function.update]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases h1 : ∀ c, c ≠ a → (fun x => σ (x, c)) = (fun x => μ (x, c))
    · have h2 : ¬ ∀ c, c ≠ a → (fun x => μ (x, c)) = (fun x => τ (x, c)) :=
        fun h2 => h fun c hc => (h1 c hc).trans (h2 c hc)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma exp_blockOp_hermitian {X : Type} [Fintype X] [DecidableEq X] {ℓ j : ℕ}
    {a a' : Fin j} (haa' : a ≠ a')
    (D : (X → Fin (ℓ + 1)) → Observable X ℓ) (hD : ∀ η, (D η).IsHermitian) :
    NormedSpace.exp (blockOp a a' D) = blockOp a a' (fun η => NormedSpace.exp (D η)) := by
  let U : (X → Fin (ℓ + 1)) → Observable X ℓ := fun η => (hD η).eigenvectorUnitary
  let d : (X → Fin (ℓ + 1)) → (X → Fin (ℓ + 1)) → ℝ := fun η => (hD η).eigenvalues
  let BU : Observable (X × Fin j) ℓ := blockOp a a' U
  have hBU : BU ∈ Matrix.unitaryGroup (X × Fin j → Fin (ℓ + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [BU]
    rw [blockOp_conjTranspose haa', blockOp_mul haa', ← blockOp_one a a']
    congr 1; funext η
    exact Matrix.mem_unitaryGroup_iff.mp (hD η).eigenvectorUnitary.2
  have hDeq : blockOp a a' D =
      BU * Matrix.diagonal (fun σ : X × Fin j → Fin (ℓ + 1) =>
        (d (fun x => σ (x, a')) (fun x => σ (x, a)) : ℂ)) * BUᴴ := by
    dsimp only [BU]
    rw [← blockOp_diagonal a a' (fun η ξ => (d η ξ : ℂ)), blockOp_conjTranspose haa',
      blockOp_mul haa', blockOp_mul haa']
    congr 1; funext η
    exact HeisenbergDyson.Entropy.isHermitian_eq_conj_diagonal (hD η)
  rw [hDeq, HeisenbergDyson.Entropy.exp_conj_diagonal hBU]
  dsimp only [BU]
  rw [← blockOp_diagonal a a' (fun η ξ => (Real.exp (d η ξ) : ℂ)), blockOp_conjTranspose haa',
    blockOp_mul haa', blockOp_mul haa']
  congr 1; funext η
  exact (HeisenbergDyson.Entropy.exp_isHermitian (hD η)).symm

private lemma exists_spin_diag (X : Type) [Fintype X] [DecidableEq X] (ℓ : ℕ) (i : Fin 3) :
    ∃ V : Observable X ℓ, V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      ∀ x : X, V * atSite x (spinMatrix ℓ i) * Vᴴ = atSite x (spin3 ℓ) := by
  rcases exists_axes X ℓ with ⟨U, hU1_raw, hU2_raw, hU3_raw, _⟩
  have hU1 : U * Uᴴ = 1 := by convert hU1_raw
  have hU2 : Uᴴ * U = 1 := by convert hU2_raw
  have hU3 : ∀ (x : X) (a : Fin 3), U * atSite x (spinMatrix ℓ (a + 1)) * Uᴴ =
      atSite x (spinMatrix ℓ a) := fun x a => by convert hU3_raw x a
  fin_cases i
  · refine ⟨U, hU1, hU2, fun x => ?_⟩
    have h := hU3 x 2
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    rw [h21] at h
    change U * atSite x (spinMatrix ℓ 0) * Uᴴ = atSite x (spin3 ℓ)
    rw [h]
    simp [spinMatrix]
  · refine ⟨Uᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hU2,
        by rw [Matrix.conjTranspose_conjTranspose]; exact hU1, fun x => ?_⟩
    have h := hU3 x 1
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h11] at h
    change Uᴴ * atSite x (spinMatrix ℓ 1) * Uᴴᴴ = atSite x (spin3 ℓ)
    rw [Matrix.conjTranspose_conjTranspose, ← h]
    calc Uᴴ * (U * atSite x (spinMatrix ℓ 2) * Uᴴ) * U
        = (Uᴴ * U) * atSite x (spinMatrix ℓ 2) * (Uᴴ * U) := by simp only [mul_assoc]
      _ = atSite x (spinMatrix ℓ 2) := by rw [hU2, one_mul, mul_one]
      _ = atSite x (spin3 ℓ) := by simp [spinMatrix]
  · exact ⟨1, by simp, by simp, fun x => by
      change 1 * atSite x (spinMatrix ℓ 2) * 1ᴴ = _
      simp [spinMatrix]⟩

private lemma spinField_eq_weightedSpin {k L : ℕ} [NeZero L] (ℓ : ℕ) (i : Fin 3)
    (f : TorusSite (k + 1) L → ℝ) :
    spinField ℓ i (fun x => (f x : ℂ)) = weightedSpin ℓ L i f := by
  unfold spinField weightedSpin
  rfl

/-! ### Geometric partition into cells and interior sites (Step 4) -/

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow_real hx0 hx1 n
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    have halg : (1 - (n : ℝ) * x) * (1 - x) = 1 - ((n : ℝ) + 1) * x + (n : ℝ) * x ^ 2 := by ring
    rw [pow_succ]
    push_cast
    linarith

private lemma move_zero_eq {d L : ℕ} (w : Fin d → ℤ) :
    move (0 : TorusSite d L) w = fun j => (w j : ZMod L) := by
  funext j
  simp [move]

private def partLo (R t : ℕ) : ℤ := (t : ℤ) * (R : ℤ)

private def partHi (L R t : ℕ) : ℤ :=
  if t + 1 < L / R then ((t : ℤ) + 1) * (R : ℤ) - 1 else (L : ℤ) - 1

private lemma partLo_nonneg (R t : ℕ) : 0 ≤ partLo R t := by
  dsimp only [partLo]
  exact mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg R)

private lemma partHi_lt {L R : ℕ} (hRpos : 1 ≤ R) (hRL : R ≤ L) (t : Fin (L / R)) :
    partHi L R t.val < (L : ℤ) := by
  dsimp only [partHi]
  split_ifs with h
  · have h1 : (t.val + 1) * R ≤ (L / R) * R := Nat.mul_le_mul_right R (by omega)
    have h2 : (L / R) * R ≤ L := Nat.div_mul_le_self L R
    have h3 : (((t.val + 1) * R : ℕ) : ℤ) ≤ (L : ℤ) := Int.ofNat_le.mpr (h1.trans h2)
    push_cast at h3
    linarith
  · linarith

private lemma part_len_bounds {L R : ℕ} (hRpos : 1 ≤ R) (hRL : R ≤ L) (t : Fin (L / R)) :
    (R : ℤ) ≤ partHi L R t.val - partLo R t.val + 1 ∧
      partHi L R t.val - partLo R t.val + 1 ≤ 2 * (R : ℤ) := by
  dsimp only [partHi, partLo]
  split_ifs with h
  · have hR0 : (0 : ℤ) ≤ (R : ℤ) := Nat.cast_nonneg R
    constructor <;> linarith
  · have ht : t.val + 1 = L / R := by omega
    have hdm : R * (L / R) + L % R = L := Nat.div_add_mod L R
    have hml : L % R < R := Nat.mod_lt L (by omega)
    have hdm_z : (R : ℤ) * ((L / R : ℕ) : ℤ) + (L % R : ℤ) = (L : ℤ) := by
      exact_mod_cast hdm
    have ht_z : (t.val : ℤ) + 1 = ((L / R : ℕ) : ℤ) := by exact_mod_cast ht
    have hml_z : (L % R : ℤ) < (R : ℤ) := by exact_mod_cast hml
    have hmod0 : (0 : ℤ) ≤ (L % R : ℤ) := Nat.cast_nonneg _
    have hlen : (L : ℤ) - 1 - (t.val : ℤ) * (R : ℤ) + 1 = (R : ℤ) + (L % R : ℤ) := by
      have hL : (L : ℤ) = (R : ℤ) * ((t.val : ℤ) + 1) + (L % R : ℤ) := by rw [ht_z]; exact hdm_z.symm
      linear_combination hL
    rw [hlen]
    exact ⟨by linarith, by linarith⟩

private lemma part_cover_1d {L R : ℕ} (hRpos : 1 ≤ R) (hRL : R ≤ L) {n : ℕ} (hn : n < L) :
    ∃! t : Fin (L / R), partLo R t.val ≤ (n : ℤ) ∧ (n : ℤ) ≤ partHi L R t.val := by
  have hq : 1 ≤ L / R := Nat.div_pos hRL (by omega)
  let t₀ : ℕ := min (n / R) (L / R - 1)
  have ht₀_lt : t₀ < L / R := by omega
  refine ⟨⟨t₀, ht₀_lt⟩, ?_, ?_⟩
  · have hdm : R * (n / R) + n % R = n := Nat.div_add_mod n R
    have hml : n % R < R := Nat.mod_lt n (by omega)
    have hdm_z : (R : ℤ) * ((n / R : ℕ) : ℤ) + (n % R : ℤ) = (n : ℤ) := by exact_mod_cast hdm
    have hml_z : (n % R : ℤ) < (R : ℤ) := by exact_mod_cast hml
    have hmod0 : (0 : ℤ) ≤ (n % R : ℤ) := Nat.cast_nonneg _
    dsimp only [partLo, partHi]
    by_cases hlt : n / R < L / R - 1
    · have ht₀ : t₀ = n / R := Nat.min_eq_left (by omega)
      have hcond : t₀ + 1 < L / R := by omega
      rw [if_pos hcond, ht₀]
      exact ⟨by linarith, by linarith⟩
    · have ht₀ : t₀ = L / R - 1 := Nat.min_eq_right (by omega)
      have hcond : ¬ (t₀ + 1 < L / R) := by omega
      rw [if_neg hcond, ht₀]
      have hle : (L / R - 1) * R ≤ (n / R) * R := Nat.mul_le_mul_right R (by omega)
      have hle_z : ((L / R - 1 : ℕ) : ℤ) * (R : ℤ) ≤ ((n / R : ℕ) : ℤ) * (R : ℤ) := by
        exact_mod_cast hle
      have hn_z : (n : ℤ) ≤ (L : ℤ) - 1 := by omega
      exact ⟨by linarith, hn_z⟩
  · rintro t ⟨hlo, hhi⟩
    ext
    dsimp only
    have h1 : ∀ t₁ t₂ : Fin (L / R),
        partLo R t₁.val ≤ (n : ℤ) → (n : ℤ) ≤ partHi L R t₁.val →
        partLo R t₂.val ≤ (n : ℤ) → (n : ℤ) ≤ partHi L R t₂.val →
        ¬ (t₁.val < t₂.val) := by
      intro t₁ t₂ _ hhi₁ hlo₂ _ hlt
      have hcond : t₁.val + 1 < L / R := by omega
      dsimp only [partHi] at hhi₁
      rw [if_pos hcond] at hhi₁
      dsimp only [partLo] at hlo₂
      have hstep : (t₁.val + 1) * R ≤ t₂.val * R := Nat.mul_le_mul_right R (by omega)
      have hstep_z : (((t₁.val : ℤ) + 1) * (R : ℤ)) ≤ (t₂.val : ℤ) * (R : ℤ) := by
        exact_mod_cast hstep
      linarith
    have h0_mem : partLo R t₀ ≤ (n : ℤ) ∧ (n : ℤ) ≤ partHi L R t₀ := by
      have hdm : R * (n / R) + n % R = n := Nat.div_add_mod n R
      have hml : n % R < R := Nat.mod_lt n (by omega)
      have hdm_z : (R : ℤ) * ((n / R : ℕ) : ℤ) + (n % R : ℤ) = (n : ℤ) := by exact_mod_cast hdm
      have hml_z : (n % R : ℤ) < (R : ℤ) := by exact_mod_cast hml
      have hmod0 : (0 : ℤ) ≤ (n % R : ℤ) := Nat.cast_nonneg _
      dsimp only [partLo, partHi]
      by_cases hlt : n / R < L / R - 1
      · have ht₀ : t₀ = n / R := Nat.min_eq_left (by omega)
        rw [if_pos (by omega), ht₀]
        exact ⟨by linarith, by linarith⟩
      · have ht₀ : t₀ = L / R - 1 := Nat.min_eq_right (by omega)
        rw [if_neg (by omega), ht₀]
        have hle : (L / R - 1) * R ≤ (n / R) * R := Nat.mul_le_mul_right R (by omega)
        have hle_z : ((L / R - 1 : ℕ) : ℤ) * (R : ℤ) ≤ ((n / R : ℕ) : ℤ) * (R : ℤ) := by
          exact_mod_cast hle
        exact ⟨by linarith, by omega⟩
    have hn1 : ¬ t.val < t₀ := h1 t ⟨t₀, ht₀_lt⟩ hlo hhi h0_mem.1 h0_mem.2
    have hn2 : ¬ t₀ < t.val := h1 ⟨t₀, ht₀_lt⟩ t h0_mem.1 h0_mem.2 hlo hhi
    exact le_antisymm (not_lt.1 hn2) (not_lt.1 hn1)

private lemma int_eq_of_zmod_eq {L : ℕ} [NeZero L] {w₁ w₂ : ℤ}
    (h₁0 : 0 ≤ w₁) (h₁L : w₁ < L) (h₂0 : 0 ≤ w₂) (h₂L : w₂ < L)
    (heq : (w₁ : ZMod L) = (w₂ : ZMod L)) : w₁ = w₂ := by
  have h1 : (w₁.toNat : ℤ) = w₁ := Int.toNat_of_nonneg h₁0
  have h2 : (w₂.toNat : ℤ) = w₂ := Int.toNat_of_nonneg h₂0
  have h1lt : w₁.toNat < L := by omega
  have h2lt : w₂.toNat < L := by omega
  have hz : (w₁.toNat : ZMod L) = (w₂.toNat : ZMod L) := by
    have e1 : (w₁.toNat : ZMod L) = (w₁ : ZMod L) := by rw [← Int.cast_natCast, h1]
    have e2 : (w₂.toNat : ZMod L) = (w₂ : ZMod L) := by rw [← Int.cast_natCast, h2]
    rw [e1, e2, heq]
  have hv := congr_arg ZMod.val hz
  rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
  omega

private lemma exists_cells_interior {d L R : ℕ} [NeZero L] (hd : 1 ≤ d) (hRL : R ≤ L)
    (S : Finset (Fin d → ℤ)) (n₀ : ℕ)
    (hS : ∀ u ∈ S, ∀ m, -(n₀ : ℤ) ≤ u m ∧ u m ≤ n₀)
    (hR : 4 * d * (2 * n₀ + 1) ≤ R) :
    ∃ (cells : Cells d L R) (T : Finset (TorusSite d L)),
      (L : ℝ) ^ d ≤ 2 * (T.card : ℝ) ∧
      ∀ y ∈ T, ∀ c : Fin cells.card,
        (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∈ cells.sites c) ∨
        (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∉ cells.sites c) := by
  have hRpos : 1 ≤ R := by
    have h4 : 4 * 1 * 1 ≤ 4 * d * (2 * n₀ + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) (by omega)
    omega
  let q : ℕ := L / R
  let e : (Fin d → Fin q) ≃ Fin (Fintype.card (Fin d → Fin q)) :=
    Fintype.equivFin (Fin d → Fin q)
  let cells : Cells d L R :=
    { card := Fintype.card (Fin d → Fin q)
      lo := fun c j => partLo R (e.symm c j).val
      hi := fun c j => partHi L R (e.symm c j).val
      side := fun c j => by
        have hb := part_len_bounds hRpos hRL (e.symm c j)
        exact ⟨by linarith, by linarith, by linarith⟩
      cover := fun x => by
        have h1d : ∀ j : Fin d, ∃! t : Fin q,
            partLo R t.val ≤ ((x j).val : ℤ) ∧ ((x j).val : ℤ) ≤ partHi L R t.val :=
          fun j => part_cover_1d hRpos hRL (ZMod.val_lt (x j))
        let t : Fin d → Fin q := fun j => (h1d j).choose
        let w : Fin d → ℤ := fun j => ((x j).val : ℤ)
        refine ⟨(e t, w), ⟨?_, ?_⟩, ?_⟩
        · simp only [HeisenbergDyson.Holes.box, Fintype.mem_piFinset, Finset.mem_Icc,
            Nat.cast_zero, sub_zero, add_zero, Equiv.symm_apply_apply]
          intro j
          have ht := (h1d j).choose_spec.1
          exact ⟨ht.1, ht.2⟩
        · rw [move_zero_eq]
          funext j
          dsimp only [w]
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        · rintro ⟨c', w'⟩ ⟨hw'_box, hw'_move⟩
          rw [move_zero_eq] at hw'_move
          simp only [HeisenbergDyson.Holes.box, Fintype.mem_piFinset, Finset.mem_Icc,
            Nat.cast_zero, sub_zero, add_zero] at hw'_box
          have hw'_eq : w' = w := by
            funext j
            have hlo0 : 0 ≤ partLo R (e.symm c' j).val := partLo_nonneg R (e.symm c' j).val
            have hhiL : partHi L R (e.symm c' j).val < L := partHi_lt hRpos hRL (e.symm c' j)
            have hj := hw'_box j
            have hzj : (w' j : ZMod L) = (w j : ZMod L) := by
              have h1 := congr_fun hw'_move j
              dsimp only [w]
              rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
            exact int_eq_of_zmod_eq (by linarith) (by linarith) (Nat.cast_nonneg _)
              (Nat.cast_lt.mpr (ZMod.val_lt (x j))) hzj
          subst hw'_eq
          have ht_eq : e.symm c' = t := by
            funext j
            have hj := hw'_box j
            exact (h1d j).choose_spec.2 (e.symm c' j) ⟨hj.1, hj.2⟩
          have hc'_eq : c' = e t := by
            rw [← ht_eq, Equiv.apply_symm_apply]
          subst hc'_eq
          rfl }
  let intBox : Fin cells.card → Finset (Fin d → ℤ) := fun c =>
    Fintype.piFinset fun j => Finset.Icc (cells.lo c j + (n₀ : ℤ)) (cells.hi c j - (n₀ : ℤ))
  let T : Finset (TorusSite d L) :=
    Finset.univ.biUnion fun c => (intBox c).image (move 0)
  have hint_sub : ∀ c, intBox c ⊆ HeisenbergDyson.Holes.box (cells.lo c) (cells.hi c) 0 := by
    intro c w hw
    simp only [intBox, HeisenbergDyson.Holes.box, Fintype.mem_piFinset, Finset.mem_Icc,
      Nat.cast_zero, sub_zero, add_zero] at hw ⊢
    intro j
    exact ⟨by linarith [(hw j).1], by linarith [(hw j).2]⟩
  have hsites_disj : ∀ c₁ c₂ : Fin cells.card, c₁ ≠ c₂ →
      Disjoint (cells.sites c₁) (cells.sites c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨w₂, hw₂, hmove⟩
    have hcov := cells.cover (move 0 w₁)
    have h1 : (c₁, w₁) = hcov.choose := hcov.choose_spec.2 (c₁, w₁) ⟨hw₁, rfl⟩
    have h2 : (c₂, w₂) = hcov.choose := hcov.choose_spec.2 (c₂, w₂) ⟨hw₂, hmove⟩
    exact hne (congr_arg Prod.fst (h1.trans h2.symm))
  have hinj : ∀ c, Set.InjOn (move (0 : TorusSite d L))
      (HeisenbergDyson.Holes.box (cells.lo c) (cells.hi c) 0) := by
    intro c w₁ hw₁ w₂ hw₂ hmove
    have hcov := cells.cover (move 0 w₁)
    have h1 : (c, w₁) = hcov.choose := hcov.choose_spec.2 (c, w₁) ⟨hw₁, rfl⟩
    have h2 : (c, w₂) = hcov.choose := hcov.choose_spec.2 (c, w₂) ⟨hw₂, hmove.symm⟩
    exact congr_arg Prod.snd (h1.trans h2.symm)
  have hcard_Icc : ∀ a b : ℤ, a ≤ b → ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    intro a b hab
    rw [Int.card_Icc]
    have h1 : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
    have h2 : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := congr_arg Int.cast h1
    push_cast at h2
    linarith
  have hcell_card : ∀ c : Fin cells.card,
      ((HeisenbergDyson.Holes.box (cells.lo c) (cells.hi c) 0).card : ℝ) ≤ 2 * ((intBox c).card : ℝ) := by
    intro c
    have hbox_card : ((HeisenbergDyson.Holes.box (cells.lo c) (cells.hi c) 0).card : ℝ) =
        ∏ j : Fin d, ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1) := by
      simp only [HeisenbergDyson.Holes.box, Nat.cast_zero, sub_zero, add_zero, Fintype.card_piFinset,
        Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact hcard_Icc (cells.lo c j) (cells.hi c j) (cells.side c j).1
    have hint_card : ((intBox c).card : ℝ) =
        ∏ j : Fin d, ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1 - 2 * (n₀ : ℝ)) := by
      simp only [intBox, Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hlen := (part_len_bounds hRpos hRL (e.symm c j)).1
      have hlo_hi : cells.lo c j + (n₀ : ℤ) ≤ cells.hi c j - (n₀ : ℤ) := by
        dsimp only [cells]
        have h2n : 2 * n₀ + 1 ≤ R := by
          have hmul : 1 * (2 * n₀ + 1) ≤ 4 * d * (2 * n₀ + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have h2n_z : 2 * (n₀ : ℤ) + 1 ≤ (R : ℤ) := by exact_mod_cast h2n
        linarith
      rw [hcard_Icc _ _ hlo_hi]
      push_cast
      ring
    let α : ℝ := 1 / (2 * (d : ℝ))
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by
      dsimp only [α]
      rw [div_le_one (by positivity)]
      have h1d : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - α) ^ d := by
      have h := one_sub_mul_le_pow_real hα0 hα1 d
      have hda : (d : ℝ) * α = 1 / 2 := by
        dsimp only [α]
        field_simp [hd_pos.ne']
      linarith
    have hlen_ge : ∀ j : Fin d, (R : ℝ) ≤ (cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1 := by
      intro j
      have hlen_z : (R : ℤ) ≤ cells.hi c j - cells.lo c j + 1 :=
        (part_len_bounds hRpos hRL (e.symm c j)).1
      have h1 : ((R : ℤ) : ℝ) ≤ ((cells.hi c j - cells.lo c j + 1 : ℤ) : ℝ) :=
        Int.cast_le.mpr hlen_z
      push_cast at h1
      exact h1
    have hprod_le :
        ∏ j : Fin d, ((1 - α) * ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1)) ≤
        ∏ j : Fin d, ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1 - 2 * (n₀ : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
      · exact mul_nonneg (sub_nonneg.mpr hα1) (by linarith [hlen_ge j, Nat.cast_nonneg (α := ℝ) R])
      · have h1r : ((4 * d * (2 * n₀ + 1) : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
        push_cast at h1r
        have hn0 : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg _
        have h4dn : 4 * (d : ℝ) * (n₀ : ℝ) ≤ (R : ℝ) := by nlinarith
        have h2n : 2 * (n₀ : ℝ) ≤ α * ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1) := by
          dsimp only [α]
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          nlinarith [hlen_ge j]
        linarith
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    rw [hbox_card, hint_card]
    have hbox_nn : 0 ≤ ∏ j : Fin d, ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1) :=
      Finset.prod_nonneg fun j _ => by linarith [hlen_ge j, Nat.cast_nonneg (α := ℝ) R]
    have hhalf : (1 / 2 : ℝ) * ∏ j : Fin d, ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1) ≤
        (1 - α) ^ d * ∏ j : Fin d, ((cells.hi c j : ℝ) - (cells.lo c j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hbern hbox_nn
    linarith
  have hT_card_eq : T.card = ∑ c : Fin cells.card, (intBox c).card := by
    dsimp only [T]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.card_image_of_injOn ((hinj c).mono (hint_sub c))
    · intro c₁ _ c₂ _ hne
      exact Disjoint.mono (Finset.image_subset_image (hint_sub c₁))
        (Finset.image_subset_image (hint_sub c₂)) (hsites_disj c₁ c₂ hne)
  refine ⟨cells, T, ?_, ?_⟩
  · calc (L : ℝ) ^ d
        = ∑ c : Fin cells.card, ((cells.sites c).card : ℝ) := cells.sum_card.symm
      _ = ∑ c : Fin cells.card, ((HeisenbergDyson.Holes.box (cells.lo c) (cells.hi c) 0).card : ℝ) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Cells.sites, Finset.card_image_of_injOn (hinj c)]
      _ ≤ ∑ c : Fin cells.card, (2 * ((intBox c).card : ℝ)) :=
            Finset.sum_le_sum fun c _ => hcell_card c
      _ = 2 * ∑ c : Fin cells.card, ((intBox c).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = 2 * (T.card : ℝ) := by
            congr 1
            rw [hT_card_eq, Nat.cast_sum]
  · intro y hy c
    rcases Finset.mem_biUnion.mp hy with ⟨c₀, _, hyc₀⟩
    rcases Finset.mem_image.mp hyc₀ with ⟨w, hw, rfl⟩
    have hshift_in : ∀ u ∈ S, move 0 w + (fun m => (u m : ZMod L)) ∈ cells.sites c₀ := by
      intro u hu
      have hwu_box : w + u ∈ HeisenbergDyson.Holes.box (cells.lo c₀) (cells.hi c₀) 0 := by
        simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc] at hw
        simp only [HeisenbergDyson.Holes.box, Fintype.mem_piFinset, Finset.mem_Icc,
          Nat.cast_zero, sub_zero, add_zero]
        intro m
        have h1 := hw m
        have h2 := hS u hu m
        change cells.lo c₀ m ≤ w m + u m ∧ w m + u m ≤ cells.hi c₀ m
        exact ⟨by linarith, by linarith⟩
      have hmove_add : move (0 : TorusSite d L) (w + u) =
          move (0 : TorusSite d L) w + (fun m => (u m : ZMod L)) := by
        rw [move_zero_eq, move_zero_eq]
        funext m
        change ((w m + u m : ℤ) : ZMod L) = (w m : ZMod L) + (u m : ZMod L)
        rw [Int.cast_add]
      rw [← hmove_add]
      exact Finset.mem_image_of_mem (move 0) hwu_box
    by_cases hcc : c = c₀
    · subst hcc
      exact Or.inl hshift_in
    · refine Or.inr fun u hu hmem => ?_
      exact Finset.disjoint_left.mp (hsites_disj c₀ c (Ne.symm hcc)) (hshift_in u hu) hmem

/-! ### Step 5: One-shift trace bound -/

private lemma one_shift_bound {k L R : ℕ} [NeZero L] (C : FiniteRangeCoupling (k + 1))
    (β K κ : ℝ) (i : Fin 3) (S : Finset (Fin (k + 1) → ℤ)) (g g' : (Fin (k + 1) → ℤ) → ℝ)
    (hg : ∑ u ∈ S, g u = 0)
    (cells : Cells (k + 1) L R) (T : Finset (TorusSite (k + 1) L))
    (hT_cell : ∀ y ∈ T, ∀ c : Fin cells.card,
      (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∈ cells.sites c) ∨
      (∀ u ∈ S, y + (fun m => (u m : ZMod L)) ∉ cells.sites c))
    (htilt : ∀ f : TorusSite (k + 1) L → ℝ, (∀ x, |f x| ≤ 1) →
      (∀ c, ∑ x ∈ cells.sites c, f x = 0) → ∀ s : ℝ,
      |s| ≤ κ * (R : ℝ) ^ (-(5 / 2 : ℝ)) * Real.log R →
      gibbsExpectation (torusHamiltonian C L) β 0
        (NormedSpace.exp ((s : ℂ) • weightedSpin C.S_twice L i f)) ≤
          Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)))
    (j : ℕ) (a a' : Fin j) (haa' : a ≠ a')
    (A₁ u' : ℝ) (hA₁_pos : 0 < A₁)
    (hA₁_ge : ((C.S_twice : ℝ) / 2) * (∑ u ∈ S, |g u|) * (∑ u ∈ S, |g' u|) ≤ A₁)
    (hu' : |u'| * A₁ ≤ κ * (R : ℝ) ^ (-(5 / 2 : ℝ)) * Real.log R) :
    (NormedSpace.exp (copies j (-(β : ℂ) • torusHamiltonian C L)) *
      NormedSpace.exp ((u' : ℂ) • ∑ y ∈ T,
        spinField C.S_twice i (siteCoef S g y a) *
          spinField C.S_twice i (siteCoef S g' y a'))).trace.re ≤
      Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) *
        (NormedSpace.exp (copies j (-(β : ℂ) • torusHamiltonian C L))).trace.re := by
  haveI : Nonempty (TorusSite (k + 1) L → Fin (C.S_twice + 1)) := ⟨fun _ => 0⟩
  let H := torusHamiltonian C L
  let G₀ := NormedSpace.exp (-(β : ℂ) • H)
  have hβH : (-(β : ℂ) • H).IsHermitian := by
    rw [show -(β : ℂ) = ((-β : ℝ) : ℂ) by simp]
    exact isHermitian_real_smul (-β) (torusHamiltonian_isHermitian C L)
  rcases exp_hermitian_props hβH with ⟨hG₀_pos, hG₀_im, hG₀_diag, hG₀_prod_im⟩
  rcases exists_spin_diag (TorusSite (k + 1) L) C.S_twice i with ⟨V, hV1, hV2, hV3⟩
  let W : Observable (TorusSite (k + 1) L × Fin j) C.S_twice :=
    placed (fun x => (x, a')) V
  have hW_eq : W = tensorCopies (Function.update (fun _ => 1) a' V) :=
    placed_copy_eq_tensorCopies a' V
  have hWh_eq : Wᴴ = tensorCopies (Function.update (fun _ => 1) a' Vᴴ) := by
    rw [hW_eq, tensorCopies_conjTranspose]
    congr 1
    funext c
    by_cases hc : c = a'
    · subst hc; simp [Function.update]
    · simp [Function.update, hc]
  have hW1 : W * Wᴴ = 1 := by
    rw [hWh_eq, hW_eq, tensorCopies_mul, ← tensorCopies_one]
    congr 1; funext c
    by_cases hc : c = a'
    · subst hc; simp [Function.update, hV1]
    · simp [Function.update, hc]
  have hW2 : Wᴴ * W = 1 := by
    rw [hWh_eq, hW_eq, tensorCopies_mul, ← tensorCopies_one]
    congr 1; funext c
    by_cases hc : c = a'
    · subst hc; simp [Function.update, hV2]
    · simp [Function.update, hc]
  let fη : (TorusSite (k + 1) L → Fin (C.S_twice + 1)) → TorusSite (k + 1) L → ℝ :=
    fun η x => effField S g g' T η x / A₁
  let D : (TorusSite (k + 1) L → Fin (C.S_twice + 1)) → Observable (TorusSite (k + 1) L) C.S_twice :=
    fun η => ((u' * A₁ : ℝ) : ℂ) • weightedSpin C.S_twice L i (fη η)
  have hD_herm : ∀ η, (D η).IsHermitian := by
    intro η
    dsimp only [D]
    rw [← spinField_eq_weightedSpin]
    exact isHermitian_real_smul (u' * A₁) (spinField_real_isHermitian C.S_twice i (fη η))
  have hOT_herm : ((u' : ℂ) • ∑ y ∈ T,
      spinField C.S_twice i (siteCoef S g y a) *
        spinField C.S_twice i (siteCoef S g' y a')).IsHermitian :=
    isHermitian_real_smul u' (isHermitian_sum T _ fun y _ =>
      cross_term_isHermitian C.S_twice i S g g' y haa')
  have hconj_G : W * NormedSpace.exp (copies j (-(β : ℂ) • H)) * Wᴴ =
      tensorCopies (Function.update (fun _ => G₀) a' (V * G₀ * Vᴴ)) := by
    rw [exp_copies_hermitian j hβH, hWh_eq, hW_eq, tensorCopies_mul, tensorCopies_mul]
    congr 1; funext c
    by_cases hc : c = a'
    · subst hc; simp [Function.update, G₀]
    · simp [Function.update, hc, G₀]
  have hconj_B : ∀ y : TorusSite (k + 1) L,
      V * spinField C.S_twice i (fun x => (singleCoef S g' y x : ℂ)) * Vᴴ =
        Matrix.diagonal (fun η => (betaCoef S g' y η : ℂ)) := by
    intro y
    dsimp only [spinField]
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ x : TorusSite (k + 1) L,
        V * ((singleCoef S g' y x : ℂ) • atSite x (spinMatrix C.S_twice i)) * Vᴴ =
        (singleCoef S g' y x : ℂ) •
          Matrix.diagonal (fun η : TorusSite (k + 1) L → Fin (C.S_twice + 1) =>
            ((((η x).val : ℝ) - (C.S_twice : ℝ) / 2 : ℝ) : ℂ)) := by
      intro x
      rw [mul_smul_comm, smul_mul_assoc, hV3 x, atSite_spin3_eq_diagonal]
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    ext σ τ
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, betaCoef]
    by_cases h : σ = τ
    · subst h
      simp only [↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul]
    · simp [h]
  have hconj_O : W * ((u' : ℂ) • ∑ y ∈ T,
      spinField C.S_twice i (siteCoef S g y a) *
        spinField C.S_twice i (siteCoef S g' y a')) * Wᴴ = blockOp a a' D := by
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ y ∈ T,
        W * (spinField C.S_twice i (siteCoef S g y a) *
          spinField C.S_twice i (siteCoef S g' y a')) * Wᴴ =
        blockOp a a' (fun η => (betaCoef S g' y η : ℂ) •
          spinField C.S_twice i (fun x => (singleCoef S g y x : ℂ))) := by
      intro y _
      rw [spinField_siteCoef_eq_placed, spinField_siteCoef_eq_placed,
        placed_copy_mul_of_ne haa', hWh_eq, hW_eq, tensorCopies_mul, tensorCopies_mul]
      have hupd : tensorCopies (fun c =>
          Function.update (fun _ => (1 : Observable (TorusSite (k + 1) L) C.S_twice)) a' V c *
          Function.update (Function.update (fun _ => (1 : Observable (TorusSite (k + 1) L) C.S_twice)) a
            (spinField C.S_twice i (fun x => (singleCoef S g y x : ℂ)))) a'
            (spinField C.S_twice i (fun x => (singleCoef S g' y x : ℂ))) c *
          Function.update (fun _ => (1 : Observable (TorusSite (k + 1) L) C.S_twice)) a' Vᴴ c) =
          placed (fun x => (x, a)) (spinField C.S_twice i (fun x => (singleCoef S g y x : ℂ))) *
            placed (fun x => (x, a')) (Matrix.diagonal (fun η => (betaCoef S g' y η : ℂ))) := by
        rw [placed_copy_mul_of_ne haa']
        congr 1; funext c
        by_cases hc' : c = a'
        · subst hc'
          simp [Function.update, haa'.symm, hconj_B y]
        · by_cases hc : c = a
          · subst hc; simp [Function.update, hc']
          · simp [Function.update, hc', hc]
      rw [hupd, placed_mul_placed_diagonal_eq_blockOp haa']
    rw [Finset.sum_congr rfl hterm, blockOp_sum, blockOp_smul]
    congr 1
    funext η
    dsimp only [D, fη]
    rw [← spinField_eq_weightedSpin]
    dsimp only [spinField]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    have hreal : ∑ y ∈ T, u' * betaCoef S g' y η * singleCoef S g y x =
        (u' * A₁) * (effField S g g' T η x / A₁) := by
      dsimp only [effField]
      have hmul_sum : ∑ y ∈ T, u' * betaCoef S g' y η * singleCoef S g y x =
          u' * ∑ y ∈ T, betaCoef S g' y η * singleCoef S g y x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hmul_sum]
      field_simp [hA₁_pos.ne'] <;> ring
    rw [← hreal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => by push_cast; ring
  have htrace_eq :
      (NormedSpace.exp (copies j (-(β : ℂ) • H)) *
        NormedSpace.exp ((u' : ℂ) • ∑ y ∈ T,
          spinField C.S_twice i (siteCoef S g y a) *
            spinField C.S_twice i (siteCoef S g' y a'))).trace =
      (∏ _c ∈ (Finset.univ.erase a).erase a', G₀.trace) *
        ∑ η : TorusSite (k + 1) L → Fin (C.S_twice + 1),
          (V * G₀ * Vᴴ) η η * (G₀ * NormedSpace.exp (D η)).trace := by
    let P := NormedSpace.exp (copies j (-(β : ℂ) • H))
    let Q := NormedSpace.exp ((u' : ℂ) • ∑ y ∈ T,
      spinField C.S_twice i (siteCoef S g y a) *
        spinField C.S_twice i (siteCoef S g' y a'))
    have hcyc : (P * Q).trace = ((W * P * Wᴴ) * (W * Q * Wᴴ)).trace := by
      have hmul : (W * P * Wᴴ) * (W * Q * Wᴴ) = W * (P * Q) * Wᴴ := by
        calc (W * P * Wᴴ) * (W * Q * Wᴴ)
            = W * P * (Wᴴ * W) * Q * Wᴴ := by simp only [mul_assoc]
          _ = W * (P * Q) * Wᴴ := by rw [hW2, mul_one]; simp only [mul_assoc]
      rw [hmul]
      symm
      calc (W * (P * Q) * Wᴴ).trace
          = (Wᴴ * (W * (P * Q))).trace := Matrix.trace_mul_comm _ Wᴴ
        _ = ((Wᴴ * W) * (P * Q)).trace := by rw [mul_assoc]
        _ = (P * Q).trace := by rw [hW2, one_mul]
    rw [hcyc]
    dsimp only [P, Q]
    rw [hconj_G, ← exp_conj_unitary_hermitian hW1 hOT_herm, hconj_O,
      exp_blockOp_hermitian haa' D hD_herm, trace_tensorCopies_mul_blockOp haa']
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hca' : c ≠ a' := (Finset.mem_erase.mp hc).1
      simp [Function.update, hca']
    · refine Finset.sum_congr rfl fun η _ => ?_
      simp [Function.update, haa']
  have hprod_re := complex_prod_of_im_zero ((Finset.univ.erase a).erase a') (fun _ => G₀.trace)
    (fun _ _ => hG₀_im)
  have hsum_im : (∑ η : TorusSite (k + 1) L → Fin (C.S_twice + 1),
      (V * G₀ * Vᴴ) η η * (G₀ * NormedSpace.exp (D η)).trace).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun η _ => ?_
    dsimp only [G₀]
    rw [Complex.mul_im, (hG₀_diag V hV1 η).1, hG₀_prod_im (D η) (hD_herm η)]
    ring
  have hsum_re : (∑ η : TorusSite (k + 1) L → Fin (C.S_twice + 1),
      (V * G₀ * Vᴴ) η η * (G₀ * NormedSpace.exp (D η)).trace).re =
      ∑ η : TorusSite (k + 1) L → Fin (C.S_twice + 1),
        ((V * G₀ * Vᴴ) η η).re * (G₀ * NormedSpace.exp (D η)).trace.re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp only [G₀]
    rw [Complex.mul_re, (hG₀_diag V hV1 η).1, hG₀_prod_im (D η) (hD_herm η)]
    ring
  have hlhs_re : (NormedSpace.exp (copies j (-(β : ℂ) • H)) *
      NormedSpace.exp ((u' : ℂ) • ∑ y ∈ T,
        spinField C.S_twice i (siteCoef S g y a) *
          spinField C.S_twice i (siteCoef S g' y a'))).trace.re =
      (G₀.trace.re) ^ ((Finset.univ.erase a).erase a').card *
        ∑ η : TorusSite (k + 1) L → Fin (C.S_twice + 1),
          ((V * G₀ * Vᴴ) η η).re * (G₀ * NormedSpace.exp (D η)).trace.re := by
    rw [htrace_eq, Complex.mul_re, hprod_re.2, hsum_im, mul_zero, sub_zero, hprod_re.1, hsum_re,
      Finset.prod_const]
  have htr_VGV : ∑ η : TorusSite (k + 1) L → Fin (C.S_twice + 1), ((V * G₀ * Vᴴ) η η).re =
      G₀.trace.re := by
    have htr : (V * G₀ * Vᴴ).trace = G₀.trace := by
      calc (V * G₀ * Vᴴ).trace = (Vᴴ * (V * G₀)).trace := Matrix.trace_mul_comm _ Vᴴ
        _ = ((Vᴴ * V) * G₀).trace := by rw [mul_assoc]
        _ = G₀.trace := by rw [hV2, one_mul]
    rw [← Complex.re_sum]
    exact congr_arg Complex.re htr
  have hη_bound : ∀ η : TorusSite (k + 1) L → Fin (C.S_twice + 1),
      (G₀ * NormedSpace.exp (D η)).trace.re ≤
        Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) * G₀.trace.re := by
    intro η
    dsimp only [G₀, D]
    rw [trace_mul_exp_eq_gibbsExpectation H _ β hG₀_im hG₀_pos.ne']
    refine mul_le_mul_of_nonneg_right ?_ hG₀_pos.le
    refine htilt (fη η) ?_ ?_ (u' * A₁) ?_
    · intro x
      dsimp only [fη]
      rw [abs_div, abs_of_pos hA₁_pos, div_le_one hA₁_pos]
      exact (abs_effField_le S g g' T η x).trans hA₁_ge
    · intro c
      dsimp only [fη]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, sum_effField_cell S g g' hg T (cells.sites c)
        (fun y hy => hT_cell y hy c) η, zero_mul]
    · rwa [abs_mul, abs_of_pos hA₁_pos]
  have hrhs_re : (NormedSpace.exp (copies j (-(β : ℂ) • H))).trace.re = (G₀.trace.re) ^ j := by
    rw [exp_copies_hermitian j hβH, tensorCopies_trace]
    have hp := complex_prod_of_im_zero (Finset.univ : Finset (Fin j)) (fun _ => G₀.trace)
      (fun _ _ => hG₀_im)
    dsimp only [G₀] at hp ⊢
    rw [hp.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_add2 : ((Finset.univ.erase a).erase a').card + 2 = j := by
    have ha'_mem : a' ∈ (Finset.univ : Finset (Fin j)).erase a :=
      Finset.mem_erase.mpr ⟨haa'.symm, Finset.mem_univ a'⟩
    have h1 := Finset.card_erase_add_one ha'_mem
    have h2 := Finset.card_erase_add_one (Finset.mem_univ a)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  rw [hlhs_re, hrhs_re]
  calc (G₀.trace.re) ^ ((Finset.univ.erase a).erase a').card *
        ∑ η, ((V * G₀ * Vᴴ) η η).re * (G₀ * NormedSpace.exp (D η)).trace.re
      ≤ (G₀.trace.re) ^ ((Finset.univ.erase a).erase a').card *
          ∑ η, ((V * G₀ * Vᴴ) η η).re *
            (Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) * G₀.trace.re) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hG₀_pos.le _)
        exact Finset.sum_le_sum fun η _ =>
          mul_le_mul_of_nonneg_left (hη_bound η) (hG₀_diag V hV1 η).2
    _ = (G₀.trace.re) ^ ((Finset.univ.erase a).erase a').card *
          (G₀.trace.re *
            (Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) * G₀.trace.re)) := by
        rw [← Finset.sum_mul, htr_VGV]
    _ = Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) *
          ((G₀.trace.re) ^ (((Finset.univ.erase a).erase a').card + 2)) := by
        ring
    _ = Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1)) * (G₀.trace.re) ^ j := by
        rw [hcard_add2]

end PrivateHelpers

/-- **The product of two copies** has no effect of first order on the pressure. -/
theorem cross_tilt {k : ℕ} (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ, β₀ ≤ β →
    ∀ (i : Fin 3) (S : Finset (Fin (k + 1) → ℤ)) (g g' : (Fin (k + 1) → ℤ) → ℝ),
      ∑ u ∈ S, g u = 0 → ∑ u ∈ S, g' u = 0 → ∀ ε : ℝ, 0 < ε → ∃ s₀ > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
        (j : ℕ) (a a' : Fin j), a ≠ a' → ∀ s : ℝ, |s| ≤ s₀ →
          logTr (copies j (-(β : ℂ) • torusHamiltonian C L) + (s : ℂ) • ∑ y : TorusSite (k + 1) L,
            spinField C.S_twice i (siteCoef S g y a) * spinField C.S_twice i (siteCoef S g' y a')) ≤
          logTr (copies j (-(β : ℂ) • torusHamiltonian C L)) + ε * |s| * (L : ℝ) ^ (k + 1) := by
  rcases HeisenbergDyson.Torus.tilt hk C with ⟨β₀, hβ₀, htilt_β⟩
  refine ⟨β₀, hβ₀, fun β hβ i S g g' hg _hg' ε hε => ?_⟩
  rcases htilt_β β hβ with ⟨K, κ, R₀, hK1, hκ, hR₀, htilt_R⟩
  rcases exists_radius S with ⟨n₀, hn₀⟩
  let G₁ : ℝ := ∑ u ∈ S, |g u|
  let G₂ : ℝ := ∑ u ∈ S, |g' u|
  let A₁ : ℝ := max 1 (((C.S_twice : ℝ) / 2) * G₁ * G₂)
  have hA₁_one : 1 ≤ A₁ := le_max_left _ _
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one hA₁_one
  have hA₁_ge : ((C.S_twice : ℝ) / 2) * G₁ * G₂ ≤ A₁ := le_max_right _ _
  let R_log : ℕ := Nat.ceil (Real.exp (2 * A₁ * K / (κ * ε))) + 1
  let R : ℕ := max R₀ (max (4 * (k + 1) * (2 * n₀ + 1)) R_log)
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_geom : 4 * (k + 1) * (2 * n₀ + 1) ≤ R :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_log_le : R_log ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR2 : 2 ≤ R := le_trans hR₀ hR₀_le
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt1
  have hlogR_ge : 2 * A₁ * K / (κ * ε) ≤ Real.log (R : ℝ) := by
    have hexp_le : Real.exp (2 * A₁ * K / (κ * ε)) ≤ (R : ℝ) := by
      have h1 : Real.exp (2 * A₁ * K / (κ * ε)) ≤
          (Nat.ceil (Real.exp (2 * A₁ * K / (κ * ε))) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (2 * A₁ * K / (κ * ε))) : ℝ) ≤ (R_log : ℝ) := by
        dsimp only [R_log]; push_cast; linarith
      have h3 : (R_log : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_log_le
      linarith
    calc 2 * A₁ * K / (κ * ε)
        = Real.log (Real.exp (2 * A₁ * K / (κ * ε))) := (Real.log_exp _).symm
      _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hε_bound : 2 * A₁ * K / (κ * Real.log (R : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hκ hlogR_pos)]
    have hmul := (div_le_iff₀ (mul_pos hκ hε)).mp hlogR_ge
    calc 2 * A₁ * K ≤ Real.log (R : ℝ) * (κ * ε) := hmul
      _ = ε * (κ * Real.log (R : ℝ)) := by ring
  let b : ℝ := (R : ℝ) ^ (-(5 / 2 : ℝ))
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hR_pos _
  let s₀ : ℝ := κ * b * Real.log (R : ℝ) / (2 * A₁)
  have hs₀_pos : 0 < s₀ := div_pos (mul_pos (mul_pos hκ hb_pos) hlogR_pos) (by positivity)
  refine ⟨s₀, hs₀_pos, Filter.eventually_atTop.mpr ⟨R, fun L hRL => ?_⟩⟩
  intro hNeL j a a' haa' s hs
  haveI : Nonempty (TorusSite (k + 1) L × Fin j → Fin (C.S_twice + 1)) := ⟨fun _ => 0⟩
  rcases exists_cells_interior (d := k + 1) (Nat.succ_pos k) hRL S n₀ hn₀ hR_geom with ⟨cells, T, hT_card, hT_cell⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    have hpow : (0 : ℝ) < (L : ℝ) ^ (k + 1) := pow_pos hL_pos _
    linarith
  have hT_ne : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hT_pos)
  let H₀ := copies j (-(β : ℂ) • torusHamiltonian C L)
  let O := fun y : TorusSite (k + 1) L =>
    spinField C.S_twice i (siteCoef S g y a) * spinField C.S_twice i (siteCoef S g' y a')
  have hH₀ : H₀.IsHermitian := by
    dsimp only [H₀]
    rw [show -(β : ℂ) = ((-β : ℝ) : ℂ) by simp]
    exact copies_isHermitian j (isHermitian_real_smul (-β) (torusHamiltonian_isHermitian C L))
  have hO_sum : (∑ y : TorusSite (k + 1) L, O y).IsHermitian :=
    isHermitian_sum Finset.univ _ fun y _ => cross_term_isHermitian C.S_twice i S g g' y haa'
  have hbd : ∀ u : ℝ, |u| = s₀ →
      logTr (H₀ + (u : ℂ) • ∑ y : TorusSite (k + 1) L, O y) ≤
        logTr H₀ + K * b * (L : ℝ) ^ (k + 1) := by
    intro u hu
    let u' : ℝ := u * ((Fintype.card (TorusSite (k + 1) L) : ℝ) / (T.card : ℝ))
    have hratio_nonneg : 0 ≤ (Fintype.card (TorusSite (k + 1) L) : ℝ) / (T.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hT_pos.le
    have hratio_le : (Fintype.card (TorusSite (k + 1) L) : ℝ) / (T.card : ℝ) ≤ 2 := by
      rw [card_torusSite, div_le_iff₀ hT_pos]
      exact hT_card
    have hu'_bound : |u'| * A₁ ≤ κ * b * Real.log (R : ℝ) := by
      have h1 : |u'| ≤ 2 * s₀ := by
        dsimp only [u']
        rw [abs_mul, hu, abs_of_nonneg hratio_nonneg]
        nlinarith [hs₀_pos, hratio_le]
      calc |u'| * A₁ ≤ (2 * s₀) * A₁ := mul_le_mul_of_nonneg_right h1 hA₁_pos.le
        _ = κ * b * Real.log (R : ℝ) := by dsimp only [s₀]; field_simp [hA₁_pos.ne'] <;> ring
    have hOT : ((u' : ℂ) • ∑ y ∈ T, O y).IsHermitian :=
      isHermitian_real_smul u' (isHermitian_sum T _ fun y _ =>
        cross_term_isHermitian C.S_twice i S g g' y haa')
    have h1 := logTr_all_shifts_le C L j a a' haa' β i S g g' T hT_ne u
    have h2 : logTr (H₀ + (u' : ℂ) • ∑ y ∈ T, O y) ≤ logTr H₀ + K * b * (L : ℝ) ^ (k + 1) :=
      logTr_add_le_golden_thompson hH₀ hOT
        (exp_hermitian_props hH₀).1
        (exp_hermitian_props (isHermitian_add hH₀ hOT)).1
        (one_shift_bound C β K κ i S g g' hg cells T hT_cell
          (fun f hf hfc s' hs' => htilt_R R hR₀_le L hRL cells f hf hfc i s' hs')
          j a a' haa' A₁ u' hA₁_pos hA₁_ge hu'_bound)
    exact h1.trans h2
  have hscale := logTr_scale_le hH₀ hO_sum hs₀_pos hs hbd
  have hcalc : (|s| / s₀) * (K * b * (L : ℝ) ^ (k + 1)) =
      (2 * A₁ * K / (κ * Real.log (R : ℝ))) * (|s| * (L : ℝ) ^ (k + 1)) := by
    dsimp only [s₀]
    field_simp [hκ.ne', hb_pos.ne', hlogR_pos.ne', hA₁_pos.ne'] <;> ring
  have hnonneg : 0 ≤ |s| * (L : ℝ) ^ (k + 1) :=
    mul_nonneg (abs_nonneg s) (pow_nonneg hL_pos.le _)
  have hfinal : (2 * A₁ * K / (κ * Real.log (R : ℝ))) * (|s| * (L : ℝ) ^ (k + 1)) ≤
      ε * (|s| * (L : ℝ) ^ (k + 1)) :=
    mul_le_mul_of_nonneg_right hε_bound hnonneg
  calc logTr (H₀ + (s : ℂ) • ∑ y : TorusSite (k + 1) L, O y)
      ≤ logTr H₀ + (|s| / s₀) * (K * b * (L : ℝ) ^ (k + 1)) := hscale
    _ = logTr H₀ + (2 * A₁ * K / (κ * Real.log (R : ℝ))) * (|s| * (L : ℝ) ^ (k + 1)) := by
        rw [hcalc]
    _ ≤ logTr H₀ + ε * (|s| * (L : ℝ) ^ (k + 1)) := by linarith
    _ = logTr H₀ + ε * |s| * (L : ℝ) ^ (k + 1) := by ring

end HeisenbergDyson
