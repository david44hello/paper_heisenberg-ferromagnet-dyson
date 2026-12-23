-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Rate
import HeisenbergDyson.Flip

/-!
# The rate function is even and bounded below on bounded sets

The rotation by `π` about the first axis fixes the Hamiltonian and turns the observable of the rate
function at `x` into the one at `-x`, so the pressures and their derivatives agree.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Entropy

namespace HeisenbergDyson

open private placed_sum placed_smul placed_atSite placed_mul siteEnergy_atSite_hermitian
  siteEnergy_spinMatrix_hermitian from HeisenbergDyson.SiteEnergy

variable {X Y : Type} [Fintype X] [Fintype Y] {ℓ : ℕ}

/-- The rotation by `π` about the first axis, on matrices. -/
def turned (A : Observable X ℓ) : Observable X ℓ := A.submatrix (flip X ℓ) (flip X ℓ)

lemma turned_add (A B : Observable X ℓ) : turned (A + B) = turned A + turned B := rfl

lemma turned_sub (A B : Observable X ℓ) : turned (A - B) = turned A - turned B := rfl

lemma turned_smul (c : ℂ) (A : Observable X ℓ) : turned (c • A) = c • turned A := rfl

lemma turned_mul [Fintype (X → Fin (ℓ + 1))] (A B : Observable X ℓ) : turned (A * B) = turned A * turned B :=
  (Matrix.submatrix_mul_equiv A B _ (flip X ℓ) _).symm

lemma turned_sum {ι : Type*} (s : Finset ι) (A : ι → Observable X ℓ) :
    turned (∑ i ∈ s, A i) = ∑ i ∈ s, turned (A i) := by
  ext σ τ
  simp only [turned, Matrix.submatrix_apply, Matrix.sum_apply]

lemma turned_atSite (x : X) (a : Fin 3) :
    turned (atSite x (spinMatrix ℓ a)) = flipSign a • atSite x (spinMatrix ℓ a) := by
  rw [turned, atSite_flip, spinMatrix_flip, LeeYang.atSite_smul]

lemma turned_placed (ι : Y → X) (A : Observable Y ℓ) : turned (placed ι A) = placed ι (turned A) := by
  ext σ τ
  simp only [turned, placed, Matrix.submatrix_apply, flip_apply, Fin.rev_inj]
  rfl

lemma logTr_reindex {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) :
    logTr (Matrix.reindex e e A) = logTr A := by
  rw [logTr, relabel_exp, relabel_trace, logTr]

lemma logTr_turned [Fintype (X → Fin (ℓ + 1))] (A : Observable X ℓ) : logTr (turned A) = logTr A :=
  logTr_reindex (flip X ℓ).symm A

variable {d : ℕ}

lemma torusSum_turned (L : ℕ) [NeZero L] {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) :
    torusSum L (turned h) = turned (torusSum L h) := by
  rw [torusSum, torusSum, turned_sum]
  exact Finset.sum_congr rfl fun x _ => (turned_placed _ _).symm

lemma torusLog_turned (n : ℕ) {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) :
    torusLog n (turned h) = torusLog n h := by
  rw [torusLog, torusLog, torusSum_turned, logTr_turned]

lemma turned_siteEnergy (C : FiniteRangeCoupling d) (β : ℝ) :
    turned (siteEnergy C β) = siteEnergy C β := by
  rw [siteEnergy, turned_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [turned_smul]
  exact congrArg _ (spinDot_flip _ _ _)

lemma turned_coreSum (n W : ℕ) (a : Fin 3) :
    turned (coreSum (d := d) ℓ n W a) = flipSign a • coreSum ℓ n W a := by
  rw [coreSum, turned_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact turned_atSite _ _
  · rw [smul_zero]
    rfl

lemma turned_square (n W : ℕ) (a : Fin 3) :
    turned (coreSum (d := d) ℓ n W a ^ 2) = coreSum ℓ n W a ^ 2 := by
  rw [sq, turned_mul, turned_coreSum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, flipSign_mul,
    one_smul]

lemma turned_rateObs (b W : ℕ) (D x : ℝ) :
    turned (rateObs d ℓ b W D x) = rateObs d ℓ b W D (-x) := by
  have h1 : flipSign 1 = -1 := rfl
  rw [rateObs, turned_add, turned_sub, turned_smul, turned_smul, turned_smul, turned_add,
    turned_square, turned_square, turned_square, turned_coreSum, h1, rateObs, Complex.ofReal_neg x,
    neg_smul, neg_smul, one_smul, smul_neg]

lemma coreSum_hermitian (n W : ℕ) (a : Fin 3) : (coreSum (d := d) ℓ n W a).IsHermitian := by
  rw [coreSum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact siteEnergy_atSite_hermitian _ (siteEnergy_spinMatrix_hermitian ℓ a)
  · exact Matrix.conjTranspose_zero

lemma real_smul_hermitian {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

lemma rateObs_hermitian (b W : ℕ) (D x : ℝ) : (rateObs d ℓ b W D x).IsHermitian := by
  unfold rateObs
  exact ((real_smul_hermitian ((coreSum_hermitian _ _ _).pow 2) _).sub
    (real_smul_hermitian (((coreSum_hermitian _ _ _).pow 2).add ((coreSum_hermitian _ _ _).pow 2)) _)).add
      (real_smul_hermitian (coreSum_hermitian _ _ _) _)

/-- The observable of the rate function is affine in the field. -/
lemma rateObs_line (b W : ℕ) (D x : ℝ) :
    rateObs d ℓ b W D x = rateObs d ℓ b W D 0 + (x : ℂ) • coreSum ℓ 0 W 1 := by
  simp [rateObs]

/-! ### A common set of sites for the energy and the observable -/

lemma energy_widen {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A : Observable Λ ℓ) (ω : State d ℓ) :
    energy (widen h A) ω = energy A ω := by
  rw [energy, energy, loc_widen]

lemma isEquilibrium_widen {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A : Observable Λ ℓ)
    (ω : State d ℓ) : IsEquilibrium (widen h A) ω ↔ IsEquilibrium A ω := by
  simp only [IsEquilibrium, energy_widen]

lemma turned_widen {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A : Observable Λ ℓ) :
    turned (widen h A) = widen h (turned A) := by
  rw [widen_eq_placed, widen_eq_placed, turned_placed]

lemma widen_hermitian {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') {A : Observable Λ ℓ}
    (hA : A.IsHermitian) : (widen h A).IsHermitian := by
  rw [widen_eq_placed]
  exact placed_isHermitian _ hA

/-- Two observables that are turned into each other have the same largest mean in the equilibrium
states of an energy that is not changed. -/
lemma largest_turned (hd : 1 ≤ d) {Δ : Finset (Fin d → ℤ)} {h a : Observable Δ ℓ}
    (hh : h.IsHermitian) (ha : a.IsHermitian) (ht : turned h = h) (ha' : (turned a).IsHermitian) :
    ∃ ω ω' : State d ℓ, IsEquilibrium h ω ∧ IsEquilibrium h ω' ∧
      (∀ η, IsEquilibrium h η → energy a η ≤ energy a ω) ∧
      (∀ η, IsEquilibrium h η → energy (turned a) η ≤ energy (turned a) ω') ∧
      energy a ω = energy (turned a) ω' := by
  have hv (t : ℝ) := variational_principle hd (line_isHermitian hh ha t)
  choose P hP _ _ using hv
  have hP' (t : ℝ) : Tendsto (fun n => torusLog n (h + (t : ℂ) • turned a)) atTop (𝓝 (P t)) := by
    refine (hP t).congr fun n => ?_
    rw [← torusLog_turned, turned_add, turned_smul, ht]
  obtain ⟨ω, hω, hm, hl⟩ := tangent_formula hd hh ha fun t _ => hP t
  obtain ⟨ω', hω', hm', hl'⟩ := tangent_formula hd hh ha' fun t _ => hP' t
  exact ⟨ω, ω', hω, hω', hm, hm', tendsto_nhds_unique hl hl'⟩

/-- **The rate function is even.** -/
theorem rate_even (hd : 1 ≤ d) {C : FiniteRangeCoupling d} {β : ℝ} {b W : ℕ} {D : ℝ} {s : ℝ → ℝ}
    (hs : IsRate C β b W D s) (x : ℝ) : s (-x) = s x := by
  have h1 : star0 C ⊆ star0 C ∪ corner d W := Finset.subset_union_left
  have h2 : corner d W ⊆ star0 C ∪ corner d W := Finset.subset_union_right
  have ht (y : ℝ) : turned (widen h2 (rateObs d C.S_twice b W D y)) =
      widen h2 (rateObs d C.S_twice b W D (-y)) := by
    rw [turned_widen, turned_rateObs]
  obtain ⟨ω, ω', hω, hω', hm, hm', he⟩ := largest_turned hd
    (widen_hermitian h1 (siteEnergy_hermitian C β))
    (widen_hermitian h2 (rateObs_hermitian b W D x)) (by rw [turned_widen, turned_siteEnergy])
    (by rw [ht]; exact widen_hermitian h2 (rateObs_hermitian b W D (-x)))
  rw [ht] at he hm'
  simp only [isEquilibrium_widen, energy_widen] at hω hω' hm hm' he
  have key (y : ℝ) (η : State d C.S_twice) (hη : IsEquilibrium (siteEnergy C β) η)
      (hmax : ∀ η', IsEquilibrium (siteEnergy C β) η' →
        energy (rateObs d C.S_twice b W D y) η' ≤ energy (rateObs d C.S_twice b W D y) η) :
      s y = energy (rateObs d C.S_twice b W D y) η := by
    obtain ⟨⟨η₀, h0, h0'⟩, h2⟩ := hs y
    exact le_antisymm (h0' ▸ hmax η₀ h0) (h2 η hη)
  rw [key x ω hω hm, key (-x) ω' hω' hm', he]

/-- **The rate function is bounded below on bounded sets.** -/
theorem rate_bounded {C : FiniteRangeCoupling d} {β : ℝ} {b W : ℕ} {D : ℝ} {s : ℝ → ℝ}
    (hs : IsRate C β b W D s) (K : ℝ) : ∃ B : ℝ, ∀ x, |x| ≤ K → B ≤ s x := by
  obtain ⟨⟨ω, hω, h0⟩, -⟩ := hs 0
  refine ⟨s 0 - K * |energy (coreSum (d := d) C.S_twice 0 W 1) ω|, fun x hx => ?_⟩
  have h1 := (hs x).2 ω hω
  rw [rateObs_line, energy_line, h0] at h1
  have h2 : |x * energy (coreSum (d := d) C.S_twice 0 W 1) ω| ≤
      K * |energy (coreSum (d := d) C.S_twice 0 W 1) ω| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  linarith [neg_abs_le (x * energy (coreSum (d := d) C.S_twice 0 W 1) ω)]

end HeisenbergDyson
