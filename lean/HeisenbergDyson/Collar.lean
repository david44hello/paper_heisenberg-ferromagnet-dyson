-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SlotTrace
public import HeisenbergFerromagnet.Spherical.CollarAndEquilibrium

@[expose] public section

/-!
# Negative squares as squares of real generators

On the slots of a large torus, minus the square of the mean of a core cube in the second direction and
minus a multiple of the squares of the means of a large cube in the other two directions are, up to an
exchange term and a constant, a sum of squares of generators with real coefficients of mean zero: `i s²`
on a small set, `s¹` and `s³` on a large set.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet HeisenbergDyson.LeeYang

namespace HeisenbergDyson

variable {d : ℕ}

/-- The coefficients `v` on the lattice slots over `S`, moved to the torus by `y`. -/
def wrapCoef {L ℓ : ℕ} (S : Finset (Fin d → ℤ)) (v : (Fin d → ℤ) → Fin ℓ → ℝ) (y : TorusSite d L) :
    TorusSite d L × Fin ℓ → ℝ :=
  fun i => ∑ u ∈ S, if y + (fun j => (u j : ZMod L)) = i.1 then v u i.2 else 0

/-- The slots over the cube `{0, ..., n}^d`, moved by `y`: the coefficient one on them. -/
def cubeCoef (ℓ : ℕ) {L : ℕ} (n : ℕ) (y : TorusSite d L) : TorusSite d L × Fin ℓ → ℝ :=
  wrapCoef (Fintype.piFinset fun _ => Finset.Icc 0 (n : ℤ)) (fun _ _ => 1) y

/-- The weight of the exchange term over the bond `u`: a multiple of `J u` and of the number of
positions of a cube of side `m` that contain a bond `u`. -/
def collarWeight (C : FiniteRangeCoupling d) (m : ℕ) (u : Fin d → ℤ) : ℝ :=
  C.J u * ∏ a : Fin d, ((m - (u a).natAbs : ℕ) : ℝ)

/-! ### Slot spin quadratic forms -/

private lemma slotSpin_mul_self (a : Fin 3) : slotSpin a * slotSpin a = (1 / 4 : ℂ) • 1 := by
  ext s t
  rw [Matrix.mul_apply, Fintype.sum_bool]
  fin_cases a <;> cases s <;> cases t <;>
    simp [slotSpin, neg_mul, mul_neg, div_mul_div_comm, Complex.I_mul_I] <;>
    norm_num

private lemma atSlot_smul {V : Type} [Fintype V] (i : V) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    atSlot i (c • A) = c • atSlot i A := by
  ext σ τ
  simp only [atSlot, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma atSlot_one {V : Type} [Fintype V] (i : V) :
    atSlot i (1 : Matrix Bool Bool ℂ) = 1 := by
  ext σ τ
  simp only [atSlot, Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [if_neg hστ]
    split_ifs with h1 h2
    · exfalso; apply hστ; funext j
      by_cases hj : j = i
      · subst hj; exact h2
      · exact h1 j hj
    · rfl
    · rfl

private lemma atSlot_mul_self {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (A B : Matrix Bool Bool ℂ) :
    atSlot i A * atSlot i B = atSlot i (A * B) := by
  ext σ τ
  rw [Matrix.mul_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · rw [atSlot, if_pos h, Matrix.mul_apply, Fintype.sum_bool]
    have hne : Function.update σ i true ≠ Function.update σ i false := by
      intro heq
      have := congr_fun heq i
      simp at this
    have hsub : ∑ ρ : V → Bool, atSlot i A σ ρ * atSlot i B ρ τ =
        ∑ ρ ∈ ({Function.update σ i true, Function.update σ i false} : Finset (V → Bool)),
          atSlot i A σ ρ * atSlot i B ρ τ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
      have hnot : ¬ ∀ j, j ≠ i → σ j = ρ j := by
        intro hall
        have hupd : ρ = Function.update σ i (ρ i) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update, hj, hall j hj]
        cases hri : ρ i
        · rw [hri] at hupd; exact hρ.2 hupd
        · rw [hri] at hupd; exact hρ.1 hupd
      simp [atSlot, hnot]
    rw [hsub, Finset.sum_pair hne]
    have hval : ∀ b : Bool,
        atSlot i A σ (Function.update σ i b) * atSlot i B (Function.update σ i b) τ =
          A (σ i) b * B b (τ i) := fun b => by
      have h1 : ∀ j, j ≠ i → σ j = Function.update σ i b j := fun j hj => by
        simp [Function.update, hj]
      have h2 : ∀ j, j ≠ i → Function.update σ i b j = τ j := fun j hj => by
        simp [Function.update, hj, h j hj]
      rw [atSlot, atSlot, if_pos h1, if_pos h2, Function.update_self]
    rw [hval true, hval false]
  · rw [atSlot, if_neg h]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ j, j ≠ i → σ j = ρ j
    · have h2 : ¬ ∀ j, j ≠ i → ρ j = τ j := fun h2 =>
        h fun j hj => (h1 j hj).trans (h2 j hj)
      simp [atSlot, h2]
    · simp [atSlot, h1]

private lemma atSlot_slotSpin_mul_self {V : Type} [Fintype V] [DecidableEq V] (i : V) (a : Fin 3) :
    atSlot i (slotSpin a) * atSlot i (slotSpin a) = (1 / 4 : ℂ) • 1 := by
  rw [atSlot_mul_self, slotSpin_mul_self, atSlot_smul, atSlot_one]

/-- The quadratic form `∑_{i,j} M_{ij} s_i^a s_j^a` on spin-`1/2` slots. -/
private def slotQuad {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (a : Fin 3) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i : V, ∑ j : V, (M i j : ℂ) • (atSlot i (slotSpin a) * atSlot j (slotSpin a))

private lemma slotQuad_sub {V : Type} [Fintype V] [DecidableEq V] (M₁ M₂ : Matrix V V ℝ)
    (a : Fin 3) :
    slotQuad (M₁ - M₂) a = slotQuad M₁ a - slotQuad M₂ a := by
  simp only [slotQuad, Matrix.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

private lemma slotQuad_neg {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (a : Fin 3) :
    slotQuad (-M) a = -slotQuad M a := by
  simp only [slotQuad, Matrix.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

private lemma slotQuad_smul {V : Type} [Fintype V] [DecidableEq V] (c : ℝ) (M : Matrix V V ℝ)
    (a : Fin 3) :
    slotQuad (c • M) a = (c : ℂ) • slotQuad M a := by
  simp only [slotQuad, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]

private lemma slotQuad_sum {V : Type} [Fintype V] [DecidableEq V] {ι : Type*} (s : Finset ι)
    (M : ι → Matrix V V ℝ) (a : Fin 3) :
    slotQuad (∑ k ∈ s, M k) a = ∑ k ∈ s, slotQuad (M k) a := by
  unfold slotQuad
  simp only [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
  calc ∑ i : V, ∑ j : V, ∑ k ∈ s, (M k i j : ℂ) • (atSlot i (slotSpin a) * atSlot j (slotSpin a))
    _ = ∑ i : V, ∑ k ∈ s, ∑ j : V, (M k i j : ℂ) • (atSlot i (slotSpin a) * atSlot j (slotSpin a)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ i : V, ∑ j : V, (M k i j : ℂ) • (atSlot i (slotSpin a) * atSlot j (slotSpin a)) :=
        Finset.sum_comm

private lemma slotSum_mul_slotSum {V : Type} [Fintype V] [DecidableEq V] (v w : V → ℝ)
    (a : Fin 3) :
    slotSum v a * slotSum w a = slotQuad (Matrix.vecMulVec v w) a := by
  unfold slotSum slotQuad
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp [Matrix.vecMulVec_apply]

private lemma slotSum_sq {V : Type} [Fintype V] [DecidableEq V] (v : V → ℝ) (a : Fin 3) :
    slotSum v a ^ 2 = slotQuad (Matrix.vecMulVec v v) a := by
  rw [sq, slotSum_mul_slotSum]

private lemma pulse_zero_sq {V : Type} [Fintype V] [DecidableEq V] (v : V → ℝ) :
    pulse (0, v) ^ 2 = slotSum v 0 ^ 2 := by
  simp [pulse]

private lemma pulse_two_sq {V : Type} [Fintype V] [DecidableEq V] (v : V → ℝ) :
    pulse (2, v) ^ 2 = slotSum v 2 ^ 2 := by
  simp [pulse]

private lemma pulse_one_sq {V : Type} [Fintype V] [DecidableEq V] (v : V → ℝ) :
    pulse (1, v) ^ 2 = -(slotSum v 1 ^ 2) := by
  simp only [pulse, ↓reduceIte, sq, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    neg_one_smul]

private lemma slotQuad_eq_add_diag {V : Type} [Fintype V] [DecidableEq V] (M₁ M₂ : Matrix V V ℝ)
    (hoff : ∀ i j, i ≠ j → M₁ i j = M₂ i j) (a : Fin 3) :
    slotQuad M₁ a = slotQuad M₂ a +
      (((1 / 4 : ℝ) * (M₁.trace - M₂.trace) : ℝ) : ℂ) • 1 := by
  have hdiff : slotQuad M₁ a - slotQuad M₂ a =
      (((1 / 4 : ℝ) * (M₁.trace - M₂.trace) : ℝ) : ℂ) • 1 := by
    rw [← slotQuad_sub]
    unfold slotQuad
    have hdiag : ∀ i : V,
        ∑ j : V, ((M₁ - M₂) i j : ℂ) • (atSlot i (slotSpin a) * atSlot j (slotSpin a)) =
          (((1 / 4 : ℝ) * (M₁ i i - M₂ i i) : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.sub_apply, atSlot_slotSpin_mul_self, smul_smul]
        congr 1; push_cast; ring
      · intro j _ hji
        simp [Matrix.sub_apply, hoff i j (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag, ← Finset.sum_smul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib, Finset.mul_sum]
    push_cast
    rfl
  rw [← hdiff]; abel

/-! ### Elementary PSD rank-one decomposition and graph Laplacian helpers -/

private lemma dotProduct_mulVec_comm {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ}
    (hSymm : ∀ i j, X i j = X j i) (a b : ι → ℝ) :
    dotProduct b (X.mulVec a) = dotProduct a (X.mulVec b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hSymm j i]; ring

private lemma quadForm_add_smul {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ}
    (hSymm : ∀ i j, X i j = X j i) (a b : ι → ℝ) (t : ℝ) :
    dotProduct (t • a + b) (X.mulVec (t • a + b)) =
      t ^ 2 * dotProduct a (X.mulVec a) +
      2 * t * dotProduct a (X.mulVec b) +
      dotProduct b (X.mulVec b) := by
  have hcomm := dotProduct_mulVec_comm hSymm a b
  have hexp : dotProduct (t • a + b) (X.mulVec (t • a + b)) =
      t ^ 2 * dotProduct a (X.mulVec a) +
      t * dotProduct a (X.mulVec b) +
      t * dotProduct b (X.mulVec a) +
      dotProduct b (X.mulVec b) := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hcomm]
  ring

private lemma dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotProduct v ((Matrix.vecMulVec u u).mulVec v) = (dotProduct u v) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma dotProduct_sub_smul_mulVec {ι : Type*} [Fintype ι] (a b : ℝ)
    (A B : Matrix ι ι ℝ) (f : ι → ℝ) :
    dotProduct f ((a • A - b • B).mulVec f) =
      a * dotProduct f (A.mulVec f) - b * dotProduct f (B.mulVec f) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma dotProduct_sub_mulVec {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct v ((A - B).mulVec v) = dotProduct v (A.mulVec v) - dotProduct v (B.mulVec v) := by
  have h := dotProduct_sub_smul_mulVec (1 : ℝ) (1 : ℝ) A B v
  simpa using h

private lemma psd_fin_exists_sum_vecMulVec :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, X i j = X j i) →
      (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (X.mulVec v)) →
      ∃ p : Fin n → (Fin n → ℝ), X = ∑ k, Matrix.vecMulVec (p k) (p k)
  | 0, X, _, _ => ⟨fun k => Fin.elim0 k, by ext i; exact Fin.elim0 i⟩
  | n + 1, X, hSymm, hQuad => by
    let e0 : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else 0
    have he0_mul : ∀ v : Fin (n + 1) → ℝ,
        dotProduct e0 (X.mulVec v) = ∑ j : Fin (n + 1), X 0 j * v j := fun v => by
      simp only [e0, dotProduct, Matrix.mulVec]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have he0_self : dotProduct e0 (X.mulVec e0) = X 0 0 := by
      rw [he0_mul, Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [e0]
      · intro j _ hj; simp [e0, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd_nn : 0 ≤ X 0 0 := by rw [← he0_self]; exact hQuad e0
    let u : Fin (n + 1) → ℝ := if X 0 0 = 0 then 0 else fun i => X i 0 / Real.sqrt (X 0 0)
    let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := X - Matrix.vecMulVec u u
    have hY_symm : ∀ i j, Y i j = Y j i := fun i j => by
      simp only [Y, Matrix.sub_apply, Matrix.vecMulVec_apply]
      rw [hSymm i j]; ring
    have hY0 : ∀ j, Y 0 j = 0 := by
      intro j
      by_cases hd0 : X 0 0 = 0
      · have hu0 : u = 0 := by simp [u, hd0]
        simp only [Y, hu0, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero,
          sub_zero]
        by_contra hne
        let ej : Fin (n + 1) → ℝ := fun i => if i = j then 1 else 0
        have hej : dotProduct e0 (X.mulVec ej) = X 0 j := by
          rw [he0_mul, Finset.sum_eq_single j]
          · simp [ej]
          · intro k _ hk; simp [ej, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        let t : ℝ := -(dotProduct ej (X.mulVec ej) + 1) / (2 * X 0 j)
        have hpos := hQuad (t • e0 + ej)
        rw [quadForm_add_smul hSymm e0 ej t, he0_self, hd0, hej] at hpos
        have hcancel : 2 * t * X 0 j = -(dotProduct ej (X.mulVec ej) + 1) := by
          dsimp only [t]
          field_simp
        linarith
      · have hsq : Real.sqrt (X 0 0) * Real.sqrt (X 0 0) = X 0 0 := Real.mul_self_sqrt hd_nn
        simp only [Y, u, hd0, ↓reduceIte, Matrix.sub_apply, Matrix.vecMulVec_apply]
        rw [hSymm j 0]
        have hprod : X 0 0 / Real.sqrt (X 0 0) * (X 0 j / Real.sqrt (X 0 0)) =
            X 0 0 * X 0 j / (Real.sqrt (X 0 0) * Real.sqrt (X 0 0)) := by ring
        rw [hprod, hsq, mul_div_cancel_left₀ _ hd0, sub_self]
    have hY_col0 : ∀ i, Y i 0 = 0 := fun i => (hY_symm i 0).trans (hY0 i)
    have hY_quad : ∀ v : Fin (n + 1) → ℝ, 0 ≤ dotProduct v (Y.mulVec v) := by
      intro v
      by_cases hd0 : X 0 0 = 0
      · have hu0 : u = 0 := by simp [u, hd0]
        have hYX : Y = X := by
          ext i j; simp [Y, hu0, Matrix.vecMulVec_apply]
        rw [hYX]
        exact hQuad v
      · have hsq : Real.sqrt (X 0 0) ^ 2 = X 0 0 := Real.sq_sqrt hd_nn
        have huv : dotProduct u v = dotProduct e0 (X.mulVec v) / Real.sqrt (X 0 0) := by
          rw [he0_mul]
          simp only [dotProduct, u, hd0, ↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hSymm j 0]; ring
        let t : ℝ := -(dotProduct e0 (X.mulVec v)) / X 0 0
        have hpos := hQuad (t • e0 + v)
        rw [quadForm_add_smul hSymm e0 v t, he0_self] at hpos
        rw [dotProduct_sub_mulVec, dotProduct_vecMulVec_mulVec, huv, div_pow, hsq]
        have hcalc : t ^ 2 * X 0 0 + 2 * t * dotProduct e0 (X.mulVec v) =
            -(dotProduct e0 (X.mulVec v) ^ 2 / X 0 0) := by
          dsimp only [t]
          field_simp
          ring
        linarith
    let Y' : Matrix (Fin n) (Fin n) ℝ := fun i j => Y i.succ j.succ
    have hY'_symm : ∀ i j, Y' i j = Y' j i := fun i j => hY_symm i.succ j.succ
    have hY'_quad : ∀ w : Fin n → ℝ, 0 ≤ dotProduct w (Y'.mulVec w) := by
      intro w
      let w' : Fin (n + 1) → ℝ := Fin.cons 0 w
      have heq : dotProduct w (Y'.mulVec w) = dotProduct w' (Y.mulVec w') := by
        simp only [dotProduct, Matrix.mulVec, Y', Fin.sum_univ_succ, w', Fin.cons_zero,
          Fin.cons_succ, zero_mul, mul_zero, zero_add]
      rw [heq]
      exact hY_quad w'
    obtain ⟨p', hp'⟩ := psd_fin_exists_sum_vecMulVec n Y' hY'_symm hY'_quad
    refine ⟨Fin.cons u (fun k => Fin.cons 0 (p' k)), ?_⟩
    ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        have h00 := hY0 0
        simp only [Y, Matrix.sub_apply, Matrix.vecMulVec_apply] at h00
        simp only [Fin.cons_zero, zero_mul, Finset.sum_const_zero, add_zero]
        linarith
      | succ j' =>
        have h0j := hY0 j'.succ
        simp only [Y, Matrix.sub_apply, Matrix.vecMulVec_apply] at h0j
        simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
        linarith
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hi0 := hY_col0 i'.succ
        simp only [Y, Matrix.sub_apply, Matrix.vecMulVec_apply] at hi0
        simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
        linarith
      | succ j' =>
        have hij := congr_fun (congr_fun hp' i') j'
        simp only [Y', Y, Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hij
        simp only [Fin.cons_succ]
        linarith

private lemma psd_exists_sum_vecMulVec {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hSymm : ∀ i j, X i j = X j i)
    (hQuad : ∀ v : m → ℝ, 0 ≤ dotProduct v (X.mulVec v)) :
    ∃ p : Fin (Fintype.card m) → (m → ℝ), X = ∑ k, Matrix.vecMulVec (p k) (p k) := by
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let X' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℝ :=
    fun i j => X (e.symm i) (e.symm j)
  have hSymm' : ∀ i j, X' i j = X' j i := fun i j => hSymm (e.symm i) (e.symm j)
  have hQuad' : ∀ v : Fin (Fintype.card m) → ℝ, 0 ≤ dotProduct v (X'.mulVec v) := by
    intro v
    have heq : dotProduct v (X'.mulVec v) = dotProduct (v ∘ e) (X.mulVec (v ∘ e)) := by
      simp only [dotProduct, Matrix.mulVec, X', Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp
    rw [heq]
    exact hQuad (v ∘ e)
  obtain ⟨p', hp'⟩ := psd_fin_exists_sum_vecMulVec (Fintype.card m) X' hSymm' hQuad'
  refine ⟨fun k a => p' k (e a), ?_⟩
  ext a b
  have hab := congr_fun (congr_fun hp' (e a)) (e b)
  simp only [X', Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hab ⊢
  exact hab

private lemma psd_sum_vecMulVec_zero_sum {m : Type*} [Fintype m] {X : Matrix m m ℝ}
    (hSymm : ∀ i j, X i j = X j i)
    (hQuad : ∀ v : m → ℝ, 0 ≤ dotProduct v (X.mulVec v))
    (hX1 : X.mulVec (fun _ => 1) = 0) :
    ∃ p : Fin (Fintype.card m) → (m → ℝ),
      X = ∑ i, Matrix.vecMulVec (p i) (p i) ∧ ∀ i, ∑ a : m, p i a = 0 := by
  obtain ⟨p, hp⟩ := psd_exists_sum_vecMulVec hSymm hQuad
  refine ⟨p, hp, ?_⟩
  have hsum_sq : ∑ μ : Fin (Fintype.card m), (∑ a : m, p μ a) ^ 2 = 0 := by
    have h0 : dotProduct (fun _ : m => (1 : ℝ)) (X.mulVec (fun _ => 1)) = 0 := by
      rw [hX1, dotProduct_zero]
    rw [← h0, hp]
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.vecMulVec_apply, one_mul,
      mul_one]
    calc ∑ μ : Fin (Fintype.card m), (∑ a : m, p μ a) ^ 2
      _ = ∑ μ : Fin (Fintype.card m), ∑ i : m, ∑ j : m, p μ i * p μ j := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
      _ = ∑ i : m, ∑ μ : Fin (Fintype.card m), ∑ j : m, p μ i * p μ j := Finset.sum_comm
      _ = ∑ i : m, ∑ j : m, ∑ μ : Fin (Fintype.card m), p μ i * p μ j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
  intro μ
  have hμ : (∑ a : m, p μ a) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsum_sq μ (Finset.mem_univ μ)
  exact sq_eq_zero_iff.mp hμ

private lemma graphLaplacian_symm {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (x y : V) :
    graphLaplacian w x y = graphLaplacian w y x := by
  simp only [graphLaplacian, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [hw]

private lemma graphLaplacian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) :
    (graphLaplacian w).mulVec (fun _ => 1) = 0 := by
  funext x
  rw [graphLaplacian_mulVec_apply]
  simp

private lemma symm_sub_smul {ι : Type*} (a b : ℝ) {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) (i j : ι) :
    (a • A - b • B) i j = (a • A - b • B) j i := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hA i j, hB i j]

private lemma mulVec_one_sub_smul {ι : Type*} [Fintype ι] (a b : ℝ)
    {A B : Matrix ι ι ℝ} (hA : A.mulVec (fun _ => 1) = 0) (hB : B.mulVec (fun _ => 1) = 0) :
    (a • A - b • B).mulVec (fun _ => 1) = 0 := by
  funext i
  have hiA := congr_fun hA i
  have hiB := congr_fun hB i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, mul_one] at hiA hiB ⊢
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hiA, hiB]
  ring

private lemma coreCompleteLaplacian_mono {ℓ : ℕ} {S₁ S₂ Collar : Finset (Fin d → ℤ)}
    (hsub : S₁ ⊆ S₂) (f : Collar × Fin ℓ → ℝ) :
    dotProduct f ((coreCompleteLaplacian ℓ S₁ Collar).mulVec f) ≤
      dotProduct f ((coreCompleteLaplacian ℓ S₂ Collar).mulVec f) := by
  unfold coreCompleteLaplacian
  rw [graphLaplacian_quadForm _ (fun p q => by simp [and_comm]),
      graphLaplacian_quadForm _ (fun p q => by simp [and_comm])]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_)
    (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨hsub h1.1, hsub h1.2⟩ h2
  · positivity
  · exact le_rfl

/-! ### Torus embeddings, shifted matrices, and collar combinatorics -/

private def toTorus (L : ℕ) (u : Fin d → ℤ) : TorusSite d L :=
  fun j => (u j : ZMod L)

private lemma toTorus_eq (L : ℕ) (u : Fin d → ℤ) :
    toTorus L u = fun j => (u j : ZMod L) := rfl

private lemma toTorus_sub (L : ℕ) (u v : Fin d → ℤ) :
    toTorus L (u - v) = toTorus L u - toTorus L v := by
  funext j; simp [toTorus]

private lemma injOn_toTorus_of_gt (S : Finset (Fin d → ℤ)) {L : ℕ}
    (hL : 2 * (S.sup fun u => Finset.univ.sup fun j => (u j).natAbs) < L) :
    Set.InjOn (toTorus L) (S : Set (Fin d → ℤ)) := by
  intro u hu v hv huv
  funext j
  have hu' : (u j).natAbs ≤ S.sup fun u => Finset.univ.sup fun j => (u j).natAbs :=
    le_trans (Finset.le_sup (f := fun j => (u j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun u => Finset.univ.sup fun j => (u j).natAbs) hu)
  have hv' : (v j).natAbs ≤ S.sup fun u => Finset.univ.sup fun j => (u j).natAbs :=
    le_trans (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun u => Finset.univ.sup fun j => (u j).natAbs) hv)
  have hmod : (u j : ZMod L) = (v j : ZMod L) := congr_fun huv j
  have hzero : ((v j - u j : ℤ) : ZMod L) = 0 := by
    push_cast; exact sub_eq_zero.mpr hmod.symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v j - u j) L).mp hzero
  have hsub : -(L : ℤ) < v j - u j ∧ v j - u j < (L : ℤ) := by
    rcases Int.natAbs_eq (u j) with h1 | h1 <;> rcases Int.natAbs_eq (v j) with h2 | h2 <;> omega
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have : (L : ℤ) * k ≤ -(L : ℤ) := by nlinarith
      omega
    · have : (L : ℤ) ≤ (L : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  omega

private lemma toTorus_ne_zero_of_mem_support (C : FiniteRangeCoupling d) {L : ℕ}
    (hL : C.range < L) {u : Fin d → ℤ} (hu : u ∈ C.support) :
    toTorus L u ≠ 0 := by
  intro h0
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have hpos : 0 < C.J 0 := (C.hJ_support 0).mp hu
    rw [C.hJ_zero] at hpos
    exact lt_irrefl 0 hpos
  have hex : ∃ j : Fin d, u j ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hu_ne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hle : (u j).natAbs ≤ C.range :=
    le_trans (Finset.le_sup (f := fun j => (u j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun u => Finset.univ.sup fun j => (u j).natAbs) hu)
  have hmod : (u j : ZMod L) = 0 := congr_fun h0 j
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u j) L).mp hmod
  have hbd : -(L : ℤ) < u j ∧ u j < (L : ℤ) := by
    rcases Int.natAbs_eq (u j) with h1 | h1 <;> omega
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have : (L : ℤ) * k ≤ -(L : ℤ) := by nlinarith
      omega
    · have : (L : ℤ) ≤ (L : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  omega

private lemma boxCube_eq_latticeCube (n : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.Icc 0 (n : ℤ)) = latticeCube d (n + 1) := by
  ext x
  rw [Fintype.mem_piFinset, mem_latticeCube_iff]
  simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
  exact forall_congr' fun j => by omega

private lemma boxCube_zero :
    (Fintype.piFinset fun _ : Fin d => Finset.Icc 0 ((0 : ℕ) : ℤ)) = {(0 : Fin d → ℤ)} := by
  ext x
  rw [Fintype.mem_piFinset, Finset.mem_singleton]
  simp only [Nat.cast_zero, Finset.mem_Icc]
  constructor
  · intro h; funext j; simp only [Pi.zero_apply]; have := h j; omega
  · rintro rfl j; simp

private lemma cubeCoef_zero (ℓ L : ℕ) (x : TorusSite d L) (p : TorusSite d L × Fin ℓ) :
    cubeCoef ℓ 0 x p = if x = p.1 then 1 else 0 := by
  unfold cubeCoef wrapCoef
  rw [boxCube_zero, Finset.sum_singleton]
  have h0 : (fun j : Fin d => (((0 : Fin d → ℤ) j : ℤ) : ZMod L)) = 0 := by funext j; simp
  rw [h0, add_zero]

private def extCoef {ℓ : ℕ} (A : Finset (Fin d → ℤ)) (f : A × Fin ℓ → ℝ) :
    (Fin d → ℤ) → Fin ℓ → ℝ :=
  fun u i => if hu : u ∈ A then f (⟨u, hu⟩, i) else 0

private lemma wrapCoef_eq_of_subset {L ℓ : ℕ} {A S : Finset (Fin d → ℤ)} (hAS : A ⊆ S)
    {v : (Fin d → ℤ) → Fin ℓ → ℝ} (hv : ∀ u ∉ A, ∀ i, v u i = 0) (y : TorusSite d L) :
    wrapCoef S v y = wrapCoef A v y := by
  funext p
  unfold wrapCoef
  symm
  refine Finset.sum_subset hAS fun u _ huA => ?_
  simp [hv u huA p.2]

private lemma sum_extCoef_eq {ℓ : ℕ} {A S : Finset (Fin d → ℤ)} (hAS : A ⊆ S)
    (f : A × Fin ℓ → ℝ) :
    ∑ u ∈ S, ∑ i : Fin ℓ, extCoef A f u i = ∑ a : A × Fin ℓ, f a := by
  have h1 : ∑ u ∈ S, ∑ i : Fin ℓ, extCoef A f u i = ∑ u ∈ A, ∑ i : Fin ℓ, extCoef A f u i := by
    symm
    refine Finset.sum_subset hAS fun u _ huA => ?_
    exact Finset.sum_eq_zero fun i _ => by simp [extCoef, huA]
  rw [h1, ← Finset.sum_coe_sort A, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  simp [extCoef, u.2]

private lemma cubeCoef_eq_wrapCoef (ℓ L n : ℕ) (y : TorusSite d L) :
    cubeCoef ℓ n y =
      wrapCoef (latticeCube d (n + 1)) (extCoef (latticeCube d (n + 1)) (fun _ => 1)) y := by
  funext p
  unfold cubeCoef wrapCoef
  rw [boxCube_eq_latticeCube]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp [extCoef, hu]

/-- The matrix `M` on lattice slots `A × Fin ℓ` embedded into the torus with shift `y`. -/
private def shiftMat (L ℓ : ℕ) (A : Finset (Fin d → ℤ)) (M : Matrix (A × Fin ℓ) (A × Fin ℓ) ℝ)
    (y : TorusSite d L) : Matrix (TorusSite d L × Fin ℓ) (TorusSite d L × Fin ℓ) ℝ :=
  fun p q =>
    ∑ u : A, ∑ v : A,
      if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then M (u, p.2) (v, q.2) else 0

private lemma vecMulVec_wrapCoef_eq_shiftMat {L ℓ : ℕ} (A : Finset (Fin d → ℤ))
    (f : A × Fin ℓ → ℝ) (y : TorusSite d L) :
    Matrix.vecMulVec (wrapCoef A (extCoef A f) y) (wrapCoef A (extCoef A f) y) =
      shiftMat L ℓ A (Matrix.vecMulVec f f) y := by
  ext p q
  simp only [Matrix.vecMulVec_apply, wrapCoef, shiftMat]
  rw [Finset.sum_mul, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [extCoef, u.2, v.2, ↓reduceDIte, toTorus_eq]
  split_ifs <;> simp_all

private lemma vecMulVec_cubeCoef_eq_shiftMat (ℓ L n : ℕ) (y : TorusSite d L) :
    Matrix.vecMulVec (cubeCoef ℓ n y) (cubeCoef ℓ n y) =
      shiftMat L ℓ (latticeCube d (n + 1)) (fun _ _ => 1) y := by
  rw [cubeCoef_eq_wrapCoef, vecMulVec_wrapCoef_eq_shiftMat]
  congr 1
  ext a b
  simp [Matrix.vecMulVec_apply]

private lemma shiftMat_sum {L ℓ : ℕ} {ι : Type*} (A : Finset (Fin d → ℤ)) (s : Finset ι)
    (M : ι → Matrix (A × Fin ℓ) (A × Fin ℓ) ℝ) (y : TorusSite d L) :
    shiftMat L ℓ A (∑ k ∈ s, M k) y = ∑ k ∈ s, shiftMat L ℓ A (M k) y := by
  ext p q
  simp only [shiftMat, Matrix.sum_apply]
  have hite : ∀ u v : A,
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
        then ∑ k ∈ s, M k (u, p.2) (v, q.2) else 0) =
      ∑ k ∈ s, if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
        then M k (u, p.2) (v, q.2) else 0 := fun u v => by
    split_ifs <;> simp
  simp_rw [hite]
  calc ∑ u : A, ∑ v : A, ∑ k ∈ s,
        (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then M k (u, p.2) (v, q.2) else 0)
    _ = ∑ u : A, ∑ k ∈ s, ∑ v : A,
        (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then M k (u, p.2) (v, q.2) else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ u : A, ∑ v : A,
        (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then M k (u, p.2) (v, q.2) else 0) :=
        Finset.sum_comm

private lemma shiftMat_neg {L ℓ : ℕ} (A : Finset (Fin d → ℤ))
    (M : Matrix (A × Fin ℓ) (A × Fin ℓ) ℝ) (y : TorusSite d L) :
    shiftMat L ℓ A (-M) y = -shiftMat L ℓ A M y := by
  ext p q
  simp only [shiftMat, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

private lemma trace_neg_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (-M).trace = -M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.neg_apply, Finset.sum_neg_distrib]

private lemma trace_sum_shiftMat {L ℓ : ℕ} [NeZero L] (A : Finset (Fin d → ℤ))
    (hInj : Set.InjOn (toTorus L) (A : Set (Fin d → ℤ)))
    (M : Matrix (A × Fin ℓ) (A × Fin ℓ) ℝ) :
    (∑ y : TorusSite d L, shiftMat L ℓ A M y).trace = (L : ℝ) ^ d * M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, shiftMat]
  rw [Finset.sum_comm]
  have hinner : ∀ y : TorusSite d L,
      ∑ p : TorusSite d L × Fin ℓ, ∑ u : A, ∑ v : A,
        (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = p.1 then M (u, p.2) (v, p.2) else 0) =
      ∑ a : A × Fin ℓ, M a a := by
    intro y
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc ∑ x : TorusSite d L, ∑ i : Fin ℓ, ∑ u : A, ∑ v : A,
          (if y + toTorus L u.1 = x ∧ y + toTorus L v.1 = x then M (u, i) (v, i) else 0)
      _ = ∑ i : Fin ℓ, ∑ x : TorusSite d L, ∑ u : A, ∑ v : A,
          (if y + toTorus L u.1 = x ∧ y + toTorus L v.1 = x then M (u, i) (v, i) else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin ℓ, ∑ u : A, ∑ v : A, ∑ x : TorusSite d L,
          (if y + toTorus L u.1 = x ∧ y + toTorus L v.1 = x then M (u, i) (v, i) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : A, ∑ i : Fin ℓ, ∑ v : A, ∑ x : TorusSite d L,
          (if y + toTorus L u.1 = x ∧ y + toTorus L v.1 = x then M (u, i) (v, i) else 0) :=
          Finset.sum_comm
      _ = ∑ u : A, ∑ i : Fin ℓ, M (u, i) (u, i) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single (y + toTorus L u.1)]
            · simp
            · intro x _ hx; rw [if_neg]; rintro ⟨h1, _⟩; exact hx h1.symm
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v _ hvu
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [if_neg]; rintro ⟨h1, h2⟩
            apply hvu
            exact Subtype.ext (hInj v.2 u.2 (add_left_cancel (h2.trans h1.symm)))
          · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (TorusSite d L) = L ^ d := by
    simp [TorusSite, ZMod.card]
  rw [hcard, Nat.cast_pow]

/-- The bond adjacency matrix on torus slots weighted by `collarWeight C m`. -/
private def bondTorusMat (C : FiniteRangeCoupling d) (m L ℓ : ℕ) :
    Matrix (TorusSite d L × Fin ℓ) (TorusSite d L × Fin ℓ) ℝ :=
  fun p q => ∑ u ∈ C.support, if p.1 + toTorus L u = q.1 then collarWeight C m u else 0

private lemma trace_bondTorusMat (C : FiniteRangeCoupling d) (m L ℓ : ℕ) [NeZero L]
    (hL : C.range < L) :
    (bondTorusMat C m L ℓ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, bondTorusMat]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun u hu => ?_
  rw [if_neg]
  intro h
  exact toTorus_ne_zero_of_mem_support C hL hu (add_left_cancel (h.trans (add_zero p.1).symm))

private lemma sum_bond_slotSum (C : FiniteRangeCoupling d) (m L : ℕ) [NeZero L] (a : Fin 3) :
    ∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
      (slotSum (cubeCoef C.S_twice 0 x) a *
        slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) =
    slotQuad (bondTorusMat C m L C.S_twice) a := by
  simp_rw [slotSum_mul_slotSum, ← slotQuad_smul, ← slotQuad_sum]
  congr 1
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    cubeCoef_zero, bondTorusMat, toTorus_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  have hinner : ∑ x : TorusSite d L,
      ((if x = p.1 then (1 : ℝ) else 0) * (if x + (fun j => (u j : ZMod L)) = q.1 then 1 else 0)) =
      if p.1 + (fun j => (u j : ZMod L)) = q.1 then 1 else 0 := by
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner]
  by_cases h : p.1 + (fun j => (u j : ZMod L)) = q.1 <;> simp [h]

/-- Sum of rank-one indicator matrices of translates of `{0, ..., n}^d` on the torus. -/
private def cubeSqMat (d L ℓ n : ℕ) [NeZero L] :
    Matrix (TorusSite d L × Fin ℓ) (TorusSite d L × Fin ℓ) ℝ :=
  ∑ y : TorusSite d L, Matrix.vecMulVec (cubeCoef ℓ n y) (cubeCoef ℓ n y)

private lemma cubeSqMat_eq_sum_shiftMat (d L ℓ n : ℕ) [NeZero L] :
    cubeSqMat d L ℓ n =
      ∑ y : TorusSite d L, shiftMat L ℓ (latticeCube d (n + 1)) (fun _ _ => 1) y := by
  unfold cubeSqMat
  refine Finset.sum_congr rfl fun y _ => vecMulVec_cubeCoef_eq_shiftMat ℓ L n y

private lemma sum_cubeCoef_slotSum_sq (d L ℓ n : ℕ) [NeZero L] (a : Fin 3) :
    ∑ y : TorusSite d L, slotSum (cubeCoef ℓ n y) a ^ 2 =
      slotQuad (cubeSqMat d L ℓ n) a := by
  simp_rw [slotSum_sq]
  rw [← slotQuad_sum]
  rfl

private lemma trace_cubeSqMat (d L ℓ n : ℕ) [NeZero L]
    (hInj : Set.InjOn (toTorus L) ((latticeCube d (n + 1) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) :
    (cubeSqMat d L ℓ n).trace =
      (L : ℝ) ^ d * (Fintype.card (latticeCube d (n + 1) × Fin ℓ) : ℝ) := by
  rw [cubeSqMat_eq_sum_shiftMat, trace_sum_shiftMat (latticeCube d (n + 1)) hInj (fun _ _ => 1)]
  simp [Matrix.trace, Matrix.diag]

private lemma trace_shift_sub_bond_cube (C : FiniteRangeCoupling d) (m L ℓ n : ℕ) [NeZero L]
    (A : Finset (Fin d → ℤ))
    (hInjA : Set.InjOn (toTorus L) (A : Set (Fin d → ℤ)))
    (hInjCube : Set.InjOn (toTorus L) ((latticeCube d (n + 1) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
    (hL_range : C.range < L)
    (M : Matrix (A × Fin ℓ) (A × Fin ℓ) ℝ) (c β : ℝ) :
    (∑ y : TorusSite d L, shiftMat L ℓ A M y).trace -
      (c • bondTorusMat C m L ℓ - β • cubeSqMat d L ℓ n).trace =
    (L : ℝ) ^ d * (M.trace + β * (Fintype.card (latticeCube d (n + 1) × Fin ℓ) : ℝ)) := by
  rw [trace_sum_shiftMat A hInjA M]
  have hsub : (c • bondTorusMat C m L ℓ - β • cubeSqMat d L ℓ n).trace =
      c * (bondTorusMat C m L ℓ).trace - β * (cubeSqMat d L ℓ n).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsub, trace_bondTorusMat C m L ℓ hL_range, trace_cubeSqMat d L ℓ n hInjCube]
  ring

private lemma count_collar_shift (b₀ r : ℕ) (u : Fin d → ℤ) :
    ((latticeCollar d b₀ r).filter fun p => p + u ∈ latticeCollar d b₀ r).card =
      ∏ a : Fin d, (b₀ + 2 * r - (u a).natAbs) := by
  let I : Fin d → Finset ℤ := fun a =>
    (Finset.Ico (-(r : ℤ)) ((b₀ : ℤ) + (r : ℤ))).filter
      fun t => -(r : ℤ) ≤ t + u a ∧ t + u a < (b₀ : ℤ) + (r : ℤ)
  have hset : ((latticeCollar d b₀ r).filter fun p => p + u ∈ latticeCollar d b₀ r) =
      Fintype.piFinset I := by
    ext p
    simp only [Finset.mem_filter, Fintype.mem_piFinset, I, Finset.mem_Ico,
      mem_latticeCollar_iff, Pi.add_apply]
    exact ⟨fun ⟨h1, h2⟩ a => ⟨h1 a, h2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  rw [hset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun a _ => ?_
  let z : ℤ := u a
  let offset : ℤ := if z < 0 then (z.natAbs : ℤ) else 0
  let f : ℕ → ℤ := fun k => -(r : ℤ) + offset + (k : ℤ)
  have hI : I a = (Finset.range (b₀ + 2 * r - z.natAbs)).image f := by
    ext t
    simp only [I, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range, f,
      offset, z]
    rcases Int.natAbs_eq (u a) with hpos | hneg
    · have hnotlt : ¬ u a < 0 := by omega
      simp only [hnotlt, ↓reduceIte, add_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        refine ⟨(t + (r : ℤ)).toNat, ?_, ?_⟩ <;> omega
      · rintro ⟨k, hk, rfl⟩
        omega
    · by_cases hlt : u a < 0
      · simp only [hlt, ↓reduceIte]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          refine ⟨(t + (r : ℤ) - ((u a).natAbs : ℤ)).toNat, ?_, ?_⟩ <;> omega
        · rintro ⟨k, hk, rfl⟩
          omega
      · simp only [hlt, ↓reduceIte, add_zero]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          refine ⟨(t + (r : ℤ)).toNat, ?_, ?_⟩ <;> omega
        · rintro ⟨k, hk, rfl⟩
          omega
  rw [hI, Finset.card_image_of_injective _ (fun k₁ k₂ h => by dsimp [f] at h; omega),
      Finset.card_range]

private lemma sum_shift_collar_J (C : FiniteRangeCoupling d) (b₀ r L ℓ : ℕ) [NeZero L]
    (p q : TorusSite d L × Fin ℓ) :
    ∑ y : TorusSite d L, ∑ u : latticeCollar d b₀ r, ∑ v : latticeCollar d b₀ r,
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0) =
    bondTorusMat C (b₀ + 2 * r) L ℓ p q := by
  calc ∑ y : TorusSite d L, ∑ u : latticeCollar d b₀ r, ∑ v : latticeCollar d b₀ r,
        (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
    _ = ∑ u : latticeCollar d b₀ r, ∑ v : latticeCollar d b₀ r, ∑ y : TorusSite d L,
        (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : latticeCollar d b₀ r, ∑ v : latticeCollar d b₀ r,
        (if p.1 + toTorus L (v.1 - u.1) = q.1 then C.J (v.1 - u.1) else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single (p.1 - toTorus L u.1)]
        · have heq1 : (p.1 - toTorus L u.1) + toTorus L u.1 = p.1 := sub_add_cancel _ _
          have heq2 : (p.1 - toTorus L u.1) + toTorus L v.1 = p.1 + toTorus L (v.1 - u.1) := by
            rw [toTorus_sub]; abel
          simp [heq1, heq2]
        · intro y _ hy
          rw [if_neg]; rintro ⟨h1, _⟩
          exact hy (eq_sub_of_add_eq h1)
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ u ∈ latticeCollar d b₀ r, ∑ v ∈ latticeCollar d b₀ r,
        ∑ w ∈ C.support,
          (if p.1 + toTorus L w = q.1 then C.J w else 0) * (if v - u = w then (1 : ℝ) else 0) := by
        rw [Finset.sum_coe_sort (latticeCollar d b₀ r)
          (fun u => ∑ v : latticeCollar d b₀ r,
            if p.1 + toTorus L (v.1 - u) = q.1 then C.J (v.1 - u) else 0)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_coe_sort (latticeCollar d b₀ r)
          (fun v => if p.1 + toTorus L (v - u) = q.1 then C.J (v - u) else 0)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hmem : v - u ∈ C.support
        · rw [Finset.sum_eq_single (v - u)]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd hmem h
        · have hJ0 : C.J (v - u) = 0 := by
            have h1 := C.hJ_nonneg (v - u)
            have h2 : ¬ 0 < C.J (v - u) := mt (C.hJ_support (v - u)).mpr hmem
            linarith
          rw [hJ0, ite_self]
          symm
          exact Finset.sum_eq_zero fun w hw => by
            have hne : v - u ≠ w := fun h => hmem (h ▸ hw)
            simp [hne]
    _ = ∑ w ∈ C.support,
        (if p.1 + toTorus L w = q.1 then C.J w else 0) *
          ∑ u ∈ latticeCollar d b₀ r, ∑ v ∈ latticeCollar d b₀ r,
            (if v - u = w then (1 : ℝ) else 0) := by
        have hswap : ∀ u ∈ latticeCollar d b₀ r,
            ∑ v ∈ latticeCollar d b₀ r, ∑ w ∈ C.support,
              (if p.1 + toTorus L w = q.1 then C.J w else 0) * (if v - u = w then (1 : ℝ) else 0) =
            ∑ w ∈ C.support, ∑ v ∈ latticeCollar d b₀ r,
              (if p.1 + toTorus L w = q.1 then C.J w else 0) * (if v - u = w then (1 : ℝ) else 0) :=
          fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ = bondTorusMat C (b₀ + 2 * r) L ℓ p q := by
        unfold bondTorusMat collarWeight
        refine Finset.sum_congr rfl fun w _ => ?_
        have hcnt : ∑ u ∈ latticeCollar d b₀ r, ∑ v ∈ latticeCollar d b₀ r,
            (if v - u = w then (1 : ℝ) else 0) =
            ∏ a : Fin d, ((b₀ + 2 * r - (w a).natAbs : ℕ) : ℝ) := by
          have hinner : ∀ u ∈ latticeCollar d b₀ r,
              ∑ v ∈ latticeCollar d b₀ r, (if v - u = w then (1 : ℝ) else 0) =
              if u + w ∈ latticeCollar d b₀ r then 1 else 0 := by
            intro u _
            by_cases huw : u + w ∈ latticeCollar d b₀ r
            · rw [if_pos huw, Finset.sum_eq_single (u + w)]
              · simp
              · intro v _ hv
                rw [if_neg]; intro h
                exact hv (by rw [← h]; abel)
              · intro h; exact absurd huw h
            · rw [if_neg huw]
              exact Finset.sum_eq_zero fun v hv => by
                rw [if_neg]; intro h; apply huw
                have heq : u + w = v := by rw [← h]; abel
                rwa [heq]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, count_collar_shift, Nat.cast_prod]
        rw [hcnt]
        split_ifs <;> simp

private lemma sum_bigCube_site_filter_shift {b₀ r W' : ℕ} (hW : 2 * (b₀ + 2 * r) ≤ W')
    (s : latticeCube d (W' - (b₀ + 2 * r) + 1)) (g : latticeCube d W' → ℝ) :
    ∑ p : latticeCube d W',
      (if (fun j => p.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r then g p else 0) =
    ∑ p' : latticeCollar d b₀ r,
      g ⟨fun j => p'.1 j + s.1 j + (r : ℤ),
        mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.2 s.2⟩ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun p' _ => ⟨fun j => p'.1 j + s.1 j + (r : ℤ),
      mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.2 s.2⟩)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p' _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    convert p'.2 using 1
    funext j; ring
  · intro p₁ _ p₂ _ h
    apply Subtype.ext
    funext j
    have hj := congr_fun (congr_arg Subtype.val h) j
    dsimp at hj
    omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨⟨fun j => p.1 j - s.1 j - (r : ℤ), hp.2⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    funext j; dsimp; ring

private lemma sum_bigCube_filter_shift {b₀ r W' ℓ : ℕ} (hW : 2 * (b₀ + 2 * r) ≤ W')
    (s : latticeCube d (W' - (b₀ + 2 * r) + 1)) (g : latticeCube d W' × Fin ℓ → ℝ) :
    ∑ p : latticeCube d W' × Fin ℓ,
      (if (fun j => p.1.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r then g p else 0) =
    ∑ p' : latticeCollar d b₀ r × Fin ℓ,
      g (⟨fun j => p'.1.1 j + s.1 j + (r : ℤ),
          mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.1.2 s.2⟩, p'.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ p : latticeCube d W',
      ∑ i : Fin ℓ, (if (fun j => p.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
        then g (p, i) else 0) =
      if (fun j => p.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
        then ∑ i : Fin ℓ, g (p, i) else 0 := fun p => by
    split_ifs <;> simp
  simp_rw [h1]
  exact sum_bigCube_site_filter_shift hW s (fun p => ∑ i : Fin ℓ, g (p, i))

/-! ### Off-diagonal coefficient and quadratic form identities for collar and large-cube matrices -/

/-- Averaged shifted collar bond weight on `latticeCube d (W + 1) × Fin C.slotMult`. -/
private def collarAvgWeight (C : FiniteRangeCoupling d) (b₀ r W : ℕ) (c : ℝ) :
    latticeCube d (W + 1) × Fin C.slotMult → latticeCube d (W + 1) × Fin C.slotMult → ℝ :=
  fun a b =>
    (c / (((W + 1 - (b₀ + 2 * r) + 1) ^ d : ℕ) : ℝ)) *
      ∑ s : latticeCube d (W + 1 - (b₀ + 2 * r) + 1),
        if (fun j => a.1.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r ∧
           (fun j => b.1.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
        then C.J (b.1.1 - a.1.1) else 0

private lemma collarAvgWeight_symm (C : FiniteRangeCoupling d) (b₀ r W : ℕ) (c : ℝ)
    (a b : latticeCube d (W + 1) × Fin C.slotMult) :
    collarAvgWeight C b₀ r W c a b = collarAvgWeight C b₀ r W c b a := by
  unfold collarAvgWeight
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : (fun j => a.1.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r ∧
      (fun j => b.1.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, ← neg_sub a.1.1 b.1.1, C.hJ_symm]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

private lemma collar_Q_offDiag (C : FiniteRangeCoupling d) (b b₀ r L : ℕ) [NeZero L]
    (hb : b + 1 ≤ b₀) (c β : ℝ) :
    let Collar := latticeCollar d b₀ r
    let CoreOur := latticeCube d (b + 1)
    let Q : Matrix (Collar × Fin C.slotMult) (Collar × Fin C.slotMult) ℝ :=
      c • bondSlotLaplacian C Collar - β • coreCompleteLaplacian C.slotMult CoreOur Collar
    ∀ p q : TorusSite d L × Fin C.slotMult, p ≠ q →
      (∑ y : TorusSite d L, shiftMat L C.slotMult Collar (-Q) y) p q =
        (c • bondTorusMat C (b₀ + 2 * r) L C.slotMult - β • cubeSqMat d L C.slotMult b) p q := by
  intro Collar CoreOur Q p q hpq
  have hCoreSub : CoreOur ⊆ Collar := by
    intro x hx
    rw [mem_latticeCube_iff] at hx
    rw [mem_latticeCollar_iff]
    intro j; have := hx j; omega
  have hterm : ∀ (y : TorusSite d L) (u v : Collar),
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
        then (-Q) (u, p.2) (v, q.2) else 0) =
      c * (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0) -
      β * (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
            then (if u.1 ∈ CoreOur ∧ v.1 ∈ CoreOur then (1 : ℝ) else 0) else 0) := by
    intro y u v
    by_cases hcond : y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
    · have hne : ((u, p.2) : Collar × Fin C.slotMult) ≠ (v, q.2) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hu, hi⟩
        apply hpq
        exact Prod.ext (hcond.1.symm.trans (by rw [hu, hcond.2])) hi
      simp only [if_pos hcond, Q, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, bondSlotLaplacian, coreCompleteLaplacian, graphLaplacian, Matrix.of_apply,
        if_neg hne]
      ring
    · simp only [if_neg hcond, mul_zero, sub_self]
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, shiftMat]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_shift_collar_J C b₀ r L C.slotMult p q]
  congr 1
  congr 1
  rw [cubeSqMat_eq_sum_shiftMat]
  simp only [Matrix.sum_apply, shiftMat]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hL_coe : (∑ u : Collar, ∑ v : Collar,
      if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
      then (if u.1 ∈ CoreOur ∧ v.1 ∈ CoreOur then (1 : ℝ) else 0) else 0) =
    ∑ u ∈ Collar, ∑ v ∈ Collar,
      if y + toTorus L u = p.1 ∧ y + toTorus L v = q.1
      then (if u ∈ CoreOur ∧ v ∈ CoreOur then (1 : ℝ) else 0) else 0 := by
    rw [Finset.sum_coe_sort Collar (fun u => ∑ v : Collar,
      if y + toTorus L u = p.1 ∧ y + toTorus L v.1 = q.1
      then (if u ∈ CoreOur ∧ v.1 ∈ CoreOur then (1 : ℝ) else 0) else 0)]
    exact Finset.sum_congr rfl fun u _ =>
      Finset.sum_coe_sort Collar (fun v =>
        if y + toTorus L u = p.1 ∧ y + toTorus L v = q.1
        then (if u ∈ CoreOur ∧ v ∈ CoreOur then (1 : ℝ) else 0) else 0)
  have hR_coe : (∑ u : CoreOur, ∑ v : CoreOur,
      if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then (1 : ℝ) else 0) =
    ∑ u ∈ CoreOur, ∑ v ∈ CoreOur,
      if y + toTorus L u = p.1 ∧ y + toTorus L v = q.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_coe_sort CoreOur (fun u => ∑ v : CoreOur,
      if y + toTorus L u = p.1 ∧ y + toTorus L v.1 = q.1 then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun u _ =>
      Finset.sum_coe_sort CoreOur (fun v =>
        if y + toTorus L u = p.1 ∧ y + toTorus L v = q.1 then (1 : ℝ) else 0)
  have hmid : (∑ u ∈ Collar, ∑ v ∈ Collar,
      if y + toTorus L u = p.1 ∧ y + toTorus L v = q.1
      then (if u ∈ CoreOur ∧ v ∈ CoreOur then (1 : ℝ) else 0) else 0) =
    ∑ u ∈ CoreOur, ∑ v ∈ CoreOur,
      if y + toTorus L u = p.1 ∧ y + toTorus L v = q.1 then (1 : ℝ) else 0 := by
    symm
    refine Finset.sum_subset_zero_on_sdiff hCoreSub ?_ ?_
    · intro u hu
      rw [Finset.mem_sdiff] at hu
      exact Finset.sum_eq_zero fun v _ => by
        rw [if_neg (fun h : u ∈ CoreOur ∧ v ∈ CoreOur => hu.2 h.1), ite_self]
    · intro u hu
      refine Finset.sum_subset_zero_on_sdiff hCoreSub ?_ ?_
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        rw [if_neg (fun h : u ∈ CoreOur ∧ v ∈ CoreOur => hv.2 h.2), ite_self]
      · intro v hv
        rw [if_pos (And.intro hu hv)]
  exact (hL_coe.trans hmid).trans hR_coe.symm

private lemma collar_R_quad_eq (C : FiniteRangeCoupling d) (b₀ r W : ℕ)
    (hW : 2 * (b₀ + 2 * r) ≤ W + 1) (c : ℝ)
    (f : latticeCube d (W + 1) × Fin C.slotMult → ℝ) :
    let m := b₀ + 2 * r
    let Collar := latticeCollar d b₀ r
    let BigCube := latticeCube d (W + 1)
    let Shifts := latticeCube d (W + 1 - m + 1)
    let n_collar : ℕ := (W + 1 - m + 1) ^ d
    dotProduct f ((graphLaplacian (collarAvgWeight C b₀ r W c)).mulVec f) =
      (c / (n_collar : ℝ)) * ∑ s : Shifts,
        ∑ p' : Collar × Fin C.slotMult, ∑ q' : Collar × Fin C.slotMult,
          (1 / 2 : ℝ) * C.J (q'.1.1 - p'.1.1) *
            (f (⟨fun j => p'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.1.2 s.2⟩, p'.2) -
             f (⟨fun j => q'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW q'.1.2 s.2⟩, q'.2)) ^ 2 := by
  intro m Collar BigCube Shifts n_collar
  rw [graphLaplacian_quadForm (collarAvgWeight C b₀ r W c) (collarAvgWeight_symm C b₀ r W c) f]
  calc (1 / 2 : ℝ) * ∑ p : BigCube × Fin C.slotMult, ∑ q : BigCube × Fin C.slotMult,
        collarAvgWeight C b₀ r W c p q * (f p - f q) ^ 2
    _ = (c / (n_collar : ℝ)) * ∑ p : BigCube × Fin C.slotMult, ∑ q : BigCube × Fin C.slotMult,
        ∑ s : Shifts,
          if (fun j => p.1.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
             (fun j => q.1.1 j - s.1 j - (r : ℤ)) ∈ Collar
          then (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f p - f q) ^ 2 else 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [collarAvgWeight, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
    _ = (c / (n_collar : ℝ)) * ∑ s : Shifts,
        ∑ p : BigCube × Fin C.slotMult, ∑ q : BigCube × Fin C.slotMult,
          if (fun j => p.1.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
             (fun j => q.1.1 j - s.1 j - (r : ℤ)) ∈ Collar
          then (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f p - f q) ^ 2 else 0 := by
        congr 1
        calc ∑ p : BigCube × Fin C.slotMult, ∑ q : BigCube × Fin C.slotMult, ∑ s : Shifts, _
          _ = ∑ p : BigCube × Fin C.slotMult, ∑ s : Shifts, ∑ q : BigCube × Fin C.slotMult, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ s : Shifts, ∑ p : BigCube × Fin C.slotMult, ∑ q : BigCube × Fin C.slotMult, _ :=
              Finset.sum_comm
    _ = (c / (n_collar : ℝ)) * ∑ s : Shifts,
        ∑ p' : Collar × Fin C.slotMult, ∑ q' : Collar × Fin C.slotMult,
          (1 / 2 : ℝ) * C.J (q'.1.1 - p'.1.1) *
            (f (⟨fun j => p'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.1.2 s.2⟩, p'.2) -
             f (⟨fun j => q'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW q'.1.2 s.2⟩, q'.2)) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsplit : ∀ p : BigCube × Fin C.slotMult,
            (∑ q : BigCube × Fin C.slotMult,
              if (fun j => p.1.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
                 (fun j => q.1.1 j - s.1 j - (r : ℤ)) ∈ Collar
              then (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f p - f q) ^ 2 else 0) =
            if (fun j => p.1.1 j - s.1 j - (r : ℤ)) ∈ Collar then
              ∑ q : BigCube × Fin C.slotMult,
                if (fun j => q.1.1 j - s.1 j - (r : ℤ)) ∈ Collar
                then (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f p - f q) ^ 2 else 0
            else 0 := fun p => by
          by_cases hp : (fun j => p.1.1 j - s.1 j - (r : ℤ)) ∈ Collar <;> simp [hp]
        simp_rw [hsplit]
        rw [sum_bigCube_filter_shift hW s]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [sum_bigCube_filter_shift hW s]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have hdiff : (fun j => q'.1.1 j + s.1 j + (r : ℤ)) -
            (fun j => p'.1.1 j + s.1 j + (r : ℤ)) = q'.1.1 - p'.1.1 := by
          funext j; dsimp; ring
        rw [hdiff]

private lemma sum_shift_bigCube_collar_J_single (C : FiniteRangeCoupling d) (b₀ r W L ℓ : ℕ)
    [NeZero L] (hW : 2 * (b₀ + 2 * r) ≤ W + 1)
    (s : latticeCube d (W + 1 - (b₀ + 2 * r) + 1)) (p q : TorusSite d L × Fin ℓ) :
    ∑ y : TorusSite d L, ∑ u : latticeCube d (W + 1), ∑ v : latticeCube d (W + 1),
      (if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r ∧
          (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
       then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
       else 0) =
    bondTorusMat C (b₀ + 2 * r) L ℓ p q := by
  have hys : ∀ y : TorusSite d L,
      ∑ u : latticeCube d (W + 1), ∑ v : latticeCube d (W + 1),
        (if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r ∧
            (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
         then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
         else 0) =
      ∑ u' : latticeCollar d b₀ r, ∑ v' : latticeCollar d b₀ r,
        if (y + toTorus L (fun j => s.1 j + (r : ℤ))) + toTorus L u'.1 = p.1 ∧
           (y + toTorus L (fun j => s.1 j + (r : ℤ))) + toTorus L v'.1 = q.1
        then C.J (v'.1 - u'.1) else 0 := by
    intro y
    have h1 : ∀ u : latticeCube d (W + 1),
        (∑ v : latticeCube d (W + 1),
          if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r ∧
             (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
          then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
          else 0) =
        if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r then
          ∑ v : latticeCube d (W + 1),
            if (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
            then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
            else 0
        else 0 := fun u => by
      by_cases hu : (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
      · rw [if_pos hu]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
        · rw [if_pos (And.intro hu hv), if_pos hv]
        · rw [if_neg (fun h => hv h.2), if_neg hv]
      · rw [if_neg hu]
        exact Finset.sum_eq_zero fun v _ => if_neg (fun h => hu h.1)
    rw [Finset.sum_congr rfl fun u _ => h1 u]
    rw [sum_bigCube_site_filter_shift hW s (fun u => ∑ v : latticeCube d (W + 1),
      if (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ latticeCollar d b₀ r
      then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
      else 0)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only
    rw [sum_bigCube_site_filter_shift hW s (fun v =>
      if y + toTorus L (fun j => u'.1 j + s.1 j + (r : ℤ)) = p.1 ∧ y + toTorus L v.1 = q.1
      then C.J (v.1 - (fun j => u'.1 j + s.1 j + (r : ℤ))) else 0)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    dsimp only
    have hdiff : (fun j => v'.1 j + s.1 j + (r : ℤ)) - (fun j => u'.1 j + s.1 j + (r : ℤ)) =
        v'.1 - u'.1 := by
      funext j; dsimp; ring
    have hadd : ∀ w : Fin d → ℤ,
        y + toTorus L (fun j => w j + s.1 j + (r : ℤ)) =
          (y + toTorus L (fun j => s.1 j + (r : ℤ))) + toTorus L w := fun w => by
      funext j; simp only [Pi.add_apply, toTorus, Int.cast_add]; ring
    rw [hdiff, hadd u'.1, hadd v'.1]
  rw [Finset.sum_congr rfl fun y _ => hys y]
  have hshift := Equiv.sum_comp (Equiv.addRight (toTorus L (fun j => s.1 j + (r : ℤ))))
    (fun y' : TorusSite d L => ∑ u' : latticeCollar d b₀ r, ∑ v' : latticeCollar d b₀ r,
      if y' + toTorus L u'.1 = p.1 ∧ y' + toTorus L v'.1 = q.1 then C.J (v'.1 - u'.1) else 0)
  exact hshift.trans (sum_shift_collar_J C b₀ r L ℓ p q)

private lemma collar_R_offDiag (C : FiniteRangeCoupling d) (b₀ r W L : ℕ) [NeZero L]
    (hW : 2 * (b₀ + 2 * r) ≤ W + 1) (c γ : ℝ) :
    let BigCube := latticeCube d (W + 1)
    let R : Matrix (BigCube × Fin C.slotMult) (BigCube × Fin C.slotMult) ℝ :=
      γ • coreCompleteLaplacian C.slotMult BigCube BigCube -
        graphLaplacian (collarAvgWeight C b₀ r W c)
    ∀ p q : TorusSite d L × Fin C.slotMult, p ≠ q →
      (∑ y : TorusSite d L, shiftMat L C.slotMult BigCube R y) p q =
        (c • bondTorusMat C (b₀ + 2 * r) L C.slotMult - γ • cubeSqMat d L C.slotMult W) p q := by
  intro BigCube R p q hpq
  let m := b₀ + 2 * r
  let Collar := latticeCollar d b₀ r
  let Shifts := latticeCube d (W + 1 - m + 1)
  let n_collar : ℕ := (W + 1 - m + 1) ^ d
  have hterm : ∀ (y : TorusSite d L) (u v : BigCube),
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
        then R (u, p.2) (v, q.2) else 0) =
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
        then collarAvgWeight C b₀ r W c (u, p.2) (v, q.2) else 0) -
      γ * (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then (1 : ℝ) else 0) := by
    intro y u v
    by_cases hcond : y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
    · have hne : ((u, p.2) : BigCube × Fin C.slotMult) ≠ (v, q.2) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hu, hi⟩
        apply hpq
        exact Prod.ext (hcond.1.symm.trans (by rw [hu, hcond.2])) hi
      simp only [if_pos hcond, R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        coreCompleteLaplacian, graphLaplacian, Matrix.of_apply, if_neg hne,
        if_pos (And.intro u.2 v.2)]
      ring
    · simp only [if_neg hcond, mul_zero, sub_self]
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, shiftMat]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcube : ∑ y : TorusSite d L, ∑ u : BigCube, ∑ v : BigCube,
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then (1 : ℝ) else 0) =
      cubeSqMat d L C.slotMult W p q := by
    rw [cubeSqMat_eq_sum_shiftMat]
    simp only [Matrix.sum_apply, shiftMat]
    rfl
  rw [hcube]
  congr 1
  have hw_pull : ∀ (y : TorusSite d L) (u v : BigCube),
      (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
        then collarAvgWeight C b₀ r W c (u, p.2) (v, q.2) else 0) =
      (c / (n_collar : ℝ)) * ∑ s : Shifts,
        if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
           (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ Collar
        then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
        else 0 := by
    intro y u v
    by_cases hcond : y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1
    · rw [if_pos hcond]
      unfold collarAvgWeight
      exact congrArg (fun z => (c / (n_collar : ℝ)) * z)
        (Finset.sum_congr rfl fun s _ => by rw [if_pos hcond])
    · rw [if_neg hcond]
      symm
      rw [mul_eq_zero]
      right
      exact Finset.sum_eq_zero fun s _ => by rw [if_neg hcond, ite_self]
  simp_rw [hw_pull, ← Finset.mul_sum]
  have hswap : ∑ y : TorusSite d L, ∑ u : BigCube, ∑ v : BigCube, ∑ s : Shifts,
      (if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
          (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ Collar
       then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
       else 0) =
    ∑ s : Shifts, ∑ y : TorusSite d L, ∑ u : BigCube, ∑ v : BigCube,
      (if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
          (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ Collar
       then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
       else 0) := by
    calc ∑ y : TorusSite d L, ∑ u : BigCube, ∑ v : BigCube, ∑ s : Shifts, _
      _ = ∑ y : TorusSite d L, ∑ u : BigCube, ∑ s : Shifts, ∑ v : BigCube, _ :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ y : TorusSite d L, ∑ s : Shifts, ∑ u : BigCube, ∑ v : BigCube, _ :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ s : Shifts, ∑ y : TorusSite d L, ∑ u : BigCube, ∑ v : BigCube, _ :=
          Finset.sum_comm
  rw [hswap]
  have heach : ∀ s : Shifts,
      ∑ y : TorusSite d L, ∑ u : BigCube, ∑ v : BigCube,
        (if (fun j => u.1 j - s.1 j - (r : ℤ)) ∈ Collar ∧
            (fun j => v.1 j - s.1 j - (r : ℤ)) ∈ Collar
         then (if y + toTorus L u.1 = p.1 ∧ y + toTorus L v.1 = q.1 then C.J (v.1 - u.1) else 0)
         else 0) =
      bondTorusMat C m L C.slotMult p q := fun s =>
    sum_shift_bigCube_collar_J_single C b₀ r W L C.slotMult hW s p q
  rw [Finset.sum_congr rfl fun s _ => heach s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card Shifts = n_collar := by
    rw [Fintype.card_coe]
    exact card_latticeCube d (W + 1 - m + 1)
  have hnc_pos : 0 < (n_collar : ℝ) := by
    dsimp only [n_collar]
    positivity
  rw [hcard, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hnc_pos)]

/-! ### PSD decompositions and torus identity assembly -/

private lemma collar_Q_decomp (C : FiniteRangeCoupling d) (b b₀ r : ℕ)
    (hb₀ : 2 ≤ b₀) (hb_le : b + 1 ≤ b₀) {c_b₀ : ℝ}
    (hQ₀ : ∀ f : latticeCollar d b₀ r × Fin C.slotMult → ℝ,
      0 ≤ dotProduct f
        ((c_b₀ • bondSlotLaplacian C (latticeCollar d b₀ r) -
          (((b₀ : ℝ) ^ (2 * d))⁻¹ •
            coreCompleteLaplacian C.slotMult (latticeCube d b₀) (latticeCollar d b₀ r))).mulVec f)) :
    let α : ℝ := ((b₀ : ℝ) / ((b : ℝ) + 1)) ^ (2 * d)
    let c : ℝ := α * c_b₀
    let β_b : ℝ := ((((b : ℝ) + 1) ^ d) ^ 2)⁻¹
    let Collar := latticeCollar d b₀ r
    let CoreOur := latticeCube d (b + 1)
    let Q : Matrix (Collar × Fin C.slotMult) (Collar × Fin C.slotMult) ℝ :=
      c • bondSlotLaplacian C Collar - β_b • coreCompleteLaplacian C.slotMult CoreOur Collar
    ∃ pQ : Fin (Fintype.card (Collar × Fin C.slotMult)) → Collar × Fin C.slotMult → ℝ,
      Q = ∑ μ, Matrix.vecMulVec (pQ μ) (pQ μ) ∧ ∀ μ, ∑ a, pQ μ a = 0 := by
  intro α c β_b Collar CoreOur Q
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := by positivity
  have hCoreSub0 : CoreOur ⊆ latticeCube d b₀ := by
    intro x hx; rw [mem_latticeCube_iff] at hx ⊢; intro j; have := hx j; omega
  have hQ_symm : ∀ a b, Q a b = Q b a :=
    symm_sub_smul c β_b
      (graphLaplacian_symm _ fun p q => by rw [← neg_sub, C.hJ_symm])
      (graphLaplacian_symm _ fun p q => by simp [and_comm])
  have hQ_quad : ∀ f : Collar × Fin C.slotMult → ℝ, 0 ≤ dotProduct f (Q.mulVec f) := by
    intro f
    have hα_inv : α * ((b₀ : ℝ) ^ (2 * d))⁻¹ = β_b := by
      have hb₀_ne : (b₀ : ℝ) ≠ 0 := ne_of_gt hb₀_pos
      have hb1_ne : (b : ℝ) + 1 ≠ 0 := ne_of_gt hb1_pos
      dsimp only [α, β_b]
      rw [div_pow]
      simp_rw [mul_comm 2 d, pow_mul]
      field_simp
    have h1 := hQ₀ f
    rw [dotProduct_sub_smul_mulVec] at h1
    have h2 : 0 ≤ α * (c_b₀ * dotProduct f ((bondSlotLaplacian C Collar).mulVec f) -
        ((b₀ : ℝ) ^ (2 * d))⁻¹ *
          dotProduct f ((coreCompleteLaplacian C.slotMult (latticeCube d b₀) Collar).mulVec f)) :=
      mul_nonneg hα_pos.le h1
    have h3 : α * (c_b₀ * dotProduct f ((bondSlotLaplacian C Collar).mulVec f) -
        ((b₀ : ℝ) ^ (2 * d))⁻¹ *
          dotProduct f ((coreCompleteLaplacian C.slotMult (latticeCube d b₀) Collar).mulVec f)) =
        c * dotProduct f ((bondSlotLaplacian C Collar).mulVec f) -
        β_b * dotProduct f ((coreCompleteLaplacian C.slotMult (latticeCube d b₀) Collar).mulVec f) := by
      dsimp only [c]; rw [mul_sub, ← mul_assoc, ← mul_assoc, hα_inv]
    rw [h3] at h2
    have hmono := coreCompleteLaplacian_mono (ℓ := C.slotMult) hCoreSub0 f
    have hβ_nn : 0 ≤ β_b := by positivity
    rw [dotProduct_sub_smul_mulVec]
    nlinarith
  have hQ_one : Q.mulVec (fun _ => 1) = 0 :=
    mulVec_one_sub_smul c β_b (graphLaplacian_mulVec_one _) (graphLaplacian_mulVec_one _)
  exact psd_sum_vecMulVec_zero_sum hQ_symm hQ_quad hQ_one

private lemma collar_R_decomp (C : FiniteRangeCoupling d) (b b₀ r W : ℕ)
    (hb₀ : 2 ≤ b₀) (hW : 2 * (b₀ + 2 * r) ≤ W + 1) {c_b₀ : ℝ}
    (hR₀ : ∀ f : latticeCube d (W + 1) × Fin C.slotMult → ℝ,
      (c_b₀ / (((W + 1 - (b₀ + 2 * r) + 1) ^ d : ℕ) : ℝ)) *
        ∑ s : latticeCube d (W + 1 - (b₀ + 2 * r) + 1),
          ∑ p : latticeCollar d b₀ r × Fin C.slotMult,
            ∑ q : latticeCollar d b₀ r × Fin C.slotMult,
              (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) *
                (f (⟨fun j => p.1.1 j + s.1 j + (r : ℤ),
                      mem_latticeCube_of_mem_collar_add_shift_two_mul hW p.1.2 s.2⟩, p.2) -
                 f (⟨fun j => q.1.1 j + s.1 j + (r : ℤ),
                      mem_latticeCube_of_mem_collar_add_shift_two_mul hW q.1.2 s.2⟩, q.2)) ^ 2 ≤
      (1 + 2 ^ (d + 1) * c_b₀ * (((b₀ + 2 * r : ℕ) : ℝ) ^ d) * C.wSite) *
        (((W + 1 : ℕ) : ℝ) ^ (2 * d))⁻¹ *
        dotProduct f ((coreCompleteLaplacian C.slotMult (latticeCube d (W + 1))
          (latticeCube d (W + 1))).mulVec f)) :
    let m : ℕ := b₀ + 2 * r
    let α : ℝ := ((b₀ : ℝ) / ((b : ℝ) + 1)) ^ (2 * d)
    let c : ℝ := α * c_b₀
    let D : ℝ := α * (1 + 2 ^ (d + 1) * c_b₀ * ((m : ℝ) ^ d) * C.wSite)
    let γ_W : ℝ := D / (((W : ℝ) + 1) ^ d) ^ 2
    let BigCube := latticeCube d (W + 1)
    let R : Matrix (BigCube × Fin C.slotMult) (BigCube × Fin C.slotMult) ℝ :=
      γ_W • coreCompleteLaplacian C.slotMult BigCube BigCube -
        graphLaplacian (collarAvgWeight C b₀ r W c)
    ∃ pR : Fin (Fintype.card (BigCube × Fin C.slotMult)) → BigCube × Fin C.slotMult → ℝ,
      R = ∑ μ, Matrix.vecMulVec (pR μ) (pR μ) ∧ ∀ μ, ∑ a, pR μ a = 0 := by
  intro m α c D γ_W BigCube R
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := by positivity
  let Collar := latticeCollar d b₀ r
  let Shifts := latticeCube d (W + 1 - m + 1)
  let n_collar : ℕ := (W + 1 - m + 1) ^ d
  let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((m : ℝ) ^ d) * C.wSite
  have hR_symm : ∀ a b, R a b = R b a := fun a b => by
    simp only [R, coreCompleteLaplacian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [graphLaplacian_symm _ (fun p q => by simp [p.1.2, q.1.2]) a b,
        graphLaplacian_symm _ (collarAvgWeight_symm C b₀ r W c) a b]
  have hR_quad : ∀ f : BigCube × Fin C.slotMult → ℝ, 0 ≤ dotProduct f (R.mulVec f) := by
    intro f
    have hHavg := collar_R_quad_eq C b₀ r W hW c f
    have hbound := mul_le_mul_of_nonneg_left (hR₀ f) hα_pos.le
    have hR_eq : R = γ_W • coreCompleteLaplacian C.slotMult BigCube BigCube -
        (1 : ℝ) • graphLaplacian (collarAvgWeight C b₀ r W c) := by simp [R]
    rw [hR_eq, dotProduct_sub_smul_mulVec, one_mul, hHavg]
    have hW_inv : α * (D_b₀ * (((W + 1 : ℕ) : ℝ) ^ (2 * d))⁻¹) = γ_W := by
      dsimp only [γ_W, D, D_b₀]
      push_cast
      rw [mul_comm 2 d, pow_mul]
      ring
    have hLHS_eq : α * ((c_b₀ / (n_collar : ℝ)) * ∑ s : Shifts,
        ∑ p' : Collar × Fin C.slotMult, ∑ q' : Collar × Fin C.slotMult,
          (1 / 2 : ℝ) * C.J (q'.1.1 - p'.1.1) *
            (f (⟨fun j => p'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.1.2 s.2⟩, p'.2) -
             f (⟨fun j => q'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW q'.1.2 s.2⟩, q'.2)) ^ 2) =
      (c / (n_collar : ℝ)) * ∑ s : Shifts,
        ∑ p' : Collar × Fin C.slotMult, ∑ q' : Collar × Fin C.slotMult,
          (1 / 2 : ℝ) * C.J (q'.1.1 - p'.1.1) *
            (f (⟨fun j => p'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW p'.1.2 s.2⟩, p'.2) -
             f (⟨fun j => q'.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW q'.1.2 s.2⟩, q'.2)) ^ 2 := by
      dsimp only [c]; ring
    have hRHS_eq : α * (D_b₀ * (((W + 1 : ℕ) : ℝ) ^ (2 * d))⁻¹ *
        dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f)) =
      γ_W * dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f) := by
      rw [← mul_assoc]
      exact congrArg (· * _) hW_inv
    have hle := hLHS_eq.symm.trans_le (hbound.trans_eq hRHS_eq)
    linarith
  have hR_one : R.mulVec (fun _ => 1) = 0 := by
    have h : (γ_W • coreCompleteLaplacian C.slotMult BigCube BigCube -
        (1 : ℝ) • graphLaplacian (collarAvgWeight C b₀ r W c)).mulVec (fun _ => 1) = 0 :=
      mulVec_one_sub_smul γ_W 1
        (graphLaplacian_mulVec_one _) (graphLaplacian_mulVec_one _)
    simpa [R] using h
  exact psd_sum_vecMulVec_zero_sum hR_symm hR_quad hR_one

private lemma collar_torus_identity (C : FiniteRangeCoupling d) (b b₀ r W L : ℕ) [NeZero L]
    (hb_le : b + 1 ≤ b₀) (hW : 2 * (b₀ + 2 * r) ≤ W + 1) (c D : ℝ)
    (hInjCollar : Set.InjOn (toTorus L) ((latticeCollar d b₀ r : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
    (hInjBig : Set.InjOn (toTorus L) ((latticeCube d (W + 1) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
    (hInjCore : Set.InjOn (toTorus L) ((latticeCube d (b + 1) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
    (hL_range : C.range < L)
    (pQ : Fin (Fintype.card (latticeCollar d b₀ r × Fin C.S_twice)) →
      latticeCollar d b₀ r × Fin C.S_twice → ℝ)
    (pR : Fin (Fintype.card (latticeCube d (W + 1) × Fin C.S_twice)) →
      latticeCube d (W + 1) × Fin C.S_twice → ℝ)
    (hpQ : (c • bondSlotLaplacian C (latticeCollar d b₀ r) -
        (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹) •
          coreCompleteLaplacian C.slotMult (latticeCube d (b + 1)) (latticeCollar d b₀ r) :
        Matrix (latticeCollar d b₀ r × Fin C.S_twice) (latticeCollar d b₀ r × Fin C.S_twice) ℝ) =
      ∑ μ, Matrix.vecMulVec (pQ μ) (pQ μ))
    (hpR : ((D / (((W : ℝ) + 1) ^ d) ^ 2) •
        coreCompleteLaplacian C.slotMult (latticeCube d (W + 1)) (latticeCube d (W + 1)) -
        graphLaplacian (collarAvgWeight C b₀ r W c) :
        Matrix (latticeCube d (W + 1) × Fin C.S_twice) (latticeCube d (W + 1) × Fin C.S_twice) ℝ) =
      ∑ μ, Matrix.vecMulVec (pR μ) (pR μ)) :
    let m : ℕ := b₀ + 2 * r
    let Collar := latticeCollar d b₀ r
    let BigCube := latticeCube d (W + 1)
    let S : Finset (Fin d → ℤ) := Collar ∪ BigCube
    let β_b : ℝ := ((((b : ℝ) + 1) ^ d) ^ 2)⁻¹
    let γ_W : ℝ := D / (((W : ℝ) + 1) ^ d) ^ 2
    let Q : Matrix (Collar × Fin C.S_twice) (Collar × Fin C.S_twice) ℝ :=
      c • bondSlotLaplacian C Collar -
        β_b • coreCompleteLaplacian C.slotMult (latticeCube d (b + 1)) Collar
    let R : Matrix (BigCube × Fin C.S_twice) (BigCube × Fin C.S_twice) ℝ :=
      γ_W • coreCompleteLaplacian C.slotMult BigCube BigCube -
        graphLaplacian (collarAvgWeight C b₀ r W c)
    let κ₁ : ℝ := -Q.trace + β_b * (Fintype.card (latticeCube d (b + 1) × Fin C.S_twice) : ℝ)
    let κ₀ : ℝ := R.trace + γ_W * (Fintype.card (BigCube × Fin C.S_twice) : ℝ)
    let κ : ℝ := (1 / 4 : ℝ) * (κ₁ + 2 * κ₀)
    (∑ y : TorusSite d L, ∑ μ, pulse (1, wrapCoef S (extCoef Collar (pQ μ)) y) ^ 2) +
      (∑ y : TorusSite d L, ∑ μ,
        (pulse (0, wrapCoef S (extCoef BigCube (pR μ)) y) ^ 2 +
         pulse (2, wrapCoef S (extCoef BigCube (pR μ)) y) ^ 2)) =
    (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
        ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
          slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) -
      (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) •
        (∑ y : TorusSite d L, slotSum (cubeCoef C.S_twice b y) 1 ^ 2) -
      ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (∑ y : TorusSite d L,
        (slotSum (cubeCoef C.S_twice W y) 0 ^ 2 + slotSum (cubeCoef C.S_twice W y) 2 ^ 2)) +
      ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
  intro m Collar BigCube S β_b γ_W Q R κ₁ κ₀ κ
  have hCollarS : Collar ⊆ S := Finset.subset_union_left
  have hBigCubeS : BigCube ⊆ S := Finset.subset_union_right
  let M1_L := ∑ y : TorusSite d L, shiftMat L C.S_twice Collar (-Q) y
  let M1_R := c • bondTorusMat C m L C.S_twice - β_b • cubeSqMat d L C.S_twice b
  let M0_L := ∑ y : TorusSite d L, shiftMat L C.S_twice BigCube R y
  let M0_R := c • bondTorusMat C m L C.S_twice - γ_W • cubeSqMat d L C.S_twice W
  have hv_wrap : ∀ μ (y : TorusSite d L),
      wrapCoef S (extCoef Collar (pQ μ)) y = wrapCoef Collar (extCoef Collar (pQ μ)) y := fun μ y =>
    wrapCoef_eq_of_subset hCollarS (fun u hu i => by simp [extCoef, hu]) y
  have hw_wrap : ∀ μ (y : TorusSite d L),
      wrapCoef S (extCoef BigCube (pR μ)) y = wrapCoef BigCube (extCoef BigCube (pR μ)) y := fun μ y =>
    wrapCoef_eq_of_subset hBigCubeS (fun u hu i => by simp [extCoef, hu]) y
  have hLHS1 : ∑ y : TorusSite d L, ∑ μ, pulse (1, wrapCoef S (extCoef Collar (pQ μ)) y) ^ 2 =
      slotQuad M1_L 1 := by
    dsimp only [M1_L]
    rw [slotQuad_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [pulse_one_sq, Finset.sum_neg_distrib, slotSum_sq, hv_wrap,
      vecMulVec_wrapCoef_eq_shiftMat]
    rw [← slotQuad_sum, ← shiftMat_sum, ← hpQ, ← slotQuad_neg, ← shiftMat_neg]
    rfl
  have hLHSa : ∀ a : Fin 3,
      ∑ y : TorusSite d L, ∑ μ, slotSum (wrapCoef S (extCoef BigCube (pR μ)) y) a ^ 2 =
        slotQuad M0_L a := by
    intro a
    dsimp only [M0_L]
    rw [slotQuad_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [slotSum_sq, hw_wrap, vecMulVec_wrapCoef_eq_shiftMat]
    rw [← slotQuad_sum, ← shiftMat_sum, ← hpR]
    rfl
  have hLHS02 : ∑ y : TorusSite d L, ∑ μ,
      (pulse (0, wrapCoef S (extCoef BigCube (pR μ)) y) ^ 2 +
       pulse (2, wrapCoef S (extCoef BigCube (pR μ)) y) ^ 2) =
      slotQuad M0_L 0 + slotQuad M0_L 2 := by
    simp_rw [Finset.sum_add_distrib, pulse_zero_sq, pulse_two_sq, hLHSa]
  have hExch : (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
      ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
        slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) =
      slotQuad (c • bondTorusMat C m L C.S_twice) 0 +
      slotQuad (c • bondTorusMat C m L C.S_twice) 1 +
      slotQuad (c • bondTorusMat C m L C.S_twice) 2 := by
    simp_rw [Fin.sum_univ_three, smul_add, Finset.sum_add_distrib, smul_add]
    rw [sum_bond_slotSum C m L 0, sum_bond_slotSum C m L 1, sum_bond_slotSum C m L 2,
      ← slotQuad_smul, ← slotQuad_smul, ← slotQuad_smul]
  have hCore : (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) •
      (∑ y : TorusSite d L, slotSum (cubeCoef C.S_twice b y) 1 ^ 2) =
      slotQuad (β_b • cubeSqMat d L C.S_twice b) 1 := by
    have hcast : (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) = (β_b : ℂ) := by
      dsimp only [β_b]; push_cast; rfl
    rw [hcast, sum_cubeCoef_slotSum_sq, ← slotQuad_smul]
  have hBig : ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (∑ y : TorusSite d L,
      (slotSum (cubeCoef C.S_twice W y) 0 ^ 2 + slotSum (cubeCoef C.S_twice W y) 2 ^ 2)) =
      slotQuad (γ_W • cubeSqMat d L C.S_twice W) 0 + slotQuad (γ_W • cubeSqMat d L C.S_twice W) 2 := by
    rw [Finset.sum_add_distrib, smul_add, sum_cubeCoef_slotSum_sq, sum_cubeCoef_slotSum_sq]
    dsimp only [γ_W]
    rw [slotQuad_smul, slotQuad_smul]
  have htr1 : M1_L.trace - M1_R.trace = (L : ℝ) ^ d * κ₁ := by
    have h := trace_shift_sub_bond_cube C m L C.S_twice b Collar hInjCollar hInjCore hL_range
      (-Q) c β_b
    rw [trace_neg_eq] at h
    exact h
  have htr0 : M0_L.trace - M0_R.trace = (L : ℝ) ^ d * κ₀ :=
    trace_shift_sub_bond_cube C m L C.S_twice W BigCube hInjBig hInjBig hL_range R c γ_W
  have h1 : slotQuad M1_L 1 =
      slotQuad M1_R 1 + (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₁) : ℝ) : ℂ) • 1 := by
    rw [← htr1]
    exact slotQuad_eq_add_diag M1_L M1_R (collar_Q_offDiag C b b₀ r L hb_le c β_b) 1
  have h0 : slotQuad M0_L 0 =
      slotQuad M0_R 0 + (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₀) : ℝ) : ℂ) • 1 := by
    rw [← htr0]
    exact slotQuad_eq_add_diag M0_L M0_R (collar_R_offDiag C b₀ r W L hW c γ_W) 0
  have h2 : slotQuad M0_L 2 =
      slotQuad M0_R 2 + (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₀) : ℝ) : ℂ) • 1 := by
    rw [← htr0]
    exact slotQuad_eq_add_diag M0_L M0_R (collar_R_offDiag C b₀ r W L hW c γ_W) 2
  have hκ_scalar :
      (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₁) : ℝ) : ℂ) +
        ((((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₀) : ℝ) : ℂ) +
         (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₀) : ℝ) : ℂ)) =
      ((κ * (L : ℝ) ^ d : ℝ) : ℂ) := by
    dsimp only [κ]
    push_cast
    ring
  have hκ_eq : (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₁) : ℝ) : ℂ) •
        (1 : Matrix ((TorusSite d L × Fin C.S_twice) → Bool)
          ((TorusSite d L × Fin C.S_twice) → Bool) ℂ) +
      ((((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₀) : ℝ) : ℂ) • 1 +
       (((1 / 4 : ℝ) * ((L : ℝ) ^ d * κ₀) : ℝ) : ℂ) • 1) =
      ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
    rw [← add_smul, ← add_smul, hκ_scalar]
  rw [hLHS1, hLHS02, hExch, hCore, hBig, h1, h0, h2, ← hκ_eq]
  dsimp only [M1_R, M0_R]
  rw [slotQuad_sub, slotQuad_sub, slotQuad_sub]
  abel

/-- **The collar identity** (9.27). The constants `D` and `c` depend on the core cube only. -/
theorem collar (C : FiniteRangeCoupling d) (b : ℕ) : ∃ (D c : ℝ) (m : ℕ), 0 ≤ D ∧ 0 ≤ c ∧
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∃ (S : Finset (Fin d → ℤ)) (N N' : ℕ)
      (v : Fin N → (Fin d → ℤ) → Fin C.S_twice → ℝ) (w : Fin N' → (Fin d → ℤ) → Fin C.S_twice → ℝ)
      (κ : ℝ), (∀ μ, ∑ u ∈ S, ∑ i, v μ u i = 0) ∧ (∀ μ, ∑ u ∈ S, ∑ i, w μ u i = 0) ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        (∑ y : TorusSite d L, ∑ μ, pulse (1, wrapCoef S (v μ) y) ^ 2) +
          (∑ y : TorusSite d L, ∑ μ,
            (pulse (0, wrapCoef S (w μ) y) ^ 2 + pulse (2, wrapCoef S (w μ) y) ^ 2)) =
        (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
            ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
              slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) -
          (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) •
            (∑ y : TorusSite d L, slotSum (cubeCoef C.S_twice b y) 1 ^ 2) -
          ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (∑ y : TorusSite d L,
            (slotSum (cubeCoef C.S_twice W y) 0 ^ 2 + slotSum (cubeCoef C.S_twice W y) 2 ^ 2)) +
          ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
  let b₀ : ℕ := max (b + 1) 2
  have hb₀ : 2 ≤ b₀ := le_max_right _ _
  have hb_le : b + 1 ≤ b₀ := le_max_left _ _
  obtain ⟨r, c_b₀, hc_b₀_pos, _hker, hQ₀, hR₀, _hsign⟩ := t08_part2_collar_repair d C b₀ hb₀
  let m : ℕ := b₀ + 2 * r
  let α : ℝ := ((b₀ : ℝ) / ((b : ℝ) + 1)) ^ (2 * d)
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := by positivity
  let c : ℝ := α * c_b₀
  let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((m : ℝ) ^ d) * C.wSite
  let D : ℝ := α * D_b₀
  have hwSite_nn : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
  have hD_nn : 0 ≤ D := by
    have hD₀_nn : 0 ≤ D_b₀ := by positivity
    positivity
  have hc_nn : 0 ≤ c := by positivity
  refine ⟨D, c, m, hD_nn, hc_nn, 2 * m, fun W hW₀ => ?_⟩
  have hW : 2 * m ≤ W + 1 := by omega
  let Collar := latticeCollar d b₀ r
  let BigCube := latticeCube d (W + 1)
  let CoreOur := latticeCube d (b + 1)
  let S : Finset (Fin d → ℤ) := Collar ∪ BigCube
  have hCollarS : Collar ⊆ S := Finset.subset_union_left
  have hBigCubeS : BigCube ⊆ S := Finset.subset_union_right
  have hCoreOurS : CoreOur ⊆ S :=
    Finset.Subset.trans (fun x hx => by
      rw [mem_latticeCube_iff] at hx
      rw [mem_latticeCollar_iff]
      intro j; have := hx j; omega) hCollarS
  obtain ⟨pQ, hpQ, hpQ_sum⟩ := collar_Q_decomp C b b₀ r hb₀ hb_le hQ₀
  obtain ⟨pR, hpR, hpR_sum⟩ := collar_R_decomp C b b₀ r W hb₀ hW (hR₀ (W + 1) hW)
  let N : ℕ := Fintype.card (Collar × Fin C.S_twice)
  let N' : ℕ := Fintype.card (BigCube × Fin C.S_twice)
  let pQ' : Fin N → Collar × Fin C.S_twice → ℝ := pQ
  let pR' : Fin N' → BigCube × Fin C.S_twice → ℝ := pR
  let β_b : ℝ := ((((b : ℝ) + 1) ^ d) ^ 2)⁻¹
  let γ_W : ℝ := D / (((W : ℝ) + 1) ^ d) ^ 2
  let Q' : Matrix (Collar × Fin C.S_twice) (Collar × Fin C.S_twice) ℝ :=
    c • bondSlotLaplacian C Collar - β_b • coreCompleteLaplacian C.slotMult CoreOur Collar
  let R' : Matrix (BigCube × Fin C.S_twice) (BigCube × Fin C.S_twice) ℝ :=
    γ_W • coreCompleteLaplacian C.slotMult BigCube BigCube -
      graphLaplacian (collarAvgWeight C b₀ r W c)
  let κ₁ : ℝ := -Q'.trace + β_b * (Fintype.card (CoreOur × Fin C.S_twice) : ℝ)
  let κ₀ : ℝ := R'.trace + γ_W * (Fintype.card (BigCube × Fin C.S_twice) : ℝ)
  let κ : ℝ := (1 / 4 : ℝ) * (κ₁ + 2 * κ₀)
  refine ⟨S, N, N', fun μ => extCoef Collar (pQ' μ), fun μ => extCoef BigCube (pR' μ), κ,
    fun μ => by rw [sum_extCoef_eq hCollarS]; exact hpQ_sum μ,
    fun μ => by rw [sum_extCoef_eq hBigCubeS]; exact hpR_sum μ, ?_⟩
  let L₀ : ℕ := max (2 * (S.sup fun u => Finset.univ.sup fun j => (u j).natAbs)) C.range + 1
  rw [eventually_atTop]
  refine ⟨L₀, fun L hL => ?_⟩
  intro _
  have hL_inj : Set.InjOn (toTorus L) (S : Set (Fin d → ℤ)) :=
    injOn_toTorus_of_gt S (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hL)
  have hL_range : C.range < L :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hL
  exact collar_torus_identity C b b₀ r W L hb_le hW c D
    (hL_inj.mono (Finset.coe_subset.mpr hCollarS))
    (hL_inj.mono (Finset.coe_subset.mpr hBigCubeS))
    (hL_inj.mono (Finset.coe_subset.mpr hCoreOurS))
    hL_range pQ' pR' hpQ hpR

end HeisenbergDyson
