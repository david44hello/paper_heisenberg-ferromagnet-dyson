-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.ReplicaMomentsCollar
import HeisenbergDyson.ReplicaRate

/-!
# The exponent of the replica average on the torus

With the generators of the collar identity and the weights from which its exchange term is taken out,
the exponent of the replica average is the exponent of `replica_rate`, up to a constant.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg HeisenbergDyson.LeeYang

namespace HeisenbergDyson

open private placed_sum placed_smul placed_atSite from HeisenbergDyson.SiteEnergy
open private siteEnergy_atSite_hermitian siteEnergy_spinMatrix_hermitian from HeisenbergDyson.SiteEnergy

/-- The square of a generator in the second direction is negative. -/
def signOf (i : Fin 3) : ℂ := if i = 1 then -1 else 1

section General

variable {X : Type} [Fintype X] {ℓ : ℕ}

lemma pulse_sq {V : Type} [Fintype V] [F : Fintype (V → Bool)] [E : DecidableEq (V → Bool)]
    (g : Fin 3 × (V → ℝ)) : pulse g ^ 2 = signOf g.1 • slotSum g.2 g.1 ^ 2 := by
  have h : (if g.1 = 1 then Complex.I else 1 : ℂ) * (if g.1 = 1 then Complex.I else 1) =
      signOf g.1 := by
    unfold signOf
    split_ifs
    · exact Complex.I_mul_I
    · exact one_mul 1
  rw [sq, sq, pulse, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]

lemma copies_sum {ι : Type*} (j : ℕ) (s : Finset ι) (A : ι → Observable X ℓ) :
    copies j (∑ i ∈ s, A i) = ∑ i ∈ s, copies j (A i) := by
  simp only [copies, placed_sum]
  exact Finset.sum_comm

/-- The products over pairs of copies of a generator. -/
def crossOf (ℓ j : ℕ) (g : Fin 3 × (X × Fin ℓ → ℝ)) : Observable (X × Fin j) ℓ :=
  signOf g.1 • ∑ a : Fin j, ∑ a' : Fin j,
    if a = a' then 0 else spinField ℓ g.1 (meanCoef g.2 a) * spinField ℓ g.1 (meanCoef g.2 a')

/-- The square of a sum over the copies, for any choice of the instances on the colorings. -/
lemma compress_square_copies' (j : ℕ) [F : Fintype ((X × Fin ℓ) → Bool)]
    [E : DecidableEq ((X × Fin ℓ) → Bool)] [F' : Fintype (((X × Fin j) × Fin ℓ) → Bool)]
    [E' : DecidableEq (((X × Fin j) × Fin ℓ) → Bool)] (v : X × Fin ℓ → ℝ) (b : Fin 3) :
    compress ℓ (slotSum (fun i : (X × Fin j) × Fin ℓ => v (i.1.1, i.2)) b ^ 2) =
      copies j (compress ℓ (slotSum v b ^ 2)) + ∑ a : Fin j, ∑ a' : Fin j,
        if a = a' then 0 else spinField ℓ b (meanCoef v a) * spinField ℓ b (meanCoef v a') := by
  convert compress_square_copies j v b using 2
  · congr!
  · congr!

lemma compress_pulse_copies (j : ℕ) (g : Fin 3 × (X × Fin ℓ → ℝ)) :
    compress ℓ (pulse (g.1, fun i : (X × Fin j) × Fin ℓ => g.2 (i.1.1, i.2)) ^ 2) =
      copies j (compress ℓ (pulse g ^ 2)) + crossOf ℓ j g := by
  rw [pulse_sq, pulse_sq]
  dsimp only
  rw [compress_smul, compress_smul, copies_smul, crossOf, ← smul_add, ← compress_square_copies']

lemma spinField_copies (j : ℕ) (t : ℂ) (ζ : Fin j → ℂ) :
    (spinField ℓ 1 fun p : X × Fin j => t * ζ p.2) =
      t • ∑ a, ζ a • placed (fun x => (x, a)) (totalSpin ℓ 1 : Observable X ℓ) := by
  unfold spinField totalSpin
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [placed_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [placed_atSite (inCopy_injective a), smul_smul]

/-- **The exponent of the replica average**, sorted by copies. -/
theorem replicaExponent_expand (j : ℕ) {c : X → X → ℝ≥0} (hc : ∀ x, c x x = 0) (t : ℝ) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (ζ : Fin j → ℂ) :
    replicaExponent ℓ j c t G ζ =
      copies j (∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) - ((j * groundWeight ℓ c : ℝ) : ℂ) • 1 +
        (t : ℂ) • (copies j (compress ℓ (∑ μ, pulse (G μ) ^ 2)) + ∑ μ, crossOf ℓ j (G μ)) +
          (t : ℂ) • ∑ a, ζ a • placed (fun x => (x, a)) (totalSpin ℓ 1 : Observable X ℓ) := by
  have h1 : compress ℓ (∑ μ, pulse ((G μ).1, fun i : (X × Fin j) × Fin ℓ => (G μ).2 (i.1.1, i.2)) ^ 2) =
      copies j (compress ℓ (∑ μ, pulse (G μ) ^ 2)) + ∑ μ, crossOf ℓ j (G μ) := by
    rw [compress_sum, compress_sum, copies_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => compress_pulse_copies j (G μ)
  rw [replicaExponent, spinExchange_copies j c hc, spinField_copies]
  congr 2
  rw [← h1]

/-- The same for any choice of the instances on the configurations. -/
theorem replicaExponent_expand' [F : Fintype ((X × Fin ℓ) → Bool)]
    [E : DecidableEq ((X × Fin ℓ) → Bool)] (j : ℕ) [E' : DecidableEq (X × Fin j → Fin (ℓ + 1))]
    {c : X → X → ℝ≥0} (hc : ∀ x, c x x = 0) (t : ℝ) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (ζ : Fin j → ℂ) :
    replicaExponent ℓ j c t G ζ =
      copies j (∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) - ((j * groundWeight ℓ c : ℝ) : ℂ) • 1 +
        (t : ℂ) • (copies j (compress ℓ (∑ μ, pulse (G μ) ^ 2)) + ∑ μ, crossOf ℓ j (G μ)) +
          (t : ℂ) • ∑ a, ζ a • placed (fun x => (x, a)) (totalSpin ℓ 1 : Observable X ℓ) := by
  convert replicaExponent_expand j hc t G ζ using 1
  congr!

/-! ### Real and imaginary fields -/

lemma spinField_hermitian (a : Fin 3) (v : X → ℝ) :
    (spinField ℓ a fun x => (v x : ℂ)).IsHermitian := by
  rw [spinField, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (siteEnergy_atSite_hermitian x (siteEnergy_spinMatrix_hermitian ℓ a)).eq]

/-- The exponent at a complex field: the imaginary part of the field gives an imaginary part. -/
lemma replicaExponent_split (j : ℕ) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (ζ : Fin j → ℂ) :
    replicaExponent ℓ j c t G ζ = replicaExponent ℓ j c t G (fun a => ((ζ a).re : ℂ)) +
      Complex.I • spinField ℓ 1 fun p : X × Fin j => ((t * (ζ p.2).im : ℝ) : ℂ) := by
  have h : (spinField ℓ 1 fun p : X × Fin j => (t : ℂ) * ζ p.2) =
      (spinField ℓ 1 fun p : X × Fin j => (t : ℂ) * ((ζ p.2).re : ℂ)) +
        Complex.I • spinField ℓ 1 fun p : X × Fin j => ((t * (ζ p.2).im : ℝ) : ℂ) := by
    unfold spinField
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    change (t : ℂ) * ζ p.2 = (t : ℂ) * ((ζ p.2).re : ℂ) + Complex.I * ((t * (ζ p.2).im : ℝ) : ℂ)
    push_cast
    linear_combination (-(t : ℂ)) * Complex.re_add_im (ζ p.2)
  rw [replicaExponent, replicaExponent, h]
  exact (add_assoc _ _ _).symm

lemma slotSpin_hermitian (a : Fin 3) : (slotSpin a).IsHermitian := by
  ext s u
  rw [Matrix.conjTranspose_apply]
  fin_cases a <;> cases s <;> cases u <;> simp [slotSpin] <;> ring

lemma slotSum_hermitian {V : Type} [Fintype V] (v : V → ℝ) (a : Fin 3) :
    (slotSum v a).IsHermitian := by
  rw [slotSum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  ext σ τ
  have h : (∀ k, k ≠ i → τ k = σ k) ↔ ∀ k, k ≠ i → σ k = τ k := forall₂_congr fun _ _ => eq_comm
  simp only [Matrix.conjTranspose_apply, atSlot, h]
  split_ifs
  · exact (slotSpin_hermitian a).apply _ _
  · simp

lemma pulse_sq_hermitian {V : Type} [Fintype V] [F : Fintype (V → Bool)]
    [E : DecidableEq (V → Bool)] (g : Fin 3 × (V → ℝ)) : (pulse g ^ 2).IsHermitian := by
  rw [pulse_sq, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    ((slotSum_hermitian g.2 g.1).pow 2).eq]
  congr 1
  unfold signOf
  split_ifs <;> simp

private lemma spinExchange_hermitian (c : X → X → ℝ≥0) :
    ((spinExchange ℓ c).map Complex.ofReal).IsHermitian := by
  have h : (spinExchange ℓ c)ᵀ = spinExchange ℓ c := by
    rw [spinExchange, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · exact Matrix.transpose_zero
    · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
      congr 2
      convert spinBond_transpose ℓ he using 1
  ext σ τ
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact congrArg _ (congrFun (congrFun h σ) τ)

/-- The exponent is Hermitian for real fields. -/
lemma replicaExponent_hermitian (j : ℕ) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (x : Fin j → ℝ) :
    (replicaExponent ℓ j c t G fun a => (x a : ℂ)).IsHermitian := by
  have h1 : (∑ μ, pulse ((G μ).1, fun i : (X × Fin j) × Fin ℓ => (G μ).2 (i.1.1, i.2)) ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun μ _ => pulse_sq_hermitian _
  have h2 : (fun p : X × Fin j => (t : ℂ) * (x p.2 : ℂ)) = fun p => ((t * x p.2 : ℝ) : ℂ) := by
    funext p
    push_cast
    rfl
  rw [replicaExponent, h2]
  refine ((spinExchange_hermitian _).add ?_).add (spinField_hermitian _ _)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (compress_hermitian h1).eq

end General

/-! ### The torus -/

variable {d L : ℕ} [NeZero L]

private lemma meanCoef_wrap {ℓ j : ℕ} (S : Finset (Fin d → ℤ)) (v : (Fin d → ℤ) → Fin ℓ → ℝ)
    (y : TorusSite d L) (a : Fin j) : meanCoef (wrapCoef S v y) a =
      siteCoef S (fun u => (ℓ : ℝ)⁻¹ * ∑ k, v u k) y a := by
  funext p
  unfold meanCoef siteCoef wrapCoef
  congr 2
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma sum_crossOf {ℓ N n : ℕ} (j : ℕ) (S : Finset (Fin d → ℤ)) (i : Fin N → Fin 3)
    (v : Fin N → (Fin d → ℤ) → Fin ℓ → ℝ) (e : Fin n ≃ TorusSite d L × Fin N) :
    ∑ ν, crossOf ℓ j (i (e ν).2, wrapCoef S (v (e ν).2) (e ν).1) =
      crossSum ℓ L j S i fun μ u => (ℓ : ℝ)⁻¹ * ∑ k, v μ u k := by
  rw [e.sum_comp fun p : TorusSite d L × Fin N => crossOf ℓ j (i p.2, wrapCoef S (v p.2) p.1),
    Fintype.sum_prod_type, crossSum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun μ _ => ?_
  simp only [crossOf, meanCoef_wrap, signOf]
  congr!

/-- **The exponent on the torus**, for real fields. -/
theorem replicaExponent_torus (C : FiniteRangeCoupling d) {b W : ℕ} (hb : b ≤ W) (hW : W < L)
    {β D c κ t : ℝ} {m N n : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin N → Fin 3)
    (v : Fin N → (Fin d → ℤ) → Fin C.S_twice → ℝ)
    (hcollar : ∑ y : TorusSite d L, ∑ μ, pulse (i μ, wrapCoef S (v μ) y) ^ 2 =
      (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
            ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
              slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) -
          (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) •
            (∑ y : TorusSite d L, slotSum (cubeCoef C.S_twice b y) 1 ^ 2) -
          ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (∑ y : TorusSite d L,
            (slotSum (cubeCoef C.S_twice W y) 0 ^ 2 + slotSum (cubeCoef C.S_twice W y) 2 ^ 2)) +
          ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1)
    {w : TorusSite d L → TorusSite d L → ℝ≥0} (hw0 : ∀ x, w x x = 0)
    (hw : ∑ x, ∑ y, ((w x y : ℝ) : ℂ) • spinDot C.S_twice x y =
      -(β : ℂ) • torusHamiltonian C L - ((t * c : ℝ) : ℂ) • ∑ x : TorusSite d L, ∑ u ∈ C.support,
        (collarWeight C m u : ℂ) • spinDot C.S_twice x (x + fun j => (u j : ZMod L)))
    (e : Fin n ≃ TorusSite d L × Fin N) (j : ℕ) (x : Fin j → ℝ) :
    (replicaExponent C.S_twice j w t (fun ν => (i (e ν).2, wrapCoef S (v (e ν).2) (e ν).1))
      fun a => (x a : ℂ)) =
      copies j (-(β : ℂ) • torusHamiltonian C L) + (t : ℂ) •
        ((∑ a, placed (fun y => (y, a)) (torusSum L (rateObs d C.S_twice b W D (x a)))) +
          crossSum C.S_twice L j S i fun μ u => (C.S_twice : ℝ)⁻¹ * ∑ k, v μ u k) +
        ((j * (t * (κ * (L : ℝ) ^ d) - groundWeight C.S_twice w) : ℝ) : ℂ) • 1 := by
  have h1 : compress C.S_twice (∑ ν, pulse (i (e ν).2, wrapCoef S (v (e ν).2) (e ν).1) ^ 2) =
      (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
          spinDot C.S_twice x (x + fun j => (u j : ZMod L))) +
        torusSum L (rateObs d C.S_twice b W D 0) + ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
    rw [← compress_collar C hb hW, ← hcollar, ← Fintype.sum_prod_type
      (f := fun p : TorusSite d L × Fin N => pulse (i p.2, wrapCoef S (v p.2) p.1) ^ 2)]
    exact congrArg _ (e.sum_comp fun p : TorusSite d L × Fin N =>
      pulse (i p.2, wrapCoef S (v p.2) p.1) ^ 2)
  have h2 : ∑ a, placed (fun y => (y, a)) (torusSum L (rateObs d C.S_twice b W D (x a))) =
      copies j (torusSum L (rateObs d C.S_twice b W D 0)) + ∑ a, (x a : ℂ) •
        placed (fun y => (y, a)) (totalSpin C.S_twice 1 : Observable (TorusSite d L) C.S_twice) := by
    rw [copies, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [torusSum_line hb hW, placed_add, placed_smul]
  have h3 := replicaExponent_expand' j hw0 t
    (fun ν => (i (e ν).2, wrapCoef S (v (e ν).2) (e ν).1)) fun a => (x a : ℂ)
  rw [sum_crossOf j S i v e, hw, h1] at h3
  rw [h3, h2, copies_sub, copies_add, copies_add, copies_smul j (c : ℂ), copies_smul j ((t * c : ℝ) : ℂ),
    copies_smul j ((κ * (L : ℝ) ^ d : ℝ) : ℂ), copies_one]
  push_cast
  module

end HeisenbergDyson
