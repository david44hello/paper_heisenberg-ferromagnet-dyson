-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Rate

/-!
# The mean square of averages over boxes in equilibrium states
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg

namespace HeisenbergDyson

private lemma ql_map_add {d ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A + B) = ω.functional A + ω.functional B :=
  ω.functional.toLinearMap.map_add' A B

private lemma ql_map_smul {d ℓ : ℕ} (ω : State d ℓ) (c : ℂ) (A : QuasiLocal d ℓ) :
    ω.functional (c • A) = c * ω.functional A := by
  have h : ω.functional (c • A) = (RingHom.id ℂ) c • ω.functional A :=
    ω.functional.toLinearMap.map_smul' c A
  rw [RingHom.id_apply, smul_eq_mul] at h
  exact h

private lemma ql_map_zero {d ℓ : ℕ} (ω : State d ℓ) :
    ω.functional 0 = 0 := by
  have h := ql_map_smul ω 0 0
  rwa [zero_smul ℂ (0 : QuasiLocal d ℓ), zero_mul] at h

private lemma ql_map_neg {d ℓ : ℕ} (ω : State d ℓ) (A : QuasiLocal d ℓ) :
    ω.functional (-A) = -ω.functional A := by
  have h := ql_map_smul ω (-1) A
  rwa [neg_one_smul ℂ A, neg_one_mul] at h

private lemma ql_map_sub {d ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A - B) = ω.functional A - ω.functional B := by
  rw [sub_eq_add_neg, ql_map_add, ql_map_neg, sub_eq_add_neg]

private lemma ql_map_sum {ι : Type*} {d ℓ : ℕ} (ω : State d ℓ) (s : Finset ι)
    (f : ι → QuasiLocal d ℓ) :
    ω.functional (∑ i ∈ s, f i) = ∑ i ∈ s, ω.functional (f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ql_map_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ql_map_add, ih]

private lemma loc_map_add' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A + B) = loc Λ A + loc Λ B :=
  (loc Λ).map_add' A B

private lemma loc_map_mul' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A * B) = loc Λ A * loc Λ B :=
  (loc Λ).map_mul' A B

private lemma loc_map_star' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ) :
    loc Λ (star A) = star (loc Λ A) :=
  (loc Λ).map_star' A

private lemma loc_map_zero' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) :
    loc (ℓ := ℓ) Λ 0 = 0 :=
  (loc Λ).map_zero'

private lemma loc_commutes' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (c : ℂ) :
    loc (ℓ := ℓ) Λ (algebraMap ℂ (Observable Λ ℓ) c) = algebraMap ℂ (QuasiLocal d ℓ) c :=
  (loc Λ).commutes' c

private lemma loc_map_smul' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (c : ℂ) (A : Observable Λ ℓ) :
    loc Λ (c • A) = c • loc Λ A := by
  rw [Algebra.smul_def, loc_map_mul', loc_commutes', ← Algebra.smul_def]

private lemma loc_map_sub' {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A - B) = loc Λ A - loc Λ B := by
  have hneg : loc Λ (-B) = -loc Λ B := by
    have h := loc_map_smul' Λ (-1) B
    rwa [neg_one_smul ℂ B, neg_one_smul ℂ (loc Λ B)] at h
  rw [sub_eq_add_neg, loc_map_add', hneg, sub_eq_add_neg]

private lemma loc_map_sum' {ι : Type*} {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (s : Finset ι)
    (g : ι → Observable Λ ℓ) :
    loc Λ (∑ i ∈ s, g i) = ∑ i ∈ s, loc Λ (g i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, loc_map_zero']
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, loc_map_add', ih]

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

open scoped Matrix in
private lemma spinMatrix_isHermitian (ℓ : ℕ) (a : Fin 3) :
    (spinMatrix ℓ a).IsHermitian := by
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)).IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul, star_add, star_star]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hhalf]
    ring
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)).IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul, star_sub, star_star]
    have hcoef : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I,
        mul_neg, div_neg]
    rw [hcoef]
    ring
  · change (spin3 ℓ).IsHermitian
    ext i j
    simp only [spin3, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij), star_zero]

private lemma atSite_isHermitian {X : Type} [Fintype X] {ℓ : ℕ} (x : X)
    {A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ} (hA : A.IsHermitian) :
    (atSite x A).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, atSite]
  have hiff : (∀ y, y ≠ x → τ y = σ y) ↔ (∀ y, y ≠ x → σ y = τ y) :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos (hiff.mpr h), if_pos h]
    exact congr_fun (congr_fun hA (σ x)) (τ x)
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma sum_atSite_spinMatrix_isHermitian {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (i : Fin 3) :
    (∑ x : Λ, atSite x (spinMatrix ℓ i)).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := atSite_isHermitian x (spinMatrix_isHermitian ℓ i)
  exact congr_fun (congr_fun hx σ) τ

private lemma energy_sq_nonneg {d ℓ : ℕ} {Λ : Finset (Fin d → ℤ)}
    (ω : State d ℓ) {A : Observable Λ ℓ} (hA : A.IsHermitian) :
    0 ≤ energy (A ^ 2) ω := by
  set X : QuasiLocal d ℓ := loc Λ A
  have hX : star X = X := by
    dsimp only [X]
    rw [← loc_map_star', Matrix.star_eq_conjTranspose, hA]
  have hsq : loc Λ (A ^ 2) = star X * X := by
    rw [sq, loc_map_mul', hX]
  rw [energy, hsq]
  exact (ω.positive X).2

private lemma sq_energy_le_energy_sq {d ℓ : ℕ} {Λ : Finset (Fin d → ℤ)}
    (ω : State d ℓ) {A : Observable Λ ℓ} (hA : A.IsHermitian) :
    energy A ω ^ 2 ≤ energy (A ^ 2) ω := by
  set X : QuasiLocal d ℓ := loc Λ A
  set t : ℝ := energy A ω
  have hX : star X = X := by
    dsimp only [X]
    rw [← loc_map_star', Matrix.star_eq_conjTranspose, hA]
  let B : QuasiLocal d ℓ := X - (t : ℂ) • (1 : QuasiLocal d ℓ)
  have hB : star B = B := by
    simp only [B, star_sub, star_smul, star_one, hX, Complex.star_def, Complex.conj_ofReal]
  have hBB : star B * B =
      X * X - (t : ℂ) • X - (t : ℂ) • X + ((t : ℂ) * (t : ℂ)) • (1 : QuasiLocal d ℓ) := by
    rw [hB]
    simp only [B, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
      one_mul, mul_one, smul_smul]
    abel
  have hpos : 0 ≤ (ω.functional (star B * B)).re := (ω.positive B).2
  rw [hBB, ql_map_add, ql_map_sub, ql_map_sub, ql_map_smul, ql_map_smul, ω.normalized] at hpos
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at hpos
  have hXX : (ω.functional (X * X)).re = energy (A ^ 2) ω := by
    simp only [energy, sq, loc_map_mul', X]
  have hXt : (ω.functional X).re = t := rfl
  rw [hXX, hXt] at hpos
  nlinarith

private lemma state_star {d ℓ : ℕ} (ω : State d ℓ) (A : QuasiLocal d ℓ) :
    ω.functional (star A) = star (ω.functional A) := by
  have him : ∀ c : ℂ, (c * ω.functional (star A) + star c * ω.functional A).im = 0 := by
    intro c
    have h1 := (ω.positive (A + c • (1 : QuasiLocal d ℓ))).1
    have h2 := (ω.positive A).1
    have hcomm : c * star c = star c * c := mul_comm _ _
    have hmul : star (A + c • (1 : QuasiLocal d ℓ)) * (A + c • (1 : QuasiLocal d ℓ)) =
        star A * A + (c • star A + star c • A) + (star c * c) • (1 : QuasiLocal d ℓ) := by
      simp only [star_add, star_smul, star_one, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, smul_add, one_mul, mul_one, smul_smul, hcomm]
      abel
    rw [hmul, ql_map_add, ql_map_add, ql_map_add, ql_map_smul, ql_map_smul, ql_map_smul,
      ω.normalized] at h1
    simp only [Complex.add_im, h2, zero_add, mul_one] at h1
    have hcc : (star c * c).im = 0 := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hcc, add_zero] at h1
    rw [Complex.add_im]
    exact h1
  have h1 := him 1
  have hI := him Complex.I
  simp only [one_mul, star_one, Complex.add_im] at h1
  simp only [Complex.star_def, Complex.conj_I, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul, one_mul,
    neg_zero, add_zero, neg_mul] at hI
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

private lemma state_site_shift {d ℓ : ℕ} {ω : State d ℓ} (hω : TranslationInvariant ω)
    (p q : Fin d → ℤ) (hq : ∀ j : Fin d, 0 ≤ q j + p j)
    (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    ω.functional (∑ a, ∑ b, M a b • localUnit d ℓ p a b) =
      ω.functional (∑ a, ∑ b, M a b • localUnit d ℓ (q + p) a b) := by
  let N : ℕ := ∑ j : Fin d, (q j + p j).toNat
  have hqp : q + p ∈ corner d N := by
    rw [corner, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    refine ⟨hq j, ?_⟩
    have h1 : q j + p j = ((q j + p j).toNat : ℤ) := (Int.toNat_of_nonneg (hq j)).symm
    have h2 : (q j + p j).toNat ≤ N :=
      Finset.single_le_sum (f := fun i => (q i + p i).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    change q j + p j ≤ (N : ℤ)
    rw [h1]
    exact_mod_cast h2
  have hsub : ({p} : Finset (Fin d → ℤ)).map (addLeftEmbedding q) ⊆ boxAt d 0 (N + 1) := by
    rw [← corner_eq d N]
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
    rw [Finset.mem_singleton.mp hv]
    simpa [addLeftEmbedding_apply] using hqp
  let A : Observable ({p} : Finset (Fin d → ℤ)) ℓ := atSite ⟨p, Finset.mem_singleton_self p⟩ M
  have hmoved : moved q A =
      atSite ⟨q + p, Finset.mem_map_of_mem (addLeftEmbedding q) (Finset.mem_singleton_self p)⟩ M := by
    ext σ τ
    have h1 : ∀ y : ({p} : Finset (Fin d → ℤ)), y ≠ ⟨p, Finset.mem_singleton_self p⟩ →
        σ ⟨q + y.val, Finset.mem_map_of_mem (addLeftEmbedding q) y.property⟩ =
        τ ⟨q + y.val, Finset.mem_map_of_mem (addLeftEmbedding q) y.property⟩ :=
      fun y hy => absurd (Subtype.ext (Finset.mem_singleton.mp y.property)) hy
    have h2 : ∀ y : ↥(({p} : Finset (Fin d → ℤ)).map (addLeftEmbedding q)),
        y ≠ ⟨q + p, Finset.mem_map_of_mem (addLeftEmbedding q) (Finset.mem_singleton_self p)⟩ →
        σ y = τ y := by
      intro y hy
      rcases Finset.mem_map.mp y.property with ⟨v, hv, hvy⟩
      rw [Finset.mem_singleton.mp hv] at hvy
      simp only [addLeftEmbedding_apply] at hvy
      exact absurd (Subtype.ext hvy.symm) hy
    simp only [moved, A, atSite]
    rw [if_pos h1, if_pos h2]
  have hinner := wrap_inner (L := N + 1) hω A hsub
  have hmean := wrap_mean ω (L := N + 1) hsub (moved q A)
  have hpl := placed_moved (L := N + 1) 0 q A
  rw [zero_add] at hpl
  rw [hpl, hinner] at hmean
  rw [hmoved, loc_atSite] at hmean
  dsimp only [A] at hmean
  rw [loc_atSite] at hmean
  exact hmean

private lemma state_loc_atSite_eq_origin {d ℓ : ℕ} {ω : State d ℓ}
    (hω : TranslationInvariant ω) {Λ : Finset (Fin d → ℤ)} (x : Λ)
    (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    ω.functional (loc Λ (atSite x M)) =
      ω.functional (loc ({0} : Finset (Fin d → ℤ)) (atSite ⟨0, Finset.mem_singleton_self 0⟩ M)) := by
  rw [loc_atSite, loc_atSite]
  let z : Fin d → ℤ := fun j => max 0 (-x.val j)
  have hzx : ∀ j : Fin d, 0 ≤ z j + x.val j := fun j => by
    dsimp only [z]
    linarith [le_max_right (0 : ℤ) (-x.val j)]
  have hz0 : ∀ j : Fin d, 0 ≤ (z + x.val) j + (0 : Fin d → ℤ) j := fun j => by
    simpa [Pi.add_apply] using hzx j
  rw [state_site_shift hω x.val z hzx M, state_site_shift hω 0 (z + x.val) hz0 M, add_zero]

private lemma energy_sum_atSite_spinMatrix {d ℓ : ℕ} {ω : State d ℓ}
    (hω : TranslationInvariant ω) (Λ : Finset (Fin d → ℤ)) (i : Fin 3) :
    energy (∑ x : Λ, atSite x (spinMatrix ℓ i)) ω = (Λ.card : ℝ) * stateSpin ω i := by
  rw [energy, loc_map_sum', ql_map_sum, re_sum]
  have hterm : ∀ x : Λ,
      (ω.functional (loc Λ (atSite x (spinMatrix ℓ i)))).re = stateSpin ω i := by
    intro x
    rw [state_loc_atSite_eq_origin hω x (spinMatrix ℓ i)]
    obtain ⟨h0, h1, h2⟩ :=
      loc_spin (d := d) (ℓ := ℓ) (Λ := ({0} : Finset (Fin d → ℤ))) ⟨0, Finset.mem_singleton_self 0⟩
    fin_cases i
    · change (ω.functional (loc ({0} : Finset (Fin d → ℤ))
        (atSite ⟨0, Finset.mem_singleton_self 0⟩ (spinMatrix ℓ 0)))).re =
        (ω.functional (spinX d ℓ 0)).re
      rw [h0]
    · change (ω.functional (loc ({0} : Finset (Fin d → ℤ))
        (atSite ⟨0, Finset.mem_singleton_self 0⟩ (spinMatrix ℓ 1)))).re =
        (ω.functional (spinY d ℓ 0)).re
      rw [h1]
    · change (ω.functional (loc ({0} : Finset (Fin d → ℤ))
        (atSite ⟨0, Finset.mem_singleton_self 0⟩ (spinMatrix ℓ 2)))).re =
        (ω.functional (spinZ d ℓ 0)).re
      rw [h2]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private lemma euclidean_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖v i‖ ^ 2 = (v i) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

private def meanSquareObs {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) : QuasiLocal d ℓ :=
  ∑ i : Fin 3, loc Λ ((∑ x : Λ, atSite x (spinMatrix ℓ i)) ^ 2)

private lemma meanSquareObs_re {d ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (ω : State d ℓ) :
    (ω.functional (meanSquareObs Λ)).re =
      ∑ i : Fin 3, energy ((∑ x : Λ, atSite x (spinMatrix ℓ i)) ^ 2) ω := by
  rw [meanSquareObs, ql_map_sum, re_sum]
  rfl

private lemma mean_square_ge_of_ergodic {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ}
    (h : OneRadius C β) {ω : State d C.S_twice}
    (he : IsErgodic ω) (hω : IsEquilibrium (siteEnergy C β) ω) (Λ : Finset (Fin d → ℤ)) :
    magnetization C β 0 ^ 2 * (Λ.card : ℝ) ^ 2 ≤ (ω.functional (meanSquareObs Λ)).re := by
  rw [meanSquareObs_re, ← h ω he hω, euclidean_norm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hher := sum_atSite_spinMatrix_isHermitian (ℓ := C.S_twice) Λ i
  have hcs := sq_energy_le_energy_sq ω hher
  have htr := energy_sum_atSite_spinMatrix hω.1 Λ i
  rw [htr] at hcs
  have halg : (stateSpin ω i) ^ 2 * (Λ.card : ℝ) ^ 2 = ((Λ.card : ℝ) * stateSpin ω i) ^ 2 := by
    ring
  linarith

private abbrev LocalKey (d ℓ : ℕ) :=
  Σ Λ : Finset (Fin d → ℤ), (Λ → Fin (ℓ + 1)) × (Λ → Fin (ℓ + 1))

private def keyObs {d ℓ : ℕ} (k : LocalKey d ℓ) : QuasiLocal d ℓ :=
  loc k.1 (Matrix.single k.2.1 k.2.2 1)

private lemma state_ext_of_seq {d ℓ : ℕ} {enum : ℕ → LocalKey d ℓ}
    (henum : Function.Surjective enum) {ω₁ ω₂ : State d ℓ}
    (h : ∀ n : ℕ, ω₁.functional (keyObs (enum n)) = ω₂.functional (keyObs (enum n))) :
    ω₁.functional = ω₂.functional := by
  apply state_ext
  intro Λ
  ext σ τ
  obtain ⟨n, hn⟩ := henum ⟨Λ, (τ, σ)⟩
  have hobs : keyObs (enum n) = loc Λ (Matrix.single τ σ 1) := congrArg keyObs hn
  simpa [density, hobs] using h n

private def SeqClosed {d ℓ : ℕ} (F : Set (State d ℓ)) : Prop :=
  ∀ (η : ℕ → State d ℓ) (η₀ : State d ℓ),
    (∀ k, η k ∈ F) →
    (∀ A, Tendsto (fun k => (η k).functional A) atTop (𝓝 (η₀.functional A))) →
    η₀ ∈ F

private def SeqCont {d ℓ : ℕ} (φ : State d ℓ → ℝ) : Prop :=
  ∀ (η : ℕ → State d ℓ) (η₀ : State d ℓ),
    (∀ A, Tendsto (fun k => (η k).functional A) atTop (𝓝 (η₀.functional A))) →
    Tendsto (fun k => φ (η k)) atTop (𝓝 (φ η₀))

private def SeqAffine {d ℓ : ℕ} (φ : State d ℓ → ℝ) : Prop :=
  ∀ (ω ω₁ ω₂ : State d ℓ) (s : ℝ),
    ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional →
    φ ω = s * φ ω₁ + (1 - s) * φ ω₂

private lemma seqCont_re {d ℓ : ℕ} (A : QuasiLocal d ℓ) :
    SeqCont (fun ω : State d ℓ => (ω.functional A).re) :=
  fun _ _ hlim => (Complex.continuous_re.tendsto _).comp (hlim A)

private lemma seqCont_im {d ℓ : ℕ} (A : QuasiLocal d ℓ) :
    SeqCont (fun ω : State d ℓ => (ω.functional A).im) :=
  fun _ _ hlim => (Complex.continuous_im.tendsto _).comp (hlim A)

private lemma seqAffine_re {d ℓ : ℕ} (A : QuasiLocal d ℓ) :
    SeqAffine (fun ω : State d ℓ => (ω.functional A).re) := by
  intro ω ω₁ ω₂ s hmix
  dsimp only
  have h := congrArg (fun f => f A) hmix
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
  rw [h]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma seqAffine_im {d ℓ : ℕ} (A : QuasiLocal d ℓ) :
    SeqAffine (fun ω : State d ℓ => (ω.functional A).im) := by
  intro ω ω₁ ω₂ s hmix
  dsimp only
  have h := congrArg (fun f => f A) hmix
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
  rw [h]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma exists_min_on_seqClosed {d ℓ : ℕ} {F : Set (State d ℓ)}
    (hne : F.Nonempty) (hcl : SeqClosed F) {φ : State d ℓ → ℝ} (hφ : SeqCont φ) :
    ∃ ω ∈ F, ∀ ω' ∈ F, φ ω ≤ φ ω' := by
  have hbdd : BddBelow (φ '' F) := by
    by_contra hnb
    have hstep : ∀ k : ℕ, ∃ ω ∈ F, φ ω < -(k : ℝ) := by
      intro k
      by_contra h
      push_neg at h
      exact hnb ⟨-(k : ℝ), by rintro _ ⟨ω, hω, rfl⟩; exact h ω hω⟩
    choose η hηF hηlt using hstep
    obtain ⟨η₀, κ, hκ, hlim⟩ := state_subsequence η
    have hφlim : Tendsto (fun k => φ (η (κ k))) atTop (𝓝 (φ η₀)) :=
      hφ (fun k => η (κ k)) η₀ hlim
    have hle : ∀ k : ℕ, φ (η (κ k)) ≤ -(k : ℝ) := fun k => by
      have hk : (k : ℝ) ≤ (κ k : ℝ) := Nat.cast_le.mpr (hκ.id_le k)
      linarith [hηlt (κ k)]
    have hge : ∀ᶠ k : ℕ in atTop, φ η₀ - 1 < φ (η (κ k)) :=
      (tendsto_order.mp hφlim).1 (φ η₀ - 1) (by linarith)
    rcases Filter.eventually_atTop.mp hge with ⟨K, hK⟩
    let k : ℕ := max K (Nat.ceil (max 0 (1 - φ η₀)))
    have hk1 : φ η₀ - 1 < φ (η (κ k)) := hK k (le_max_left _ _)
    have hk2 : φ (η (κ k)) ≤ -(k : ℝ) := hle k
    have hk3 : 1 - φ η₀ ≤ (k : ℝ) := by
      calc 1 - φ η₀ ≤ max 0 (1 - φ η₀) := le_max_right _ _
        _ ≤ (Nat.ceil (max 0 (1 - φ η₀)) : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  let m : ℝ := sInf (φ '' F)
  have happrox : ∀ k : ℕ, ∃ ω ∈ F, φ ω < m + 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : m < m + 1 / ((k : ℝ) + 1) := by linarith
    rcases exists_lt_of_csInf_lt (hne.image φ) hlt with ⟨_, ⟨ω, hω, rfl⟩, hωlt⟩
    exact ⟨ω, hω, hωlt⟩
  choose η hηF hηlt using happrox
  obtain ⟨η₀, κ, hκ, hlim⟩ := state_subsequence η
  have hη₀F : η₀ ∈ F := hcl (fun k => η (κ k)) η₀ (fun k => hηF (κ k)) hlim
  have hφlim : Tendsto (fun k => φ (η (κ k))) atTop (𝓝 (φ η₀)) :=
    hφ (fun k => η (κ k)) η₀ hlim
  have hle_m : φ η₀ ≤ m := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let K : ℕ := Nat.ceil ε⁻¹
    have hK : 1 / ((K : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : ε⁻¹ ≤ (K : ℝ) := Nat.le_ceil ε⁻¹
      have h2 : ε⁻¹ < (K : ℝ) + 1 := by linarith
      have h3 := mul_lt_mul_of_pos_left h2 hε
      rwa [mul_inv_cancel₀ (ne_of_gt hε)] at h3
    refine le_of_tendsto hφlim ?_
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hkle : (K : ℝ) + 1 ≤ (κ k : ℝ) + 1 := by
      have : K + 1 ≤ κ k + 1 := Nat.add_le_add_right (le_trans hk (hκ.id_le k)) 1
      exact_mod_cast this
    have hdiv : 1 / ((κ k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hkle
    linarith [hηlt (κ k)]
  exact ⟨η₀, hη₀F, fun ω' hω' => hle_m.trans (csInf_le hbdd ⟨ω', hω', rfl⟩)⟩

private structure IsGoodFace {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ)
    (F : Set (State d C.S_twice)) : Prop where
  nonempty : F.Nonempty
  sub_eq : ∀ ω ∈ F, IsEquilibrium (siteEnergy C β) ω
  seqClosed : SeqClosed F
  face : ∀ ω ω₁ ω₂ : State d C.S_twice, ω ∈ F →
    TranslationInvariant ω₁ → TranslationInvariant ω₂ →
    ∀ s : ℝ, 0 < s → s < 1 →
      ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional →
      ω₁ ∈ F ∧ ω₂ ∈ F

private lemma goodFace_zero {d : ℕ} (hd : 1 ≤ d) (C : FiniteRangeCoupling d) (β : ℝ)
    {ω : State d C.S_twice} (hω : IsEquilibrium (siteEnergy C β) ω) :
    IsGoodFace C β {ω' | IsEquilibrium (siteEnergy C β) ω'} where
  nonempty := ⟨ω, hω⟩
  sub_eq := fun _ h => h
  seqClosed := fun _ _ hF hlim => equilibrium_closed hF hlim
  face := fun _ _ _ hF h₁ h₂ _ h0 h1 hmix => (equilibrium_face hd h₁ h₂ h0 h1 hmix).mp hF

private lemma goodFace_slice {d : ℕ} {C : FiniteRangeCoupling d} {β : ℝ}
    {F : Set (State d C.S_twice)} (hF : IsGoodFace C β F)
    {φ : State d C.S_twice → ℝ} (hcont : SeqCont φ) (haff : SeqAffine φ) :
    IsGoodFace C β {ω ∈ F | ∀ ω' ∈ F, φ ω ≤ φ ω'} where
  nonempty := by
    obtain ⟨ω, hωF, hmin⟩ := exists_min_on_seqClosed hF.nonempty hF.seqClosed hcont
    exact ⟨ω, hωF, hmin⟩
  sub_eq := fun ω hω => hF.sub_eq ω hω.1
  seqClosed := by
    intro η η₀ hη hlim
    refine ⟨hF.seqClosed η η₀ (fun k => (hη k).1) hlim, fun ω' hω' => ?_⟩
    exact le_of_tendsto (hcont η η₀ hlim) (Filter.Eventually.of_forall fun k => (hη k).2 ω' hω')
  face := by
    intro ω ω₁ ω₂ hω h₁ h₂ s h0 h1 hmix
    obtain ⟨hω₁F, hω₂F⟩ := hF.face ω ω₁ ω₂ hω.1 h₁ h₂ s h0 h1 hmix
    have hle₁ : φ ω ≤ φ ω₁ := hω.2 ω₁ hω₁F
    have hle₂ : φ ω ≤ φ ω₂ := hω.2 ω₂ hω₂F
    have heq : φ ω = s * φ ω₁ + (1 - s) * φ ω₂ := haff ω ω₁ ω₂ s hmix
    have hφ₁ : φ ω₁ = φ ω := by nlinarith
    have hφ₂ : φ ω₂ = φ ω := by nlinarith
    exact ⟨⟨hω₁F, fun ω' hω' => by rw [hφ₁]; exact hω.2 ω' hω'⟩,
      ⟨hω₂F, fun ω' hω' => by rw [hφ₂]; exact hω.2 ω' hω'⟩⟩

private lemma exists_ergodic_minimizer {d : ℕ} (hd : 1 ≤ d) (C : FiniteRangeCoupling d) (β : ℝ)
    {ω : State d C.S_twice} (hω : IsEquilibrium (siteEnergy C β) ω)
    (B : QuasiLocal d C.S_twice) :
    ∃ ω_star : State d C.S_twice,
      IsErgodic ω_star ∧ IsEquilibrium (siteEnergy C β) ω_star ∧
      (ω_star.functional B).re ≤ (ω.functional B).re := by
  haveI : Nonempty (LocalKey d C.S_twice) := ⟨⟨∅, fun _ => 0, fun _ => 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (LocalKey d C.S_twice)
  let seq : ℕ → QuasiLocal d C.S_twice := fun n => keyObs (enum n)
  let ψ : ℕ → State d C.S_twice → ℝ
    | 0 => fun η => (η.functional B).re
    | n + 1 =>
        if n % 2 = 0 then fun η => (η.functional (seq (n / 2))).re
        else fun η => (η.functional (seq (n / 2))).im
  have hψ_cont : ∀ n, SeqCont (ψ n) := by
    intro n
    cases n with
    | zero => exact seqCont_re B
    | succ n =>
        dsimp only [ψ]
        split_ifs
        · exact seqCont_re (seq (n / 2))
        · exact seqCont_im (seq (n / 2))
  have hψ_aff : ∀ n, SeqAffine (ψ n) := by
    intro n
    cases n with
    | zero => exact seqAffine_re B
    | succ n =>
        dsimp only [ψ]
        split_ifs
        · exact seqAffine_re (seq (n / 2))
        · exact seqAffine_im (seq (n / 2))
  let F : ℕ → Set (State d C.S_twice) :=
    Nat.rec {ω' | IsEquilibrium (siteEnergy C β) ω'}
      (fun n Fn => {ω' ∈ Fn | ∀ ω'' ∈ Fn, ψ n ω' ≤ ψ n ω''})
  have hF_good : ∀ n, IsGoodFace C β (F n) := by
    intro n
    induction n with
    | zero => exact goodFace_zero hd C β hω
    | succ n ih => exact goodFace_slice ih (hψ_cont n) (hψ_aff n)
  have hF_anti : ∀ {m n : ℕ}, m ≤ n → F n ⊆ F m := by
    intro m n hmn
    induction hmn with
    | refl => exact subset_rfl
    | step _ ih => exact fun x hx => ih hx.1
  choose η hη using fun n => (hF_good n).nonempty
  obtain ⟨ω_star, κ, hκ, hlim⟩ := state_subsequence η
  have hω_star : ∀ n, ω_star ∈ F n := by
    intro n
    refine (hF_good n).seqClosed (fun k => η (κ (k + n))) ω_star ?_ ?_
    · intro k
      have hle : n ≤ κ (k + n) := le_trans (Nat.le_add_left n k) (hκ.id_le (k + n))
      exact hF_anti hle (hη (κ (k + n)))
    · intro A
      exact (hlim A).comp (tendsto_add_atTop_nat n)
  have hω_star_eq : IsEquilibrium (siteEnergy C β) ω_star := hω_star 0
  have hω_star_erg : IsErgodic ω_star := by
    refine ⟨hω_star_eq.1, fun ω₁ ω₂ h₁ h₂ s h0 h1 hmix => ?_⟩
    have hmem : ∀ n, ω₁ ∈ F n ∧ ω₂ ∈ F n := fun n =>
      (hF_good n).face ω_star ω₁ ω₂ (hω_star n) h₁ h₂ s h0 h1 hmix
    have heq_ψ : ∀ n, ψ n ω₁ = ψ n ω_star ∧ ψ n ω₂ = ψ n ω_star := fun n => by
      have h1_in := (hmem (n + 1)).1
      have h2_in := (hmem (n + 1)).2
      have hs_in := hω_star (n + 1)
      exact ⟨le_antisymm (h1_in.2 ω_star (hω_star n)) (hs_in.2 ω₁ (hmem n).1),
        le_antisymm (h2_in.2 ω_star (hω_star n)) (hs_in.2 ω₂ (hmem n).2)⟩
    have hseq_eq : ∀ k,
        ω₁.functional (seq k) = ω_star.functional (seq k) ∧
        ω₂.functional (seq k) = ω_star.functional (seq k) := by
      intro k
      have hre := heq_ψ (2 * k + 1)
      have him := heq_ψ (2 * k + 2)
      have heven : (2 * k) % 2 = 0 := by omega
      have hdiv0 : (2 * k) / 2 = k := by omega
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have h1re : (ω₁.functional (seq k)).re = (ω_star.functional (seq k)).re := by
        simpa [ψ, heven, hdiv0] using hre.1
      have h2re : (ω₂.functional (seq k)).re = (ω_star.functional (seq k)).re := by
        simpa [ψ, heven, hdiv0] using hre.2
      have h1im : (ω₁.functional (seq k)).im = (ω_star.functional (seq k)).im := by
        simpa [ψ, hodd, hdiv1] using him.1
      have h2im : (ω₂.functional (seq k)).im = (ω_star.functional (seq k)).im := by
        simpa [ψ, hodd, hdiv1] using him.2
      exact ⟨Complex.ext h1re h1im, Complex.ext h2re h2im⟩
    exact ⟨state_ext_of_seq henum (fun k => (hseq_eq k).1),
      state_ext_of_seq henum (fun k => (hseq_eq k).2)⟩
  exact ⟨ω_star, hω_star_erg, hω_star_eq, (hω_star 1).2 ω hω⟩

/-- **The mean square of the averages over boxes** in every equilibrium state. -/
theorem mean_square_ge {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) (h : OneRadius C β)
    {ω : State d C.S_twice} (hω : IsEquilibrium (siteEnergy C β) ω) (Λ : Finset (Fin d → ℤ)) :
    magnetization C β 0 ^ 2 * (Λ.card : ℝ) ^ 2 ≤
      ∑ i : Fin 3, energy ((∑ x : Λ, atSite x (spinMatrix C.S_twice i)) ^ 2) ω := by
  have hd : 1 ≤ d := by have := C.hd; omega
  obtain ⟨ω_star, he, hω_star, hmin⟩ := exists_ergodic_minimizer hd C β hω (meanSquareObs Λ)
  have hge := mean_square_ge_of_ergodic C h he hω_star Λ
  rw [← meanSquareObs_re]
  exact hge.trans hmin

end HeisenbergDyson
