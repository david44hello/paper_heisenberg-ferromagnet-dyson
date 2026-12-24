-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.EnergyEntropy
public import HeisenbergDyson.SiteEnergy

@[expose] public section

/-!
# Translation-invariant KMS states are equilibrium states
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg Filter Topology HeisenbergDyson.Entropy HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ} {C : FiniteRangeCoupling d} {β : ℝ}

/-- The ordered pairs of sites over a bond that meet `Λ` and do not lie in `Λ`. -/
def crossing (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ)) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (incidentPairs C Λ).filter fun e => ¬ (e.1 ∈ Λ ∧ e.2 ∈ Λ)

/-! ### Helper lemmas for `QuasiLocal` homomorphisms and functionals -/

private lemma clm_map_sum {ℓ : ℕ} {ι : Type*} (s : Finset ι)
    (f : QuasiLocal d ℓ →L[ℂ] ℂ) (g : ι → QuasiLocal d ℓ) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  Finset.induction_on s f.map_zero fun a s ha ih => by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, f.map_add, ih]

private lemma loc_zero {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) :
    loc Λ (0 : Observable Λ ℓ) = 0 :=
  map_zero (loc Λ)

private lemma loc_one {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) :
    loc Λ (1 : Observable Λ ℓ) = 1 :=
  map_one (loc Λ)

private lemma loc_add {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A + B) = loc Λ A + loc Λ B :=
  map_add (loc Λ) A B

private lemma loc_sub {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A - B) = loc Λ A - loc Λ B :=
  map_sub (loc Λ) A B

private lemma loc_mul {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A * B) = loc Λ A * loc Λ B :=
  map_mul (loc Λ) A B

private lemma loc_smul {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (c : ℂ) (A : Observable Λ ℓ) :
    loc Λ (c • A) = c • loc Λ A :=
  map_smul (loc Λ) c A

private lemma loc_star {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ) :
    loc Λ Aᴴ = star (loc Λ A) := by
  rw [← Matrix.star_eq_conjTranspose]
  exact map_star (loc Λ) A

private lemma loc_sum {ℓ : ℕ} {ι : Type*} (s : Finset ι) (Λ : Finset (Fin d → ℤ))
    (f : ι → Observable Λ ℓ) :
    loc Λ (∑ i ∈ s, f i) = ∑ i ∈ s, loc Λ (f i) :=
  Finset.induction_on s (loc_zero Λ) fun a s ha ih => by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, loc_add, ih]

private lemma loc_list_prod {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (L : List (Observable Λ ℓ)) :
    loc Λ L.prod = (L.map (loc Λ)).prod := by
  induction L with
  | nil => simpa using loc_one Λ
  | cons a L ih => rw [List.prod_cons, List.map_cons, List.prod_cons, loc_mul, ih]

private lemma loc_add3_mul {ℓ : ℕ} (Λ : Finset (Fin d → ℤ))
    (A₁ B₁ A₂ B₂ A₃ B₃ : Observable Λ ℓ) :
    loc Λ (A₁ * B₁ + A₂ * B₂ + A₃ * B₃) =
      loc Λ A₁ * loc Λ B₁ + loc Λ A₂ * loc Λ B₂ + loc Λ A₃ * loc Λ B₃ := by
  rw [loc_add, loc_add, loc_mul, loc_mul, loc_mul]

/-! ### Hamiltonian identification and Hermiticity -/

private lemma sum_coe_eq {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (∑ x : s, f x.val) = ∑ x ∈ s, f x :=
  Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private lemma loc_spinDot {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (x y : Λ) :
    loc Λ (spinDot ℓ x y) =
      spinX d ℓ x.val * spinX d ℓ y.val +
        spinY d ℓ x.val * spinY d ℓ y.val +
        spinZ d ℓ x.val * spinZ d ℓ y.val := by
  have h1 : spinDot ℓ x y =
      atSite x (spinMatrix ℓ 0) * atSite y (spinMatrix ℓ 0) +
        atSite x (spinMatrix ℓ 1) * atSite y (spinMatrix ℓ 1) +
        atSite x (spinMatrix ℓ 2) * atSite y (spinMatrix ℓ 2) := by
    ext σ τ
    simp only [spinDot, Matrix.sum_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  have hx := loc_spin (ℓ := ℓ) x
  have hy := loc_spin (ℓ := ℓ) y
  calc loc Λ (spinDot ℓ x y)
      = loc Λ (atSite x (spinMatrix ℓ 0) * atSite y (spinMatrix ℓ 0) +
          atSite x (spinMatrix ℓ 1) * atSite y (spinMatrix ℓ 1) +
          atSite x (spinMatrix ℓ 2) * atSite y (spinMatrix ℓ 2)) := congrArg (loc Λ) h1
    _ = loc Λ (atSite x (spinMatrix ℓ 0)) * loc Λ (atSite y (spinMatrix ℓ 0)) +
          loc Λ (atSite x (spinMatrix ℓ 1)) * loc Λ (atSite y (spinMatrix ℓ 1)) +
          loc Λ (atSite x (spinMatrix ℓ 2)) * loc Λ (atSite y (spinMatrix ℓ 2)) :=
        loc_add3_mul Λ _ _ _ _ _ _
    _ = spinX d ℓ x.val * spinX d ℓ y.val +
          spinY d ℓ x.val * spinY d ℓ y.val +
          spinZ d ℓ x.val * spinZ d ℓ y.val :=
        congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (congrArg₂ (· * ·) hx.1 hy.1) (congrArg₂ (· * ·) hx.2.1 hy.2.1))
          (congrArg₂ (· * ·) hx.2.2 hy.2.2)

private lemma loc_cubeHamiltonian (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ)) :
    loc Λ (cubeHamiltonian C Λ) = localHamiltonian C Λ := by
  simp only [cubeHamiltonian, localHamiltonian, loc_smul, loc_sum, loc_spinDot]
  refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
  rw [sum_coe_eq Λ (fun x => ∑ y : Λ, (C.J (y.val - x) : ℂ) •
    (spinX d C.S_twice x * spinX d C.S_twice y.val +
      spinY d C.S_twice x * spinY d C.S_twice y.val +
      spinZ d C.S_twice x * spinZ d C.S_twice y.val))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sum_coe_eq Λ (fun y => (C.J (y - x) : ℂ) •
    (spinX d C.S_twice x * spinX d C.S_twice y +
      spinY d C.S_twice x * spinY d C.S_twice y +
      spinZ d C.S_twice x * spinZ d C.S_twice y))

private lemma spinMatrix_isHermitian (ℓ : ℕ) (a : Fin 3) : (spinMatrix ℓ a).IsHermitian := by
  match a with
  | ⟨0, _⟩ =>
    change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm (spinRaise ℓ)ᴴ (spinRaise ℓ)]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [hhalf]
  | ⟨1, _⟩ =>
    change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have h1 : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
      rw [Complex.star_def]
      simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I, mul_neg, div_neg]
    rw [h1, neg_smul, ← smul_neg, neg_sub]
  | ⟨2, _⟩ =>
    change (spin3 ℓ)ᴴ = spin3 ℓ
    ext i j
    simp only [spin3, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · subst h1
      rw [Complex.star_def, map_sub, map_natCast, map_div₀, map_natCast, map_ofNat]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

private lemma atSite_conjTranspose {X : Type} [Fintype X] {ℓ : ℕ} (x : X)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    (atSite x A)ᴴ = atSite x Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, atSite]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 fun y hy => (h1 y hy).symm
  · exfalso; exact h1 fun y hy => (h2 y hy).symm
  · simp

private lemma spinDot_conjTranspose {X : Type} [Fintype X] (ℓ : ℕ) (x y : X) :
    (spinDot ℓ x y)ᴴ = spinDot ℓ y x := by
  simp only [spinDot, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, atSite_conjTranspose]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(spinMatrix_isHermitian ℓ a).eq]

private lemma cubeHamiltonian_isHermitian (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ)) :
    (cubeHamiltonian C Λ).IsHermitian := by
  change (cubeHamiltonian C Λ)ᴴ = cubeHamiltonian C Λ
  unfold cubeHamiltonian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hhalf : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat]
  rw [hhalf]
  refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, spinDot_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsym : C.J (x.val - y.val) = C.J (y.val - x.val) := by
    rw [← C.hJ_symm (y.val - x.val), neg_sub]
  rw [hsym]

private lemma neg_smul_isHermitian {n : Type} [Fintype n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (β : ℝ) : ((-(β : ℂ)) • H).IsHermitian := by
  change ((-(β : ℂ)) • H)ᴴ = (-(β : ℂ)) • H
  rw [Matrix.conjTranspose_smul, hH.eq]
  have hβ : star (-(β : ℂ)) = -(β : ℂ) := by
    rw [star_neg, Complex.star_def, Complex.conj_ofReal]
  rw [hβ]

/-! ### Membership of `loc Λ M` in `localAlgebra` -/

private lemma list_prod_atSite {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (L : List X) (hL : L.Nodup) (σ τ : X → Fin (ℓ + 1)) (α β : X → Fin (ℓ + 1)) :
    ((L.map fun x => atSite x (Matrix.single (σ x) (τ x) (1 : ℂ))).prod) α β =
      if (∀ x ∈ L, α x = σ x ∧ β x = τ x) ∧ (∀ x, x ∉ L → α x = β x) then 1 else 0 := by
  induction L generalizing α with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil, false_implies,
      implies_true, true_and, not_false_eq_true, forall_true_left]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 fun x => congr_fun h1 x
    · exfalso; exact h1 (funext h2)
    · rfl
  | cons x L' ih =>
    rw [List.nodup_cons] at hL
    rcases hL with ⟨hxL', hL'⟩
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    let γ₀ : X → Fin (ℓ + 1) := Function.update α x (τ x)
    rw [Finset.sum_eq_single γ₀]
    · rw [ih hL' γ₀]
      simp only [atSite, Matrix.single_apply]
      have hupd_ne : ∀ y, y ≠ x → α y = γ₀ y := fun y hy => (Function.update_of_ne hy _ _).symm
      have hupd_eq : γ₀ x = τ x := Function.update_self x (τ x) α
      rw [if_pos hupd_ne]
      simp only [hupd_eq, and_true]
      by_cases h1 : σ x = α x
      · by_cases h2 : (∀ y ∈ L', γ₀ y = σ y ∧ β y = τ y) ∧ (∀ y, y ∉ L' → γ₀ y = β y)
        · have h3 : (∀ y ∈ x :: L', α y = σ y ∧ β y = τ y) ∧ (∀ y, y ∉ x :: L' → α y = β y) := by
            refine ⟨fun y hy => ?_, fun y hy => ?_⟩
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨h1.symm, (h2.2 y hxL').symm.trans hupd_eq⟩
              · have hne : y ≠ x := fun heq => hxL' (heq ▸ hy')
                exact ⟨(hupd_ne y hne).trans (h2.1 y hy').1, (h2.1 y hy').2⟩
            · have hne : y ≠ x := fun heq => hy (List.mem_cons.mpr (Or.inl heq))
              have hnotL' : y ∉ L' := fun hy' => hy (List.mem_cons_of_mem x hy')
              exact (hupd_ne y hne).trans (h2.2 y hnotL')
          rw [if_pos h1, if_pos h2, if_pos h3, mul_one]
        · have h3 : ¬ ((∀ y ∈ x :: L', α y = σ y ∧ β y = τ y) ∧
              (∀ y, y ∉ x :: L' → α y = β y)) := by
            intro h3; apply h2
            refine ⟨fun y hy' => ?_, fun y hy => ?_⟩
            · have hne : y ≠ x := fun heq => hxL' (heq ▸ hy')
              have := h3.1 y (List.mem_cons_of_mem x hy')
              exact ⟨(hupd_ne y hne).symm.trans this.1, this.2⟩
            · by_cases hyx : y = x
              · rw [hyx]
                exact hupd_eq.trans (h3.1 x (List.mem_cons.mpr (Or.inl rfl))).2.symm
              · have hnot : y ∉ x :: L' := by simp [hyx, hy]
                exact (hupd_ne y hyx).symm.trans (h3.2 y hnot)
          rw [if_pos h1, if_neg h2, if_neg h3, mul_zero]
      · have h3 : ¬ ((∀ y ∈ x :: L', α y = σ y ∧ β y = τ y) ∧
            (∀ y, y ∉ x :: L' → α y = β y)) :=
          fun h3 => h1 (h3.1 x (List.mem_cons.mpr (Or.inl rfl))).1.symm
        rw [if_neg h1, if_neg h3, zero_mul]
    · intro γ _ hγ
      simp only [atSite, Matrix.single_apply]
      split_ifs with h1 h2
      · exfalso; apply hγ
        funext y
        by_cases hyx : y = x
        · subst hyx; simp only [γ₀, Function.update_self]; exact h2.2.symm
        · simp only [γ₀, Function.update_of_ne hyx]; exact (h1 y hyx).symm
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ γ₀) hmem

private lemma single_eq_list_prod {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (σ τ : X → Fin (ℓ + 1)) :
    Matrix.single σ τ (1 : ℂ) =
      ((Finset.univ : Finset X).toList.map fun x =>
        atSite x (Matrix.single (σ x) (τ x) (1 : ℂ))).prod := by
  ext α β
  refine Eq.trans ?_
    (list_prod_atSite (Finset.univ : Finset X).toList (Finset.nodup_toList _) σ τ α β).symm
  simp only [Matrix.single_apply, Finset.mem_toList, Finset.mem_univ, forall_true_left,
    not_true_eq_false, false_implies, implies_true, and_true]
  by_cases h : σ = α ∧ τ = β
  · have h' : ∀ x : X, α x = σ x ∧ β x = τ x :=
      fun x => ⟨(congr_fun h.1 x).symm, (congr_fun h.2 x).symm⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ x : X, α x = σ x ∧ β x = τ x := fun h' =>
      h ⟨funext fun x => (h' x).1.symm, funext fun x => (h' x).2.symm⟩
    rw [if_neg h, if_neg h']

private lemma loc_atSite_single {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Λ) (a b : Fin (ℓ + 1)) :
    loc Λ (atSite x (Matrix.single a b (1 : ℂ))) = localUnit d ℓ x.val a b := by
  rw [loc_atSite]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single_apply]
    · intro b' _ hb'; simp [Matrix.single_apply, hb'.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [Matrix.single_apply, ha'.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma matrix_eq_sum_single {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M = ∑ σ : n, ∑ τ : n, M σ τ • Matrix.single σ τ (1 : ℂ) := by
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro τ _ hτ; simp [hτ]
    · intro hβ; exact absurd (Finset.mem_univ β) hβ
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp [hσ]
  · intro hα; exact absurd (Finset.mem_univ α) hα

private lemma loc_mem_localAlgebra {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (M : Observable Λ ℓ) :
    loc Λ M ∈ localAlgebra d ℓ (Λ : Set (Fin d → ℤ)) := by
  rw [matrix_eq_sum_single M, loc_sum]
  refine sum_mem fun σ _ => ?_
  rw [loc_sum]
  refine sum_mem fun τ _ => ?_
  rw [loc_smul]
  refine SMulMemClass.smul_mem (M σ τ) ?_
  rw [single_eq_list_prod σ τ, loc_list_prod]
  refine list_prod_mem fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
  rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
  rw [loc_atSite_single]
  exact OAI.Heisenberg.localUnit_mem_localAlgebra d ℓ (Λ : Set (Fin d → ℤ)) x.property (σ x) (τ x)

/-! ### Exponential, `logTr`, and spectral decomposition of Hermitian matrices -/

private lemma hasDerivAt_normedSpace_exp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) * c))
      (c * NormedSpace.exp ((t : ℂ) * c)) t := by
  have h := OAI.SpinEvolution.exponential_derivative
    (OAI.SpinEvolution.leftRegular c) (1 : ℂ) t
  have hsmul : ∀ s : ℝ, (s : ℂ) • OAI.SpinEvolution.leftRegular c =
      OAI.SpinEvolution.leftRegular ((s : ℂ) * c) := by
    intro s
    ext z
    simp [OAI.SpinEvolution.leftRegular_apply, mul_assoc]
  have heq :
      (fun s : ℝ => NormedSpace.exp ((s : ℂ) • OAI.SpinEvolution.leftRegular c) (1 : ℂ)) =
        (fun s : ℝ => NormedSpace.exp ((s : ℂ) * c)) := by
    funext s
    rw [hsmul s, OAI.SpinEvolution.exp_left, OAI.SpinEvolution.leftRegular_apply, mul_one]
  have hval : NormedSpace.exp ((t : ℂ) • OAI.SpinEvolution.leftRegular c)
      (OAI.SpinEvolution.leftRegular c (1 : ℂ)) = c * NormedSpace.exp ((t : ℂ) * c) := by
    rw [hsmul t, OAI.SpinEvolution.exp_left, OAI.SpinEvolution.leftRegular_apply,
      OAI.SpinEvolution.leftRegular_apply, mul_one, mul_comm]
  rw [heq, hval] at h
  exact h

private lemma normedSpace_exp_ofReal (r : ℝ) :
    NormedSpace.exp (r : ℂ) = (Real.exp r : ℂ) := by
  let φ : ℝ → ℂ := fun s => NormedSpace.exp ((s : ℂ) * (-1 : ℂ)) * (Real.exp s : ℂ)
  have hderiv : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have h1 := hasDerivAt_normedSpace_exp_mul (-1 : ℂ) t
    have h2 : HasDerivAt (fun s : ℝ => (Real.exp s : ℂ)) (Real.exp t : ℂ) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_exp t)
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hconst : φ (-r) = φ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) (-r) 0
  have h0 : φ 0 = 1 := by
    simp [φ, NormedSpace.exp_zero]
  rw [h0] at hconst
  have hmul := congrArg (fun z : ℂ => z * (Real.exp r : ℂ)) hconst
  dsimp only [φ] at hmul
  have harg : ((-r : ℝ) : ℂ) * (-1 : ℂ) = (r : ℂ) := by
    push_cast; ring
  rw [harg, one_mul, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, mul_one] at hmul
  exact hmul

private lemma summable_exp_term (r : ℝ) :
    Summable (fun k : ℕ => (k.factorial : ℚ)⁻¹ • (r : ℂ) ^ k) := by
  let N : ℕ := Nat.ceil (2 * |r|) + 1
  have hge : ∀ k : ℕ, N ≤ k → ‖(k.factorial : ℚ)⁻¹ • (r : ℂ) ^ k‖ ≤
      ((|r| ^ N / (N.factorial : ℝ)) * (2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hnorm : ∀ j : ℕ, ‖(j.factorial : ℚ)⁻¹ • (r : ℂ) ^ j‖ = |r| ^ j / (j.factorial : ℝ) := by
      intro j
      rw [Rat.smul_def, norm_mul]
      push_cast
      rw [norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        div_eq_inv_mul]
    rw [hnorm (N + m)]
    have hind : ∀ j : ℕ, |r| ^ (N + j) / ((N + j).factorial : ℝ) ≤
        (|r| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, pow_succ, pow_succ, Nat.factorial_succ]
        push_cast
        have hstep : |r| / ((N : ℝ) + (j : ℝ) + 1) ≤ 1 / 2 := by
          have hN : 2 * |r| ≤ (N : ℝ) := by
            have hceil : 2 * |r| ≤ (Nat.ceil (2 * |r|) : ℝ) := Nat.le_ceil _
            dsimp only [N]; push_cast; linarith
          have hden : (0 : ℝ) < (N : ℝ) + (j : ℝ) + 1 := by positivity
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          linarith [Nat.cast_nonneg (α := ℝ) j]
        calc |r| ^ (N + j) * |r| / (((N : ℝ) + (j : ℝ) + 1) * ((N + j).factorial : ℝ))
            = |r| ^ (N + j) * |r| / (((N + j).factorial : ℝ) * ((N : ℝ) + (j : ℝ) + 1)) := by
              rw [mul_comm ((N : ℝ) + (j : ℝ) + 1) ((N + j).factorial : ℝ)]
          _ = (|r| ^ (N + j) / ((N + j).factorial : ℝ)) * (|r| / ((N : ℝ) + (j : ℝ) + 1)) :=
              (div_mul_div_comm (|r| ^ (N + j)) ((N + j).factorial : ℝ) |r|
                ((N : ℝ) + (j : ℝ) + 1)).symm
          _ ≤ ((|r| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j) * (1 / 2) :=
              mul_le_mul ih hstep (by positivity) (by positivity)
          _ = (|r| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2)) := by ring
    refine (hind m).trans (le_of_eq ?_)
    have h2 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    calc (|r| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ m
        = (|r| ^ N / (N.factorial : ℝ)) * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ m := by
          rw [h2, mul_one]
      _ = (|r| ^ N / (N.factorial : ℝ)) * (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ m) := by
          ring
      _ = (|r| ^ N / (N.factorial : ℝ)) * (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (N + m) := by
          rw [← pow_add]
  have hgeom : Summable (fun k : ℕ =>
      ((|r| ^ N / (N.factorial : ℝ)) * (2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_norm_bounded_eventually hgeom
    (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_atTop.mpr ⟨N, hge⟩)

private lemma hasSum_exp_ofReal (r : ℝ) :
    HasSum (fun k : ℕ => (r : ℂ) ^ k / (k.factorial : ℂ)) (Real.exp r : ℂ) := by
  have hs := (summable_exp_term r).hasSum
  have hexp : (∑' k : ℕ, (k.factorial : ℚ)⁻¹ • (r : ℂ) ^ k) = (Real.exp r : ℂ) := by
    have h1 : NormedSpace.exp (r : ℂ) = ∑' k : ℕ, (k.factorial : ℚ)⁻¹ • (r : ℂ) ^ k :=
      congr_fun NormedSpace.exp_eq_tsum_rat (r : ℂ)
    rw [← h1, normedSpace_exp_ofReal]
  rw [hexp] at hs
  have heq : (fun k : ℕ => (k.factorial : ℚ)⁻¹ • (r : ℂ) ^ k) =
      (fun k : ℕ => (r : ℂ) ^ k / (k.factorial : ℂ)) :=
    funext fun k => by rw [Rat.smul_def]; push_cast; ring
  rwa [heq] at hs

private lemma conj_pow {n : Type} [Fintype n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1)
    (D : Matrix n n ℂ) (k : ℕ) :
    (U * D * Uᴴ) ^ k = U * D ^ k * Uᴴ := by
  induction k with
  | zero => simp [hUUh]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * D ^ k * Uᴴ * (U * D * Uᴴ)
        = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D ^ k * D) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma conj_diagonal_apply {n : Type} [Fintype n]
    (U : Matrix n n ℂ) (v : n → ℂ) (x y : n) :
    (U * Matrix.diagonal v * Uᴴ) x y = ∑ i : n, U x i * v i * Uᴴ i y := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exp_conj_diagonal {n : Type} [Fintype n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) (a : n → ℝ) :
    NormedSpace.exp (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * Uᴴ := by
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  have htsum : NormedSpace.exp (U * D * Uᴴ) =
      ∑' k : ℕ, (k.factorial : ℚ)⁻¹ • (U * D * Uᴴ) ^ k :=
    congr_fun NormedSpace.exp_eq_tsum_rat (U * D * Uᴴ)
  rw [htsum]
  refine HasSum.tsum_eq ?_
  rw [HasSum]
  change Tendsto
    (fun s : Finset ℕ => fun x y => (∑ k ∈ s, ((k.factorial : ℚ)⁻¹ • (U * D * Uᴴ) ^ k)) x y)
    (SummationFilter.unconditional ℕ).filter
    (𝓝 (fun x y => (U * Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * Uᴴ) x y))
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_pi_nhds]
  intro y
  have hterm : ∀ k : ℕ,
      (((k.factorial : ℚ)⁻¹ • (U * D * Uᴴ) ^ k) : Matrix n n ℂ) x y =
        ∑ i : n, U x i * ((a i : ℂ) ^ k / (k.factorial : ℂ)) * Uᴴ i y := by
    intro k
    rw [conj_pow hUUh hUhU]
    have hDpow : D ^ k = Matrix.diagonal (fun i => (a i : ℂ) ^ k) := by
      rw [Matrix.diagonal_pow]; rfl
    rw [hDpow, Matrix.smul_apply, conj_diagonal_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]
    push_cast
    ring
  have hsum_eq : ∀ s : Finset ℕ,
      (∑ k ∈ s, ((k.factorial : ℚ)⁻¹ • (U * D * Uᴴ) ^ k)) x y =
        ∑ i : n, ∑ k ∈ s, U x i * ((a i : ℂ) ^ k / (k.factorial : ℂ)) * Uᴴ i y := by
    intro s
    simp only [Matrix.sum_apply, hterm]
    exact Finset.sum_comm
  simp_rw [hsum_eq]
  rw [conj_diagonal_apply]
  refine tendsto_finset_sum Finset.univ fun i _ => ?_
  exact ((hasSum_exp_ofReal (a i)).mul_left (U x i)).mul_right (Uᴴ i y)

private lemma logTr_conj_diagonal_cl {n : Type} [Fintype n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) (a : n → ℝ) :
    logTr (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) = Real.log (∑ i, Real.exp (a i)) := by
  rw [logTr, exp_conj_diagonal hUUh hUhU a, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU,
    Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma logTr_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) (a : n → ℝ) :
    logTr (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) = Real.log (∑ i, Real.exp (a i)) := by
  have h1 := @logTr_conj_diagonal_cl n _ U
    (by ext x y; rw [hUUh]; simp only [Matrix.one_apply]; by_cases h : x = y <;> simp [h])
    (by ext x y; rw [hUhU]; simp only [Matrix.one_apply]; by_cases h : x = y <;> simp [h]) a
  rw [← h1]
  refine congrArg (fun M => logTr (U * M * Uᴴ)) ?_
  ext x y
  simp only [Matrix.diagonal_apply]
  by_cases h : x = y <;> simp [h]

private lemma logTr_neg_smul_spec {n : Type} [Fintype n] [DecidableEq n]
    {H V : Matrix n n ℂ} (hVVh : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1)
    (E : n → ℝ) (hH_spec : H = V * Matrix.diagonal (fun j => (E j : ℂ)) * Vᴴ) (β : ℝ) :
    logTr ((-(β : ℂ)) • H) = Real.log (∑ j, Real.exp (-β * E j)) := by
  have hβH : (-(β : ℂ)) • H = V * Matrix.diagonal (fun j => ((-β * E j : ℝ) : ℂ)) * Vᴴ := by
    rw [hH_spec, ← smul_mul_assoc, ← mul_smul_comm]
    refine congrArg (fun M => V * M * Vᴴ) ?_
    ext x y
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hxy : x = y <;> simp [hxy]
  rw [hβH]
  exact logTr_conj_diagonal hVVh hVhV (fun j => -β * E j)

private lemma spectral_le_entropy_cl {n : Type} [Fintype n] [Nonempty n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1)
    {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (p i) ≤ entropy (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) := by
  have hU : U ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using hUUh
  exact spectral_le_entropy hU hp hp1

private lemma spectral_le_entropy_dec {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1)
    {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (p i) ≤ entropy (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) := by
  have h1 := @spectral_le_entropy_cl n _ _ U
    (by ext x y; rw [hUUh]; simp only [Matrix.one_apply]; by_cases h : x = y <;> simp [h])
    p hp hp1
  refine h1.trans (le_of_eq (congrArg (fun M => entropy (U * M * Uᴴ)) ?_))
  ext x y
  simp only [Matrix.diagonal_apply]
  by_cases h : x = y <;> simp [h]

private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
          (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have hs := hM.spectral_theorem
  simp only [Matrix.star_eq_conjTranspose, Function.comp_def] at hs
  exact hs

/-! ### Rank-one matrix unit identities -/

private lemma single_conjTranspose {n : Type} [Fintype n] [DecidableEq n] (j i : n) :
    (Matrix.single j i (1 : ℂ))ᴴ = Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]

private lemma single_mul_single_eq {n : Type} [Fintype n] [DecidableEq n] (a b c : n) :
    Matrix.single a b (1 : ℂ) * Matrix.single b c (1 : ℂ) = Matrix.single a c (1 : ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · by_cases h1 : a = x <;> by_cases h2 : c = y <;> simp [h1, h2]
  · intro k _ hkb; simp [hkb.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma single_mul_diagonal_mul_single {n : Type} [Fintype n] [DecidableEq n]
    (v : n → ℂ) (i j : n) :
    Matrix.single i j (1 : ℂ) * Matrix.diagonal v * Matrix.single j i (1 : ℂ) =
      v j • Matrix.single i i (1 : ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · by_cases hx : i = x <;> by_cases hy : i = y <;> simp [hx, hy]
    · intro l _ hlj; simp [hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hkj; simp [hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_single_diag {n : Type} [Fintype n] [DecidableEq n] :
    (∑ i : n, Matrix.single i i (1 : ℂ)) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y <;> simp [h]
  · intro k _ hkx; simp [hkx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma rankOne_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (i j : n) :
    (V * Matrix.single j i (1 : ℂ) * Uᴴ)ᴴ = U * Matrix.single i j (1 : ℂ) * Vᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    single_conjTranspose, Matrix.mul_assoc]

private lemma rankOne_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} (hVhV : Vᴴ * V = 1) (i j : n) :
    (V * Matrix.single j i (1 : ℂ) * Uᴴ)ᴴ * (V * Matrix.single j i (1 : ℂ) * Uᴴ) =
      U * Matrix.single i i (1 : ℂ) * Uᴴ := by
  rw [rankOne_conjTranspose]
  calc U * Matrix.single i j (1 : ℂ) * Vᴴ * (V * Matrix.single j i (1 : ℂ) * Uᴴ)
      = U * Matrix.single i j (1 : ℂ) * (Vᴴ * V) * Matrix.single j i (1 : ℂ) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.single i j (1 : ℂ) * Matrix.single j i (1 : ℂ)) * Uᴴ := by
        rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.single i i (1 : ℂ) * Uᴴ := by rw [single_mul_single_eq]

private lemma rankOne_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} (hUhU : Uᴴ * U = 1) (i j : n) :
    (V * Matrix.single j i (1 : ℂ) * Uᴴ) * (V * Matrix.single j i (1 : ℂ) * Uᴴ)ᴴ =
      V * Matrix.single j j (1 : ℂ) * Vᴴ := by
  rw [rankOne_conjTranspose]
  calc V * Matrix.single j i (1 : ℂ) * Uᴴ * (U * Matrix.single i j (1 : ℂ) * Vᴴ)
      = V * Matrix.single j i (1 : ℂ) * (Uᴴ * U) * Matrix.single i j (1 : ℂ) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = V * (Matrix.single j i (1 : ℂ) * Matrix.single i j (1 : ℂ)) * Vᴴ := by
        rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.single j j (1 : ℂ) * Vᴴ := by rw [single_mul_single_eq]

private lemma rankOne_sandwich_spec {n : Type} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} (hVhV : Vᴴ * V = 1) (E : n → ℝ) (i j : n) :
    (V * Matrix.single j i (1 : ℂ) * Uᴴ)ᴴ *
        (V * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ) *
        (V * Matrix.single j i (1 : ℂ) * Uᴴ) =
      (E j : ℂ) • (U * Matrix.single i i (1 : ℂ) * Uᴴ) := by
  rw [rankOne_conjTranspose]
  calc U * Matrix.single i j (1 : ℂ) * Vᴴ *
        (V * Matrix.diagonal (fun k => (E k : ℂ)) * Vᴴ) *
        (V * Matrix.single j i (1 : ℂ) * Uᴴ)
      = U * Matrix.single i j (1 : ℂ) * (Vᴴ * V) *
          Matrix.diagonal (fun k => (E k : ℂ)) * (Vᴴ * V) *
          Matrix.single j i (1 : ℂ) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.single i j (1 : ℂ) * Matrix.diagonal (fun k => (E k : ℂ)) *
          Matrix.single j i (1 : ℂ)) * Uᴴ := by
        rw [hVhV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * ((E j : ℂ) • Matrix.single i i (1 : ℂ)) * Uᴴ := by
        rw [single_mul_diagonal_mul_single]
    _ = (E j : ℂ) • (U * Matrix.single i i (1 : ℂ) * Uᴴ) := by
        rw [mul_smul_comm, smul_mul_assoc]

private lemma sum_unitary_proj {n : Type} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUUh : U * Uᴴ = 1) :
    ∑ i : n, U * Matrix.single i i (1 : ℂ) * Uᴴ = 1 := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_diag, Matrix.mul_one, hUUh]

private lemma trace_spec_proj {n : Type} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUhU : Uᴴ * U = 1) (v : n → ℂ) (i : n) :
    (U * Matrix.diagonal v * Uᴴ * (U * Matrix.single i i (1 : ℂ) * Uᴴ)).trace = v i := by
  have hmul : U * Matrix.diagonal v * Uᴴ * (U * Matrix.single i i (1 : ℂ) * Uᴴ) =
      U * (Matrix.diagonal v * Matrix.single i i (1 : ℂ)) * Uᴴ := by
    calc U * Matrix.diagonal v * Uᴴ * (U * Matrix.single i i (1 : ℂ) * Uᴴ)
        = U * Matrix.diagonal v * (Uᴴ * U) * Matrix.single i i (1 : ℂ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal v * Matrix.single i i (1 : ℂ)) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def rankOneMat {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (i j : n) : Matrix n n ℂ :=
  V * Matrix.single j i (1 : ℂ) * Uᴴ

private lemma rankOne_interior_mat_sum {n : Type} [Fintype n] [DecidableEq n]
    {U V H : Matrix n n ℂ} (hUUh : U * Uᴴ = 1) (hVhV : Vᴴ * V = 1)
    (E : n → ℝ) (hH_spec : H = V * Matrix.diagonal (fun j => (E j : ℂ)) * Vᴴ) (j : n) :
    ∑ i : n, ((rankOneMat U V i j)ᴴ * H * rankOneMat U V i j -
        (rankOneMat U V i j)ᴴ * rankOneMat U V i j * H) = (E j : ℂ) • 1 - H := by
  have hU_proj_sum : ∑ i : n, U * Matrix.single i i (1 : ℂ) * Uᴴ = 1 := sum_unitary_proj hUUh
  have h1 : ∀ i, (rankOneMat U V i j)ᴴ * H * rankOneMat U V i j =
      (E j : ℂ) • (U * Matrix.single i i (1 : ℂ) * Uᴴ) := by
    intro i
    rw [hH_spec]
    exact rankOne_sandwich_spec hVhV E i j
  have h2 : ∀ i, (rankOneMat U V i j)ᴴ * rankOneMat U V i j =
      U * Matrix.single i i (1 : ℂ) * Uᴴ := fun i =>
    rankOne_conjTranspose_mul hVhV i j
  simp_rw [h1, h2]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hU_proj_sum, ← Finset.sum_mul, hU_proj_sum,
    Matrix.one_mul]

/-! ### Splitting the generator and bounding boundary pairs -/

private lemma activePairs_subset (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ)) :
    activePairs C Λ Λ ⊆ activePairs C (Λ ∪ interactionNeighborhood C Λ) Λ := by
  intro e he
  simp only [activePairs, Finset.mem_filter, Finset.mem_product] at he ⊢
  exact ⟨⟨Finset.mem_union_left _ he.1.1, Finset.mem_union_left _ he.1.2⟩, he.2⟩

private lemma activePairs_sdiff (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ)) :
    activePairs C (Λ ∪ interactionNeighborhood C Λ) Λ \ activePairs C Λ Λ = crossing C Λ := by
  ext e
  simp only [Finset.mem_sdiff, activePairs, crossing, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨_, hv, hF⟩, hnot⟩
    refine ⟨mem_incidentPairs C hv hF, ?_⟩
    intro ⟨h1, h2⟩
    exact hnot ⟨⟨h1, h2⟩, hv, hF⟩
  · rintro ⟨hinc, hnot⟩
    have hmem : e.2 - e.1 ∈ C.support ∧ (e.1 ∈ Λ ∨ e.2 ∈ Λ) := by
      rw [incidentPairs, Finset.mem_union] at hinc
      rcases hinc with h1 | h2
      · rw [Finset.mem_image] at h1
        rcases h1 with ⟨⟨x, v⟩, hxv, rfl⟩
        rw [Finset.mem_product] at hxv
        exact ⟨by simpa using hxv.2, Or.inl hxv.1⟩
      · rw [Finset.mem_image] at h2
        rcases h2 with ⟨⟨x, v⟩, hxv, rfl⟩
        rw [Finset.mem_product] at hxv
        exact ⟨by simpa using hxv.2, Or.inr hxv.1⟩
    have hnb1 : e.1 ∈ interactionNeighborhood C Λ :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, hinc, rfl⟩)
    have hnb2 : e.2 ∈ interactionNeighborhood C Λ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, hinc, rfl⟩)
    refine ⟨⟨⟨Finset.mem_union_right _ hnb1, Finset.mem_union_right _ hnb2⟩, hmem⟩, ?_⟩
    rintro ⟨⟨h1, h2⟩, _⟩
    exact hnot ⟨h1, h2⟩

private lemma localGenerator_split (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ))
    {A : QuasiLocal d C.S_twice} (hA : A ∈ localAlgebra d C.S_twice (Λ : Set (Fin d → ℤ))) :
    localGenerator C (Λ ∪ interactionNeighborhood C Λ) A =
      localGenerator C Λ A + ∑ e ∈ crossing C Λ, pairTerm C e A := by
  rw [localGenerator_eq_activeSum C (Λ ∪ interactionNeighborhood C Λ) Λ hA,
    localGenerator_eq_activeSum C Λ Λ hA, ← activePairs_sdiff C Λ, add_comm]
  exact (Finset.sum_sdiff (activePairs_subset C Λ)).symm

private lemma im_le_norm (z : ℂ) : z.im ≤ ‖z‖ := by
  have hsq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg z]

private lemma complex_double_sum_sub {N : Type} [Fintype N] (a : ℂ) (q : N → ℂ)
    (f g : N → N → ℂ) :
    ∑ j : N, q j * ∑ i : N, a * (f i j - g i j) =
      a * ((∑ j : N, q j * ∑ i : N, f i j) - ∑ j : N, q j * ∑ i : N, g i j) := by
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma real_double_sum_add {N : Type} [Fintype N] (q : N → ℝ) (f g : N → N → ℝ) :
    ∑ j : N, q j * ∑ i : N, (f i j + g i j) =
      (∑ j : N, q j * ∑ i : N, f i j) + ∑ j : N, q j * ∑ i : N, g i j := by
  have h1 : ∀ j : N, q j * ∑ i : N, (f i j + g i j) =
      q j * (∑ i : N, f i j) + q j * (∑ i : N, g i j) := fun j => by
    rw [Finset.sum_add_distrib, mul_add]
  simp_rw [h1]
  exact Finset.sum_add_distrib

private lemma real_triple_sum_swap {N E : Type} [Fintype N] (s : Finset E)
    (q : N → ℝ) (f : N → N → E → ℝ) :
    ∑ j : N, q j * ∑ i : N, ∑ e ∈ s, f i j e =
      ∑ e ∈ s, ∑ j : N, q j * ∑ i : N, f i j e := by
  have h1 : ∀ j : N, q j * ∑ i : N, ∑ e ∈ s, f i j e = ∑ e ∈ s, q j * ∑ i : N, f i j e := by
    intro j
    rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [h1]
  exact Finset.sum_comm

private def sandwichMixFunctional {N : Type} [Fintype N] {ℓ : ℕ}
    (ω : State d ℓ) (q : N → ℝ) (B : N → N → QuasiLocal d ℓ) :
    QuasiLocal d ℓ →L[ℂ] ℂ :=
  ∑ j : N, (q j : ℂ) • ∑ i : N, sandwichFunctional ω.functional (B i j)

private lemma sandwichMixFunctional_apply {N : Type} [Fintype N] {ℓ : ℕ}
    (ω : State d ℓ) (q : N → ℝ) (B : N → N → QuasiLocal d ℓ) (Y : QuasiLocal d ℓ) :
    sandwichMixFunctional ω q B Y =
      ∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * Y * B i j) := by
  simp [sandwichMixFunctional]

private def sandwichMixState {N : Type} [Fintype N] {ℓ : ℕ}
    (ω : State d ℓ) (q : N → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (B : N → N → QuasiLocal d ℓ) (hB_sum : ∀ j, ∑ i, star (B i j) * B i j = 1) :
    State d ℓ where
  functional := sandwichMixFunctional ω q B
  normalized := by
    rw [sandwichMixFunctional_apply]
    have hinner : ∀ j : N, ∑ i : N, ω.functional (star (B i j) * 1 * B i j) = 1 := by
      intro j
      simp_rw [mul_one]
      rw [← clm_map_sum _ ω.functional, hB_sum j, ω.normalized]
    simp_rw [hinner]
    simp only [mul_one]
    exact_mod_cast hq_sum
  positive := by
    intro Y
    rw [sandwichMixFunctional_apply]
    have hterm : ∀ i j, star (B i j) * (star Y * Y) * B i j = star (Y * B i j) * (Y * B i j) := by
      intro i j
      rw [star_mul]
      simp only [mul_assoc]
    simp_rw [hterm]
    simp only [Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    constructor
    · refine Finset.sum_eq_zero fun j _ => ?_
      have : ∑ i : N, (ω.functional (star (Y * B i j) * (Y * B i j))).im = 0 :=
        Finset.sum_eq_zero fun i _ => (ω.positive (Y * B i j)).1
      rw [this, mul_zero]
    · refine Finset.sum_nonneg fun j _ => mul_nonneg (hq_nonneg j) ?_
      exact Finset.sum_nonneg fun i _ => (ω.positive (Y * B i j)).2

private lemma sandwichMix_norm_le {N : Type} [Fintype N] {ℓ : ℕ}
    (ω : State d ℓ) (q : N → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (B : N → N → QuasiLocal d ℓ) (hB_sum : ∀ j, ∑ i, star (B i j) * B i j = 1)
    (X : QuasiLocal d ℓ) :
    ‖∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * X * B i j)‖ ≤ 4 * ‖X‖ := by
  let ψ : State d ℓ := sandwichMixState ω q hq_nonneg hq_sum B hB_sum
  have h1 : ∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * X * B i j) =
      ψ.functional X := (sandwichMixFunctional_apply ω q B X).symm
  rw [h1]
  exact (ψ.functional.le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (state_norm_bound ψ) (norm_nonneg X))

private lemma clm_smul_sub {ℓ : ℕ} (f : QuasiLocal d ℓ →L[ℂ] ℂ) (a : ℂ)
    (u v : QuasiLocal d ℓ) :
    f (a • (u - v)) = a * (f u - f v) := by
  rw [f.map_smul, f.map_sub, smul_eq_mul]

private lemma sum_functional_mul_right {N : Type} [Fintype N] {ℓ : ℕ}
    (ω : State d ℓ) (q : N → ℝ) (hq_sum : ∑ j, q j = 1)
    (B : N → N → QuasiLocal d ℓ) (hB_sum : ∀ j, ∑ i, star (B i j) * B i j = 1)
    (X : QuasiLocal d ℓ) :
    ∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * B i j * X) =
      ω.functional X := by
  have hinner : ∀ j : N,
      ∑ i : N, ω.functional (star (B i j) * B i j * X) = ω.functional X := by
    intro j
    rw [← clm_map_sum _ ω.functional, ← Finset.sum_mul, hB_sum j, one_mul]
  have houter :
      ∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * B i j * X) =
        ∑ j : N, (q j : ℂ) * ω.functional X :=
    Finset.sum_congr rfl fun j _ => congrArg ((q j : ℂ) * ·) (hinner j)
  rw [houter, ← Finset.sum_mul]
  have hqC : (∑ j : N, (q j : ℂ)) = 1 := by exact_mod_cast hq_sum
  rw [hqC, one_mul]

private lemma complex_commutator_im_bound {N : Type} [Fintype N]
    (q : N → ℝ) (c : ℝ) (hc_nonneg : 0 ≤ c) (S1 S2 : ℂ) (R : ℝ)
    (hS1 : ‖S1‖ ≤ R) (hS2 : ‖S2‖ ≤ R) (z : N → N → ℂ)
    (hz : ∑ j : N, (q j : ℂ) * ∑ i : N, z i j = ((c : ℂ) * (-Complex.I)) * (S1 - S2)) :
    ∑ j : N, q j * ∑ i : N, (z i j).im ≤ 2 * c * R := by
  have him : ∑ j : N, q j * ∑ i : N, (z i j).im =
      (((c : ℂ) * (-Complex.I)) * (S1 - S2)).im := by
    rw [← hz]
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  rw [him]
  calc (((c : ℂ) * (-Complex.I)) * (S1 - S2)).im
      ≤ ‖((c : ℂ) * (-Complex.I)) * (S1 - S2)‖ := im_le_norm _
    _ = c * ‖S1 - S2‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg,
          norm_neg, Complex.norm_I, mul_one]
    _ ≤ c * (‖S1‖ + ‖S2‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc_nonneg
    _ ≤ c * (R + R) := mul_le_mul_of_nonneg_left (add_le_add hS1 hS2) hc_nonneg
    _ = 2 * c * R := by ring

private lemma commutator_mix_bound {N : Type} [Fintype N] {ℓ : ℕ}
    (ω : State d ℓ) (q : N → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (B : N → N → QuasiLocal d ℓ) (hB_sum : ∀ j, ∑ i, star (B i j) * B i j = 1)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (X : QuasiLocal d ℓ) :
    ∑ j : N, q j * ∑ i : N,
        (ω.functional (((c : ℂ) * (-Complex.I)) •
          (star (B i j) * X * B i j - star (B i j) * B i j * X))).im ≤
      8 * c * ‖X‖ := by
  have hsum :
      ∑ j : N, (q j : ℂ) * ∑ i : N,
          ω.functional (((c : ℂ) * (-Complex.I)) •
            (star (B i j) * X * B i j - star (B i j) * B i j * X)) =
        ((c : ℂ) * (-Complex.I)) *
          ((∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * X * B i j)) -
            ω.functional X) := by
    have hcongr :
        ∑ j : N, (q j : ℂ) * ∑ i : N,
            ω.functional (((c : ℂ) * (-Complex.I)) •
              (star (B i j) * X * B i j - star (B i j) * B i j * X)) =
          ∑ j : N, (q j : ℂ) * ∑ i : N, ((c : ℂ) * (-Complex.I)) *
            (ω.functional (star (B i j) * X * B i j) - ω.functional (star (B i j) * B i j * X)) :=
      Finset.sum_congr rfl fun j _ => congrArg ((q j : ℂ) * ·)
        (Finset.sum_congr rfl fun i _ => clm_smul_sub ω.functional _ _ _)
    rw [hcongr, complex_double_sum_sub ((c : ℂ) * (-Complex.I)) (fun j => (q j : ℂ))
      (fun i j => ω.functional (star (B i j) * X * B i j))
      (fun i j => ω.functional (star (B i j) * B i j * X)),
      sum_functional_mul_right ω q hq_sum B hB_sum X]
  have hS1_le : ‖∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * X * B i j)‖ ≤
      4 * ‖X‖ :=
    sandwichMix_norm_le ω q hq_nonneg hq_sum B hB_sum X
  have hω_le : ‖ω.functional X‖ ≤ 4 * ‖X‖ :=
    (ω.functional.le_opNorm X).trans
      (mul_le_mul_of_nonneg_right (state_norm_bound ω) (norm_nonneg X))
  have hres := complex_commutator_im_bound q c hc_nonneg
    (∑ j : N, (q j : ℂ) * ∑ i : N, ω.functional (star (B i j) * X * B i j))
    (ω.functional X) (4 * ‖X‖) hS1_le hω_le
    (fun i j => ω.functional (((c : ℂ) * (-Complex.I)) •
      (star (B i j) * X * B i j - star (B i j) * B i j * X))) hsum
  refine hres.trans (le_of_eq ?_)
  ring

private lemma pairTerm_mul_left (C : FiniteRangeCoupling d) (e : Site d × Site d)
    (A : QuasiLocal d C.S_twice) :
    star A * pairTerm C e A =
      (((C.J (e.2 - e.1) / 2 : ℝ) : ℂ) * (-Complex.I)) •
        (star A * bond d C.S_twice e.1 e.2 * A - star A * A * bond d C.S_twice e.1 e.2) := by
  simp only [pairTerm, commutatorTerm]
  rw [smul_smul, Algebra.mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc]

private lemma boundary_pair_bound {N : Type} [Fintype N] (C : FiniteRangeCoupling d)
    (ω : State d C.S_twice) (q : N → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (B : N → N → QuasiLocal d C.S_twice) (hB_sum : ∀ j, ∑ i, star (B i j) * B i j = 1)
    (e : Site d × Site d) :
    ∑ j : N, q j * ∑ i : N, (ω.functional (star (B i j) * pairTerm C e (B i j))).im ≤
      8 * (C.wSite * bondBound d C.S_twice) := by
  have hc_nonneg : 0 ≤ C.J (e.2 - e.1) / 2 := by linarith [C.hJ_nonneg (e.2 - e.1)]
  have h1 := commutator_mix_bound ω q hq_nonneg hq_sum B hB_sum
    (C.J (e.2 - e.1) / 2) hc_nonneg (bond d C.S_twice e.1 e.2)
  have heq :
      (∑ j : N, q j * ∑ i : N, (ω.functional (star (B i j) * pairTerm C e (B i j))).im) =
        ∑ j : N, q j * ∑ i : N,
          (ω.functional ((((C.J (e.2 - e.1) / 2 : ℝ) : ℂ) * (-Complex.I)) •
            (star (B i j) * bond d C.S_twice e.1 e.2 * B i j -
              star (B i j) * B i j * bond d C.S_twice e.1 e.2))).im :=
    Finset.sum_congr rfl fun j _ => congrArg (q j * ·)
      (Finset.sum_congr rfl fun i _ => congrArg (fun z => (ω.functional z).im)
        (pairTerm_mul_left C e (B i j)))
  rw [heq]
  have hbond : ‖bond d C.S_twice e.1 e.2‖ ≤ bondBound d C.S_twice :=
    norm_bond_le d C.S_twice e.1 e.2
  have hbb_nonneg : 0 ≤ bondBound d C.S_twice := le_trans (norm_nonneg _) hbond
  calc _ ≤ 8 * (C.J (e.2 - e.1) / 2) * ‖bond d C.S_twice e.1 e.2‖ := h1
    _ ≤ 8 * (C.wSite / 2) * bondBound d C.S_twice :=
        mul_le_mul (by linarith [coupling_le_wSite C (e.2 - e.1)]) hbond
          (norm_nonneg _) (by linarith [wSite_nonneg C])
    _ = 4 * (C.wSite * bondBound d C.S_twice) := by ring
    _ ≤ 8 * (C.wSite * bondBound d C.S_twice) := by
        have : 0 ≤ C.wSite * bondBound d C.S_twice := mul_nonneg (wSite_nonneg C) hbb_nonneg
        linarith

/-! ### Auxiliary lemmas for `kms_volume` -/

private lemma gibbs_log_ineq {N : Type} [Fintype N] [Nonempty N]
    (β : ℝ) (E r : N → ℝ) (hr_pos : ∀ j, 0 < r j) (hr_sum : ∑ j, r j = 1) :
    let Z := ∑ j, Real.exp (-β * E j)
    let q := fun j => Real.exp (-β * E j) / Z
    β * (∑ j, q j * E j) + Real.log Z ≤ -∑ j, q j * Real.log (r j) := by
  intro Z q
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hq_pos : ∀ j, 0 < q j := fun j => div_pos (Real.exp_pos _) hZ_pos
  have hq_sum : ∑ j, q j = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have hgibbs : -∑ j, q j * Real.log (q j) ≤ -∑ j, q j * Real.log (r j) := by
    have h1 : ∀ j, q j * Real.log (r j) - q j * Real.log (q j) ≤ r j - q j := by
      intro j
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hr_pos j) (hq_pos j))
      rw [Real.log_div (ne_of_gt (hr_pos j)) (ne_of_gt (hq_pos j))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hq_pos j))
      have hqne : q j ≠ 0 := ne_of_gt (hq_pos j)
      calc q j * Real.log (r j) - q j * Real.log (q j)
          = q j * (Real.log (r j) - Real.log (q j)) := by ring
        _ ≤ q j * (r j / q j - 1) := hmul
        _ = r j - q j := by rw [mul_sub, mul_div_cancel₀ _ hqne, mul_one]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hr_sum, hq_sum, sub_self] at hsum
    linarith
  have hq_ent : -∑ j, q j * Real.log (q j) = β * (∑ j, q j * E j) + Real.log Z := by
    have hterm : ∀ j, q j * Real.log (q j) = -(β * (q j * E j)) - q j * Real.log Z := by
      intro j
      simp only [q]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hq_sum, one_mul]
    ring
  linarith

private lemma kms_energy_entropy_sum {N : Type} [Fintype N]
    (β : ℝ) (p q r : N → ℝ) (g : N → N → ℝ)
    (hp_sum : ∑ i, p i = 1) (hq_pos : ∀ j, 0 < q j) (hq_sum : ∑ j, q j = 1)
    (hr_pos : ∀ j, 0 < r j)
    (h_ee : ∀ i j, p i * Real.log (p i / r j) ≤ β * g i j) :
    (∑ i, p i * Real.log (p i)) - ∑ j, q j * Real.log (r j) ≤
      β * ∑ j, q j * ∑ i, g i j := by
  have hrow : ∀ j, (∑ i, p i * Real.log (p i)) - Real.log (r j) ≤ β * ∑ i, g i j := by
    intro j
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_ee i j
    have hlog : ∀ i, p i * Real.log (p i / r j) = p i * Real.log (p i) - p i * Real.log (r j) := by
      intro i
      by_cases hpi : p i = 0
      · simp [hpi]
      · rw [Real.log_div hpi (ne_of_gt (hr_pos j)), mul_sub]
    simp_rw [hlog] at hsum
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, ← Finset.mul_sum] at hsum
    exact hsum
  have hqrow : ∀ j,
      q j * (∑ i, p i * Real.log (p i)) - q j * Real.log (r j) ≤
        β * (q j * ∑ i, g i j) := by
    intro j
    have hmul := mul_le_mul_of_nonneg_left (hrow j) (le_of_lt (hq_pos j))
    linarith
  have htot := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hqrow j
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, ← Finset.mul_sum] at htot
  exact htot

private lemma mat_mul_sub_assoc {n : Type} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    A * (B * C - C * B) = A * B * C - A * C * B := by
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

private lemma star_loc_mul_commutator {ℓ : ℕ} (Λ : Finset (Fin d → ℤ)) (H A : Observable Λ ℓ) :
    star (loc Λ A) * (loc Λ H * loc Λ A - loc Λ A * loc Λ H) =
      loc Λ (Aᴴ * H * A - Aᴴ * A * H) := by
  calc star (loc Λ A) * (loc Λ H * loc Λ A - loc Λ A * loc Λ H)
      = loc Λ Aᴴ * (loc Λ (H * A) - loc Λ (A * H)) :=
        congrArg₂ (· * ·) (loc_star Λ A).symm
          (congrArg₂ (· - ·) (loc_mul Λ H A).symm (loc_mul Λ A H).symm)
    _ = loc Λ Aᴴ * loc Λ (H * A - A * H) :=
        congrArg (loc Λ Aᴴ * ·) (loc_sub Λ (H * A) (A * H)).symm
    _ = loc Λ (Aᴴ * (H * A - A * H)) := (loc_mul Λ Aᴴ (H * A - A * H)).symm
    _ = loc Λ (Aᴴ * H * A - Aᴴ * A * H) :=
        congrArg (loc Λ) (mat_mul_sub_assoc Aᴴ H A)

private lemma kms_volume_interior_term (C : FiniteRangeCoupling d) (Λ : Finset (Fin d → ℤ))
    (A : Observable Λ C.S_twice) :
    star (loc Λ A) * localGenerator C Λ (loc Λ A) =
      Complex.I • loc Λ (Aᴴ * cubeHamiltonian C Λ * A - Aᴴ * A * cubeHamiltonian C Λ) := by
  rw [localGenerator, OAI.SpinEvolution.generator_apply, Algebra.mul_smul_comm]
  refine congrArg (Complex.I • ·) ?_
  rw [← loc_cubeHamiltonian C Λ]
  exact star_loc_mul_commutator Λ (cubeHamiltonian C Λ) A

private lemma im_functional_I_smul_sub {ℓ : ℕ} (ω : State d ℓ) (e : ℝ) (Y : QuasiLocal d ℓ) :
    (ω.functional (Complex.I • ((e : ℂ) • (1 : QuasiLocal d ℓ) - Y))).im =
      e - (ω.functional Y).re := by
  rw [ω.functional.map_smul, ω.functional.map_sub, ω.functional.map_smul, ω.normalized,
    smul_eq_mul, smul_eq_mul, mul_one]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.sub_re, Complex.ofReal_re]

private lemma im_functional_mul_add_sum {ℓ : ℕ} {ι : Type*} (ω : State d ℓ)
    (X Y : QuasiLocal d ℓ) (s : Finset ι) (g : ι → QuasiLocal d ℓ) :
    (ω.functional (X * (Y + ∑ e ∈ s, g e))).im =
      (ω.functional (X * Y)).im + ∑ e ∈ s, (ω.functional (X * g e)).im := by
  rw [mul_add, Finset.mul_sum, ω.functional.map_add, clm_map_sum s ω.functional,
    Complex.add_im, Complex.im_sum]

private def rankOneLoc {ℓ : ℕ} (Λ : Finset (Fin d → ℤ))
    (U V : Observable Λ ℓ) (i j : Λ → Fin (ℓ + 1)) : QuasiLocal d ℓ :=
  loc Λ (rankOneMat U V i j)

private def projProb {ℓ : ℕ} (ω : State d ℓ) (Λ : Finset (Fin d → ℤ))
    (V : Observable Λ ℓ) (j : Λ → Fin (ℓ + 1)) : ℝ :=
  (ω.functional (loc Λ (V * Matrix.single j j (1 : ℂ) * Vᴴ))).re

private lemma rankOne_loc_star_mul {ℓ : ℕ} (Λ : Finset (Fin d → ℤ))
    {U V : Observable Λ ℓ} (hVhV : Vᴴ * V = 1) (i j : Λ → Fin (ℓ + 1)) :
    star (rankOneLoc Λ U V i j) * rankOneLoc Λ U V i j =
      loc Λ (U * Matrix.single i i (1 : ℂ) * Uᴴ) := by
  change star (loc Λ (rankOneMat U V i j)) * loc Λ (rankOneMat U V i j) = _
  calc star (loc Λ (rankOneMat U V i j)) * loc Λ (rankOneMat U V i j)
      = loc Λ (rankOneMat U V i j)ᴴ * loc Λ (rankOneMat U V i j) :=
        congrArg (· * _) (loc_star Λ (rankOneMat U V i j)).symm
    _ = loc Λ ((rankOneMat U V i j)ᴴ * rankOneMat U V i j) :=
        (loc_mul Λ _ _).symm
    _ = loc Λ (U * Matrix.single i i (1 : ℂ) * Uᴴ) :=
        congrArg (loc Λ) (rankOne_conjTranspose_mul hVhV i j)

private lemma rankOne_loc_mul_star {ℓ : ℕ} (Λ : Finset (Fin d → ℤ))
    {U V : Observable Λ ℓ} (hUhU : Uᴴ * U = 1) (i j : Λ → Fin (ℓ + 1)) :
    rankOneLoc Λ U V i j * star (rankOneLoc Λ U V i j) =
      loc Λ (V * Matrix.single j j (1 : ℂ) * Vᴴ) := by
  change loc Λ (rankOneMat U V i j) * star (loc Λ (rankOneMat U V i j)) = _
  calc loc Λ (rankOneMat U V i j) * star (loc Λ (rankOneMat U V i j))
      = loc Λ (rankOneMat U V i j) * loc Λ (rankOneMat U V i j)ᴴ :=
        congrArg (_ * ·) (loc_star Λ (rankOneMat U V i j)).symm
    _ = loc Λ (rankOneMat U V i j * (rankOneMat U V i j)ᴴ) :=
        (loc_mul Λ _ _).symm
    _ = loc Λ (V * Matrix.single j j (1 : ℂ) * Vᴴ) :=
        congrArg (loc Λ) (rankOne_mul_conjTranspose hUhU i j)

private lemma rankOne_loc_sum {ℓ : ℕ} (Λ : Finset (Fin d → ℤ))
    {U V : Observable Λ ℓ} (hUUh : U * Uᴴ = 1) (hVhV : Vᴴ * V = 1)
    (j : Λ → Fin (ℓ + 1)) :
    ∑ i, star (rankOneLoc Λ U V i j) * rankOneLoc Λ U V i j = 1 := by
  have h1 : ∑ i, star (rankOneLoc Λ U V i j) * rankOneLoc Λ U V i j =
      ∑ i, loc Λ (U * Matrix.single i i (1 : ℂ) * Uᴴ) :=
    Finset.sum_congr rfl fun i _ => rankOne_loc_star_mul Λ hVhV i j
  rw [h1, ← loc_sum, sum_unitary_proj hUUh, loc_one]

private lemma functional_rankOne_star_mul {ℓ : ℕ} (ω : State d ℓ) (Λ : Finset (Fin d → ℤ))
    {U V : Observable Λ ℓ} (hUhU : Uᴴ * U = 1) (hVhV : Vᴴ * V = 1)
    (p : (Λ → Fin (ℓ + 1)) → ℝ)
    (hρ_spec : density ω Λ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ)
    (i j : Λ → Fin (ℓ + 1)) :
    ω.functional (star (rankOneLoc Λ U V i j) * rankOneLoc Λ U V i j) = (p i : ℂ) := by
  rw [rankOne_loc_star_mul Λ hVhV i j, ← density_trace ω Λ, hρ_spec]
  exact trace_spec_proj hUhU (fun k => (p k : ℂ)) i

private lemma density_eigenvalues_prob {ℓ : ℕ} (ω : State d ℓ) (Λ : Finset (Fin d → ℤ))
    {U : Observable Λ ℓ} (hUhU : Uᴴ * U = 1)
    (p : (Λ → Fin (ℓ + 1)) → ℝ)
    (hρ_spec : density ω Λ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) :
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  constructor
  · intro i
    have hpos := (ω.positive (rankOneLoc Λ U U i i)).2
    rw [functional_rankOne_star_mul ω Λ hUhU hUhU p hρ_spec i i, Complex.ofReal_re] at hpos
    exact hpos
  · have htr : (∑ i, (p i : ℂ)) = 1 := by
      have h1 : (density ω Λ).trace = ∑ i, (p i : ℂ) := by
        rw [hρ_spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul,
          Matrix.trace_diagonal]
      rw [← h1, (density_isDensity ω Λ).one]
    have hre := congr_arg Complex.re htr
    simpa [Complex.re_sum] using hre

private lemma proj_probs_nonneg_sum {ℓ : ℕ} (ω : State d ℓ) (Λ : Finset (Fin d → ℤ))
    {V : Observable Λ ℓ} (hVVh : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1) :
    (∀ j, 0 ≤ projProb ω Λ V j) ∧ ∑ j, projProb ω Λ V j = 1 := by
  constructor
  · intro j
    have hpos := (ω.positive (rankOneLoc Λ V V j j)).2
    rw [rankOne_loc_star_mul Λ hVhV j j] at hpos
    exact hpos
  · have h1 : ∑ j, ω.functional (loc Λ (V * Matrix.single j j (1 : ℂ) * Vᴴ)) = 1 := by
      rw [← clm_map_sum _ ω.functional, ← loc_sum, sum_unitary_proj hVVh, loc_one, ω.normalized]
    have hre := congr_arg Complex.re h1
    simpa [projProb, Complex.re_sum] using hre

private lemma kms_volume_interior (C : FiniteRangeCoupling d) (ω : State d C.S_twice)
    (Λ : Finset (Fin d → ℤ))
    {U V : Observable Λ C.S_twice} (hUUh : U * Uᴴ = 1) (hVhV : Vᴴ * V = 1)
    (E : (Λ → Fin (C.S_twice + 1)) → ℝ)
    (hH_spec : cubeHamiltonian C Λ = V * Matrix.diagonal (fun j => (E j : ℂ)) * Vᴴ)
    (q : (Λ → Fin (C.S_twice + 1)) → ℝ) (hq_sum : ∑ j, q j = 1) :
    ∑ j, q j * ∑ i,
        (ω.functional (star (rankOneLoc Λ U V i j) *
          localGenerator C Λ (rankOneLoc Λ U V i j))).im =
      (∑ j, q j * E j) - (ω.functional (localHamiltonian C Λ)).re := by
  have hj : ∀ j,
      ∑ i, (ω.functional (star (rankOneLoc Λ U V i j) *
          localGenerator C Λ (rankOneLoc Λ U V i j))).im =
        E j - (ω.functional (localHamiltonian C Λ)).re := by
    intro j
    have hmat := rankOne_interior_mat_sum hUUh hVhV E hH_spec j
    have hsum_op : ∑ i, star (rankOneLoc Λ U V i j) *
          localGenerator C Λ (rankOneLoc Λ U V i j) =
        Complex.I • ((E j : ℂ) • (1 : QuasiLocal d C.S_twice) - localHamiltonian C Λ) := by
      have h1 : ∑ i, star (rankOneLoc Λ U V i j) *
            localGenerator C Λ (rankOneLoc Λ U V i j) =
          ∑ i, Complex.I • loc Λ ((rankOneMat U V i j)ᴴ * cubeHamiltonian C Λ *
              rankOneMat U V i j -
            (rankOneMat U V i j)ᴴ * rankOneMat U V i j * cubeHamiltonian C Λ) :=
        Finset.sum_congr rfl fun i _ => kms_volume_interior_term C Λ (rankOneMat U V i j)
      rw [h1, ← Finset.smul_sum, ← loc_sum, hmat]
      refine congrArg (Complex.I • ·) ?_
      rw [loc_sub]
      exact congrArg₂ (· - ·) (by rw [loc_smul, loc_one]) (loc_cubeHamiltonian C Λ)
    rw [← Complex.im_sum, ← clm_map_sum _ ω.functional, hsum_op]
    exact im_functional_I_smul_sub ω (E j) (localHamiltonian C Λ)
  simp_rw [hj, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]

private lemma kms_volume_rhs_bound {N : Type} [Fintype N] (C : FiniteRangeCoupling d)
    (ω : State d C.S_twice) (Λ : Finset (Fin d → ℤ))
    (q E : N → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (B : N → N → QuasiLocal d C.S_twice)
    (hB_mem : ∀ i j, B i j ∈ localAlgebra d C.S_twice (Λ : Set (Fin d → ℤ)))
    (hB_sum : ∀ j, ∑ i, star (B i j) * B i j = 1)
    (hinterior : ∑ j, q j * ∑ i, (ω.functional (star (B i j) * localGenerator C Λ (B i j))).im =
      (∑ j, q j * E j) - (ω.functional (localHamiltonian C Λ)).re) :
    ∑ j, q j * ∑ i,
        (ω.functional (star (B i j) * localGenerator C (Λ ∪ interactionNeighborhood C Λ) (B i j))).im ≤
      (∑ j, q j * E j) - (ω.functional (localHamiltonian C Λ)).re +
        ((crossing C Λ).card : ℝ) * (8 * (C.wSite * bondBound d C.S_twice)) := by
  have hsplit : ∀ i j,
      (ω.functional (star (B i j) * localGenerator C (Λ ∪ interactionNeighborhood C Λ) (B i j))).im =
        (ω.functional (star (B i j) * localGenerator C Λ (B i j))).im +
          ∑ e ∈ crossing C Λ, (ω.functional (star (B i j) * pairTerm C e (B i j))).im := by
    intro i j
    rw [localGenerator_split C Λ (hB_mem i j)]
    exact im_functional_mul_add_sum ω (star (B i j)) (localGenerator C Λ (B i j))
      (crossing C Λ) (fun e => pairTerm C e (B i j))
  have hsum_eq :
      (∑ j, q j * ∑ i,
          (ω.functional (star (B i j) * localGenerator C (Λ ∪ interactionNeighborhood C Λ) (B i j))).im) =
        (∑ j, q j * ∑ i, (ω.functional (star (B i j) * localGenerator C Λ (B i j))).im) +
          ∑ j, q j * ∑ i, ∑ e ∈ crossing C Λ, (ω.functional (star (B i j) * pairTerm C e (B i j))).im := by
    calc (∑ j, q j * ∑ i,
            (ω.functional (star (B i j) * localGenerator C (Λ ∪ interactionNeighborhood C Λ) (B i j))).im)
        = ∑ j, q j * ∑ i,
            ((ω.functional (star (B i j) * localGenerator C Λ (B i j))).im +
              ∑ e ∈ crossing C Λ, (ω.functional (star (B i j) * pairTerm C e (B i j))).im) :=
          Finset.sum_congr rfl fun j _ => congrArg (q j * ·)
            (Finset.sum_congr rfl fun i _ => hsplit i j)
      _ = _ := real_double_sum_add q
            (fun i j => (ω.functional (star (B i j) * localGenerator C Λ (B i j))).im)
            (fun i j => ∑ e ∈ crossing C Λ, (ω.functional (star (B i j) * pairTerm C e (B i j))).im)
  rw [hsum_eq, hinterior]
  refine add_le_add le_rfl ?_
  rw [real_triple_sum_swap (crossing C Λ) q
    (fun i j e => (ω.functional (star (B i j) * pairTerm C e (B i j))).im)]
  calc ∑ e ∈ crossing C Λ, ∑ j, q j * ∑ i,
          (ω.functional (star (B i j) * pairTerm C e (B i j))).im
      ≤ ∑ _e ∈ crossing C Λ, (8 * (C.wSite * bondBound d C.S_twice)) :=
        Finset.sum_le_sum fun e _ =>
          boundary_pair_bound C ω q hq_nonneg hq_sum B hB_sum e
    _ = ((crossing C Λ).card : ℝ) * (8 * (C.wSite * bondBound d C.S_twice)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma kms_volume_rhs_rankOne (C : FiniteRangeCoupling d) (ω : State d C.S_twice)
    (Λ : Finset (Fin d → ℤ))
    {U V : Observable Λ C.S_twice} (hUUh : U * Uᴴ = 1) (hVhV : Vᴴ * V = 1)
    (E : (Λ → Fin (C.S_twice + 1)) → ℝ)
    (hH_spec : cubeHamiltonian C Λ = V * Matrix.diagonal (fun j => (E j : ℂ)) * Vᴴ)
    (q : (Λ → Fin (C.S_twice + 1)) → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∑ j, q j * ∑ i,
        (ω.functional (star (rankOneLoc Λ U V i j) *
          localGenerator C (Λ ∪ interactionNeighborhood C Λ) (rankOneLoc Λ U V i j))).im ≤
      (∑ j, q j * E j) - (ω.functional (localHamiltonian C Λ)).re +
        ((crossing C Λ).card : ℝ) * (8 * (C.wSite * bondBound d C.S_twice)) :=
  kms_volume_rhs_bound C ω Λ q E hq_nonneg hq_sum (rankOneLoc Λ U V)
    (fun i j => loc_mem_localAlgebra Λ (rankOneMat U V i j))
    (fun j => rankOne_loc_sum Λ hUUh hVhV j)
    (kms_volume_interior C ω Λ hUUh hVhV E hH_spec q hq_sum)

private lemma energy_entropy_subst {a b a' b' rhs : ℝ}
    (hee : (b = 0 → a = 0) ∧ a * Real.log (a / b) ≤ rhs)
    (ha : a = a') (hb : b = b') :
    (b' = 0 → a' = 0) ∧ a' * Real.log (a' / b') ≤ rhs := by
  subst ha; subst hb; exact hee

private lemma kms_ee_rankOne {ω : State d C.S_twice} (h : IsKMS C β ω)
    (Λ : Finset (Fin d → ℤ)) {U V : Observable Λ C.S_twice}
    (hUhU : Uᴴ * U = 1) (hVVh : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1)
    (p : (Λ → Fin (C.S_twice + 1)) → ℝ)
    (hρ_spec : density ω Λ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ)
    (hp_sum : ∑ i, p i = 1) :
    (∀ j, 0 < projProb ω Λ V j) ∧
      ∀ i j, p i * Real.log (p i / projProb ω Λ V j) ≤
        β * (ω.functional (star (rankOneLoc Λ U V i j) *
          localGenerator C (Λ ∪ interactionNeighborhood C Λ) (rankOneLoc Λ U V i j))).im := by
  have hΛ' : interactionNeighborhood C Λ ⊆ Λ ∪ interactionNeighborhood C Λ :=
    Finset.subset_union_right
  have h_ee : ∀ i j,
      (projProb ω Λ V j = 0 → p i = 0) ∧
        p i * Real.log (p i / projProb ω Λ V j) ≤
          β * (ω.functional (star (rankOneLoc Λ U V i j) *
            localGenerator C (Λ ∪ interactionNeighborhood C Λ) (rankOneLoc Λ U V i j))).im :=
    fun i j =>
      energy_entropy_subst
        (energy_entropy h hΛ' (loc_mem_localAlgebra Λ (rankOneMat U V i j)))
        (by
          change (ω.functional (star (rankOneLoc Λ U V i j) * rankOneLoc Λ U V i j)).re = p i
          rw [functional_rankOne_star_mul ω Λ hUhU hVhV p hρ_spec i j, Complex.ofReal_re])
        (by
          change (ω.functional (rankOneLoc Λ U V i j * star (rankOneLoc Λ U V i j))).re =
            projProb ω Λ V j
          rw [rankOne_loc_mul_star Λ hUhU i j]; rfl)
  have hr_nonneg := (proj_probs_nonneg_sum ω Λ hVVh hVhV).1
  refine ⟨fun j => ?_, fun i j => (h_ee i j).2⟩
  refine lt_of_le_of_ne (hr_nonneg j) ?_
  intro hr0
  have hp0 : ∀ i, p i = 0 := fun i => (h_ee i j).1 hr0.symm
  have : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => hp0 i
  linarith [hp_sum]

private lemma combine_kms_ineqs {logZ ent_neg log_r rhs_sum E_avg H_re err ent : ℝ}
    (h1 : ent_neg - log_r ≤ rhs_sum)
    (h2 : E_avg + logZ ≤ -log_r)
    (h3 : rhs_sum ≤ E_avg - H_re + err)
    (h4 : -ent_neg ≤ ent) :
    logZ ≤ ent - H_re + err := by
  linarith

private lemma kms_volume_combine_scaled {N : Type} [Fintype N] [Nonempty N]
    (β : ℝ) (hβ : 0 < β) (p r E : N → ℝ) (g : N → N → ℝ)
    (H_re K card ent logZ : ℝ)
    (hp_sum : ∑ i, p i = 1) (hr_pos : ∀ j, 0 < r j) (hr_sum : ∑ j, r j = 1)
    (h_ee : ∀ i j, p i * Real.log (p i / r j) ≤ β * g i j)
    (h_rhs : ∀ q : N → ℝ, (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
      ∑ j, q j * ∑ i, g i j ≤ (∑ j, q j * E j) - H_re + card * (8 * K))
    (h_ent : -∑ i, p i * Real.log (p i) ≤ ent)
    (h_logZ : logZ = Real.log (∑ j, Real.exp (-β * E j))) :
    logZ ≤ ent - β * H_re + 8 * β * K * card := by
  let Z : ℝ := ∑ j, Real.exp (-β * E j)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  let q : N → ℝ := fun j => Real.exp (-β * E j) / Z
  have hq_pos : ∀ j, 0 < q j := fun j => div_pos (Real.exp_pos _) hZ_pos
  have hq_sum : ∑ j, q j = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have h1 := kms_energy_entropy_sum β p q r g hp_sum hq_pos hq_sum hr_pos h_ee
  have h2 : β * (∑ j, q j * E j) + Real.log Z ≤ -∑ j, q j * Real.log (r j) :=
    gibbs_log_ineq β E r hr_pos hr_sum
  have h3_base := h_rhs q (fun j => le_of_lt (hq_pos j)) hq_sum
  have h3 : β * ∑ j, q j * ∑ i, g i j ≤ β * (∑ j, q j * E j) - β * H_re + 8 * β * K * card := by
    have hmul := mul_le_mul_of_nonneg_left h3_base (le_of_lt hβ)
    refine hmul.trans (le_of_eq ?_)
    ring
  rw [h_logZ]
  exact combine_kms_ineqs h1 h2 h3 h_ent

private lemma kms_volume_core {ω : State d C.S_twice} (h : IsKMS C β ω) (Λ : Finset (Fin d → ℤ))
    (U V : Observable Λ C.S_twice)
    (hUUh : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) (hVVh : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1)
    (p E : (Λ → Fin (C.S_twice + 1)) → ℝ)
    (hρ_spec : density ω Λ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ)
    (hH_spec : cubeHamiltonian C Λ = V * Matrix.diagonal (fun j => (E j : ℂ)) * Vᴴ) :
    logTr ((-(β : ℂ)) • cubeHamiltonian C Λ) ≤
      entropy (density ω Λ) - β * (ω.functional (localHamiltonian C Λ)).re +
        8 * β * (C.wSite * bondBound d C.S_twice) * (crossing C Λ).card := by
  have hp := density_eigenvalues_prob ω Λ hUhU p hρ_spec
  have hr := proj_probs_nonneg_sum ω Λ hVVh hVhV
  have hee := kms_ee_rankOne h Λ hUhU hVVh hVhV p hρ_spec hp.2
  have h_ent : -∑ i, p i * Real.log (p i) ≤ entropy (density ω Λ) := by
    rw [hρ_spec]
    exact spectral_le_entropy_dec hUUh hp.1 hp.2
  exact kms_volume_combine_scaled β h.1 p (projProb ω Λ V) E
    (fun i j =>
      (ω.functional (star (rankOneLoc Λ U V i j) *
        localGenerator C (Λ ∪ interactionNeighborhood C Λ) (rankOneLoc Λ U V i j))).im)
    (ω.functional (localHamiltonian C Λ)).re
    (C.wSite * bondBound d C.S_twice)
    ((crossing C Λ).card : ℝ)
    (entropy (density ω Λ))
    (logTr ((-(β : ℂ)) • cubeHamiltonian C Λ))
    hp.2 hee.1 hr.2 hee.2
    (fun q hq_nonneg hq_sum =>
      kms_volume_rhs_rankOne C ω Λ hUUh hVhV E hH_spec q hq_nonneg hq_sum)
    h_ent (logTr_neg_smul_spec hVVh hVhV E hH_spec β)

/-! ### Finite-volume KMS variational inequality -/

/-- **The variational inequality of a KMS state in a finite volume**, up to the surface. -/
theorem kms_volume {ω : State d C.S_twice} (h : IsKMS C β ω) (Λ : Finset (Fin d → ℤ)) :
    logTr ((-(β : ℂ)) • cubeHamiltonian C Λ) ≤
      entropy (density ω Λ) - β * (ω.functional (localHamiltonian C Λ)).re +
        8 * β * (C.wSite * bondBound d C.S_twice) * (crossing C Λ).card := by
  have hρH : (density ω Λ).IsHermitian := (density_isDensity ω Λ).pos.isHermitian
  have hH : (cubeHamiltonian C Λ).IsHermitian := cubeHamiltonian_isHermitian C Λ
  have hUUh : (hρH.eigenvectorUnitary : Observable Λ C.S_twice) *
      (hρH.eigenvectorUnitary : Observable Λ C.S_twice)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hρH.eigenvectorUnitary.2
  have hUhU : (hρH.eigenvectorUnitary : Observable Λ C.S_twice)ᴴ *
      (hρH.eigenvectorUnitary : Observable Λ C.S_twice) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hρH.eigenvectorUnitary.2
  have hVVh : (hH.eigenvectorUnitary : Observable Λ C.S_twice) *
      (hH.eigenvectorUnitary : Observable Λ C.S_twice)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hVhV : (hH.eigenvectorUnitary : Observable Λ C.S_twice)ᴴ *
      (hH.eigenvectorUnitary : Observable Λ C.S_twice) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  exact kms_volume_core h Λ
    (hρH.eigenvectorUnitary : Observable Λ C.S_twice)
    (hH.eigenvectorUnitary : Observable Λ C.S_twice)
    hUUh hUhU hVVh hVhV hρH.eigenvalues hH.eigenvalues
    (spectral_decomp hρH) (spectral_decomp hH)

/-! ### Crossing-to-volume ratio on cubes and `kms_equilibrium` -/

private def boundaryStrip (d n R : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun j : Fin d =>
    (corner d n).filter fun x => x j < (R : ℤ) ∨ (n : ℤ) - (R : ℤ) < x j

private lemma card_boundaryStrip_le (d n R : ℕ) :
    (boundaryStrip d n R).card ≤ d * (2 * (R + 1) * (n + 1) ^ (d - 1)) := by
  calc (boundaryStrip d n R).card
      ≤ ∑ j : Fin d,
          ((corner d n).filter fun x => x j < (R : ℤ) ∨ (n : ℤ) - (R : ℤ) < x j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d, (2 * (R + 1) * (n + 1) ^ (d - 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        let s : Fin d → Finset ℤ := fun i =>
          if i = j then Finset.Icc (0 : ℤ) (R : ℤ) ∪ Finset.Icc ((n : ℤ) - (R : ℤ)) (n : ℤ)
          else Finset.Icc (0 : ℤ) (n : ℤ)
        have hsub : ((corner d n).filter fun x => x j < (R : ℤ) ∨ (n : ℤ) - (R : ℤ) < x j) ⊆
            Fintype.piFinset s := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Fintype.mem_piFinset]
          intro i
          have hxi : 0 ≤ x i ∧ x i ≤ (n : ℤ) :=
            Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx.1) i)
          by_cases hij : i = j
          · subst hij
            simp only [s, ↓reduceIte, Finset.mem_union, Finset.mem_Icc]
            rcases hx.2 with hlt | hgt
            · left; exact ⟨hxi.1, le_of_lt hlt⟩
            · right; exact ⟨le_of_lt hgt, hxi.2⟩
          · simp only [s, hij, ↓reduceIte, Finset.mem_Icc]
            exact hxi
        calc ((corner d n).filter fun x => x j < (R : ℤ) ∨ (n : ℤ) - (R : ℤ) < x j).card
            ≤ (Fintype.piFinset s).card := Finset.card_le_card hsub
          _ = ∏ i : Fin d, (s i).card := Fintype.card_piFinset s
          _ = (s j).card * ∏ i ∈ Finset.univ.erase j, (s i).card :=
              (Finset.mul_prod_erase Finset.univ (fun i => (s i).card) (Finset.mem_univ j)).symm
          _ ≤ (2 * (R + 1)) * (n + 1) ^ (d - 1) := by
              have hcard_j : (s j).card ≤ 2 * (R + 1) := by
                simp only [s, ↓reduceIte]
                calc (Finset.Icc (0 : ℤ) (R : ℤ) ∪
                        Finset.Icc ((n : ℤ) - (R : ℤ)) (n : ℤ)).card
                    ≤ (Finset.Icc (0 : ℤ) (R : ℤ)).card +
                        (Finset.Icc ((n : ℤ) - (R : ℤ)) (n : ℤ)).card := Finset.card_union_le _ _
                  _ = (R + 1) + (R + 1) := by
                      simp only [Int.card_Icc]; omega
                  _ = 2 * (R + 1) := by omega
              have hprod : ∏ i ∈ Finset.univ.erase j, (s i).card = (n + 1) ^ (d - 1) := by
                have hcongr : ∀ i ∈ Finset.univ.erase j, (s i).card = n + 1 := by
                  intro i hi
                  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                  simp only [s, hij, ↓reduceIte, Int.card_Icc]
                  omega
                rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
                  Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
              rw [hprod]
              exact Nat.mul_le_mul_right _ hcard_j
    _ = d * (2 * (R + 1) * (n + 1) ^ (d - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_crossing_corner_le (C : FiniteRangeCoupling d) (n : ℕ) :
    (crossing C (corner d n)).card ≤
      2 * (d * (2 * (C.range + 1) * (n + 1) ^ (d - 1))) * C.support.card := by
  let B := boundaryStrip d n C.range
  have hv_le : ∀ v ∈ C.support, ∀ j : Fin d, (v j).natAbs ≤ C.range := fun v hv j =>
    le_trans (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun v => Finset.univ.sup fun j => (v j).natAbs) hv)
  have hsub : crossing C (corner d n) ⊆
      (B ×ˢ C.support).image (fun p => (p.1, p.1 + p.2)) ∪
        (B ×ˢ C.support).image (fun p => (p.1 - p.2, p.1)) := by
    intro e he
    rw [crossing, Finset.mem_filter] at he
    rcases he with ⟨hinc, hnot⟩
    rw [incidentPairs, Finset.mem_union] at hinc
    rcases hinc with h1 | h2
    · rw [Finset.mem_image] at h1
      rcases h1 with ⟨⟨x, v⟩, hxv, rfl⟩
      rw [Finset.mem_product] at hxv
      have hxout : x + v ∉ corner d n := fun hxv' => hnot ⟨hxv.1, hxv'⟩
      have hxB : x ∈ B := by
        rw [corner, Fintype.mem_piFinset] at hxout
        push_neg at hxout
        rcases hxout with ⟨j, hj⟩
        rw [Finset.mem_Icc] at hj
        have hxj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxv.1 j)
        have hvr := hv_le v hxv.2 j
        dsimp only [B, boundaryStrip]
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hxv.1, ?_⟩⟩
        change ¬ (0 ≤ x j + v j ∧ x j + v j ≤ (n : ℤ)) at hj
        omega
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨x, v⟩, Finset.mem_product.mpr ⟨hxB, hxv.2⟩, rfl⟩)
    · rw [Finset.mem_image] at h2
      rcases h2 with ⟨⟨x, v⟩, hxv, rfl⟩
      rw [Finset.mem_product] at hxv
      have hxout : x - v ∉ corner d n := fun hxv' => hnot ⟨hxv', hxv.1⟩
      have hxB : x ∈ B := by
        rw [corner, Fintype.mem_piFinset] at hxout
        push_neg at hxout
        rcases hxout with ⟨j, hj⟩
        rw [Finset.mem_Icc] at hj
        have hxj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxv.1 j)
        have hvr := hv_le v hxv.2 j
        dsimp only [B, boundaryStrip]
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hxv.1, ?_⟩⟩
        change ¬ (0 ≤ x j - v j ∧ x j - v j ≤ (n : ℤ)) at hj
        omega
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨x, v⟩, Finset.mem_product.mpr ⟨hxB, hxv.2⟩, rfl⟩)
  calc (crossing C (corner d n)).card
      ≤ ((B ×ˢ C.support).image (fun p => (p.1, p.1 + p.2)) ∪
          (B ×ˢ C.support).image (fun p => (p.1 - p.2, p.1))).card := Finset.card_le_card hsub
    _ ≤ ((B ×ˢ C.support).image (fun p => (p.1, p.1 + p.2))).card +
          ((B ×ˢ C.support).image (fun p => (p.1 - p.2, p.1))).card := Finset.card_union_le _ _
    _ ≤ (B ×ˢ C.support).card + (B ×ˢ C.support).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * B.card * C.support.card := by
        rw [Finset.card_product]; ring
    _ ≤ 2 * (d * (2 * (C.range + 1) * (n + 1) ^ (d - 1))) * C.support.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (card_boundaryStrip_le d n C.range))

private lemma crossing_card_div_tendsto (C : FiniteRangeCoupling d) :
    Tendsto (fun n : ℕ => ((crossing C (corner d n)).card : ℝ) / ((n : ℝ) + 1) ^ d)
      atTop (𝓝 0) := by
  let M : ℝ := (2 * d * (2 * (C.range + 1)) * C.support.card : ℝ)
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 3) C.hd
  refine squeeze_zero (g := fun n : ℕ => M / ((n : ℝ) + 1)) (fun n => by positivity) (fun n => ?_) ?_
  · have hcard : ((crossing C (corner d n)).card : ℝ) ≤ M * ((n : ℝ) + 1) ^ (d - 1) := by
      have hnat := card_crossing_corner_le C n
      have hcast : ((crossing C (corner d n)).card : ℝ) ≤
          ((2 * (d * (2 * (C.range + 1) * (n + 1) ^ (d - 1))) * C.support.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      refine hcast.trans (le_of_eq ?_)
      simp only [M]; push_cast; ring
    have hpow : ((n : ℝ) + 1) ^ d = ((n : ℝ) + 1) ^ (d - 1) * ((n : ℝ) + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    have hpos1 : (0 : ℝ) < ((n : ℝ) + 1) ^ (d - 1) := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hpow, div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos2]
    nlinarith
  · have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hden

/-- **KMS states are equilibrium states.** -/
theorem kms_equilibrium {ω : State d C.S_twice} (h : IsKMS C β ω) (ht : TranslationInvariant ω) :
    IsEquilibrium (siteEnergy C β) ω := by
  refine ⟨ht, fun ω' hω' => ?_⟩
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 3) C.hd
  have hlim_lhs :
      Tendsto (fun n : ℕ =>
          entropy (density ω' (corner d n)) / ((n : ℝ) + 1) ^ d +
            -β * (ω'.functional (localHamiltonian C (corner d n))).re / ((n : ℝ) + 1) ^ d)
        atTop (𝓝 (entropyDensity ω' + energy (siteEnergy C β) ω')) :=
    (entropyDensity_tendsto hd1 hω').add (energy_corner C β hω')
  have hlim_rhs :
      Tendsto (fun n : ℕ =>
          entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d +
            -β * (ω.functional (localHamiltonian C (corner d n))).re / ((n : ℝ) + 1) ^ d +
            (8 * β * (C.wSite * bondBound d C.S_twice)) *
              (((crossing C (corner d n)).card : ℝ) / ((n : ℝ) + 1) ^ d))
        atTop (𝓝 (entropyDensity ω + energy (siteEnergy C β) ω)) := by
    have h0 := ((entropyDensity_tendsto hd1 ht).add (energy_corner C β ht)).add
      ((tendsto_const_nhds (x := 8 * β * (C.wSite * bondBound d C.S_twice))).mul
        (crossing_card_div_tendsto C))
    simpa only [mul_zero, add_zero] using h0
  refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun n => ?_
  let Λ := corner d n
  have htr : (density ω' Λ * ((-(β : ℂ)) • cubeHamiltonian C Λ)).trace.re =
      -β * (ω'.functional (localHamiltonian C Λ)).re := by
    rw [density_trace, loc_smul, loc_cubeHamiltonian, ω'.functional.map_smul, smul_eq_mul]
    simp [Complex.mul_re]
  have hgibbs_le :
      entropy (density ω' Λ) + -β * (ω'.functional (localHamiltonian C Λ)).re ≤
        logTr ((-(β : ℂ)) • cubeHamiltonian C Λ) := by
    rw [← htr]
    exact entropy_add_le (density_isDensity ω' Λ)
      (neg_smul_isHermitian (cubeHamiltonian_isHermitian C Λ) β)
  have hcomb :
      entropy (density ω' Λ) + -β * (ω'.functional (localHamiltonian C Λ)).re ≤
        entropy (density ω Λ) - β * (ω.functional (localHamiltonian C Λ)).re +
          8 * β * (C.wSite * bondBound d C.S_twice) * ((crossing C Λ).card : ℝ) :=
    hgibbs_le.trans (kms_volume h Λ)
  have hV : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hV)
  have hL : (entropy (density ω' Λ) + -β * (ω'.functional (localHamiltonian C Λ)).re) /
      ((n : ℝ) + 1) ^ d =
      entropy (density ω' Λ) / ((n : ℝ) + 1) ^ d +
        -β * (ω'.functional (localHamiltonian C Λ)).re / ((n : ℝ) + 1) ^ d := by
    ring
  have hR : (entropy (density ω Λ) - β * (ω.functional (localHamiltonian C Λ)).re +
      8 * β * (C.wSite * bondBound d C.S_twice) * ((crossing C Λ).card : ℝ)) /
      ((n : ℝ) + 1) ^ d =
      entropy (density ω Λ) / ((n : ℝ) + 1) ^ d +
        -β * (ω.functional (localHamiltonian C Λ)).re / ((n : ℝ) + 1) ^ d +
        (8 * β * (C.wSite * bondBound d C.S_twice)) *
          (((crossing C Λ).card : ℝ) / ((n : ℝ) + 1) ^ d) := by
    ring
  dsimp only [Λ] at hdiv hL hR
  linarith

end HeisenbergDyson
