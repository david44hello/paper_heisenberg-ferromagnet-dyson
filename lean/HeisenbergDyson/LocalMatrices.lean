-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import HeisenbergDyson.VarEntropy
public import OAI.MathematicalPhysics.Heisenberg.StateCompactness
public import OAI.MathematicalPhysics.Heisenberg.SpinTensorRepresentation
public import OAI.MathematicalPhysics.Heisenberg.SpinTranslations

@[expose] public section

/-!
# Matrices on finite sets of sites as quasi-local observables

The matrices on a finite set of sites form a subalgebra of the quasi-local algebra. A state is given by
its density matrices.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg Filter Topology

namespace HeisenbergDyson

variable {d ℓ : ℕ}

private def unitList (Λ : Finset (Fin d → ℤ)) : List Λ :=
  (Finset.univ : Finset Λ).toList

private def prodUnits {Λ : Finset (Fin d → ℤ)}
    (l : List Λ) (σ τ : Λ → Fin (ℓ + 1)) : QuasiLocal d ℓ :=
  (l.map fun x => localUnit d ℓ x.val (σ x) (τ x)).prod

private lemma prodUnits_nil {Λ : Finset (Fin d → ℤ)} (σ τ : Λ → Fin (ℓ + 1)) :
    prodUnits (Λ := Λ) ([] : List Λ) σ τ = (1 : QuasiLocal d ℓ) := rfl

private lemma prodUnits_cons {Λ : Finset (Fin d → ℤ)}
    (x : Λ) (xs : List Λ) (σ τ : Λ → Fin (ℓ + 1)) :
    prodUnits (x :: xs) σ τ = localUnit d ℓ x.val (σ x) (τ x) * prodUnits xs σ τ := rfl

private lemma list_map_prod_eq_one {α R : Type*} [Monoid R] (l : List α) (g : α → R)
    (h : ∀ y ∈ l, g y = 1) : (l.map g).prod = 1 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons, h y List.mem_cons_self, one_mul]
    exact ih fun z hz => h z (List.mem_cons_of_mem y hz)

private lemma list_map_prod_eq_single {α R : Type*} [Monoid R] (l : List α) (hl : l.Nodup)
    (x : α) (hx : x ∈ l) (g : α → R) (h : ∀ y ∈ l, y ≠ x → g y = 1) :
    (l.map g).prod = g x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    by_cases hyx : y = x
    · subst hyx
      rw [list_map_prod_eq_one ys g (fun z hz => h z (List.mem_cons_of_mem y hz)
        (fun hzy => hl.1 (hzy ▸ hz))), mul_one]
    · have hxs : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hyx)
      rw [h y List.mem_cons_self hyx, one_mul]
      exact ih hl.2 hxs (fun z hz hzx => h z (List.mem_cons_of_mem y hz) hzx)

private lemma list_prod_eq_zero_of_mem {R : Type*} [MonoidWithZero R]
    (l : List R) (h : (0 : R) ∈ l) : l.prod = 0 := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simp [ih h]

private lemma commute_localUnit_prodUnits {Λ : Finset (Fin d → ℤ)}
    (l : List Λ) {y : Λ} (hy : y ∉ l) (a b : Fin (ℓ + 1)) (σ τ : Λ → Fin (ℓ + 1)) :
    Commute (localUnit d ℓ y.val a b) (prodUnits l σ τ) := by
  induction l with
  | nil =>
    rw [prodUnits_nil]
    exact Commute.one_right _
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hy
    rw [prodUnits_cons]
    refine Commute.mul_right ?_ (ih hy.2)
    exact localUnits_commute (fun h => hy.1 (Subtype.ext h)) a b (σ x) (τ x)

private lemma star_prodUnits {Λ : Finset (Fin d → ℤ)}
    (l : List Λ) (hl : l.Nodup) (σ τ : Λ → Fin (ℓ + 1)) :
    star (prodUnits l σ τ) = prodUnits l τ σ := by
  induction l with
  | nil => rw [prodUnits_nil, prodUnits_nil, star_one]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    rw [prodUnits_cons, star_mul, star_localUnit, ih hl.2, prodUnits_cons]
    exact (commute_localUnit_prodUnits xs hl.1 (τ x) (σ x) τ σ).symm.eq

private lemma prodUnits_mul {Λ : Finset (Fin d → ℤ)}
    (l : List Λ) (hl : l.Nodup) (σ τ μ ν : Λ → Fin (ℓ + 1)) :
    prodUnits l σ τ * prodUnits l μ ν =
      if ∀ x ∈ l, τ x = μ x then prodUnits l σ ν else 0 := by
  induction l with
  | nil =>
    rw [prodUnits_nil, prodUnits_nil, prodUnits_nil, mul_one,
      if_pos (fun _ h => absurd h List.not_mem_nil)]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    have hcomm := commute_localUnit_prodUnits xs hl.1 (μ x) (ν x) σ τ
    have hassoc :
        localUnit d ℓ x.val (σ x) (τ x) * prodUnits xs σ τ *
          (localUnit d ℓ x.val (μ x) (ν x) * prodUnits xs μ ν) =
        (localUnit d ℓ x.val (σ x) (τ x) * localUnit d ℓ x.val (μ x) (ν x)) *
          (prodUnits xs σ τ * prodUnits xs μ ν) := by
      calc localUnit d ℓ x.val (σ x) (τ x) * prodUnits xs σ τ *
            (localUnit d ℓ x.val (μ x) (ν x) * prodUnits xs μ ν)
          = localUnit d ℓ x.val (σ x) (τ x) *
              (prodUnits xs σ τ * localUnit d ℓ x.val (μ x) (ν x)) * prodUnits xs μ ν := by
              simp only [mul_assoc]
        _ = localUnit d ℓ x.val (σ x) (τ x) *
              (localUnit d ℓ x.val (μ x) (ν x) * prodUnits xs σ τ) * prodUnits xs μ ν := by
              rw [hcomm.symm.eq]
        _ = _ := by simp only [mul_assoc]
    rw [prodUnits_cons, prodUnits_cons, hassoc, localUnit_mul_same, ih hl.2]
    by_cases h1 : τ x = μ x
    · by_cases h2 : ∀ y ∈ xs, τ y = μ y
      · have hall : ∀ y ∈ x :: xs, τ y = μ y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact h1
          · exact h2 y hy
        rw [if_pos h1, if_pos h2, if_pos hall, prodUnits_cons]
      · have hnot : ¬ ∀ y ∈ x :: xs, τ y = μ y := fun h =>
          h2 fun y hy => h y (List.mem_cons_of_mem x hy)
        rw [if_pos h1, if_neg h2, if_neg hnot, mul_zero]
    · have hnot : ¬ ∀ y ∈ x :: xs, τ y = μ y := fun h => h1 (h x List.mem_cons_self)
      rw [if_neg h1, if_neg hnot, zero_mul]

private def piOnList (ℓ : ℕ) {Λ : Finset (Fin d → ℤ)} (l : List Λ) :
    Finset (Λ → Fin (ℓ + 1)) :=
  Fintype.piFinset fun y => if y ∈ l then Finset.univ else {(0 : Fin (ℓ + 1))}

private lemma sum_list_prod_pi {Λ : Finset (Fin d → ℤ)}
    (l : List Λ) (hl : l.Nodup) (F : Λ → Fin (ℓ + 1) → QuasiLocal d ℓ) :
    ∑ σ ∈ piOnList ℓ l, (l.map fun y => F y (σ y)).prod =
      (l.map fun y => ∑ c : Fin (ℓ + 1), F y c).prod := by
  induction l with
  | nil =>
    have hpi : piOnList ℓ ([] : List Λ) = {fun _ => (0 : Fin (ℓ + 1))} := by
      ext σ
      simp [piOnList, Fintype.mem_piFinset, funext_iff]
    rw [hpi]
    simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ← ih hl.2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => Function.update p.2 x p.1) ?_ ?_ ?_ ?_
    · rintro ⟨c, τ⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, piOnList,
        Fintype.mem_piFinset] at hp ⊢
      intro y
      by_cases hy : y = x
      · subst hy; simp
      · have hmem : y ∈ x :: xs ↔ y ∈ xs := by simp [hy]
        simpa [Function.update_of_ne hy, hmem] using hp y
    · rintro ⟨c₁, τ₁⟩ hp₁ ⟨c₂, τ₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, piOnList,
        Fintype.mem_piFinset] at hp₁ hp₂
      have hc : c₁ = c₂ := by
        have := congr_fun heq x
        simpa using this
      have hτ : τ₁ = τ₂ := by
        funext y
        by_cases hy : y = x
        · subst hy
          have h1 := hp₁ y
          have h2 := hp₂ y
          simp [hl.1] at h1 h2
          rw [h1, h2]
        · have := congr_fun heq y
          simpa [Function.update_of_ne hy] using this
      exact Prod.ext hc hτ
    · intro σ hσ
      simp only [piOnList, Fintype.mem_piFinset] at hσ
      refine ⟨(σ x, Function.update σ x 0), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, piOnList,
          Fintype.mem_piFinset]
        intro y
        by_cases hy : y = x
        · subst hy; simp [hl.1]
        · have hmem : y ∈ x :: xs ↔ y ∈ xs := by simp [hy]
          simpa [Function.update_of_ne hy, hmem] using hσ y
      · funext y
        by_cases hy : y = x
        · subst hy; simp
        · simp [Function.update_of_ne hy]
    · rintro ⟨c, τ⟩ _
      simp only [List.map_cons, List.prod_cons, Function.update_self]
      congr 2
      apply List.map_congr_left
      intro y hy
      have hne : y ≠ x := fun h => hl.1 (h ▸ hy)
      simp [Function.update_of_ne hne]

private def unitMatrix (Λ : Finset (Fin d → ℤ)) (σ τ : Λ → Fin (ℓ + 1)) : QuasiLocal d ℓ :=
  prodUnits (unitList Λ) σ τ

private lemma unitMatrix_mul (Λ : Finset (Fin d → ℤ)) (σ τ μ ν : Λ → Fin (ℓ + 1)) :
    unitMatrix Λ σ τ * unitMatrix Λ μ ν = if τ = μ then unitMatrix Λ σ ν else 0 := by
  dsimp only [unitMatrix]
  rw [prodUnits_mul (unitList Λ) (Finset.nodup_toList _)]
  have hiff : (∀ x ∈ unitList Λ, τ x = μ x) ↔ τ = μ := by
    constructor
    · intro h; funext x; exact h x (Finset.mem_toList.mpr (Finset.mem_univ x))
    · rintro rfl _ _; rfl
  exact if_congr hiff rfl rfl

private lemma unitMatrix_star (Λ : Finset (Fin d → ℤ)) (σ τ : Λ → Fin (ℓ + 1)) :
    star (unitMatrix Λ σ τ) = unitMatrix Λ τ σ :=
  star_prodUnits (unitList Λ) (Finset.nodup_toList _) σ τ

private lemma unitMatrix_sum (Λ : Finset (Fin d → ℤ)) :
    ∑ σ : Λ → Fin (ℓ + 1), unitMatrix Λ σ σ = 1 := by
  have hpi : piOnList ℓ (unitList Λ) = Finset.univ := by
    ext σ; simp [piOnList, Fintype.mem_piFinset, unitList]
  have hsum := sum_list_prod_pi (unitList Λ) (Finset.nodup_toList _)
    (fun y c => localUnit d ℓ y.val c c)
  rw [hpi] at hsum
  exact hsum.trans (list_map_prod_eq_one (unitList Λ) _ (fun y _ => localUnit_diagonal_sum d ℓ y.val))

private lemma liftFun_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Ring E] [Algebra ℂ E] (u : ι → ι → E) (hsum : ∑ a, u a a = 1) :
    (∑ a, ∑ b, (1 : Matrix ι ι ℂ) a b • u a b) = 1 := by
  rw [← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro b _ hb; rw [Matrix.one_apply_ne (Ne.symm hb), zero_smul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma liftFun_mul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Ring E] [Algebra ℂ E] (u : ι → ι → E)
    (hmul : ∀ a b c e, u a b * u c e = if b = c then u a e else 0)
    (A B : Matrix ι ι ℂ) :
    (∑ a, ∑ e, (A * B) a e • u a e) =
      (∑ a, ∑ b, A a b • u a b) * (∑ c, ∑ e, B c e • u c e) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  trans ∑ b, ∑ c, ∑ e, (A a b * B c e) • (u a b * u c e)
  · simp_rw [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    symm
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [hmul, if_pos rfl]
    · intro c _ hcb
      apply Finset.sum_eq_zero
      intro e _
      rw [hmul, if_neg (Ne.symm hcb), smul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (smul_mul_smul_comm (A a b) (u a b) (B c e) (u c e)).symm

private lemma liftFun_star {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E] (u : ι → ι → E)
    (hstar : ∀ a b, star (u a b) = u b a) (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, (star A) a b • u a b) = star (∑ a, ∑ b, A a b • u a b) := by
  rw [star_sum]
  simp_rw [star_sum, star_smul, hstar]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

private def liftStarAlg {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (u : ι → ι → E)
    (hmul : ∀ a b c e, u a b * u c e = if b = c then u a e else 0)
    (hsum : ∑ a, u a a = 1)
    (hstar : ∀ a b, star (u a b) = u b a) :
    Matrix ι ι ℂ →⋆ₐ[ℂ] E where
  toFun A := ∑ a, ∑ b, A a b • u a b
  map_one' := liftFun_one u hsum
  map_mul' := liftFun_mul u hmul
  map_zero' := by simp
  map_add' A B := by simp_rw [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← liftFun_one u hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_apply, smul_assoc]
  map_star' := liftFun_star u hstar

private lemma atSite_single_entry {Λ : Finset (Fin d → ℤ)} (x : Λ) (a b : Fin (ℓ + 1))
    (σ τ : Λ → Fin (ℓ + 1)) :
    atSite x (Matrix.single a b (1 : ℂ)) σ τ =
      if τ x = b ∧ σ = Function.update τ x a then 1 else 0 := by
  by_cases h : τ x = b ∧ σ = Function.update τ x a
  · rcases h with ⟨hτ, rfl⟩
    have hall : ∀ y : Λ, y ≠ x → Function.update τ x a y = τ y :=
      fun y hy => Function.update_of_ne hy _ _
    rw [if_pos ⟨hτ, rfl⟩]
    unfold atSite
    rw [if_pos hall, Function.update_self, hτ]
    simp [Matrix.single_apply]
  · rw [if_neg h]
    unfold atSite
    split_ifs with hall
    · simp only [Matrix.single_apply]
      split_ifs with hpair
      · exfalso
        apply h
        refine ⟨by simp [hpair.2], ?_⟩
        funext y
        by_cases hy : y = x
        · subst hy; simp [hpair.1]
        · simp [Function.update_of_ne hy, hall y hy]
      · rfl
    · rfl

private lemma atSite_single_entry' {Λ : Finset (Fin d → ℤ)} (x : Λ) (a b : Fin (ℓ + 1))
    (σ τ : Λ → Fin (ℓ + 1)) :
    atSite x (Matrix.single a b (1 : ℂ)) σ τ =
      if σ x = a ∧ τ = Function.update σ x b then 1 else 0 := by
  rw [atSite_single_entry]
  by_cases h1 : τ x = b ∧ σ = Function.update τ x a
  · have h2 : σ x = a ∧ τ = Function.update σ x b := by
      rcases h1 with ⟨hτ, rfl⟩
      refine ⟨by simp, ?_⟩
      funext y
      by_cases hy : y = x
      · subst hy; simp [hτ]
      · simp [Function.update_of_ne hy]
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ (σ x = a ∧ τ = Function.update σ x b) := by
      rintro ⟨hσ, rfl⟩
      apply h1
      refine ⟨by simp, ?_⟩
      funext y
      by_cases hy : y = x
      · subst hy; simp [hσ]
      · simp [Function.update_of_ne hy]
    rw [if_neg h1, if_neg h2]

/-- **The matrices on `Λ` in the quasi-local algebra.** -/
theorem exists_local (d ℓ : ℕ) (Λ : Finset (Fin d → ℤ)) :
    ∃ φ : Observable Λ ℓ →⋆ₐ[ℂ] QuasiLocal d ℓ, ∀ (x : Λ) (a b : Fin (ℓ + 1)),
      φ (atSite x (Matrix.single a b 1)) = localUnit d ℓ x.val a b := by
  refine ⟨liftStarAlg (unitMatrix Λ) (unitMatrix_mul Λ) (unitMatrix_sum Λ) (unitMatrix_star Λ), ?_⟩
  intro x a b
  change ∑ σ, ∑ τ, atSite x (Matrix.single a b (1 : ℂ)) σ τ • unitMatrix Λ σ τ =
    localUnit d ℓ x.val a b
  let F : Λ → Fin (ℓ + 1) → QuasiLocal d ℓ :=
    fun y c => if y = x then (if c = b then localUnit d ℓ x.val a b else 0)
      else localUnit d ℓ y.val c c
  have hpi : piOnList ℓ (unitList Λ) = Finset.univ := by
    ext σ; simp [piOnList, Fintype.mem_piFinset, unitList]
  have hsum := sum_list_prod_pi (unitList Λ) (Finset.nodup_toList _) F
  rw [hpi] at hsum
  have hrhs : ((unitList Λ).map fun y => ∑ c : Fin (ℓ + 1), F y c).prod =
      localUnit d ℓ x.val a b := by
    have hsingle := list_map_prod_eq_single (unitList Λ) (Finset.nodup_toList _) x
      (Finset.mem_toList.mpr (Finset.mem_univ x)) (fun y => ∑ c : Fin (ℓ + 1), F y c)
      (fun y _ hyx => by simp [F, hyx])
    rw [hsingle]
    simp [F]
  rw [hrhs] at hsum
  rw [← hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : τ x = b
  · have hlhs : ∑ σ, atSite x (Matrix.single a b (1 : ℂ)) σ τ • unitMatrix Λ σ τ =
        unitMatrix Λ (Function.update τ x a) τ := by
      rw [Finset.sum_eq_single (Function.update τ x a)]
      · rw [atSite_single_entry, if_pos ⟨hτ, rfl⟩, one_smul]
      · intro σ _ hσ
        rw [atSite_single_entry, if_neg (fun h => hσ h.2), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    dsimp only [unitMatrix, prodUnits]
    congr 1
    apply List.map_congr_left
    intro y _
    by_cases hyx : y = x
    · subst hyx; simp [F, hτ]
    · simp [F, hyx, Function.update_of_ne hyx]
  · have hlhs : ∑ σ, atSite x (Matrix.single a b (1 : ℂ)) σ τ • unitMatrix Λ σ τ = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      rw [atSite_single_entry, if_neg (fun h => hτ h.1), zero_smul]
    rw [hlhs]
    symm
    apply list_prod_eq_zero_of_mem
    refine List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), ?_⟩
    simp [F, hτ]

/-- The matrix `A` on the sites `Λ` as a quasi-local observable. -/
def loc (Λ : Finset (Fin d → ℤ)) : Observable Λ ℓ →⋆ₐ[ℂ] QuasiLocal d ℓ := (exists_local d ℓ Λ).choose

private lemma loc_atSite_single {Λ : Finset (Fin d → ℤ)} (x : Λ) (a b : Fin (ℓ + 1)) :
    loc Λ (atSite x (Matrix.single a b 1)) = localUnit d ℓ x.val a b :=
  (exists_local d ℓ Λ).choose_spec x a b

private lemma matrix_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    A = ∑ a, ∑ b, A a b • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb, Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha, Ne.symm ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma atSite_sum {ι : Type*} {Λ : Finset (Fin d → ℤ)} (x : Λ)
    (s : Finset ι) (f : ι → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (∑ i ∈ s, f i) = ∑ i ∈ s, atSite x (f i) := by
  ext σ τ
  simp only [atSite, Matrix.sum_apply]
  split_ifs <;> simp

private lemma atSite_add {Λ : Finset (Fin d → ℤ)} (x : Λ)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (A + B) = atSite x A + atSite x B := by
  ext σ τ
  simp only [atSite, Matrix.add_apply]
  split_ifs <;> simp

private lemma atSite_sub {Λ : Finset (Fin d → ℤ)} (x : Λ)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (A - B) = atSite x A - atSite x B := by
  ext σ τ
  simp only [atSite, Matrix.sub_apply]
  split_ifs <;> simp

private lemma atSite_smul {Λ : Finset (Fin d → ℤ)} (x : Λ) (c : ℂ)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x (c • A) = c • atSite x A := by
  ext σ τ
  simp only [atSite, Matrix.smul_apply]
  split_ifs <;> simp

theorem loc_atSite {Λ : Finset (Fin d → ℤ)} (x : Λ) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    loc Λ (atSite x A) = ∑ a, ∑ b, A a b • localUnit d ℓ x.val a b := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [atSite_sum, atSite_smul, map_sum, map_smul, loc_atSite_single]

private lemma prod_atSite_single_entry {Λ : Finset (Fin d → ℤ)}
    (l : List Λ) (hl : l.Nodup) (σ τ μ ν : Λ → Fin (ℓ + 1)) :
    ((l.map fun x => atSite x (Matrix.single (σ x) (τ x) (1 : ℂ))).prod) μ ν =
      if (∀ y, y ∉ l → μ y = ν y) ∧ (∀ y ∈ l, μ y = σ y ∧ ν y = τ y) then 1 else 0 := by
  induction l generalizing μ with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    have hiff : ((∀ y : Λ, y ∉ ([] : List Λ) → μ y = ν y) ∧
        (∀ y ∈ ([] : List Λ), μ y = σ y ∧ ν y = τ y)) ↔ μ = ν := by
      constructor
      · rintro ⟨h, _⟩; funext y; exact h y List.not_mem_nil
      · rintro rfl; exact ⟨fun _ _ => rfl, fun _ hy => absurd hy List.not_mem_nil⟩
    exact (if_congr hiff rfl rfl).symm
  | cons x xs ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, atSite_single_entry']
    rw [Finset.sum_eq_single (Function.update μ x (τ x))]
    · by_cases hμx : μ x = σ x
      · rw [if_pos ⟨hμx, rfl⟩, one_mul, ih hl.2 (Function.update μ x (τ x))]
        have hiff :
            ((∀ y, y ∉ xs → Function.update μ x (τ x) y = ν y) ∧
              (∀ y ∈ xs, Function.update μ x (τ x) y = σ y ∧ ν y = τ y)) ↔
            ((∀ y, y ∉ x :: xs → μ y = ν y) ∧
              (∀ y ∈ x :: xs, μ y = σ y ∧ ν y = τ y)) := by
          constructor
          · rintro ⟨hout, hin⟩
            refine ⟨fun y hy => ?_, fun y hy => ?_⟩
            · simp only [List.mem_cons, not_or] at hy
              simpa [Function.update_of_ne hy.1] using hout y hy.2
            · rcases List.mem_cons.mp hy with hyx | hy
              · rw [hyx]
                exact ⟨hμx, by simpa using (hout x hl.1).symm⟩
              · have hne : y ≠ x := fun h => hl.1 (h ▸ hy)
                simpa [Function.update_of_ne hne] using hin y hy
          · rintro ⟨hout, hin⟩
            refine ⟨fun y hy => ?_, fun y hy => ?_⟩
            · by_cases hyx : y = x
              · rw [hyx, Function.update_self]
                exact (hin x List.mem_cons_self).2.symm
              · rw [Function.update_of_ne hyx]
                exact hout y (by simp [hyx, hy])
            · have hne : y ≠ x := fun h => hl.1 (h ▸ hy)
              rw [Function.update_of_ne hne]
              exact hin y (List.mem_cons_of_mem x hy)
        exact if_congr hiff rfl rfl
      · rw [if_neg (fun h => hμx h.1), zero_mul]
        have hnot : ¬ ((∀ y, y ∉ x :: xs → μ y = ν y) ∧
            (∀ y ∈ x :: xs, μ y = σ y ∧ ν y = τ y)) :=
          fun h => hμx (h.2 x List.mem_cons_self).1
        rw [if_neg hnot]
    · intro ρ _ hρ
      rw [if_neg (fun h => hρ h.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma prod_atSite_single_eq_single {Λ : Finset (Fin d → ℤ)} (σ τ : Λ → Fin (ℓ + 1)) :
    ((unitList Λ).map fun x => atSite x (Matrix.single (σ x) (τ x) (1 : ℂ))).prod =
      Matrix.single σ τ (1 : ℂ) := by
  ext μ ν
  rw [prod_atSite_single_entry (unitList Λ) (Finset.nodup_toList _)]
  have hall : ∀ y : Λ, y ∈ unitList Λ := fun y => Finset.mem_toList.mpr (Finset.mem_univ y)
  have hiff : ((∀ y, y ∉ unitList Λ → μ y = ν y) ∧
      (∀ y ∈ unitList Λ, μ y = σ y ∧ ν y = τ y)) ↔ (σ = μ ∧ τ = ν) := by
    constructor
    · rintro ⟨_, h⟩
      exact ⟨funext fun y => (h y (hall y)).1.symm, funext fun y => (h y (hall y)).2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun y hy => absurd (hall y) hy, fun y _ => ⟨rfl, rfl⟩⟩
  by_cases h : σ = μ ∧ τ = ν
  · rcases h with ⟨rfl, rfl⟩
    rw [if_pos (hiff.mpr ⟨rfl, rfl⟩)]
    simp [Matrix.single_apply]
  · rw [if_neg (mt hiff.mp h)]
    simp only [Matrix.single_apply]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by simp [h1], by simp [h2]⟩

private lemma observable_algHom_eq {R : Type*} [Ring R] [Algebra ℂ R]
    {Λ : Finset (Fin d → ℤ)} (f g : Observable Λ ℓ →ₐ[ℂ] R)
    (h : ∀ (x : Λ) (a b : Fin (ℓ + 1)),
      f (atSite x (Matrix.single a b 1)) = g (atSite x (Matrix.single a b 1)))
    (A : Observable Λ ℓ) : f A = g A := by
  rw [matrix_eq_sum_single A]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  rw [← prod_atSite_single_eq_single σ τ]
  simp only [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact h x (σ x) (τ x)

/-- The matrix `A` on a larger set of sites. -/
def widen {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A : Observable Λ ℓ) : Observable Λ' ℓ :=
  fun σ τ => if ∀ y : Λ', y.val ∉ Λ → σ y = τ y then
    A (fun x => σ ⟨x.val, h x.property⟩) (fun x => τ ⟨x.val, h x.property⟩) else 0

private lemma widen_apply {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    (A : Observable Λ ℓ) (σ τ : Λ' → Fin (ℓ + 1)) :
    widen h A σ τ = if ∀ y : Λ', y.val ∉ Λ → σ y = τ y then
      A (fun x => σ ⟨x.val, h x.property⟩) (fun x => τ ⟨x.val, h x.property⟩) else 0 := rfl

private lemma widen_zero {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') :
    widen (ℓ := ℓ) h 0 = 0 := by
  ext σ τ
  simp only [widen, Matrix.zero_apply]
  split_ifs <;> rfl

private lemma widen_add {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A B : Observable Λ ℓ) :
    widen h (A + B) = widen h A + widen h B := by
  ext σ τ
  simp only [widen, Matrix.add_apply]
  split_ifs <;> simp

private lemma widen_smul {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (c : ℂ) (A : Observable Λ ℓ) :
    widen h (c • A) = c • widen h A := by
  ext σ τ
  simp only [widen, Matrix.smul_apply]
  split_ifs <;> simp

private lemma widen_one {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') :
    widen (ℓ := ℓ) h 1 = 1 := by
  ext σ τ
  simp only [widen, Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg hστ]
    split_ifs with hout hres
    · exfalso
      apply hστ
      funext y
      by_cases hy : y.val ∈ Λ
      · exact congr_fun hres ⟨y.val, hy⟩
      · exact hout y hy
    · rfl
    · rfl

private lemma widen_mul {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    (A B : Observable Λ ℓ) : widen h (A * B) = widen h A * widen h B := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [widen_apply]
  by_cases hστ : ∀ y : Λ', y.val ∉ Λ → σ y = τ y
  · rw [if_pos hστ, Matrix.mul_apply]
    let S : Finset (Λ' → Fin (ℓ + 1)) :=
      Finset.univ.filter fun ρ => ∀ y : Λ', y.val ∉ Λ → σ y = ρ y
    have hfilter :
        ∑ ρ : Λ' → Fin (ℓ + 1),
          (if ∀ y : Λ', y.val ∉ Λ → σ y = ρ y then
            A (fun x => σ ⟨x.val, h x.property⟩) (fun x => ρ ⟨x.val, h x.property⟩) else 0) *
          (if ∀ y : Λ', y.val ∉ Λ → ρ y = τ y then
            B (fun x => ρ ⟨x.val, h x.property⟩) (fun x => τ ⟨x.val, h x.property⟩) else 0) =
        ∑ ρ ∈ S,
          A (fun x => σ ⟨x.val, h x.property⟩) (fun x => ρ ⟨x.val, h x.property⟩) *
          B (fun x => ρ ⟨x.val, h x.property⟩) (fun x => τ ⟨x.val, h x.property⟩) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hρ : ∀ y : Λ', y.val ∉ Λ → σ y = ρ y
      · have hρτ : ∀ y : Λ', y.val ∉ Λ → ρ y = τ y :=
          fun y hy => (hρ y hy).symm.trans (hστ y hy)
        rw [if_pos hρ, if_pos hρτ, if_pos hρ]
      · rw [if_neg hρ, zero_mul, if_neg hρ]
    rw [hfilter]
    let embed : (Λ → Fin (ℓ + 1)) → (Λ' → Fin (ℓ + 1)) :=
      fun μ y => if hy : y.val ∈ Λ then μ ⟨y.val, hy⟩ else σ y
    refine Finset.sum_bij (fun μ _ => embed μ) ?_ ?_ ?_ ?_
    · intro μ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hnot => ?_⟩
      dsimp only [embed]
      split_ifs <;> first | rfl | contradiction
    · intro μ₁ _ μ₂ _ heq
      funext x
      have hx := congr_fun heq ⟨x.val, h x.property⟩
      simpa [embed, dif_pos x.property] using hx
    · intro ρ hρ
      have hρ' := (Finset.mem_filter.mp hρ).2
      refine ⟨fun x => ρ ⟨x.val, h x.property⟩, Finset.mem_univ _, ?_⟩
      funext y
      by_cases hy : y.val ∈ Λ
      · exact dif_pos hy
      · exact (dif_neg hy).trans (hρ' y hy)
    · intro μ _
      have hres : (fun x : Λ => embed μ ⟨x.val, h x.property⟩) = μ :=
        funext fun x => dif_pos x.property
      rw [hres]
  · rw [if_neg hστ]
    symm
    apply Finset.sum_eq_zero
    intro ρ _
    by_cases h1 : ∀ y : Λ', y.val ∉ Λ → σ y = ρ y
    · have h2 : ¬ ∀ y : Λ', y.val ∉ Λ → ρ y = τ y := fun h2 =>
        hστ fun y hy => (h1 y hy).trans (h2 y hy)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private def widenAlgHom {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') :
    Observable Λ ℓ →ₐ[ℂ] Observable Λ' ℓ where
  toFun := widen h
  map_one' := widen_one h
  map_mul' := widen_mul h
  map_zero' := widen_zero h
  map_add' := widen_add h
  commutes' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, widen_smul, widen_one]

private lemma widen_atSite {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (x : Λ)
    (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    widen h (atSite x M) = atSite ⟨x.val, h x.property⟩ M := by
  ext σ τ
  simp only [widen, atSite]
  have hiff :
      ((∀ y : Λ', y.val ∉ Λ → σ y = τ y) ∧
        (∀ z : Λ, z ≠ x → σ ⟨z.val, h z.property⟩ = τ ⟨z.val, h z.property⟩)) ↔
      (∀ y : Λ', y ≠ ⟨x.val, h x.property⟩ → σ y = τ y) := by
    constructor
    · rintro ⟨hout, hin⟩ y hy
      by_cases hyΛ : y.val ∈ Λ
      · have hne : (⟨y.val, hyΛ⟩ : Λ) ≠ x := fun heq => by
          have hval : y.val = x.val := congr_arg Subtype.val heq
          exact hy (Subtype.ext hval)
        exact hin ⟨y.val, hyΛ⟩ hne
      · exact hout y hyΛ
    · intro hall
      refine ⟨fun y hy => hall y (fun heq => hy (heq ▸ x.property)),
        fun z hz => hall ⟨z.val, h z.property⟩ (fun heq => by
          have hval : z.val = x.val := congr_arg (fun w : Λ' => w.val) heq
          exact hz (Subtype.ext hval))⟩
  by_cases h1 : ∀ y : Λ', y ≠ ⟨x.val, h x.property⟩ → σ y = τ y
  · have h2 := hiff.mpr h1
    rw [if_pos h2.1, if_pos h2.2, if_pos h1]
  · rw [if_neg h1]
    split_ifs with ha hb
    · exact absurd (hiff.mp ⟨ha, hb⟩) h1
    · rfl
    · rfl

theorem loc_widen {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A : Observable Λ ℓ) :
    loc Λ' (widen h A) = loc Λ A := by
  let f : Observable Λ ℓ →ₐ[ℂ] QuasiLocal d ℓ := (loc Λ').toAlgHom.comp (widenAlgHom h)
  let g : Observable Λ ℓ →ₐ[ℂ] QuasiLocal d ℓ := (loc Λ).toAlgHom
  exact observable_algHom_eq f g (fun x a b => by
    change loc Λ' (widen h (atSite x (Matrix.single a b 1))) =
      loc Λ (atSite x (Matrix.single a b 1))
    rw [widen_atSite, loc_atSite_single, loc_atSite_single]) A

/-- The matrix `A`, moved by the vector `x`. -/
def moved (x : Fin d → ℤ) {Λ : Finset (Fin d → ℤ)} (A : Observable Λ ℓ) :
    Observable (Λ.map (addLeftEmbedding x)) ℓ := fun σ τ =>
  A (fun y => σ ⟨x + y.val, Finset.mem_map_of_mem (addLeftEmbedding x) y.property⟩)
    (fun y => τ ⟨x + y.val, Finset.mem_map_of_mem (addLeftEmbedding x) y.property⟩)

private def siteShiftEquiv (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) :
    Λ ≃ ↥(Λ.map (addLeftEmbedding x)) where
  toFun y := ⟨x + y.val, Finset.mem_map_of_mem (addLeftEmbedding x) y.property⟩
  invFun z := ⟨z.val - x, by
    rcases Finset.mem_map.mp z.property with ⟨y, hy, hyz⟩
    have : z.val - x = y := by
      simp only [addLeftEmbedding_apply] at hyz
      rw [← hyz]
      funext i
      change x i + y i - x i = y i
      ring
    rwa [this]⟩
  left_inv y := Subtype.ext (funext fun i => by change x i + y.val i - x i = y.val i; ring)
  right_inv z := Subtype.ext (funext fun i => by change x i + (z.val i - x i) = z.val i; ring)

private def configShiftEquiv (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) :
    (Λ → Fin (ℓ + 1)) ≃ (↥(Λ.map (addLeftEmbedding x)) → Fin (ℓ + 1)) where
  toFun σ := σ ∘ (siteShiftEquiv x Λ).symm
  invFun σ := σ ∘ siteShiftEquiv x Λ
  left_inv σ := funext fun y => by simp
  right_inv σ := funext fun z => by simp

private lemma moved_eq_reindex (x : Fin d → ℤ) {Λ : Finset (Fin d → ℤ)} (A : Observable Λ ℓ) :
    moved x A = Matrix.reindexAlgEquiv ℂ ℂ (configShiftEquiv x Λ) A := by
  ext σ τ
  rfl

private lemma moved_atSite (x : Fin d → ℤ) {Λ : Finset (Fin d → ℤ)} (y : Λ)
    (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    moved x (atSite y M) = atSite (siteShiftEquiv x Λ y) M := by
  ext σ τ
  simp only [moved, atSite]
  have hiff :
      (∀ z : Λ, z ≠ y →
        σ ⟨x + z.val, Finset.mem_map_of_mem (addLeftEmbedding x) z.property⟩ =
        τ ⟨x + z.val, Finset.mem_map_of_mem (addLeftEmbedding x) z.property⟩) ↔
      (∀ w : ↥(Λ.map (addLeftEmbedding x)), w ≠ siteShiftEquiv x Λ y → σ w = τ w) := by
    constructor
    · intro h w hw
      have hne : (siteShiftEquiv x Λ).symm w ≠ y := fun heq =>
        hw (by simpa [heq] using ((siteShiftEquiv x Λ).apply_symm_apply w).symm)
      have h1 := h ((siteShiftEquiv x Λ).symm w) hne
      have h2 : (⟨x + ((siteShiftEquiv x Λ).symm w).val,
          Finset.mem_map_of_mem (addLeftEmbedding x) ((siteShiftEquiv x Λ).symm w).property⟩ :
          ↥(Λ.map (addLeftEmbedding x))) = w := (siteShiftEquiv x Λ).apply_symm_apply w
      rwa [h2] at h1
    · intro h z hz
      exact h (siteShiftEquiv x Λ z) fun heq => hz ((siteShiftEquiv x Λ).injective heq)
  by_cases hc : ∀ w : ↥(Λ.map (addLeftEmbedding x)), w ≠ siteShiftEquiv x Λ y → σ w = τ w
  · rw [if_pos (hiff.mpr hc), if_pos hc]; rfl
  · rw [if_neg (mt hiff.mp hc), if_neg hc]

theorem translation_loc (x : Fin d → ℤ) {Λ : Finset (Fin d → ℤ)} (A : Observable Λ ℓ) :
    translation d ℓ x (loc Λ A) = loc (Λ.map (addLeftEmbedding x)) (moved x A) := by
  rw [moved_eq_reindex]
  let f : Observable Λ ℓ →ₐ[ℂ] QuasiLocal d ℓ :=
    (translation d ℓ x).toAlgHom.comp (loc Λ).toAlgHom
  let g : Observable Λ ℓ →ₐ[ℂ] QuasiLocal d ℓ :=
    (loc (Λ.map (addLeftEmbedding x))).toAlgHom.comp
      (Matrix.reindexAlgEquiv ℂ ℂ (configShiftEquiv x Λ)).toAlgHom
  exact observable_algHom_eq f g (fun y a b => by
    change translation d ℓ x (loc Λ (atSite y (Matrix.single a b 1))) =
      loc (Λ.map (addLeftEmbedding x)) (Matrix.reindexAlgEquiv ℂ ℂ (configShiftEquiv x Λ)
        (atSite y (Matrix.single a b 1)))
    rw [← moved_eq_reindex, loc_atSite_single, translation_localUnit, moved_atSite, loc_atSite_single]
    rfl) A

/-- The local observables are dense. -/
theorem loc_dense (A : QuasiLocal d ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : Finset (Fin d → ℤ)) (B : Observable Λ ℓ), ‖A - loc Λ B‖ < ε := by
  let S : StarSubalgebra ℂ (QuasiLocal d ℓ) :=
    { carrier := {C | ∃ (Λ : Finset (Fin d → ℤ)) (B : Observable Λ ℓ), loc Λ B = C}
      mul_mem' := by
        rintro _ _ ⟨Λ₁, B₁, rfl⟩ ⟨Λ₂, B₂, rfl⟩
        refine ⟨Λ₁ ∪ Λ₂, widen Finset.subset_union_left B₁ * widen Finset.subset_union_right B₂, ?_⟩
        rw [map_mul, loc_widen, loc_widen]
      one_mem' := ⟨∅, 1, map_one _⟩
      add_mem' := by
        rintro _ _ ⟨Λ₁, B₁, rfl⟩ ⟨Λ₂, B₂, rfl⟩
        refine ⟨Λ₁ ∪ Λ₂, widen Finset.subset_union_left B₁ + widen Finset.subset_union_right B₂, ?_⟩
        rw [map_add, loc_widen, loc_widen]
      zero_mem' := ⟨∅, 0, map_zero _⟩
      algebraMap_mem' := fun c => ⟨∅, algebraMap ℂ _ c, by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one]⟩
      star_mem' := by
        rintro _ ⟨Λ, B, rfl⟩
        exact ⟨Λ, star B, map_star _ _⟩ }
  have hle : localCore d ℓ ≤ S := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨x, a, b, rfl⟩
    exact ⟨{x}, atSite ⟨x, Finset.mem_singleton_self x⟩ (Matrix.single a b 1), loc_atSite_single _ a b⟩
  have hdense : Dense (S : Set (QuasiLocal d ℓ)) :=
    (localCore_dense d ℓ).mono fun C hC => hle hC
  rcases Metric.dense_iff.mp hdense A ε hε with ⟨C, hCball, Λ, B, rfl⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hCball
  exact ⟨Λ, B, hCball⟩

/-- **The density matrix** of the state `ω` on the sites `Λ`. -/
def density (ω : State d ℓ) (Λ : Finset (Fin d → ℤ)) : Observable Λ ℓ :=
  fun σ τ => ω.functional (loc Λ (Matrix.single τ σ 1))

private lemma ql_clm_map_add (f : QuasiLocal d ℓ →L[ℂ] ℂ) (x y : QuasiLocal d ℓ) :
    f (x + y) = f x + f y := f.toLinearMap.map_add' x y

private lemma ql_clm_map_smul (f : QuasiLocal d ℓ →L[ℂ] ℂ) (c : ℂ) (x : QuasiLocal d ℓ) :
    f (c • x) = c * f x := by
  have h := f.toLinearMap.map_smul' c x
  rw [RingHom.id_apply, smul_eq_mul] at h
  refine Eq.trans ?_ h
  change f (c • x) = f _
  apply congrArg f
  apply Subtype.ext
  first | rfl | simp [Algebra.smul_def]

private lemma ql_clm_map_zero (f : QuasiLocal d ℓ →L[ℂ] ℂ) : f 0 = 0 := by
  have h := ql_clm_map_smul f 0 0
  rw [zero_smul, zero_mul] at h
  exact h

private lemma ql_clm_map_sum {ι : Type*} (f : QuasiLocal d ℓ →L[ℂ] ℂ) (s : Finset ι)
    (g : ι → QuasiLocal d ℓ) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ql_clm_map_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, ql_clm_map_add, ih]

private lemma loc_map_zero (Λ : Finset (Fin d → ℤ)) :
    loc (ℓ := ℓ) Λ 0 = 0 := map_zero (loc Λ)

private lemma loc_map_one (Λ : Finset (Fin d → ℤ)) :
    loc (ℓ := ℓ) Λ 1 = 1 := map_one (loc Λ)

private lemma loc_map_add (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A + B) = loc Λ A + loc Λ B := map_add (loc Λ) A B

private lemma loc_map_mul (Λ : Finset (Fin d → ℤ)) (A B : Observable Λ ℓ) :
    loc Λ (A * B) = loc Λ A * loc Λ B := map_mul (loc Λ) A B

private lemma loc_map_star (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ) :
    loc Λ (star A) = star (loc Λ A) := map_star (loc Λ) A

private lemma loc_map_smul (Λ : Finset (Fin d → ℤ)) (c : ℂ) (A : Observable Λ ℓ) :
    loc Λ (c • A) = c • loc Λ A := map_smul (loc Λ) c A

private lemma loc_map_sum {ι : Type*} (Λ : Finset (Fin d → ℤ)) (s : Finset ι)
    (g : ι → Observable Λ ℓ) : loc Λ (∑ i ∈ s, g i) = ∑ i ∈ s, loc Λ (g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, loc_map_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, loc_map_add, ih]

private lemma clm_loc_eq_sum (f : QuasiLocal d ℓ →L[ℂ] ℂ) (Λ : Finset (Fin d → ℤ))
    (M : Observable Λ ℓ) :
    f (loc Λ M) = ∑ σ, ∑ μ, M σ μ * f (loc Λ (Matrix.single σ μ 1)) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  rw [loc_map_sum, ql_clm_map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [loc_map_sum, ql_clm_map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [loc_map_smul, ql_clm_map_smul]

theorem density_trace (ω : State d ℓ) (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ) :
    (density ω Λ * A).trace = ω.functional (loc Λ A) := by
  rw [clm_loc_eq_sum ω.functional Λ A]
  change ∑ σ, (density ω Λ * A) σ σ = _
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [density, mul_comm]

private lemma quad_single {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (i j : α) :
    star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single j (1 : ℂ)) = M i j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, star_one, one_mul, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hk; rw [Pi.single_eq_of_ne hk, star_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma quad_comb {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (i j : α) (a b : ℂ) :
    star (a • Pi.single i (1 : ℂ) + b • Pi.single j (1 : ℂ)) ⬝ᵥ
      M.mulVec (a • Pi.single i (1 : ℂ) + b • Pi.single j (1 : ℂ)) =
    star a * a * M i i + star a * b * M i j + star b * a * M j i + star b * b * M j j := by
  simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, quad_single]
  ring

private lemma finsupp_quad_eq_dotProduct {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (x : α →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : α → ℂ) ⬝ᵥ M.mulVec (x : α → ℂ) := by
  simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_subset (Finset.subset_univ x.support)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_subset (Finset.subset_univ x.support)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro j _ hj
      have hxj : x j = 0 := Classical.not_not.mp (mt Finsupp.mem_support_iff.mpr hj)
      simp [hxj]
  · intro i _ hi
    have hxi : x i = 0 := Classical.not_not.mp (mt Finsupp.mem_support_iff.mpr hi)
    simp [hxi]

private lemma dotProduct_nonneg_of_posSemidef {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (v : α → ℂ) :
    0 ≤ star v ⬝ᵥ M.mulVec v := by
  let x : α →₀ ℂ := Finsupp.onFinset Finset.univ v (fun _ _ => Finset.mem_univ _)
  have hx : (x : α → ℂ) = v := funext fun _ => rfl
  have h := hM.2 x
  rwa [finsupp_quad_eq_dotProduct, hx] at h

private lemma density_quad_eq (ω : State d ℓ) (Λ : Finset (Fin d → ℤ))
    (v : (Λ → Fin (ℓ + 1)) → ℂ) :
    star v ⬝ᵥ (density ω Λ).mulVec v =
      ω.functional (star (loc Λ (fun μ σ => if μ = (fun _ => 0) then star (v σ) else 0)) *
        loc Λ (fun μ σ => if μ = (fun _ => 0) then star (v σ) else 0)) := by
  let σ₀ : Λ → Fin (ℓ + 1) := fun _ => 0
  let B : Observable Λ ℓ := fun μ σ => if μ = σ₀ then star (v σ) else 0
  have hBB : Bᴴ * B = Matrix.of (fun τ σ => v τ * star (v σ)) := by
    ext τ σ
    rw [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single σ₀]
    · rw [Matrix.conjTranspose_apply]
      dsimp only [B]
      rw [if_pos rfl, if_pos rfl, star_star]
    · intro μ _ hμ
      rw [Matrix.conjTranspose_apply]
      dsimp only [B]
      rw [if_neg hμ, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have htr : (density ω Λ * (Bᴴ * B)).trace = star v ⬝ᵥ (density ω Λ).mulVec v := by
    rw [hBB]
    change ∑ σ, (density ω Λ * Matrix.of (fun τ σ => v τ * star (v σ))) σ σ = _
    simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [← htr, density_trace, ← Matrix.star_eq_conjTranspose, map_mul, map_star]

theorem density_isDensity (ω : State d ℓ) (Λ : Finset (Fin d → ℤ)) :
    Entropy.IsDensity (density ω Λ) := by
  have hnonneg : ∀ v : (Λ → Fin (ℓ + 1)) → ℂ, 0 ≤ star v ⬝ᵥ (density ω Λ).mulVec v := by
    intro v
    rw [density_quad_eq]
    have hp := ω.positive (loc Λ (fun μ σ => if μ = (fun _ => 0) then star (v σ) else 0))
    exact ⟨hp.2, by simpa using hp.1.symm⟩
  have hreal : ∀ v : (Λ → Fin (ℓ + 1)) → ℂ, (star v ⬝ᵥ (density ω Λ).mulVec v).im = 0 := by
    intro v
    rw [density_quad_eq]
    exact (ω.positive _).1
  have hHerm : (density ω Λ).IsHermitian := by
    ext σ τ
    simp only [Matrix.conjTranspose_apply]
    have h1 : (density ω Λ σ σ).im = 0 := by
      have h := hreal (Pi.single σ (1 : ℂ))
      rwa [quad_single] at h
    have h2 : (density ω Λ τ τ).im = 0 := by
      have h := hreal (Pi.single τ (1 : ℂ))
      rwa [quad_single] at h
    have h3 : (density ω Λ σ τ).im + (density ω Λ τ σ).im = 0 := by
      have h := hreal ((1 : ℂ) • Pi.single σ (1 : ℂ) + (1 : ℂ) • Pi.single τ (1 : ℂ))
      rw [quad_comb] at h
      simp only [star_one, one_mul, Complex.add_im, h1, h2, zero_add, add_zero] at h
      exact h
    have h4 : (density ω Λ σ τ).re - (density ω Λ τ σ).re = 0 := by
      have h := hreal ((1 : ℂ) • Pi.single σ (1 : ℂ) + Complex.I • Pi.single τ (1 : ℂ))
      rw [quad_comb] at h
      simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I,
        neg_mul, Complex.I_mul_I, neg_neg, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add,
        h1, h2, add_zero] at h
      linarith
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]; linarith
    · simp only [Complex.star_def, Complex.conj_im]; linarith
  refine ⟨⟨hHerm, fun x => by rw [finsupp_quad_eq_dotProduct]; exact hnonneg x⟩, ?_⟩
  have h1 := density_trace ω Λ 1
  rw [mul_one, map_one, ω.normalized] at h1
  exact h1

/-- States with the same density matrices are equal. -/
theorem state_ext {ω ω' : State d ℓ} (h : ∀ Λ, density ω Λ = density ω' Λ) :
    ω.functional = ω'.functional := by
  ext A
  let φ : QuasiLocal d ℓ →L[ℂ] ℂ := ω.functional - ω'.functional
  have hφ_loc : ∀ (Λ : Finset (Fin d → ℤ)) (B : Observable Λ ℓ), φ (loc Λ B) = 0 := by
    intro Λ B
    change ω.functional (loc Λ B) - ω'.functional (loc Λ B) = 0
    rw [← density_trace, ← density_trace, h Λ, sub_self]
  have hφ_zero : φ A = 0 := by
    by_contra hne
    have hpos : 0 < ‖φ A‖ := norm_pos_iff.mpr hne
    have hC : 0 < ‖φ‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have hε : 0 < ‖φ A‖ / (‖φ‖ + 1) := div_pos hpos hC
    rcases loc_dense A hε with ⟨Λ, B, hAB⟩
    have h1 : φ A = φ (A - loc Λ B) := by
      rw [map_sub, hφ_loc Λ B, sub_zero]
    have h2 : ‖φ A‖ ≤ ‖φ‖ * ‖A - loc Λ B‖ := by
      rw [h1]
      exact ContinuousLinearMap.le_opNorm φ (A - loc Λ B)
    have h3 : ‖φ‖ * ‖A - loc Λ B‖ ≤ (‖φ‖ + 1) * ‖A - loc Λ B‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 : (‖φ‖ + 1) * ‖A - loc Λ B‖ < (‖φ‖ + 1) * (‖φ A‖ / (‖φ‖ + 1)) :=
      mul_lt_mul_of_pos_left hAB hC
    rw [mul_div_cancel₀ _ (ne_of_gt hC)] at h4
    linarith
  exact sub_eq_zero.mp hφ_zero

private lemma single_mul_single {α : Type*} [Fintype α] [DecidableEq α] (a b c e : α) :
    Matrix.single a b (1 : ℂ) * Matrix.single c e (1 : ℂ) =
      if b = c then Matrix.single a e (1 : ℂ) else 0 := by
  ext i j
  simp only [Matrix.mul_apply]
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl, Finset.sum_eq_single b]
    · by_cases hi : a = i
      · subst hi
        by_cases hj : e = j
        · subst hj; simp [Matrix.single_apply]
        · simp [Matrix.single_apply, hj, Ne.symm hj]
      · simp [Matrix.single_apply, hi, Ne.symm hi]
    · intro k _ hk; simp [Matrix.single_apply, hk, Ne.symm hk]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [if_neg hbc, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkb : k = b
    · subst hkb; simp [Matrix.single_apply, hbc, Ne.symm hbc]
    · simp [Matrix.single_apply, hkb, Ne.symm hkb]

private lemma trace_mul_single {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (μ σ : α) :
    (ρ * Matrix.single μ σ (1 : ℂ)).trace = ρ σ μ := by
  change ∑ a, (ρ * Matrix.single μ σ (1 : ℂ)) a a = ρ σ μ
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single σ]
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro b _ hb; simp [hb, Ne.symm hb]
    · intro hμ; exact absurd (Finset.mem_univ μ) hμ
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha, Ne.symm ha]
  · intro hσ; exact absurd (Finset.mem_univ σ) hσ

private lemma sum_single_diag {α : Type*} [Fintype α] [DecidableEq α] :
    (∑ σ : α, Matrix.single σ σ (1 : ℂ)) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst hki; simp [hij, Ne.symm hij]
    · simp [hki, Ne.symm hki]

private lemma tracial_loc_single {Λ : Finset (Fin d → ℤ)}
    (τ : State d ℓ) (hτ : ∀ A B, τ.functional (A * B) = τ.functional (B * A))
    (σ μ : Λ → Fin (ℓ + 1)) :
    τ.functional (loc Λ (Matrix.single σ μ (1 : ℂ))) =
      if σ = μ then (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ)⁻¹ else 0 := by
  let e : (Λ → Fin (ℓ + 1)) → (Λ → Fin (ℓ + 1)) → QuasiLocal d ℓ :=
    fun a b => loc Λ (Matrix.single a b (1 : ℂ))
  have he_mul : ∀ a b c g, e a b * e c g = if b = c then e a g else 0 := by
    intro a b c g
    dsimp only [e]
    rw [← loc_map_mul, single_mul_single]
    split_ifs
    · rfl
    · exact loc_map_zero Λ
  by_cases hσμ : σ = μ
  · subst hσμ
    rw [if_pos rfl]
    have hdiag_eq : ∀ a, τ.functional (e σ σ) = τ.functional (e a a) := by
      intro a
      have h1 : e σ a * e a σ = e σ σ := by rw [he_mul, if_pos rfl]
      have h2 : e a σ * e σ a = e a a := by rw [he_mul, if_pos rfl]
      rw [← h1, hτ, h2]
    have hsum_one : ∑ a : Λ → Fin (ℓ + 1), e a a = 1 := by
      calc ∑ a, e a a = loc Λ (∑ a, Matrix.single a a (1 : ℂ)) := (loc_map_sum Λ _ _).symm
        _ = loc Λ 1 := by rw [sum_single_diag]
        _ = 1 := loc_map_one Λ
    have hcard_ne : (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ) ≠ 0 := by
      haveI : Nonempty (Λ → Fin (ℓ + 1)) := ⟨fun _ => 0⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ) * τ.functional (e σ σ) = 1 := by
      calc (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ) * τ.functional (e σ σ)
          = ∑ _a : Λ → Fin (ℓ + 1), τ.functional (e σ σ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ a : Λ → Fin (ℓ + 1), τ.functional (e a a) :=
              Finset.sum_congr rfl fun a _ => hdiag_eq a
        _ = τ.functional (∑ a, e a a) := (ql_clm_map_sum τ.functional _ _).symm
        _ = τ.functional 1 := by rw [hsum_one]
        _ = 1 := τ.normalized
    calc τ.functional (e σ σ)
        = (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ)⁻¹ *
            ((Fintype.card (Λ → Fin (ℓ + 1)) : ℂ) * τ.functional (e σ σ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
      _ = (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ)⁻¹ := by rw [hsum, mul_one]
  · rw [if_neg hσμ]
    have h1 : e σ σ * e σ μ = e σ μ := by rw [he_mul, if_pos rfl]
    have h2 : e σ μ * e σ σ = 0 := by rw [he_mul, if_neg (Ne.symm hσμ)]
    change τ.functional (e σ μ) = 0
    rw [← h1, hτ, h2, ql_clm_map_zero]

private lemma tracial_loc_eq_trace {Λ : Finset (Fin d → ℤ)}
    (τ : State d ℓ) (hτ : ∀ A B, τ.functional (A * B) = τ.functional (B * A))
    (M : Observable Λ ℓ) :
    τ.functional (loc Λ M) = (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ)⁻¹ * M.trace := by
  rw [clm_loc_eq_sum τ.functional Λ M]
  change ∑ σ, ∑ μ, M σ μ * τ.functional (loc Λ (Matrix.single σ μ (1 : ℂ))) =
    (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ)⁻¹ * ∑ σ, M σ σ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · rw [tracial_loc_single τ hτ σ σ, if_pos rfl, mul_comm]
  · intro μ _ hμ
    rw [tracial_loc_single τ hτ σ μ, if_neg (Ne.symm hμ), mul_zero]
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma psd_eq_zero_of_diag_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hH : A.IsHermitian)
    (hP : ∀ v : α → ℂ, 0 ≤ star v ⬝ᵥ A.mulVec v)
    {i : α} (hi : A i i = 0) (j : α) : A i j = 0 := by
  by_contra hne
  have hjj : 0 ≤ (A j j).re := by
    have h := hP (Pi.single j 1)
    rw [quad_single] at h
    exact h.1
  have hnorm_pos : 0 < (star (A i j) * A i j).re := by
    have h1 : (star (A i j) * A i j).re = (A i j).re * (A i j).re + (A i j).im * (A i j).im := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1]
    by_contra hle
    push_neg at hle
    have hre : (A i j).re = 0 := by
      nlinarith [mul_self_nonneg (A i j).re, mul_self_nonneg (A i j).im]
    have him : (A i j).im = 0 := by
      nlinarith [mul_self_nonneg (A i j).re, mul_self_nonneg (A i j).im]
    exact hne (Complex.ext hre him)
  let r : ℝ := ((A j j).re + 1) / (star (A i j) * A i j).re
  have hr : r * (star (A i j) * A i j).re = (A j j).re + 1 :=
    div_mul_cancel₀ _ (ne_of_gt hnorm_pos)
  let t : ℂ := -(r : ℂ) * A i j
  have hji : A j i = star (A i j) := by
    have := congr_fun (congr_fun hH j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h := (hP (t • Pi.single i 1 + (1 : ℂ) • Pi.single j 1)).1
  rw [quad_comb, hi, hji] at h
  have hrew : star t * t * 0 + star t * 1 * A i j + star (1 : ℂ) * t * star (A i j) +
      star (1 : ℂ) * 1 * A j j =
      (star t * 1 * A i j + star (1 : ℂ) * t * star (A i j)) + A j j := by
    simp only [mul_zero, zero_add, star_one, one_mul]
  have hcalc : (star t * 1 * A i j + star (1 : ℂ) * t * star (A i j)).re =
      -2 * (r * (star (A i j) * A i j).re) := by
    have hst : star t = -(r : ℂ) * star (A i j) := by
      simp [t, star_neg, Complex.star_def]
    have hsum : star t * 1 * A i j + star (1 : ℂ) * t * star (A i j) =
        ((-2 * r : ℝ) : ℂ) * (star (A i j) * A i j) := by
      rw [hst, star_one]
      dsimp only [t]
      push_cast
      ring
    rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hrew, Complex.add_re, hcalc, hr, Complex.zero_re] at h
  linarith

private lemma exists_cholesky_fin : ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ),
    A.IsHermitian → (∀ v : Fin k → ℂ, 0 ≤ star v ⬝ᵥ A.mulVec v) →
    ∃ B : Matrix (Fin k) (Fin k) ℂ, Bᴴ * B = A
  | 0, A, _, _ => ⟨0, by ext i; exact Fin.elim0 i⟩
  | k + 1, A, hH, hP => by
    have ha0 : 0 ≤ A 0 0 := by
      have h := hP (Pi.single 0 1)
      rwa [quad_single] at h
    have ha_re : 0 ≤ (A 0 0).re := ha0.1
    have ha_im : (A 0 0).im = 0 := ha0.2.symm
    have ha_eq : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl ha_im
    by_cases ha_zero : (A 0 0).re = 0
    · have h00 : A 0 0 = 0 := Complex.ext ha_zero ha_im
      have hrow : ∀ j, A 0 j = 0 := fun j => psd_eq_zero_of_diag_zero hH hP h00 j
      have hcol : ∀ i, A i 0 = 0 := fun i => by
        have := congr_fun (congr_fun hH 0) i
        simp [Matrix.conjTranspose_apply, hrow i] at this
        exact this
      let A' : Matrix (Fin k) (Fin k) ℂ := fun i j => A i.succ j.succ
      have hH' : A'.IsHermitian := by
        ext i j
        exact congr_fun (congr_fun hH i.succ) j.succ
      have hP' : ∀ v : Fin k → ℂ, 0 ≤ star v ⬝ᵥ A'.mulVec v := by
        intro v
        let u : Fin (k + 1) → ℂ := Fin.cons 0 v
        have heq : star v ⬝ᵥ A'.mulVec v = star u ⬝ᵥ A.mulVec u := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ, u, A',
            Fin.cons_zero, Fin.cons_succ, star_zero, zero_mul, mul_zero, zero_add]
        rw [heq]
        exact hP u
      rcases exists_cholesky_fin k A' hH' hP' with ⟨B', hB'⟩
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => B' i' j') j) i
      refine ⟨B, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [B, h00]
      · simp [B, hrow]
      · simp [B, hcol]
      · have hsub := congr_fun (congr_fun hB' i') j'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hsub
        simpa [B, A'] using hsub
    · let s : ℝ := Real.sqrt (A 0 0).re
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne ha_re (Ne.symm ha_zero))
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      have hs_sq : (s : ℂ) * (s : ℂ) = A 0 0 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_re, ← ha_eq]
      let w : Fin (k + 1) → ℂ := fun j => (s : ℂ)⁻¹ * A 0 j
      have hw0 : w 0 = (s : ℂ) := by
        dsimp only [w]
        rw [← hs_sq, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
      let S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i j => A i j - star (w i) * w j
      have hS0 : ∀ j, S 0 j = 0 := by
        intro j
        dsimp only [S]
        rw [hw0]
        dsimp only [w]
        have hst : star (s : ℂ) = (s : ℂ) := by simp [Complex.star_def]
        rw [hst, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, sub_self]
      have hSH : S.IsHermitian := by
        ext i j
        have hAij := congr_fun (congr_fun hH i) j
        simp only [Matrix.conjTranspose_apply] at hAij ⊢
        simp only [S, star_sub, star_mul, star_star, hAij, mul_comm]
      have hS0' : ∀ i, S i 0 = 0 := by
        intro i
        have := congr_fun (congr_fun hSH 0) i
        simp [Matrix.conjTranspose_apply, hS0 i] at this
        exact this
      let e0 : Fin (k + 1) → ℂ := Pi.single 0 (1 : ℂ)
      have hSe0 : S.mulVec e0 = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Finset.sum_eq_single 0]
        · simp [e0, hS0' i]
        · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hS0_left : ∀ u : Fin (k + 1) → ℂ,
          star e0 ⬝ᵥ S.mulVec u = 0 := by
        intro u
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single 0]
        · simp [e0, hS0]
        · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hSP : ∀ v : Fin (k + 1) → ℂ, 0 ≤ star v ⬝ᵥ S.mulVec v := by
        intro v
        let c : ℂ := (s : ℂ)⁻¹ * ∑ j, w j * v j
        let v' : Fin (k + 1) → ℂ := v - c • e0
        have hv'_orth : ∑ j, w j * v' j = 0 := by
          calc ∑ j, w j * v' j
              = ∑ j, (w j * v j - c * (w j * e0 j)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            _ = (∑ j, w j * v j) - c * ∑ j, w j * e0 j := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = (∑ j, w j * v j) - c * w 0 := by
                  congr 2
                  rw [Finset.sum_eq_single 0]
                  · simp [e0]
                  · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
                  · intro h0; exact absurd (Finset.mem_univ 0) h0
            _ = 0 := by
                  rw [hw0]
                  dsimp only [c]
                  rw [mul_comm ((s : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hs_ne, mul_one, sub_self]
        have hS_eq_A : star v' ⬝ᵥ S.mulVec v' = star v' ⬝ᵥ A.mulVec v' := by
          have hdiff : star v' ⬝ᵥ S.mulVec v' =
              star v' ⬝ᵥ A.mulVec v' - (∑ i, star (v' i) * star (w i)) * (∑ j, w j * v' j) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
            dsimp only [S]
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hdiff, hv'_orth, mul_zero, sub_zero]
        have hSv' : S.mulVec v' = S.mulVec v := by
          simp only [v', Matrix.mulVec_sub, Matrix.mulVec_smul, hSe0, smul_zero, sub_zero]
        have hS_shift : star v' ⬝ᵥ S.mulVec v' = star v ⬝ᵥ S.mulVec v := by
          rw [hSv']
          simp only [v', star_sub, star_smul, sub_dotProduct, smul_dotProduct,
            hS0_left, smul_zero, sub_zero]
        rw [← hS_shift, hS_eq_A]
        exact hP v'
      let S' : Matrix (Fin k) (Fin k) ℂ := fun i j => S i.succ j.succ
      have hSH' : S'.IsHermitian := by
        ext i j
        exact congr_fun (congr_fun hSH i.succ) j.succ
      have hSP' : ∀ v : Fin k → ℂ, 0 ≤ star v ⬝ᵥ S'.mulVec v := by
        intro v
        let u : Fin (k + 1) → ℂ := Fin.cons 0 v
        have heq : star v ⬝ᵥ S'.mulVec v = star u ⬝ᵥ S.mulVec u := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ]
          simp only [u, S', Fin.cons_zero, Fin.cons_succ, star_zero, zero_mul, mul_zero, zero_add]
        rw [heq]
        exact hSP u
      rcases exists_cholesky_fin k S' hSH' hSP' with ⟨B', hB'⟩
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        fun i j => Fin.cases (w j) (fun i' => Fin.cases 0 (fun j' => B' i' j') j) i
      refine ⟨B, ?_⟩
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · have h0 := hS0 0
        dsimp only [S] at h0
        simp only [B, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
        exact (sub_eq_zero.mp h0).symm
      · have h0 := hS0 j'.succ
        dsimp only [S] at h0
        simp only [B, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
        exact (sub_eq_zero.mp h0).symm
      · have h0 := hS0' i'.succ
        dsimp only [S] at h0
        simp only [B, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
        exact (sub_eq_zero.mp h0).symm
      · have hsub := congr_fun (congr_fun hB' i') j'
        rw [Matrix.mul_apply] at hsub
        simp only [Matrix.conjTranspose_apply] at hsub
        simp only [B, Fin.cases_zero, Fin.cases_succ]
        rw [hsub]
        dsimp only [S', S]
        ring

private lemma exists_conjTranspose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hH : A.IsHermitian)
    (hP : ∀ v : α → ℂ, 0 ≤ star v ⬝ᵥ A.mulVec v) :
    ∃ B : Matrix α α ℂ, Bᴴ * B = A := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ := Matrix.reindex e e A
  have hH' : A'.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    dsimp only [A']
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have h := congr_fun (congr_fun hH (e.symm i)) (e.symm j)
    rwa [Matrix.conjTranspose_apply] at h
  have hP' : ∀ v : Fin (Fintype.card α) → ℂ, 0 ≤ star v ⬝ᵥ A'.mulVec v := by
    intro v
    have heq : star v ⬝ᵥ A'.mulVec v = star (v ∘ e) ⬝ᵥ A.mulVec (v ∘ e) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
      dsimp only [A']
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.symm_apply_apply]
    rw [heq]
    exact hP (v ∘ e)
  rcases exists_cholesky_fin (Fintype.card α) A' hH' hP' with ⟨B', hB'⟩
  refine ⟨Matrix.reindex e.symm e.symm B', ?_⟩
  ext a b
  have h1 := congr_fun (congr_fun hB' (e a)) (e b)
  rw [Matrix.mul_apply] at h1 ⊢
  simp only [Matrix.conjTranspose_apply] at h1 ⊢
  dsimp only [A'] at h1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply] at h1 ⊢
  exact (e.sum_comp fun k => star (B' k (e a)) * B' k (e b)).trans h1

private def qlSandwich (φ : QuasiLocal d ℓ →L[ℂ] ℂ) (B : QuasiLocal d ℓ) :
    QuasiLocal d ℓ →L[ℂ] ℂ :=
  φ.comp (ContinuousLinearMap.mulLeftRight ℂ (QuasiLocal d ℓ) (star B) B)

private lemma qlSandwich_apply (φ : QuasiLocal d ℓ →L[ℂ] ℂ) (B A : QuasiLocal d ℓ) :
    qlSandwich φ B A = φ (star B * A * B) := rfl

private def scaledSandwichState (τ : State d ℓ) (B : QuasiLocal d ℓ) (c : ℝ)
    (hc : 0 ≤ c) (h1 : (c : ℂ) * τ.functional (star B * B) = 1) : State d ℓ where
  functional := (c : ℂ) • qlSandwich τ.functional B
  normalized := by
    change (c : ℂ) * qlSandwich τ.functional B 1 = 1
    rw [qlSandwich_apply, mul_one]
    exact h1
  positive A := by
    have hAB : star B * (star A * A) * B = star (A * B) * (A * B) := by
      simp only [star_mul, mul_assoc]
    have hval : ((c : ℂ) • qlSandwich τ.functional B) (star A * A) =
        (c : ℂ) * τ.functional (star (A * B) * (A * B)) := by
      change (c : ℂ) * qlSandwich τ.functional B (star A * A) = _
      rw [qlSandwich_apply, hAB]
    rw [hval, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hp := τ.positive (A * B)
    refine ⟨?_, ?_⟩
    · rw [hp.1, mul_zero, zero_mul, add_zero]
    · simpa using mul_nonneg hc hp.2

/-- **Every density matrix on a finite set of sites belongs to a state.** -/
theorem exists_state (Λ : Finset (Fin d → ℤ)) {ρ : Observable Λ ℓ} (hρ : Entropy.IsDensity ρ) :
    ∃ ω : State d ℓ, density ω Λ = ρ := by
  rcases exists_tracial_state d ℓ with ⟨τ, hτ⟩
  rcases exists_conjTranspose_mul_self hρ.pos.1 (dotProduct_nonneg_of_posSemidef hρ.pos) with
    ⟨B₀, hB₀⟩
  let C : Observable Λ ℓ := B₀ᴴ
  have hCC : C * Cᴴ = ρ := by
    dsimp only [C]
    rwa [Matrix.conjTranspose_conjTranspose]
  let c : ℝ := (Fintype.card (Λ → Fin (ℓ + 1)) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hc_eq : (c : ℂ) = (Fintype.card (Λ → Fin (ℓ + 1)) : ℂ) := Complex.ofReal_natCast _
  have hD_ne : (c : ℂ) ≠ 0 := by
    haveI : Nonempty (Λ → Fin (ℓ + 1)) := ⟨fun _ => 0⟩
    rw [hc_eq]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnorm : (c : ℂ) * τ.functional (star (loc Λ C) * loc Λ C) = 1 := by
    rw [← loc_map_star, ← loc_map_mul, Matrix.star_eq_conjTranspose,
      tracial_loc_eq_trace τ hτ, ← hc_eq, ← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul,
      Matrix.trace_mul_comm Cᴴ C, hCC, hρ.one]
  refine ⟨scaledSandwichState τ (loc Λ C) c hc hnorm, ?_⟩
  ext σ μ
  change (c : ℂ) * qlSandwich τ.functional (loc Λ C) (loc Λ (Matrix.single μ σ 1)) = ρ σ μ
  rw [qlSandwich_apply, ← loc_map_star, ← loc_map_mul, ← loc_map_mul,
    Matrix.star_eq_conjTranspose, tracial_loc_eq_trace τ hτ, ← hc_eq,
    ← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul,
    Matrix.trace_mul_comm (Cᴴ * Matrix.single μ σ 1) C, ← Matrix.mul_assoc, hCC,
    trace_mul_single]

private lemma atSite_conjTranspose {Λ : Finset (Fin d → ℤ)} (x : Λ)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x Aᴴ = (atSite x A)ᴴ := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  simp only [atSite, Matrix.conjTranspose_apply]
  by_cases h : ∀ y : Λ, y ≠ x → σ y = τ y
  · have h' : ∀ y : Λ, y ≠ x → τ y = σ y := fun y hy => (h y hy).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ y : Λ, y ≠ x → τ y = σ y := fun h' => h fun y hy => (h' y hy).symm
    rw [if_neg h, if_neg h', star_zero]

private lemma loc_atSite_spin3 {Λ : Finset (Fin d → ℤ)} (x : Λ) :
    loc Λ (atSite x (spin3 ℓ)) = spinZ d ℓ x.val := by
  rw [loc_atSite]
  simp only [spinZ, spin3, magneticLevel, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    congr 1
    push_cast
    rfl
  · intro b _ hb; rw [if_neg hb.symm, zero_smul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma loc_atSite_spinRaise {Λ : Finset (Fin d → ℤ)} (x : Λ) :
    loc Λ (atSite x (spinRaise ℓ)) = spinPlus d ℓ x.val := by
  rw [loc_atSite, Finset.sum_comm, Fin.sum_univ_castSucc]
  have hlast : ∑ m : Fin (ℓ + 1),
      spinRaise ℓ m (Fin.last ℓ) • localUnit d ℓ x.val m (Fin.last ℓ) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    have hne : m.val ≠ (Fin.last ℓ).val + 1 := by
      simp only [Fin.val_last]; omega
    have hzero : spinRaise ℓ m (Fin.last ℓ) = 0 := if_neg hne
    rw [hzero, zero_smul]
  rw [hlast, add_zero]
  simp only [spinPlus]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k.succ]
  · have hval : spinRaise ℓ k.succ k.castSucc =
        (Real.sqrt (((ℓ : ℝ) - k.val) * (k.val + 1)) : ℂ) := by
      change (if k.succ.val = k.castSucc.val + 1 then
        (Real.sqrt (((ℓ : ℝ) - k.castSucc.val) * (k.castSucc.val + 1)) : ℂ) else 0) = _
      rw [if_pos (by simp)]
      simp
    rw [hval]
    refine congrArg (fun r : ℝ => (Real.sqrt r : ℂ) • localUnit d ℓ x.val k.succ k.castSucc) ?_
    simp only [magneticLevel, Fin.val_castSucc]
    ring
  · intro m _ hm
    have hne : m.val ≠ k.castSucc.val + 1 := by
      intro heq
      apply hm
      exact Fin.ext (by simp [heq])
    have hzero : spinRaise ℓ m k.castSucc = 0 := if_neg hne
    rw [hzero, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ k.succ) hk

/-- The spin components at one site. -/
theorem loc_spin {Λ : Finset (Fin d → ℤ)} (x : Λ) :
    loc Λ (atSite x (spinMatrix ℓ 0)) = spinX d ℓ x.val ∧
      loc Λ (atSite x (spinMatrix ℓ 1)) = spinY d ℓ x.val ∧
      loc Λ (atSite x (spinMatrix ℓ 2)) = spinZ d ℓ x.val := by
  have hplus := loc_atSite_spinRaise (ℓ := ℓ) (Λ := Λ) x
  have hminus : loc Λ (atSite x (spinRaise ℓ)ᴴ) = spinMinus d ℓ x.val := by
    rw [atSite_conjTranspose, ← Matrix.star_eq_conjTranspose, map_star, hplus, spinMinus]
  have h0 : spinMatrix ℓ 0 = (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ) := by simp [spinMatrix]
  have h1 : spinMatrix ℓ 1 = (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ) := by
    simp [spinMatrix]
  have h2 : spinMatrix ℓ 2 = spin3 ℓ := by simp [spinMatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, atSite_smul, atSite_add, map_smul, map_add, hplus, hminus, spinX]
  · rw [h1, atSite_smul, atSite_sub, map_smul, map_sub, hplus, hminus, spinY]
  · rw [h2]; exact loc_atSite_spin3 (ℓ := ℓ) x

end HeisenbergDyson
