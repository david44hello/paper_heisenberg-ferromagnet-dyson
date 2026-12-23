-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Equilibrium
public import HeisenbergDyson.DynamicsLimit

@[expose] public section

/-!
# The energy per site of the Heisenberg model, and the entropy per site as a limit
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg Filter Topology HeisenbergDyson.Entropy HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The origin and the vectors of the support. -/
def star0 (C : FiniteRangeCoupling d) : Finset (Fin d → ℤ) := insert 0 C.support

/-- **The energy per site**, `β/2 ∑_v J(v) S_0 · S_v`, with the sign of an exponent. -/
def siteEnergy (C : FiniteRangeCoupling d) (β : ℝ) : Observable (star0 C) C.S_twice :=
  ∑ v : star0 C, ((β / 2 * C.J v.val : ℝ) : ℂ) •
    spinDot C.S_twice (⟨0, Finset.mem_insert_self _ _⟩ : star0 C) v

lemma siteEnergy_spinMatrix_hermitian (ℓ : ℕ) (a : Fin 3) :
    (spinMatrix ℓ a).IsHermitian := by
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have ht : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    simp
  unfold Matrix.IsHermitian
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, hs, add_comm (spinRaise ℓ)ᴴ]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ht]
    module
  · change (spin3 ℓ)ᴴ = spin3 ℓ
    rw [spin3, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp

lemma siteEnergy_atSite_hermitian
    {X : Type} [Fintype X] {ℓ : ℕ} (x : X)
    {A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ}
    (hA : A.IsHermitian) : (atSite x A).IsHermitian := by
  change (atSite x A)ᴴ = atSite x A
  ext σ τ
  rw [Matrix.conjTranspose_apply, atSite, atSite]
  have h :
      (∀ y, y ≠ x → τ y = σ y) ↔ ∀ y, y ≠ x → σ y = τ y :=
    forall₂_congr fun _ _ => eq_comm
  rw [apply_ite star, star_zero]
  refine if_congr h ?_ rfl
  rw [← Matrix.conjTranspose_apply, hA.eq]

private lemma siteEnergy_atSite_mul_entry
    {X : Type} [Fintype X] {ℓ : ℕ} {x y : X} (hxy : x ≠ y)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ)
    (σ τ : X → Fin (ℓ + 1)) :
    (atSite x A * atSite y B) σ τ =
      if ∀ z, z ≠ x → z ≠ y → σ z = τ z then
        A (σ x) (τ x) * B (σ y) (τ y)
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  let ρ := Function.update σ x (τ x)
  have hρx : ρ x = τ x := by simp [ρ]
  have hρoff : ∀ z, z ≠ x → ρ z = σ z := by
    intro z hz
    simp [ρ, hz]
  have hleft : ∀ z, z ≠ x → σ z = ρ z := by
    intro z hz
    exact (hρoff z hz).symm
  have hright :
      (∀ z, z ≠ y → ρ z = τ z) ↔
        ∀ z, z ≠ x → z ≠ y → σ z = τ z := by
    constructor
    · intro h z hzx hzy
      exact (hρoff z hzx).symm.trans (h z hzy)
    · intro h z hzy
      by_cases hzx : z = x
      · subst z
        exact hρx
      · exact (hρoff z hzx).trans (h z hzx hzy)
  rw [Finset.sum_eq_single ρ]
  · simp only [atSite, if_pos hleft, hright, hρx, hρoff y hxy.symm]
    split_ifs <;> simp
  · intro η _ hη
    by_cases h₁ : ∀ z, z ≠ x → σ z = η z
    · by_cases h₂ : ∀ z, z ≠ y → η z = τ z
      · exfalso
        apply hη
        funext z
        by_cases hz : z = x
        · subst z
          exact (h₂ x hxy).trans hρx.symm
        · exact (h₁ z hz).symm.trans (hρoff z hz).symm
      · simp only [atSite, if_pos h₁, if_neg h₂, mul_zero]
    · simp only [atSite, if_neg h₁, zero_mul]
  · simp

private lemma siteEnergy_atSite_commute
    {X : Type} [Fintype X] {ℓ : ℕ} {x y : X} (hxy : x ≠ y)
    (A B : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    Commute (atSite x A) (atSite y B) := by
  classical
  change atSite x A * atSite y B = atSite y B * atSite x A
  ext σ τ
  rw [siteEnergy_atSite_mul_entry hxy A B σ τ,
    siteEnergy_atSite_mul_entry hxy.symm B A σ τ]
  have h :
      (∀ z, z ≠ x → z ≠ y → σ z = τ z) ↔
        ∀ z, z ≠ y → z ≠ x → σ z = τ z :=
    ⟨fun h z hzy hzx => h z hzx hzy,
      fun h z hzx hzy => h z hzy hzx⟩
  by_cases hp : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · simp only [if_pos hp, if_pos (h.mp hp), mul_comm]
  · have hq : ¬ ∀ z, z ≠ y → z ≠ x → σ z = τ z :=
      fun hq => hp (h.mpr hq)
    simp only [if_neg hp, if_neg hq]

private lemma siteEnergy_spinDot_hermitian
    {X : Type} [Fintype X] (ℓ : ℕ) (x y : X) :
    (spinDot ℓ x y).IsHermitian := by
  change (spinDot ℓ x y)ᴴ = spinDot ℓ x y
  unfold spinDot
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.conjTranspose_mul,
    (siteEnergy_atSite_hermitian y (siteEnergy_spinMatrix_hermitian ℓ a)).eq,
    (siteEnergy_atSite_hermitian x (siteEnergy_spinMatrix_hermitian ℓ a)).eq]
  by_cases hxy : x = y
  · subst y
    rfl
  · exact (siteEnergy_atSite_commute hxy (spinMatrix ℓ a) (spinMatrix ℓ a)).eq.symm

theorem siteEnergy_hermitian (C : FiniteRangeCoupling d) (β : ℝ) :
    (siteEnergy C β).IsHermitian := by
  change (siteEnergy C β)ᴴ = siteEnergy C β
  unfold siteEnergy
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.conjTranspose_smul,
    (siteEnergy_spinDot_hermitian C.S_twice
      (⟨0, Finset.mem_insert_self _ _⟩ : star0 C) v).eq]
  simp

/-! ### Torus sum of the site energy -/

lemma placed_sum_siteEnergy {Y X : Type} [Fintype Y] [Fintype X] {ι : Type*} {ℓ : ℕ}
    (f : Y → X) (s : Finset ι) (A : ι → Observable Y ℓ) :
    placed f (∑ i ∈ s, A i) = ∑ i ∈ s, placed f (A i) := by
  ext σ τ
  simp only [placed, Matrix.sum_apply]
  split_ifs <;> simp

lemma placed_smul_siteEnergy {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    (f : Y → X) (c : ℂ) (A : Observable Y ℓ) :
    placed f (c • A) = c • placed f A := by
  ext σ τ
  simp only [placed, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma placed_atSite {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    {ι : Y → X} (hι : Function.Injective ι) (y : Y)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    placed ι (atSite y A) = atSite (ι y) A := by
  ext σ τ
  simp only [placed, atSite, Function.comp_apply]
  by_cases h : ∀ x : X, x ≠ ι y → σ x = τ x
  · have h1 : ∀ x, x ∉ Set.range ι → σ x = τ x := fun x hx =>
      h x (fun hxy => hx ⟨y, hxy.symm⟩)
    have h2 : ∀ z, z ≠ y → σ (ι z) = τ (ι z) := fun z hz =>
      h (ι z) (hι.ne hz)
    rw [if_pos h, if_pos h1, if_pos h2]
  · rw [if_neg h]
    by_cases h1 : ∀ x, x ∉ Set.range ι → σ x = τ x
    · rw [if_pos h1]
      by_cases h2 : ∀ z, z ≠ y → σ (ι z) = τ (ι z)
      · exfalso
        apply h
        intro x hx
        by_cases hxr : x ∈ Set.range ι
        · rcases hxr with ⟨z, rfl⟩
          exact h2 z (fun hzy => hx (congrArg ι hzy))
        · exact h1 x hxr
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma placed_mul {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    {ι : Y → X} (hι : Function.Injective ι) (A B : Observable Y ℓ) :
    placed ι (A * B) = placed ι A * placed ι B := by
  ext σ τ
  rw [placed, Matrix.mul_apply]
  by_cases hστ : ∀ x, x ∉ Set.range ι → σ x = τ x
  · rw [if_pos hστ, Matrix.mul_apply]
    let extη : (Y → Fin (ℓ + 1)) → (X → Fin (ℓ + 1)) :=
      fun μ x => if hx : ∃ y, ι y = x then μ hx.choose else σ x
    have hext_comp : ∀ μ, extη μ ∘ ι = μ := by
      intro μ
      funext y
      have hx : ∃ y', ι y' = ι y := ⟨y, rfl⟩
      simp only [Function.comp_apply, extη, dif_pos hx]
      exact congrArg μ (hι hx.choose_spec)
    have hext_off : ∀ μ x, x ∉ Set.range ι → σ x = extη μ x := by
      intro μ x hx
      have hnx : ¬ ∃ y, ι y = x := by simpa [Set.mem_range] using hx
      simp only [extη, dif_neg hnx]
    let t : Finset (X → Fin (ℓ + 1)) :=
      Finset.univ.filter fun η => ∀ x, x ∉ Set.range ι → σ x = η x
    have hsub : ∑ η ∈ t, placed ι A σ η * placed ι B η τ =
        ∑ η : X → Fin (ℓ + 1), placed ι A σ η * placed ι B η τ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro η _ hη
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hη
      simp only [placed, if_neg hη, zero_mul]
    rw [← hsub]
    refine Finset.sum_nbij extη ?_ ?_ ?_ ?_
    · intro μ _
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hext_off μ
    · intro μ₁ _ μ₂ _ h
      rw [← hext_comp μ₁, ← hext_comp μ₂, h]
    · intro η hη
      simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_univ, true_and] at hη
      refine ⟨η ∘ ι, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext x
      by_cases hx : ∃ y, ι y = x
      · simp only [extη, dif_pos hx, Function.comp_apply, hx.choose_spec]
      · simp only [extη, dif_neg hx]
        exact hη x (by simpa [Set.mem_range] using hx)
    · intro μ _
      have h1 : ∀ x, x ∉ Set.range ι → σ x = extη μ x := hext_off μ
      have h2 : ∀ x, x ∉ Set.range ι → extη μ x = τ x := fun x hx =>
        (h1 x hx).symm.trans (hστ x hx)
      simp only [placed, if_pos h1, if_pos h2, hext_comp]
  · rw [if_neg hστ]
    symm
    apply Finset.sum_eq_zero
    intro η _
    by_cases h1 : ∀ x, x ∉ Set.range ι → σ x = η x
    · have h2 : ¬ ∀ x, x ∉ Set.range ι → η x = τ x := fun h2 =>
        hστ fun x hx => (h1 x hx).trans (h2 x hx)
      simp only [placed, if_pos h1, if_neg h2, mul_zero]
    · simp only [placed, if_neg h1, zero_mul]

lemma placed_spinDot {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    {ι : Y → X} (hι : Function.Injective ι) (y₁ y₂ : Y) :
    placed ι (spinDot ℓ y₁ y₂) = spinDot ℓ (ι y₁) (ι y₂) := by
  unfold spinDot
  rw [placed_sum_siteEnergy]
  apply Finset.sum_congr rfl
  intro a _
  rw [placed_mul hι, placed_atSite hι, placed_atSite hι]

private lemma coord_natAbs_le_range (C : FiniteRangeCoupling d) {v : Fin d → ℤ}
    (hv : v ∈ star0 C) (j : Fin d) : (v j).natAbs ≤ C.range := by
  rcases Finset.mem_insert.mp hv with rfl | hsupp
  · simp
  · exact le_trans (Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun u => Finset.univ.sup fun i => (u i).natAbs) hsupp)

private lemma onTorus_injective (C : FiniteRangeCoupling d) {L : ℕ}
    (hL : 2 * C.range < L) (x : TorusSite d L) :
    Function.Injective (onTorus (Δ := star0 C) L x) := by
  intro y z hyz
  apply Subtype.ext
  funext j
  have hadd : (fun i => (y.val i : ZMod L)) = (fun i => (z.val i : ZMod L)) :=
    add_left_cancel hyz
  have hj : (y.val j : ZMod L) = (z.val j : ZMod L) := congr_fun hadd j
  have hsub : ((y.val j - z.val j : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact hj
  have hdvd : (L : ℤ) ∣ y.val j - z.val j :=
    (CharP.intCast_eq_zero_iff (ZMod L) L (y.val j - z.val j)).mp hsub
  rcases hdvd with ⟨k, hk⟩
  have hy : (y.val j).natAbs ≤ C.range := coord_natAbs_le_range C y.property j
  have hz : (z.val j).natAbs ≤ C.range := coord_natAbs_le_range C z.property j
  have hyb : -(C.range : ℤ) ≤ y.val j ∧ y.val j ≤ (C.range : ℤ) := by
    cases Int.natAbs_eq (y.val j) <;> omega
  have hzb : -(C.range : ℤ) ≤ z.val j ∧ z.val j ≤ (C.range : ℤ) := by
    cases Int.natAbs_eq (z.val j) <;> omega
  have hLz : 2 * (C.range : ℤ) < (L : ℤ) := by omega
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have : k ≤ -1 := by omega
    nlinarith
  · omega
  · have : 1 ≤ k := by omega
    nlinarith

private lemma zero_not_mem_support (C : FiniteRangeCoupling d) :
    (0 : Fin d → ℤ) ∉ C.support := by
  intro h0
  have := (C.hJ_support 0).mp h0
  rw [C.hJ_zero] at this
  exact lt_irrefl 0 this

/-- On large tori the sum of the translates of the energy per site is `-β H`. -/
theorem torusSum_siteEnergy (C : FiniteRangeCoupling d) (β : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      torusSum L (siteEnergy C β) = (-(β : ℂ)) • torusHamiltonian C L := by
  filter_upwards [Filter.eventually_gt_atTop (2 * C.range)] with L hL
  intro _
  unfold torusSum torusHamiltonian
  rw [smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hinj : Function.Injective (onTorus (Δ := star0 C) L x) :=
    onTorus_injective C hL x
  rw [siteEnergy, placed_sum_siteEnergy]
  have hterm : ∀ v : star0 C,
      placed (onTorus L x) (((β / 2 * C.J v.val : ℝ) : ℂ) •
        spinDot C.S_twice (⟨0, Finset.mem_insert_self _ _⟩ : star0 C) v) =
      ((β / 2 * C.J v.val : ℝ) : ℂ) •
        spinDot C.S_twice x (x + fun j => (v.val j : ZMod L)) := by
    intro v
    rw [placed_smul_siteEnergy, placed_spinDot hinj]
    have h0 : onTorus L x (⟨0, Finset.mem_insert_self _ _⟩ : star0 C) = x := by
      funext j
      simp [onTorus]
    rw [h0]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (star0 C) (fun v =>
    ((β / 2 * C.J v : ℝ) : ℂ) • spinDot C.S_twice x (x + fun j => (v j : ZMod L)))]
  rw [star0, Finset.sum_insert (zero_not_mem_support C), C.hJ_zero]
  simp only [mul_zero, Complex.ofReal_zero, zero_smul, zero_add]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-! ### Mean energy per site of the free cubes -/

private lemma state_map_add {ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A + B) = ω.functional A + ω.functional B := by
  have h := ω.functional.toLinearMap.map_add' A B
  change ω.functional _ = ω.functional A + ω.functional B at h
  exact (congrArg ω.functional (Subtype.ext rfl)).trans h

private lemma state_map_smul {ℓ : ℕ} (ω : State d ℓ) (c : ℂ) (A : QuasiLocal d ℓ) :
    ω.functional (c • A) = c * ω.functional A := by
  have h := ω.functional.toLinearMap.map_smul' c A
  rw [RingHom.id_apply, smul_eq_mul] at h
  change ω.functional _ = c * ω.functional A at h
  exact (congrArg ω.functional (Subtype.ext rfl)).trans h

private lemma state_map_zero {ℓ : ℕ} (ω : State d ℓ) :
    ω.functional 0 = 0 := by
  have h := state_map_add ω 0 0
  have h0 : (0 : QuasiLocal d ℓ) + 0 = 0 := Subtype.ext (add_zero _)
  rw [h0] at h
  exact add_left_cancel (h.symm.trans (add_zero (ω.functional 0)).symm)

private lemma state_map_sum {ι : Type*} {ℓ : ℕ} (ω : State d ℓ)
    (s : Finset ι) (f : ι → QuasiLocal d ℓ) :
    ω.functional (∑ i ∈ s, f i) = ∑ i ∈ s, ω.functional (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, state_map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, state_map_add, ih]

private lemma loc_spinDot {ℓ : ℕ} {Λ : Finset (Fin d → ℤ)} (x y : Λ) :
    loc Λ (spinDot ℓ x y) = bond d ℓ x.val y.val := by
  have hsd : spinDot ℓ x y =
      atSite x (spinMatrix ℓ 0) * atSite y (spinMatrix ℓ 0) +
      atSite x (spinMatrix ℓ 1) * atSite y (spinMatrix ℓ 1) +
      atSite x (spinMatrix ℓ 2) * atSite y (spinMatrix ℓ 2) := by
    unfold spinDot
    rw [Fin.sum_univ_three]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.mul_apply]
    have hsum : ∀ {I₁ I₂ : Fintype (↥Λ → Fin (ℓ + 1))} (f : (↥Λ → Fin (ℓ + 1)) → ℂ),
        Finset.sum (@Finset.univ _ I₁) f = Finset.sum (@Finset.univ _ I₂) f :=
      fun {I₁ I₂} f => by
        have hu : @Finset.univ _ I₁ = @Finset.univ _ I₂ := by ext k; simp
        rw [hu]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hsum _) (hsum _)) (hsum _)
  have hmul : ∀ A B : Observable Λ ℓ, loc Λ (A * B) = loc Λ A * loc Λ B :=
    fun A B => map_mul (loc Λ) A B
  rw [hsd, map_add, map_add, hmul, hmul, hmul]
  have hx := loc_spin (ℓ := ℓ) x
  have hy := loc_spin (ℓ := ℓ) y
  unfold bond
  rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

private lemma energy_siteEnergy_eq (C : FiniteRangeCoupling d) (β : ℝ)
    (ω : State d C.S_twice) :
    energy (siteEnergy C β) ω =
      ∑ v ∈ C.support, (β / 2 * C.J v) * (ω.functional (bond d C.S_twice 0 v)).re := by
  unfold energy siteEnergy
  rw [map_sum, state_map_sum, Complex.re_sum]
  have hterm : ∀ v : star0 C,
      (ω.functional (loc (star0 C) (((β / 2 * C.J v.val : ℝ) : ℂ) •
        spinDot C.S_twice (⟨0, Finset.mem_insert_self _ _⟩ : star0 C) v))).re =
      (β / 2 * C.J v.val) * (ω.functional (bond d C.S_twice 0 v.val)).re := by
    intro v
    rw [map_smul, state_map_smul, loc_spinDot]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (star0 C) (fun v =>
    (β / 2 * C.J v) * (ω.functional (bond d C.S_twice 0 v)).re)]
  rw [star0, Finset.sum_insert (zero_not_mem_support C), C.hJ_zero]
  simp

private lemma state_bond_translate {ℓ : ℕ} {ω : State d ℓ}
    (hω : TranslationInvariant ω) (x y : Fin d → ℤ) :
    ω.functional (bond d ℓ x y) = ω.functional (bond d ℓ 0 (y - x)) := by
  have h : translation d ℓ x (bond d ℓ 0 (y - x)) = bond d ℓ x y := by
    rw [translation_bond, add_zero, show x + (y - x) = y by abel]
  rw [← h, hω x]

private lemma neg_beta_localHamiltonian_re (C : FiniteRangeCoupling d) (β : ℝ)
    {ω : State d C.S_twice} (hω : TranslationInvariant ω) (Λ : Finset (Fin d → ℤ)) :
    -β * (ω.functional (localHamiltonian C Λ)).re =
      ∑ v ∈ C.support,
        ((Λ.filter fun x => x + v ∈ Λ).card : ℝ) *
          ((β / 2 * C.J v) * (ω.functional (bond d C.S_twice 0 v)).re) := by
  rw [localHamiltonian_eq_bond C Λ, state_map_smul, state_map_sum]
  have hhalf : ((-(1 / 2 : ℂ)) * ∑ x ∈ Λ, ω.functional (∑ y ∈ Λ, (C.J (y - x) : ℂ) •
      bond d C.S_twice x y)).re =
      -(1 / 2 : ℝ) * (∑ x ∈ Λ, ω.functional (∑ y ∈ Λ, (C.J (y - x) : ℂ) •
        bond d C.S_twice x y)).re := by
    have : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [this]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hhalf]
  have hcoeff : -β * (-(1 / 2 : ℝ) * (∑ x ∈ Λ, ω.functional (∑ y ∈ Λ, (C.J (y - x) : ℂ) •
      bond d C.S_twice x y)).re) =
      ∑ x ∈ Λ, ∑ y ∈ Λ, (β / 2 * C.J (y - x)) *
        (ω.functional (bond d C.S_twice 0 (y - x))).re := by
    rw [← mul_assoc, show -β * -(1 / 2 : ℝ) = β / 2 by ring, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [state_map_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [state_map_smul, state_bond_translate hω x y]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hcoeff]
  let f : (Fin d → ℤ) → ℝ := fun v =>
    (β / 2 * C.J v) * (ω.functional (bond d C.S_twice 0 v)).re
  change ∑ x ∈ Λ, ∑ y ∈ Λ, f (y - x) =
    ∑ v ∈ C.support, ((Λ.filter fun x => x + v ∈ Λ).card : ℝ) * f v
  have hrhs : ∑ v ∈ C.support, ((Λ.filter fun x => x + v ∈ Λ).card : ℝ) * f v =
      ∑ x ∈ Λ, ∑ v ∈ C.support, if x + v ∈ Λ then f v else 0 := by
    calc ∑ v ∈ C.support, ((Λ.filter fun x => x + v ∈ Λ).card : ℝ) * f v
        = ∑ v ∈ C.support, ∑ _x ∈ Λ.filter (fun x => x + v ∈ Λ), f v := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ v ∈ C.support, ∑ x ∈ Λ, if x + v ∈ Λ then f v else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_filter]
      _ = ∑ x ∈ Λ, ∑ v ∈ C.support, if x + v ∈ Λ then f v else 0 := Finset.sum_comm
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  have hlhs : ∑ y ∈ Λ, f (y - x) = ∑ y ∈ Λ.filter (fun y => y - x ∈ C.support), f (y - x) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro y hy hynot
    simp only [Finset.mem_filter, hy, true_and] at hynot
    simp only [f, coupling_eq_zero C hynot, mul_zero, zero_mul]
  rw [hlhs]
  refine Finset.sum_nbij' (fun y => y - x) (fun v => x + v) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.2, by simpa [show x + (y - x) = y by abel] using hy.1⟩
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.2, by simpa [show x + v - x = v by abel] using hv.1⟩
  · intro y _; abel
  · intro v _; abel
  · intro y _; rfl

private lemma corner_shift_card (v : Fin d → ℤ) (n : ℕ) :
    ((corner d n).filter fun x => x + v ∈ corner d n).card =
      ∏ j : Fin d, (Finset.Icc (max 0 (-v j)) (min (n : ℤ) ((n : ℤ) - v j))).card := by
  have hset : ((corner d n).filter fun x => x + v ∈ corner d n) =
      Fintype.piFinset fun j : Fin d =>
        Finset.Icc (max 0 (-v j)) (min (n : ℤ) ((n : ℤ) - v j)) := by
    ext x
    simp only [Finset.mem_filter, corner, Fintype.mem_piFinset, Finset.mem_Icc,
      Pi.add_apply]
    constructor
    · rintro ⟨h1, h2⟩ j
      have := h1 j
      have := h2 j
      omega
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := h j; omega
      · have := h j; omega
  rw [hset, Fintype.card_piFinset]

private lemma shift_Icc_card (a : ℤ) {n : ℕ} (hn : a.natAbs ≤ n) :
    (Finset.Icc (max 0 (-a)) (min (n : ℤ) ((n : ℤ) - a))).card = n + 1 - a.natAbs := by
  rw [Int.card_Icc]
  have hdiff : min (n : ℤ) ((n : ℤ) - a) + 1 - max 0 (-a) = ((n + 1 - a.natAbs : ℕ) : ℤ) := by
    rcases Int.natAbs_eq a with h | h <;> omega
  rw [hdiff]
  simp

private lemma corner_shift_ratio_tendsto (v : Fin d → ℤ) :
    Tendsto (fun n : ℕ =>
      (((corner d n).filter fun x => x + v ∈ corner d n).card : ℝ) / ((n : ℝ) + 1) ^ d)
      atTop (𝓝 1) := by
  let M : ℕ := Finset.univ.sup fun j : Fin d => (v j).natAbs
  have hprod : Tendsto (fun n : ℕ =>
      ∏ j : Fin d, (1 - ((v j).natAbs : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _j : Fin d, (1 : ℝ) := by simp
    rw [h1]
    refine tendsto_finset_prod Finset.univ fun j _ => ?_
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hdiv : Tendsto (fun n : ℕ => ((v j).natAbs : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul ((v j).natAbs : ℝ)
    simpa using tendsto_const_nhds.sub hdiv
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop M] with n hn
  rw [corner_shift_card, Nat.cast_prod]
  have hden : ((n : ℝ) + 1) ^ d = ∏ _j : Fin d, ((n : ℝ) + 1) := by simp
  rw [hden, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hj : (v j).natAbs ≤ n :=
    le_trans (Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ j)) hn
  rw [shift_Icc_card (v j) hj, Nat.cast_sub (by omega : (v j).natAbs ≤ n + 1)]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [sub_div, div_self hpos]

/-- The mean energy per site of the free cubes in a translation-invariant state. -/
theorem energy_corner (C : FiniteRangeCoupling d) (β : ℝ) {ω : State d C.S_twice}
    (hω : TranslationInvariant ω) :
    Tendsto (fun n : ℕ => -β * (ω.functional (localHamiltonian C (corner d n))).re / ((n : ℝ) + 1) ^ d)
      atTop (𝓝 (energy (siteEnergy C β) ω)) := by
  rw [energy_siteEnergy_eq]
  have heq : (fun n : ℕ => -β * (ω.functional (localHamiltonian C (corner d n))).re / ((n : ℝ) + 1) ^ d) =
      fun n : ℕ => ∑ v ∈ C.support,
        ((((corner d n).filter fun x => x + v ∈ corner d n).card : ℝ) / ((n : ℝ) + 1) ^ d) *
          ((β / 2 * C.J v) * (ω.functional (bond d C.S_twice 0 v)).re) := by
    funext n
    rw [neg_beta_localHamiltonian_re C β hω (corner d n), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [heq]
  refine tendsto_finset_sum C.support fun v _ => ?_
  simpa using (corner_shift_ratio_tendsto v).mul_const
    ((β / 2 * C.J v) * (ω.functional (bond d C.S_twice 0 v)).re)

/-! ### Entropy per site as a limit -/

private lemma density_reindex_site {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n)
    {ρ : Matrix m m ℂ} (hρ : Entropy.IsDensity ρ) :
    Entropy.IsDensity (Matrix.reindex e e ρ) where
  pos := by
    rw [Matrix.reindex_apply]
    exact hρ.pos.submatrix e.symm
  one := by
    rw [← hρ.one]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun i => ρ i i)

private def unionConfigEquiv {ℓ : ℕ} {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (hdisj : Disjoint Λ₁ Λ₂) :
    (↥(Λ₁ ∪ Λ₂) → Fin (ℓ + 1)) ≃ ((↥Λ₁ → Fin (ℓ + 1)) × (↥Λ₂ → Fin (ℓ + 1))) where
  toFun σ :=
    (fun x => σ ⟨x.val, Finset.mem_union_left Λ₂ x.property⟩,
     fun y => σ ⟨y.val, Finset.mem_union_right Λ₁ y.property⟩)
  invFun p z :=
    if hz : z.val ∈ Λ₁ then p.1 ⟨z.val, hz⟩
    else p.2 ⟨z.val, (Finset.mem_union.mp z.property).resolve_left hz⟩
  left_inv σ := by
    funext z
    by_cases hz : z.val ∈ Λ₁ <;> simp [hz]
  right_inv p := by
    apply Prod.ext
    · funext x
      simp [x.property]
    · funext y
      have hy : y.val ∉ Λ₁ := Finset.disjoint_right.mp hdisj y.property
      simp [hy]

private lemma fstMarginal_density_union {ℓ : ℕ} (ω : State d ℓ)
    {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (hdisj : Disjoint Λ₁ Λ₂) :
    fstMarginal (Matrix.reindex (unionConfigEquiv hdisj) (unionConfigEquiv hdisj)
      (density ω (Λ₁ ∪ Λ₂))) = density ω Λ₁ := by
  set e := unionConfigEquiv (ℓ := ℓ) hdisj
  ext σ₁ τ₁
  simp only [fstMarginal, Matrix.reindex_apply, Matrix.submatrix_apply, density]
  rw [← state_map_sum ω, ← map_sum (loc (Λ₁ ∪ Λ₂))]
  have hmat : (∑ k : ↥Λ₂ → Fin (ℓ + 1),
      Matrix.single (e.symm (τ₁, k)) (e.symm (σ₁, k)) (1 : ℂ)) =
      widen Finset.subset_union_left (Matrix.single τ₁ σ₁ 1) := by
    ext σ τ
    rw [Matrix.sum_apply, widen]
    have hcond : (∀ y : ↥(Λ₁ ∪ Λ₂), y.val ∉ Λ₁ → σ y = τ y) ↔ (e σ).2 = (e τ).2 := by
      constructor
      · intro h
        funext y
        exact h ⟨y.val, Finset.mem_union_right Λ₁ y.property⟩
          (Finset.disjoint_right.mp hdisj y.property)
      · intro h y hy
        have hy2 : y.val ∈ Λ₂ := (Finset.mem_union.mp y.property).resolve_left hy
        exact congr_fun h ⟨y.val, hy2⟩
    by_cases h2 : (e σ).2 = (e τ).2
    · rw [if_pos (hcond.mpr h2)]
      rw [Finset.sum_eq_single (e σ).2]
      · change Matrix.single (e.symm (τ₁, (e σ).2)) (e.symm (σ₁, (e σ).2)) (1 : ℂ) σ τ =
          Matrix.single τ₁ σ₁ 1 (e σ).1 (e τ).1
        by_cases hσ1 : τ₁ = (e σ).1
        · by_cases hτ1 : σ₁ = (e τ).1
          · have hσ : e.symm (τ₁, (e σ).2) = σ := by
              apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext hσ1 rfl
            have hτ : e.symm (σ₁, (e σ).2) = τ := by
              apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext hτ1 h2
            rw [hσ, hτ, hσ1, hτ1]
            simp [Matrix.single_apply]
          · have hτ : e.symm (σ₁, (e σ).2) ≠ τ := by
              intro h; have h' := congrArg (fun p => (e p).1) h
              rw [e.apply_symm_apply] at h'; exact hτ1 h'
            simp [Matrix.single_apply, hτ, hτ.symm, hτ1, Ne.symm hτ1]
        · have hσ : e.symm (τ₁, (e σ).2) ≠ σ := by
            intro h; have h' := congrArg (fun p => (e p).1) h
            rw [e.apply_symm_apply] at h'; exact hσ1 h'
          simp [Matrix.single_apply, hσ, hσ.symm, hσ1, Ne.symm hσ1]
      · intro k _ hk
        have hne : e.symm (τ₁, k) ≠ σ := by
          intro h; have h' := congrArg (fun p => (e p).2) h
          rw [e.apply_symm_apply] at h'; exact hk h'
        simp [Matrix.single_apply, hne, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (fun h => h2 (hcond.mp h))]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = (e σ).2
      · subst k
        have hne : e.symm (σ₁, (e σ).2) ≠ τ := by
          intro h; have h' := congrArg (fun p => (e p).2) h
          rw [e.apply_symm_apply] at h'; exact h2 h'
        simp [Matrix.single_apply, hne, hne.symm]
      · have hne : e.symm (τ₁, k) ≠ σ := by
          intro h; have h' := congrArg (fun p => (e p).2) h
          rw [e.apply_symm_apply] at h'; exact hk h'
        simp [Matrix.single_apply, hne, hne.symm]
  rw [hmat, loc_widen]

private lemma sndMarginal_density_union {ℓ : ℕ} (ω : State d ℓ)
    {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (hdisj : Disjoint Λ₁ Λ₂) :
    sndMarginal (Matrix.reindex (unionConfigEquiv hdisj) (unionConfigEquiv hdisj)
      (density ω (Λ₁ ∪ Λ₂))) = density ω Λ₂ := by
  set e := unionConfigEquiv (ℓ := ℓ) hdisj
  ext σ₂ τ₂
  simp only [sndMarginal, Matrix.reindex_apply, Matrix.submatrix_apply, density]
  rw [← state_map_sum ω, ← map_sum (loc (Λ₁ ∪ Λ₂))]
  have hmat : (∑ k : ↥Λ₁ → Fin (ℓ + 1),
      Matrix.single (e.symm (k, τ₂)) (e.symm (k, σ₂)) (1 : ℂ)) =
      widen Finset.subset_union_right (Matrix.single τ₂ σ₂ 1) := by
    ext σ τ
    rw [Matrix.sum_apply, widen]
    have hcond : (∀ y : ↥(Λ₁ ∪ Λ₂), y.val ∉ Λ₂ → σ y = τ y) ↔ (e σ).1 = (e τ).1 := by
      constructor
      · intro h
        funext x
        exact h ⟨x.val, Finset.mem_union_left Λ₂ x.property⟩
          (Finset.disjoint_left.mp hdisj x.property)
      · intro h y hy
        have hy1 : y.val ∈ Λ₁ := (Finset.mem_union.mp y.property).resolve_right hy
        exact congr_fun h ⟨y.val, hy1⟩
    by_cases h1 : (e σ).1 = (e τ).1
    · rw [if_pos (hcond.mpr h1)]
      rw [Finset.sum_eq_single (e σ).1]
      · change Matrix.single (e.symm ((e σ).1, τ₂)) (e.symm ((e σ).1, σ₂)) (1 : ℂ) σ τ =
          Matrix.single τ₂ σ₂ 1 (e σ).2 (e τ).2
        by_cases hσ2 : τ₂ = (e σ).2
        · by_cases hτ2 : σ₂ = (e τ).2
          · have hσ : e.symm ((e σ).1, τ₂) = σ := by
              apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext rfl hσ2
            have hτ : e.symm ((e σ).1, σ₂) = τ := by
              apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext h1 hτ2
            rw [hσ, hτ, hσ2, hτ2]
            simp [Matrix.single_apply]
          · have hτ : e.symm ((e σ).1, σ₂) ≠ τ := by
              intro h; have h' := congrArg (fun p => (e p).2) h
              rw [e.apply_symm_apply] at h'; exact hτ2 h'
            simp [Matrix.single_apply, hτ, hτ.symm, hτ2, Ne.symm hτ2]
        · have hσ : e.symm ((e σ).1, τ₂) ≠ σ := by
            intro h; have h' := congrArg (fun p => (e p).2) h
            rw [e.apply_symm_apply] at h'; exact hσ2 h'
          simp [Matrix.single_apply, hσ, hσ.symm, hσ2, Ne.symm hσ2]
      · intro k _ hk
        have hne : e.symm (k, τ₂) ≠ σ := by
          intro h; have h' := congrArg (fun p => (e p).1) h
          rw [e.apply_symm_apply] at h'; exact hk h'
        simp [Matrix.single_apply, hne, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (fun h => h1 (hcond.mp h))]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = (e σ).1
      · subst k
        have hne : e.symm ((e σ).1, σ₂) ≠ τ := by
          intro h; have h' := congrArg (fun p => (e p).1) h
          rw [e.apply_symm_apply] at h'; exact h1 h'
        simp [Matrix.single_apply, hne, hne.symm]
      · have hne : e.symm (k, τ₂) ≠ σ := by
          intro h; have h' := congrArg (fun p => (e p).1) h
          rw [e.apply_symm_apply] at h'; exact hk h'
        simp [Matrix.single_apply, hne, hne.symm]
  rw [hmat, loc_widen]

private lemma entropy_union_le {ℓ : ℕ} (ω : State d ℓ)
    {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (hdisj : Disjoint Λ₁ Λ₂) :
    entropy (density ω (Λ₁ ∪ Λ₂)) ≤ entropy (density ω Λ₁) + entropy (density ω Λ₂) := by
  let e := unionConfigEquiv (ℓ := ℓ) hdisj
  rw [← entropy_reindex e (density ω (Λ₁ ∪ Λ₂))]
  have hρ : Entropy.IsDensity (Matrix.reindex e e (density ω (Λ₁ ∪ Λ₂))) :=
    density_reindex_site e (density_isDensity ω (Λ₁ ∪ Λ₂))
  calc entropy (Matrix.reindex e e (density ω (Λ₁ ∪ Λ₂)))
      ≤ entropy (fstMarginal (Matrix.reindex e e (density ω (Λ₁ ∪ Λ₂)))) +
        entropy (sndMarginal (Matrix.reindex e e (density ω (Λ₁ ∪ Λ₂)))) :=
          entropy_subadditive hρ
    _ = entropy (density ω Λ₁) + entropy (density ω Λ₂) := by
          rw [fstMarginal_density_union ω hdisj, sndMarginal_density_union ω hdisj]

private lemma entropy_density_le_card_mul_log {ℓ : ℕ} (ω : State d ℓ)
    (Λ : Finset (Fin d → ℤ)) :
    entropy (density ω Λ) ≤ (Λ.card : ℝ) * Real.log ((ℓ : ℝ) + 1) := by
  have h := entropy_le_log_card (density_isDensity ω Λ)
  have hcard : (Fintype.card (↥Λ → Fin (ℓ + 1)) : ℝ) = ((ℓ : ℝ) + 1) ^ Λ.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rfl
  rw [hcard, Real.log_pow] at h
  exact h

private lemma entropy_biUnion_le {ℓ : ℕ} {ι : Type*} (ω : State d ℓ)
    (s : Finset ι) (F : ι → Finset (Fin d → ℤ))
    (hdisj : (s : Set ι).PairwiseDisjoint F) :
    entropy (density ω (s.biUnion F)) ≤ ∑ i ∈ s, entropy (density ω (F i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty]
    have h := entropy_density_le_card_mul_log ω ∅
    rw [Finset.card_empty, Nat.cast_zero, zero_mul] at h
    exact h
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hda : Disjoint (F a) (s.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
        (fun hab => ha (hab ▸ hb))
    have hds : (s : Set ι).PairwiseDisjoint F :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    exact (entropy_union_le ω hda).trans (add_le_add le_rfl (ih hds))

private def moveSiteEquiv (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) :
    ↥Λ ≃ ↥(Λ.map (addLeftEmbedding x)) where
  toFun y := ⟨x + y.val, Finset.mem_map_of_mem (addLeftEmbedding x) y.property⟩
  invFun z := ⟨z.val - x, by
    rcases Finset.mem_map.mp z.property with ⟨a, ha, hax⟩
    change x + a = z.val at hax
    have : z.val - x = a := by rw [← hax]; abel
    rw [this]
    exact ha⟩
  left_inv y := Subtype.ext (by change x + y.val - x = y.val; abel)
  right_inv z := Subtype.ext (by change x + (z.val - x) = z.val; abel)

private def moveConfigEquiv (ℓ : ℕ) (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) :
    (↥Λ → Fin (ℓ + 1)) ≃ (↥(Λ.map (addLeftEmbedding x)) → Fin (ℓ + 1)) where
  toFun σ z := σ ((moveSiteEquiv x Λ).symm z)
  invFun τ y := τ (moveSiteEquiv x Λ y)
  left_inv σ := by funext y; simp
  right_inv τ := by funext z; simp

private lemma entropy_density_map_addLeft {ℓ : ℕ} {ω : State d ℓ}
    (hω : TranslationInvariant ω) (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) :
    entropy (density ω (Λ.map (addLeftEmbedding x))) = entropy (density ω Λ) := by
  let e := moveConfigEquiv ℓ x Λ
  have hmat : density ω (Λ.map (addLeftEmbedding x)) =
      Matrix.reindex e e (density ω Λ) := by
    ext σ τ
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, density]
    symm
    rw [← hω x, translation_loc]
    apply congrArg (fun M => ω.functional (loc (Λ.map (addLeftEmbedding x)) M))
    ext α β
    simp only [moved]
    change Matrix.single (e.symm τ) (e.symm σ) (1 : ℂ) (e.symm α) (e.symm β) =
      Matrix.single τ σ 1 α β
    by_cases h1 : τ = α
    · by_cases h2 : σ = β
      · subst h1; subst h2; simp [Matrix.single_apply]
      · have h2' : e.symm σ ≠ e.symm β := e.symm.injective.ne h2
        simp [Matrix.single_apply, h2, Ne.symm h2, h2', h2'.symm]
    · have h1' : e.symm τ ≠ e.symm α := e.symm.injective.ne h1
      simp [Matrix.single_apply, h1, Ne.symm h1, h1', h1'.symm]
  rw [hmat, entropy_reindex]

private lemma corner_card (d n : ℕ) : (corner d n).card = (n + 1) ^ d := by
  rw [corner, Fintype.card_piFinset]
  have h : (Finset.Icc (0 : ℤ) (n : ℤ)).card = n + 1 := by
    rw [Int.card_Icc]
    have : (n : ℤ) + 1 - 0 = ((n + 1 : ℕ) : ℤ) := by omega
    rw [this]
    simp
  simp [h]

private lemma entropy_corner_tiling_bound {ℓ : ℕ} {ω : State d ℓ}
    (hω : TranslationInvariant ω) (m n : ℕ) :
    entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d ≤
      entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d +
        (1 - ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
          Real.log ((ℓ : ℝ) + 1) := by
  let M : ℕ := m + 1
  let N : ℕ := n + 1
  let q : ℕ := N / M
  let Q : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range q
  let shift : (Fin d → ℕ) → (Fin d → ℤ) := fun k j => ((k j * M : ℕ) : ℤ)
  let tile : (Fin d → ℕ) → Finset (Fin d → ℤ) :=
    fun k => (corner d m).map (addLeftEmbedding (shift k))
  let tiled : Finset (Fin d → ℤ) := Q.biUnion tile
  have hQ_card : Q.card = q ^ d := by
    simp [Q, Fintype.card_piFinset]
  have hdisj : (Q : Set (Fin d → ℕ)).PairwiseDisjoint tile := by
    intro k₁ _ k₂ _ hne
    change Disjoint (tile k₁) (tile k₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_map.mp hz₁ with ⟨a₁, ha₁, hza₁⟩
    rcases Finset.mem_map.mp hz₂ with ⟨a₂, ha₂, hza₂⟩
    apply hne
    funext j
    have h1 : 0 ≤ a₁ j ∧ a₁ j ≤ (m : ℤ) := by
      simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc] at ha₁
      exact ha₁ j
    have h2 : 0 ≤ a₂ j ∧ a₂ j ≤ (m : ℤ) := by
      simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc] at ha₂
      exact ha₂ j
    have heq : shift k₁ j + a₁ j = shift k₂ j + a₂ j :=
      congr_fun (hza₁.trans hza₂.symm) j
    simp only [shift, Nat.cast_mul] at heq
    rcases lt_trichotomy (k₁ j) (k₂ j) with hlt | hEq | hgt
    · have : (k₁ j : ℤ) + 1 ≤ (k₂ j : ℤ) := by omega
      have : (M : ℤ) = (m : ℤ) + 1 := by omega
      nlinarith
    · exact hEq
    · have : (k₂ j : ℤ) + 1 ≤ (k₁ j : ℤ) := by omega
      have : (M : ℤ) = (m : ℤ) + 1 := by omega
      nlinarith
  have hsub : tiled ⊆ corner d n := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨k, hk, hzk⟩
    rcases Finset.mem_map.mp hzk with ⟨a, ha, rfl⟩
    simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have hkj : k j < q := by
      simp only [Q, Fintype.mem_piFinset, Finset.mem_range] at hk
      exact hk j
    have haj : 0 ≤ a j ∧ a j ≤ (m : ℤ) := by
      simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc] at ha
      exact ha j
    have hqm : q * M ≤ N := Nat.div_mul_le_self N M
    have hkm : k j * M + M ≤ q * M := by
      simpa [add_mul, one_mul] using Nat.mul_le_mul_right M hkj
    have hle : k j * M + m ≤ n := by omega
    change 0 ≤ shift k j + a j ∧ shift k j + a j ≤ (n : ℤ)
    simp only [shift]
    omega
  have htiled_card : tiled.card = (q * M) ^ d := by
    rw [Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne =>
      hdisj (Finset.mem_coe.mpr hk₁) (Finset.mem_coe.mpr hk₂) hne)]
    have htc : ∀ k, (tile k).card = M ^ d := fun k => by
      rw [Finset.card_map, corner_card]
    simp [htc, hQ_card, mul_pow]
  have hent_tiled : entropy (density ω tiled) ≤
      (q : ℝ) ^ d * entropy (density ω (corner d m)) := by
    calc entropy (density ω tiled)
        ≤ ∑ k ∈ Q, entropy (density ω (tile k)) := entropy_biUnion_le ω Q tile hdisj
      _ = ∑ _k ∈ Q, entropy (density ω (corner d m)) := by
            apply Finset.sum_congr rfl
            intro k _
            exact entropy_density_map_addLeft hω (shift k) (corner d m)
      _ = (q : ℝ) ^ d * entropy (density ω (corner d m)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hQ_card, Nat.cast_pow]
  let rest : Finset (Fin d → ℤ) := corner d n \ tiled
  have hdisj_rest : Disjoint tiled rest := Finset.disjoint_sdiff
  have hunion : tiled ∪ rest = corner d n := Finset.union_sdiff_of_subset hsub
  have hcard_sum : tiled.card + rest.card = (corner d n).card := by
    rw [← Finset.card_union_of_disjoint hdisj_rest, hunion]
  have hrest_card : (rest.card : ℝ) = ((n : ℝ) + 1) ^ d - ((q : ℝ) * ((m : ℝ) + 1)) ^ d := by
    have h1 : (tiled.card : ℝ) + (rest.card : ℝ) = ((corner d n).card : ℝ) := by
      exact_mod_cast hcard_sum
    rw [htiled_card, corner_card] at h1
    dsimp only [M] at h1
    push_cast at h1
    linarith
  have hent_total : entropy (density ω (corner d n)) ≤
      (q : ℝ) ^ d * entropy (density ω (corner d m)) +
        (((n : ℝ) + 1) ^ d - ((q : ℝ) * ((m : ℝ) + 1)) ^ d) * Real.log ((ℓ : ℝ) + 1) := by
    calc entropy (density ω (corner d n))
        = entropy (density ω (tiled ∪ rest)) := by rw [hunion]
      _ ≤ entropy (density ω tiled) + entropy (density ω rest) :=
            entropy_union_le ω hdisj_rest
      _ ≤ (q : ℝ) ^ d * entropy (density ω (corner d m)) +
            (rest.card : ℝ) * Real.log ((ℓ : ℝ) + 1) :=
            add_le_add hent_tiled (entropy_density_le_card_mul_log ω rest)
      _ = _ := by rw [hrest_card]
  have hdiv := div_le_div_of_nonneg_right hent_total (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ d)
  have hM_ne : ((m : ℝ) + 1) ^ d ≠ 0 := by positivity
  have hN_ne : ((n : ℝ) + 1) ^ d ≠ 0 := by positivity
  have h1 : ((q : ℝ) ^ d * entropy (density ω (corner d m)) +
      (((n : ℝ) + 1) ^ d - ((q : ℝ) * ((m : ℝ) + 1)) ^ d) * Real.log ((ℓ : ℝ) + 1)) /
      ((n : ℝ) + 1) ^ d =
      (((q : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
        (entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d) +
      (1 - ((q : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) * Real.log ((ℓ : ℝ) + 1) := by
    have ha : ((q : ℝ) ^ d * entropy (density ω (corner d m))) / ((n : ℝ) + 1) ^ d =
        (((q : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
          (entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d) := by
      rw [div_pow, mul_pow]
      have hcancel : ((m : ℝ) + 1) ^ d * (((m : ℝ) + 1) ^ d)⁻¹ = 1 :=
        mul_inv_cancel₀ hM_ne
      calc ((q : ℝ) ^ d * entropy (density ω (corner d m))) / ((n : ℝ) + 1) ^ d
          = ((q : ℝ) ^ d * (((m : ℝ) + 1) ^ d * (((m : ℝ) + 1) ^ d)⁻¹) *
              entropy (density ω (corner d m))) / ((n : ℝ) + 1) ^ d := by
                rw [hcancel, mul_one]
        _ = _ := by simp only [div_eq_mul_inv]; ring
    have hb : ((((n : ℝ) + 1) ^ d - ((q : ℝ) * ((m : ℝ) + 1)) ^ d) * Real.log ((ℓ : ℝ) + 1)) /
        ((n : ℝ) + 1) ^ d =
        (1 - ((q : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) * Real.log ((ℓ : ℝ) + 1) := by
      rw [mul_div_right_comm, sub_div, div_self hN_ne, ← div_pow]
    rw [add_div, ha, hb]
  have hrat_le : ((q : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    have hqm : q * M ≤ N := Nat.div_mul_le_self N M
    have hqm' : ((q * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqm
    simpa [M, N] using hqm'
  have hm_nonneg : 0 ≤ entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d :=
    div_nonneg (entropy_nonneg (density_isDensity ω (corner d m))) (by positivity)
  have h2 : (((q : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
      (entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d) ≤
      entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d := by
    calc _ ≤ 1 * (entropy (density ω (corner d m)) / ((m : ℝ) + 1) ^ d) :=
          mul_le_mul_of_nonneg_right hrat_le hm_nonneg
      _ = _ := one_mul _
  rw [h1] at hdiv
  exact hdiv.trans (add_le_add h2 le_rfl)

/-- **The entropy per site is a limit.** -/
theorem entropyDensity_tendsto {ℓ : ℕ} (hd : 1 ≤ d) {ω : State d ℓ} (hω : TranslationInvariant ω) :
    Tendsto (fun n : ℕ => entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d) atTop
      (𝓝 (entropyDensity ω)) := by
  let s : ℕ → ℝ := fun n => entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d
  have hs_nonneg : ∀ n, 0 ≤ s n := fun n =>
    div_nonneg (entropy_nonneg (density_isDensity ω (corner d n))) (by positivity)
  have hbdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hs_nonneg n⟩
  have hle : ∀ n, entropyDensity ω ≤ s n := fun n => ciInf_le hbdd n
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ m : ℕ, s m < entropyDensity ω + ε / 2 := by
    by_contra h
    push_neg at h
    have hinf : entropyDensity ω + ε / 2 ≤ entropyDensity ω := le_ciInf h
    linarith
  rcases hex with ⟨m, hm⟩
  have hrat_tendsto : Tendsto (fun n : ℕ =>
      ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have hlower : Tendsto (fun n : ℕ => 1 - ((m : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hdiv : Tendsto (fun n : ℕ => ((m : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul ((m : ℝ) + 1)
      simpa using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
    · intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_mod : (m + 1) * ((n + 1) / (m + 1)) + (n + 1) % (m + 1) = n + 1 :=
        Nat.div_add_mod (n + 1) (m + 1)
      have hmod_lt : (n + 1) % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
      have hnat : n + 1 ≤ ((n + 1) / (m + 1)) * (m + 1) + (m + 1) := by
        have : (m + 1) * ((n + 1) / (m + 1)) = ((n + 1) / (m + 1)) * (m + 1) :=
          mul_comm _ _
        omega
      have hreal : (n : ℝ) + 1 - ((m : ℝ) + 1) ≤
          (((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) := by
        have hcast : ((n + 1 : ℕ) : ℝ) ≤
            ((((n + 1) / (m + 1)) * (m + 1) + (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        linarith
      have h1 := div_le_div_of_nonneg_right hreal hpos.le
      rwa [sub_div, div_self hpos.ne'] at h1
    · intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_one hpos]
      have hqm : ((n + 1) / (m + 1)) * (m + 1) ≤ n + 1 :=
        Nat.div_mul_le_self (n + 1) (m + 1)
      have hcast : ((((n + 1) / (m + 1)) * (m + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hqm
      push_cast at hcast
      exact hcast
  have herr_tendsto : Tendsto (fun n : ℕ =>
      (1 - ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
        Real.log ((ℓ : ℝ) + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ =>
        ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d)
        atTop (𝓝 1) := by
      simpa using hrat_tendsto.pow d
    have hsub : Tendsto (fun n : ℕ =>
        1 - ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
      simpa using h1.sub hpow
    simpa using hsub.mul_const (Real.log ((ℓ : ℝ) + 1))
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 - ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
        Real.log ((ℓ : ℝ) + 1) < ε / 2 :=
    herr_tendsto.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hlo : entropyDensity ω ≤ s n := hle n
  have hup : s n ≤ s m +
      (1 - ((((n + 1) / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ d) *
        Real.log ((ℓ : ℝ) + 1) :=
    entropy_corner_tiling_bound hω m n
  have herr := hN n hn
  constructor <;> linarith

end HeisenbergDyson
