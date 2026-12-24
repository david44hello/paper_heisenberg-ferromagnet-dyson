-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.OrderRefine
public import HeisenbergDyson.OrderMean
public import HeisenbergDyson.SphericalModel

@[expose] public section

/-!
# Order on the torus from one radius
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Torus (Cells)

namespace HeisenbergDyson

/-- The axis-aligned box `{0, ..., s_0} × ... × {0, ..., s_{d-1}}`. -/
private def rectBox {d M : ℕ} (s : Fin d → Fin M) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc 0 ((s j : ℕ) : ℤ)

private lemma rectBox_nonempty {d M : ℕ} (s : Fin d → Fin M) : (rectBox s).Nonempty := by
  refine ⟨0, ?_⟩
  rw [rectBox, Fintype.mem_piFinset]
  intro j
  simp

private lemma exists_strictMono_of_not_eventually {P : ℕ → Prop} (h : ¬ ∀ᶠ n in atTop, P n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ j, ¬ P (κ j) := by
  have hfreq : ∀ N : ℕ, ∃ n, N ≤ n ∧ ¬ P n := by
    intro N
    by_contra hN
    push_neg at hN
    exact h (eventually_atTop.mpr ⟨N, hN⟩)
  let κ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev => (hfreq (prev + 1)).choose)
  refine ⟨κ, strictMono_nat_of_lt_succ fun j => ?_, fun j => ?_⟩
  · exact Nat.lt_of_succ_le (hfreq (κ j + 1)).choose_spec.1
  · cases j with
    | zero => exact (hfreq 0).choose_spec.2
    | succ j => exact (hfreq (κ j + 1)).choose_spec.2

private lemma placed_sum' {Y X : Type} [Fintype Y] [Fintype X] {ι : Type*} {ℓ : ℕ}
    (f : Y → X) (s : Finset ι) (A : ι → Observable Y ℓ) :
    placed f (∑ i ∈ s, A i) = ∑ i ∈ s, placed f (A i) := by
  ext σ τ
  by_cases h : ∀ x, x ∉ Set.range f → σ x = τ x <;> simp [placed, h, Matrix.sum_apply]

private lemma placed_mul' {Y X : Type} [Fintype Y] [Fintype X] [instDY : DecidableEq Y]
    [instDX : DecidableEq X] {ℓ : ℕ} {ι : Y → X} (hι : Function.Injective ι)
    (A B : Observable Y ℓ) :
    placed ι (A * B) = placed ι A * placed ι B := by
  obtain rfl : instDY = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  obtain rfl : instDX = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  ext σ τ
  have hlhs : placed ι (A * B) σ τ =
      if ∀ x, x ∉ Set.range ι → σ x = τ x then (A * B) (σ ∘ ι) (τ ∘ ι) else 0 := rfl
  rw [hlhs, Matrix.mul_apply]
  by_cases hστ : ∀ x, x ∉ Set.range ι → σ x = τ x
  · rw [if_pos hστ, Matrix.mul_apply]
    let extend : (Y → Fin (ℓ + 1)) → (X → Fin (ℓ + 1)) := fun μ x =>
      if hx : ∃ y, ι y = x then μ hx.choose else σ x
    have hext_comp : ∀ μ, extend μ ∘ ι = μ := fun μ => by
      funext y
      have hx : ∃ y', ι y' = ι y := ⟨y, rfl⟩
      simp only [Function.comp_apply, extend, dif_pos hx]
      congr 1
      exact hι hx.choose_spec
    have hext_out : ∀ μ x, x ∉ Set.range ι → extend μ x = σ x := fun μ x hx => by
      have hx' : ¬ ∃ y, ι y = x := fun ⟨y, hy⟩ => hx ⟨y, hy⟩
      simp only [extend, dif_neg hx']
    have hext_inj : Function.Injective extend := fun μ₁ μ₂ h => by
      have := congrArg (· ∘ ι) h
      simpa only [hext_comp] using this
    have hrhs :
        (∑ ρ : X → Fin (ℓ + 1), placed ι A σ ρ * placed ι B ρ τ) =
          ∑ ρ ∈ Finset.univ.filter (fun ρ : X → Fin (ℓ + 1) => ∀ x, x ∉ Set.range ι → σ x = ρ x),
            A (σ ∘ ι) (ρ ∘ ι) * B (ρ ∘ ι) (τ ∘ ι) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hA : placed ι A σ ρ =
          if ∀ x, x ∉ Set.range ι → σ x = ρ x then A (σ ∘ ι) (ρ ∘ ι) else 0 := rfl
      have hB : placed ι B ρ τ =
          if ∀ x, x ∉ Set.range ι → ρ x = τ x then B (ρ ∘ ι) (τ ∘ ι) else 0 := rfl
      rw [hA, hB]
      by_cases hρ : ∀ x, x ∉ Set.range ι → σ x = ρ x
      · have hρτ : ∀ x, x ∉ Set.range ι → ρ x = τ x :=
          fun x hx => (hρ x hx).symm.trans (hστ x hx)
        rw [if_pos hρ, if_pos hρτ, if_pos hρ]
      · rw [if_neg hρ, zero_mul, if_neg hρ]
    rw [hrhs]
    refine Finset.sum_bij (fun μ _ => extend μ) ?_ ?_ ?_ ?_
    · intro μ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      exact (hext_out μ x hx).symm
    · intro μ₁ _ μ₂ _ h
      exact hext_inj h
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨ρ ∘ ι, Finset.mem_univ _, ?_⟩
      funext x
      by_cases hx : ∃ y, ι y = x
      · rcases hx with ⟨y, rfl⟩
        exact congrFun (hext_comp (ρ ∘ ι)) y
      · have hx' : x ∉ Set.range ι := fun ⟨y, hy⟩ => hx ⟨y, hy⟩
        rw [hext_out _ x hx']
        exact hρ x hx'
    · intro μ _
      rw [hext_comp]
  · rw [if_neg hστ]
    symm
    refine Finset.sum_eq_zero fun ρ _ => ?_
    change placed ι A σ ρ * placed ι B ρ τ = 0
    have hA : placed ι A σ ρ =
        if ∀ x, x ∉ Set.range ι → σ x = ρ x then A (σ ∘ ι) (ρ ∘ ι) else 0 := rfl
    have hB : placed ι B ρ τ =
        if ∀ x, x ∉ Set.range ι → ρ x = τ x then B (ρ ∘ ι) (τ ∘ ι) else 0 := rfl
    rw [hA, hB]
    by_cases hρ : ∀ x, x ∉ Set.range ι → σ x = ρ x
    · have hρτ : ¬ ∀ x, x ∉ Set.range ι → ρ x = τ x := fun h =>
        hστ fun x hx => (hρ x hx).trans (h x hx)
      rw [if_neg hρτ, mul_zero]
    · rw [if_neg hρ, zero_mul]

private lemma placed_atSite' {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ}
    {ι : Y → X} (hι : Function.Injective ι) (y : Y)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    placed ι (atSite y A) = atSite (ι y) A := by
  ext σ τ
  have hlhs : placed ι (atSite y A) σ τ =
      if ∀ x, x ∉ Set.range ι → σ x = τ x then atSite y A (σ ∘ ι) (τ ∘ ι) else 0 := rfl
  have hrhs : atSite (ι y) A σ τ =
      if ∀ x, x ≠ ι y → σ x = τ x then A (σ (ι y)) (τ (ι y)) else 0 := rfl
  have hat : atSite y A (σ ∘ ι) (τ ∘ ι) =
      if ∀ z, z ≠ y → σ (ι z) = τ (ι z) then A (σ (ι y)) (τ (ι y)) else 0 := rfl
  rw [hlhs, hrhs, hat]
  by_cases h1 : ∀ x, x ≠ ι y → σ x = τ x
  · have h2 : ∀ x, x ∉ Set.range ι → σ x = τ x := fun x hx =>
      h1 x (fun heq => hx ⟨y, heq.symm⟩)
    have h3 : ∀ z, z ≠ y → σ (ι z) = τ (ι z) := fun z hz =>
      h1 (ι z) (fun heq => hz (hι heq))
    rw [if_pos h2, if_pos h3, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : ∀ x, x ∉ Set.range ι → σ x = τ x
    · rw [if_pos h2]
      have h3 : ¬ ∀ z, z ≠ y → σ (ι z) = τ (ι z) := by
        intro h3
        apply h1
        intro x hx
        by_cases hxr : x ∈ Set.range ι
        · rcases hxr with ⟨z, rfl⟩
          exact h3 z (fun hzy => hx (congrArg ι hzy))
        · exact h2 x hxr
      rw [if_neg h3]
    · rw [if_neg h2]

private lemma placed_sum_sq_sites {d L ℓ : ℕ} [NeZero L] {Λ : Finset (Fin d → ℤ)}
    {ι : Λ → TorusSite d L} (hι : Function.Injective ι)
    {S : Finset (TorusSite d L)} (him : Finset.univ.image ι = S) (i : Fin 3) :
    placed ι ((∑ y : Λ, atSite y (spinMatrix ℓ i)) ^ 2) =
      (∑ x ∈ S, atSite x (spinMatrix ℓ i)) ^ 2 := by
  rw [sq, sq, placed_mul' hι, placed_sum']
  have h1 : (∑ y : Λ, placed ι (atSite y (spinMatrix ℓ i))) =
      ∑ y : Λ, atSite (ι y) (spinMatrix ℓ i) :=
    Finset.sum_congr rfl fun y _ => placed_atSite' hι y _
  rw [h1, ← him, Finset.sum_image (fun a _ b _ hab => hι hab)]

private lemma evenSide_tendsto' : Tendsto evenSide atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by dsimp only [evenSide]; omega⟩

private lemma evenVolume_eq (d n : ℕ) : evenVolume d n = (evenSide n : ℝ) ^ d := rfl

private lemma gibbsExpectation_add {X : Type} [Fintype X] {ℓ : ℕ}
    (H : Observable X ℓ) (β h : ℝ) (A B : Observable X ℓ) :
    gibbsExpectation H β h (A + B) = gibbsExpectation H β h A + gibbsExpectation H β h B := by
  simp only [gibbsExpectation, add_mul, Matrix.trace_add, add_div, Complex.add_re]

private lemma casimir_eq_sum_sq {X : Type} [Fintype X] [instD : DecidableEq X] (ℓ : ℕ) :
    casimir X ℓ = ∑ a : Fin 3, (totalSpin (X := X) ℓ a) ^ 2 := by
  obtain rfl : instD = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  simp only [casimir, sq]

private lemma torusExpectation_casimir_eq {d : ℕ} (C : FiniteRangeCoupling d) (n : ℕ) (β : ℝ) :
    torusExpectation C n β 0 (casimir _ C.S_twice) =
      ∑ i : Fin 3, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
        (totalSpin C.S_twice i ^ 2) := by
  rw [casimir_eq_sum_sq]
  dsimp only [torusExpectation]
  simp only [Fin.sum_univ_three, gibbsExpectation_add]

private lemma gibbsExpectation_zero_eq_gibbs {X : Type} [Fintype X] [instD : DecidableEq X] {ℓ : ℕ}
    (H A : Observable X ℓ) (β : ℝ) :
    gibbsExpectation H β 0 A = (Entropy.gibbs (-(β : ℂ) • H) * A).trace.re := by
  obtain rfl : instD = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  simp only [gibbsExpectation, partitionFunction, Entropy.gibbs, Complex.ofReal_zero, zero_smul,
    sub_zero, one_div, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [div_eq_inv_mul, Matrix.trace_mul_comm] <;> congr!

private lemma gibbsExpectation_eq_torusMean {d : ℕ} (C : FiniteRangeCoupling d) (n : ℕ) (β : ℝ)
    (hsum : torusSum (evenSide n) (siteEnergy C β) = (-(β : ℂ)) • torusHamiltonian C (evenSide n))
    (z : TorusSite d (evenSide n)) {Λ : Finset (Fin d → ℤ)} (A : Observable Λ C.S_twice) :
    gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
      (placed (onTorus (evenSide n) z) A) =
    (torusMean n (siteEnergy C β) A).re := by
  rw [torusMean, ← gibbs_mean z (siteEnergy C β) A, hsum]
  convert gibbsExpectation_zero_eq_gibbs (torusHamiltonian C (evenSide n))
    (placed (onTorus (evenSide n) z) A) β

section CellShape
open HeisenbergDyson.Torus

private lemma cell_shape_onTorus {d L R R₂ : ℕ} (cells : Cells d L R) (hR : R ≤ R₂)
    (c : Fin cells.card) :
    ∃ (s : Fin d → Fin (4 * R₂)) (z : TorusSite d L),
      Function.Injective (onTorus (Δ := rectBox s) L z) ∧
        Finset.univ.image (onTorus (Δ := rectBox s) L z) = cells.sites c := by
  have hcast : ∀ j : Fin d,
      (((cells.hi c j - cells.lo c j).toNat : ℕ) : ℤ) = cells.hi c j - cells.lo c j := fun j =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (cells.side c j).1)
  have hlt : ∀ j : Fin d, (cells.hi c j - cells.lo c j).toNat < 4 * R₂ := fun j => by
    have h1 := (cells.side c j).2.2
    have h2 := hcast j
    omega
  let s : Fin d → Fin (4 * R₂) := fun j => ⟨(cells.hi c j - cells.lo c j).toNat, hlt j⟩
  let z : TorusSite d L := fun j => (cells.lo c j : ZMod L)
  have hmem : ∀ y : Fin d → ℤ,
      y ∈ rectBox s ↔ cells.lo c + y ∈ Holes.box (cells.lo c) (cells.hi c) 0 := by
    intro y
    simp only [rectBox, Holes.box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply,
      Nat.cast_zero, sub_zero, add_zero]
    refine forall_congr' fun j => ?_
    have hj : ((s j : ℕ) : ℤ) = cells.hi c j - cells.lo c j := hcast j
    rw [hj]
    omega
  have hon : ∀ y : rectBox s, onTorus L z y = move 0 (cells.lo c + y.val) := by
    intro y
    funext j
    simp only [onTorus, move, z, Pi.add_apply, Pi.zero_apply, zero_add, Int.cast_add]
  refine ⟨s, z, ?_, ?_⟩
  · intro y₁ y₂ h
    rw [hon y₁, hon y₂] at h
    have h1 : cells.lo c + y₁.val ∈ Holes.box (cells.lo c) (cells.hi c) 0 :=
      (hmem y₁.val).mp y₁.property
    have h2 : cells.lo c + y₂.val ∈ Holes.box (cells.lo c) (cells.hi c) 0 :=
      (hmem y₂.val).mp y₂.property
    have heq : cells.lo c + y₁.val = cells.lo c + y₂.val := cells.inj c h1 h2 h
    exact Subtype.ext (add_left_cancel heq)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Cells.sites]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨cells.lo c + y.val, (hmem y.val).mp y.property, (hon y).symm⟩
    · rintro ⟨u, hu, rfl⟩
      have hadd : cells.lo c + (u - cells.lo c) = u := by abel
      have hy : u - cells.lo c ∈ rectBox s := by
        rw [hmem, hadd]
        exact hu
      refine ⟨⟨u - cells.lo c, hy⟩, ?_⟩
      rw [hon ⟨u - cells.lo c, hy⟩, hadd]

end CellShape

private lemma cell_lower_bound {k : ℕ} (C : FiniteRangeCoupling (k + 1)) {β m ε : ℝ}
    {n R R₂ : ℕ} (hRR₂ : R ≤ R₂) (cells : Cells (k + 1) (evenSide n) R)
    (hsum : torusSum (evenSide n) (siteEnergy C β) =
      (-(β : ℂ)) • torusHamiltonian C (evenSide n))
    (hshape : ∀ s : Fin (k + 1) → Fin (4 * R₂),
      (m ^ 2 - ε) * ((rectBox s).card : ℝ) ^ 2 ≤
        ∑ i : Fin 3, (torusMean n (siteEnergy C β)
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2)).re)
    (c : Fin cells.card) :
    (m ^ 2 - ε) * ((cells.sites c).card : ℝ) / (evenSide n : ℝ) ^ (k + 1) ≤
      ∑ i : Fin 3, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
        ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
          ((cells.sites c).card * (evenSide n : ℝ) ^ (k + 1)) := by
  have hV_pos : (0 : ℝ) < (evenSide n : ℝ) ^ (k + 1) :=
    pow_pos (Nat.cast_pos.mpr (by dsimp only [evenSide]; omega)) (k + 1)
  obtain ⟨s, z, hinj, him⟩ := cell_shape_onTorus cells hRR₂ c
  have hcard_nat : (cells.sites c).card = (rectBox s).card := by
    rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hcard_pos : (0 : ℝ) < ((cells.sites c).card : ℝ) := by
    rw [hcard_nat]
    exact Nat.cast_pos.mpr (rectBox_nonempty s).card_pos
  have hmean_eq : ∀ i : Fin 3,
      gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
        ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) =
      (torusMean n (siteEnergy C β)
        ((∑ y : rectBox s, atSite y (spinMatrix C.S_twice i)) ^ 2)).re := by
    intro i
    rw [← placed_sum_sq_sites hinj him i]
    exact gibbsExpectation_eq_torusMean C n β hsum z _
  have hnum : (m ^ 2 - ε) * ((cells.sites c).card : ℝ) ^ 2 ≤
      ∑ i : Fin 3, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
        ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) := by
    simp_rw [hmean_eq]
    rw [hcard_nat]
    exact hshape s
  rw [← Finset.sum_div]
  have hden_pos : (0 : ℝ) < ((cells.sites c).card : ℝ) * (evenSide n : ℝ) ^ (k + 1) :=
    mul_pos hcard_pos hV_pos
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  have heq_lhs :
      (m ^ 2 - ε) * ((cells.sites c).card : ℝ) ^ 2 /
        (((cells.sites c).card : ℝ) * (evenSide n : ℝ) ^ (k + 1)) =
      (m ^ 2 - ε) * ((cells.sites c).card : ℝ) / (evenSide n : ℝ) ^ (k + 1) := by
    rw [div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hV_pos)]
    ring
  rwa [heq_lhs] at hdiv

private lemma order_step {k : ℕ} (C : FiniteRangeCoupling (k + 1)) {β m ε : ℝ}
    {n R R₂ : ℕ} (hRR₂ : R ≤ R₂) (cells : Cells (k + 1) (evenSide n) R)
    (hsum : torusSum (evenSide n) (siteEnergy C β) =
      (-(β : ℂ)) • torusHamiltonian C (evenSide n))
    (hshape : ∀ s : Fin (k + 1) → Fin (4 * R₂),
      (m ^ 2 - ε) * ((rectBox s).card : ℝ) ^ 2 ≤
        ∑ i : Fin 3, (torusMean n (siteEnergy C β)
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2)).re)
    (href_i : ∀ i : Fin 3,
      ∑ c, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
          ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
            ((cells.sites c).card * (evenSide n : ℝ) ^ (k + 1)) ≤
        gibbsExpectation (torusHamiltonian C (evenSide n)) β 0 (totalSpin C.S_twice i ^ 2) /
          ((evenSide n : ℝ) ^ (k + 1)) ^ 2 + ε) :
    m ^ 2 - 4 * ε ≤
      torusExpectation C n β 0 (casimir _ C.S_twice) / evenVolume (k + 1) n ^ 2 := by
  have hV_pos : (0 : ℝ) < (evenSide n : ℝ) ^ (k + 1) :=
    pow_pos (Nat.cast_pos.mpr (by dsimp only [evenSide]; omega)) (k + 1)
  have hsum_ref :
      ∑ i : Fin 3, ∑ c, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
          ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
            ((cells.sites c).card * (evenSide n : ℝ) ^ (k + 1)) ≤
        ∑ i : Fin 3,
          (gibbsExpectation (torusHamiltonian C (evenSide n)) β 0 (totalSpin C.S_twice i ^ 2) /
            ((evenSide n : ℝ) ^ (k + 1)) ^ 2 + ε) :=
    Finset.sum_le_sum fun i _ => href_i i
  have hRHS :
      ∑ i : Fin 3,
          (gibbsExpectation (torusHamiltonian C (evenSide n)) β 0 (totalSpin C.S_twice i ^ 2) /
            ((evenSide n : ℝ) ^ (k + 1)) ^ 2 + ε) =
        torusExpectation C n β 0 (casimir _ C.S_twice) / evenVolume (k + 1) n ^ 2 + 3 * ε := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← torusExpectation_casimir_eq C n β, evenVolume_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hLHS :
      m ^ 2 - ε ≤
        ∑ i : Fin 3, ∑ c, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
          ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
            ((cells.sites c).card * (evenSide n : ℝ) ^ (k + 1)) := by
    rw [Finset.sum_comm]
    calc
      m ^ 2 - ε
          = (m ^ 2 - ε) * (evenSide n : ℝ) ^ (k + 1) / (evenSide n : ℝ) ^ (k + 1) := by
              rw [mul_div_cancel_right₀ _ (ne_of_gt hV_pos)]
      _ = (m ^ 2 - ε) * (∑ c : Fin cells.card, ((cells.sites c).card : ℝ)) /
            (evenSide n : ℝ) ^ (k + 1) := by
              rw [cells.sum_card]
      _ = ∑ c : Fin cells.card,
            (m ^ 2 - ε) * ((cells.sites c).card : ℝ) / (evenSide n : ℝ) ^ (k + 1) := by
              rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ c : Fin cells.card, ∑ i : Fin 3, gibbsExpectation (torusHamiltonian C (evenSide n)) β 0
            ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
              ((cells.sites c).card * (evenSide n : ℝ) ^ (k + 1)) :=
            Finset.sum_le_sum fun c _ => cell_lower_bound C hRR₂ cells hsum hshape c
  have hcomb :
      m ^ 2 - ε ≤
        torusExpectation C n β 0 (casimir _ C.S_twice) / evenVolume (k + 1) n ^ 2 + 3 * ε :=
    hLHS.trans (hRHS ▸ hsum_ref)
  linarith only [hcomb]

/-- **Order on the torus.** -/
theorem order_of_radius {k : ℕ} (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ,
    β₀ ≤ β → OneRadius C β → TorusOrder C β := by
  obtain ⟨β₀, hβ₀, href⟩ := refine hk C
  refine ⟨β₀, hβ₀, fun β hβ hrad r hr => ?_⟩
  have hβpos : 0 < β := lt_of_lt_of_le hβ₀ hβ
  by_contra hnot
  obtain ⟨κ, hκ, hbad⟩ := exists_strictMono_of_not_eventually hnot
  have hbad' : ∀ j, torusExpectation C (κ j) β 0 (casimir _ C.S_twice) /
      evenVolume (k + 1) (κ j) ^ 2 < r := fun j => lt_of_not_ge (hbad j)
  obtain ⟨ω, κ', hκ', hω, hconv⟩ :=
    torus_cluster (by omega : 1 ≤ k + 1) (siteEnergy_hermitian C β) hκ
  let ν : ℕ → ℕ := fun j => κ (κ' j)
  have hν : StrictMono ν := hκ.comp hκ'
  have hL_tendsto : Tendsto (fun j => evenSide (ν j)) atTop atTop :=
    evenSide_tendsto'.comp hν.tendsto_atTop
  let m : ℝ := magnetization C β 0
  have hm : r < m ^ 2 := hr
  let ε : ℝ := (m ^ 2 - r) / 6
  have hε_eq : ε = (m ^ 2 - r) / 6 := rfl
  have hε : 0 < ε := by linarith only [hm, hε_eq]
  obtain ⟨R₁, R₂, _, _, hLref⟩ := href β hβ ε hε
  have hshape_ev : ∀ᶠ j in atTop, ∀ s : Fin (k + 1) → Fin (4 * R₂),
      (m ^ 2 - ε) * ((rectBox s).card : ℝ) ^ 2 ≤
        ∑ i : Fin 3, (torusMean (ν j) (siteEnergy C β)
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2)).re := by
    rw [Filter.eventually_all]
    intro s
    have hlim : Tendsto
        (fun j => ∑ i : Fin 3, (torusMean (ν j) (siteEnergy C β)
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2)).re)
        atTop
        (𝓝 (∑ i : Fin 3, energy
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2) ω)) := by
      refine tendsto_finset_sum Finset.univ fun i _ => ?_
      exact (Complex.continuous_re.tendsto _).comp
        (hconv (rectBox s) ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2))
    have hge : m ^ 2 * ((rectBox s).card : ℝ) ^ 2 ≤
        ∑ i : Fin 3, energy
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2) ω :=
      mean_square_ge C hβpos hrad hω (rectBox s)
    have hcard_pos : (0 : ℝ) < ((rectBox s).card : ℝ) :=
      Nat.cast_pos.mpr (rectBox_nonempty s).card_pos
    have hlt : (m ^ 2 - ε) * ((rectBox s).card : ℝ) ^ 2 <
        ∑ i : Fin 3, energy
          ((∑ x : rectBox s, atSite x (spinMatrix C.S_twice i)) ^ 2) ω := by
      have hsq_pos : 0 < ((rectBox s).card : ℝ) ^ 2 := sq_pos_of_pos hcard_pos
      have hpos : 0 < ε * ((rectBox s).card : ℝ) ^ 2 := mul_pos hε hsq_pos
      linarith only [hge, hpos]
    exact (hlim.eventually (Ioi_mem_nhds hlt)).mono fun j hj => le_of_lt hj
  have hsum_ev : ∀ᶠ j in atTop,
      torusSum (evenSide (ν j)) (siteEnergy C β) =
        (-(β : ℂ)) • torusHamiltonian C (evenSide (ν j)) :=
    (hL_tendsto.eventually (torusSum_siteEnergy C β)).mono fun j hj => hj
  have href_ev : ∀ᶠ j in atTop,
      ∃ (R : ℕ) (cells : Cells (k + 1) (evenSide (ν j)) R), R₁ ≤ R ∧ R ≤ R₂ ∧ ∀ i : Fin 3,
        ∑ c, gibbsExpectation (torusHamiltonian C (evenSide (ν j))) β 0
            ((∑ x ∈ cells.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
              ((cells.sites c).card * (evenSide (ν j) : ℝ) ^ (k + 1)) ≤
          gibbsExpectation (torusHamiltonian C (evenSide (ν j))) β 0 (totalSpin C.S_twice i ^ 2) /
            ((evenSide (ν j) : ℝ) ^ (k + 1)) ^ 2 + ε :=
    (hL_tendsto.eventually hLref).mono fun j hj => hj
  obtain ⟨j, hshape, hsum, R, cells, _, hRR₂, href_i⟩ :=
    (hshape_ev.and (hsum_ev.and href_ev)).exists
  have hge_n : m ^ 2 - 4 * ε ≤
      torusExpectation C (ν j) β 0 (casimir _ C.S_twice) / evenVolume (k + 1) (ν j) ^ 2 :=
    order_step C hRR₂ cells hsum hshape href_i
  have hbad_n : torusExpectation C (ν j) β 0 (casimir _ C.S_twice) /
      evenVolume (k + 1) (ν j) ^ 2 < r :=
    hbad' (κ' j)
  linarith only [hge_n, hbad_n, hε_eq, hm]

end HeisenbergDyson
