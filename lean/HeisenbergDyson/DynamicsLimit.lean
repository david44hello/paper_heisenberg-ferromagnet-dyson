-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import OAI.MathematicalPhysics.Heisenberg.ThermodynamicDynamics

@[expose] public section

/-!
# The infinite-volume dynamics of a finite-range coupling

For a finite-range coupling `C` the dynamics `exp (i t H_Λ) A exp (-i t H_Λ)` of the cubes `Λ_N`
converge in norm for every real `t` and every quasi-local `A`; the limit is `dynamics C t A`.

The commutator with `H_Λ` is a sum over ordered pairs `(x, y)` with `y - x` in the support of the
coupling. On an observable that lives on a finite set `F` of sites only the pairs that meet `F`
contribute. There are at most `2 |supp J| |F|` of them, and each adds at most one site to `F`.
Hence the exponential series converges for short times uniformly in the volume, and its coefficients
do not depend on the volume once the cube is large. Isometry and the group law give all times.
-/

noncomputable section
open scoped Classical BigOperators ComplexConjugate Topology
open Filter HeisenbergFerromagnet OAI
open OAI.Heisenberg (QuasiLocal Site localAlgebra bond bondBound commutatorTerm SupportedOnAtMost)

namespace HeisenbergDyson

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-! ### The Hamiltonian is self-adjoint -/

lemma cube_eq_box (d N : ℕ) : cube d N = OAI.Heisenberg.box d N := rfl

/-- `S_x · S_y` is self-adjoint, also for `x = y`. -/
lemma star_bond (d ℓ : ℕ) (x y : Site d) : star (bond d ℓ x y) = bond d ℓ x y := by
  simp only [bond, star_add, star_mul, OAI.Heisenberg.star_spinX, OAI.Heisenberg.star_spinY,
    OAI.Heisenberg.star_spinZ]
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hX := OAI.Heisenberg.singleton_local_commute hxy
      (OAI.Heisenberg.spinX_mem_localAlgebra d ℓ {x} rfl)
      (OAI.Heisenberg.spinX_mem_localAlgebra d ℓ {y} rfl)
    have hY := OAI.Heisenberg.singleton_local_commute hxy
      (OAI.Heisenberg.spinY_mem_localAlgebra d ℓ {x} rfl)
      (OAI.Heisenberg.spinY_mem_localAlgebra d ℓ {y} rfl)
    have hZ := OAI.Heisenberg.singleton_local_commute hxy
      (OAI.Heisenberg.spinZ_mem_localAlgebra d ℓ {x} rfl)
      (OAI.Heisenberg.spinZ_mem_localAlgebra d ℓ {y} rfl)
    rw [hX.eq, hY.eq, hZ.eq]

lemma localHamiltonian_eq_bond (Λ : Finset (Fin d → ℤ)) :
    localHamiltonian C Λ =
      -(1 / 2 : ℂ) • ∑ x ∈ Λ, ∑ y ∈ Λ, (C.J (y - x) : ℂ) • bond d C.S_twice x y := rfl

theorem localHamiltonian_selfAdjoint (Λ : Finset (Fin d → ℤ)) :
    star (localHamiltonian C Λ) = localHamiltonian C Λ := by
  rw [localHamiltonian_eq_bond]
  simp only [star_smul, star_sum, star_bond]
  simp

/-! ### The finite-volume dynamics is a group of isometric star automorphisms -/

lemma localTime_skew (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    (Complex.I * (t : ℂ)) • localHamiltonian C Λ ∈ skewAdjoint (QuasiLocal d C.S_twice) :=
  IsSelfAdjoint.smul_mem_skewAdjoint (OAI.Heisenberg.imaginaryTime_skew t)
    (localHamiltonian_selfAdjoint C Λ)

lemma localUnitary (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ) ∈
      unitary (QuasiLocal d C.S_twice) :=
  NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (localTime_skew C Λ t)

lemma localInverseUnitary (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ) ∈
      unitary (QuasiLocal d C.S_twice) := by
  convert localUnitary C Λ (-t) using 1; simp

theorem norm_localDynamics (Λ : Finset (Fin d → ℤ)) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    ‖localDynamics C Λ t A‖ = ‖A‖ := by
  rw [localDynamics, CStarRing.norm_mul_mem_unitary _ (localInverseUnitary C Λ t),
    CStarRing.norm_mem_unitary_mul _ (localUnitary C Λ t)]

lemma localDynamics_add (Λ : Finset (Fin d → ℤ)) (t : ℝ) (A B : QuasiLocal d C.S_twice) :
    localDynamics C Λ t (A + B) = localDynamics C Λ t A + localDynamics C Λ t B := by
  simp [localDynamics, mul_add, add_mul]

lemma localDynamics_sub (Λ : Finset (Fin d → ℤ)) (t : ℝ) (A B : QuasiLocal d C.S_twice) :
    localDynamics C Λ t (A - B) = localDynamics C Λ t A - localDynamics C Λ t B := by
  simp [localDynamics, mul_sub, sub_mul]

lemma localDynamics_smul (Λ : Finset (Fin d → ℤ)) (t : ℝ) (c : ℂ) (A : QuasiLocal d C.S_twice) :
    localDynamics C Λ t (c • A) = c • localDynamics C Λ t A := by
  simp [localDynamics]

theorem localDynamics_isometry (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    Isometry (localDynamics C Λ t) := by
  apply Isometry.of_dist_eq
  intro A B
  simp only [dist_eq_norm, ← localDynamics_sub, norm_localDynamics]

lemma localDynamics_zero (Λ : Finset (Fin d → ℤ)) (A : QuasiLocal d C.S_twice) :
    localDynamics C Λ 0 A = A := by
  simp [localDynamics]

lemma localExp_star (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ)) =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ) := by
  rw [NormedSpace.star_exp, star_smul, localHamiltonian_selfAdjoint]
  simp

theorem localDynamics_star (Λ : Finset (Fin d → ℤ)) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    localDynamics C Λ t (star A) = star (localDynamics C Λ t A) := by
  rw [localDynamics, localDynamics, ← localExp_star]
  simp only [star_mul, star_star]
  exact mul_assoc _ _ _

lemma localExp_inverse_left (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ) = 1 := by
  rw [← localExp_star]
  exact Unitary.star_mul_self_of_mem (localUnitary C Λ t)

lemma localExp_inverse_right (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ) *
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ) = 1 := by
  rw [← localExp_star]
  exact Unitary.mul_star_self_of_mem (localUnitary C Λ t)

lemma localDynamics_one (Λ : Finset (Fin d → ℤ)) (t : ℝ) : localDynamics C Λ t 1 = 1 := by
  simp only [localDynamics, mul_one, localExp_inverse_right]

theorem localDynamics_mul (Λ : Finset (Fin d → ℤ)) (t : ℝ) (A B : QuasiLocal d C.S_twice) :
    localDynamics C Λ t (A * B) = localDynamics C Λ t A * localDynamics C Λ t B := by
  let U := NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ)
  let V := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ)
  have hVU : V * U = 1 := localExp_inverse_left C Λ t
  change U * (A * B) * V = (U * A * V) * (U * B * V)
  calc
    U * (A * B) * V = U * A * (V * U) * B * V := by rw [hVU]; simp [mul_assoc]
    _ = (U * A * V) * (U * B * V) := by simp [mul_assoc]

lemma localExp_add (Λ : Finset (Fin d → ℤ)) (s t : ℝ) :
    NormedSpace.exp ((Complex.I * ((s + t : ℝ) : ℂ)) • localHamiltonian C Λ) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • localHamiltonian C Λ) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ) := by
  rw [Complex.ofReal_add, mul_add, add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _)

lemma localExp_neg (Λ : Finset (Fin d → ℤ)) (t : ℝ) :
    NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • localHamiltonian C Λ) =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ) := by
  simp

theorem localDynamics_group (Λ : Finset (Fin d → ℤ)) (s t : ℝ) (A : QuasiLocal d C.S_twice) :
    localDynamics C Λ (s + t) A = localDynamics C Λ s (localDynamics C Λ t A) := by
  simp only [localDynamics, ← localExp_neg, neg_add_rev, localExp_add]
  simp only [mul_assoc]

/-! ### The generator as a sum over pairs of sites -/

/-- The derivation `A ↦ i [H_Λ, A]`. -/
def localGenerator (Λ : Finset (Site d)) :
    QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice :=
  SpinEvolution.generator (localHamiltonian C Λ)

lemma localDynamics_generator (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    localDynamics C Λ t A = NormedSpace.exp ((t : ℂ) • localGenerator C Λ) A := by
  rw [localGenerator, SpinEvolution.exp_generator]
  simp only [localDynamics, mul_comm (t : ℂ) Complex.I]

/-- The contribution `-i (J(y - x) / 2) [S_x · S_y, A]` of the ordered pair `e = (x, y)`. -/
def pairTerm (e : Site d × Site d) (A : QuasiLocal d C.S_twice) : QuasiLocal d C.S_twice :=
  ((C.J (e.2 - e.1) / 2 : ℝ) : ℂ) • commutatorTerm d C.S_twice e A

lemma localGenerator_eq_sum (Λ : Finset (Site d)) (A : QuasiLocal d C.S_twice) :
    localGenerator C Λ A = ∑ e ∈ Λ ×ˢ Λ, pairTerm C e A := by
  rw [Finset.sum_product, localGenerator, SpinEvolution.generator_apply, localHamiltonian_eq_bond]
  simp only [Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [pairTerm, commutatorTerm, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
  congr 1
  push_cast
  ring

lemma coupling_eq_zero {v : Site d} (hv : v ∉ C.support) : C.J v = 0 :=
  le_antisymm (not_lt.mp fun h => hv ((C.hJ_support v).mpr h)) (C.hJ_nonneg v)

lemma wSite_nonneg : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v

lemma coupling_le_wSite (v : Site d) : C.J v ≤ C.wSite := by
  by_cases hv : v ∈ C.support
  · exact Finset.single_le_sum (f := C.J) (fun w _ => C.hJ_nonneg w) hv
  · rw [coupling_eq_zero C hv]; exact wSite_nonneg C

lemma norm_pairTerm_le (e : Site d × Site d) (A : QuasiLocal d C.S_twice) :
    ‖pairTerm C e A‖ ≤ C.wSite * bondBound d C.S_twice * ‖A‖ := by
  have hJ := C.hJ_nonneg (e.2 - e.1)
  have hb : 0 ≤ 2 * bondBound d C.S_twice * ‖A‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (OAI.Heisenberg.bondBound_nonneg _ _)) (norm_nonneg _)
  rw [pairTerm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ C.wSite / 2 * (2 * bondBound d C.S_twice * ‖A‖) :=
      mul_le_mul (by linarith [coupling_le_wSite C (e.2 - e.1)])
        (OAI.Heisenberg.norm_commutatorTerm_le _ _ _ _) (norm_nonneg _)
        (by linarith [wSite_nonneg C])
    _ = _ := by ring

lemma pairTerm_mem {F : Finset (Site d)} (e : Site d × Site d) {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localAlgebra d C.S_twice (F : Set (Site d))) :
    pairTerm C e A ∈ localAlgebra d C.S_twice (↑(F ∪ {e.1, e.2}) : Set (Site d)) :=
  (localAlgebra d C.S_twice _).smul_mem (OAI.Heisenberg.commutatorTerm_mem e hA) _

/-- The pairs in `Λ` that interact and meet `F`. -/
def activePairs (Λ F : Finset (Site d)) : Finset (Site d × Site d) :=
  (Λ ×ˢ Λ).filter fun e => e.2 - e.1 ∈ C.support ∧ (e.1 ∈ F ∨ e.2 ∈ F)

/-- All interacting pairs that meet `F`. -/
def incidentPairs (F : Finset (Site d)) : Finset (Site d × Site d) :=
  (F ×ˢ C.support).image (fun p => (p.1, p.1 + p.2)) ∪
    (F ×ˢ C.support).image (fun p => (p.1 - p.2, p.1))

lemma mem_incidentPairs {F : Finset (Site d)} {e : Site d × Site d}
    (hv : e.2 - e.1 ∈ C.support) (hF : e.1 ∈ F ∨ e.2 ∈ F) : e ∈ incidentPairs C F := by
  rw [incidentPairs, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases hF with h | h
  · exact Or.inl ⟨(e.1, e.2 - e.1), Finset.mem_product.mpr ⟨h, hv⟩, by simp⟩
  · exact Or.inr ⟨(e.2, e.2 - e.1), Finset.mem_product.mpr ⟨h, hv⟩, by simp⟩

lemma card_incidentPairs_le (F : Finset (Site d)) :
    (incidentPairs C F).card ≤ 2 * C.support.card * F.card := by
  refine (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le
    Finset.card_image_le).trans (le_of_eq ?_))
  rw [Finset.card_product]
  ring

lemma card_activePairs_le (Λ F : Finset (Site d)) :
    (activePairs C Λ F).card ≤ 2 * C.support.card * F.card := by
  refine (Finset.card_le_card fun e he => ?_).trans (card_incidentPairs_le C F)
  obtain ⟨_, hv, hF⟩ := Finset.mem_filter.mp he
  exact mem_incidentPairs C hv hF

lemma localGenerator_eq_activeSum (Λ F : Finset (Site d)) {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localAlgebra d C.S_twice (F : Set (Site d))) :
    localGenerator C Λ A = ∑ e ∈ activePairs C Λ F, pairTerm C e A := by
  rw [localGenerator_eq_sum]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  by_cases hv : e.2 - e.1 ∈ C.support
  · have hF : ¬ (e.1 ∈ F ∨ e.2 ∈ F) := fun hF => hn (Finset.mem_filter.mpr ⟨he, hv, hF⟩)
    rw [pairTerm, OAI.Heisenberg.commutatorTerm_eq_zero hA (not_or.mp hF).1 (not_or.mp hF).2,
      smul_zero]
  · rw [pairTerm, coupling_eq_zero C hv]
    simp

/-- A commutator with `H_Λ` splits into local pieces with one more site, with a bound that does not
depend on `Λ`. -/
lemma localGenerator_localDecomposition (Λ : Finset (Site d)) :
    SpinEvolution.LocalDecomposition (localGenerator C Λ) (SupportedOnAtMost d C.S_twice)
      (2 * C.support.card * (C.wSite * bondBound d C.S_twice)) := by
  have hw : 0 ≤ C.wSite * bondBound d C.S_twice :=
    mul_nonneg (wSite_nonneg C) (OAI.Heisenberg.bondBound_nonneg _ _)
  constructor
  · exact mul_nonneg (by positivity) hw
  · rintro k A ⟨F, hk, hA⟩
    let I := activePairs C Λ F
    let e : I ≃ Fin I.card := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
    let g : Fin I.card → QuasiLocal d C.S_twice := fun j => pairTerm C (e.symm j) A
    have hg : ∑ j, g j = ∑ x ∈ I, pairTerm C x A := by
      calc
        ∑ j, g j = ∑ x : I, pairTerm C x A := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        _ = _ := Finset.sum_coe_sort I (fun x => pairTerm C x A)
    refine ⟨I.card, g, ?_, ?_, ?_⟩
    · rw [hg]; exact localGenerator_eq_activeSum C Λ F hA
    · intro j
      refine ⟨F ∪ {(e.symm j).val.1, (e.symm j).val.2}, ?_, pairTerm_mem C _ hA⟩
      exact (OAI.Heisenberg.card_union_edge_le F
        (Finset.mem_filter.mp (e.symm j).property).2.2).trans (by omega)
    · have hcard : I.card ≤ 2 * C.support.card * (k + 1) :=
        (card_activePairs_le C Λ F).trans (Nat.mul_le_mul_left _ hk)
      calc
        ∑ j, ‖g j‖ ≤ ∑ _ : Fin I.card, C.wSite * bondBound d C.S_twice * ‖A‖ :=
          Finset.sum_le_sum (fun j _ => norm_pairTerm_le C _ _)
        _ = (I.card : ℝ) * (C.wSite * bondBound d C.S_twice * ‖A‖) := by simp
        _ ≤ (2 * C.support.card * (k + 1) : ℝ) * (C.wSite * bondBound d C.S_twice * ‖A‖) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hcard
          · exact mul_nonneg hw (norm_nonneg _)
        _ = _ := by ring

/-! ### The powers of the generator do not depend on a large volume -/

/-- The sites of all interacting pairs that meet `F`. -/
def interactionNeighborhood (F : Finset (Site d)) : Finset (Site d) :=
  (incidentPairs C F).image Prod.fst ∪ (incidentPairs C F).image Prod.snd

lemma activePairs_stable (Λ F : Finset (Site d)) (hΛ : interactionNeighborhood C F ⊆ Λ) :
    activePairs C Λ F = activePairs C (interactionNeighborhood C F) F := by
  ext e
  simp only [activePairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨_, hv, hF⟩
    have he := mem_incidentPairs C hv hF
    exact ⟨⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩, hv, hF⟩
  · rintro ⟨he, hv, hF⟩
    exact ⟨⟨hΛ he.1, hΛ he.2⟩, hv, hF⟩

lemma localGenerator_stable (Λ F : Finset (Site d)) (hΛ : interactionNeighborhood C F ⊆ Λ)
    {A : QuasiLocal d C.S_twice} (hA : A ∈ localAlgebra d C.S_twice (F : Set (Site d))) :
    localGenerator C Λ A = localGenerator C (interactionNeighborhood C F) A := by
  rw [localGenerator_eq_activeSum C Λ F hA,
    localGenerator_eq_activeSum C (interactionNeighborhood C F) F hA, activePairs_stable C Λ F hΛ]

lemma localGenerator_local (Λ F : Finset (Site d)) {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localAlgebra d C.S_twice (F : Set (Site d))) :
    localGenerator C Λ A ∈ localAlgebra d C.S_twice (↑(F ∪ Λ) : Set (Site d)) := by
  rw [localGenerator_eq_sum]
  apply Subalgebra.sum_mem
  intro e he
  have hv := Finset.mem_product.mp he
  apply OAI.Heisenberg.localAlgebra_mono (F := (↑(F ∪ {e.1, e.2}) : Set (Site d))) ?_
    (pairTerm_mem C e hA)
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with hF | rfl | rfl
  · exact Or.inl hF
  · exact Or.inr hv.1
  · exact Or.inr hv.2

theorem localGenerator_pow_stabilizes (F : Finset (Site d)) {A : QuasiLocal d C.S_twice}
    (hA : A ∈ localAlgebra d C.S_twice (F : Set (Site d))) (n : ℕ) :
    ∃ B : QuasiLocal d C.S_twice, ∀ᶠ m : ℕ in atTop,
      ((localGenerator C (cube d m)) ^ n) A = B := by
  let : Monoid (QuasiLocal d C.S_twice →L[ℂ] QuasiLocal d C.S_twice) := inferInstance
  have hh : ∀ n : ℕ, ∃ (G : Finset (Site d)) (B : QuasiLocal d C.S_twice),
      B ∈ localAlgebra d C.S_twice (G : Set (Site d)) ∧
      ∀ᶠ m : ℕ in atTop, ((localGenerator C (cube d m)) ^ n) A = B := by
    intro n
    induction n with
    | zero => exact ⟨F, A, hA, by simp⟩
    | succ n ih =>
      obtain ⟨G, B, hB, hlim⟩ := ih
      refine ⟨G ∪ interactionNeighborhood C G, localGenerator C (interactionNeighborhood C G) B,
        localGenerator_local C _ G hB, ?_⟩
      filter_upwards [hlim, OAI.Heisenberg.eventually_subset_box (interactionNeighborhood C G)]
        with m hm hmG
      rw [pow_succ', mul_apply_eq_comp, hm]
      exact localGenerator_stable C _ G hmG hB
  obtain ⟨_, B, _, hlim⟩ := hh n
  exact ⟨B, hlim⟩

/-! ### The limit -/

theorem localDynamics_tendsto {d : ℕ} (C : HeisenbergFerromagnet.FiniteRangeCoupling d) (t : ℝ)
    (A : OAI.Heisenberg.QuasiLocal d C.S_twice) :
    Filter.Tendsto (fun N : ℕ => HeisenbergDyson.localDynamics C (HeisenbergDyson.cube d N) t A) Filter.atTop
      (nhds (HeisenbergDyson.dynamics C t A)) := by
  let K : ℝ := 2 * C.support.card * (C.wSite * bondBound d C.S_twice)
  have hK : 0 ≤ K := (localGenerator_localDecomposition C ∅).nonneg
  let δ : ℝ := 1 / (K + 1)
  have hδ : 0 < δ := one_div_pos.mpr (by linarith)
  have hs : ∀ t : ℝ, |t| < δ → ∀ A : QuasiLocal d C.S_twice, ∃ B,
      Tendsto (fun N => localDynamics C (cube d N) t A) atTop (𝓝 B) := by
    intro t ht
    apply IsometricLimits.limit_on_dense (fun N => localDynamics C (cube d N) t)
      (fun N => localDynamics_isometry C _ _) (OAI.Heisenberg.localCore d C.S_twice)
      (OAI.Heisenberg.localCore_dense d C.S_twice)
    intro A hA
    obtain ⟨F, hF⟩ := OAI.Heisenberg.localCore_finite_support hA
    have hz : ‖(t : ℂ)‖ * K < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp ht
      nlinarith [abs_nonneg t]
    have hh := SpinEvolution.local_exponential_converges
      (fun N => localGenerator C (cube d N)) (SupportedOnAtMost d C.S_twice) K
      (fun N => localGenerator_localDecomposition C (cube d N)) F.card A
      ⟨F, Nat.le_succ _, hF⟩ (t : ℂ) hz (localGenerator_pow_stabilizes C F hF)
    simpa only [← localDynamics_generator] using hh
  have hall := IsometricLimits.all_times (fun N => localDynamics C (cube d N))
    (fun N t => localDynamics_isometry C _ _)
    (fun N A => localDynamics_zero C _ _)
    (fun N s t A => localDynamics_group C _ _ _ _) δ hδ hs
  exact tendsto_nhds_limUnder (hall t A)

/-! ### The infinite-volume dynamics is an isometric star homomorphism -/

theorem dynamics_add (t : ℝ) (A B : QuasiLocal d C.S_twice) :
    dynamics C t (A + B) = dynamics C t A + dynamics C t B :=
  tendsto_nhds_unique (localDynamics_tendsto C t (A + B)) <| by
    simpa only [localDynamics_add] using
      (localDynamics_tendsto C t A).add (localDynamics_tendsto C t B)

theorem dynamics_smul (t : ℝ) (c : ℂ) (A : QuasiLocal d C.S_twice) :
    dynamics C t (c • A) = c • dynamics C t A :=
  tendsto_nhds_unique (localDynamics_tendsto C t (c • A)) <| by
    simpa only [localDynamics_smul] using (localDynamics_tendsto C t A).const_smul c

theorem dynamics_sub (t : ℝ) (A B : QuasiLocal d C.S_twice) :
    dynamics C t (A - B) = dynamics C t A - dynamics C t B :=
  tendsto_nhds_unique (localDynamics_tendsto C t (A - B)) <| by
    simpa only [localDynamics_sub] using
      (localDynamics_tendsto C t A).sub (localDynamics_tendsto C t B)

theorem dynamics_one (t : ℝ) : dynamics C t 1 = 1 :=
  tendsto_nhds_unique (localDynamics_tendsto C t 1) <| by
    simpa only [localDynamics_one] using tendsto_const_nhds

theorem dynamics_mul (t : ℝ) (A B : QuasiLocal d C.S_twice) :
    dynamics C t (A * B) = dynamics C t A * dynamics C t B :=
  tendsto_nhds_unique (localDynamics_tendsto C t (A * B)) <| by
    simpa only [localDynamics_mul] using
      (localDynamics_tendsto C t A).mul (localDynamics_tendsto C t B)

theorem dynamics_star (t : ℝ) (A : QuasiLocal d C.S_twice) :
    dynamics C t (star A) = star (dynamics C t A) :=
  tendsto_nhds_unique (localDynamics_tendsto C t (star A)) <| by
    simpa only [localDynamics_star] using (localDynamics_tendsto C t A).star

theorem norm_dynamics (t : ℝ) (A : QuasiLocal d C.S_twice) : ‖dynamics C t A‖ = ‖A‖ :=
  tendsto_nhds_unique (localDynamics_tendsto C t A).norm <| by
    simpa only [norm_localDynamics] using tendsto_const_nhds

theorem dynamics_isometry (t : ℝ) : Isometry (dynamics C t) := by
  apply Isometry.of_dist_eq
  intro A B
  simp only [dist_eq_norm, ← dynamics_sub, norm_dynamics]

end HeisenbergDyson
