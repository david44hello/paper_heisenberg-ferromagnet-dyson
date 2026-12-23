-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Equilibrium

/-!
# Averages over cubes in ergodic states
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology OAI.Heisenberg

namespace HeisenbergDyson

variable {d ℓ : ℕ}

/-- The average of the translates of `A` over the cube `{0, ..., n}^d`. -/
def boxAverage (n : ℕ) (A : QuasiLocal d ℓ) : QuasiLocal d ℓ :=
  ((((n : ℝ) + 1) ^ d)⁻¹ : ℂ) • ∑ x ∈ corner d n, translation d ℓ x A

private lemma site0_eq_zero (x : Site 0) : x = 0 :=
  funext fun i => i.elim0

private lemma level1_eq (x : Level 1) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  rcases n with _ | _ | n
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma star_matrixUnit (d ℓ : ℕ) (x : Site d) (a b : Level ℓ) :
    star (matrixUnit d ℓ x a b) = matrixUnit d ℓ x b a := by
  change star ((l2Projection (fun c : Configuration d ℓ => c x = a)) *
      (l2Reindex (configPerm d ℓ x (Equiv.swap a b))).toContinuousLinearEquiv.toContinuousLinearMap) = _
  rw [star_mul, star_l2Projection, star_l2Reindex]
  ext v c
  change (l2Reindex (configPerm d ℓ x (Equiv.swap a b)).symm)
      (l2Projection (fun c : Configuration d ℓ => c x = a) v) c =
    matrixUnit d ℓ x b a v c
  rw [l2Reindex_apply, l2Projection_apply, matrixUnit_apply, Equiv.symm_symm]
  have hcp : configPerm d ℓ x (Equiv.swap a b) c = c.update x (Equiv.swap a b (c x)) := rfl
  rw [hcp]
  have hupd : (c.update x (Equiv.swap a b (c x))) x = Equiv.swap a b (c x) := by
    simp [Finsupp.update_apply]
  rw [hupd]
  by_cases h : c x = b
  · rw [h, Equiv.swap_apply_right, if_pos rfl, if_pos rfl]
  · have hne : Equiv.swap a b (c x) ≠ a := fun heq =>
      h ((Equiv.swap a b).injective (heq.trans (Equiv.swap_apply_right a b).symm))
    rw [if_neg hne, if_neg h]

private lemma star_localUnit (d ℓ : ℕ) (x : Site d) (a b : Level ℓ) :
    star (localUnit d ℓ x a b) = localUnit d ℓ x b a := by
  apply Subtype.ext
  exact star_matrixUnit d ℓ x a b

private def singleSiteSubalg : StarSubalgebra ℂ (QuasiLocal 0 1) where
  carrier := {A | ∃ c : Level 1 → Level 1 → ℂ,
    A = ∑ a : Level 1, ∑ b : Level 1, c a b • localUnit 0 1 0 a b}
  zero_mem' := ⟨fun _ _ => 0, by simp⟩
  one_mem' := by
    refine ⟨fun a b => if a = b then 1 else 0, ?_⟩
    have h : (∑ a : Level 1, ∑ b : Level 1,
        (if a = b then (1 : ℂ) else 0) • localUnit 0 1 0 a b) =
        ∑ a : Level 1, localUnit 0 1 0 a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm (b : Level 1) :
          (if a = b then (1 : ℂ) else 0) • localUnit 0 1 0 a b =
            if a = b then localUnit 0 1 0 a b else 0 := by
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [h, localUnit_diagonal_sum]
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    refine ⟨fun a b => c a b + d a b, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    refine ⟨fun a l => ∑ b : Level 1, c a b * d b l, ?_⟩
    calc (∑ a : Level 1, ∑ b : Level 1, c a b • localUnit 0 1 0 a b) *
         (∑ k : Level 1, ∑ l : Level 1, d k l • localUnit 0 1 0 k l)
        = ∑ a : Level 1, ∑ b : Level 1, ∑ k : Level 1, ∑ l : Level 1,
            (c a b * d k l) • (localUnit 0 1 0 a b * localUnit 0 1 0 k l) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul]
      _ = ∑ a : Level 1, ∑ b : Level 1, ∑ l : Level 1,
            (c a b * d b l) • localUnit 0 1 0 a l := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp_rw [localUnit_mul_same]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hterm (k : Level 1) :
              (c a b * d k l) • (if b = k then localUnit 0 1 0 a l else 0) =
                if b = k then (c a b * d k l) • localUnit 0 1 0 a l else 0 := by
            split_ifs <;> simp
          simp_rw [hterm]
          simp
      _ = ∑ a : Level 1, ∑ l : Level 1,
            (∑ b : Level 1, c a b * d b l) • localUnit 0 1 0 a l := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_smul]
  algebraMap_mem' := by
    intro r
    refine ⟨fun a b => if a = b then r else 0, ?_⟩
    have h : (∑ a : Level 1, ∑ b : Level 1,
        (if a = b then r else 0) • localUnit 0 1 0 a b) =
        r • ∑ a : Level 1, localUnit 0 1 0 a a := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm (b : Level 1) :
          (if a = b then r else 0) • localUnit 0 1 0 a b =
            if a = b then r • localUnit 0 1 0 a b else 0 := by
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [h, localUnit_diagonal_sum, Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun a b => star (c b a), ?_⟩
    simp only [star_sum, star_smul, star_localUnit]
    rw [Finset.sum_comm]

private lemma mem_singleSiteSubalg_of_localCore {A : QuasiLocal 0 1} (hA : A ∈ localCore 0 1) :
    A ∈ singleSiteSubalg := by
  have hle : localCore 0 1 ≤ singleSiteSubalg := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨x, a, b, rfl⟩
    rw [site0_eq_zero x]
    refine ⟨fun i j => if i = a ∧ j = b then 1 else 0, ?_⟩
    have h1 (i : Level 1) : (∑ j : Level 1,
        (if i = a ∧ j = b then (1 : ℂ) else 0) • localUnit 0 1 0 i j) =
        if i = a then localUnit 0 1 0 a b else 0 := by
      by_cases hi : i = a
      · subst hi
        rw [if_pos rfl]
        refine (Finset.sum_eq_single b ?_ ?_).trans ?_
        · intro j _ hjb
          rw [if_neg (fun h => hjb h.2), zero_smul]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
        · rw [if_pos ⟨rfl, rfl⟩, one_smul]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg (fun h => hi h.1), zero_smul]
    symm
    refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
    exact (Finset.sum_eq_single a (fun i _ hia => if_neg hia)
      (fun ha => absurd (Finset.mem_univ a) ha)).trans (if_pos rfl)
  exact hle hA

private lemma functional_ext_localUnit {f g : QuasiLocal 0 1 →L[ℂ] ℂ}
    (h : ∀ a b : Level 1, f (localUnit 0 1 0 a b) = g (localUnit 0 1 0 a b)) : f = g := by
  have hsub : (localCore 0 1 : Set (QuasiLocal 0 1)) ⊆ {A | f A = g A} := by
    intro A hA
    rcases mem_singleSiteSubalg_of_localCore hA with ⟨c, rfl⟩
    simp only [Set.mem_setOf_eq, map_sum, map_smul, h]
  have hcl : IsClosed {A : QuasiLocal 0 1 | f A = g A} :=
    isClosed_eq f.continuous g.continuous
  have huniv : ({A : QuasiLocal 0 1 | f A = g A} : Set (QuasiLocal 0 1)) = Set.univ := by
    rw [← Set.univ_subset_iff, ← (localCore_dense 0 1).closure_eq]
    exact closure_minimal hsub hcl
  ext A
  have hmem : A ∈ ({A : QuasiLocal 0 1 | f A = g A} : Set (QuasiLocal 0 1)) := by
    rw [huniv]
    trivial
  exact hmem

private def zeroConfig : Configuration 0 1 := 0

private def pureState0 : State 0 1 :=
  vectorState (configVector zeroConfig) (norm_configVector zeroConfig)

private lemma pureState0_localUnit (a b : Level 1) :
    pureState0.functional (localUnit 0 1 0 a b) = if a = 0 ∧ b = 0 then 1 else 0 := by
  change vectorFunctional (configVector zeroConfig) (localUnit 0 1 0 a b) = _
  rw [vectorFunctional_configVector]
  change matrixUnit 0 1 0 a b (configVector zeroConfig) zeroConfig = _
  rw [matrixUnit_configVector]
  have hz : zeroConfig 0 = 0 := Finsupp.zero_apply
  rw [hz]
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl, configVector_apply]
    by_cases ha : a = 0
    · subst ha
      have hupd : zeroConfig.update 0 0 = zeroConfig := by
        rw [← hz]
        simp [Finsupp.update_self]
      rw [hupd, if_pos rfl, if_pos ⟨rfl, rfl⟩]
    · have hne : zeroConfig ≠ zeroConfig.update 0 a := by
        intro h
        have h0 : zeroConfig 0 = (zeroConfig.update 0 a) 0 := congrArg (fun f => f 0) h
        simp [Finsupp.update_apply, hz] at h0
        exact ha h0.symm
      rw [if_neg hne, if_neg (fun h => ha h.1)]
  · have hne : (0 : Level 1) ≠ b := fun h => hb h.symm
    rw [if_neg hne, if_neg (fun h => hb h.2)]
    simp

private lemma translationInvariant_zero (η : State 0 1) : TranslationInvariant η := by
  intro x A
  rw [site0_eq_zero x, translation_zero]

private lemma e00_add_e11 :
    localUnit 0 1 0 0 0 + localUnit 0 1 0 1 1 = 1 := by
  have h : ∑ a : Fin 2, localUnit 0 1 0 a a = 1 := localUnit_diagonal_sum 0 1 0
  rwa [Fin.sum_univ_two] at h

private lemma star_mul_two_by_two {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (e00 e01 e10 e11 : E)
    (hs00 : star e00 = e00) (hs01 : star e01 = e10)
    (h00 : e00 * e00 = e00) (h01 : e00 * e01 = e01)
    (h10 : e10 * e00 = e10) (h11 : e10 * e01 = e11) (z : ℂ) :
    star (e00 + z • e01) * (e00 + z • e01) =
      e00 + z • e01 + star z • e10 + (star z * z) • e11 := by
  rw [star_add, star_smul, hs00, hs01, add_mul, mul_add, mul_add,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul,
    h00, h01, h10, h11, ← add_assoc]

private lemma localUnit_test_star_mul (z : ℂ) :
    star (localUnit 0 1 0 0 0 + z • localUnit 0 1 0 0 1) *
        (localUnit 0 1 0 0 0 + z • localUnit 0 1 0 0 1) =
      localUnit 0 1 0 0 0 + z • localUnit 0 1 0 0 1 +
        star z • localUnit 0 1 0 1 0 + (star z * z) • localUnit 0 1 0 1 1 :=
  star_mul_two_by_two _ _ _ _
    (star_localUnit 0 1 0 0 0)
    (star_localUnit 0 1 0 0 1)
    (by rw [localUnit_mul_same, if_pos rfl])
    (by rw [localUnit_mul_same, if_pos rfl])
    (by rw [localUnit_mul_same, if_pos rfl])
    (by rw [localUnit_mul_same, if_pos rfl])
    z

private lemma eval_test_combo {E : Type*} [Add E] [SMul ℂ E]
    (f : E → ℂ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x)
    (e00 e01 e10 e11 : E) (h00 : f e00 = 1) (h11 : f e11 = 0) (z : ℂ) :
    f (e00 + z • e01 + star z • e10 + (star z * z) • e11) =
      1 + z * f e01 + star z * f e10 := by
  rw [hadd, hadd, hadd, hsmul, hsmul, hsmul, h00, h11,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma state_test_eval (η : State 0 1)
    (h00 : η.functional (localUnit 0 1 0 0 0) = 1)
    (h11 : η.functional (localUnit 0 1 0 1 1) = 0) (z : ℂ) :
    η.functional (star (localUnit 0 1 0 0 0 + z • localUnit 0 1 0 0 1) *
        (localUnit 0 1 0 0 0 + z • localUnit 0 1 0 0 1)) =
      1 + z * η.functional (localUnit 0 1 0 0 1) +
        star z * η.functional (localUnit 0 1 0 1 0) := by
  rw [localUnit_test_star_mul z]
  exact eval_test_combo (fun A => η.functional A)
    (fun x y => by simp only [map_add])
    (fun c x => by simp only [map_smul])
    _ _ _ _ h00 h11 z

private lemma complex_offdiag_zero {u v : ℂ}
    (hpos : ∀ z : ℂ, (1 + z * u + star z * v).im = 0 ∧ 0 ≤ (1 + z * u + star z * v).re) :
    u = 0 ∧ v = 0 := by
  have hreal (t : ℝ) : t * u.im + t * v.im = 0 ∧ 0 ≤ 1 + t * u.re + t * v.re := by
    have h := hpos (t : ℂ)
    have hstar : star (t : ℂ) = (t : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hstar] at h
    have h1' : (1 + (t : ℂ) * u + (t : ℂ) * v).im = t * u.im + t * v.im := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2' : (1 + (t : ℂ) * u + (t : ℂ) * v).re = 1 + t * u.re + t * v.re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1', h2'] at h
    exact h
  have himag (t : ℝ) : t * u.re - t * v.re = 0 ∧ 0 ≤ 1 - t * u.im + t * v.im := by
    have h := hpos ((t : ℂ) * Complex.I)
    have hstar : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar] at h
    have h1' : (1 + ((t : ℂ) * Complex.I) * u + (-((t : ℂ) * Complex.I)) * v).im =
        t * u.re - t * v.re := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.one_re, Complex.mul_re, Complex.neg_re]
      ring
    have h2' : (1 + ((t : ℂ) * Complex.I) * u + (-((t : ℂ) * Complex.I)) * v).re =
        1 - t * u.im + t * v.im := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.one_re, Complex.mul_re, Complex.neg_re]
      ring
    rw [h1', h2'] at h
    exact h
  have h1 : u.im + v.im = 0 := by linarith [(hreal 1).1]
  have h2 : u.re - v.re = 0 := by linarith [(himag 1).1]
  have h3 : u.re + v.re = 0 := by
    by_contra hne
    have h := (hreal (-2 / (u.re + v.re))).2
    have hcalc : (-2 / (u.re + v.re)) * u.re + (-2 / (u.re + v.re)) * v.re = -2 := by
      rw [← mul_add, div_mul_cancel₀ _ hne]
    linarith
  have h4 : v.im - u.im = 0 := by
    by_contra hne
    have h := (himag (-2 / (v.im - u.im))).2
    have hcalc : -((-2 / (v.im - u.im)) * u.im) + (-2 / (v.im - u.im)) * v.im = -2 := by
      have hfac : -((-2 / (v.im - u.im)) * u.im) + (-2 / (v.im - u.im)) * v.im =
          (-2 / (v.im - u.im)) * (v.im - u.im) := by ring
      rw [hfac, div_mul_cancel₀ _ hne]
    linarith
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp only [Complex.zero_re, Complex.zero_im] <;> linarith

private lemma state_eq_pureState0_of_e11_zero (η : State 0 1)
    (h11 : η.functional (localUnit 0 1 0 1 1) = 0) :
    η.functional = pureState0.functional := by
  have h00 : η.functional (localUnit 0 1 0 0 0) = 1 := by
    have h := congrArg η.functional e00_add_e11
    rw [map_add, h11, add_zero, η.normalized] at h
    exact h
  have hoff : η.functional (localUnit 0 1 0 0 1) = 0 ∧
      η.functional (localUnit 0 1 0 1 0) = 0 := by
    apply complex_offdiag_zero
    intro z
    have hp := η.positive (localUnit 0 1 0 0 0 + z • localUnit 0 1 0 0 1)
    rwa [state_test_eval η h00 h11 z] at hp
  have h10 : (1 : Level 1) ≠ 0 := by decide
  apply functional_ext_localUnit
  intro a b
  rw [pureState0_localUnit]
  rcases level1_eq a with rfl | rfl <;> rcases level1_eq b with rfl | rfl
  · rw [h00, if_pos ⟨rfl, rfl⟩]
  · rw [hoff.1, if_neg (fun h => h10 h.2)]
  · rw [hoff.2, if_neg (fun h => h10 h.1)]
  · rw [h11, if_neg (fun h => h10 h.1)]

private lemma pureState0_ergodic : IsErgodic pureState0 := by
  refine ⟨translationInvariant_zero pureState0, ?_⟩
  intro ω₁ ω₂ _ _ s hs0 hs1 hω
  have hpos1 := ω₁.positive (localUnit 0 1 0 1 1)
  have hpos2 := ω₂.positive (localUnit 0 1 0 1 1)
  have hidem : star (localUnit 0 1 0 1 1) * localUnit 0 1 0 1 1 = localUnit 0 1 0 1 1 := by
    rw [star_localUnit, localUnit_mul_same, if_pos rfl]
  rw [hidem] at hpos1 hpos2
  have h10 : (1 : Level 1) ≠ 0 := by decide
  have h0 : pureState0.functional (localUnit 0 1 0 1 1) = 0 := by
    rw [pureState0_localUnit, if_neg (fun h => h10 h.1)]
  have heq := congrArg (fun f : QuasiLocal 0 1 →L[ℂ] ℂ => f (localUnit 0 1 0 1 1)) hω
  simp only [h0, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hm1 : 0 ≤ s * (ω₁.functional (localUnit 0 1 0 1 1)).re :=
    mul_nonneg (le_of_lt hs0) hpos1.2
  have hm2 : 0 ≤ (1 - s) * (ω₂.functional (localUnit 0 1 0 1 1)).re :=
    mul_nonneg (by linarith) hpos2.2
  have h1mul : s * (ω₁.functional (localUnit 0 1 0 1 1)).re = 0 := by linarith
  have h2mul : (1 - s) * (ω₂.functional (localUnit 0 1 0 1 1)).re = 0 := by linarith
  have h1re : (ω₁.functional (localUnit 0 1 0 1 1)).re = 0 :=
    (mul_eq_zero.mp h1mul).resolve_left (ne_of_gt hs0)
  have h2re : (ω₂.functional (localUnit 0 1 0 1 1)).re = 0 :=
    (mul_eq_zero.mp h2mul).resolve_left (sub_ne_zero.mpr (ne_of_gt hs1))
  have h1 : ω₁.functional (localUnit 0 1 0 1 1) = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]; exact h1re
    · rw [Complex.zero_im]; exact hpos1.1
  have h2 : ω₂.functional (localUnit 0 1 0 1 1) = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]; exact h2re
    · rw [Complex.zero_im]; exact hpos2.1
  exact ⟨state_eq_pureState0_of_e11_zero ω₁ h1, state_eq_pureState0_of_e11_zero ω₂ h2⟩

private lemma add_sq_eq_one {E : Type*} [Ring E] (a b c d : E)
    (h1 : a * a = 0) (h2 : a * b = c) (h3 : b * a = d) (h4 : b * b = 0) (hcd : c + d = 1) :
    (a + b) * (a + b) = 1 := by
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, zero_add, add_zero, hcd]

private def sigmaX0 : QuasiLocal 0 1 :=
  localUnit 0 1 0 0 1 + localUnit 0 1 0 1 0

private lemma star_sigmaX0 : star sigmaX0 = sigmaX0 := by
  show star (localUnit 0 1 0 0 1 + localUnit 0 1 0 1 0) =
    localUnit 0 1 0 0 1 + localUnit 0 1 0 1 0
  rw [star_add, star_localUnit, star_localUnit, add_comm]

private lemma sigmaX0_mul_self : sigmaX0 * sigmaX0 = 1 := by
  have h01 : (0 : Level 1) ≠ 1 := by decide
  have h10 : (1 : Level 1) ≠ 0 := by decide
  exact add_sq_eq_one
    (localUnit 0 1 0 0 1) (localUnit 0 1 0 1 0)
    (localUnit 0 1 0 0 0) (localUnit 0 1 0 1 1)
    (by rw [localUnit_mul_same, if_neg h10])
    (by rw [localUnit_mul_same, if_pos rfl])
    (by rw [localUnit_mul_same, if_pos rfl])
    (by rw [localUnit_mul_same, if_neg h01])
    e00_add_e11

private lemma boxAverage_dim_zero (n : ℕ) (A : QuasiLocal 0 1) :
    boxAverage n A = A := by
  have hc : corner 0 n = {0} := by
    ext x
    simp only [corner, Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ => site0_eq_zero x, fun _ i => i.elim0⟩
  rw [boxAverage, hc, Finset.sum_singleton, translation_zero]
  simp only [pow_zero, Complex.ofReal_one, inv_one, one_smul]

private lemma pureState0_sigmaX0 : pureState0.functional sigmaX0 = 0 := by
  have h10 : (1 : Level 1) ≠ 0 := by decide
  change pureState0.functional (localUnit 0 1 0 0 1 + localUnit 0 1 0 1 0) = 0
  rw [map_add, pureState0_localUnit, pureState0_localUnit,
    if_neg (fun h => h10 h.2), if_neg (fun h => h10 h.1), add_zero]

private lemma ergodic_average_counterexample :
    ∃ (ω : State 0 1) (A : QuasiLocal 0 1), IsErgodic ω ∧ star A = A ∧
      ¬ Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
          (𝓝 (ω.functional A ^ 2)) := by
  refine ⟨pureState0, sigmaX0, pureState0_ergodic, star_sigmaX0, ?_⟩
  intro hlim
  have hval : (fun n => pureState0.functional (boxAverage n sigmaX0 * boxAverage n sigmaX0)) =
      fun _ => (1 : ℂ) := by
    funext n
    rw [boxAverage_dim_zero n sigmaX0, sigmaX0_mul_self, pureState0.normalized]
  rw [hval, pureState0_sigmaX0, zero_pow (by norm_num : 2 ≠ 0)] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-! ### Helper lemmas avoiding typeclass-diamond timeouts on `QuasiLocal d ℓ` -/

private lemma clm_add (f : QuasiLocal d ℓ →L[ℂ] ℂ) (X Y : QuasiLocal d ℓ) :
    f (X + Y) = f X + f Y :=
  f.toLinearMap.map_add' X Y

private lemma clm_smul (f : QuasiLocal d ℓ →L[ℂ] ℂ) (c : ℂ) (X : QuasiLocal d ℓ) :
    f (c • X) = c * f X := by
  have h : f (c • X) = (RingHom.id ℂ c) • f X := f.toLinearMap.map_smul' c X
  rw [h, RingHom.id_apply, smul_eq_mul]

private lemma clm_zero (f : QuasiLocal d ℓ →L[ℂ] ℂ) : f 0 = 0 := by
  have h := clm_smul f 0 0
  rw [zero_smul, zero_mul] at h
  exact h

private lemma clm_sub (f : QuasiLocal d ℓ →L[ℂ] ℂ) (X Y : QuasiLocal d ℓ) :
    f (X - Y) = f X - f Y := by
  have h := clm_add f (X - Y) Y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma clm_sum {ι : Type*} (f : QuasiLocal d ℓ →L[ℂ] ℂ) (s : Finset ι)
    (g : ι → QuasiLocal d ℓ) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, clm_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, clm_add, ih]

private lemma clm_add_apply (f g : QuasiLocal d ℓ →L[ℂ] ℂ) (X : QuasiLocal d ℓ) :
    (f + g) X = f X + g X :=
  ContinuousLinearMap.add_apply f g X

private lemma clm_sub_apply (f g : QuasiLocal d ℓ →L[ℂ] ℂ) (X : QuasiLocal d ℓ) :
    (f - g) X = f X - g X := rfl

private lemma clm_smul_apply (c : ℂ) (f : QuasiLocal d ℓ →L[ℂ] ℂ) (X : QuasiLocal d ℓ) :
    (c • f) X = c * f X := by
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma tr_add (x : Site d) (A B : QuasiLocal d ℓ) :
    translation d ℓ x (A + B) = translation d ℓ x A + translation d ℓ x B :=
  (translation d ℓ x).toLinearMap.map_add' A B

private lemma tr_smul (x : Site d) (c : ℂ) (A : QuasiLocal d ℓ) :
    translation d ℓ x (c • A) = c • translation d ℓ x A :=
  (translation d ℓ x).toLinearMap.map_smul' c A

private lemma tr_zero (x : Site d) : translation d ℓ x 0 = 0 := by
  have h := tr_smul x 0 (0 : QuasiLocal d ℓ)
  rw [zero_smul, zero_smul] at h
  exact h

private lemma tr_sub (x : Site d) (A B : QuasiLocal d ℓ) :
    translation d ℓ x (A - B) = translation d ℓ x A - translation d ℓ x B := by
  have h := tr_add x (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma tr_sum {ι : Type*} (x : Site d) (s : Finset ι) (g : ι → QuasiLocal d ℓ) :
    translation d ℓ x (∑ i ∈ s, g i) = ∑ i ∈ s, translation d ℓ x (g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, tr_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add, ih]

private lemma tr_one (x : Site d) : translation d ℓ x 1 = 1 :=
  map_one (translation d ℓ x)

private lemma tr_mul (x : Site d) (A B : QuasiLocal d ℓ) :
    translation d ℓ x (A * B) = translation d ℓ x A * translation d ℓ x B :=
  map_mul (translation d ℓ x) A B

private lemma tr_star (x : Site d) (A : QuasiLocal d ℓ) :
    translation d ℓ x (star A) = star (translation d ℓ x A) :=
  map_star (translation d ℓ x) A

private lemma boxAverage_coeff (d n : ℕ) :
    ((((n : ℝ) + 1) ^ d)⁻¹ : ℂ) = (((((n : ℝ) + 1) ^ d)⁻¹ : ℝ) : ℂ) := by
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]

private lemma norm_le_norm_star (X : QuasiLocal d ℓ) : ‖X‖ ≤ ‖star X‖ := by
  by_cases hX : ‖X‖ = 0
  · rw [hX]; exact norm_nonneg _
  · have hpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX)
    have h1 : ‖X‖ * ‖X‖ ≤ ‖star X‖ * ‖X‖ := by
      calc ‖X‖ * ‖X‖ = ‖star X * X‖ := (CStarRing.norm_star_mul_self (x := X)).symm
        _ ≤ ‖star X‖ * ‖X‖ := norm_mul_le _ _
    exact le_of_mul_le_mul_right h1 hpos

private lemma norm_star_eq (X : QuasiLocal d ℓ) : ‖star X‖ = ‖X‖ :=
  le_antisymm (by simpa only [star_star] using norm_le_norm_star (star X)) (norm_le_norm_star X)

/-! ### Generic algebraic and Banach *-algebra lemmas -/

private lemma complex_star_mul_self (u : ℂ) : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  have hre : (star u * u).re = u.re * u.re + u.im * u.im := by
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have him : (star u * u).im = 0 := by
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hnonneg : 0 ≤ (star u * u).re := by nlinarith
  have heq : star u * u = ((star u * u).re : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)
  have hnorm : (star u * u).re = ‖u‖ ^ 2 := by
    calc (star u * u).re = |(star u * u).re| := (abs_of_nonneg hnonneg).symm
      _ = ‖((star u * u).re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖star u * u‖ := by rw [← heq]
      _ = ‖star u‖ * ‖u‖ := norm_mul (star u) u
      _ = ‖u‖ ^ 2 := by rw [Complex.star_def, Complex.norm_conj, sq]
  rw [heq, hnorm]

private lemma smul_mul_eq {E : Type*} [Ring E] [Algebra ℂ E] (c : ℂ) (X Y : E) :
    (c • X) * Y = c • (X * Y) :=
  Algebra.smul_mul_assoc c X Y

private lemma star_mul_smul_sum_mul {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    [StarModule ℂ E] {ι : Type*} (s : Finset ι) (c : ℂ) (f : ι → E) (X : E) :
    star X * (c • ∑ i ∈ s, star (f i) * f i) * X =
      c • ∑ i ∈ s, star (f i * X) * (f i * X) := by
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_mul, mul_assoc]

private lemma comm_smul_sum {E : Type*} [Ring E] [Algebra ℂ E] {ι : Type*}
    (s : Finset ι) (c : ℂ) (f : ι → E) (X : E) :
    X * (c • ∑ i ∈ s, f i) - (c • ∑ i ∈ s, f i) * X =
      c • ∑ i ∈ s, (X * f i - f i * X) := by
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private lemma comm_mul_split {E : Type*} [Ring E] (X Y Z : E) :
    X * Y * Z - Z * (X * Y) = X * (Y * Z - Z * Y) + (X * Z - Z * X) * Y := by
  rw [mul_sub, sub_mul, ← mul_assoc X Y Z, ← mul_assoc X Z Y, mul_assoc Z X Y,
    sub_add_sub_cancel]

private lemma comm_sub_right {E : Type*} [Ring E] (X A A' : E) :
    X * A - A * X = (X * A' - A' * X) + (X * (A - A') - (A - A') * X) := by
  rw [mul_sub, sub_mul]
  abel

private lemma comm_sub_left {E : Type*} [Ring E] (X X' A : E) :
    X * A - A * X = (X' * A - A * X') + ((X - X') * A - A * (X - X')) := by
  rw [sub_mul, mul_sub]
  abel

private lemma star_comm_eq {E : Type*} [Ring E] [StarRing E] (X Y : E) :
    star (X * star Y - star Y * X) = -(star X * Y - Y * star X) := by
  rw [star_sub, star_mul, star_mul, star_star, neg_sub]

private lemma sq_linear_combo {E : Type*} [Ring E] [Algebra ℂ E] (a b : ℂ) (X : E) :
    (a • X + b • (1 : E)) * (a • X + b • (1 : E)) =
      (a * a) • (X * X) + (2 * a * b) • X + (b * b) • (1 : E) := by
  rw [add_mul, mul_add, mul_add,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    mul_one, one_mul, one_mul]
  have hmid : (a * b) • X + (b * a) • X = (2 * a * b) • X := by
    rw [← add_smul]
    congr 1
    ring
  calc (a * a) • (X * X) + (a * b) • X + ((b * a) • X + (b * b) • (1 : E))
      = (a * a) • (X * X) + ((a * b) • X + (b * a) • X) + (b * b) • (1 : E) := by abel
    _ = (a * a) • (X * X) + (2 * a * b) • X + (b * b) • (1 : E) := by rw [hmid]

private lemma one_sub_half_one_add {E : Type*} [Ring E] [Algebra ℂ E] (U : E) :
    (1 : E) - ((1 / 2 : ℝ) : ℂ) • ((1 : E) + U) = ((1 / 2 : ℝ) : ℂ) • ((1 : E) + (-U)) := by
  have h1 : (1 : E) = ((1 / 2 : ℝ) : ℂ) • (1 : E) + ((1 / 2 : ℝ) : ℂ) • (1 : E) := by
    rw [← add_smul, ← Complex.ofReal_add]
    norm_num
  rw [smul_add, smul_add, smul_neg]
  calc (1 : E) - (((1 / 2 : ℝ) : ℂ) • (1 : E) + ((1 / 2 : ℝ) : ℂ) • U)
      = (((1 / 2 : ℝ) : ℂ) • (1 : E) + ((1 / 2 : ℝ) : ℂ) • (1 : E)) -
          (((1 / 2 : ℝ) : ℂ) • (1 : E) + ((1 / 2 : ℝ) : ℂ) • U) := by rw [← h1]
    _ = ((1 / 2 : ℝ) : ℂ) • (1 : E) + -(((1 / 2 : ℝ) : ℂ) • U) := by abel

private lemma recover_from_half_one_add {E : Type*} [Ring E] [Algebra ℂ E]
    {a : ℝ} (ha : a ≠ 0) (A : E) :
    A = (a : ℂ) • (((1 / 2 : ℝ) : ℂ) • ((1 : E) + ((2 * a⁻¹ : ℝ) : ℂ) • A)) +
      ((-(a / 2) : ℝ) : ℂ) • (1 : E) := by
  rw [smul_smul, smul_add, smul_smul]
  have h1 : (a : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((a / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  have h2 : ((a : ℂ) * ((1 / 2 : ℝ) : ℂ)) * ((2 * a⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hr : a * (1 / 2) * (2 * a⁻¹) = 1 := by
      calc a * (1 / 2) * (2 * a⁻¹) = a * a⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ ha
    rw [hr, Complex.ofReal_one]
  rw [h2, h1, one_smul]
  have h3 : ((a / 2 : ℝ) : ℂ) • (1 : E) + ((-(a / 2) : ℝ) : ℂ) • (1 : E) = 0 := by
    rw [← add_smul, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_smul]
  calc A = 0 + A := (zero_add A).symm
    _ = (((a / 2 : ℝ) : ℂ) • (1 : E) + ((-(a / 2) : ℝ) : ℂ) • (1 : E)) + A := by rw [h3]
    _ = ((a / 2 : ℝ) : ℂ) • (1 : E) + A + ((-(a / 2) : ℝ) : ℂ) • (1 : E) := by abel

private def mkComplexCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (hadd : ∀ X Y, f (X + Y) = f X + f Y)
    (hsmul : ∀ (c : ℂ) X, f (c • X) = c * f X)
    (C : ℝ) (hbd : ∀ X, ‖f X‖ ≤ C * ‖X‖) : E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := f
      map_add' := hadd
      map_smul' := fun c X => by
        show f (c • X) = (RingHom.id ℂ c) • f X
        rw [hsmul c X, RingHom.id_apply, smul_eq_mul] }
    C hbd

/-! ### Generic positive functional seminorm (Step 0) -/

private def posSemi {E : Type*} [Mul E] [Star E] (f : E → ℂ) (X : E) : ℝ :=
  Real.sqrt (f (star X * X)).re

private lemma posSemi_nonneg {E : Type*} [Mul E] [Star E] (f : E → ℂ) (X : E) :
    0 ≤ posSemi f X :=
  Real.sqrt_nonneg _

private lemma posSemi_sq {E : Type*} [Mul E] [Star E] (f : E → ℂ)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (X : E) :
    posSemi f X ^ 2 = (f (star X * X)).re :=
  Real.sq_sqrt (hpos X).2

private lemma pos_star_mul_eq_ofReal {E : Type*} [Mul E] [Star E] (f : E → ℂ)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (X : E) :
    f (star X * X) = ((f (star X * X)).re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm ((hpos X).1.trans (Complex.ofReal_im _).symm)

private lemma pos_star_mul_conj {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (f : E → ℂ) (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ (c : ℂ) X, f (c • X) = c * f X)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (X Y : E) :
    star (f (star X * Y)) = f (star Y * X) := by
  have him (U V : E) : (f (star U * V)).im + (f (star V * U)).im = 0 := by
    have hmul : star (U + V) * (U + V) =
        star U * U + star U * V + star V * U + star V * V := by
      rw [star_add, add_mul, mul_add, mul_add, ← add_assoc]
    have h0 := (hpos (U + V)).1
    rw [hmul, hadd, hadd, hadd] at h0
    simp only [Complex.add_im, (hpos U).1, (hpos V).1] at h0
    linarith
  have h1 := him X Y
  have h2 := him X (Complex.I • Y)
  have hI : star (Complex.I : ℂ) = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  have hXY : star X * (Complex.I • Y) = Complex.I • (star X * Y) :=
    Algebra.mul_smul_comm Complex.I (star X) Y
  have hYX : star (Complex.I • Y) * X = (-Complex.I) • (star Y * X) := by
    rw [star_smul, hI, Algebra.smul_mul_assoc]
  rw [hXY, hYX, hsmul, hsmul] at h2
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h2
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]; linarith
  · rw [Complex.star_def, Complex.conj_im]; linarith

private lemma pos_cauchy_schwarz {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (f : E → ℂ) (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ (c : ℂ) X, f (c • X) = c * f X)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (X Y : E) :
    ‖f (star X * Y)‖ ≤ posSemi f X * posSemi f Y := by
  set u := f (star X * Y)
  set a := (f (star X * X)).re
  set b := (f (star Y * Y)).re
  have ha : 0 ≤ a := (hpos X).2
  have hb : 0 ≤ b := (hpos Y).2
  have hquad (t : ℝ) : 0 ≤ a + 2 * t * ‖u‖ ^ 2 + t ^ 2 * ‖u‖ ^ 2 * b := by
    let c : ℂ := (t : ℂ) * star u
    have hmul : star (X + c • Y) * (X + c • Y) =
        star X * X + c • (star X * Y) + star c • (star Y * X) + (star c * c) • (star Y * Y) := by
      rw [star_add, star_smul, add_mul, mul_add, mul_add,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← add_assoc]
    have hp := (hpos (X + c • Y)).2
    rw [hmul, hadd, hadd, hadd, hsmul, hsmul, hsmul] at hp
    have hcu : c * u = ((t * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      rw [mul_assoc, complex_star_mul_self u, Complex.ofReal_mul]
    have hsc : star c = (t : ℂ) * u := by
      dsimp only [c]
      rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hscsu : star c * f (star Y * X) = ((t * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← pos_star_mul_conj f hadd hsmul hpos X Y, hsc, mul_assoc, mul_comm u (star u),
        complex_star_mul_self u, Complex.ofReal_mul]
    have hscc : star c * c = ((t ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsc]
      dsimp only [c]
      have h1 : ((t : ℂ) * u) * ((t : ℂ) * star u) = ((t : ℂ) ^ 2) * (star u * u) := by ring
      rw [h1, complex_star_mul_self u]
      push_cast
      ring
    have hY : f (star Y * Y) = (b : ℂ) := pos_star_mul_eq_ofReal f hpos Y
    change 0 ≤ (f (star X * X) + c * u + star c * f (star Y * X) +
      (star c * c) * f (star Y * Y)).re at hp
    rw [hcu, hscsu, hscc, hY] at hp
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hp
    linarith
  have hsq : ‖u‖ ^ 2 ≤ a * b := by
    by_cases hb0 : b = 0
    · rw [hb0, mul_zero]
      by_contra hpos'
      push_neg at hpos'
      have hne : 2 * ‖u‖ ^ 2 ≠ 0 := by linarith
      have h := hquad (-(a + 1) / (2 * ‖u‖ ^ 2))
      rw [hb0, mul_zero, add_zero] at h
      have hcalc : 2 * (-(a + 1) / (2 * ‖u‖ ^ 2)) * ‖u‖ ^ 2 = -(a + 1) := by
        have hfac : 2 * (-(a + 1) / (2 * ‖u‖ ^ 2)) * ‖u‖ ^ 2 =
            (-(a + 1) / (2 * ‖u‖ ^ 2)) * (2 * ‖u‖ ^ 2) := by ring
        rw [hfac, div_mul_cancel₀ _ hne]
      linarith
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h := mul_nonneg (le_of_lt hbpos) (hquad (-b⁻¹))
      have hcalc : b * (a + 2 * (-b⁻¹) * ‖u‖ ^ 2 + (-b⁻¹) ^ 2 * ‖u‖ ^ 2 * b) =
          a * b - 2 * (b * b⁻¹) * ‖u‖ ^ 2 + (b * b⁻¹) ^ 2 * ‖u‖ ^ 2 := by ring
      rw [hcalc, mul_inv_cancel₀ hb0] at h
      linarith
  have hsq' : ‖u‖ ^ 2 ≤ (posSemi f X * posSemi f Y) ^ 2 := by
    rw [mul_pow, posSemi_sq f hpos, posSemi_sq f hpos]
    exact hsq
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg u, mul_nonneg (posSemi_nonneg f X) (posSemi_nonneg f Y)]

private lemma posSemi_add_le {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (f : E → ℂ) (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ (c : ℂ) X, f (c • X) = c * f X)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (X Y : E) :
    posSemi f (X + Y) ≤ posSemi f X + posSemi f Y := by
  have hmul : star (X + Y) * (X + Y) =
      star X * X + star X * Y + star Y * X + star Y * Y := by
    rw [star_add, add_mul, mul_add, mul_add, ← add_assoc]
  have hsq : posSemi f (X + Y) ^ 2 =
      posSemi f X ^ 2 + 2 * (f (star X * Y)).re + posSemi f Y ^ 2 := by
    rw [posSemi_sq f hpos, hmul, hadd, hadd, hadd]
    simp only [Complex.add_re]
    have hconj : (f (star Y * X)).re = (f (star X * Y)).re := by
      rw [← pos_star_mul_conj f hadd hsmul hpos X Y, Complex.star_def, Complex.conj_re]
    rw [hconj, posSemi_sq f hpos, posSemi_sq f hpos]
    ring
  have hcs := pos_cauchy_schwarz f hadd hsmul hpos X Y
  have hre : (f (star X * Y)).re ≤ ‖f (star X * Y)‖ := Complex.re_le_norm _
  by_contra hlt
  push_neg at hlt
  nlinarith [posSemi_nonneg f (X + Y), posSemi_nonneg f X, posSemi_nonneg f Y]

private lemma posSemi_smul {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (f : E → ℂ) (hsmul : ∀ (c : ℂ) X, f (c • X) = c * f X)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (c : ℂ) (X : E) :
    posSemi f (c • X) = ‖c‖ * posSemi f X := by
  have hmul : star (c • X) * (c • X) = (star c * c) • (star X * X) := by
    rw [star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hre : (f (star (c • X) * (c • X))).re = ‖c‖ ^ 2 * (f (star X * X)).re := by
    rw [hmul, hsmul, complex_star_mul_self c, pos_star_mul_eq_ofReal f hpos X]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsq : posSemi f (c • X) ^ 2 = (‖c‖ * posSemi f X) ^ 2 := by
    rw [posSemi_sq f hpos, hre, mul_pow, posSemi_sq f hpos]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · nlinarith [posSemi_nonneg f (c • X), mul_nonneg (norm_nonneg c) (posSemi_nonneg f X)]
  · nlinarith [posSemi_nonneg f (c • X), mul_nonneg (norm_nonneg c) (posSemi_nonneg f X)]

private lemma posSemi_parallelogram {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (f : E → ℂ) (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsub : ∀ X Y, f (X - Y) = f X - f Y)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re) (X Y : E) :
    posSemi f (X + Y) ^ 2 + posSemi f (X - Y) ^ 2 =
      2 * posSemi f X ^ 2 + 2 * posSemi f Y ^ 2 := by
  have h1 : star (X + Y) * (X + Y) =
      star X * X + star X * Y + star Y * X + star Y * Y := by
    rw [star_add, add_mul, mul_add, mul_add, ← add_assoc]
  have h2 : star (X - Y) * (X - Y) =
      star X * X - star X * Y - (star Y * X - star Y * Y) := by
    rw [star_sub, sub_mul, mul_sub, mul_sub]
  rw [posSemi_sq f hpos, posSemi_sq f hpos, posSemi_sq f hpos, posSemi_sq f hpos,
    h1, h2, hadd, hadd, hadd, hsub, hsub, hsub]
  simp only [Complex.add_re, Complex.sub_re]
  ring

private lemma pos_eq_zero_of_one_eq_zero {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    [StarModule ℂ E] (f : E → ℂ) (hadd : ∀ X Y, f (X + Y) = f X + f Y)
    (hsmul : ∀ (c : ℂ) X, f (c • X) = c * f X)
    (hpos : ∀ X, (f (star X * X)).im = 0 ∧ 0 ≤ (f (star X * X)).re)
    (h1 : f 1 = 0) (X : E) : f X = 0 := by
  have hcs := pos_cauchy_schwarz f hadd hsmul hpos 1 X
  rw [star_one, one_mul] at hcs
  have h0 : posSemi f 1 = 0 := by
    simp only [posSemi, star_one, one_mul, h1, Complex.zero_re, Real.sqrt_zero]
  rw [h0, zero_mul] at hcs
  exact norm_le_zero_iff.mp hcs

/-! ### Elementary square root of `(1 / 2) • (1 + U)` for self-adjoint `‖U‖ ≤ 1 / 2` -/

private lemma tendsto_const_div_add_one (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos, div_lt_iff₀ hpos]
  have h1 : |C| / ε < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

private lemma half_sub_step_identity {E : Type*} [Ring E] [Algebra ℂ E] (U T₁ T₂ : E) :
    ((1 / 2 : ℝ) : ℂ) • (T₁ * T₁ - U) - ((1 / 2 : ℝ) : ℂ) • (T₂ * T₂ - U) =
      ((1 / 2 : ℝ) : ℂ) • ((T₁ - T₂) * T₁ + T₂ * (T₁ - T₂)) := by
  rw [← smul_sub]
  congr 1
  rw [sub_mul, mul_sub]
  abel

private lemma one_sub_sq_of_half_eq {E : Type*} [Ring E] [Algebra ℂ E] {U T : E}
    (hT : ((1 / 2 : ℝ) : ℂ) • (T * T - U) = T) :
    (1 - T) * (1 - T) = 1 + U := by
  have h2 : T * T - U = (2 : ℂ) • T := by
    have h := congrArg (fun X : E => (2 : ℂ) • X) hT
    rw [smul_smul] at h
    have h21 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    rw [h21, one_smul] at h
    exact h
  have h2T : (2 : ℂ) • T = T + T := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have hTT : T * T = T + T + U := by
    rw [h2T] at h2
    exact eq_add_of_sub_eq h2
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hTT]
  abel

private lemma exists_sqrt_one_add {E : Type*} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E]
    [StarModule ℂ E] [CompleteSpace E] (hnorm_star : ∀ X : E, ‖star X‖ = ‖X‖)
    {U : E} (hUs : star U = U) (hUn : ‖U‖ ≤ 1 / 2) :
    ∃ B : E, ((1 / 2 : ℝ) : ℂ) • ((1 : E) + U) = star B * B := by
  let step : E → E := fun T => ((1 / 2 : ℝ) : ℂ) • (T * T - U)
  let seq : ℕ → E := Nat.rec 0 (fun _ T => step T)
  have hhalf_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hseq0 : seq 0 = 0 := rfl
  have hseqS : ∀ n, seq (n + 1) = step (seq n) := fun _ => rfl
  have hstar : ∀ n, star (seq n) = seq n := by
    intro n
    induction n with
    | zero => rw [hseq0, star_zero]
    | succ n ih =>
      rw [hseqS]
      change star (((1 / 2 : ℝ) : ℂ) • (seq n * seq n - U)) =
        ((1 / 2 : ℝ) : ℂ) • (seq n * seq n - U)
      rw [star_smul, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, ih, hUs]
  have hbd : ∀ n, ‖seq n‖ ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => rw [hseq0, norm_zero]; norm_num
    | succ n ih =>
      rw [hseqS]
      change ‖((1 / 2 : ℝ) : ℂ) • (seq n * seq n - U)‖ ≤ 1 / 2
      rw [norm_smul, hhalf_norm]
      have h1 : ‖seq n * seq n - U‖ ≤ ‖seq n‖ * ‖seq n‖ + ‖U‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      have h2 : ‖seq n‖ * ‖seq n‖ ≤ (1 / 2 : ℝ) * (1 / 2) :=
        mul_le_mul ih ih (norm_nonneg _) (by norm_num)
      linarith
  have hlip : ∀ T₁ T₂ : E, ‖T₁‖ ≤ 1 / 2 → ‖T₂‖ ≤ 1 / 2 →
      ‖step T₁ - step T₂‖ ≤ (1 / 2 : ℝ) * ‖T₁ - T₂‖ := by
    intro T₁ T₂ h₁ h₂
    change ‖((1 / 2 : ℝ) : ℂ) • (T₁ * T₁ - U) - ((1 / 2 : ℝ) : ℂ) • (T₂ * T₂ - U)‖ ≤ _
    rw [half_sub_step_identity, norm_smul, hhalf_norm]
    have h1 : ‖(T₁ - T₂) * T₁ + T₂ * (T₁ - T₂)‖ ≤
        ‖T₁ - T₂‖ * ‖T₁‖ + ‖T₂‖ * ‖T₁ - T₂‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h2 : ‖T₁ - T₂‖ * ‖T₁‖ ≤ ‖T₁ - T₂‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
    have h3 : ‖T₂‖ * ‖T₁ - T₂‖ ≤ (1 / 2) * ‖T₁ - T₂‖ :=
      mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    linarith
  have hdiff : ∀ n, ‖seq (n + 1) - seq n‖ ≤ (1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc ‖seq (n + 2) - seq (n + 1)‖
          = ‖step (seq (n + 1)) - step (seq n)‖ := rfl
        _ ≤ (1 / 2 : ℝ) * ‖seq (n + 1) - seq n‖ := hlip _ _ (hbd (n + 1)) (hbd n)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖seq 1 - seq 0‖ := by rw [pow_succ]; ring
  have hgeom : ∀ n m, ‖seq (n + m) - seq n‖ ≤
      (2 - 2 * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖ := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      have htri : ‖seq (n + (m + 1)) - seq n‖ ≤
          ‖seq (n + m + 1) - seq (n + m)‖ + ‖seq (n + m) - seq n‖ := by
        have : seq (n + (m + 1)) - seq n =
            (seq (n + m + 1) - seq (n + m)) + (seq (n + m) - seq n) := by
          rw [Nat.add_assoc]; abel
        rw [this]
        exact norm_add_le _ _
      have hstep := hdiff (n + m)
      have hcalc : (1 / 2 : ℝ) ^ (n + m) * ‖seq 1 - seq 0‖ +
          (2 - 2 * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖ =
          (2 - 2 * (1 / 2 : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖ := by
        rw [pow_add, pow_succ]; ring
      linarith
  have hle2 : ∀ n m, ‖seq (n + m) - seq n‖ ≤ 2 * (1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖ := by
    intro n m
    have h1 := hgeom n m
    have h2 : 0 ≤ 2 * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n * ‖seq 1 - seq 0‖ := by positivity
    linarith
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hlt
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ hpos1 hcast
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C := 2 * ‖seq 1 - seq 0‖
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_add_one C) ε hε
    refine ⟨N, fun n hn k hk => ?_⟩
    have hCN : C / ((N : ℝ) + 1) < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hbound (p q : ℕ) (hp : N ≤ p) (hpq : p ≤ q) : ‖seq q - seq p‖ < ε := by
      have hq : q = p + (q - p) := (Nat.add_sub_of_le hpq).symm
      rw [hq]
      have h1 := hle2 p (q - p)
      have h2 : (1 / 2 : ℝ) ^ p ≤ 1 / ((N : ℝ) + 1) := by
        have hNp : (N : ℝ) + 1 ≤ (p : ℝ) + 1 := by
          have : (N : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
          linarith
        refine (hpow_le p).trans ?_
        rw [one_div, one_div]
        exact inv_anti₀ (by positivity) hNp
      have h3 : 2 * (1 / 2 : ℝ) ^ p * ‖seq 1 - seq 0‖ ≤ C / ((N : ℝ) + 1) := by
        dsimp only [C]
        have : 2 * (1 / ((N : ℝ) + 1)) * ‖seq 1 - seq 0‖ =
            (2 * ‖seq 1 - seq 0‖) / ((N : ℝ) + 1) := by ring
        rw [← this]
        have hnn : 0 ≤ ‖seq 1 - seq 0‖ := norm_nonneg _
        nlinarith
      linarith
    rw [dist_eq_norm]
    rcases le_total n k with hnk | hkn
    · rw [norm_sub_rev]; exact hbound n k hn hnk
    · exact hbound k n hk hkn
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_bd : ‖T‖ ≤ 1 / 2 := le_of_tendsto' hT.norm hbd
  have hT_star : star T = T := by
    suffices h : ‖star T - T‖ ≤ 0 by
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT (ε / 2) (by linarith)
    have h1 : ‖seq N - T‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
    have h2 : ‖star T - T‖ ≤ ‖star T - star (seq N)‖ + ‖seq N - T‖ := by
      have : star T - T = (star T - star (seq N)) + (seq N - T) := by rw [hstar N]; abel
      rw [this]
      exact norm_add_le _ _
    have h3 : ‖star T - star (seq N)‖ = ‖seq N - T‖ := by
      rw [← star_sub, hnorm_star, norm_sub_rev]
    linarith
  have hT_fix : step T = T := by
    suffices h : ‖step T - T‖ ≤ 0 by
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT (ε / 2) (by linarith)
    have h1 : ‖seq N - T‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
    have h2 : ‖seq (N + 1) - T‖ < ε / 2 := by simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
    have h3 : ‖step T - T‖ ≤ ‖step T - step (seq N)‖ + ‖seq (N + 1) - T‖ := by
      have : step T - T = (step T - step (seq N)) + (seq (N + 1) - T) := by
        rw [hseqS]; abel
      rw [this]
      exact norm_add_le _ _
    have h4 : ‖step T - step (seq N)‖ ≤ (1 / 2 : ℝ) * ‖T - seq N‖ :=
      hlip T (seq N) hT_bd (hbd N)
    rw [norm_sub_rev T (seq N)] at h4
    linarith
  let r : ℝ := Real.sqrt (1 / 2)
  refine ⟨(r : ℂ) • (1 - T), ?_⟩
  have hBstar : star ((r : ℂ) • (1 - T)) = (r : ℂ) • (1 - T) := by
    rw [star_smul, star_sub, star_one, Complex.star_def, Complex.conj_ofReal, hT_star]
  rw [hBstar, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    one_sub_sq_of_half_eq hT_fix, ← Complex.ofReal_mul]
  congr 1
  congr 1
  exact (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm

/-! ### Positive-dimension (`1 ≤ d`) proof: Steps 0–4 -/

private def stateSemi (ω : State d ℓ) (X : QuasiLocal d ℓ) : ℝ :=
  posSemi ω.functional X

private lemma stateSemi_nonneg (ω : State d ℓ) (X : QuasiLocal d ℓ) :
    0 ≤ stateSemi ω X :=
  posSemi_nonneg ω.functional X

private lemma stateSemi_sq (ω : State d ℓ) (X : QuasiLocal d ℓ) :
    stateSemi ω X ^ 2 = (ω.functional (star X * X)).re :=
  posSemi_sq ω.functional ω.positive X

private lemma stateSemi_zero (ω : State d ℓ) : stateSemi ω 0 = 0 := by
  change Real.sqrt (ω.functional (star (0 : QuasiLocal d ℓ) * 0)).re = 0
  rw [mul_zero, clm_zero, Complex.zero_re, Real.sqrt_zero]

private lemma state_cauchy_schwarz (ω : State d ℓ) (X Y : QuasiLocal d ℓ) :
    ‖ω.functional (star X * Y)‖ ≤ stateSemi ω X * stateSemi ω Y :=
  pos_cauchy_schwarz ω.functional (clm_add ω.functional) (clm_smul ω.functional) ω.positive X Y

private lemma stateSemi_add_le (ω : State d ℓ) (X Y : QuasiLocal d ℓ) :
    stateSemi ω (X + Y) ≤ stateSemi ω X + stateSemi ω Y :=
  posSemi_add_le ω.functional (clm_add ω.functional) (clm_smul ω.functional) ω.positive X Y

private lemma stateSemi_smul (ω : State d ℓ) (c : ℂ) (X : QuasiLocal d ℓ) :
    stateSemi ω (c • X) = ‖c‖ * stateSemi ω X :=
  posSemi_smul ω.functional (clm_smul ω.functional) ω.positive c X

private lemma stateSemi_le_two_mul_norm (ω : State d ℓ) (X : QuasiLocal d ℓ) :
    stateSemi ω X ≤ 2 * ‖X‖ := by
  have h1 : stateSemi ω X ^ 2 ≤ (2 * ‖X‖) ^ 2 := by
    calc stateSemi ω X ^ 2 = (ω.functional (star X * X)).re := stateSemi_sq ω X
      _ ≤ ‖ω.functional (star X * X)‖ := Complex.re_le_norm _
      _ ≤ ‖ω.functional‖ * ‖star X * X‖ := ω.functional.le_opNorm _
      _ = ‖ω.functional‖ * (‖X‖ * ‖X‖) := by rw [CStarRing.norm_star_mul_self]
      _ ≤ 4 * (‖X‖ * ‖X‖) :=
          mul_le_mul_of_nonneg_right (state_norm_bound ω)
            (mul_nonneg (norm_nonneg X) (norm_nonneg X))
      _ = (2 * ‖X‖) ^ 2 := by ring
  by_contra hlt
  push_neg at hlt
  nlinarith [stateSemi_nonneg ω X, norm_nonneg X]

private lemma stateSemi_translation {ω : State d ℓ} (hω : TranslationInvariant ω)
    (x : Site d) (X : QuasiLocal d ℓ) :
    stateSemi ω (translation d ℓ x X) = stateSemi ω X := by
  change Real.sqrt (ω.functional (star (translation d ℓ x X) * translation d ℓ x X)).re =
    Real.sqrt (ω.functional (star X * X)).re
  rw [← tr_star, ← tr_mul, hω x]

private lemma stateSemi_parallelogram (ω : State d ℓ) (X Y : QuasiLocal d ℓ) :
    stateSemi ω (X + Y) ^ 2 + stateSemi ω (X - Y) ^ 2 =
      2 * stateSemi ω X ^ 2 + 2 * stateSemi ω Y ^ 2 :=
  posSemi_parallelogram ω.functional (clm_add ω.functional) (clm_sub ω.functional) ω.positive X Y

private lemma stateSemi_sum_le {ι : Type*} (ω : State d ℓ) (s : Finset ι)
    (f : ι → QuasiLocal d ℓ) :
    stateSemi ω (∑ i ∈ s, f i) ≤ ∑ i ∈ s, stateSemi ω (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [stateSemi_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (stateSemi_add_le ω (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma card_Icc_zero (n : ℕ) : (Finset.Icc (0 : ℤ) (n : ℤ)).card = n + 1 := by
  rw [← Finset.card_range (n + 1)]
  symm
  refine Finset.card_bij (fun k _ => (k : ℤ)) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ h
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    refine ⟨b.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

private lemma card_corner (d n : ℕ) : (corner d n).card = (n + 1) ^ d := by
  rw [corner, Fintype.card_piFinset]
  simp only [card_Icc_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def badCoord (n : ℕ) (m : ℤ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) (n : ℤ)).filter fun k => ¬ (0 ≤ k + m ∧ k + m ≤ (n : ℤ))

private lemma card_badCoord_le (n : ℕ) (m : ℤ) : (badCoord n m).card ≤ m.natAbs := by
  by_cases hm : 0 ≤ m
  · have hsub : badCoord n m ⊆ (Finset.range m.natAbs).image (fun r : ℕ => (n : ℤ) - (r : ℤ)) := by
      intro k hk
      simp only [badCoord, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_image]
      refine ⟨((n : ℤ) - k).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  · have hsub : badCoord n m ⊆ (Finset.range m.natAbs).image (fun r : ℕ => (r : ℤ)) := by
      intro k hk
      simp only [badCoord, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_image]
      refine ⟨k.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private def badShift (d n : ℕ) (w : Site d) : Finset (Site d) :=
  (corner d n).filter fun x => x + w ∉ corner d n

private lemma card_badShift_le (d n : ℕ) (w : Site d) :
    (badShift d n w).card ≤ (∑ j : Fin d, (w j).natAbs) * (n + 1) ^ (d - 1) := by
  let slice : Fin d → Finset (Site d) := fun j =>
    Fintype.piFinset fun i => if i = j then badCoord n (w j) else Finset.Icc (0 : ℤ) (n : ℤ)
  have hsub : badShift d n w ⊆ Finset.univ.biUnion slice := by
    intro x hx
    simp only [badShift, Finset.mem_filter, corner, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    rcases hx with ⟨hx0, hx1⟩
    rcases not_forall.mp hx1 with ⟨j, hj⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp only [slice, Fintype.mem_piFinset]
    intro i
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp only [badCoord, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hx0 i, hj⟩
    · rw [if_neg hij, Finset.mem_Icc]
      exact hx0 i
  have hslice (j : Fin d) : (slice j).card ≤ (w j).natAbs * (n + 1) ^ (d - 1) := by
    have hcard : (slice j).card = (badCoord n (w j)).card * (n + 1) ^ (d - 1) := by
      dsimp only [slice]
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [if_pos rfl]
      have hprod : ∏ i ∈ Finset.univ.erase j,
          (if i = j then badCoord n (w j) else Finset.Icc (0 : ℤ) (n : ℤ)).card =
          (n + 1) ^ (d - 1) := by
        calc ∏ i ∈ Finset.univ.erase j,
              (if i = j then badCoord n (w j) else Finset.Icc (0 : ℤ) (n : ℤ)).card
            = ∏ _i ∈ Finset.univ.erase j, (n + 1) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [if_neg (Finset.ne_of_mem_erase hi), card_Icc_zero]
          _ = (n + 1) ^ (Finset.univ.erase j).card := Finset.prod_const _
          _ = (n + 1) ^ (d - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hprod]
    rw [hcard]
    exact Nat.mul_le_mul_right _ (card_badCoord_le n (w j))
  calc (badShift d n w).card
      ≤ (Finset.univ.biUnion slice).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin d, (slice j).card := Finset.card_biUnion_le
    _ ≤ ∑ j : Fin d, (w j).natAbs * (n + 1) ^ (d - 1) :=
        Finset.sum_le_sum fun j _ => hslice j
    _ = (∑ j : Fin d, (w j).natAbs) * (n + 1) ^ (d - 1) := (Finset.sum_mul _ _ _).symm

private lemma translation_boxAverage (n : ℕ) (v : Site d) (A : QuasiLocal d ℓ) :
    translation d ℓ v (boxAverage n A) = boxAverage n (translation d ℓ v A) := by
  rw [boxAverage, boxAverage, tr_smul, tr_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [translation_add, translation_add, add_comm]

private lemma boxAverage_add (n : ℕ) (A B : QuasiLocal d ℓ) :
    boxAverage n (A + B) = boxAverage n A + boxAverage n B := by
  rw [boxAverage, boxAverage, boxAverage, ← smul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => tr_add x A B)

private lemma boxAverage_sub (n : ℕ) (A B : QuasiLocal d ℓ) :
    boxAverage n (A - B) = boxAverage n A - boxAverage n B := by
  rw [boxAverage, boxAverage, boxAverage, ← smul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => tr_sub x A B)

private lemma boxAverage_smul (n : ℕ) (c : ℂ) (A : QuasiLocal d ℓ) :
    boxAverage n (c • A) = c • boxAverage n A := by
  rw [boxAverage, boxAverage]
  have hsum : ∑ x ∈ corner d n, translation d ℓ x (c • A) =
      c • ∑ x ∈ corner d n, translation d ℓ x A := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => tr_smul x c A
  rw [hsum, smul_smul, mul_comm, ← smul_smul]

private lemma boxAverage_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → QuasiLocal d ℓ) :
    boxAverage n (∑ i ∈ s, f i) = ∑ i ∈ s, boxAverage n (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, boxAverage]
    simp only [tr_zero, Finset.sum_const_zero, smul_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, boxAverage_add, ih]

private lemma boxAverage_one (n : ℕ) : boxAverage n (1 : QuasiLocal d ℓ) = 1 := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  rw [boxAverage, boxAverage_coeff]
  simp only [tr_one, Finset.sum_const, card_corner]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcast : (((n + 1) ^ d : ℕ) : ℂ) = ((((n : ℝ) + 1) ^ d : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one, one_smul]

private lemma star_boxAverage (n : ℕ) (A : QuasiLocal d ℓ) :
    star (boxAverage n A) = boxAverage n (star A) := by
  rw [boxAverage, boxAverage, boxAverage_coeff, star_smul,
    Complex.star_def, Complex.conj_ofReal, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => (tr_star x A).symm

private lemma norm_boxAverage_le (n : ℕ) (A : QuasiLocal d ℓ) :
    ‖boxAverage n A‖ ≤ ‖A‖ := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  rw [boxAverage, boxAverage_coeff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
  calc (((n : ℝ) + 1) ^ d)⁻¹ * ‖∑ x ∈ corner d n, translation d ℓ x A‖
      ≤ (((n : ℝ) + 1) ^ d)⁻¹ * ∑ x ∈ corner d n, ‖translation d ℓ x A‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hpos))
    _ = (((n : ℝ) + 1) ^ d)⁻¹ * ∑ _x ∈ corner d n, ‖A‖ := by simp only [norm_translation]
    _ = (((n : ℝ) + 1) ^ d)⁻¹ * (((corner d n).card : ℝ) * ‖A‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((n : ℝ) + 1) ^ d)⁻¹ * ((n : ℝ) + 1) ^ d * ‖A‖ := by
        rw [card_corner]; push_cast; ring
    _ = ‖A‖ := by rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

private lemma sum_sub_sum_eq_sdiff {α E : Type*} [DecidableEq α] [AddCommGroup E]
    (S T : Finset α) (f : α → E) :
    ∑ y ∈ T, f y - ∑ y ∈ S, f y = ∑ y ∈ T \ S, f y - ∑ y ∈ S \ T, f y := by
  have hT : T = (T \ S) ∪ (S ∩ T) := by ext x; simp; tauto
  have hS : S = (S \ T) ∪ (S ∩ T) := by ext x; simp; tauto
  have hdT : Disjoint (T \ S) (S ∩ T) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdS : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∑ y ∈ T, f y = ∑ y ∈ T \ S, f y + ∑ y ∈ S ∩ T, f y := by
    rw [← Finset.sum_union hdT, ← hT]
  have h2 : ∑ y ∈ S, f y = ∑ y ∈ S \ T, f y + ∑ y ∈ S ∩ T, f y := by
    rw [← Finset.sum_union hdS, ← hS]
  rw [h1, h2]
  abel

private lemma norm_boxAverage_translation_sub_le (hd : 1 ≤ d) (n : ℕ) (v : Site d)
    (A : QuasiLocal d ℓ) :
    ‖boxAverage n (translation d ℓ v A) - boxAverage n A‖ ≤
      (2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ‖A‖) / ((n : ℝ) + 1) := by
  let S : Finset (Site d) := corner d n
  let T : Finset (Site d) := S.image (· + v)
  have hposd : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have hsumT : ∑ x ∈ S, translation d ℓ x (translation d ℓ v A) =
      ∑ y ∈ T, translation d ℓ y A := by
    dsimp only [T]
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [translation_add]
  have hdiff : boxAverage n (translation d ℓ v A) - boxAverage n A =
      (((((n : ℝ) + 1) ^ d)⁻¹ : ℝ) : ℂ) •
        (∑ y ∈ T \ S, translation d ℓ y A - ∑ y ∈ S \ T, translation d ℓ y A) := by
    rw [boxAverage, boxAverage, boxAverage_coeff, ← smul_sub]
    change (((((n : ℝ) + 1) ^ d)⁻¹ : ℝ) : ℂ) •
        (∑ x ∈ S, translation d ℓ x (translation d ℓ v A) - ∑ x ∈ S, translation d ℓ x A) = _
    rw [hsumT, sum_sub_sum_eq_sdiff S T]
  have hTS : (T \ S).card ≤ (badShift d n v).card := by
    have hsub : T \ S ⊆ (badShift d n v).image (· + v) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      rcases Finset.mem_image.mp hy.1 with ⟨x, hx, rfl⟩
      rw [Finset.mem_image]
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hy.2⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hST : (S \ T).card ≤ (badShift d n (-v)).card := by
    have hsub : S \ T ⊆ badShift d n (-v) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      refine Finset.mem_filter.mpr ⟨hy.1, ?_⟩
      intro hmem
      apply hy.2
      rw [Finset.mem_image]
      exact ⟨y + (-v), hmem, by abel⟩
    exact Finset.card_le_card hsub
  have hneg : (∑ j : Fin d, ((-v) j).natAbs) = ∑ j : Fin d, (v j).natAbs := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change (-v j).natAbs = (v j).natAbs
    exact Int.natAbs_neg (v j)
  have hcards : ((T \ S).card : ℝ) + ((S \ T).card : ℝ) ≤
      2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ((n : ℝ) + 1) ^ (d - 1) := by
    have h1 : (T \ S).card ≤ (∑ j : Fin d, (v j).natAbs) * (n + 1) ^ (d - 1) :=
      hTS.trans (card_badShift_le d n v)
    have h2 : (S \ T).card ≤ (∑ j : Fin d, (v j).natAbs) * (n + 1) ^ (d - 1) := by
      rw [← hneg]
      exact hST.trans (card_badShift_le d n (-v))
    have hcast : (((∑ j : Fin d, (v j).natAbs) * (n + 1) ^ (d - 1) : ℕ) : ℝ) =
        (∑ j : Fin d, ((v j).natAbs : ℝ)) * ((n : ℝ) + 1) ^ (d - 1) := by
      push_cast; rfl
    have h1r : ((T \ S).card : ℝ) ≤
        (∑ j : Fin d, ((v j).natAbs : ℝ)) * ((n : ℝ) + 1) ^ (d - 1) := by
      rw [← hcast]; exact Nat.cast_le.mpr h1
    have h2r : ((S \ T).card : ℝ) ≤
        (∑ j : Fin d, ((v j).natAbs : ℝ)) * ((n : ℝ) + 1) ^ (d - 1) := by
      rw [← hcast]; exact Nat.cast_le.mpr h2
    linarith
  have hnorm_sum : ‖∑ y ∈ T \ S, translation d ℓ y A - ∑ y ∈ S \ T, translation d ℓ y A‖ ≤
      (((T \ S).card : ℝ) + ((S \ T).card : ℝ)) * ‖A‖ := by
    calc ‖∑ y ∈ T \ S, translation d ℓ y A - ∑ y ∈ S \ T, translation d ℓ y A‖
        ≤ ‖∑ y ∈ T \ S, translation d ℓ y A‖ + ‖∑ y ∈ S \ T, translation d ℓ y A‖ :=
          norm_sub_le _ _
      _ ≤ (∑ y ∈ T \ S, ‖translation d ℓ y A‖) + (∑ y ∈ S \ T, ‖translation d ℓ y A‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ = ((T \ S).card : ℝ) * ‖A‖ + ((S \ T).card : ℝ) * ‖A‖ := by
          simp only [norm_translation, Finset.sum_const, nsmul_eq_mul]
      _ = (((T \ S).card : ℝ) + ((S \ T).card : ℝ)) * ‖A‖ := by ring
  have hpow : ((n : ℝ) + 1) ^ d = ((n : ℝ) + 1) ^ (d - 1) * ((n : ℝ) + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ]
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_of_lt hposd))]
  calc (((n : ℝ) + 1) ^ d)⁻¹ *
        ‖∑ y ∈ T \ S, translation d ℓ y A - ∑ y ∈ S \ T, translation d ℓ y A‖
      ≤ (((n : ℝ) + 1) ^ d)⁻¹ * ((((T \ S).card : ℝ) + ((S \ T).card : ℝ)) * ‖A‖) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (le_of_lt hposd))
    _ ≤ (((n : ℝ) + 1) ^ d)⁻¹ *
        ((2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ((n : ℝ) + 1) ^ (d - 1)) * ‖A‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcards (norm_nonneg A))
          (inv_nonneg.mpr (le_of_lt hposd))
    _ = (2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ‖A‖) / ((n : ℝ) + 1) := by
        rw [hpow, mul_inv]
        have hne : ((n : ℝ) + 1) ^ (d - 1) ≠ 0 := by positivity
        have hcancel : (((n : ℝ) + 1) ^ (d - 1))⁻¹ * ((n : ℝ) + 1) ^ (d - 1) = 1 :=
          inv_mul_cancel₀ hne
        calc (((n : ℝ) + 1) ^ (d - 1))⁻¹ * ((n : ℝ) + 1)⁻¹ *
              (2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ((n : ℝ) + 1) ^ (d - 1) * ‖A‖)
            = ((((n : ℝ) + 1) ^ (d - 1))⁻¹ * ((n : ℝ) + 1) ^ (d - 1)) *
              (2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ‖A‖ * ((n : ℝ) + 1)⁻¹) := by ring
          _ = (2 * (∑ j : Fin d, ((v j).natAbs : ℝ)) * ‖A‖) / ((n : ℝ) + 1) := by
              rw [hcancel, one_mul, div_eq_mul_inv]

private lemma tendsto_norm_boxAverage_translation_sub (hd : 1 ≤ d) (v : Site d)
    (A : QuasiLocal d ℓ) :
    Tendsto (fun n => ‖boxAverage n (translation d ℓ v A) - boxAverage n A‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_boxAverage_translation_sub_le hd n v A)
    (tendsto_const_div_add_one _)

private def IsTranslateConvex (A B : QuasiLocal d ℓ) : Prop :=
  ∃ (ι : Finset (Site d)) (c : Site d → ℝ),
    (∀ v ∈ ι, 0 ≤ c v) ∧ (∑ v ∈ ι, c v = 1) ∧
    B = ∑ v ∈ ι, (c v : ℂ) • translation d ℓ v A

private lemma boxAverage_isTranslateConvex (n : ℕ) (A : QuasiLocal d ℓ) :
    IsTranslateConvex A (boxAverage n A) := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  refine ⟨corner d n, fun _ => (((n : ℝ) + 1) ^ d)⁻¹,
    fun _ _ => inv_nonneg.mpr (le_of_lt hpos), ?_, ?_⟩
  · rw [Finset.sum_const, card_corner, nsmul_eq_mul]
    have hcast : (((n + 1) ^ d : ℕ) : ℝ) = ((n : ℝ) + 1) ^ d := by push_cast; rfl
    rw [hcast, mul_inv_cancel₀ (ne_of_gt hpos)]
  · rw [boxAverage, boxAverage_coeff, Finset.smul_sum]

private lemma midpoint_isTranslateConvex {A B₁ B₂ : QuasiLocal d ℓ}
    (h₁ : IsTranslateConvex A B₁) (h₂ : IsTranslateConvex A B₂) :
    IsTranslateConvex A ((1 / 2 : ℂ) • (B₁ + B₂)) := by
  rcases h₁ with ⟨ι₁, c₁, hc₁, hs₁, rfl⟩
  rcases h₂ with ⟨ι₂, c₂, hc₂, hs₂, rfl⟩
  let ι := ι₁ ∪ ι₂
  let c : Site d → ℝ := fun v =>
    (1 / 2 : ℝ) * ((if v ∈ ι₁ then c₁ v else 0) + (if v ∈ ι₂ then c₂ v else 0))
  have hnonneg : ∀ v ∈ ι, 0 ≤ c v := by
    intro v _
    dsimp only [c]
    have h1 : 0 ≤ if v ∈ ι₁ then c₁ v else 0 := by split_ifs with h <;> [exact hc₁ v h; exact le_rfl]
    have h2 : 0 ≤ if v ∈ ι₂ then c₂ v else 0 := by split_ifs with h <;> [exact hc₂ v h; exact le_rfl]
    linarith
  have hsum : ∑ v ∈ ι, c v = 1 := by
    dsimp only [c]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ ι, (if v ∈ ι₁ then c₁ v else 0) = ∑ v ∈ ι₁, c₁ v := by
      rw [← Finset.sum_filter]
      congr 1; ext v; simp [ι]
    have h2 : ∑ v ∈ ι, (if v ∈ ι₂ then c₂ v else 0) = ∑ v ∈ ι₂, c₂ v := by
      rw [← Finset.sum_filter]
      congr 1; ext v; simp [ι]
    rw [h1, h2, hs₁, hs₂]
    norm_num
  refine ⟨ι, c, hnonneg, hsum, ?_⟩
  have h1 : ∑ v ∈ ι, ((if v ∈ ι₁ then c₁ v else 0 : ℝ) : ℂ) • translation d ℓ v A =
      ∑ v ∈ ι₁, (c₁ v : ℂ) • translation d ℓ v A := by
    have hterm (v : Site d) : ((if v ∈ ι₁ then c₁ v else 0 : ℝ) : ℂ) • translation d ℓ v A =
        if v ∈ ι₁ then (c₁ v : ℂ) • translation d ℓ v A else 0 := by
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    congr 1; ext v; simp [ι]
  have h2 : ∑ v ∈ ι, ((if v ∈ ι₂ then c₂ v else 0 : ℝ) : ℂ) • translation d ℓ v A =
      ∑ v ∈ ι₂, (c₂ v : ℂ) • translation d ℓ v A := by
    have hterm (v : Site d) : ((if v ∈ ι₂ then c₂ v else 0 : ℝ) : ℂ) • translation d ℓ v A =
        if v ∈ ι₂ then (c₂ v : ℂ) • translation d ℓ v A else 0 := by
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    congr 1; ext v; simp [ι]
  rw [← h1, ← h2, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [c]
  rw [Complex.ofReal_mul, Complex.ofReal_add, ← add_smul, smul_smul]
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]

private lemma stateSemi_boxAverage_le {ω : State d ℓ} (hω : TranslationInvariant ω)
    (n : ℕ) (B : QuasiLocal d ℓ) :
    stateSemi ω (boxAverage n B) ≤ stateSemi ω B := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  rw [boxAverage, boxAverage_coeff, stateSemi_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
  calc (((n : ℝ) + 1) ^ d)⁻¹ * stateSemi ω (∑ x ∈ corner d n, translation d ℓ x B)
      ≤ (((n : ℝ) + 1) ^ d)⁻¹ * ∑ x ∈ corner d n, stateSemi ω (translation d ℓ x B) :=
        mul_le_mul_of_nonneg_left (stateSemi_sum_le ω _ _) (inv_nonneg.mpr (le_of_lt hpos))
    _ = (((n : ℝ) + 1) ^ d)⁻¹ * ∑ _x ∈ corner d n, stateSemi ω B := by
        simp only [stateSemi_translation hω]
    _ = (((n : ℝ) + 1) ^ d)⁻¹ * (((corner d n).card : ℝ) * stateSemi ω B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((n : ℝ) + 1) ^ d)⁻¹ * ((n : ℝ) + 1) ^ d * stateSemi ω B := by
        rw [card_corner]; push_cast; ring
    _ = stateSemi ω B := by rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

private lemma tendsto_norm_boxAverage_convex_sub (hd : 1 ≤ d) {A B : QuasiLocal d ℓ}
    (hB : IsTranslateConvex A B) :
    Tendsto (fun n => ‖boxAverage n B - boxAverage n A‖) atTop (𝓝 0) := by
  rcases hB with ⟨ι, c, hc, hs, rfl⟩
  have hdiff (n : ℕ) : boxAverage n (∑ v ∈ ι, (c v : ℂ) • translation d ℓ v A) - boxAverage n A =
      ∑ v ∈ ι, (c v : ℂ) • (boxAverage n (translation d ℓ v A) - boxAverage n A) := by
    rw [boxAverage_sum]
    simp_rw [boxAverage_smul, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hsc : (∑ v ∈ ι, (c v : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
    rw [hsc, one_smul]
  have hle (n : ℕ) : ‖boxAverage n (∑ v ∈ ι, (c v : ℂ) • translation d ℓ v A) - boxAverage n A‖ ≤
      ∑ v ∈ ι, c v * ‖boxAverage n (translation d ℓ v A) - boxAverage n A‖ := by
    rw [hdiff n]
    calc ‖∑ v ∈ ι, (c v : ℂ) • (boxAverage n (translation d ℓ v A) - boxAverage n A)‖
        ≤ ∑ v ∈ ι, ‖(c v : ℂ) • (boxAverage n (translation d ℓ v A) - boxAverage n A)‖ :=
          norm_sum_le _ _
      _ = ∑ v ∈ ι, c v * ‖boxAverage n (translation d ℓ v A) - boxAverage n A‖ := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc v hv)]
  have hlim : Tendsto
      (fun n => ∑ v ∈ ι, c v * ‖boxAverage n (translation d ℓ v A) - boxAverage n A‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ v ∈ ι, c v * 0 := by simp
    rw [h0]
    exact tendsto_finset_sum ι fun v _ =>
      (tendsto_norm_boxAverage_translation_sub hd v A).const_mul (c v)
  exact squeeze_zero (fun _ => norm_nonneg _) hle hlim

private lemma stateSemi_boxAverage_tendsto (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A : QuasiLocal d ℓ) :
    ∃ μ : ℝ, (∀ B, IsTranslateConvex A B → μ ≤ stateSemi ω B) ∧
      Tendsto (fun n => stateSemi ω (boxAverage n A)) atTop (𝓝 μ) := by
  let S : Set ℝ := {r | ∃ B, IsTranslateConvex A B ∧ r = stateSemi ω B}
  have hne : S.Nonempty :=
    ⟨stateSemi ω (boxAverage 0 A), boxAverage 0 A, boxAverage_isTranslateConvex 0 A, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨B, _, rfl⟩; exact stateSemi_nonneg ω B⟩
  let μ := sInf S
  have hle : ∀ B, IsTranslateConvex A B → μ ≤ stateSemi ω B := fun B hB =>
    csInf_le hbdd ⟨B, hB, rfl⟩
  refine ⟨μ, hle, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, ⟨B, hB, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (by linarith : μ < μ + ε / 2)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_norm_boxAverage_convex_sub hd hB)
    (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hlow : μ ≤ stateSemi ω (boxAverage n A) := hle _ (boxAverage_isTranslateConvex n A)
  have htri : stateSemi ω (boxAverage n A) ≤
      stateSemi ω (boxAverage n B) + stateSemi ω (boxAverage n A - boxAverage n B) := by
    have hsplit : boxAverage n A = boxAverage n B + (boxAverage n A - boxAverage n B) := by abel
    conv_lhs => rw [hsplit]
    exact stateSemi_add_le ω _ _
  have hnorm : ‖boxAverage n A - boxAverage n B‖ < ε / 4 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev] at h1
    exact h1
  have hup : stateSemi ω (boxAverage n A) < μ + ε := by
    have h1 := stateSemi_boxAverage_le hω n B
    have h2 := stateSemi_le_two_mul_norm ω (boxAverage n A - boxAverage n B)
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

private lemma stateSemi_boxAverage_cauchy (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A : QuasiLocal d ℓ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k →
      stateSemi ω (boxAverage n A - boxAverage k A) < ε := by
  obtain ⟨μ, hle, hlim⟩ := stateSemi_boxAverage_tendsto hd hω A
  have hμ : 0 ≤ μ := by
    have hneg : -μ ≤ 0 :=
      le_of_tendsto' hlim.neg fun n => by linarith [stateSemi_nonneg ω (boxAverage n A)]
    linarith
  have hsq_lim : Tendsto (fun n => stateSemi ω (boxAverage n A) ^ 2) atTop (𝓝 (μ ^ 2)) :=
    hlim.pow 2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq_lim (ε ^ 2 / 4) (by positivity)
  refine ⟨N, fun n k hn hk => ?_⟩
  have hmid : μ ≤ (1 / 2 : ℝ) * stateSemi ω (boxAverage n A + boxAverage k A) := by
    have h1 := hle _ (midpoint_isTranslateConvex
      (boxAverage_isTranslateConvex n A) (boxAverage_isTranslateConvex k A))
    rw [stateSemi_smul] at h1
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rwa [hhalf] at h1
  have hmid_sq : 4 * μ ^ 2 ≤ stateSemi ω (boxAverage n A + boxAverage k A) ^ 2 := by
    nlinarith
  have hpar := stateSemi_parallelogram ω (boxAverage n A) (boxAverage k A)
  have hn' : stateSemi ω (boxAverage n A) ^ 2 < μ ^ 2 + ε ^ 2 / 4 := by
    have h := hN n hn
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hk' : stateSemi ω (boxAverage k A) ^ 2 < μ ^ 2 + ε ^ 2 / 4 := by
    have h := hN k hk
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hdiff_sq : stateSemi ω (boxAverage n A - boxAverage k A) ^ 2 < ε ^ 2 := by linarith
  by_contra hge
  push_neg at hge
  nlinarith [stateSemi_nonneg ω (boxAverage n A - boxAverage k A)]

private lemma tendsto_mul_boxAverage_exists (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) :
    ∃ z : ℂ, Tendsto (fun n => ω.functional (X * boxAverage n A)) atTop (𝓝 z) := by
  have hcauchy : CauchySeq (fun n => ω.functional (X * boxAverage n A)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M := stateSemi ω (star X) + 1
    have hM : 0 < M := by linarith [stateSemi_nonneg ω (star X)]
    obtain ⟨N, hN⟩ := stateSemi_boxAverage_cauchy hd hω A (ε / M) (div_pos hε hM)
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [dist_eq_norm, ← clm_sub, ← mul_sub]
    have hcs : ‖ω.functional (X * (boxAverage n A - boxAverage k A))‖ ≤
        stateSemi ω (star X) * stateSemi ω (boxAverage n A - boxAverage k A) := by
      have hss : X = star (star X) := (star_star X).symm
      conv_lhs => rw [hss]
      exact state_cauchy_schwarz ω (star X) (boxAverage n A - boxAverage k A)
    have hlt := hN n k hn hk
    have h1 : stateSemi ω (star X) * stateSemi ω (boxAverage n A - boxAverage k A) <
        M * (ε / M) := by
      have hss0 := stateSemi_nonneg ω (star X)
      have hds0 := stateSemi_nonneg ω (boxAverage n A - boxAverage k A)
      nlinarith [div_pos hε hM]
    have h2 : M * (ε / M) = ε := mul_div_cancel₀ ε (ne_of_gt hM)
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

private def limitFun (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) : ℂ :=
  limUnder atTop fun n => ω.functional (X * boxAverage n A)

private lemma tendsto_limitFun (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) :
    Tendsto (fun n => ω.functional (X * boxAverage n A)) atTop
      (𝓝 (limitFun hd hω A X)) := by
  obtain ⟨z, hz⟩ := tendsto_mul_boxAverage_exists hd hω A X
  have heq : limitFun hd hω A X = z := hz.limUnder_eq
  rwa [heq]

private lemma limitFun_add (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X Y : QuasiLocal d ℓ) :
    limitFun hd hω A (X + Y) = limitFun hd hω A X + limitFun hd hω A Y := by
  have hX := tendsto_limitFun hd hω A X
  have hY := tendsto_limitFun hd hω A Y
  have hXY := tendsto_limitFun hd hω A (X + Y)
  have heq : (fun n => ω.functional ((X + Y) * boxAverage n A)) =
      fun n => ω.functional (X * boxAverage n A) + ω.functional (Y * boxAverage n A) := by
    funext n; rw [add_mul, clm_add]
  rw [heq] at hXY
  exact tendsto_nhds_unique hXY (hX.add hY)

private lemma limitFun_smul (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A : QuasiLocal d ℓ) (c : ℂ) (X : QuasiLocal d ℓ) :
    limitFun hd hω A (c • X) = c * limitFun hd hω A X := by
  have hX := tendsto_limitFun hd hω A X
  have hcX := tendsto_limitFun hd hω A (c • X)
  have heq : (fun n => ω.functional ((c • X) * boxAverage n A)) =
      fun n => c * ω.functional (X * boxAverage n A) := by
    funext n; rw [smul_mul_eq, clm_smul]
  rw [heq] at hcX
  exact tendsto_nhds_unique hcX (hX.const_mul c)

private lemma limitFun_norm_le (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) :
    ‖limitFun hd hω A X‖ ≤ (4 * ‖A‖) * ‖X‖ := by
  have hX := tendsto_limitFun hd hω A X
  refine le_of_tendsto hX.norm (Eventually.of_forall fun n => ?_)
  calc ‖ω.functional (X * boxAverage n A)‖
      ≤ ‖ω.functional‖ * ‖X * boxAverage n A‖ := ω.functional.le_opNorm _
    _ ≤ 4 * (‖X‖ * ‖boxAverage n A‖) :=
        mul_le_mul (state_norm_bound ω) (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 4 * (‖X‖ * ‖A‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_boxAverage_le n A) (norm_nonneg X)) (by norm_num)
    _ = (4 * ‖A‖) * ‖X‖ := by ring

private def limitFunctional (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A : QuasiLocal d ℓ) : QuasiLocal d ℓ →L[ℂ] ℂ :=
  mkComplexCLM (limitFun hd hω A) (limitFun_add hd hω A) (limitFun_smul hd hω A)
    (4 * ‖A‖) (limitFun_norm_le hd hω A)

private lemma tendsto_limitFunctional (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) :
    Tendsto (fun n => ω.functional (X * boxAverage n A)) atTop
      (𝓝 (limitFunctional hd hω A X)) :=
  tendsto_limitFun hd hω A X

private lemma state_boxAverage_eq {ω : State d ℓ} (hω : TranslationInvariant ω)
    (n : ℕ) (A : QuasiLocal d ℓ) :
    ω.functional (boxAverage n A) = ω.functional A := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have htr : ∀ x : Site d, ω.functional (translation d ℓ x A) = ω.functional A := fun x => hω x A
  rw [boxAverage, boxAverage_coeff, clm_smul, clm_sum]
  simp only [htr, Finset.sum_const, card_corner, nsmul_eq_mul]
  have hcast : (((n + 1) ^ d : ℕ) : ℂ) = ((((n : ℝ) + 1) ^ d : ℝ) : ℂ) := by push_cast; rfl
  rw [← mul_assoc, hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos),
    Complex.ofReal_one, one_mul]

private lemma limitFunctional_one (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A : QuasiLocal d ℓ) :
    limitFunctional hd hω A 1 = ω.functional A := by
  have hlim := tendsto_limitFunctional hd hω A 1
  have hconst : (fun n => ω.functional (1 * boxAverage n A)) = fun _ => ω.functional A := by
    funext n; rw [one_mul, state_boxAverage_eq hω n A]
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma limitFunctional_one_sub (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) :
    limitFunctional hd hω (1 - A) X = ω.functional X - limitFunctional hd hω A X := by
  have h1 := tendsto_limitFunctional hd hω (1 - A) X
  have h2 := tendsto_limitFunctional hd hω A X
  have heq : (fun n => ω.functional (X * boxAverage n (1 - A))) =
      fun n => ω.functional X - ω.functional (X * boxAverage n A) := by
    funext n
    rw [boxAverage_sub, boxAverage_one, mul_sub, mul_one, clm_sub]
  have hlim : Tendsto (fun n => ω.functional (X * boxAverage n (1 - A))) atTop
      (𝓝 (ω.functional X - limitFunctional hd hω A X)) := by
    rw [heq]
    exact tendsto_const_nhds.sub h2
  exact tendsto_nhds_unique h1 hlim

private lemma limitFunctional_translation (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A : QuasiLocal d ℓ) (v : Site d) (X : QuasiLocal d ℓ) :
    limitFunctional hd hω A (translation d ℓ v X) = limitFunctional hd hω A X := by
  have h1 := tendsto_limitFunctional hd hω A (translation d ℓ v X)
  have h2 := tendsto_limitFunctional hd hω A X
  have hdiff_lim : Tendsto
      (fun n => ω.functional (translation d ℓ v X * boxAverage n A) -
        ω.functional (X * boxAverage n A)) atTop (𝓝 0) := by
    have hrew (n : ℕ) :
        ω.functional (translation d ℓ v X * boxAverage n A) - ω.functional (X * boxAverage n A) =
          ω.functional (X * (boxAverage n (translation d ℓ (-v) A) - boxAverage n A)) := by
      have hinv : ω.functional (translation d ℓ v X * boxAverage n A) =
          ω.functional (X * boxAverage n (translation d ℓ (-v) A)) := by
        rw [← hω (-v) (translation d ℓ v X * boxAverage n A), tr_mul, translation_add,
          neg_add_cancel, translation_zero, translation_boxAverage]
      rw [hinv, ← clm_sub, ← mul_sub]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle (n : ℕ) :
        ‖ω.functional (translation d ℓ v X * boxAverage n A) -
          ω.functional (X * boxAverage n A)‖ ≤
          4 * ‖X‖ * ‖boxAverage n (translation d ℓ (-v) A) - boxAverage n A‖ := by
      rw [hrew n]
      calc ‖ω.functional (X * (boxAverage n (translation d ℓ (-v) A) - boxAverage n A))‖
          ≤ ‖ω.functional‖ * ‖X * (boxAverage n (translation d ℓ (-v) A) - boxAverage n A)‖ :=
            ω.functional.le_opNorm _
        _ ≤ 4 * (‖X‖ * ‖boxAverage n (translation d ℓ (-v) A) - boxAverage n A‖) :=
            mul_le_mul (state_norm_bound ω) (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
        _ = 4 * ‖X‖ * ‖boxAverage n (translation d ℓ (-v) A) - boxAverage n A‖ := by ring
    have hlim0 : Tendsto
        (fun n => 4 * ‖X‖ * ‖boxAverage n (translation d ℓ (-v) A) - boxAverage n A‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_norm_boxAverage_translation_sub hd (-v) A).const_mul (4 * ‖X‖)
    exact squeeze_zero (fun _ => norm_nonneg _) hle hlim0
  have hsub := h1.sub h2
  have hz : limitFunctional hd hω A (translation d ℓ v X) - limitFunctional hd hω A X = 0 :=
    tendsto_nhds_unique hsub hdiff_lim
  exact sub_eq_zero.mp hz

/-! ### Step 5: Asymptotic abelianness and positivity -/

private lemma loc_atSite_single {Λ : Finset (Fin d → ℤ)} (x : Λ) (a b : Level ℓ) :
    loc Λ (atSite x (Matrix.single a b 1)) = localUnit d ℓ x.val a b :=
  (exists_local d ℓ Λ).choose_spec x a b

private lemma translation_localUnit (y x : Site d) (a b : Level ℓ) :
    translation d ℓ y (localUnit d ℓ x a b) = localUnit d ℓ (y + x) a b := by
  let Λ : Finset (Fin d → ℤ) := {x}
  let hx : x ∈ Λ := Finset.mem_singleton_self x
  let hyx : y + x ∈ Λ.map (addLeftEmbedding y) :=
    Finset.mem_map_of_mem (addLeftEmbedding y) hx
  rw [← loc_atSite_single (⟨x, hx⟩ : Λ) a b, translation_loc]
  have hmov : moved y (atSite (⟨x, hx⟩ : Λ) (Matrix.single a b 1)) =
      atSite (⟨y + x, hyx⟩ : Λ.map (addLeftEmbedding y)) (Matrix.single a b 1) := by
    funext σ τ
    simp only [moved, atSite]
    have h1 : ∀ z : Λ, z ≠ ⟨x, hx⟩ →
        σ ⟨y + z.val, Finset.mem_map_of_mem (addLeftEmbedding y) z.property⟩ =
          τ ⟨y + z.val, Finset.mem_map_of_mem (addLeftEmbedding y) z.property⟩ := by
      intro z hz
      exfalso
      apply hz
      apply Subtype.ext
      exact Finset.mem_singleton.mp z.property
    have h2 : ∀ w : Λ.map (addLeftEmbedding y), w ≠ ⟨y + x, hyx⟩ → σ w = τ w := by
      intro w hw
      exfalso
      apply hw
      apply Subtype.ext
      rcases Finset.mem_map.mp w.property with ⟨z, hz, hzw⟩
      rw [Finset.mem_singleton.mp hz] at hzw
      exact hzw.symm
    rw [if_pos h1, if_pos h2]
  rw [hmov, loc_atSite_single (⟨y + x, hyx⟩ : Λ.map (addLeftEmbedding y)) a b]

private def finCommSubalg (d ℓ : ℕ) : StarSubalgebra ℂ (QuasiLocal d ℓ) where
  carrier := {A | ∃ F : Finset (Site d),
    ∀ z : Site d, z ∉ F → ∀ c e : Level ℓ, Commute (localUnit d ℓ z c e) A}
  zero_mem' := ⟨∅, fun _ _ _ _ => Commute.zero_right _⟩
  one_mem' := ⟨∅, fun _ _ _ _ => Commute.one_right _⟩
  add_mem' := by
    rintro A B ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F ∪ G, fun z hz c e => ?_⟩
    have h1 : z ∉ F := fun h => hz (Finset.mem_union_left G h)
    have h2 : z ∉ G := fun h => hz (Finset.mem_union_right F h)
    exact (hF z h1 c e).add_right (hG z h2 c e)
  mul_mem' := by
    rintro A B ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F ∪ G, fun z hz c e => ?_⟩
    have h1 : z ∉ F := fun h => hz (Finset.mem_union_left G h)
    have h2 : z ∉ G := fun h => hz (Finset.mem_union_right F h)
    exact (hF z h1 c e).mul_right (hG z h2 c e)
  algebraMap_mem' := fun r => ⟨∅, fun z _ c e => by
    show localUnit d ℓ z c e * algebraMap ℂ (QuasiLocal d ℓ) r =
      algebraMap ℂ (QuasiLocal d ℓ) r * localUnit d ℓ z c e
    exact (Algebra.commutes r (localUnit d ℓ z c e)).symm⟩
  star_mem' := by
    rintro A ⟨F, hF⟩
    refine ⟨F, fun z hz c e => ?_⟩
    have h := (hF z hz e c).eq
    have hs := congrArg star h
    rw [star_mul, star_mul, star_localUnit] at hs
    exact hs.symm

private lemma localCore_le_finCommSubalg (d ℓ : ℕ) :
    localCore d ℓ ≤ finCommSubalg d ℓ := by
  apply StarAlgebra.adjoin_le
  rintro _ ⟨x, a, b, rfl⟩
  refine ⟨{x}, fun z hz c e => ?_⟩
  exact localUnits_commute (fun h => hz (Finset.mem_singleton.mpr h)) c e a b

private lemma add_one_le_pow (hd : 1 ≤ d) (n : ℕ) : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ d := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow1 : ∀ k : ℕ, (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith
  have hsplit : ((n : ℝ) + 1) ^ d = ((n : ℝ) + 1) ^ (d - 1) * ((n : ℝ) + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ]
  rw [hsplit]
  nlinarith [hpow1 (d - 1)]

private lemma card_badComm_le (n : ℕ) (y : Site d) (F : Finset (Site d)) :
    ((corner d n).filter fun x => y - x ∈ F).card ≤ F.card := by
  let bad := (corner d n).filter fun x => y - x ∈ F
  have hsub : bad.image (fun x => y - x) ⊆ F := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  have hinj : Function.Injective (fun x : Site d => y - x) := by
    intro x₁ x₂ h
    have h' := congrArg (fun u => y - u) h
    simpa only [sub_sub_cancel] using h'
  calc bad.card = (bad.image (fun x => y - x)).card :=
        (Finset.card_image_of_injective bad hinj).symm
    _ ≤ F.card := Finset.card_le_card hsub

private lemma comm_localUnit_translation_eq_zero (y x : Site d) (c e : Level ℓ)
    {F : Finset (Site d)} {A : QuasiLocal d ℓ}
    (hF : ∀ z : Site d, z ∉ F → ∀ c' e' : Level ℓ, Commute (localUnit d ℓ z c' e') A)
    (hnot : y - x ∉ F) :
    localUnit d ℓ y c e * translation d ℓ x A - translation d ℓ x A * localUnit d ℓ y c e = 0 := by
  have hcomm : Commute (localUnit d ℓ (y - x) c e) A := hF (y - x) hnot c e
  have htr := congrArg (translation d ℓ x) hcomm.eq
  rw [tr_mul, tr_mul, translation_localUnit] at htr
  have hadd : x + (y - x) = y := by abel
  rw [hadd] at htr
  exact sub_eq_zero.mpr htr

private lemma norm_comm_translation_le (X A : QuasiLocal d ℓ) (x : Site d) :
    ‖X * translation d ℓ x A - translation d ℓ x A * X‖ ≤ 2 * ‖X‖ * ‖A‖ := by
  calc ‖X * translation d ℓ x A - translation d ℓ x A * X‖
      ≤ ‖X * translation d ℓ x A‖ + ‖translation d ℓ x A * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖translation d ℓ x A‖ + ‖translation d ℓ x A‖ * ‖X‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖X‖ * ‖A‖ := by rw [norm_translation]; ring

private lemma norm_comm_localUnit_boxAverage_le (hd : 1 ≤ d) (y : Site d) (c e : Level ℓ)
    {F : Finset (Site d)} {A : QuasiLocal d ℓ}
    (hF : ∀ z : Site d, z ∉ F → ∀ c' e' : Level ℓ, Commute (localUnit d ℓ z c' e') A) (n : ℕ) :
    ‖localUnit d ℓ y c e * boxAverage n A - boxAverage n A * localUnit d ℓ y c e‖ ≤
      (2 * (F.card : ℝ) * ‖localUnit d ℓ y c e‖ * ‖A‖) / ((n : ℝ) + 1) := by
  let X := localUnit d ℓ y c e
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hposd : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have h2XA : 0 ≤ 2 * ‖X‖ * ‖A‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg X)) (norm_nonneg A)
  have hF2XA : 0 ≤ (F.card : ℝ) * (2 * ‖X‖ * ‖A‖) :=
    mul_nonneg (Nat.cast_nonneg _) h2XA
  let bad := (corner d n).filter fun x => y - x ∈ F
  have hsum_eq : ∑ x ∈ corner d n, (X * translation d ℓ x A - translation d ℓ x A * X) =
      ∑ x ∈ bad, (X * translation d ℓ x A - translation d ℓ x A * X) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    exact comm_localUnit_translation_eq_zero y x c e hF
      fun hmem => hnot (Finset.mem_filter.mpr ⟨hx, hmem⟩)
  have hsum_norm : ‖∑ x ∈ bad, (X * translation d ℓ x A - translation d ℓ x A * X)‖ ≤
      (F.card : ℝ) * (2 * ‖X‖ * ‖A‖) := by
    calc ‖∑ x ∈ bad, (X * translation d ℓ x A - translation d ℓ x A * X)‖
        ≤ ∑ x ∈ bad, ‖X * translation d ℓ x A - translation d ℓ x A * X‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ bad, (2 * ‖X‖ * ‖A‖) :=
          Finset.sum_le_sum fun x _ => norm_comm_translation_le X A x
      _ = (bad.card : ℝ) * (2 * ‖X‖ * ‖A‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F.card : ℝ) * (2 * ‖X‖ * ‖A‖) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_badComm_le n y F)) h2XA
  have hinv_le : (((n : ℝ) + 1) ^ d)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
    inv_anti₀ hpos1 (add_one_le_pow hd n)
  rw [boxAverage, boxAverage_coeff, comm_smul_sum, hsum_eq, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hposd))]
  calc (((n : ℝ) + 1) ^ d)⁻¹ * ‖∑ x ∈ bad, (X * translation d ℓ x A - translation d ℓ x A * X)‖
      ≤ (((n : ℝ) + 1) ^ d)⁻¹ * ((F.card : ℝ) * (2 * ‖X‖ * ‖A‖)) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr (le_of_lt hposd))
    _ ≤ ((n : ℝ) + 1)⁻¹ * ((F.card : ℝ) * (2 * ‖X‖ * ‖A‖)) :=
        mul_le_mul_of_nonneg_right hinv_le hF2XA
    _ = (2 * (F.card : ℝ) * ‖X‖ * ‖A‖) / ((n : ℝ) + 1) := by rw [div_eq_mul_inv]; ring

private lemma comm_boxAverage_tendsto_zero_localUnit (hd : 1 ≤ d) (y : Site d) (c e : Level ℓ)
    (A : QuasiLocal d ℓ) :
    Tendsto (fun n => ‖localUnit d ℓ y c e * boxAverage n A -
      boxAverage n A * localUnit d ℓ y c e‖) atTop (𝓝 0) := by
  let X := localUnit d ℓ y c e
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (4 * (‖X‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨A', hA', hdist⟩ := Metric.mem_closure_iff.mp (localCore_dense d ℓ A) δ hδ
  have hnorm_diff : ‖A - A'‖ < δ := by rwa [dist_eq_norm] at hdist
  obtain ⟨F, hF⟩ := localCore_le_finCommSubalg d ℓ hA'
  have hlim' : Tendsto (fun n => ‖X * boxAverage n A' - boxAverage n A' * X‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_comm_localUnit_boxAverage_le hd y c e hF n)
      (tendsto_const_div_add_one _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim' (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖X * boxAverage n A' - boxAverage n A' * X‖ < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hsplit : X * boxAverage n A - boxAverage n A * X =
      (X * boxAverage n A' - boxAverage n A' * X) +
        (X * boxAverage n (A - A') - boxAverage n (A - A') * X) := by
    rw [boxAverage_sub]
    exact comm_sub_right X (boxAverage n A) (boxAverage n A')
  have h2 : ‖X * boxAverage n (A - A') - boxAverage n (A - A') * X‖ ≤ 2 * ‖X‖ * ‖A - A'‖ := by
    calc ‖X * boxAverage n (A - A') - boxAverage n (A - A') * X‖
        ≤ ‖X * boxAverage n (A - A')‖ + ‖boxAverage n (A - A') * X‖ := norm_sub_le _ _
      _ ≤ ‖X‖ * ‖boxAverage n (A - A')‖ + ‖boxAverage n (A - A')‖ * ‖X‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X‖ * ‖A - A'‖ + ‖A - A'‖ * ‖X‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_boxAverage_le n _) (norm_nonneg X))
            (mul_le_mul_of_nonneg_right (norm_boxAverage_le n _) (norm_nonneg X))
      _ = 2 * ‖X‖ * ‖A - A'‖ := by ring
  have h3 : 2 * ‖X‖ * ‖A - A'‖ ≤ ε / 2 := by
    have hden : (0 : ℝ) < 4 * (‖X‖ + 1) := by positivity
    have hmul : 2 * ‖X‖ * δ ≤ ε / 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [norm_nonneg X]
    have hle : 2 * ‖X‖ * ‖A - A'‖ ≤ 2 * ‖X‖ * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hnorm_diff) (by positivity)
    linarith
  calc ‖X * boxAverage n A - boxAverage n A * X‖
      ≤ ‖X * boxAverage n A' - boxAverage n A' * X‖ +
        ‖X * boxAverage n (A - A') - boxAverage n (A - A') * X‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ < ε := by linarith

private def asympCommSubalg (A : QuasiLocal d ℓ) : StarSubalgebra ℂ (QuasiLocal d ℓ) where
  carrier := {X | Tendsto (fun n => ‖X * boxAverage n A - boxAverage n A * X‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖X * boxAverage n (star A) - boxAverage n (star A) * X‖) atTop (𝓝 0)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    have hadd (B X Y : QuasiLocal d ℓ)
        (hX : Tendsto (fun n => ‖X * boxAverage n B - boxAverage n B * X‖) atTop (𝓝 0))
        (hY : Tendsto (fun n => ‖Y * boxAverage n B - boxAverage n B * Y‖) atTop (𝓝 0)) :
        Tendsto (fun n => ‖(X + Y) * boxAverage n B - boxAverage n B * (X + Y)‖) atTop (𝓝 0) := by
      have hle (n : ℕ) : ‖(X + Y) * boxAverage n B - boxAverage n B * (X + Y)‖ ≤
          ‖X * boxAverage n B - boxAverage n B * X‖ +
            ‖Y * boxAverage n B - boxAverage n B * Y‖ := by
        have : (X + Y) * boxAverage n B - boxAverage n B * (X + Y) =
            (X * boxAverage n B - boxAverage n B * X) +
              (Y * boxAverage n B - boxAverage n B * Y) := by
          rw [add_mul, mul_add]; abel
        rw [this]
        exact norm_add_le _ _
      exact squeeze_zero (fun _ => norm_nonneg _) hle (by simpa only [add_zero] using hX.add hY)
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    exact ⟨hadd A X Y hX1 hY1, hadd (star A) X Y hX2 hY2⟩
  mul_mem' := by
    have hmul (B X Y : QuasiLocal d ℓ)
        (hX : Tendsto (fun n => ‖X * boxAverage n B - boxAverage n B * X‖) atTop (𝓝 0))
        (hY : Tendsto (fun n => ‖Y * boxAverage n B - boxAverage n B * Y‖) atTop (𝓝 0)) :
        Tendsto (fun n => ‖(X * Y) * boxAverage n B - boxAverage n B * (X * Y)‖) atTop (𝓝 0) := by
      have hle (n : ℕ) : ‖(X * Y) * boxAverage n B - boxAverage n B * (X * Y)‖ ≤
          ‖X‖ * ‖Y * boxAverage n B - boxAverage n B * Y‖ +
            ‖X * boxAverage n B - boxAverage n B * X‖ * ‖Y‖ := by
        rw [comm_mul_split X Y (boxAverage n B)]
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      have hlim : Tendsto (fun n => ‖X‖ * ‖Y * boxAverage n B - boxAverage n B * Y‖ +
          ‖X * boxAverage n B - boxAverage n B * X‖ * ‖Y‖) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul, add_zero] using
          (hY.const_mul ‖X‖).add (hX.mul_const ‖Y‖)
      exact squeeze_zero (fun _ => norm_nonneg _) hle hlim
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    exact ⟨hmul A X Y hX1 hY1, hmul (star A) X Y hX2 hY2⟩
  algebraMap_mem' := by
    intro r
    have hcomm (B : QuasiLocal d ℓ) :
        (fun n => ‖algebraMap ℂ (QuasiLocal d ℓ) r * boxAverage n B -
          boxAverage n B * algebraMap ℂ (QuasiLocal d ℓ) r‖) = fun _ => 0 := by
      funext n
      rw [Algebra.commutes, sub_self, norm_zero]
    exact ⟨by rw [hcomm A]; exact tendsto_const_nhds,
      by rw [hcomm (star A)]; exact tendsto_const_nhds⟩
  star_mem' := by
    have hflip (B X : QuasiLocal d ℓ) :
        (fun n => ‖star X * boxAverage n B - boxAverage n B * star X‖) =
          fun n => ‖X * boxAverage n (star B) - boxAverage n (star B) * X‖ := by
      funext n
      have h := star_comm_eq X (boxAverage n B)
      rw [star_boxAverage] at h
      calc ‖star X * boxAverage n B - boxAverage n B * star X‖
          = ‖-(star X * boxAverage n B - boxAverage n B * star X)‖ := (norm_neg _).symm
        _ = ‖star (X * boxAverage n (star B) - boxAverage n (star B) * X)‖ := by rw [← h]
        _ = ‖X * boxAverage n (star B) - boxAverage n (star B) * X‖ := norm_star_eq _
    rintro X ⟨hX1, hX2⟩
    refine ⟨?_, ?_⟩
    · rw [hflip A X]; exact hX2
    · rw [hflip (star A) X, star_star]; exact hX1

private lemma comm_boxAverage_tendsto_zero (hd : 1 ≤ d) (A X : QuasiLocal d ℓ) :
    Tendsto (fun n => ‖X * boxAverage n A - boxAverage n A * X‖) atTop (𝓝 0) := by
  have hle_sub : localCore d ℓ ≤ asympCommSubalg A := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨y, c, e, rfl⟩
    exact ⟨comm_boxAverage_tendsto_zero_localUnit hd y c e A,
      comm_boxAverage_tendsto_zero_localUnit hd y c e (star A)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (4 * (‖A‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨X', hX', hdist⟩ := Metric.mem_closure_iff.mp (localCore_dense d ℓ X) δ hδ
  have hnorm_diff : ‖X - X'‖ < δ := by rwa [dist_eq_norm] at hdist
  have hlim' : Tendsto (fun n => ‖X' * boxAverage n A - boxAverage n A * X'‖) atTop (𝓝 0) :=
    (hle_sub hX').1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim' (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖X' * boxAverage n A - boxAverage n A * X'‖ < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have h2 : ‖(X - X') * boxAverage n A - boxAverage n A * (X - X')‖ ≤ 2 * ‖X - X'‖ * ‖A‖ := by
    calc ‖(X - X') * boxAverage n A - boxAverage n A * (X - X')‖
        ≤ ‖(X - X') * boxAverage n A‖ + ‖boxAverage n A * (X - X')‖ := norm_sub_le _ _
      _ ≤ ‖X - X'‖ * ‖boxAverage n A‖ + ‖boxAverage n A‖ * ‖X - X'‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X - X'‖ * ‖A‖ + ‖A‖ * ‖X - X'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_boxAverage_le n A) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (norm_boxAverage_le n A) (norm_nonneg _))
      _ = 2 * ‖X - X'‖ * ‖A‖ := by ring
  have h3 : 2 * ‖X - X'‖ * ‖A‖ ≤ ε / 2 := by
    have hden : (0 : ℝ) < 4 * (‖A‖ + 1) := by positivity
    have hmul : 2 * δ * ‖A‖ ≤ ε / 2 := by
      dsimp only [δ]
      have : 2 * (ε / (4 * (‖A‖ + 1))) * ‖A‖ = (2 * ‖A‖ * ε) / (4 * (‖A‖ + 1)) := by ring
      rw [this, div_le_iff₀ hden]
      nlinarith [norm_nonneg A]
    have hle : 2 * ‖X - X'‖ * ‖A‖ ≤ 2 * δ * ‖A‖ := by
      have : 0 ≤ 2 * ‖A‖ := by positivity
      nlinarith
    linarith
  calc ‖X * boxAverage n A - boxAverage n A * X‖
      ≤ ‖X' * boxAverage n A - boxAverage n A * X'‖ +
        ‖(X - X') * boxAverage n A - boxAverage n A * (X - X')‖ := by
          rw [comm_sub_left X X' (boxAverage n A)]; exact norm_add_le _ _
    _ < ε := by linarith

private lemma boxAverage_sandwich_pos (ω : State d ℓ) {A B : QuasiLocal d ℓ}
    (hB : A = star B * B) (n : ℕ) (X : QuasiLocal d ℓ) :
    (ω.functional (star X * boxAverage n A * X)).im = 0 ∧
      0 ≤ (ω.functional (star X * boxAverage n A * X)).re := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have htr_eq : ∑ x ∈ corner d n, translation d ℓ x A =
      ∑ x ∈ corner d n, star (translation d ℓ x B) * translation d ℓ x B := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hB, tr_mul, tr_star]
  have hsand : star X * boxAverage n A * X =
      (((((n : ℝ) + 1) ^ d)⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ corner d n, star (translation d ℓ x B * X) * (translation d ℓ x B * X) := by
    rw [boxAverage, boxAverage_coeff, htr_eq]
    exact star_mul_smul_sum_mul (corner d n) _ (fun x => translation d ℓ x B) X
  rw [hsand, clm_smul, clm_sum]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.im_sum, Complex.re_sum]
  constructor
  · have hsum0 : ∑ x ∈ corner d n,
        (ω.functional (star (translation d ℓ x B * X) * (translation d ℓ x B * X))).im = 0 :=
      Finset.sum_eq_zero fun x _ => (ω.positive (translation d ℓ x B * X)).1
    rw [hsum0, mul_zero]
  · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos))
      (Finset.sum_nonneg fun x _ => (ω.positive (translation d ℓ x B * X)).2)

private lemma tendsto_sandwich_limitFunctional (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) (A X : QuasiLocal d ℓ) :
    Tendsto (fun n => ω.functional (star X * boxAverage n A * X)) atTop
      (𝓝 (limitFunctional hd hω A (star X * X))) := by
  have h1 := tendsto_limitFunctional hd hω A (star X * X)
  have hdiff : Tendsto (fun n => ω.functional (star X * X * boxAverage n A) -
      ω.functional (star X * boxAverage n A * X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle (n : ℕ) : ‖ω.functional (star X * X * boxAverage n A) -
        ω.functional (star X * boxAverage n A * X)‖ ≤
        4 * ‖star X‖ * ‖X * boxAverage n A - boxAverage n A * X‖ := by
      have heq : star X * X * boxAverage n A - star X * boxAverage n A * X =
          star X * (X * boxAverage n A - boxAverage n A * X) := by
        rw [mul_sub, mul_assoc, mul_assoc]
      rw [← clm_sub, heq]
      calc ‖ω.functional (star X * (X * boxAverage n A - boxAverage n A * X))‖
          ≤ ‖ω.functional‖ * ‖star X * (X * boxAverage n A - boxAverage n A * X)‖ :=
            ω.functional.le_opNorm _
        _ ≤ 4 * (‖star X‖ * ‖X * boxAverage n A - boxAverage n A * X‖) :=
            mul_le_mul (state_norm_bound ω) (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
        _ = 4 * ‖star X‖ * ‖X * boxAverage n A - boxAverage n A * X‖ := by ring
    have hlim0 : Tendsto (fun n => 4 * ‖star X‖ * ‖X * boxAverage n A - boxAverage n A * X‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (comm_boxAverage_tendsto_zero hd A X).const_mul (4 * ‖star X‖)
    exact squeeze_zero (fun _ => norm_nonneg _) hle hlim0
  have hsub := h1.sub hdiff
  have heq : (fun n => ω.functional (star X * X * boxAverage n A) -
      (ω.functional (star X * X * boxAverage n A) -
        ω.functional (star X * boxAverage n A * X))) =
      fun n => ω.functional (star X * boxAverage n A * X) := by
    funext n; ring
  rw [heq, sub_zero] at hsub
  exact hsub

private lemma limitFunctional_positive (hd : 1 ≤ d) {ω : State d ℓ}
    (hω : TranslationInvariant ω) {A B : QuasiLocal d ℓ} (hB : A = star B * B)
    (X : QuasiLocal d ℓ) :
    (limitFunctional hd hω A (star X * X)).im = 0 ∧
      0 ≤ (limitFunctional hd hω A (star X * X)).re := by
  have hlim := tendsto_sandwich_limitFunctional hd hω A X
  have him_lim : Tendsto (fun n => (ω.functional (star X * boxAverage n A * X)).im) atTop
      (𝓝 (limitFunctional hd hω A (star X * X)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hlim
  have hre_lim : Tendsto (fun n => (ω.functional (star X * boxAverage n A * X)).re) atTop
      (𝓝 (limitFunctional hd hω A (star X * X)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hlim
  constructor
  · have hzero : (fun n => (ω.functional (star X * boxAverage n A * X)).im) = fun _ => 0 := by
      funext n; exact (boxAverage_sandwich_pos ω hB n X).1
    rw [hzero] at him_lim
    exact tendsto_nhds_unique him_lim tendsto_const_nhds
  · have hneg : -(limitFunctional hd hω A (star X * X)).re ≤ 0 :=
      le_of_tendsto' hre_lim.neg fun n => by linarith [(boxAverage_sandwich_pos ω hB n X).2]
    linarith

/-! ### Step 6–8: Extremality and convergence -/

private def scaledPosState (f : QuasiLocal d ℓ →L[ℂ] ℂ) {s : ℝ} (hs : 0 < s)
    (h1 : f 1 = (s : ℂ))
    (hpos : ∀ Y, (f (star Y * Y)).im = 0 ∧ 0 ≤ (f (star Y * Y)).re) : State d ℓ where
  functional := ((s⁻¹ : ℝ) : ℂ) • f
  normalized := by
    rw [clm_smul_apply, h1, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hs), Complex.ofReal_one]
  positive := fun Y => by
    rw [clm_smul_apply]
    have hp := hpos Y
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero]
    exact ⟨by rw [hp.1, mul_zero], mul_nonneg (inv_nonneg.mpr (le_of_lt hs)) hp.2⟩

private lemma scaledPosState_apply (f : QuasiLocal d ℓ →L[ℂ] ℂ) {s : ℝ} (hs : 0 < s)
    (h1 : f 1 = (s : ℂ))
    (hpos : ∀ Y, (f (star Y * Y)).im = 0 ∧ 0 ≤ (f (star Y * Y)).re) (X : QuasiLocal d ℓ) :
    (scaledPosState f hs h1 hpos).functional X = ((s⁻¹ : ℝ) : ℂ) * f X :=
  clm_smul_apply _ f X

private lemma scaled_cancel {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one, one_mul]

private lemma convex_split (f g : QuasiLocal d ℓ →L[ℂ] ℂ) {s : ℝ} (hs : 0 < s) (hs1 : 0 < 1 - s)
    (h1 : g 1 = (s : ℂ)) (hpos : ∀ Y, (g (star Y * Y)).im = 0 ∧ 0 ≤ (g (star Y * Y)).re)
    (h2 : (f - g) 1 = ((1 - s : ℝ) : ℂ))
    (hpos' : ∀ Y, ((f - g) (star Y * Y)).im = 0 ∧ 0 ≤ ((f - g) (star Y * Y)).re) :
    f = (s : ℂ) • (scaledPosState g hs h1 hpos).functional +
      ((1 - s : ℝ) : ℂ) • (scaledPosState (f - g) hs1 h2 hpos').functional := by
  apply ContinuousLinearMap.ext
  intro Y
  rw [clm_add_apply, clm_smul_apply, clm_smul_apply, scaledPosState_apply, scaledPosState_apply,
    scaled_cancel hs.ne', scaled_cancel hs1.ne', clm_sub_apply]
  ring

private lemma scaledPosState_ti (f : QuasiLocal d ℓ →L[ℂ] ℂ) {s : ℝ} (hs : 0 < s)
    (h1 : f 1 = (s : ℂ))
    (hpos : ∀ Y, (f (star Y * Y)).im = 0 ∧ 0 ≤ (f (star Y * Y)).re)
    (hinv : ∀ v Y, f (translation d ℓ v Y) = f Y) :
    TranslationInvariant (scaledPosState f hs h1 hpos) := by
  intro v Y
  change (((s⁻¹ : ℝ) : ℂ) • f) (translation d ℓ v Y) = (((s⁻¹ : ℝ) : ℂ) • f) Y
  rw [clm_smul_apply, clm_smul_apply, hinv v Y]

private lemma ergodic_le_state_eq_smul {ω : State d ℓ} (hω : IsErgodic ω)
    (lam : QuasiLocal d ℓ →L[ℂ] ℂ)
    (hinv : ∀ v X, lam (translation d ℓ v X) = lam X)
    (hpos1 : ∀ Y, (lam (star Y * Y)).im = 0 ∧ 0 ≤ (lam (star Y * Y)).re)
    (hpos2 : ∀ Y, (ω.functional (star Y * Y) - lam (star Y * Y)).im = 0 ∧
      0 ≤ (ω.functional (star Y * Y) - lam (star Y * Y)).re)
    (X : QuasiLocal d ℓ) :
    lam X = lam 1 * ω.functional X := by
  have h1pos : (lam 1).im = 0 ∧ 0 ≤ (lam 1).re := by
    have h := hpos1 1
    rwa [star_one, one_mul] at h
  have h1sub : (1 - lam 1).im = 0 ∧ 0 ≤ (1 - lam 1).re := by
    have h := hpos2 1
    rwa [star_one, one_mul, ω.normalized] at h
  set s : ℝ := (lam 1).re
  have hs_ge : 0 ≤ s := h1pos.2
  have hs_le : s ≤ 1 := by
    have hre : (1 - lam 1).re = 1 - s := by simp only [Complex.sub_re, Complex.one_re, s]
    linarith [h1sub.2]
  have hlam1 : lam 1 = (s : ℂ) :=
    Complex.ext (Complex.ofReal_re s).symm (h1pos.1.trans (Complex.ofReal_im s).symm)
  clear_value s
  by_cases hs0 : s = 0
  · have h10 : lam 1 = 0 := by rw [hlam1, hs0, Complex.ofReal_zero]
    have h0 := pos_eq_zero_of_one_eq_zero lam (clm_add lam) (clm_smul lam) hpos1 h10 X
    rw [h0, hlam1, hs0, Complex.ofReal_zero, zero_mul]
  · by_cases hs1 : s = 1
    · let μ : QuasiLocal d ℓ →L[ℂ] ℂ := ω.functional - lam
      have hμpos : ∀ Y, (μ (star Y * Y)).im = 0 ∧ 0 ≤ (μ (star Y * Y)).re := hpos2
      have h10 : μ 1 = 0 := by
        rw [clm_sub_apply, ω.normalized, hlam1, hs1, Complex.ofReal_one, sub_self]
      have h0 := pos_eq_zero_of_one_eq_zero μ (clm_add μ) (clm_smul μ) hμpos h10 X
      rw [clm_sub_apply] at h0
      rw [hlam1, hs1, Complex.ofReal_one, one_mul]
      exact (sub_eq_zero.mp h0).symm
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_ge (Ne.symm hs0)
      have hs_lt : s < 1 := lt_of_le_of_ne hs_le hs1
      let μ : QuasiLocal d ℓ →L[ℂ] ℂ := ω.functional - lam
      have hμpos : ∀ Y, (μ (star Y * Y)).im = 0 ∧ 0 ≤ (μ (star Y * Y)).re := hpos2
      have hμ1 : μ 1 = ((1 - s : ℝ) : ℂ) := by
        rw [clm_sub_apply, ω.normalized, hlam1, Complex.ofReal_sub, Complex.ofReal_one]
      have hμinv : ∀ v Y, μ (translation d ℓ v Y) = μ Y := by
        intro v Y
        rw [clm_sub_apply, clm_sub_apply, hω.1 v Y, hinv v Y]
      let ω₁ := scaledPosState lam hs_pos hlam1 hpos1
      let ω₂ := scaledPosState μ (by linarith) hμ1 hμpos
      have hti1 := scaledPosState_ti lam hs_pos hlam1 hpos1 hinv
      have hti2 := scaledPosState_ti μ (by linarith) hμ1 hμpos hμinv
      have hconv : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional :=
        convex_split ω.functional lam hs_pos (by linarith) hlam1 hpos1 hμ1 hμpos
      have heq1 : ω₁.functional = ω.functional :=
        (hω.2 ω₁ ω₂ hti1 hti2 s hs_pos hs_lt hconv).1
      have hX : ((s⁻¹ : ℝ) : ℂ) * lam X = ω.functional X := by
        rw [← heq1]
        exact (scaledPosState_apply lam hs_pos hlam1 hpos1 X).symm
      rw [hlam1, ← hX]
      exact (scaled_cancel hs0 (lam X)).symm

private lemma limitFunctional_eq_smul_state (hd : 1 ≤ d) {ω : State d ℓ} (hω : IsErgodic ω)
    {A B C : QuasiLocal d ℓ} (hB : A = star B * B) (hC : 1 - A = star C * C)
    (X : QuasiLocal d ℓ) :
    limitFunctional hd hω.1 A X = ω.functional A * ω.functional X := by
  have hpos2 : ∀ Y, (ω.functional (star Y * Y) - limitFunctional hd hω.1 A (star Y * Y)).im = 0 ∧
      0 ≤ (ω.functional (star Y * Y) - limitFunctional hd hω.1 A (star Y * Y)).re := by
    intro Y
    rw [← limitFunctional_one_sub hd hω.1 A (star Y * Y)]
    exact limitFunctional_positive hd hω.1 hC Y
  have h := ergodic_le_state_eq_smul hω (limitFunctional hd hω.1 A)
    (limitFunctional_translation hd hω.1 A)
    (limitFunctional_positive hd hω.1 hB)
    hpos2 X
  rwa [limitFunctional_one hd hω.1 A] at h

private lemma ergodic_average_unitInterval (hd : 1 ≤ d) {ω : State d ℓ} (hω : IsErgodic ω)
    {A B C : QuasiLocal d ℓ} (hB : A = star B * B) (hC : 1 - A = star C * C) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (ω.functional A ^ 2)) := by
  have hAstar : star A = A := by rw [hB, star_mul, star_star]
  have hlim_k (k : ℕ) :
      Tendsto (fun n => ω.functional (boxAverage k A * boxAverage n A)) atTop
        (𝓝 (ω.functional A ^ 2)) := by
    have h := tendsto_limitFunctional hd hω.1 A (boxAverage k A)
    rw [limitFunctional_eq_smul_state hd hω hB hC (boxAverage k A),
      state_boxAverage_eq hω.1 k A, ← sq] at h
    exact h
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 2 * ‖A‖ + 1
  have hM : 0 < M := by linarith [norm_nonneg A]
  obtain ⟨N₀, hN₀⟩ := stateSemi_boxAverage_cauchy hd hω.1 A (ε / (2 * M)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim_k N₀) (ε / 2) (by linarith)
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  rw [dist_eq_norm]
  have hsplit : ω.functional (boxAverage n A * boxAverage n A) - ω.functional A ^ 2 =
      ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A) +
        (ω.functional (boxAverage N₀ A * boxAverage n A) - ω.functional A ^ 2) := by
    rw [sub_mul, clm_sub]
    ring
  rw [hsplit]
  have h1 : ‖ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A)‖ < ε / 2 := by
    have hstar_diff : star (boxAverage n A - boxAverage N₀ A) =
        boxAverage n A - boxAverage N₀ A := by
      rw [star_sub, star_boxAverage, star_boxAverage, hAstar]
    have hcs : ‖ω.functional ((boxAverage n A - boxAverage N₀ A) * boxAverage n A)‖ ≤
        stateSemi ω (boxAverage n A - boxAverage N₀ A) * stateSemi ω (boxAverage n A) := by
      conv_lhs => rw [← hstar_diff]
      exact state_cauchy_schwarz ω (boxAverage n A - boxAverage N₀ A) (boxAverage n A)
    have hsemi1 : stateSemi ω (boxAverage n A - boxAverage N₀ A) < ε / (2 * M) :=
      hN₀ n N₀ hn0 le_rfl
    have hsemi2 : stateSemi ω (boxAverage n A) < M := by
      have hle1 := stateSemi_le_two_mul_norm ω (boxAverage n A)
      have hle2 := norm_boxAverage_le n A
      linarith
    have hmul : stateSemi ω (boxAverage n A - boxAverage N₀ A) * stateSemi ω (boxAverage n A) <
        (ε / (2 * M)) * M := by
      have hnn1 := stateSemi_nonneg ω (boxAverage n A - boxAverage N₀ A)
      have hnn2 := stateSemi_nonneg ω (boxAverage n A)
      nlinarith [div_pos hε (by positivity : (0 : ℝ) < 2 * M)]
    have hcancel : (ε / (2 * M)) * M = ε / 2 := by
      have hMne : M ≠ 0 := ne_of_gt hM
      field_simp
    linarith
  have h2 : ‖ω.functional (boxAverage N₀ A * boxAverage n A) - ω.functional A ^ 2‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN₁ n hn1
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma exists_unitInterval_decomp {A : QuasiLocal d ℓ} (hA : star A = A) :
    ∃ (a b : ℝ) (A' B C : QuasiLocal d ℓ),
      A = (a : ℂ) • A' + (b : ℂ) • (1 : QuasiLocal d ℓ) ∧
      A' = star B * B ∧ 1 - A' = star C * C := by
  haveI : CompleteSpace (QuasiLocal d ℓ) := (quasiLocalClosed d ℓ).completeSpace_coe
  let a : ℝ := 4 * (‖A‖ + 1)
  have ha : 0 < a := by positivity
  let b : ℝ := -(a / 2)
  let U : QuasiLocal d ℓ := ((2 * a⁻¹ : ℝ) : ℂ) • A
  have hUs : star U = U := by
    dsimp only [U]
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hA]
  have hUn : ‖U‖ ≤ 1 / 2 := by
    dsimp only [U]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : 2 * ‖A‖ ≤ (1 / 2 : ℝ) * a := by
      dsimp only [a]; linarith [norm_nonneg A]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt ha))
    have hlhs : a⁻¹ * (2 * ‖A‖) = 2 * a⁻¹ * ‖A‖ := by ring
    have hrhs : a⁻¹ * ((1 / 2 : ℝ) * a) = 1 / 2 := by
      calc a⁻¹ * ((1 / 2 : ℝ) * a) = (1 / 2 : ℝ) * (a⁻¹ * a) := by ring
        _ = 1 / 2 := by rw [inv_mul_cancel₀ (ne_of_gt ha), mul_one]
    linarith
  have hneg_star : star (-U) = -U := by rw [star_neg, hUs]
  have hneg_norm : ‖-U‖ ≤ 1 / 2 := by rw [norm_neg]; exact hUn
  let A' : QuasiLocal d ℓ := ((1 / 2 : ℝ) : ℂ) • ((1 : QuasiLocal d ℓ) + U)
  obtain ⟨B, hB⟩ := exists_sqrt_one_add (E := QuasiLocal d ℓ) norm_star_eq hUs hUn
  obtain ⟨C, hC'⟩ := exists_sqrt_one_add (E := QuasiLocal d ℓ) norm_star_eq hneg_star hneg_norm
  have hC : 1 - A' = star C * C := by
    dsimp only [A']
    rw [one_sub_half_one_add, hC']
  exact ⟨a, b, A', B, C, recover_from_half_one_add (ne_of_gt ha) A, hB, hC⟩

private lemma boxAverage_linear_combo (n : ℕ) (a b : ℂ) (A' : QuasiLocal d ℓ) :
    boxAverage n (a • A' + b • (1 : QuasiLocal d ℓ)) = a • boxAverage n A' + b • 1 := by
  rw [boxAverage_add, boxAverage_smul, boxAverage_smul, boxAverage_one]

private lemma state_sq_linear_combo (ω : State d ℓ) (a b : ℂ) (X : QuasiLocal d ℓ) :
    ω.functional ((a • X + b • (1 : QuasiLocal d ℓ)) * (a • X + b • (1 : QuasiLocal d ℓ))) =
      (a * a) * ω.functional (X * X) + (2 * a * b) * ω.functional X + (b * b) := by
  rw [sq_linear_combo, clm_add, clm_add, clm_smul, clm_smul, clm_smul, ω.normalized, mul_one]

private theorem ergodic_average_pos (hd : 1 ≤ d) {ω : State d ℓ} (hω : IsErgodic ω)
    {A : QuasiLocal d ℓ} (hA : star A = A) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (ω.functional A ^ 2)) := by
  obtain ⟨a, b, A', B, C, hAeq, hB, hC⟩ := exists_unitInterval_decomp hA
  have hbox (n : ℕ) : boxAverage n A = (a : ℂ) • boxAverage n A' + (b : ℂ) • 1 := by
    rw [hAeq, boxAverage_linear_combo]
  have hsq (n : ℕ) : ω.functional (boxAverage n A * boxAverage n A) =
      ((a : ℂ) * (a : ℂ)) * ω.functional (boxAverage n A' * boxAverage n A') +
        (2 * (a : ℂ) * (b : ℂ)) * ω.functional A' + ((b : ℂ) * (b : ℂ)) := by
    rw [hbox n, state_sq_linear_combo, state_boxAverage_eq hω.1 n A']
  have hlim' := ergodic_average_unitInterval hd hω hB hC
  have hlim : Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (((a : ℂ) * (a : ℂ)) * ω.functional A' ^ 2 +
        (2 * (a : ℂ) * (b : ℂ)) * ω.functional A' + ((b : ℂ) * (b : ℂ)))) := by
    simp_rw [hsq]
    exact ((hlim'.const_mul ((a : ℂ) * (a : ℂ))).add tendsto_const_nhds).add tendsto_const_nhds
  have hωA : ω.functional A = (a : ℂ) * ω.functional A' + (b : ℂ) := by
    conv_lhs => rw [hAeq]
    rw [clm_add, clm_smul, clm_smul, ω.normalized, mul_one]
  have htarget : ((a : ℂ) * (a : ℂ)) * ω.functional A' ^ 2 +
      (2 * (a : ℂ) * (b : ℂ)) * ω.functional A' + ((b : ℂ) * (b : ℂ)) = ω.functional A ^ 2 := by
    rw [hωA]; ring
  rwa [htarget] at hlim

/-- **Averages over large cubes have no fluctuations in an ergodic state.** -/
theorem ergodic_average (hd : 1 ≤ d) {ω : State d ℓ} (hω : IsErgodic ω) {A : QuasiLocal d ℓ}
    (hA : star A = A) :
    Tendsto (fun n => ω.functional (boxAverage n A * boxAverage n A)) atTop
      (𝓝 (ω.functional A ^ 2)) :=
  ergodic_average_pos hd hω hA

end HeisenbergDyson
