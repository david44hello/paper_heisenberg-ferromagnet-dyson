-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
public import Mathlib

@[expose] public section

/-!
# Coset charts of a finite-range coupling

Among the bonds of a coupling there are `d` linearly independent vectors. They span a sublattice of
finite index, and each of its cosets is a copy of `ℤ^d` whose nearest-neighbor steps are bonds of the
coupling. Distances in a copy and in the lattice are comparable.
-/

noncomputable section
open HeisenbergFerromagnet
open scoped BigOperators Matrix

namespace HeisenbergDyson.Range

variable {d : ℕ}

/-- The cosets as copies of `ℤ^d`: `chart γ w` is the site with the coordinates `w` in the coset
`γ`. -/
structure Charts (C : FiniteRangeCoupling d) where
  /-- the number of cosets -/
  cosets : ℕ
  chart : Fin cosets → (Fin d → ℤ) → (Fin d → ℤ)
  bijective : Function.Bijective fun p : Fin cosets × (Fin d → ℤ) => chart p.1 p.2
  step : ∀ (γ : Fin cosets) (w : Fin d → ℤ) (j : Fin d),
    chart γ (w + Pi.single j 1) - chart γ w ∈ C.support
  /-- the constant of the comparison of distances -/
  scale : ℕ
  one_le_scale : 1 ≤ scale
  chart_le : ∀ γ w w', ‖chart γ w - chart γ w'‖ ≤ scale * ‖w - w'‖
  le_chart : ∀ γ w w', ‖w - w'‖ ≤ scale * ‖chart γ w - chart γ w'‖
  /-- comparison between different cosets -/
  cross : ∀ γ γ' w w', ‖w - w'‖ ≤ scale * (1 + ‖chart γ w - chart γ' w'‖)

private theorem lattice_hom_bound
    (T : (Fin d → ℤ) →+ (Fin d → ℤ)) (w : Fin d → ℤ) :
    ‖T w‖ ≤ (∑ j : Fin d, ‖T (Pi.single j 1)‖) * ‖w‖ := by
  classical
  have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : ℤ) := by
    ext i
    simp [Pi.single_apply, smul_eq_mul]
  have hT : T w = ∑ j : Fin d, w j • T (Pi.single j 1) := by
    calc
      T w = T (∑ j : Fin d, w j • Pi.single j (1 : ℤ)) := congrArg T hw
      _ = ∑ j : Fin d, w j • T (Pi.single j 1) := by
        simp only [map_sum, map_zsmul]
  calc
    ‖T w‖ = ‖∑ j : Fin d, w j • T (Pi.single j 1)‖ := congrArg norm hT
    _ ≤ ∑ j : Fin d, ‖w j • T (Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ‖w j‖ * ‖T (Pi.single j 1)‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply (pi_norm_le_iff_of_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      intro i
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using
        (mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (T (Pi.single j 1)) i) (norm_nonneg (w j)))
    _ ≤ ∑ j : Fin d, ‖w‖ * ‖T (Pi.single j 1)‖ := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖T (Pi.single j 1)‖) * ‖w‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

private theorem norm_le_lattice_nsmul (m : ℕ) (hm : 0 < m)
    (w : Fin d → ℤ) :
    ‖w‖ ≤ ‖m • w‖ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 1 ≤ m by omega)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (m • w))).2
  intro j
  calc
    ‖w j‖ ≤ (m : ℝ) * ‖w j‖ := by
      nlinarith [norm_nonneg (w j)]
    _ = ‖(m • w) j‖ := by
      simp [nsmul_eq_mul, norm_mul]
    _ ≤ ‖m • w‖ := norm_le_pi_norm _ _

private theorem injective_of_lattice_bound
    (B : (Fin d → ℤ) →+ (Fin d → ℤ)) (K : ℝ)
    (hB : ∀ w, ‖w‖ ≤ K * ‖B w‖) :
    Function.Injective B := by
  intro w w' h
  have hnorm : ‖w - w'‖ ≤ 0 := by
    simpa only [map_sub, h, sub_self, norm_zero, mul_zero] using hB (w - w')
  exact sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

private theorem lattice_quotient_eq_zero
    (H : AddSubgroup (Fin d → ℤ)) (w : Fin d → ℤ) :
    (QuotientAddGroup.mk' H) w = 0 ↔ w ∈ H := by
  change w ∈ (QuotientAddGroup.mk' H).ker ↔ w ∈ H
  rw [QuotientAddGroup.ker_mk']

/-- A right factor of multiplication gives a finite quotient, using coordinatewise remainders. -/
private theorem finite_quotient_of_lattice_factor
    (B D : (Fin d → ℤ) →+ (Fin d → ℤ)) (m : ℕ) (hm : 0 < m)
    (hBD : ∀ w, B (D w) = m • w) :
    Finite ((Fin d → ℤ) ⧸ B.range) := by
  classical
  let Q := (Fin d → ℤ) ⧸ B.range
  let q : (Fin d → ℤ) →+ Q := QuotientAddGroup.mk' B.range
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hqB (w : Fin d → ℤ) : q (B w) = 0 :=
    (lattice_quotient_eq_zero B.range (B w)).mpr ⟨w, rfl⟩
  let f : (Fin d → Fin m) → Q :=
    fun r => q (fun j => ((r j : ℕ) : ℤ))
  have hf : Function.Surjective f := by
    intro x
    let v : Fin d → ℤ := Quotient.out x
    let r : Fin d → Fin m := fun j =>
      ⟨(v j % (m : ℤ)).toNat, by
        have h₀ := Int.emod_nonneg (v j) (ne_of_gt hmz)
        have h₁ := Int.emod_lt_of_pos (v j) hmz
        omega⟩
    let t : Fin d → ℤ := fun j => v j / (m : ℤ)
    have hr (j : Fin d) :
        ((r j : ℕ) : ℤ) = v j % (m : ℤ) := by
      have h₀ := Int.emod_nonneg (v j) (ne_of_gt hmz)
      dsimp only [r]
      omega
    have hvec :
        (fun j => ((r j : ℕ) : ℤ)) = v - B (D t) := by
      rw [hBD]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
      rw [hr]
      change v j % (m : ℤ) = v j - (m : ℤ) * (v j / (m : ℤ))
      nlinarith [Int.emod_add_ediv_mul (v j) (m : ℤ)]
    refine ⟨r, ?_⟩
    change q (fun j => ((r j : ℕ) : ℤ)) = x
    rw [hvec, map_sub, hqB, sub_zero]
    exact Quotient.out_eq x
  exact Finite.of_surjective f hf

private theorem affine_bijective
    (B : (Fin d → ℤ) →+ (Fin d → ℤ)) (hB : Function.Injective B)
    {ι : Type*} (e : ι ≃ ((Fin d → ℤ) ⧸ B.range)) :
    Function.Bijective
      (fun p : ι × (Fin d → ℤ) => Quotient.out (e p.1) + B p.2) := by
  classical
  let q := QuotientAddGroup.mk' B.range
  let ρ : ι → (Fin d → ℤ) := fun γ => Quotient.out (e γ)
  have hρ (γ : ι) : q (ρ γ) = e γ := Quotient.out_eq _
  have hqB (w : Fin d → ℤ) : q (B w) = 0 :=
    (lattice_quotient_eq_zero B.range (B w)).mpr ⟨w, rfl⟩
  change Function.Bijective (fun p : ι × (Fin d → ℤ) => ρ p.1 + B p.2)
  constructor
  · rintro ⟨γ, w⟩ ⟨γ', w'⟩ heq
    change ρ γ + B w = ρ γ' + B w' at heq
    have hγ : γ = γ' := by
      apply e.injective
      have hx := congrArg q heq
      simpa only [map_add, hρ, hqB, add_zero] using hx
    subst γ'
    have hw : w = w' := hB (add_left_cancel heq)
    exact Prod.ext rfl hw
  · intro x
    let γ : ι := e.symm (q x)
    have hmem : x - ρ γ ∈ B.range := by
      apply (lattice_quotient_eq_zero B.range (x - ρ γ)).mp
      change q (x - ρ γ) = 0
      rw [map_sub, hρ]
      simp [γ]
    rcases hmem with ⟨w, hw⟩
    refine ⟨(γ, w), ?_⟩
    change ρ γ + B w = x
    rw [hw]
    abel

private theorem affine_cross_le
    (B : (Fin d → ℤ) →+ (Fin d → ℤ))
    {ι : Type*} (ρ : ι → (Fin d → ℤ))
    (K R : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ w, ‖w‖ ≤ K * ‖B w‖)
    (hrep : ∀ γ γ', ‖ρ γ - ρ γ'‖ ≤ 2 * R)
    (n : ℕ) (hnK : K ≤ (n : ℝ)) (hnR : 2 * K * R ≤ (n : ℝ))
    (γ γ' : ι) (w w' : Fin d → ℤ) :
    ‖w - w'‖ ≤ (n : ℝ) * (1 + ‖(ρ γ + B w) - (ρ γ' + B w')‖) := by
  have heq :
      B (w - w') =
        ((ρ γ + B w) - (ρ γ' + B w')) - (ρ γ - ρ γ') := by
    rw [map_sub]
    abel
  calc
    ‖w - w'‖ ≤ K * ‖B (w - w')‖ := hlower _
    _ = K * ‖((ρ γ + B w) - (ρ γ' + B w')) - (ρ γ - ρ γ')‖ := by
      rw [heq]
    _ ≤ K * (‖(ρ γ + B w) - (ρ γ' + B w')‖ + ‖ρ γ - ρ γ'‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hK
    _ ≤ K * (‖(ρ γ + B w) - (ρ γ' + B w')‖ + 2 * R) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (hrep γ γ')) hK
    _ ≤ (n : ℝ) * (1 + ‖(ρ γ + B w) - (ρ γ' + B w')‖) := by
      have hmul := mul_le_mul_of_nonneg_right hnK
        (norm_nonneg ((ρ γ + B w) - (ρ γ' + B w')))
      nlinarith

private theorem charts_of_lattice_factor
    (C : FiniteRangeCoupling d)
    (B D : (Fin d → ℤ) →+ (Fin d → ℤ)) (m : ℕ) (hm : 0 < m)
    (hstep : ∀ j : Fin d, B (Pi.single j 1) ∈ C.support)
    (hDB : ∀ w, D (B w) = m • w)
    (hBD : ∀ w, B (D w) = m • w) :
    Nonempty (Charts C) := by
  classical
  let K₁ : ℝ := ∑ j : Fin d, ‖B (Pi.single j 1)‖
  let K₂ : ℝ := ∑ j : Fin d, ‖D (Pi.single j 1)‖
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hupper (w : Fin d → ℤ) : ‖B w‖ ≤ K₁ * ‖w‖ :=
    lattice_hom_bound B w
  have hlower (w : Fin d → ℤ) : ‖w‖ ≤ K₂ * ‖B w‖ := by
    calc
      ‖w‖ ≤ ‖m • w‖ := norm_le_lattice_nsmul m hm w
      _ = ‖D (B w)‖ := congrArg norm (hDB w).symm
      _ ≤ K₂ * ‖B w‖ := lattice_hom_bound D (B w)
  let Q := (Fin d → ℤ) ⧸ B.range
  letI : Finite Q := finite_quotient_of_lattice_factor B D m hm hBD
  letI : Fintype Q := Fintype.ofFinite Q
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let ρ : Fin (Fintype.card Q) → (Fin d → ℤ) :=
    fun γ => Quotient.out (e γ)
  let R : ℝ := ∑ γ : Fin (Fintype.card Q), ‖ρ γ‖
  have hR (γ : Fin (Fintype.card Q)) : ‖ρ γ‖ ≤ R :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ γ)
  have hrep (γ γ' : Fin (Fintype.card Q)) :
      ‖ρ γ - ρ γ'‖ ≤ 2 * R := by
    calc
      ‖ρ γ - ρ γ'‖ ≤ ‖ρ γ‖ + ‖ρ γ'‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hR γ, hR γ']
  obtain ⟨n, hn⟩ :=
    exists_nat_ge (max (1 : ℝ) (max K₁ (max K₂ (2 * K₂ * R))))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hnB : K₁ ≤ (n : ℝ) :=
    (le_max_of_le_right (le_max_left _ _)).trans hn
  have hnD : K₂ ≤ (n : ℝ) :=
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hn
  have hnR : 2 * K₂ * R ≤ (n : ℝ) :=
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hn
  have hsame (γ : Fin (Fintype.card Q)) (w w' : Fin d → ℤ) :
      (ρ γ + B w) - (ρ γ + B w') = B (w - w') := by
    rw [map_sub]
    abel
  refine ⟨{
    cosets := Fintype.card Q
    chart := fun γ w => ρ γ + B w
    bijective := affine_bijective B (injective_of_lattice_bound B K₂ hlower) e
    step := ?_
    scale := n
    one_le_scale := by exact_mod_cast hn1
    chart_le := ?_
    le_chart := ?_
    cross := ?_
  }⟩
  · intro γ w j
    change (ρ γ + B (w + Pi.single j 1)) - (ρ γ + B w) ∈ C.support
    have heq :
        (ρ γ + B (w + Pi.single j 1)) - (ρ γ + B w) =
          B (Pi.single j 1) := by
      rw [map_add]
      abel
    rw [heq]
    exact hstep j
  · intro γ w w'
    change ‖(ρ γ + B w) - (ρ γ + B w')‖ ≤ (n : ℝ) * ‖w - w'‖
    rw [hsame]
    exact (hupper _).trans
      (mul_le_mul_of_nonneg_right hnB (norm_nonneg _))
  · intro γ w w'
    change ‖w - w'‖ ≤ (n : ℝ) * ‖(ρ γ + B w) - (ρ γ + B w')‖
    rw [hsame]
    exact (hlower _).trans
      (mul_le_mul_of_nonneg_right hnD (norm_nonneg _))
  · intro γ γ' w w'
    exact affine_cross_le B ρ K₂ R hK₂ hlower hrep n hnD hnR γ γ' w w'

private def lattice_matrix_hom
    (M : Matrix (Fin d) (Fin d) ℤ) :
    (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun := M.mulVec
  map_zero' := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  map_add' := by
    intro x y
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

private def lattice_rat_hom :
    (Fin d → ℤ) →+ (Fin d → ℚ) where
  toFun := fun w i => (w i : ℚ)
  map_zero' := by
    ext i
    simp
  map_add' := by
    intro x y
    ext i
    simp

private theorem rational_bonds_span (C : FiniteRangeCoupling d) :
    Submodule.span ℚ
      (lattice_rat_hom '' (C.support : Set (Fin d → ℤ))) = ⊤ := by
  classical
  let V := Submodule.span ℚ
    (lattice_rat_hom '' (C.support : Set (Fin d → ℤ)))
  have hint (w : Fin d → ℤ) : lattice_rat_hom w ∈ V := by
    have hle : AddSubgroup.closure (C.support : Set (Fin d → ℤ)) ≤
        V.toAddSubgroup.comap lattice_rat_hom := by
      have hmem : (C.support : Set (Fin d → ℤ)) ⊆
          V.toAddSubgroup.comap lattice_rat_hom := by
        intro a ha
        change lattice_rat_hom a ∈ V
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      first
      | exact AddSubgroup.closure_le hmem
      | exact AddSubgroup.closure_le.mpr hmem
      | exact AddSubgroup.closure_minimal hmem
      | exact sInf_le hmem
    exact hle (by rw [C.hJ_gen]; trivial)
  change V = ⊤
  apply top_unique
  intro v _
  have hv : v = ∑ j : Fin d, v j • lattice_rat_hom (Pi.single j (1 : ℤ)) := by
    ext i
    simp [lattice_rat_hom, Pi.single_apply, smul_eq_mul]
  rw [hv]
  exact V.sum_mem fun j _ => V.smul_mem (v j) (hint _)

/-- Select independent bond columns using rational spanning. -/
private theorem exists_bond_matrix (C : FiniteRangeCoupling d) :
    ∃ M : Matrix (Fin d) (Fin d) ℤ,
      M.det ≠ 0 ∧ ∀ j : Fin d, (fun i => M i j) ∈ C.support := by
  classical
  let S : Set (Fin d → ℚ) :=
    lattice_rat_hom '' (C.support : Set (Fin d → ℤ))
  have hspan : Submodule.span ℚ S = ⊤ := rational_bonds_span C
  have hdim : Module.finrank ℚ (Submodule.span ℚ S) = d := by
    rw [hspan]
    simp
  have hselect := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [hdim] at hselect
  obtain ⟨v, hv, hvspan, hli⟩ := hselect
  change ∀ j : Fin d, ∃ a : Fin d → ℤ,
    a ∈ C.support ∧ lattice_rat_hom a = v j at hv
  choose a ha heq using hv
  let M : Matrix (Fin d) (Fin d) ℤ := fun i j => a j i
  have hmat : (Pi.basisFun ℚ (Fin d)).toMatrix v =
      M.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    change v j i = (a j i : ℚ)
    exact congrFun (heq j).symm i
  have hunit : IsUnit ((Pi.basisFun ℚ (Fin d)).det v) := by
    apply (Module.Basis.is_basis_iff_det _).mp
    exact ⟨hli, hvspan.trans hspan⟩
  have hq : (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [Module.Basis.det_apply, hmat] at hunit
    exact hunit.ne_zero
  refine ⟨M, ?_, ?_⟩
  · intro hzero
    apply hq
    calc
      (M.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) M.det :=
        ((Int.castRingHom ℚ).map_det M).symm
      _ = 0 := by rw [hzero, map_zero]
  · intro j
    exact ha j

/-- The remaining algebraic input: independent bond columns and a positively scaled
integer inverse. The two factorization identities can be obtained from an adjugate. -/
private theorem exists_lattice_factor (C : FiniteRangeCoupling d) :
    ∃ (B D : (Fin d → ℤ) →+ (Fin d → ℤ)) (m : ℕ),
      0 < m ∧
      (∀ j : Fin d, B (Pi.single j 1) ∈ C.support) ∧
      (∀ w, D (B w) = m • w) ∧
      (∀ w, B (D w) = m • w) := by
  classical
  obtain ⟨M, hdet, hcols⟩ := exists_bond_matrix C
  let m : ℕ := (M.det * M.det).toNat
  have hpos : 0 < M.det * M.det := mul_self_pos.mpr hdet
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hmcast : (m : ℤ) = M.det * M.det := by
    dsimp [m]
    omega
  let N : Matrix (Fin d) (Fin d) ℤ := M.det • M.adjugate
  have hNM : N * M = (m : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    dsimp [N]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← hmcast]
  have hMN : M * N = (m : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    dsimp [N]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hmcast]
  refine ⟨lattice_matrix_hom M, lattice_matrix_hom N, m, hm, ?_, ?_, ?_⟩
  · intro j
    have hcol : M *ᵥ Pi.single j (1 : ℤ) = fun i => M i j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change M *ᵥ Pi.single j (1 : ℤ) ∈ C.support
    rw [hcol]
    exact hcols j
  · intro w
    change N *ᵥ (M *ᵥ w) = m • w
    rw [Matrix.mulVec_mulVec, hNM, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [smul_eq_mul, nsmul_eq_mul]
  · intro w
    change M *ᵥ (N *ᵥ w) = m • w
    rw [Matrix.mulVec_mulVec, hMN, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [smul_eq_mul, nsmul_eq_mul]

/-- **Every coupling has coset charts.** -/
theorem charts_exist (C : FiniteRangeCoupling d) : Nonempty (Charts C) := by
  obtain ⟨B, D, m, hm, hstep, hDB, hBD⟩ := exists_lattice_factor C
  exact charts_of_lattice_factor C B D m hm hstep hDB hBD

end HeisenbergDyson.Range
