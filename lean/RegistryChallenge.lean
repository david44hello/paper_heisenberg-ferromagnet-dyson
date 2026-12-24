-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Dyson's free-energy correction for quantum Heisenberg ferromagnets: the compared theorems

This file imports Mathlib only. It repeats the definitions that the theorems use, and then states the
theorems of the paper with open proofs. The library proves all of them.

The definitions of the namespace `OAI.Heisenberg` (the algebra of quasi-local observables and its states) are
those of OpenAI's library openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, under the Apache License 2.0.
Numbers in parentheses are the equations of the paper.
-/

@[expose] public section
noncomputable section

/-! ## The coupling, the ideal magnon gas and the limit functions -/

namespace HeisenbergFerromagnet
section
open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-- A symmetric nonnegative finite-range ferromagnetic coupling `J : ℤ^d → [0, ∞)` with `J 0 = 0` on `ℤ^d`
(`d ≥ 3`) with spin `S = S_twice / 2 ∈ {1/2, 1, 3/2, ...}` whose support generates `ℤ^d`
(eq. (1.1)). -/
structure FiniteRangeCoupling (d : ℕ) where
  hd : 3 ≤ d
  S_twice : ℕ
  hS_pos : 0 < S_twice
  support : Finset (Fin d → ℤ)
  J : (Fin d → ℤ) → ℝ
  hJ_nonneg : ∀ v, 0 ≤ J v
  hJ_zero : J 0 = 0
  hJ_symm : ∀ v, J (-v) = J v
  hJ_support : ∀ v, v ∈ support ↔ 0 < J v
  hJ_gen : AddSubgroup.closure (support : Set (Fin d → ℤ)) = ⊤

namespace FiniteRangeCoupling

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- Spin quantum number `S = ℓ / 2 ∈ {1/2, 1, 3/2, ...}` (real division). -/
noncomputable def spin : ℝ := (C.S_twice : ℝ) / 2

/-- Total site coupling weight `w_site = ∑_{v ∈ A} J(v)`. -/
noncomputable def wSite : ℝ := ∑ v ∈ C.support, C.J v

/-- Thermodynamic ground-state energy per site `e_0(S, J) = -(1/2) S^2 w_site` (eq. (1.3)). -/
noncomputable def e₀ : ℝ := -(1 / 2 : ℝ) * C.spin ^ 2 * C.wSite

/-- Real embedding of a lattice vector `v : Fin d → ℤ`. -/
def vecReal (v : Fin d → ℤ) : Fin d → ℝ := fun j => (v j : ℝ)

/-- One-magnon lattice dispersion `ε_{S,J}(k) = S ∑_{v ∈ A} J(v) (1 - cos(k · v))` (eq. (1.6)). -/
noncomputable def dispersion (k : Fin d → ℝ) : ℝ :=
  C.spin * ∑ v ∈ C.support, C.J v * (1 - Real.cos (∑ j : Fin d, k j * (v j : ℝ)))

/-- Quadratic spin-stiffness matrix `D_{S,J} = (S/2) ∑_{v ∈ A} J(v) v vᵀ` (eq. (1.7)). -/
noncomputable def stiffnessMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    (C.spin / 2) * ∑ v ∈ C.support, C.J v * (v a : ℝ) * (v b : ℝ)

/-- Quartic lattice dispersion constant `γ_{S,J} = (S/32) ∑_{v ∈ A} J(v) (vᵀ D⁻¹ v)^2`
(eq. (1.7)). -/
noncomputable def quarticConst : ℝ :=
  (C.spin / 32) * ∑ v ∈ C.support,
    C.J v * (dotProduct (vecReal v) (C.stiffnessMatrix⁻¹.mulVec (vecReal v))) ^ 2

/-- Gaussian prefactor `κ_{S,J} = ((4 π)^{d/2} √(det D_{S,J}))⁻¹` (eq. (1.10)). -/
noncomputable def kappa : ℝ :=
  ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt C.stiffnessMatrix.det)⁻¹

end FiniteRangeCoupling

/-- The `d`-dimensional Brillouin zone `[-π, π]^d`. -/
def brillouinZone (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi

/-- The exponent `σ = δ / 8 = 1 / (800 d)` (eq. (1.11)). -/
noncomputable def sigmaExp (d : ℕ) : ℝ := 1 / (800 * (d : ℝ))

/-- Real polylogarithm `Li_s(z) = ∑_{n ≥ 1} z^n / n^s` (convergent for `0 ≤ z < 1`, and at `z = 1`
for `s > 1`, see `polylog_and_zeta`). -/
noncomputable def polylog (s z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ s)

/-- Real Riemann zeta series `ζ(s) = ∑_{n ≥ 1} n^{-s}` (`s > 1`), coinciding with `polylog s 1`. -/
noncomputable def zetaReal (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ s)⁻¹

namespace FiniteRangeCoupling

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- Full ideal-magnon lattice density `n_{S,J}^{sw}(β, h)` (eq. (1.8)). -/
noncomputable def idealMagnonDensity (β h : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ k in brillouinZone d, (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹

/-- Full ideal-magnon free energy density `f_{S,J}^{sw}(β, h)` (eq. (1.9)). -/
noncomputable def idealFreeEnergy (β h : ℝ) : ℝ :=
  C.e₀ - C.spin * h +
    β⁻¹ * (2 * Real.pi) ^ (-(d : ℝ)) *
      ∫ k in brillouinZone d, Real.log (1 - Real.exp (-β * (C.dispersion k + h)))

end FiniteRangeCoupling

/-- Signed standard basis vectors `± e_j` in `ℤ^d`. -/
def signedBasisVec (d : ℕ) (j : Fin d) (s : Bool) : Fin d → ℤ :=
  fun i => if i = j then (if s then 1 else -1) else 0

/-- Support of the `3D` nearest-neighbor coupling `{±e_1, ±e_2, ±e_3}`. -/
def nn3DSupport : Finset (Fin 3 → ℤ) :=
  Finset.univ.biUnion fun j : Fin 3 =>
    {signedBasisVec 3 j true, signedBasisVec 3 j false}

/-- `-(± e_j) = ∓ e_j`. -/
theorem neg_signedBasisVec (d : ℕ) (j : Fin d) (s : Bool) :
    -signedBasisVec d j s = signedBasisVec d j (!s) := by
  funext i
  change -(if i = j then (if s then 1 else -1) else 0 : ℤ) =
    if i = j then (if (!s) then 1 else -1) else 0
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    cases s <;> rfl
  · rw [if_neg h, if_neg h, neg_zero]

theorem mem_nn3DSupport (v : Fin 3 → ℤ) :
    v ∈ nn3DSupport ↔ ∃ (j : Fin 3) (s : Bool), v = signedBasisVec 3 j s := by
  refine Finset.mem_biUnion.trans ⟨?_, ?_⟩
  · rintro ⟨j, -, h⟩
    rcases Finset.mem_insert.1 h with h | h
    · exact ⟨j, true, h⟩
    · exact ⟨j, false, Finset.mem_singleton.1 h⟩
  · rintro ⟨j, s, h⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    cases s
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))
    · exact Finset.mem_insert.2 (Or.inl h)

theorem zero_notMem_nn3DSupport : (0 : Fin 3 → ℤ) ∉ nn3DSupport := by
  intro h0
  obtain ⟨j, s, h⟩ := (mem_nn3DSupport 0).1 h0
  have h1 : (0 : ℤ) = if j = j then (if s then 1 else -1) else 0 := congr_fun h j
  rw [if_pos rfl] at h1
  cases s
  · exact neg_ne_zero.2 one_ne_zero h1.symm
  · exact zero_ne_one h1

theorem neg_mem_nn3DSupport (v : Fin 3 → ℤ) : -v ∈ nn3DSupport ↔ v ∈ nn3DSupport := by
  constructor
  · intro h
    obtain ⟨j, s, h⟩ := (mem_nn3DSupport _).1 h
    exact (mem_nn3DSupport v).2 ⟨j, !s, by rw [← neg_signedBasisVec, ← h, neg_neg]⟩
  · intro h
    obtain ⟨j, s, h⟩ := (mem_nn3DSupport _).1 h
    exact (mem_nn3DSupport _).2 ⟨j, !s, by rw [← neg_signedBasisVec, ← h]⟩

theorem closure_nn3DSupport : AddSubgroup.closure (nn3DSupport : Set (Fin 3 → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j : Fin 3, v j • signedBasisVec 3 j true := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · change v i = v i • (if i = i then (if true then 1 else -1) else 0 : ℤ)
      rw [if_pos rfl, if_pos rfl, smul_eq_mul, mul_one]
    · intro j _ hj
      change v j • (if i = j then (if true then 1 else -1) else 0 : ℤ) = 0
      rw [if_neg (Ne.symm hj), smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [hv]
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure (Finset.mem_coe.2 ((mem_nn3DSupport _).2 ⟨j, true, rfl⟩))) (v j)

/-- The three-dimensional nearest-neighbor isotropic Heisenberg ferromagnet of spin `S = S_twice/2`. -/
noncomputable def nn3D (S_twice : ℕ) (hS : 0 < S_twice) : FiniteRangeCoupling 3 where
  hd := le_rfl
  S_twice := S_twice
  hS_pos := hS
  support := nn3DSupport
  J := fun v => if v ∈ nn3DSupport then 1 else 0
  hJ_nonneg := fun _ => ite_nonneg zero_le_one le_rfl
  hJ_zero := if_neg zero_notMem_nn3DSupport
  hJ_symm := fun v => if_congr (neg_mem_nn3DSupport v) rfl rfl
  hJ_support := fun v => ⟨fun h => lt_of_lt_of_eq zero_lt_one (if_pos h).symm,
    fun h => by_contra fun hv => lt_irrefl _ (lt_of_lt_of_eq h (if_neg hv))⟩
  hJ_gen := closure_nn3DSupport

/-- Torus site type `(ℤ / L ℤ)^d`. -/
abbrev TorusSite (d L : ℕ) := Fin d → ZMod L

/-- Scaled spherical partition function limit `Φ(m, t) = sinh(m t) / (m t)` with `Φ(m, 0) = 1`
(eq. (10.2)). -/
noncomputable def sinhSinc (m : ℝ) (t : ℂ) : ℂ :=
  if t = 0 then 1 else Complex.sinh ((m : ℂ) * t) / ((m : ℂ) * t)

/-- Langevin magnetization function `L(m, ξ) = m coth(m ξ) - 1/ξ` with removable value `0` at `0`
(eq. (1.23)). -/
noncomputable def langevinMag (m ξ : ℝ) : ℝ :=
  if ξ = 0 then 0 else m * (Real.cosh (m * ξ) / Real.sinh (m * ξ)) - ξ⁻¹

/-- Langevin susceptibility function `L'(m, ξ) = 1/ξ^2 - m^2 / sinh^2(m ξ)` with removable value
`m^2 / 3` at `0` (eq. (1.23)). -/
noncomputable def langevinSusc (m ξ : ℝ) : ℝ :=
  if ξ = 0 then m ^ 2 / 3 else (ξ ^ 2)⁻¹ - m ^ 2 / (Real.sinh (m * ξ)) ^ 2

end
end HeisenbergFerromagnet

/-! ## The algebra of quasi-local observables and its states -/

namespace OAI.Heisenberg
section
universe u v

open scoped ComplexConjugate ENNReal Classical

abbrev L2 (ι : Type u) := lp (fun _ : ι => ℂ) 2

def l2Reindex {ι : Type u} {κ : Type v} (e : ι ≃ κ) : L2 ι ≃ₗᵢ[ℂ] L2 κ where
  toFun f := ⟨fun j => f (e.symm j), by
    apply memℓp_gen
    exact e.symm.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  invFun f := ⟨fun i => f (e i), by
    apply memℓp_gen
    exact e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  left_inv f := by ext i; simp
  right_inv f := by ext j; simp
  map_add' f g := by ext j; rfl
  map_smul' c f := by ext j; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.symm.tsum_eq (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp] theorem l2Reindex_apply {ι : Type u} {κ : Type v} (e : ι ≃ κ) (f : L2 ι) (j : κ) :
    l2Reindex e f j = f (e.symm j) := rfl

def l2Projection {ι : Type u} (p : ι → Prop) : L2 ι →L[ℂ] L2 ι := by
  classical
  let f : L2 ι →ₗ[ℂ] L2 ι :=
    { toFun := fun v => ⟨fun i => if p i then v i else 0,
        (lp.memℓp v).mono' (fun i => by split_ifs <;> simp)⟩
      map_add' := fun v w => by
        ext i
        change (if p i then v i + w i else 0) =
          (if p i then v i else 0) + (if p i then w i else 0)
        by_cases h : p i <;> simp [h]
      map_smul' := fun c v => by ext i; by_cases h : p i <;> simp [h] }
  exact f.mkContinuous 1 (fun v => by
    simpa only [one_mul] using lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (x := f v) (y := v) (fun i => by
        change ‖if p i then v i else 0‖ ≤ ‖v i‖
        split_ifs <;> simp))

@[simp] theorem l2Projection_apply {ι : Type u} (p : ι → Prop) (v : L2 ι) (i : ι) :
    l2Projection p v i = if p i then v i else 0 := by classical rfl

abbrev Site (d : ℕ) := Fin d → ℤ

abbrev Level (ℓ : ℕ) := Fin (ℓ + 1)

abbrev Configuration (d ℓ : ℕ) := Site d →₀ Level ℓ

abbrev SpinHilbert (d ℓ : ℕ) := L2 (Configuration d ℓ)

abbrev SpinOperator (d ℓ : ℕ) := SpinHilbert d ℓ →L[ℂ] SpinHilbert d ℓ

def configPerm (d ℓ : ℕ) (x : Site d) (σ : Equiv.Perm (Level ℓ)) :
    Equiv.Perm (Configuration d ℓ) where
  toFun c := c.update x (σ (c x))
  invFun c := c.update x (σ.symm (c x))
  left_inv c := by
    classical
    ext y
    by_cases h : y = x <;> simp [Finsupp.update_apply, h]
  right_inv c := by
    classical
    ext y
    by_cases h : y = x <;> simp [Finsupp.update_apply, h]

def matrixUnit (d ℓ : ℕ) (x : Site d) (a b : Level ℓ) : SpinOperator d ℓ :=
  (l2Projection (fun c : Configuration d ℓ => c x = a)).comp
    (l2Reindex (configPerm d ℓ x (Equiv.swap a b))).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem matrixUnit_apply (d ℓ : ℕ) (x : Site d) (a b : Level ℓ)
    (v : SpinHilbert d ℓ) (c : Configuration d ℓ) :
    matrixUnit d ℓ x a b v c = if c x = a then v (c.update x b) else 0 := by
  simp only [matrixUnit, ContinuousLinearMap.comp_apply, l2Projection_apply]
  split_ifs with h
  · change v (c.update x ((Equiv.swap a b).symm (c x))) = v (c.update x b)
    simp [h]
  · rfl

@[simp] theorem l2Reindex_symm_apply {ι : Type u} {κ : Type v} (e : ι ≃ κ) (v : L2 κ) (i : ι) :
    (l2Reindex e).symm v i = v (e i) := rfl

def operatorRelabel (d ℓ : ℕ) (e : Equiv.Perm (Site d)) :
    SpinOperator d ℓ ≃⋆ₐ[ℂ] SpinOperator d ℓ :=
  (l2Reindex (Finsupp.equivCongrLeft e)).conjStarAlgEquiv

@[simp] theorem relabel_matrixUnit (d ℓ : ℕ) (e : Equiv.Perm (Site d))
    (x : Site d) (a b : Level ℓ) :
    operatorRelabel d ℓ e (matrixUnit d ℓ x a b) = matrixUnit d ℓ (e x) a b := by
  ext v c
  simp only [operatorRelabel, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    l2Reindex_apply, matrixUnit_apply]
  change (if c (e x) = a then
    (l2Reindex (Finsupp.equivCongrLeft e)).symm v
      (((Finsupp.equivCongrLeft e).symm c).update x b) else 0) = _
  rw [l2Reindex_symm_apply]
  by_cases h : c (e x) = a
  · simp only [h, ite_eq_left]
    apply congrArg v
    ext y
    simp only [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply,
      Finsupp.update_apply]
    by_cases hy : y = e x
    · subst y; simp
    · have hy' : e.symm y ≠ x := fun hxy => hy (by simpa using congrArg e hxy)
      simp [hy, hy']
  · simp only [h, ite_false]

def quasiLocalAlgebra (d ℓ : ℕ) : StarSubalgebra ℂ (SpinOperator d ℓ) :=
  (StarAlgebra.adjoin ℂ {A | ∃ x a b, A = matrixUnit d ℓ x a b}).topologicalClosure

abbrev QuasiLocal (d ℓ : ℕ) := quasiLocalAlgebra d ℓ

def localUnit (d ℓ : ℕ) (x : Site d) (a b : Level ℓ) : QuasiLocal d ℓ :=
  ⟨matrixUnit d ℓ x a b, (StarSubalgebra.le_topologicalClosure _)
    (StarAlgebra.subset_adjoin ℂ _ ⟨x, a, b, rfl⟩)⟩

theorem relabel_mem (d ℓ : ℕ) (e : Equiv.Perm (Site d))
    {A : SpinOperator d ℓ} (hA : A ∈ quasiLocalAlgebra d ℓ) :
    operatorRelabel d ℓ e A ∈ quasiLocalAlgebra d ℓ := by
  let f := (operatorRelabel d ℓ e).toStarAlgHom
  have h : StarAlgebra.adjoin ℂ {A | ∃ x a b, A = matrixUnit d ℓ x a b} ≤
      (quasiLocalAlgebra d ℓ).comap f := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨x, a, b, rfl⟩
    change operatorRelabel d ℓ e (matrixUnit d ℓ x a b) ∈ quasiLocalAlgebra d ℓ
    rw [relabel_matrixUnit]
    exact (localUnit d ℓ (e x) a b).property
  have hc : IsClosed ((quasiLocalAlgebra d ℓ).comap f : Set (SpinOperator d ℓ)) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage
      (StarAlgEquiv.isometry (operatorRelabel d ℓ e)).continuous
  exact StarSubalgebra.topologicalClosure_minimal h hc hA

def translation (d ℓ : ℕ) (x : Site d) : QuasiLocal d ℓ →⋆ₐ[ℂ] QuasiLocal d ℓ := by
  have l2Reindex_apply {ι : Type} {κ : Type} (e : ι ≃ κ) (f : L2 ι) (j : κ) :
      l2Reindex e f j = f (e.symm j) := rfl
  have l2Projection_apply {ι : Type} (p : ι → Prop) (v : L2 ι) (i : ι) :
      l2Projection p v i = if p i then v i else 0 := by classical rfl
  have matrixUnit_apply (d ℓ : ℕ) (x : Site d) (a b : Level ℓ)
      (v : SpinHilbert d ℓ) (c : Configuration d ℓ) :
      matrixUnit d ℓ x a b v c = if c x = a then v (c.update x b) else 0 := by
    simp only [matrixUnit, ContinuousLinearMap.comp_apply, l2Projection_apply]
    split_ifs with h
    · change v (c.update x ((Equiv.swap a b).symm (c x))) = v (c.update x b)
      simp [h]
    · rfl
  have l2Reindex_symm_apply {ι : Type} {κ : Type} (e : ι ≃ κ) (v : L2 κ) (i : ι) :
      (l2Reindex e).symm v i = v (e i) := rfl
  have relabel_matrixUnit (d ℓ : ℕ) (e : Equiv.Perm (Site d))
      (x : Site d) (a b : Level ℓ) :
      operatorRelabel d ℓ e (matrixUnit d ℓ x a b) = matrixUnit d ℓ (e x) a b := by
    ext v c
    simp only [operatorRelabel, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      l2Reindex_apply, matrixUnit_apply]
    change (if c (e x) = a then
      (l2Reindex (Finsupp.equivCongrLeft e)).symm v
        (((Finsupp.equivCongrLeft e).symm c).update x b) else 0) = _
    rw [l2Reindex_symm_apply]
    by_cases h : c (e x) = a
    · simp only [h, ite_eq_left]
      apply congrArg v
      ext y
      simp only [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply,
        Finsupp.update_apply]
      by_cases hy : y = e x
      · subst y; simp
      · have hy' : e.symm y ≠ x := fun hxy => hy (by simpa using congrArg e hxy)
        simp [hy, hy']
    · simp only [h, ite_false]
  have relabel_mem (d ℓ : ℕ) (e : Equiv.Perm (Site d))
      {A : SpinOperator d ℓ} (hA : A ∈ quasiLocalAlgebra d ℓ) :
      operatorRelabel d ℓ e A ∈ quasiLocalAlgebra d ℓ := by
    let f := (operatorRelabel d ℓ e).toStarAlgHom
    have h : StarAlgebra.adjoin ℂ {A | ∃ x a b, A = matrixUnit d ℓ x a b} ≤
        (quasiLocalAlgebra d ℓ).comap f := by
      apply StarAlgebra.adjoin_le
      rintro _ ⟨x, a, b, rfl⟩
      change operatorRelabel d ℓ e (matrixUnit d ℓ x a b) ∈ quasiLocalAlgebra d ℓ
      rw [relabel_matrixUnit]
      exact (localUnit d ℓ (e x) a b).property
    have hc : IsClosed ((quasiLocalAlgebra d ℓ).comap f : Set (SpinOperator d ℓ)) :=
      (StarSubalgebra.isClosed_topologicalClosure _).preimage
        (StarAlgEquiv.isometry (operatorRelabel d ℓ e)).continuous
    exact StarSubalgebra.topologicalClosure_minimal h hc hA
  exact let f := (operatorRelabel d ℓ (Equiv.addLeft x)).toStarAlgHom
    (f.comp (quasiLocalAlgebra d ℓ).subtype).codRestrict (quasiLocalAlgebra d ℓ)
      (fun A => relabel_mem d ℓ (Equiv.addLeft x) A.property)

def magneticLevel (ℓ : ℕ) (k : Level ℓ) : ℝ := (k : ℝ) - (ℓ : ℝ) / 2

def spinZ (d ℓ : ℕ) (x : Site d) : QuasiLocal d ℓ :=
  ∑ k : Level ℓ, (magneticLevel ℓ k : ℂ) • localUnit d ℓ x k k

def spinPlus (d ℓ : ℕ) (x : Site d) : QuasiLocal d ℓ :=
  ∑ k : Fin ℓ,
    (Real.sqrt ((ℓ / 2 : ℝ) * (ℓ / 2 + 1) -
      magneticLevel ℓ k.castSucc * (magneticLevel ℓ k.castSucc + 1)) : ℂ) •
      localUnit d ℓ x k.succ k.castSucc

def spinMinus (d ℓ : ℕ) (x : Site d) : QuasiLocal d ℓ := star (spinPlus d ℓ x)

def spinX (d ℓ : ℕ) (x : Site d) : QuasiLocal d ℓ :=
  (1 / 2 : ℂ) • (spinPlus d ℓ x + spinMinus d ℓ x)

def spinY (d ℓ : ℕ) (x : Site d) : QuasiLocal d ℓ :=
  (1 / (2 * Complex.I) : ℂ) • (spinPlus d ℓ x - spinMinus d ℓ x)

structure State (d ℓ : ℕ) where
  functional : QuasiLocal d ℓ →L[ℂ] ℂ
  normalized : functional 1 = 1
  positive : ∀ A, (functional (star A * A)).im = 0 ∧
    0 ≤ (functional (star A * A)).re

def TranslationInvariant {d ℓ : ℕ} (ω : State d ℓ) : Prop :=
  ∀ (x : Site d) (A : QuasiLocal d ℓ), ω.functional (translation d ℓ x A) = ω.functional A

end
end OAI.Heisenberg

/-! ## The model -/

namespace HeisenbergDyson
section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator Topology
open Filter MeasureTheory HeisenbergFerromagnet

/-! ### Spin matrices -/

/-- The matrix of `S³` on one site. -/
def spin3 (ℓ : ℕ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ :=
  Matrix.diagonal fun k => (k.val : ℂ) - (ℓ : ℂ) / 2

/-- The raising matrix `S¹ + i S²` on one site. -/
def spinRaise (ℓ : ℕ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ :=
  fun m k => if m.val = k.val + 1 then (Real.sqrt (((ℓ : ℝ) - k.val) * (k.val + 1)) : ℂ) else 0

/-- The three spin matrices `(S¹, S², S³)` of spin `ℓ / 2`. -/
def spinMatrix (ℓ : ℕ) : Fin 3 → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ :=
  ![(1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ),
    (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ), spin3 ℓ]

section Finite
variable {X : Type} [Fintype X]

/-- The operators on the sites `X` for spin `ℓ / 2`. -/
abbrev Observable (X : Type) (ℓ : ℕ) := Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℂ

/-- The one-site matrix `A` acting at the site `x`. -/
def atSite {ℓ : ℕ} (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) : Observable X ℓ :=
  fun σ τ => if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0

/-- `S_x · S_y`. -/
def spinDot (ℓ : ℕ) (x y : X) : Observable X ℓ :=
  ∑ a : Fin 3, atSite x (spinMatrix ℓ a) * atSite y (spinMatrix ℓ a)

/-- The component `a` of the total spin. -/
def totalSpin (ℓ : ℕ) (a : Fin 3) : Observable X ℓ := ∑ x : X, atSite x (spinMatrix ℓ a)

/-- `tr exp (-β (H - h M³))`, for complex `h`. -/
def partitionFunction {ℓ : ℕ} (H : Observable X ℓ) (β : ℝ) (h : ℂ) : ℂ :=
  (NormedSpace.exp (-(β : ℂ) • (H - h • totalSpin ℓ 2))).trace

/-- The Gibbs expectation of `O` at the inverse temperature `β` and the real field `h`. -/
def gibbsExpectation {ℓ : ℕ} (H : Observable X ℓ) (β h : ℝ) (O : Observable X ℓ) : ℝ :=
  ((O * NormedSpace.exp (-(β : ℂ) • (H - (h : ℂ) • totalSpin ℓ 2))).trace /
    partitionFunction H β h).re

/-- `V⁻¹ (u · M)`, where `V` is the number of sites. -/
def meanSpin (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 3)) : Observable X ℓ :=
  ((Fintype.card X : ℂ)⁻¹) • ∑ a : Fin 3, (u a : ℂ) • totalSpin ℓ a

end Finite

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-! ### Cubes and the pressure -/

/-- The cube `Λ_N = {-N, …, N}^d`. -/
def cube (d N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- The free-boundary Hamiltonian (1.2) on a finite set of sites. -/
def cubeHamiltonian (Λ : Finset (Fin d → ℤ)) : Observable Λ C.S_twice :=
  -(1 / 2 : ℂ) • ∑ x : Λ, ∑ y : Λ, (C.J (y.val - x.val) : ℂ) • spinDot C.S_twice x y

/-- `(β |Λ_N|)⁻¹ log Z_{Λ_N}(β, h)`. -/
def finitePressure (N : ℕ) (β h : ℝ) : ℝ :=
  (β * (cube d N).card)⁻¹ *
    Real.log (partitionFunction (cubeHamiltonian C (cube d N)) β h).re

/-- The thermodynamic pressure `p_{S,J}(β, h)` of (1.4). -/
def pressure (β h : ℝ) : ℝ := limUnder atTop fun N : ℕ => finitePressure C N β h

/-- The free energy density `f_{S,J} = -p_{S,J}` of (1.4). -/
def freeEnergy (β h : ℝ) : ℝ := -pressure C β h

/-- `m_{S,J}(β, h)`: the right derivative of the pressure at `h = 0`, see (1.5), and its derivative
at `h ≠ 0`. -/
def magnetization (β h : ℝ) : ℝ :=
  if h = 0 then derivWithin (pressure C β) (Set.Ici 0) 0 else deriv (pressure C β) h

/-- The longitudinal susceptibility `χ_{S,J}(β, h) = ∂_h² p_{S,J}(β, h)` for `β > 0` and `h > 0`; both
derivatives exist there because the pressure is real-analytic in positive fields. -/
def susceptibility (β h : ℝ) : ℝ := deriv (deriv (pressure C β)) h

/-! ### The torus -/

/-- The periodic Hamiltonian on `(ℤ / L ℤ)^d`. -/
def torusHamiltonian (L : ℕ) [NeZero L] : Observable (TorusSite d L) C.S_twice :=
  -(1 / 2 : ℂ) • ∑ x : TorusSite d L, ∑ v ∈ C.support,
    (C.J v : ℂ) • spinDot C.S_twice x (x + fun j => (v j : ZMod L))

/-- The `n`-th even side length `L = 2 (n + 1)`. -/
abbrev evenSide (n : ℕ) : ℕ := 2 * (n + 1)

/-- The volume `V = L ^ d` of the `n`-th even torus. -/
def evenVolume (d n : ℕ) : ℝ := (evenSide n : ℝ) ^ d

/-- `Z_L^per(β, h)` on the `n`-th even torus, for complex `h`. -/
def torusPartition (n : ℕ) (β : ℝ) (h : ℂ) : ℂ :=
  partitionFunction (torusHamiltonian C (evenSide n)) β h

/-- `⟨O⟩_{L,β,h}` on the `n`-th even torus. -/
def torusExpectation (n : ℕ) (β h : ℝ) (O : Observable (TorusSite d (evenSide n)) C.S_twice) : ℝ :=
  gibbsExpectation (torusHamiltonian C (evenSide n)) β h O

/-- The uniform average over the unit sphere of `ℝ³`. -/
def sphereAverage (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ⨍ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f n
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-! ### Infinite volume: dynamics, KMS states, ergodic states -/

open OAI.Heisenberg (QuasiLocal State TranslationInvariant spinX spinY spinZ)

/-- The Hamiltonian (1.2) of a finite set of sites, in the algebra of quasi-local observables. -/
def localHamiltonian (Λ : Finset (Fin d → ℤ)) : QuasiLocal d C.S_twice :=
  -(1 / 2 : ℂ) • ∑ x ∈ Λ, ∑ y ∈ Λ, (C.J (y - x) : ℂ) •
    (spinX d C.S_twice x * spinX d C.S_twice y + spinY d C.S_twice x * spinY d C.S_twice y +
      spinZ d C.S_twice x * spinZ d C.S_twice y)

/-- `exp (i t H_Λ) A exp (-i t H_Λ)`. -/
def localDynamics (Λ : Finset (Fin d → ℤ)) (t : ℝ) (A : QuasiLocal d C.S_twice) :
    QuasiLocal d C.S_twice :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • localHamiltonian C Λ) * A *
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • localHamiltonian C Λ)

/-- The infinite-volume dynamics, the limit over the cubes `Λ_N`. -/
def dynamics (t : ℝ) (A : QuasiLocal d C.S_twice) : QuasiLocal d C.S_twice :=
  limUnder atTop fun N : ℕ => localDynamics C (cube d N) t A

/-- The KMS condition at the inverse temperature `β` and zero field, in the strip form. -/
def IsKMS (β : ℝ) (ω : State d C.S_twice) : Prop :=
  0 < β ∧ ∀ A B : QuasiLocal d C.S_twice, ∃ F : ℂ → ℂ,
    ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β} ∧
    DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β} ∧
    (∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ K) ∧
    (∀ t : ℝ, F t = ω.functional (A * dynamics C t B)) ∧
    ∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = ω.functional (dynamics C t B * A)

/-- A translation-invariant state is ergodic if it is an extreme point of the set of
translation-invariant states. -/
def IsErgodic {ℓ : ℕ} (ω : State d ℓ) : Prop :=
  TranslationInvariant ω ∧ ∀ ω₁ ω₂ : State d ℓ, TranslationInvariant ω₁ → TranslationInvariant ω₂ →
    ∀ s : ℝ, 0 < s → s < 1 →
      ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional →
      ω₁.functional = ω.functional ∧ ω₂.functional = ω.functional

/-- The vector `ω(S_0)` of the magnetization at the origin. -/
def stateSpin {ℓ : ℕ} (ω : State d ℓ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(ω.functional (spinX d ℓ 0)).re, (ω.functional (spinY d ℓ 0)).re,
    (ω.functional (spinZ d ℓ 0)).re]

end
end HeisenbergDyson

/-! ## The parts of Theorem 1.4 and Corollary 1.5 -/

namespace HeisenbergDyson.Main
section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- **Theorem 1.4 (1)**, (1.20), at the inverse temperature `β` and zero field, for every unit vector `u`, with
`m = m_{S,J}(β) > 0`. -/
def SphericalLaw (β : ℝ) : Prop :=
  0 < magnetization C β 0 ∧
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
      Tendsto (fun n : ℕ => torusExpectation C n β 0 (meanSpin C.S_twice u ^ k)) atTop
        (𝓝 (magnetization C β 0 ^ k * sphereAverage fun v => inner ℝ u v ^ k))

/-- **Theorem 1.4 (2)**, (1.21), at the inverse temperature `β`; the first clause is the existence of
the dynamics that the KMS condition refers to. -/
def ErgodicRadius (β : ℝ) : Prop :=
  (∀ (t : ℝ) (A : OAI.Heisenberg.QuasiLocal d C.S_twice),
    Tendsto (fun N : ℕ => localDynamics C (cube d N) t A) atTop (𝓝 (dynamics C t A))) ∧
  ∀ ω : OAI.Heisenberg.State d C.S_twice, IsErgodic ω → IsKMS C β ω →
    ‖stateSpin ω‖ = magnetization C β 0

/-- **Corollary 1.5 (1)** at `β`: the scaled partition ratio converges to `sinh (m t) / (m t)`. For every
`K` and all large even `L` the first `K` pairs of zeros are simple, purely imaginary and satisfy (1.22). -/
def ScaledZeros (β : ℝ) : Prop :=
  TendstoLocallyUniformly
    (fun (n : ℕ) (t : ℂ) =>
      torusPartition C n β (t / (β * evenVolume d n)) / torusPartition C n β 0)
    (sinhSinc (magnetization C β 0)) atTop ∧
  ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ y : ℕ → ℝ, 0 < y 0 ∧ StrictMono y ∧
    (∀ j < K, ∀ s ∈ ({1, -1} : Set ℂ),
      torusPartition C n β (s * Complex.I * y j) = 0 ∧
      deriv (torusPartition C n β) (s * Complex.I * y j) ≠ 0) ∧
    (∀ j < K, |β * evenVolume d n * y j - Real.pi * (j + 1) / magnetization C β 0| ≤ ε) ∧
    ∀ h : ℂ, torusPartition C n β h = 0 →
      (∃ j < K, h = Complex.I * y j ∨ h = -(Complex.I * y j)) ∨ ∀ j < K, y j < ‖h‖

/-- **Corollary 1.5 (2)** at `β`: the two limits (1.23), the tilted moments, and the concentration
for fields `h_L ↓ 0` with `β V h_L → ∞`. The moments are those in the direction of a unit vector `u`. -/
def LangevinCrossover (β : ℝ) : Prop :=
  TendstoLocallyUniformly
    (fun (n : ℕ) (ξ : ℝ) => (evenVolume d n)⁻¹ *
      torusExpectation C n β (ξ / (β * evenVolume d n)) (totalSpin C.S_twice 2))
    (langevinMag (magnetization C β 0)) atTop ∧
  TendstoLocallyUniformly
    (fun (n : ℕ) (ξ : ℝ) => (β * evenVolume d n)⁻¹ *
      deriv (fun h => (evenVolume d n)⁻¹ * torusExpectation C n β h (totalSpin C.S_twice 2))
        (ξ / (β * evenVolume d n)))
    (langevinSusc (magnetization C β 0)) atTop ∧
  (∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
    TendstoLocallyUniformly
      (fun (n : ℕ) (ξ : ℝ) =>
        torusExpectation C n β (ξ / (β * evenVolume d n)) (meanSpin C.S_twice u ^ k))
      (fun ξ => magnetization C β 0 ^ k *
        ((sphereAverage fun v => inner ℝ u v ^ k * Real.exp (ξ * magnetization C β 0 * v 2)) /
          sphereAverage fun v => Real.exp (ξ * magnetization C β 0 * v 2))) atTop) ∧
  ∀ field : ℕ → ℝ, (∀ n, 0 < field n) → Tendsto field atTop (𝓝 0) →
    Tendsto (fun n => β * evenVolume d n * field n) atTop atTop →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
      Tendsto (fun n : ℕ => torusExpectation C n β (field n) (meanSpin C.S_twice u ^ k)) atTop
        (𝓝 ((magnetization C β 0 * u 2) ^ k))

end
end HeisenbergDyson.Main

/-! ## The compared theorems, with open proofs -/

namespace HeisenbergDyson

open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet

variable {d : ℕ}

/-- **The spin matrices** (before (1.2)): `[S¹, S²] = i S³` and its cyclic versions, and
`S · S = S (S + 1)` for the spin `S = ℓ / 2`. -/
theorem spin_relations (ℓ : ℕ) :
    spinMatrix ℓ 0 * spinMatrix ℓ 1 - spinMatrix ℓ 1 * spinMatrix ℓ 0 =
      Complex.I • spinMatrix ℓ 2 ∧
    spinMatrix ℓ 1 * spinMatrix ℓ 2 - spinMatrix ℓ 2 * spinMatrix ℓ 1 =
      Complex.I • spinMatrix ℓ 0 ∧
    spinMatrix ℓ 2 * spinMatrix ℓ 0 - spinMatrix ℓ 0 * spinMatrix ℓ 2 =
      Complex.I • spinMatrix ℓ 1 ∧
    ∑ a : Fin 3, spinMatrix ℓ a * spinMatrix ℓ a =
      ((ℓ : ℂ) / 2 * ((ℓ : ℂ) / 2 + 1)) • (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) := by
  sorry

/-- **The pressure** (after (1.4) and (1.5)): the limit over the cubes exists for all `β > 0` and all
real `h`; the pressure is even, convex and Lipschitz in `h` with the constant `S`, and it has a right
derivative at `h = 0`. -/
theorem pressure_exists (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    (∀ h, Tendsto (fun N : ℕ => finitePressure C N β h) atTop (𝓝 (pressure C β h))) ∧
    (∀ h, pressure C β (-h) = pressure C β h) ∧
    ConvexOn ℝ Set.univ (pressure C β) ∧
    (∀ h h', |pressure C β h - pressure C β h'| ≤ C.spin * |h - h'|) ∧
    DifferentiableWithinAt ℝ (pressure C β) (Set.Ici 0) 0 := by
  sorry

/-- **The one-sided derivatives** of the pressure in the field (around (1.5)) exist for `β > 0` at every `h`.
At `h = 0` the right derivative is `m(β)` and the left derivative is `-m(β)`. -/
theorem one_sided_derivatives (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    (∀ h, DifferentiableWithinAt ℝ (pressure C β) (Set.Ici h) h ∧
      DifferentiableWithinAt ℝ (pressure C β) (Set.Iic h) h) ∧
    HasDerivWithinAt (pressure C β) (magnetization C β 0) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (pressure C β) (-magnetization C β 0) (Set.Iic 0) 0 := by
  sorry

/-- **Convexity in `β`** (before Corollary 1.2): `β ↦ -β f(β, 0)` is convex on `(0, ∞)`. -/
theorem convex_in_beta (C : FiniteRangeCoupling d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun β => -β * freeEnergy C β 0 := by
  sorry

/-- **The constants**, (1.7): the matrix `D` is positive definite, `γ` and `κ` are positive. -/
theorem constants_positive (C : FiniteRangeCoupling d) :
    C.stiffnessMatrix.PosDef ∧ 0 < C.quarticConst ∧ 0 < C.kappa := by
  sorry

/-- **The constants for nearest neighbors in three dimensions** (after (1.14)) with `J(±e_j) = 1` and
the spin `S = ℓ / 2`: `e₀ = -3 S²`, `D = S I`, `κ = (4 π S)^{-3/2} = (8 π^{3/2} S^{3/2})⁻¹` and
`γ = 3 / (16 S)`. -/
theorem nearest_neighbor_constants (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (nn3D ℓ hℓ).e₀ = -3 * ((ℓ : ℝ) / 2) ^ 2 ∧
    (nn3D ℓ hℓ).stiffnessMatrix = ((ℓ : ℝ) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (nn3D ℓ hℓ).kappa = (4 * Real.pi * ((ℓ : ℝ) / 2)) ^ (-(3 / 2) : ℝ) ∧
    (nn3D ℓ hℓ).kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (3 / 2 : ℝ))⁻¹ ∧
    (nn3D ℓ hℓ).quarticConst = 3 / (16 * ((ℓ : ℝ) / 2)) := by
  sorry

/-- **The polylogarithm** (before (1.10)): its series converges for `0 ≤ z < 1`, and at `z = 1` for
`s > 1`. There its value is `ζ(s)`, and `zetaReal` is Riemann's zeta function. -/
theorem polylog_and_zeta :
    (∀ s z : ℝ, 0 ≤ z → (z < 1 ∨ z = 1 ∧ 1 < s) →
      Summable fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) ^ s)) ∧
    ∀ s : ℝ, 1 < s → ((zetaReal s : ℝ) : ℂ) = riemannZeta s ∧ polylog s 1 = zetaReal s := by
  sorry

/-- **The ideal magnon gas** (after (1.9)): the integrals (1.8) and (1.9) converge for `β > 0` and
`h ≥ 0`, also at `h = 0`. -/
theorem ideal_integrals_converge (C : FiniteRangeCoupling d) (β h : ℝ) (hβ : 0 < β) (hh : 0 ≤ h) :
    MeasureTheory.IntegrableOn
      (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹) (brillouinZone d) ∧
    MeasureTheory.IntegrableOn
      (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h)))) (brillouinZone d) := by
  sorry

/-- **Theorem 1.1**, (1.12), (1.13) and (1.14), for `0 < σ' < σ` and all large `β`; the first two for all `h ≥ 0`. -/
theorem theorem_1_1_free_energy (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d → ∃ K : ℝ,
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |freeEnergy C β h - C.idealFreeEnergy β h| ≤
          K * Real.exp (-β * h) ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ')) ∧
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |freeEnergy C β h - (C.e₀ - C.spin * h - C.kappa *
            (polylog (((d : ℝ) + 2) / 2) (Real.exp (-β * h)) * β ^ (-(((d : ℝ) + 2) / 2)) +
              C.quarticConst * polylog (((d : ℝ) + 2) / 2 + 1) (Real.exp (-β * h)) *
                β ^ (-(((d : ℝ) + 2) / 2 + 1))))| ≤
          K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 4) / 2 - σ')) ∧
      ∀ β : ℝ, β₀ ≤ β →
        |freeEnergy C β 0 - (C.e₀ - C.kappa *
            (zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * zetaReal (((d : ℝ) + 4) / 2) * β ^ (-((d : ℝ) + 4) / 2)))| ≤
          K * β ^ (-((d : ℝ) + 4) / 2 - σ') := by
  sorry

/-- **(1.13) at the exponent `σ` itself** (remark after Theorem 1.1), for all large `β` and all `h ≥ 0`. -/
theorem free_energy_at_sigma (C : FiniteRangeCoupling d) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |freeEnergy C β h - (C.e₀ - C.spin * h - C.kappa *
          (polylog (((d : ℝ) + 2) / 2) (Real.exp (-β * h)) * β ^ (-(((d : ℝ) + 2) / 2)) +
            C.quarticConst * polylog (((d : ℝ) + 2) / 2 + 1) (Real.exp (-β * h)) *
              β ^ (-(((d : ℝ) + 2) / 2 + 1))))| ≤
        K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d) := by
  sorry

/-- **Dyson's correction in three dimensions** (display after (1.14)), for nearest neighbors with
`J(±e_j) = 1` and the spin `S = ℓ / 2`, for `0 < σ' < σ = 1 / 2400` and all large `β`. -/
theorem dyson_correction (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp 3 → ∃ K : ℝ, ∀ β : ℝ, β₀ ≤ β →
      |freeEnergy (nn3D ℓ hℓ) β 0 -
          (-3 * ((ℓ : ℝ) / 2) ^ 2 -
            zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (3 / 2 : ℝ)) *
              β ^ (-(5 / 2) : ℝ) -
            3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * ((ℓ : ℝ) / 2) ^ (5 / 2 : ℝ)) *
              β ^ (-(7 / 2) : ℝ))| ≤
        K * β ^ (-(7 / 2) - σ') := by
  sorry

/-- **Corollary 1.2**, (1.15): for all large `β` the one-sided derivatives of `β ↦ β f(β, 0)` exist and
have the expansion of the internal energy. -/
theorem corollary_1_2_internal_energy (C : FiniteRangeCoupling d) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ up um : ℝ,
      HasDerivWithinAt (fun b => b * freeEnergy C b 0) up (Set.Ici β) β ∧
      HasDerivWithinAt (fun b => b * freeEnergy C b 0) um (Set.Iic β) β ∧
      ∀ u ∈ ({up, um} : Set ℝ),
        |u - C.e₀ -
            (d : ℝ) / 2 * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
          K * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) := by
  sorry

/-- **Theorem 1.3 (1).** For every `β > 0` the pressure is real-analytic in positive fields. Its derivative in the
field, as a function of `z = exp (-β h)`, extends holomorphically to the open unit disc. -/
theorem theorem_1_3_analyticity (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    AnalyticOnNhd ℝ (pressure C β) (Set.Ioi 0) ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      ∀ h : ℝ, 0 < h → g (Real.exp (-β * h) : ℂ) = ((deriv (pressure C β) h : ℝ) : ℂ) := by
  sorry

/-- **Theorem 1.3 (2)**, (1.16), (1.17) and (1.18), for `0 < σ' < σ` and all large `β`; the first two for all `h ≥ 0`. -/
theorem theorem_1_3_magnetization (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d → ∃ K : ℝ,
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |C.spin - magnetization C β h - C.idealMagnonDensity β h| ≤
          K * Real.exp (-β * h) ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
      (∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
        |C.spin - magnetization C β h - C.kappa *
            (polylog ((d : ℝ) / 2) (Real.exp (-β * h)) * β ^ (-((d : ℝ) / 2)) +
              C.quarticConst * polylog ((d : ℝ) / 2 + 1) (Real.exp (-β * h)) *
                β ^ (-((d : ℝ) / 2 + 1)))| ≤
          K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
      ∀ β : ℝ, β₀ ≤ β →
        |C.spin - magnetization C β 0 - C.kappa *
            (zetaReal ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) +
              C.quarticConst * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2))| ≤
          K * β ^ (-((d : ℝ) + 2) / 2 - σ') := by
  sorry

/-- **(1.17) at the exponent `σ` itself** (remark after Theorem 1.1), for all large `β` and all `h ≥ 0`. -/
theorem magnetization_at_sigma (C : FiniteRangeCoupling d) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 ≤ h →
      |C.spin - magnetization C β h - C.kappa *
          (polylog ((d : ℝ) / 2) (Real.exp (-β * h)) * β ^ (-((d : ℝ) / 2)) +
            C.quarticConst * polylog ((d : ℝ) / 2 + 1) (Real.exp (-β * h)) *
              β ^ (-((d : ℝ) / 2 + 1)))| ≤
        K * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
  sorry

/-- **Theorem 1.3 (3)**, (1.19), for all large `β` and all `h > 0`, and the remainder `o(z β^{-d/2})` as `β → ∞`,
uniformly for `1 - exp (-β h) ≥ β^{-a}`, `0 < a < σ`. -/
theorem theorem_1_3_susceptibility (C : FiniteRangeCoupling d) :
    (∃ β₀ K : ℝ, 0 < β₀ ∧ ∀ β h : ℝ, β₀ ≤ β → 0 < h →
      |susceptibility C β h - C.kappa * β ^ (1 - (d : ℝ) / 2) *
          (polylog (((d : ℝ) - 2) / 2) (Real.exp (-β * h)) +
            C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) (Real.exp (-β * h)))| ≤
        K * (Real.exp (-β * h) * β ^ (-(d : ℝ) / 2 - 1) +
          Real.exp (-β * h) ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - Real.exp (-β * h)) *
            (1 + Real.log (β / (1 - Real.exp (-β * h)))) ^ 3)) ∧
    ∀ a : ℝ, 0 < a → a < sigmaExp d → ∀ ε : ℝ, 0 < ε → ∃ β₁ : ℝ, ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ 1 - Real.exp (-β * h) →
        |susceptibility C β h - C.kappa * β ^ (1 - (d : ℝ) / 2) *
            (polylog (((d : ℝ) - 2) / 2) (Real.exp (-β * h)) +
              C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) (Real.exp (-β * h)))| ≤
          ε * (Real.exp (-β * h) * β ^ (-(d : ℝ) / 2)) := by
  sorry

/-- **Dimension 3** (text after (1.19)): `χ = κ √π / (β √h) + O(β^{-1/2})` for `0 < a < σ`, all large
`β` and `β^{-a} ≤ β h ≤ 1`. -/
theorem susceptibility_dimension_three (C : FiniteRangeCoupling 3) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 3) : ∃ β₁ K : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h - C.kappa * Real.sqrt Real.pi / (β * Real.sqrt h)| ≤
          K * β ^ (-(1 / 2) : ℝ) := by
  sorry

/-- **Dimension 4** (abstract and text after (1.19)): `χ = κ β⁻¹ log (1 / (β h)) + O(β⁻¹)` for
`0 < a < σ`, all large `β` and `β^{-a} ≤ β h ≤ 1`. -/
theorem susceptibility_dimension_four (C : FiniteRangeCoupling 4) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 4) : ∃ β₁ K : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h - C.kappa * β⁻¹ * Real.log (1 / (β * h))| ≤ K * β⁻¹ := by
  sorry

/-- **Both terms in dimension 3** (text after (1.19)): for `0 < a < σ` and `β^{-a} ≤ β h ≤ 1` the
susceptibility is `κ β^{-1/2} Li_{1/2}(z) + κ γ β^{-3/2} Li_{3/2}(z) + o(β^{-3/2})` as `β → ∞`, uniformly in `h`. -/
theorem susceptibility_two_terms_three (C : FiniteRangeCoupling 3) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 3) (ε : ℝ) (hε : 0 < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h -
            (C.kappa * β ^ (-(1 / 2) : ℝ) * polylog (1 / 2) (Real.exp (-β * h)) +
              C.kappa * C.quarticConst * β ^ (-(3 / 2) : ℝ) *
                polylog (3 / 2) (Real.exp (-β * h)))| ≤ ε * β ^ (-(3 / 2) : ℝ) := by
  sorry

/-- **Both terms in dimension 4** (text after (1.19)): for `0 < a < σ` and `β^{-a} ≤ β h ≤ 1` the
susceptibility is `-κ β^{-1} log (1 - z) + κ γ β^{-2} Li_2(z) + o(β^{-2})` as `β → ∞`, uniformly in `h`. -/
theorem susceptibility_two_terms_four (C : FiniteRangeCoupling 4) (a : ℝ) (h0 : 0 < a)
    (h1 : a < sigmaExp 4) (ε : ℝ) (hε : 0 < ε) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β h : ℝ, β₁ ≤ β → 0 < h →
      β ^ (-a) ≤ β * h → β * h ≤ 1 →
        |susceptibility C β h -
            (C.kappa * β ^ (-1 : ℝ) * -Real.log (1 - Real.exp (-β * h)) +
              C.kappa * C.quarticConst * β ^ (-2 : ℝ) * polylog 2 (Real.exp (-β * h)))| ≤
          ε * β ^ (-2 : ℝ) := by
  sorry

/-- **Theorem 1.4 and Corollary 1.5** hold for all `β` from one threshold on. The parts are written
out in `theorem_1_4_spherical_law`, `theorem_1_4_ergodic_radius`, `corollary_1_5_zeros` and
`corollary_1_5_langevin`. -/
theorem theorem_1_4_and_corollary_1_5 (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      Main.SphericalLaw C β ∧ Main.ErgodicRadius C β ∧ Main.ScaledZeros C β ∧
        Main.LangevinCrossover C β := by
  sorry

/-- **Theorem 1.4 (1)**, (1.20), for all large `β`: `m = m(β)` is positive, and at zero field on even tori every
moment of the mean spin in the direction of a unit vector `u` converges to that of the sphere of radius `m`. -/
theorem theorem_1_4_spherical_law (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < magnetization C β 0 ∧
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
        Tendsto (fun n : ℕ => torusExpectation C n β 0 (meanSpin C.S_twice u ^ k)) atTop
          (𝓝 (magnetization C β 0 ^ k * sphereAverage fun v => inner ℝ u v ^ k)) := by
  sorry

/-- **Theorem 1.4 (2)**, (1.21): the dynamics exists, and for all large `β` every ergodic KMS state at
zero field has a mean spin of length `m(β)`. -/
theorem theorem_1_4_ergodic_radius (C : FiniteRangeCoupling d) :
    (∀ (t : ℝ) (A : OAI.Heisenberg.QuasiLocal d C.S_twice),
      Tendsto (fun N : ℕ => localDynamics C (cube d N) t A) atTop (𝓝 (dynamics C t A))) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ ω : OAI.Heisenberg.State d C.S_twice,
      IsErgodic ω → IsKMS C β ω → ‖stateSpin ω‖ = magnetization C β 0 := by
  sorry

/-- **Ergodic equilibrium states exist**: for every `β > 0` there is an ergodic KMS state at zero field.
(The paper does not state this. It shows that Theorem 1.4 (2) speaks about states that exist.) -/
theorem ergodic_kms_state_exists (C : FiniteRangeCoupling d) (β : ℝ) (hβ : 0 < β) :
    ∃ ω : OAI.Heisenberg.State d C.S_twice, IsErgodic ω ∧ IsKMS C β ω := by
  sorry

/-- **Corollary 1.5 (1)**, (1.22), for all large `β`: `m = m(β)` is positive, and the scaled partition
ratio converges to `sinh (m t) / (m t)` locally uniformly on `ℂ`. For every `K` and all large even `L`
the zeros closest to the origin are the `K` pairs `± i y_j` with `j = 0, …, K - 1`, they are simple, and
`β V y_j → π (j + 1) / m`. -/
theorem corollary_1_5_zeros (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < magnetization C β 0 ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (t : ℂ) =>
          torusPartition C n β (t / (β * evenVolume d n)) / torusPartition C n β 0)
        (sinhSinc (magnetization C β 0)) atTop ∧
      ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ y : ℕ → ℝ, 0 < y 0 ∧ StrictMono y ∧
        (∀ j < K, ∀ s ∈ ({1, -1} : Set ℂ),
          torusPartition C n β (s * Complex.I * y j) = 0 ∧
          deriv (torusPartition C n β) (s * Complex.I * y j) ≠ 0) ∧
        (∀ j < K, |β * evenVolume d n * y j - Real.pi * (j + 1) / magnetization C β 0| ≤ ε) ∧
        ∀ h : ℂ, torusPartition C n β h = 0 →
          (∃ j < K, h = Complex.I * y j ∨ h = -(Complex.I * y j)) ∨ ∀ j < K, y j < ‖h‖ := by
  sorry

/-- **Corollary 1.5 (2)**, (1.23), for all large `β`: `m = m(β)` is positive; the mean magnetization
and its derivative at the scale `1 / (β V)`, the tilted moments, and the concentration at `m e₃` for
fields `h_L ↓ 0` with `β V h_L → ∞`. The moments are those in the direction of a unit vector `u`. -/
theorem corollary_1_5_langevin (C : FiniteRangeCoupling d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → 0 < magnetization C β 0 ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (ξ : ℝ) => (evenVolume d n)⁻¹ *
          torusExpectation C n β (ξ / (β * evenVolume d n)) (totalSpin C.S_twice 2))
        (langevinMag (magnetization C β 0)) atTop ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (ξ : ℝ) => (β * evenVolume d n)⁻¹ *
          deriv (fun h => (evenVolume d n)⁻¹ * torusExpectation C n β h (totalSpin C.S_twice 2))
            (ξ / (β * evenVolume d n)))
        (langevinSusc (magnetization C β 0)) atTop ∧
      (∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
        TendstoLocallyUniformly
          (fun (n : ℕ) (ξ : ℝ) =>
            torusExpectation C n β (ξ / (β * evenVolume d n)) (meanSpin C.S_twice u ^ k))
          (fun ξ => magnetization C β 0 ^ k *
            ((sphereAverage fun v => inner ℝ u v ^ k * Real.exp (ξ * magnetization C β 0 * v 2)) /
              sphereAverage fun v => Real.exp (ξ * magnetization C β 0 * v 2))) atTop) ∧
      ∀ field : ℕ → ℝ, (∀ n, 0 < field n) → Tendsto field atTop (𝓝 0) →
        Tendsto (fun n => β * evenVolume d n * field n) atTop atTop →
        ∀ (u : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖u‖ = 1 →
          Tendsto (fun n : ℕ => torusExpectation C n β (field n) (meanSpin C.S_twice u ^ k)) atTop
            (𝓝 ((magnetization C β 0 * u 2) ^ k)) := by
  sorry

end HeisenbergDyson
