-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The definitions

All definitions that the theorems of `MainTheorems.lean` use, in one file. A few lemmas stand here because a
definition needs them.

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
