-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-!
# Core Definitions for the Isotropic Quantum Heisenberg Ferromagnet

This module defines the finite-range symmetric generating coupling `FiniteRangeCoupling d`,
all exact ideal-magnon and lattice dispersion observables (equations (1.1)–(1.11) and (7.5)),
canonical concrete couplings (`nn3D` and the 3D isolated-corner counterexample
`cornerCounterexample3D`), finite-matrix algebraic primitives for Sections 2, 4, 6, 8, and 9,
and the typed bridge structures connecting the unconditional mathematical engines to the
thermodynamic, analytic, and spherical-law theorems.
-/

/-! ## 1. Finite-Range Ferromagnetic Coupling and Ideal-Magnon Observables -/

namespace FiniteRangeCoupling

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- Slot multiplicity `ℓ = 2 S ∈ ℕ_{≥ 1}`. -/
def slotMult : ℕ := C.S_twice

/-- Interaction range `r_A = max_{v ∈ A} |v|_∞`. -/
def range : ℕ :=
  C.support.sup fun v => Finset.univ.sup fun j => (v j).natAbs

/-- Minimum half-coupling `c_min = (1/2) min_{v ∈ A} J(v)` (for nonempty support). -/
noncomputable def cMin (hA : C.support.Nonempty) : ℝ :=
  (1 / 2 : ℝ) * (C.support.image C.J).min' (hA.image C.J)

/-- Quartic dispersion form `Q(k) = (S/24) ∑_{v ∈ A} J(v) (k · v)^4` (eq. (7.18)). -/
noncomputable def quarticForm (k : Fin d → ℝ) : ℝ :=
  (C.spin / 24) * ∑ v ∈ C.support, C.J v * (∑ j : Fin d, k j * (v j : ℝ)) ^ 4

end FiniteRangeCoupling

/-- Capacity-comparison exponents `δ = 1/(100 d)` and `σ = δ/8 = 1/(800 d)` (eq. (1.11)). -/
noncomputable def deltaExp (d : ℕ) : ℝ := 1 / (100 * (d : ℝ))

namespace FiniteRangeCoupling

variable {d : ℕ} (C : FiniteRangeCoupling d)

/-- Continuous-time site random-walk return probability `p_t^{site}(0)` (eq. (7.5)). -/
noncomputable def heatKernelOrigin (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ k in brillouinZone d, Real.exp (-t * C.dispersion k)

/-- Shifted holomorphic spin-wave series `n(z)/z = ∑_{n ≥ 0} z^n p_{(n+1)β}^{site}(0)` on `ℂ`
(Section 8.2, analytic at `z = 0` with value `p_β^{site}(0)`). -/
noncomputable def shiftedSpinWaveSeries (β : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n * (C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β) : ℂ)

end FiniteRangeCoupling

/-! ## 2. Canonical Concrete Couplings (`nn3D` and `cornerCounterexample3D`) -/

/-- The three unimodular generators `(1,-1,0)`, `(1,-2,0)`, `(1,0,-1)` of Section 9.6. -/
def cornerGen1 : Fin 3 → ℤ := ![1, -1, 0]
def cornerGen2 : Fin 3 → ℤ := ![1, -2, 0]
def cornerGen3 : Fin 3 → ℤ := ![1, 0, -1]

/-- Symmetric finite support `{±(1,-1,0), ±(1,-2,0), ±(1,0,-1)}` isolating the origin in every
cube `{0, ..., b_0 - 1}^3` (Section 9.6). -/
def cornerCounterexampleSupport : Finset (Fin 3 → ℤ) :=
  {cornerGen1, -cornerGen1, cornerGen2, -cornerGen2, cornerGen3, -cornerGen3}

/-- The 3D unimodular isolated-corner counterexample coupling of Section 9.6 (`S = 1/2`). -/
noncomputable def cornerCounterexample3D : FiniteRangeCoupling 3 where
  hd := le_rfl
  S_twice := 1
  hS_pos := by decide
  support := cornerCounterexampleSupport
  J := fun v => if v ∈ cornerCounterexampleSupport then 1 else 0
  hJ_nonneg := fun v => by split_ifs <;> norm_num
  hJ_zero := by
    have h0 : (0 : Fin 3 → ℤ) ∉ cornerCounterexampleSupport := by decide
    simp [h0]
  hJ_symm := fun v => by
    have hmem : (-v) ∈ cornerCounterexampleSupport ↔ v ∈ cornerCounterexampleSupport := by
      simp only [cornerCounterexampleSupport, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h | h | h | h)
      · exact Or.inr (Or.inl (by rw [← neg_neg v, h]))
      · exact Or.inl (by rw [← neg_neg v, h, neg_neg])
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← neg_neg v, h]))))
      · exact Or.inr (Or.inr (Or.inl (by rw [← neg_neg v, h, neg_neg])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← neg_neg v, h])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← neg_neg v, h, neg_neg])))))
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inl (by rw [h, neg_neg])
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))
      · exact Or.inr (Or.inr (Or.inl (by rw [h, neg_neg])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, neg_neg])))))
    by_cases hv : v ∈ cornerCounterexampleSupport
    · simp [hv, hmem.mpr hv]
    · simp [hv, mt hmem.mp hv]
  hJ_support := fun v => by
    by_cases hv : v ∈ cornerCounterexampleSupport <;> simp [hv]
  hJ_gen := by
    rw [eq_top_iff]
    intro v _
    have h1 : cornerGen1 ∈ AddSubgroup.closure (cornerCounterexampleSupport : Set (Fin 3 → ℤ)) :=
      AddSubgroup.subset_closure (by simp [cornerCounterexampleSupport])
    have h2 : cornerGen2 ∈ AddSubgroup.closure (cornerCounterexampleSupport : Set (Fin 3 → ℤ)) :=
      AddSubgroup.subset_closure (by simp [cornerCounterexampleSupport])
    have h3 : cornerGen3 ∈ AddSubgroup.closure (cornerCounterexampleSupport : Set (Fin 3 → ℤ)) :=
      AddSubgroup.subset_closure (by simp [cornerCounterexampleSupport])
    -- Unimodular inverse: e_1 = 2 g_1 - g_2, e_2 = g_1 - g_2, e_3 = 2 g_1 - g_2 - g_3
    have he1 : signedBasisVec 3 0 true = (2 : ℤ) • cornerGen1 - cornerGen2 := by
      funext i; fin_cases i <;> decide
    have he2 : signedBasisVec 3 1 true = cornerGen1 - cornerGen2 := by
      funext i; fin_cases i <;> decide
    have he3 : signedBasisVec 3 2 true = (2 : ℤ) • cornerGen1 - cornerGen2 - cornerGen3 := by
      funext i; fin_cases i <;> decide
    have hb0 : signedBasisVec 3 0 true ∈
        AddSubgroup.closure (cornerCounterexampleSupport : Set (Fin 3 → ℤ)) := by
      rw [he1]; exact AddSubgroup.sub_mem _ (AddSubgroup.zsmul_mem _ h1 2) h2
    have hb1 : signedBasisVec 3 1 true ∈
        AddSubgroup.closure (cornerCounterexampleSupport : Set (Fin 3 → ℤ)) := by
      rw [he2]; exact AddSubgroup.sub_mem _ h1 h2
    have hb2 : signedBasisVec 3 2 true ∈
        AddSubgroup.closure (cornerCounterexampleSupport : Set (Fin 3 → ℤ)) := by
      rw [he3]
      exact AddSubgroup.sub_mem _
        (AddSubgroup.sub_mem _ (AddSubgroup.zsmul_mem _ h1 2) h2) h3
    have hv : v = ∑ j : Fin 3, v j • signedBasisVec 3 j true := by
      funext i
      simp [signedBasisVec]
    rw [hv]
    refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ (v j)
    fin_cases j
    · exact hb0
    · exact hb1
    · exact hb2

/-! ## 3. Matrix, Loop, Capacity, Collar, and Torus Primitives -/

/-- A real matrix is doubly substochastic if all entries are nonnegative and every row and
column sum is at most `1`. -/
def IsDoublySubstochastic {α : Type*} [Fintype α] (U : Matrix α α ℝ) : Prop :=
  (∀ x y, 0 ≤ U x y) ∧ (∀ y, ∑ x, U x y ≤ 1) ∧ (∀ x, ∑ y, U x y ≤ 1)

/-- Diagonal killing projection `R_J` zeroing coordinates in `J` and keeping `H_0 \ J` (eq. 2.17). -/
def diagKill {α : Type*} [DecidableEq α] (J : Finset α) : Matrix α α ℝ :=
  Matrix.diagonal fun x => if x ∈ J then (0 : ℝ) else 1

/-- Independent Bernoulli product probability `ℙ_F^{Bern}(F)` on `α` with inclusion `1 - z` and
exclusion (survival) `z` (Section 2.2). -/
def bernoulliPinProb {α : Type*} [Fintype α] (z : ℝ) (F : Finset α) : ℝ :=
  (1 - z) ^ F.card * z ^ (Fintype.card α - F.card)

/-- Damped first-return Schur formula `q_z(U) = z U_{ii} + z^2 U_{iB} (I - z U_{BB})^{-1} U_{Bi}`
on `{i} ⊔ B` (encoded as `Option B` with `none = i`), evaluated strictly for `0 < z < 1` and
`0` at `z = 0` (eq. (2.10)). -/
noncomputable def schurReturn {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix (Option B) (Option B) ℝ) (z : ℝ) : ℝ :=
  if z = 0 then 0
  else
    z * U none none +
      z ^ 2 *
        dotProduct (fun b => U none (some b))
          ((1 - z • U.submatrix some some)⁻¹.mulVec (fun b => U (some b) none))

/-- Damped Dirichlet energy `e_z(y) = ⟨y, (I - z U) y⟩` (Section 4.3). -/
noncomputable def dampedEnergy {α : Type*} [Fintype α] (U : Matrix α α ℝ) (z : ℝ) (y : α → ℝ) : ℝ :=
  dotProduct y ((1 - z • U).mulVec y)

/-- One-magnon torus Hamiltonian on `(ℤ / L ℤ)^d` formed as the sum over all unordered bonds
`(1/2) ∑_{x, v ∈ A} S J(v) (|x⟩ - |x+v⟩)(⟨x| - ⟨x+v|)`, acting on `ψ : TorusSite d L → ℂ`
by `(H_1 ψ)(x) = S ∑_{v ∈ A} J(v) (ψ(x) - ψ(x + v))` (Section 8.1, eq. (8.6)). -/
noncomputable def oneMagnonOp {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ)
    (ψ : TorusSite d L → ℂ) : TorusSite d L → ℂ :=
  fun x =>
    (C.spin : ℂ) * ∑ v ∈ C.support,
      (C.J v : ℂ) * (ψ x - ψ (fun j => x j + (v j : ZMod L)))

/-- Plane wave `ψ_k(x) = exp(i (2π/L) k · x)` on `(ℤ / L ℤ)^d`. -/
noncomputable def torusPlaneWave {d : ℕ} (L : ℕ) (k : Fin d → Fin L)
    (x : TorusSite d L) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin d,
    ((2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) * ((x j).val : ℝ) : ℂ))

/-- Weighted finite graph Laplacian on a finite vertex set `V` with symmetric nonnegative
edge weights `w : V → V → ℝ`: `(L f)(x) = ∑_y w(x, y) (f(x) - f(y))`. -/
noncomputable def graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y => if x = y then ∑ z, w x z - w x x else -w x y

/-- Lattice cube `{0, ..., side - 1}^d ⊂ ℤ^d`. -/
def latticeCube (d side : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range side).image fun f j => (f j : ℤ)

/-- Shifted lattice collar `[-r, side - 1 + r]^d ⊂ ℤ^d` of side `side + 2 r`. -/
def latticeCollar (d side r : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (side + 2 * r)).image
    fun f j => (f j : ℤ) - (r : ℤ)

/-- Every collar site shifted by `s ∈ latticeCube d (W - (b₀ + 2 r) + 1)` and offset `r`
lies inside `latticeCube d W` whenever `b₀ + 2 r ≤ W`. -/
lemma mem_latticeCube_of_mem_collar_add_shift {d b₀ r W : ℕ} (hW : b₀ + 2 * r ≤ W)
    {p s : Fin d → ℤ} (hp : p ∈ latticeCollar d b₀ r)
    (hs : s ∈ latticeCube d (W - (b₀ + 2 * r) + 1)) :
    (fun j => p j + s j + (r : ℤ)) ∈ latticeCube d W := by
  simp only [latticeCollar, latticeCube, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range] at hp hs ⊢
  rcases hp with ⟨fp, hfp, rfl⟩
  rcases hs with ⟨fs, hfs, rfl⟩
  refine ⟨fun j => fp j + fs j, fun j => ?_, ?_⟩
  · have h1 := hfp j
    have h2 := hfs j
    dsimp only
    omega
  · funext j
    push_cast
    ring

/-- Variant of `mem_latticeCube_of_mem_collar_add_shift` taking `2 * (b₀ + 2 * r) ≤ W` directly,
avoiding inline tactic terms in theorem signatures. -/
lemma mem_latticeCube_of_mem_collar_add_shift_two_mul {d b₀ r W : ℕ} (hW : 2 * (b₀ + 2 * r) ≤ W)
    {p s : Fin d → ℤ} (hp : p ∈ latticeCollar d b₀ r)
    (hs : s ∈ latticeCube d (W - (b₀ + 2 * r) + 1)) :
    (fun j => p j + s j + (r : ℤ)) ∈ latticeCube d W :=
  mem_latticeCube_of_mem_collar_add_shift (by omega) hp hs

/-- Weighted bond Laplacian on slots `S × Fin ℓ` over a finite site set `S ⊂ ℤ^d`, retaining
all bonds of `C` with both endpoints in `S` (Section 9.6). -/
noncomputable def bondSlotLaplacian {d : ℕ} (C : FiniteRangeCoupling d)
    (S : Finset (Fin d → ℤ)) :
    Matrix (S × Fin C.slotMult) (S × Fin C.slotMult) ℝ :=
  graphLaplacian fun p q => C.J (q.1.1 - p.1.1)

/-- Complete-graph Laplacian on core slots `Core × Fin ℓ` extended by zero to collar slots
`Collar × Fin ℓ` (Section 9.6, `L_C^{full}`). -/
noncomputable def coreCompleteLaplacian {d : ℕ} (ℓ : ℕ)
    (Core Collar : Finset (Fin d → ℤ)) :
    Matrix (Collar × Fin ℓ) (Collar × Fin ℓ) ℝ :=
  graphLaplacian fun p q =>
    if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0

/-! ## 4. Typed Bridge Structures (Honest Separation of Unconditional vs Conditional Inputs) -/

/-- Finite-pin exposure disintegration input for Theorem 2.1 (equations (2.15)–(2.18) on a
finite exposure branch set, explicitly separated from the dense-cut all-time boundary limit). -/
structure FiniteExposureData (V : Type*) [Fintype V] [DecidableEq V]
    (i : V) (Branch : Type*) [Fintype Branch] where
  z : ℝ
  hz_pos : 0 < z
  hz_lt : z < 1
  A_exp : Branch → Finset V
  hA_no_i : ∀ a, i ∉ A_exp a
  baseWeight : Branch → ℝ
  hweight_nonneg : ∀ a, 0 ≤ baseWeight a
  U : ∀ a : Branch, Matrix (Option {x : V // x ∉ A_exp a ∧ x ≠ i})
      (Option {x : V // x ∉ A_exp a ∧ x ≠ i}) ℝ
  hU_sub : ∀ a, IsDoublySubstochastic (U a)
  W_up : ℝ
  W_down : ℝ
  hW_pos : 0 < W_up
  hW_up_eq : W_up = ∑ F : Finset {x : V // x ≠ i},
    bernoulliPinProb z F *
      ∑ a : Branch,
        if Disjoint (A_exp a) (F.image Subtype.val) then
          baseWeight a *
            (1 - diagKill (Finset.univ.filter fun u : Option {x : V // x ∉ A_exp a ∧ x ≠ i} =>
              match u with
              | none => True
              | some b => (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F) * U a).det
        else 0
  hW_down_eq : W_down = z * ∑ F : Finset {x : V // x ≠ i},
    bernoulliPinProb z F *
      ∑ a : Branch,
        if Disjoint (A_exp a) (F.image Subtype.val) then
          baseWeight a *
            ((1 - diagKill (Finset.univ.filter fun u : Option {x : V // x ∉ A_exp a ∧ x ≠ i} =>
              match u with
              | none => True
              | some b => (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F) * U a).det -
             (1 - diagKill (Finset.univ.filter fun u : Option {x : V // x ∉ A_exp a ∧ x ≠ i} =>
              match u with
              | none => False
              | some b => (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F) * U a).det)
        else 0

/-- Typed capacity-comparison inputs for Theorem 6.4 (collecting the exposure-side bounds
Proposition 3.7 / eq. (3.22), Proposition 5.1 / eq. (5.1), and Proposition 6.3 / eq. (6.11)
under the explicit deep-interior condition `B_{50 κ_B R_*}(x) ⊆ Λ_N°`). -/
structure DampedCapacityInputs (d : ℕ) (C : FiniteRangeCoupling d) where
  Ω : Type
  instMeas : MeasurableSpace Ω
  β₀ : ℝ
  hβ₀_pos : 1 ≤ β₀
  κ_B : ℝ
  hκ_B_pos : 1 ≤ κ_B
  ν : ℝ → ℕ → (Fin d → ℤ) → ℝ → Measure Ω
  hν_prob : ∀ β N x z, IsProbabilityMeasure (ν β N x z)
  goodSet : ℝ → ℕ → (Fin d → ℤ) → Set Ω
  hgood_meas : ∀ β N x, MeasurableSet (goodSet β N x)
  qVal : ℝ → ℕ → (Fin d → ℤ) → ℝ → Ω → ℝ
  hq_meas : ∀ β N x z, Measurable (qVal β N x z)
  hq_bounds : ∀ β N x z a, 0 ≤ z → z ≤ 1 → 0 ≤ qVal β N x z a ∧ qVal β N x z a ≤ z
  rVal : ℝ → ℕ → (Fin d → ℤ) → ℝ → ℝ
  hr_eq : ∀ β N x z, rVal β N x z = ∫ a, qVal β N x z a ∂(ν β N x z)
  dVal : ℝ → ℕ → (Fin d → ℤ) → ℝ → ℝ
  hd_eq : ∀ β N x z, dVal β N x z = rVal β N x z / (1 + rVal β N x z)
  vVal : ℝ → ℝ → ℝ
  hv_bounds : ∃ C_v : ℝ, 0 < C_v ∧ ∀ β ≥ β₀, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ vVal β z ∧ vVal β z ≤ C_v * z * β ^ (-(d : ℝ) / 2)
  scalarPair : ℝ → ℕ → (Fin d → ℤ) → ℝ → Ω → ℝ
  XBound : ℝ → ℕ → (Fin d → ℤ) → ℝ → Ω → ℝ
  epsBound : ℝ → ℕ → (Fin d → ℤ) → ℝ → Ω → ℝ
  hscalar_meas : ∀ β N x z, Measurable (scalarPair β N x z)
  hX_nonneg : ∀ β N x z a, 0 ≤ XBound β N x z a
  hX_meas : ∀ β N x z, Measurable (XBound β N x z)
  heps_nonneg : ∀ β N x z a, 0 ≤ epsBound β N x z a
  heps_meas : ∀ β N x z, Measurable (epsBound β N x z)
  -- Pointwise Lemma 4.4 capacity inequality on the good event `𝒢`
  hcap_good : ∀ β ≥ β₀, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
    z ∈ Set.Icc (0 : ℝ) 1 →
    (∀ j : Fin d, (x j).natAbs + Nat.ceil (50 * κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) +
      C.range < N) →
    ∀ a ∈ goodSet β N x,
      |qVal β N x z a - vVal β z / (1 + vVal β z)| ≤
        |scalarPair β N x z a| + 2 * (XBound β N x z a) ^ 2 + 2 * epsBound β N x z a
  -- Good-exposure complement bound (Prop 3.7 / eq. (3.22))
  hgood_prob : ∃ C_g : ℝ, 0 < C_g ∧ ∀ β ≥ β₀, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
    z ∈ Set.Icc (0 : ℝ) 1 →
    (∀ j : Fin d, (x j).natAbs + Nat.ceil (50 * κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) +
      C.range < N) →
    ((ν β N x z) (goodSet β N x)ᶜ).toReal ≤
      C_g * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8)
  -- Scalar residual expectation (Prop 5.1 / eq. (5.1))
  hscalar_est : ∃ C_s : ℝ, 0 < C_s ∧ ∀ β ≥ β₀, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
    z ∈ Set.Icc (0 : ℝ) 1 →
    (∀ j : Fin d, (x j).natAbs + Nat.ceil (50 * κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) +
      C.range < N) →
    Integrable (fun a => |scalarPair β N x z a|) (ν β N x z) ∧
    ∫ a in goodSet β N x, |scalarPair β N x z a| ∂(ν β N x z) ≤
      C_s * z * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8)
  -- Dual energy expectation (Prop 6.3 / eq. (6.11))
  hdual_est : ∃ C_d C_e : ℝ, 0 < C_d ∧ 0 < C_e ∧ ∀ β ≥ β₀, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
    z ∈ Set.Icc (0 : ℝ) 1 →
    (∀ j : Fin d, (x j).natAbs + Nat.ceil (50 * κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) +
      C.range < N) →
    Integrable (fun a => (XBound β N x z a) ^ 2) (ν β N x z) ∧
    Integrable (fun a => epsBound β N x z a) (ν β N x z) ∧
    ∫ a in goodSet β N x, (XBound β N x z a) ^ 2 ∂(ν β N x z) ≤
      C_d * z ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4) ∧
    ∫ a in goodSet β N x, epsBound β N x z a ∂(ν β N x z) ≤
      C_e * z * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)

attribute [instance] DampedCapacityInputs.instMeas DampedCapacityInputs.hν_prob

/-- Unified thermodynamic and Lee–Yang analyticity bridge model shared by `t05` and `t07`
(holding ONLY primitive inputs: boundary-pinned finite-volume pressure convergence Prop 7.1(1),
deep-interior comparison eq. (7.11), high-field intercept eq. (7.1), convexity, and Lee–Yang
unit-disk holomorphic logarithmic derivative `g` with exact one-magnon value `g(0) = p_β(0)`). -/
structure ThermodynamicLeeYangModel (d : ℕ) (C : FiniteRangeCoupling d) where
  β₀ : ℝ
  hβ₀_pos : 2 ≤ β₀
  pressure : ℝ → ℝ → ℝ
  hp_even : ∀ β > 0, ∀ h, pressure β (-h) = pressure β h
  hp_convex_h : ∀ β ≥ β₀, ConvexOn ℝ Set.univ (pressure β)
  hp_convex_beta : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun β => β * pressure β 0)
  hp_high_field : ∀ β ≥ β₀, ∀ h ≥ 0,
    0 ≤ pressure β h - C.spin * h + C.e₀ ∧
    pressure β h - C.spin * h + C.e₀ ≤ (2 * C.spin / β) * Real.exp (-β * h)
  -- Boundary-pinned finite-volume pressure & deep-interior comparison (Prop 7.1(1) + eq. (7.11))
  pPlus : ℕ → ℝ → ℝ → ℝ
  dPlusAvg : ℕ → ℝ → ℝ → ℝ
  hpPlus_cont : ∀ N β, 0 < β → ContinuousOn (pPlus N β) (Set.Ici 0)
  hpPlus_deriv : ∀ N β h, 0 < β → 0 < h →
    HasDerivAt (pPlus N β) (C.spin - dPlusAvg N β h) h
  hdPlus_cont : ∀ N β, 0 < β → ContinuousOn (dPlusAvg N β) (Set.Ici 0)
  hpPlus_tendsto : ∀ β ≥ β₀, ∀ h ≥ 0,
    Tendsto (fun N => pPlus N β h) atTop (nhds (pressure β h))
  hdeep_comp : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ β ≥ β₀, ∃ R_deep : ℝ, 0 ≤ R_deep ∧
      ∀ N ≥ 1, ∀ h ≥ 0,
        |dPlusAvg N β h - C.idealMagnonDensity β h| ≤
          C₁ * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) +
          C₂ * Real.exp (-β * h) * (R_deep / (N : ℝ))
  -- Lee–Yang unit-disk holomorphic logarithmic derivative (Section 8.1, eqs. (8.3)–(8.7))
  gHol : ℝ → ℂ → ℂ
  hgHol_diff : ∀ β > 0, DifferentiableOn ℂ (gHol β) (Metric.ball 0 1)
  hgHol_bound : ∀ β > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
    ‖gHol β z‖ ≤ (C.slotMult : ℝ) / (1 - ‖z‖)
  hgHol_zero : ∀ β > 0, gHol β 0 = (C.heatKernelOrigin β : ℂ)
  hgHol_real : ∀ β > 0, ∀ z : ℝ, 0 ≤ z → z < 1 → (gHol β z).im = 0
  hgHol_pressure : ∀ β > 0, ∀ h > 0,
    HasDerivAt (pressure β)
      (C.spin - Real.exp (-β * h) * (gHol β (Real.exp (-β * h))).re) h

namespace ThermodynamicLeeYangModel

variable {d : ℕ} {C : FiniteRangeCoupling d} (M : ThermodynamicLeeYangModel d C)

/-- Free energy density `f_{S,J}(β, h) = -p_{S,J}(β, h)` (eq. (1.4)). -/
def freeEnergy (β h : ℝ) : ℝ := -M.pressure β h

/-- Positive-field magnetization `m_{S,J}(β, h) = S - z g(z)` for `h > 0`, and right
derivative `m_{S,J}(β) = ∂_h^+ p(β, 0)` at `h = 0` (eq. (1.5) & (8.5)). -/
noncomputable def magnetization (β h : ℝ) : ℝ :=
  if h = 0 then derivWithin (M.pressure β) (Set.Ici 0) 0
  else C.spin - Real.exp (-β * h) * (M.gHol β (Real.exp (-β * h))).re

/-- Longitudinal susceptibility `χ_{S,J}(β, h) = ∂_h^2 p_{S,J}(β, h)` for `h > 0`
(Theorem 1.3(3)). -/
noncomputable def susceptibility (β h : ℝ) : ℝ :=
  deriv (fun u => deriv (M.pressure β) u) h

end ThermodynamicLeeYangModel

/-- Typed spherical-law and finite-volume scaled-field bridge model for Theorem 1.4 and
Corollary 1.5. Here `m` is a supplied positive radius (`0 < m ≤ S`, not identified with
`ThermodynamicLeeYangModel.pressure` in this type); `hharmonic_ext` supplies the limiting
real-analytic envelope of (9.31)–(9.32), and the even-torus total-spin bounds (9.33)–(9.34),
Lee–Yang partition ratio `Φ_L`, compact-window tilted MGF approximation (10.6)–(10.8), and
growing-tilt Radon–Nikodym / Casimir / Lipschitz bounds (10.10)–(10.15) are supplied as
explicit typed inputs. -/
structure SphericalKMSModel (d : ℕ) (C : FiniteRangeCoupling d) where
  β : ℝ
  hβ_pos : 0 < β
  m : ℝ
  hm_pos : 0 < m
  hm_le : m ≤ C.spin
  -- Translation-invariant equilibrium face `ℰ_β` and ergodic states (Section 9.5–9.7)
  State : Type
  isErgodic : State → Prop
  magVec : State → (Fin 3 → ℝ)
  hmag_le : ∀ ω, Real.sqrt (∑ a : Fin 3, (magVec ω a) ^ 2) ≤ m
  ω_max : State
  hω_max_erg : isErgodic ω_max
  hω_max_val : magVec ω_max = ![0, m, 0]
  -- Collar-replica harmonic extension (eq. (9.31)–(9.32) using t08 collar & (9.22) factorization)
  hharmonic_ext : ∀ ω, isErgodic ω →
    let m' := Real.sqrt (∑ a : Fin 3, (magVec ω a) ^ 2)
    ∃ v : ℝ → ℝ, AnalyticOnNhd ℝ v (Set.Ioi 0) ∧
      (∀ x > 2 * C.spin, v x = x * m - m ^ 2) ∧
      (∀ x > 0, max (x * m - m ^ 2) (x * m' - m' ^ 2) ≤ v x)
  -- Sequence of even periodic tori `L_n > 2 r_A`, `V_n = L_n^d → ∞`
  L_seq : ℕ → ℕ
  hL_even : ∀ n, Even (L_seq n)
  hL_gt : ∀ n, 2 * C.range < L_seq n
  hL_tendsto : Tendsto L_seq atTop atTop
  -- Total-spin distribution `J_L / V` on `[0, S]` (Section 9.8)
  spinDist : ℕ → Measure ℝ
  hspin_prob : ∀ n, IsProbabilityMeasure (spinDist n)
  hspin_supp : ∀ n, spinDist n (Set.Icc 0 C.spin)ᶜ = 0
  -- Lower bound from (9.18) + ergodic radius `m` (eq. (9.33))
  hspin_lower : ∀ (r : ℝ), r < m ^ 2 →
    ∀ᶠ n in atTop, r ≤ ∫ x, x ^ 2 ∂(spinDist n)
  -- Exponential upper tail (eq. (9.34))
  hspin_upper_tail : ∀ ε > 0, ∃ C_ε c_ε : ℝ, 0 < C_ε ∧ 0 < c_ε ∧
    ∀ n, (spinDist n (Set.Ioi (m + ε))).toReal ≤
      C_ε * Real.exp (-c_ε * ((L_seq n : ℝ) ^ d))
  -- Zero-field directional moments `⟨(V⁻¹ u · M_L)^k⟩_{L,β}` linked to `J_L / V` via SU(2) irreps
  zeroMoment : ℕ → (Fin 3 → ℝ) → ℕ → ℝ
  hzeroMoment_su2 : ∀ u : Fin 3 → ℝ, (∑ a : Fin 3, (u a) ^ 2 = 1) → ∀ k : ℕ,
    Tendsto (fun n => zeroMoment n u k -
      ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k) * ∫ x, x ^ k ∂(spinDist n))
      atTop (nhds 0)
  -- Scaled complex-field partition ratio `Φ_L(t) = Z_L(β, t/(β V)) / Z_L(β, 0)` (eq. (10.1))
  Phi : ℕ → ℂ → ℂ
  hPhi_entire : ∀ n, Differentiable ℂ (Phi n)
  hPhi_even : ∀ n t, Phi n (-t) = Phi n t
  hPhi_real_imag : ∀ n (y : ℝ), (Phi n (Complex.I * y)).im = 0
  hPhi_zeros_imag : ∀ n t, Phi n t = 0 → t.re = 0
  hPhi_bound : ∀ n t, ‖Phi n t‖ ≤ Real.exp (C.spin * |t.re|)
  hPhi_series : ∀ n t,
    HasSum (fun k : ℕ => (t ^ k / (Nat.factorial k : ℂ)) * (zeroMoment n ![0, 0, 1] k : ℂ))
      (Phi n t)
  -- Tilted directional MGF `⟨e^{t u · A_L}⟩_{L,β,h}` via rotation invariance & (10.6)-(10.8)
  tiltedMGF : ℕ → ℝ → ℝ → (Fin 3 → ℝ) → ℝ
  htiltedMGF_approx : ∃ C_mgf : ℝ, 0 < C_mgf ∧
    ∀ n (ξ t : ℝ) (u : Fin 3 → ℝ), (∑ a : Fin 3, (u a) ^ 2 = 1) →
      |tiltedMGF n ξ t u -
        (Phi n (Real.sqrt ((t * u 0) ^ 2 + (t * u 1) ^ 2 + (ξ + t * u 2) ^ 2) : ℂ)).re /
          (Phi n (ξ : ℂ)).re| ≤
        C_mgf * |ξ * t| * Real.exp (C.spin * (|ξ| + |t|)) / ((L_seq n : ℝ) ^ d)
  -- Tilted directional moments, joint `(A_L^3, J_L/V)` law, and Casimir control (10.10)-(10.15)
  tiltedMoment : ℕ → ℝ → (Fin 3 → ℝ) → ℕ → ℝ
  tiltedLaw3 : ℕ → ℝ → Measure ℝ
  htiltedLaw3_prob : ∀ n h, IsProbabilityMeasure (tiltedLaw3 n h)
  htiltedLaw3_supp : ∀ n h, tiltedLaw3 n h (Set.Icc (-C.spin) C.spin)ᶜ = 0
  htiltedLaw3_radon : ∀ n h, 0 ≤ h → ∀ s : Set ℝ, MeasurableSet s →
    (tiltedLaw3 n h s).toReal * (Phi n ((β * (L_seq n : ℝ) ^ d * h : ℝ) : ℂ)).re =
      ∫ x in s, Real.exp ((β * (L_seq n : ℝ) ^ d * h) * x) ∂(tiltedLaw3 n 0)
  htiltedLaw3_zero_weak : ∀ ε > 0, ε < m →
    Tendsto (fun n => (tiltedLaw3 n 0 (Set.Ioi (m - ε / 2))).toReal)
      atTop (nhds (ε / (4 * m)))
  tiltedSpinUpper : ℕ → ℝ → ℝ → ℝ
  htiltedSpinUpper_bound : ∀ ε > 0, ∃ C_ε c_ε : ℝ, 0 < C_ε ∧ 0 < c_ε ∧
    ∀ n h, 0 ≤ h →
      0 ≤ tiltedSpinUpper n h ε ∧
      (tiltedLaw3 n h (Set.Ioi (m + ε))).toReal ≤ tiltedSpinUpper n h ε ∧
      tiltedSpinUpper n h ε ≤
        C_ε * Real.exp (C.spin * (β * (L_seq n : ℝ) ^ d * h) - c_ε * ((L_seq n : ℝ) ^ d))
  tiltedSecondTrans : ℕ → ℝ → ℝ
  tiltedSpinSq : ℕ → ℝ → ℝ
  htilted_casimir_eq : ∀ n h, 0 ≤ h →
    0 ≤ tiltedSecondTrans n h ∧
    tiltedSecondTrans n h = tiltedSpinSq n h - ∫ x, x ^ 2 ∂(tiltedLaw3 n h)
  htilted_spinSq_le : ∀ n h ε, 0 ≤ h → 0 < ε →
    tiltedSpinSq n h ≤
      (m + ε) ^ 2 + C.spin ^ 2 * tiltedSpinUpper n h ε + C.spin / ((L_seq n : ℝ) ^ d)
  htilted_moment_lip : ∀ n h (u : Fin 3 → ℝ), (∑ a : Fin 3, (u a) ^ 2 = 1) → ∀ k : ℕ, 0 ≤ h →
    |tiltedMoment n h u k - (m * u 2) ^ k| ≤
      (k : ℝ) * C.spin ^ (k - 1) *
        Real.sqrt (tiltedSecondTrans n h + ∫ x, (x - m) ^ 2 ∂(tiltedLaw3 n h))

attribute [instance] SphericalKMSModel.hspin_prob SphericalKMSModel.htiltedLaw3_prob

end HeisenbergFerromagnet
