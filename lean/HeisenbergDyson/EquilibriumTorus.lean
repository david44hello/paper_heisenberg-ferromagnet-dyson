-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.EquilibriumEntropy

@[expose] public section

/-!
# States and density matrices on the torus

A cube of side `L` in `ℤ^d` is in bijection with the torus of side `L`. So a state gives a density matrix
on the torus, and every density matrix on the torus comes from a state.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg Filter Topology HeisenbergDyson.Entropy HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d ℓ : ℕ}

/-! ### Relabeling of matrices -/

section Relabel
variable {m n : Type} [Fintype m] [Fintype n]

lemma relabel_mul (e : m ≃ n) (A B : Matrix m m ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun k => A (e.symm i) k * B k (e.symm j)

lemma relabel_trace (e : m ≃ n) (A : Matrix m m ℂ) : (Matrix.reindex e e A).trace = A.trace :=
  e.symm.sum_comp fun i => A i i

open scoped Matrix.Norms.Operator in
lemma relabel_exp (e : m ≃ n) (A : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  have h : Continuous (Matrix.reindexAlgEquiv ℂ ℂ e) :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e) h A).symm

lemma relabel_gibbs (e : m ≃ n) (H : Matrix m m ℂ) :
    gibbs (Matrix.reindex e e H) = Matrix.reindex e e (gibbs H) := by
  rw [gibbs, relabel_exp, relabel_trace, gibbs]
  rfl

end Relabel

/-! ### The cube and the torus -/

/-- The point of the torus below a lattice point. -/
def toTorus (L : ℕ) (y : Fin d → ℤ) : TorusSite d L := fun j => (y j : ZMod L)

lemma toTorus_bijective (c : ℤ) (L : ℕ) [NeZero L] :
    Function.Bijective (fun y : boxAt d c L => toTorus L y.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro y y' h
    apply Subtype.ext
    funext j
    have h1 := mem_boxAt.mp y.property j
    have h2 := mem_boxAt.mp y'.property j
    have h3 : ((y.val j : ℤ) : ZMod L) = (y'.val j : ℤ) := congrFun h j
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
    obtain ⟨k, hk⟩ := h3
    have hL : (0 : ℤ) < L := by omega
    have h4 : (L : ℤ) * k < L * 1 := by linarith
    have h5 : (L : ℤ) * (-1) < L * k := by linarith
    have h6 := lt_of_mul_lt_mul_left h4 hL.le
    have h7 := lt_of_mul_lt_mul_left h5 hL.le
    have h8 : k = 0 := by omega
    rw [h8] at hk
    linarith
  · rw [Fintype.card_coe, card_boxAt, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The cube of side `L` and the torus of side `L`. -/
def boxEquiv (c : ℤ) (L : ℕ) [NeZero L] : boxAt d c L ≃ TorusSite d L :=
  Equiv.ofBijective _ (toTorus_bijective c L)

/-- Configurations on the cube and on the torus. -/
def confEquiv (c : ℤ) (L : ℕ) [NeZero L] :
    (boxAt d c L → Fin (ℓ + 1)) ≃ (TorusSite d L → Fin (ℓ + 1)) :=
  (boxEquiv c L).arrowCongr (Equiv.refl _)

/-- The density matrix of a state on a cube, as a matrix on the torus. -/
def wrap (ω : State d ℓ) (c : ℤ) (L : ℕ) [NeZero L] : Observable (TorusSite d L) ℓ :=
  Matrix.reindex (confEquiv c L) (confEquiv c L) (density ω (boxAt d c L))

lemma wrap_isDensity (ω : State d ℓ) (c : ℤ) (L : ℕ) [NeZero L] : IsDensity (wrap ω c L) :=
  isDensity_reindex _ (density_isDensity ω _)

lemma entropy_wrap (ω : State d ℓ) (c : ℤ) (L : ℕ) [NeZero L] :
    entropy (wrap ω c L) = entropy (density ω (boxAt d c L)) := entropy_reindex _ _

/-- Every density matrix on the torus comes from a state. -/
lemma exists_wrap (c : ℤ) (L : ℕ) [NeZero L] {ρ : Observable (TorusSite d L) ℓ} (hρ : IsDensity ρ) :
    ∃ ω : State d ℓ, wrap ω c L = ρ := by
  obtain ⟨ω, hω⟩ := exists_state (boxAt d c L) (isDensity_reindex (confEquiv c L).symm hρ)
  refine ⟨ω, ?_⟩
  rw [wrap, hω]
  ext σ τ
  simp

lemma wrap_trace (ω : State d ℓ) {c : ℤ} {L : ℕ} [NeZero L] {Λ : Finset (Fin d → ℤ)}
    (h : Λ ⊆ boxAt d c L) (A : Observable Λ ℓ) :
    (wrap ω c L * Matrix.reindex (confEquiv c L) (confEquiv c L) (widen h A)).trace =
      ω.functional (loc Λ A) := by
  rw [wrap, relabel_mul, relabel_trace, density_trace, loc_widen]

/-! ### Finite sets lie in large cubes -/

lemma exists_radius (Λ : Finset (Fin d → ℤ)) : ∃ R : ℕ, ∀ x ∈ Λ, ∀ j, -(R : ℤ) ≤ x j ∧ x j ≤ R := by
  refine ⟨∑ x ∈ Λ, ∑ j, (x j).natAbs, fun x hx j => ?_⟩
  have h1 : (x j).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j, (x j).natAbs ≤ ∑ x ∈ Λ, ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun x : Fin d → ℤ => ∑ j, (x j).natAbs) (fun _ _ => Nat.zero_le _) hx
  omega

lemma eventually_subset (Λ : Finset (Fin d → ℤ)) :
    ∀ᶠ n : ℕ in atTop, Λ ⊆ boxAt d (-((n : ℤ) + 1)) (evenSide n) := by
  obtain ⟨R, hR⟩ := exists_radius Λ
  filter_upwards [eventually_ge_atTop R] with n hn x hx
  rw [mem_boxAt]
  intro j
  have := hR x hx j
  unfold evenSide
  push_cast
  omega

end HeisenbergDyson
