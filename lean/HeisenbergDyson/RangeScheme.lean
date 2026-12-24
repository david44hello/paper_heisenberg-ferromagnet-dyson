-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Oscillation
public import HeisenbergDyson.RangeLeakage
public import HeisenbergDyson.SharpPins

@[expose] public section

/-!
# The time mesh for a coupling of finite range

One round exchanges all pairs of slots over the bonds of the coupling, one pair after the other, each
at a rate proportional to its coupling, and then slots of one site.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson.Range

variable {k : ℕ}

/-- The first `q` pairs of the list are the pairs over the bonds of `C` in `Λ`, with weights between
`w₀` and `1`. A slot belongs to at most `2 * |support| * |B|` of them. -/
structure BondPattern (C : FiniteRangeCoupling (k + 1)) {B : Type} [Fintype B]
    (Λ : Finset (Geometry.Site (k + 1))) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q : ℕ)
    (w₀ : ℝ) : Prop where
  covers : CoversBonds C Λ a₀ b₀ w q w₀
  le_one : ∀ j < q, w j ≤ 1
  bond : ∀ j < q, (b₀ j).1.val - (a₀ j).1.val ∈ C.support
  degree : ∀ x : Slots (B := B) Λ, ((Finset.range q).filter fun j => a₀ j = x ∨ b₀ j = x).card ≤
    2 * C.support.card * Fintype.card B

/-- The scheme of rounds: the first `q` layers of every block of `Q` layers exchange the pairs of the
list at the rates `δ * w j / 2`, the other layers exchange slots of one site. `F` is the interior. -/
structure Scheme (C : FiniteRangeCoupling (k + 1)) {B : Type} [Fintype B]
    (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
    (s δ : ℝ) (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ) : Prop where
  pos : 0 < Q
  le : q ≤ Q
  dvd : Q ∣ N + 1
  pairs : ∀ j : Fin (N + 1), j.val % Q < q → a j = a₀ (j.val % Q) ∧ b j = b₀ (j.val % Q)
  onsite : ∀ j : Fin (N + 1), q ≤ j.val % Q → (a j).1.val = (b j).1.val
  unit : ∀ j, 0 ≤ rates j ∧ rates j ≤ 1
  rate : ∀ j : Fin (N + 1), j.val % Q < q → rates j = δ * w (j.val % Q) / 2
  sub : F ⊆ Λ
  frame : ∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ
  room : 2 * (⌊s / δ⌋₊ + 1) * Q ≤ N + 1

/-- The blocked sites are regular in every coset chart, around the centres `x γ`. -/
def RegularSlice {C : FiniteRangeCoupling (k + 1)} (ch : Charts C) {B : Type} [Fintype B]
    (Λ : Finset (Geometry.Site (k + 1))) (H : Set (Slots (B := B) Λ))
    (x : Fin ch.cosets → Geometry.Site (k + 1)) (R M : ℕ) : Prop :=
  ∀ γ, LatticeRegular.Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H)) (x γ) R M
    (1 / (100 * (k + 1 : ℝ)))

end HeisenbergDyson.Range
