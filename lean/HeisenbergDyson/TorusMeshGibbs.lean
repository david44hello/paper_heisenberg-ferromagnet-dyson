-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusMeshProduct

@[expose] public section

/-!
# The meshes converge to the Gibbs state

The normalized trace of a mesh with the square of a slot operator converges to the Gibbs expectation
of the square of the spin operator.
-/

noncomputable section
open scoped Classical BigOperators Topology NNReal
open Filter OAI.Heisenberg OAI.Heisenberg.MeshPair HeisenbergDyson.LeeYang
open HeisenbergDyson.TorusTrace HeisenbergDyson.TorusSpin

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance torusGibbsDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.TorusProduct

variable {X : Type} [Fintype X] {ℓ q c n : ℕ} {a b : ℕ → X × (Fin ℓ ⊕ Fin ℓ)}
  {a₁ b₁ a₂ b₂ : ℕ → X × Fin ℓ} {σ : ℕ → ℝ} {slot : Fin n ≃ X × Fin ℓ}

/-- **The limit is the Gibbs state in the field `hh`**, `exp (-β hh) = 1 - θ`. -/
theorem gibbs_tendsto (h : Layout q c n a b a₁ b₁ a₂ b₂ σ slot) (w : ℕ → ℝ) (θ : ℝ)
    (hQ : 0 < q + c + n) {J : X → X → ℝ≥0} (hJ : ∀ x, J x x = 0) {β Ws : ℝ} (hβ : 0 ≤ β)
    (hw : ∀ j < q, 0 ≤ Ws * w j / 2)
    (hE : β • ∑ j ∈ Finset.range q, (Ws * w j / 2) •
      (SlotColor.matrix (Equiv.swap (a₁ j) (b₁ j)) - 1) = slotExchange ℓ J)
    (hrate : ∀ᶠ r : ℕ in atTop, ∀ t : Fin (r * (q + c + n) - 1 + 1),
      0 ≤ rateAt q c n r w σ (Ws * β / r) θ t.val ∧ rateAt q c n r w σ (Ws * β / r) θ t.val ≤ 1)
    (H : Observable X ℓ)
    (hH : -(β : ℂ) • H = ∑ x, ∑ y, ((J x y : ℝ) : ℂ) • spinDot ℓ x y) {hh : ℝ}
    (hz : Real.exp (-β * hh) = 1 - θ) {B : Observable X ℓ}
    {M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ}
    {S : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ} (hM : ActsAs ℓ M S)
    (hB : B = (S * S).map Complex.ofReal) :
    Tendsto (fun r : ℕ => (roundMatrix q c n a b w σ (Ws * β / r) θ r * (M * M)).trace /
        (roundMatrix q c n a b w σ (Ws * β / r) θ r).trace) atTop
      (𝓝 (gibbsExpectation H β hh B)) := by
  have h1 := ratio_tendsto h w θ hQ hβ hw hE hrate (M * M)
  have h2 := gibbs_square J hJ β H hH hh hM
  rw [hz] at h2
  refine h1.mono_right (le_of_eq (congrArg 𝓝 ?_))
  rw [hB]
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · congr!
  · congr!

end HeisenbergDyson.TorusProduct
