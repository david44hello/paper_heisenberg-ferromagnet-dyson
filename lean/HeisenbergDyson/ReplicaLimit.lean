-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaLimitLayers

@[expose] public section

/-!
# The average over random pulses

Several copies of a spin system are driven by the same random pulses, each pulse with a fair sign. In the
limit of many layers the average of the product of the traces is the trace of one exponential on the
copies: the squares of the sums of the generators over the copies appear in the exponent.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open Filter Topology OAI.Heisenberg HeisenbergDyson.LeeYang

namespace HeisenbergDyson

variable {X : Type} [Fintype X]

/-- The trace over `k` layers with the pulses `G`, the signs `σ` and the field `ζ` in the second
direction. The system has the exchange weights `c`; `t` is the length of the pulses. -/
def pulseTrace (ℓ : ℕ) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (k : ℕ)
    (σ : Fin k → Fin n → Bool) (ζ : ℂ) : ℂ :=
  (List.ofFn fun u : Fin k => pulseLayer ℓ (exchangeList ℓ c) (1 / k) (t / k)
    (List.ofFn fun μ => ((G μ).1, fun i => (if σ u μ then 1 else -1) * √(2 * t / k) * (G μ).2 i))
      ζ).prod.trace

/-- The weights of `j` independent copies. -/
def copyWeight (j : ℕ) (c : X → X → ℝ≥0) (p q : X × Fin j) : ℝ≥0 := if p.2 = q.2 then c p.1 q.1 else 0

/-- The matrix `A` on the slots, compressed to the spins. -/
def compress (ℓ : ℕ) (A : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) : Observable X ℓ :=
  ((TensorMatrix.tensor fun _ : X => SpinSlots.basis ℓ).map Complex.ofReal)ᵀ *
    (Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ) A) *
      ((TensorMatrix.tensor fun _ : X => SpinSlots.basis ℓ).map Complex.ofReal)

/-- The exponent on `j` copies: the exchange, the squares of the sums of the generators over the copies,
and a field in each copy. -/
def replicaExponent (ℓ j : ℕ) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ))
    (ζ : Fin j → ℂ) : Observable (X × Fin j) ℓ :=
  (spinExchange ℓ (copyWeight j c)).map Complex.ofReal +
    (t : ℂ) • compress ℓ (∑ μ, pulse ((G μ).1, fun i => (G μ).2 (i.1.1, i.2)) ^ 2) +
      spinField ℓ 1 fun p => t * ζ p.2

/-- The exponent is the compression of the generator on the slots of the copies. -/
private lemma replicaExponent_eq (ℓ j : ℕ) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (ζ : Fin j → ℂ) :
    replicaExponent ℓ j c t G ζ = Replica.exponent (Equiv.refl (X × Fin j)) c t G ζ := by
  have h1 : copyWeight j c = Replica.copiesWeight (Equiv.refl (X × Fin j)) c := by
    funext p q
    by_cases h : p.2 = q.2 <;> simp [copyWeight, Replica.copiesWeight, h]
  have h2 (A : Replica.Slots (X × Fin j) ℓ) : Replica.squeeze (X × Fin j) ℓ A = compress ℓ A := rfl
  rw [replicaExponent, Replica.exponent, h1, h2]
  simp only [Replica.allPulse, Equiv.refl_symm, Equiv.refl_apply]
  congr!

/-- **The average over the signs** (9.29), uniformly for bounded fields. -/
theorem replica_limit (ℓ : ℕ) (c : X → X → ℝ≥0) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (j : ℕ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ ζ : Fin j → ℂ, (∀ a, ‖ζ a‖ ≤ K) →
      ‖((Fintype.card (Fin k → Fin n → Bool) : ℂ))⁻¹ *
          (∑ σ : Fin k → Fin n → Bool, ∏ a, pulseTrace ℓ c t G k σ (ζ a)) -
        (NormedSpace.exp (replicaExponent ℓ j c t G ζ)).trace‖ ≤ ε := by
  filter_upwards [Replica.layers_limit (Equiv.refl (X × Fin j)) c ht G K hε] with k hk ζ hζ
  refine le_of_eq_of_le ?_ (hk ζ hζ)
  congr 2
  rw [← replicaExponent_eq]
  congr!

end HeisenbergDyson
