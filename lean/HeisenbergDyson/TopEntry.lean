-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinZeros

@[expose] public section

/-!
# The constant term of the partition polynomial is one

The fully polarized configuration is fixed by every exchange.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open Filter Topology
open OAI.Heisenberg OAI.Heisenberg.ExchangeMatrix
attribute [-instance] instDecidableEqFin instDecidableEqProd

namespace HeisenbergDyson.LeeYang

variable {V : Type} [Fintype V]

lemma fugacityTrace_zero (A : Matrix (V → Bool) (V → Bool) ℝ)
    (hA : A (fun _ => true) (fun _ => true) = 1) : fugacityTrace A 0 = 1 := by
  unfold fugacityTrace
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [hA, down]
  · intro σ _ hσ
    have hne : down σ ≠ 0 := by
      intro h0
      apply hσ
      funext i
      by_contra hi
      have : i ∈ Finset.univ.filter fun i => σ i = false :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact absurd this (Finset.notMem_empty i)
    rw [zero_pow hne, mul_zero]
  · simp

lemma semigroup_top {S : Matrix (V → Bool) (V → Bool) ℝ} (hS : RowTop S)
    (L : List (Exchange V)) {t : ℝ} (ht : 0 ≤ t) :
    (S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L)))
      (fun _ => true) (fun _ => true) = 1 := by
  have hlim := linear_mesh_converges (clocks L) t ht
  have hlim' : Tendsto (fun n : ℕ => S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1)) atTop
      (𝓝 (S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L)))) :=
    hlim.const_mul _
  have hent : Tendsto
      (fun n : ℕ => (S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1))
        (fun _ => true) (fun _ => true)) atTop
      (𝓝 ((S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L)))
        (fun _ => true) (fun _ => true))) :=
    ((Heat.entry _ _).continuous.tendsto _).comp hlim'
  have h1 : ∀ n : ℕ, (S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1))
      (fun _ => true) (fun _ => true) = 1 := by
    intro n
    rw [hS.mul ((rowTop_linearMesh L _).pow (n + 1)), if_pos rfl]
  exact tendsto_nhds_unique hent (tendsto_const_nhds.congr fun n => (h1 n).symm)

/-- The constant term of the partition polynomial is one. -/
theorem spin_partition_zero {X : Type} [Fintype X] (ℓ : ℕ) (c : X → X → ℝ≥0) :
    ∑ k : X → SpinSlots.Level ℓ,
      ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * (0 : ℂ) ^ deviations ℓ k = 1 := by
  rw [← fugacityTrace_eq_spin]
  apply fugacityTrace_zero
  have h := semigroup_top (rowTop_colorSymmetrizer (X := X) ℓ) (exchangeList ℓ c) zero_le_one
  rwa [one_smul, exchangeList_generator] at h

end HeisenbergDyson.LeeYang
