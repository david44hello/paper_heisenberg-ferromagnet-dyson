-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPressureLayers
public import HeisenbergDyson.MeshFacts

@[expose] public section

/-!
# The product of the rounds

The layers of the seam act in the last round only. So the product of the inner layers over `k + 1`
rounds is the product of the seam times the power of the product of the bonds.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.MeshPair

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance meshRoundsDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.Compress

variable {V W : Type} [Fintype V] [Fintype W]

lemma rounds_product (ι : W → V) (w₀ : W) (a b : ℕ → V) (w σ : ℕ → ℝ) (q c k : ℕ) (hq : 0 < q)
    (hw : ∀ i, q ≤ i → i < q + c → w i = 0) (hσ : ∀ i < q, σ i = 0) (δ : ℝ) :
    prefixMatrix (fun t => innerCoin ι w₀ (a (t % (q + c))) (b (t % (q + c)))
        (δ * w (t % (q + c)) / 2 + if t / (q + c) = k then σ (t % (q + c)) else 0))
        ((k + 1) * (q + c)) =
      prefixMatrix (fun i => innerCoin ι w₀ (a (q + i)) (b (q + i)) (σ (q + i))) c *
        (prefixMatrix (fun i => innerCoin ι w₀ (a i) (b i) (δ * w i / 2)) q) ^ (k + 1) := by
  have hQ : 0 < q + c := by omega
  refine Eq.trans (Serial.prefix_congr _ _ _ fun t ht => ?_) (Serial.completed_sweeps
    (fun i => innerCoin ι w₀ (a i) (b i) (δ * w i / 2))
    (fun i => innerCoin ι w₀ (a (q + i)) (b (q + i)) (σ (q + i))) q c k)
  dsimp only
  have hi : t % (q + c) < q + c := Nat.mod_lt _ hQ
  by_cases h : t < k * (q + c)
  · have h1 : t / (q + c) ≠ k := (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h)).ne
    rw [if_pos h, if_neg h1, add_zero]
    by_cases h2 : t % (q + c) < q
    · rw [if_pos h2]
    · rw [if_neg h2, hw _ (not_lt.mp h2) hi, mul_zero, zero_div, innerCoin_zero]
  · have h1 : t / (q + c) = k := by
      apply Nat.div_eq_of_lt_le (not_lt.mp h) ht
    have h3 : t - k * (q + c) = t % (q + c) := by
      have h4 := Nat.div_add_mod t (q + c)
      rw [h1, mul_comm] at h4
      omega
    rw [if_neg h, if_pos h1, h3]
    by_cases h2 : t % (q + c) < q
    · rw [if_pos h2, hσ _ h2, add_zero]
    · rw [if_neg h2, hw _ (not_lt.mp h2) hi, mul_zero, zero_div, zero_add,
        Nat.add_sub_cancel' (not_lt.mp h2)]

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}

lemma pattern_bond (P : Pattern C B Λ m₀) {i : ℕ} (hi : i < P.q) :
    (P.b i).1.val - (P.a i).1.val ∈ C.support ∧
      P.w i = C.J ((P.b i).1.val - (P.a i).1.val) / C.wSite ∧ P.σ i = 0 := by
  have hiQ : i < P.Q := lt_of_lt_of_le hi P.le
  rcases P.round.kind i hiQ with h | h
  · exact h
  · exact ((P.first i hiQ).mp hi h.1).elim

lemma pattern_onsite (P : Pattern C B Λ m₀) {i : ℕ} (hqi : P.q ≤ i) (hi : i < P.Q) :
    (P.a i).1 = (P.b i).1 ∧ P.w i = 0 := by
  have h1 : (P.a i).1 = (P.b i).1 := by
    by_contra h
    exact absurd ((P.first i hi).mpr h) (not_lt.mpr hqi)
  refine ⟨h1, ?_⟩
  rcases P.round.kind i hi with h | h
  · rw [h.2.1, h1, sub_self, C.hJ_zero, zero_div]
  · exact h.2.1

/-- The product of the inner layers of the mesh with `k + 1` rounds. -/
theorem pattern_product (P : Pattern C B Λ m₀) (ι : W → SpatialFrame.Slots (B := B) Λ) (w₀ : W)
    (k : ℕ) (δ : ℝ) :
    Serial.product (P.last (k + 1) + 1) (fun j => innerCoin ι w₀ (P.ma (k + 1) j) (P.mb (k + 1) j)
        (P.rate (k + 1) δ j)) =
      prefixMatrix (fun i => innerCoin ι w₀ (P.a (P.q + i)) (P.b (P.q + i)) (P.σ (P.q + i)))
          (P.Q - P.q) *
        (prefixMatrix (fun i => innerCoin ι w₀ (P.a i) (P.b i) (δ * P.w i / 2)) P.q) ^ (k + 1) := by
  have hQ : P.Q = P.q + (P.Q - P.q) := (Nat.add_sub_cancel' P.le).symm
  have h := rounds_product ι w₀ P.a P.b P.w P.σ P.q (P.Q - P.q) k P.q_pos
    (fun i h1 h2 => (pattern_onsite P h1 (hQ ▸ h2)).2) (fun i hi => (pattern_bond P hi).2.2) δ
  rw [← h, ← hQ, ← P.last_succ (Nat.succ_pos k), Serial.prefix_product]
  rfl

end HeisenbergDyson.Compress
