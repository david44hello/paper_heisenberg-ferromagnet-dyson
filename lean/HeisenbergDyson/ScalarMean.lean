-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ScalarTree
public import HeisenbergDyson.ScalarCross
public import HeisenbergDyson.ScalarSingle

@[expose] public section

/-!
# The scalar term of one period, in the mean over the good pictures
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **The scalar term.** `E'` is the reversed picture of two periods. -/
theorem scalar_mean (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ)
    (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E E' : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b a' b' : ℕ → Slots (B := B) Λ)
      (w w' : ℕ → ℝ) (u : Nums) (G G' : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ φ' ψ' : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      Dir C E' x₀ a' b' w' u G' μ lam Kc β T c KC φ' ψ' → c' ≤ β →
      (∀ ω, E' ω = (E ω).rev (2 * (u.m * u.n * u.Q))) →
        ∑ ω, μ ω * |∑ x, ((E ω).dev (φ ω) 0 (u.m * u.n * u.Q) x +
            (E ω).dev (ψ ω) 0 (u.m * u.n * u.Q) x) * (φ' ω 0 x + ψ' ω 0 x)| ≤
          c' * goal₂ d β := by
  obtain ⟨c₁, h1, hsingle⟩ := single_mean C B c KC
  obtain ⟨c₂, h2, hcross⟩ := cross_mean C B c KC hKC
  obtain ⟨c₃, h3, htree⟩ := tree_sum C.hd c
  refine ⟨c₁ + c₂ + c₂ * c₃, by nlinarith, ?_⟩
  intro Λ Ω _ E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h' hlarge hrev
  have hβ := h.β_pos; have hw := h.fam.weight
  have hgoal : 0 ≤ goal₂ d β := by unfold goal₂; positivity
  obtain ⟨K, hK, hpow⟩ := h.pow
  have hN : u.m * u.n * u.Q = 2 ^ K * (u.n * u.Q) := by rw [hpow]; ring
  have hc₂₃ : 0 ≤ c₂ * c₃ := by positivity
  -- the splitting on one picture
  have hsplit : ∀ ω, μ ω ≠ 0 → |∑ x, ((E ω).dev (φ ω) 0 (u.m * u.n * u.Q) x +
      (E ω).dev (ψ ω) 0 (u.m * u.n * u.Q) x) * (φ' ω 0 x + ψ' ω 0 x)| ≤
      ∑ j ∈ Finset.range u.m, |∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
          (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
        (φ' ω ((u.m - 1 - j) * u.n * u.Q) x + ψ' ω ((u.m - 1 - j) * u.n * u.Q) x)| +
      ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
        |∑ x, devT (E ω) u (φ ω) (ψ ω) (2 ^ q * (2 * i)) (2 ^ q) x *
          devT (E' ω) u (φ' ω) (ψ' ω) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q) x| := by
    intro ω hω
    have hs := h.fam.side ω hω
    have hm0 : 0 < u.m := by rw [hpow]; positivity
    have hper : (E ω).Periodic (2 ^ K * (u.n * u.Q)) := hN ▸ h.periodic ω
    have hvan : ∀ l x, x ∉ (E ω).I → φ ω l x + ψ ω l x = 0 := fun l x hx => by
      rw [hs.vanish (h.smooth ω hω 0 hm0).supp l x hx, hs.vanish (h.point ω hω 0 hm0).supp l x hx,
        add_zero]
    have ht := (E ω).scalar_tree hper (fun l x => φ ω l x + ψ ω l x)
      (fun l x => φ' ω l x + ψ' ω l x) hvan
    simp only [Env.dev_sum, ← hN, ← hrev, Pi.add_apply] at ht
    rw [ht]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hpow]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      simp only [mul_assoc]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
      simp only [devT, Pi.add_apply, mul_assoc]
  have hnode : ∀ q ∈ Finset.range K, ∀ i ∈ Finset.range (2 ^ (K - 1 - q)), ∑ ω, μ ω *
      |∑ x, devT (E ω) u (φ ω) (ψ ω) (2 ^ q * (2 * i)) (2 ^ q) x *
        devT (E' ω) u (φ' ω) (ψ' ω) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q) x| ≤
      c₂ * nodeSize d β T u.ρ (2 ^ q) (2 ^ q * (2 * i))
        (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) := by
    intro q hq i hi
    have hq' := Finset.mem_range.1 hq
    have hi' := Finset.mem_range.1 hi
    have hK2 : 2 ^ K = 2 ^ q * (2 * 2 ^ (K - 1 - q)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hi'
    have hj' : 2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q = 2 ^ q * (2 * r) := by
      rw [hK2, hr, Nat.sub_sub]
      refine Nat.sub_eq_of_eq_add ?_
      ring
    rw [hj']
    have hplace : ∀ e : ℕ, 2 ^ q ≤ 2 ^ q * (2 * e) ∨ 2 ^ q * (2 * e) = 0 := by
      intro e
      rcases Nat.eq_zero_or_pos e with he | he
      · right; rw [he, mul_zero, mul_zero]
      · left; exact Nat.le_mul_of_pos_right _ (by omega)
    refine hcross Λ Ω E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h' (by linarith)
      (2 ^ q * (2 * i)) (2 ^ q) (2 ^ q * (2 * r)) Nat.one_le_two_pow ?_ (hplace i) (hplace r) ?_
    · rw [hpow, hK2, hr]; ring
    · rcases Nat.eq_zero_or_pos q with h5 | h5
      · left; rw [h5, pow_zero]
      · right; exact dvd_pow_self 2 (by omega)
  have ht := htree β T u.ρ K h.scale.β_ge h.scale.T_ge h.scale.T_le h.scale.ρ.1 h.T_le_ρ h.scale.ρ.2
    (by rw [← hpow]; exact h.length)
  have hs := hsingle Λ Ω E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h'
  calc _ ≤ ∑ ω, μ ω * (∑ j ∈ Finset.range u.m,
          |∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
              (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
            (φ' ω ((u.m - 1 - j) * u.n * u.Q) x + ψ' ω ((u.m - 1 - j) * u.n * u.Q) x)| +
        ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          |∑ x, devT (E ω) u (φ ω) (ψ ω) (2 ^ q * (2 * i)) (2 ^ q) x *
            devT (E' ω) u (φ' ω) (ψ' ω) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q) x|) :=
        h.fam.mono hsplit
    _ = ∑ j ∈ Finset.range u.m, ∑ ω, μ ω *
          |∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
              (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
            (φ' ω ((u.m - 1 - j) * u.n * u.Q) x + ψ' ω ((u.m - 1 - j) * u.n * u.Q) x)| +
        ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)), ∑ ω, μ ω *
          |∑ x, devT (E ω) u (φ ω) (ψ ω) (2 ^ q * (2 * i)) (2 ^ q) x *
            devT (E' ω) u (φ' ω) (ψ' ω) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) (2 ^ q) x| := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ ≤ c₁ * goal₂ d β + ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          c₂ * nodeSize d β T u.ρ (2 ^ q) (2 ^ q * (2 * i))
            (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) :=
        add_le_add hs (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun i hi => hnode q hq i hi)
    _ = c₁ * goal₂ d β + c₂ * ∑ q ∈ Finset.range K, ∑ i ∈ Finset.range (2 ^ (K - 1 - q)),
          nodeSize d β T u.ρ (2 ^ q) (2 ^ q * (2 * i)) (2 ^ K - 2 ^ q * (2 * i) - 2 * 2 ^ q) := by
        simp_rw [Finset.mul_sum]
    _ ≤ c₁ * goal₂ d β + c₂ * (c₃ * goal₂ d β) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by linarith))
    _ ≤ _ := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c₂) hgoal]

end HeisenbergDyson
