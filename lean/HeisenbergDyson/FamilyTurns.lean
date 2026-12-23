-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FamilySide

@[expose] public section

/-!
# The two directions of the mesh picture

The picture of the mesh and the reversed picture of two periods run through equal rounds, are periodic
and have sparse exposed strands.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

/-! ### Periodic pictures -/

section Periodic

variable {V : Type} [Fintype V] {E : Env V} {p : ℕ}

theorem Env.periodic_of_shift (h : E.shift p = E) : E.Periodic p where
  T i n _ := by rw [← E.shift_T p i n, h]
  H l _ := congrArg (fun E' : Env V => E'.H l) h

theorem Env.periodic_rev (h : E.shift p = E) {N : ℕ} (hN : N = 2 * p) : (E.rev N).Periodic p where
  T i n hin := by
    have h1 : E.T (p + (p - i - n)) n = E.T (p - i - n) n := by rw [← E.shift_T p _ n, h]
    rw [E.rev_T (show p + i + n ≤ N by omega), E.rev_T (show i + n ≤ N by omega),
      show N - (p + i) - n = p - i - n by omega, show N - i - n = p + (p - i - n) by omega, h1]
  H l hl := by
    have h1 : E.H (p + (p - l)) = E.H (p - l) := congrArg (fun E' : Env V => E'.H (p - l)) h
    change E.H (N - (p + l)) = E.H (N - l)
    rw [show N - (p + l) = p - l by omega, show N - l = p + (p - l) by omega, h1]

end Periodic

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
  {m₀ : ℕ} (P : Pattern C B Λ m₀) {m n : ℕ} {δ e lam w₀ : ℝ}

/-- The loss of square norm in every quiet round of a list. -/
def QuietLoss {Λ : Finset (Fin d → ℤ)} (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
    (δ e : ℝ) : Prop :=
  ∀ (E' : Env (Slots (B := B) Λ)) (j : ℕ), E'.Quiet a b w Q δ j →
    ∀ v : Slots (B := B) Λ → ℝ, (∀ x, x ∉ E'.H j ∩ E'.I → v x = 0) →
      (∑ x, (E'.T j Q *ᵥ v) x ^ 2 ≤
        ∑ x, v x ^ 2 - δ * Env.form a b w Q (E'.H j) v + e * δ * ∑ x, v x ^ 2) ∧
      (∑ x, ((E'.T j Q)ᵀ *ᵥ v) x ^ 2 ≤
        ∑ x, v x ^ 2 - δ * Env.form a b w Q (E'.H j) v + e * δ * ∑ x, v x ^ 2)

section Turns

variable (hmn : 0 < m * n) (hδ : 0 ≤ δ ∧ δ ≤ 2) (D : Finset (Fin d → ℤ)) (i₀ : Slots (B := B) Λ)
  (F : Finset (Slots (B := B) Λ))
  (hpins : ∀ (l : ℕ) (J : Finset (Slots (B := B) Λ)), J.card ≤ 3 →
    ∑ base, P.prob (m * n) δ D i₀ F base *
      (if ∀ j ∈ J, j ∉ (P.env (m * n) δ hδ D i₀ F base).H l then (1 : ℝ) else 0) ≤ lam ^ J.card)

include hmn hpins

/-- **Forward in time.** -/
theorem Pattern.turn (hcov : CoversBonds C Λ P.a P.b P.w P.Q w₀)
    (hq : QuietLoss P.a P.b P.w P.Q δ e) :
    Turn C D (fun base => P.env (m * n) δ hδ D i₀ F base) P.a P.b P.w P.σ P.Q m₀ m n (m * n - 1) δ
      e lam w₀ (P.prob (m * n) δ D i₀ F) where
  round := P.round
  follows base := P.env_follows hδ D i₀ F base hmn _
  listed base l := P.env_listed hδ D i₀ F base l
  periodic base := Env.periodic_of_shift (P.env_shift hδ D i₀ F base hmn)
  inside _ := rfl
  covers := hcov
  pins := hpins
  energy := hq

/-- **Backward in time.** -/
theorem Pattern.turn_rev
    (hcov : CoversBonds C Λ (fun i => P.a (P.Q - 1 - i)) (fun i => P.b (P.Q - 1 - i))
      (fun i => P.w (P.Q - 1 - i)) P.Q w₀)
    (hq : QuietLoss (fun i => P.a (P.Q - 1 - i)) (fun i => P.b (P.Q - 1 - i))
      (fun i => P.w (P.Q - 1 - i)) P.Q δ e) :
    Turn C D (fun base => (P.env (m * n) δ hδ D i₀ F base).rev (2 * (m * n) * P.Q))
      (fun i => P.a (P.Q - 1 - i)) (fun i => P.b (P.Q - 1 - i)) (fun i => P.w (P.Q - 1 - i))
      (fun i => P.σ (P.Q - 1 - i)) P.Q m₀ m n 0 δ e lam w₀ (P.prob (m * n) δ D i₀ F) where
  round := P.round.rev
  follows base := Follows.rev P.round.pos hmn (P.env_follows hδ D i₀ F base hmn _)
  listed base l := by
    obtain ⟨j, hj, h1, h2⟩ := P.env_listed hδ D i₀ F base (2 * (m * n) * P.Q - 1 - l)
    have h3 : P.Q - 1 - (P.Q - 1 - j) = j := by omega
    exact ⟨P.Q - 1 - j, by omega, by rw [h3]; exact h1, by rw [h3]; exact h2⟩
  periodic base := Env.periodic_rev (P.env_shift hδ D i₀ F base hmn) (by ring)
  inside _ := rfl
  covers := hcov
  pins l J hJ := hpins (2 * (m * n) * P.Q - l) J hJ
  energy := hq

end Turns

end HeisenbergDyson
