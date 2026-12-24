-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FieldIdentity
public import HeisenbergDyson.Env

@[expose] public section

/-!
# The picture of the time mesh as a sequence of layers

The layers of the periodic time mesh, read from the time `t₀` on, form a picture in the sense of
`Env`. Its transition matrix over one period is the period matrix of the field identity.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.Cycle
  OAI.Heisenberg.LayeredExchange

namespace HeisenbergDyson

variable {V : Type} [Fintype V] {N : ℕ}

/-- The time of the layer `l`, counted from `t₀`. -/
def tick (t₀ : Fin (N + 1)) (l : ℕ) : Fin (N + 1) := (finRotate (N + 1) ^ l) t₀

lemma tick_succ (t₀ : Fin (N + 1)) (l : ℕ) : tick t₀ (l + 1) = finRotate (N + 1) (tick t₀ l) := by
  unfold tick
  rw [pow_succ']
  rfl

/-- The picture of the coins `base` with the pins `P`, from the time `t₀` on, killed outside `I`. -/
def meshEnv (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (P : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) : Env V where
  a l := a (tick t₀ l)
  b l := b (tick t₀ l)
  coin l := base (tick t₀ l)
  p l := p (tick t₀ l)
  H l := holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) base P (tick t₀ l)
  I := I
  ne _ := hab _
  unit _ := hp _
  next l x := by
    rw [tick_succ]
    have h := holeCut_transport (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) base P
      (tick t₀ l) ((if base (tick t₀ l) then Equiv.swap (a (tick t₀ l)) (b (tick t₀ l)) else 1) x)
    cases hc : base (tick t₀ l)
    · simpa [hc] using h
    · simpa [hc] using h

section
variable (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
  (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (P : Set (Fin (N + 1) × V))
  (base : Fin (N + 1) → Bool)

theorem meshEnv_K (l : ℕ) : (meshEnv a b hab p hp I t₀ P base).K l =
    exposedStep (finRotate (N + 1)) a b base P I p (tick t₀ l) := by
  have hrev := layerRevealed_swap a b
    (MissingSet (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) base) P)
    (tick t₀ l) (hab _)
  unfold Env.K exposedStep
  simp only [meshEnv]
  rw [tick_succ]
  congr 1
  rw [hrev]
  simp only [holeCut, Set.mem_ofPred_eq, not_not]

/-- **The period matrix of the field identity** is the transition matrix of the picture over one
period. -/
theorem periodMatrix_eq (i : V) (F : Finset V) : Field.periodMatrix a b p I t₀ i F base =
    (meshEnv a b hab p hp I t₀ (Field.pins I t₀ i F) base).T 0 (N + 1) := by
  unfold Field.periodMatrix Env.T
  congr 1
  funext l
  rw [zero_add, meshEnv_K]
  rfl

/-- The picture is periodic. -/
theorem tick_period (l : ℕ) : tick t₀ (l + (N + 1)) = tick t₀ l := by
  unfold tick
  rw [pow_add]
  have h : finRotate (N + 1) ^ (N + 1) = 1 := by
    ext x
    have h1 : ∀ (n : ℕ), ((finRotate (N + 1) ^ n) x).val = (x.val + n) % (N + 1) := by
      intro n
      induction n with
      | zero => simp [Nat.mod_eq_of_lt x.isLt]
      | succ n ih =>
        have hlt := Nat.mod_lt (x.val + n) (Nat.succ_pos N)
        rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate, ← add_assoc, Nat.add_mod, ← ih]
        split_ifs with hlast
        · rw [hlast, Fin.val_last]
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · subst h0
            simp
          · rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1), Nat.mod_self]
        · have h2 : ((finRotate (N + 1) ^ n) x).val ≠ N := fun h3 => hlast (Fin.ext h3)
          have h4 := ((finRotate (N + 1) ^ n) x).isLt
          have h5 : 0 < N := by omega
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1), Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    rfl
  rw [h, mul_one]

end

end HeisenbergDyson
