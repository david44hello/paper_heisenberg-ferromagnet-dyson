-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshEnv
public import HeisenbergDyson.EnvRev
public import HeisenbergDyson.RangeScheme

@[expose] public section

/-!
# The time mesh of a finite volume

One round of the mesh is a list of `Q` layers. Each layer joins two slots over a bond, at a rate
proportional to the coupling, or two slots of one site. The layers of the second kind are switched on
in one round of a period only, the seam; there their product is a uniform permutation at each site.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

/-- The product of the swaps `(u i, v i)`, `i < c`, that are chosen by the coins; the swap with the
smallest index acts first. -/
def prodSwaps {V : Type} (u v : ℕ → V) (coin : ℕ → Bool) : ℕ → Equiv.Perm V
  | 0 => 1
  | c + 1 => (if coin c then Equiv.swap (u c) (v c) else 1) * prodSwaps u v coin c

/-- The coins `i < c`, continued by `false`. -/
def extendCoins {c : ℕ} (coin : Fin c → Bool) (i : ℕ) : Bool := if h : i < c then coin ⟨i, h⟩ else false

variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}

/-- The permutations of the slots that keep every site. -/
def onsitePerms (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ)) :
    Finset (Equiv.Perm (Slots (B := B) Λ)) :=
  Finset.univ.filter fun π => ∀ x, (π x).1 = x.1

/-- **One round.** The layer `i < Q` joins two slots over a bond `v` with the weight `J v / w_site`, or
two slots of one site. Every pair of slots over a bond occurs once, at most `m₀` layers act on one
site alone, and with the probabilities `σ` the layers of the second kind give a uniform permutation of
the slots of each site. -/
structure Round (C : FiniteRangeCoupling d) (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ)
    (Q m₀ : ℕ) : Prop where
  pos : 0 < Q
  ne : ∀ i, a i ≠ b i
  kind : ∀ i < Q,
    ((b i).1.val - (a i).1.val ∈ C.support ∧
      w i = C.J ((b i).1.val - (a i).1.val) / C.wSite ∧ σ i = 0) ∨
    ((a i).1 = (b i).1 ∧ w i = 0 ∧ 0 ≤ σ i ∧ σ i ≤ 1)
  once : ∀ j j' : Slots (B := B) Λ, j'.1.val - j.1.val ∈ C.support →
    ∃! i, i < Q ∧ (a i = j ∧ b i = j' ∨ a i = j' ∧ b i = j)
  few : ∀ u : Λ, ((Finset.range Q).filter fun i => (a i).1 = u ∧ (b i).1 = u).card ≤ m₀
  seam : ∀ F : Equiv.Perm (Slots (B := B) Λ) → ℝ,
    ∑ coin : Fin Q → Bool, (∏ i, if coin i then σ i else 1 - σ i) *
      F (prodSwaps a b (extendCoins coin) Q) =
        ((onsitePerms B Λ).card : ℝ)⁻¹ * ∑ π ∈ onsitePerms B Λ, F π

/-- The picture `E` runs through `N` equal rounds; a period has `R` rounds, and the seam lies in the
round `s` of each period. -/
def Follows (E : Env (Slots (B := B) Λ)) (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ)
    (Q R s N : ℕ) (δ : ℝ) : Prop :=
  ∀ r < N, ∀ i < Q, E.a (r * Q + i) = a i ∧ E.b (r * Q + i) = b i ∧
    E.p (r * Q + i) = δ * w i / 2 + if r % R = s then σ i else 0

/-- The picture from the layer `j` on. -/
def Env.shift {V : Type} (E : Env V) (j : ℕ) : Env V where
  a l := E.a (j + l)
  b l := E.b (j + l)
  coin l := E.coin (j + l)
  p l := E.p (j + l)
  H l := E.H (j + l)
  I := E.I
  ne l := E.ne _
  unit l := E.unit _
  next l x := E.next (j + l) x

/-- **A round in which the bonds come first**, for a volume `Λ`. -/
structure Pattern (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (m₀ : ℕ) where
  a : ℕ → Slots (B := B) Λ
  b : ℕ → Slots (B := B) Λ
  w : ℕ → ℝ
  σ : ℕ → ℝ
  q : ℕ
  Q : ℕ
  round : Round C a b w σ Q m₀
  q_pos : 0 < q
  le : q ≤ Q
  first : ∀ i < Q, i < q ↔ (a i).1 ≠ (b i).1

namespace Pattern
variable {C : FiniteRangeCoupling d} {m₀ : ℕ} (P : Pattern C B Λ m₀)

/-- The mesh with `R` rounds has the times `0, ..., last R`. -/
def last (R : ℕ) : ℕ := R * P.Q - 1

/-- The first slot of the layer `t`. -/
def ma (R : ℕ) (t : Fin (P.last R + 1)) : Slots (B := B) Λ := P.a (t.val % P.Q)

/-- The second slot of the layer `t`. -/
def mb (R : ℕ) (t : Fin (P.last R + 1)) : Slots (B := B) Λ := P.b (t.val % P.Q)

/-- The rate of the layer `t`. The seam lies in the last round. -/
def rate (R : ℕ) (δ : ℝ) (t : Fin (P.last R + 1)) : ℝ :=
  δ * P.w (t.val % P.Q) / 2 + if t.val / P.Q = R - 1 then P.σ (t.val % P.Q) else 0

theorem w_unit {i : ℕ} (hi : i < P.Q) : 0 ≤ P.w i ∧ P.w i ≤ 1 := by
  rcases P.round.kind i hi with ⟨hv, hw, -⟩ | ⟨-, hw, -⟩
  · rw [hw, FiniteRangeCoupling.wSite]
    have h0 : 0 ≤ ∑ v ∈ C.support, C.J v := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
    exact ⟨div_nonneg (C.hJ_nonneg _) h0, div_le_one_of_le₀
      (Finset.single_le_sum (fun v _ => C.hJ_nonneg v) hv) h0⟩
  · rw [hw]
    exact ⟨le_rfl, zero_le_one⟩

theorem rate_unit (R : ℕ) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (t : Fin (P.last R + 1)) :
    0 ≤ P.rate R δ t ∧ P.rate R δ t ≤ 1 := by
  have hi : t.val % P.Q < P.Q := Nat.mod_lt _ P.round.pos
  obtain ⟨h0, h1⟩ := P.w_unit hi
  unfold rate
  rcases P.round.kind _ hi with ⟨-, -, hσ⟩ | ⟨-, hw, hσ0, hσ1⟩
  · rw [hσ, ite_self, add_zero]
    constructor <;> nlinarith [hδ.1, hδ.2]
  · rw [hw, mul_zero, zero_div, zero_add]
    split_ifs
    · exact ⟨hσ0, hσ1⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- The slots over the interior `D`. -/
def inside (B : Type) (Λ D : Finset (Fin d → ℤ)) : Set (Slots (B := B) Λ) := {x | x.1.val ∈ D}

/-- **The picture of the coins `base`**, from the time `0` on, with pins at all times outside `D` and
at the time `0` on the slots `i` and `F`. -/
def env (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 2) (D : Finset (Fin d → ℤ)) (i : Slots (B := B) Λ)
    (F : Finset (Slots (B := B) Λ)) (base : Fin (P.last R + 1) → Bool) : Env (Slots (B := B) Λ) :=
  meshEnv (P.ma R) (P.mb R) (fun _ => P.round.ne _) (P.rate R δ) (P.rate_unit R hδ) (inside B Λ D) 0
    (Field.pins (inside B Λ D) 0 i F) base

/-- The probability of the coins, for given additional pins. -/
def prob (R : ℕ) (δ : ℝ) (D : Finset (Fin d → ℤ)) (i : Slots (B := B) Λ)
    (F : Finset (Slots (B := B) Λ)) (base : Fin (P.last R + 1) → Bool) : ℝ :=
  Exposure.layerMass (finRotate (P.last R + 1)) (P.ma R) (P.mb R) (Field.pins (inside B Λ D) 0 i F)
    (P.rate R δ) base

end Pattern

end HeisenbergDyson
