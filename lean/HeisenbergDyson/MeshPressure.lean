-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LogIntegral
public import HeisenbergDyson.MeshFacts
public import HeisenbergDyson.PressureLimit
public import HeisenbergDyson.MeshPressureBonds
public import HeisenbergDyson.MeshPressureSeam
public import OAI.MathematicalPhysics.Heisenberg.MeshProduct
public import OAI.MathematicalPhysics.Heisenberg.ColorClockLimit

@[expose] public section

/-!
# The pinned color sum on fine meshes and the partition polynomial of the interior

On a fine mesh the logarithm of the pinned color sum of the volume `Λ` with the interior `D` differs
from the logarithm of the partition polynomial of `D` by at most a multiple of `β` times the number of
bonds between `D` and its complement.
-/

noncomputable section
open scoped Classical BigOperators Topology Fin.NatCast NNReal
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame HeisenbergDyson.LeeYang HeisenbergDyson.Main

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance meshPressureDecEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

namespace HeisenbergDyson

variable {d : ℕ}

/-- The number of bonds between `D` and its complement. -/
def surface (C : FiniteRangeCoupling d) (D : Finset (Fin d → ℤ)) : ℕ :=
  ((D ×ˢ C.support).filter fun e => e.1 + e.2 ∉ D).card

private lemma surface_empty (C : FiniteRangeCoupling d) :
    surface C ∅ = 0 := by
  simp [surface]

/-! ### Elementary color-sum bounds -/

private lemma colorSum_nonneg {V : Type} [Fintype V] {N : ℕ}
    (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (E : Set (Fin (N + 1) × V)) {z : ℝ} (hz : 0 ≤ z)
    (Q : (Fin (N + 1) × V → Bool) → Prop) :
    0 ≤ Field.colorSum π t₀ E z Q := by
  unfold Field.colorSum
  apply Finset.sum_nonneg
  intro σ _
  split_ifs <;> positivity

private lemma colorSum_antitone_pins {V : Type} [Fintype V] {N : ℕ}
    (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    {E F : Set (Fin (N + 1) × V)} (hEF : E ⊆ F)
    {z : ℝ} (hz : 0 ≤ z) (Q : (Fin (N + 1) × V → Bool) → Prop) :
    Field.colorSum π t₀ F z Q ≤ Field.colorSum π t₀ E z Q := by
  unfold Field.colorSum
  apply Finset.sum_le_sum
  intro σ _
  by_cases hF : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ F, σ x = true) ∧ Q σ
  · have hE : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ E, σ x = true) ∧ Q σ :=
      ⟨hF.1, (fun x hx => hF.2.1 x (hEF hx)), hF.2.2⟩
    simp only [if_pos hF, if_pos hE, le_refl]
  · rw [if_neg hF]
    split_ifs <;> positivity

private lemma colorSum_all_pins {V : Type} [Fintype V] {N : ℕ}
    (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1)) (z : ℝ) :
    Field.colorSum π t₀ Set.univ z (fun _ => True) = 1 := by
  unfold Field.colorSum
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp
  · intro σ _ hσ
    have hnot :
        ¬ ((∀ x, σ (π x) = σ x) ∧
          (∀ x ∈ (Set.univ : Set (Fin (N + 1) × V)), σ x = true) ∧ True) := by
      intro h
      apply hσ
      funext x
      exact h.2.1 x (Set.mem_univ x)
    exact if_neg hnot
  · simp

private lemma one_le_colorSum {V : Type} [Fintype V] {N : ℕ}
    (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (E : Set (Fin (N + 1) × V)) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ Field.colorSum π t₀ E z (fun _ => True) := by
  calc
    1 = Field.colorSum π t₀ Set.univ z (fun _ => True) :=
      (colorSum_all_pins π t₀ z).symm
    _ ≤ Field.colorSum π t₀ E z (fun _ => True) :=
      colorSum_antitone_pins π t₀ (Set.subset_univ E) hz (fun _ => True)

private lemma bernoulli_weight_nonneg {T : Type} [Fintype T]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (c : T → Bool) :
    0 ≤ Bernoulli.weight p c := by
  unfold Bernoulli.weight
  apply Finset.prod_nonneg
  intro t _
  split_ifs
  · exact (hp t).1
  · exact sub_nonneg.mpr (hp t).2

private lemma bernoulli_weight_sum_one {T : Type} [Fintype T]
    (p : T → ℝ) :
    ∑ c, Bernoulli.weight p c = 1 := by
  let f : T → Bool → ℝ := fun t b => if b then p t else 1 - p t
  have h := Fintype.prod_sum f
  calc
    ∑ c, Bernoulli.weight p c = ∑ c : T → Bool, ∏ t, f t (c t) := by
      refine Finset.sum_congr ?_ ?_
      · ext c
        simp only [Finset.mem_univ]
      · intro c _
        rfl
    _ = ∏ t, ∑ b : Bool, f t b := h.symm
    _ = 1 := by
      apply Finset.prod_eq_one
      intro t _
      simp only [f, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      ring

private lemma pinnedSum_mono_inside {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ c, 0 ≤ Bernoulli.weight p c) {I J : Set V} (hIJ : I ⊆ J)
    (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) :
    Field.pinnedSum a b p I t₀ z ≤ Field.pinnedSum a b p J t₀ z := by
  unfold Field.pinnedSum
  apply Finset.sum_le_sum
  intro c _
  refine mul_le_mul_of_nonneg_left ?_ (hp c)
  refine colorSum_antitone_pins (Field.picture a b c) t₀ ?_ hz (fun _ => True)
  intro x hx hxi
  exact hx (hIJ hxi)

private lemma pinnedSum_empty {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (t₀ : Fin (N + 1)) (z : ℝ) :
    Field.pinnedSum a b p ∅ t₀ z = 1 := by
  have hpins :
      {x : Fin (N + 1) × V | x.2 ∉ (∅ : Set V)} = Set.univ := by
    ext x
    simp
  unfold Field.pinnedSum
  calc
    _ = ∑ c : Fin (N + 1) → Bool, Bernoulli.weight p c := by
      refine Finset.sum_congr ?_ ?_
      · ext c
        simp only [Finset.mem_univ]
      · intro c _
        simp only [hpins, colorSum_all_pins, mul_one]
    _ = 1 := bernoulli_weight_sum_one p

private lemma pinnedSum_pos {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V)
    (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) :
    0 < Field.pinnedSum a b p I t₀ z := by
  exact lt_of_lt_of_le zero_lt_one (Field.one_le_pinnedSum a b p hp I t₀ hz)

private lemma log_pinnedSum_nonneg {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V)
    (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ Real.log (Field.pinnedSum a b p I t₀ z) := by
  exact Real.log_nonneg (Field.one_le_pinnedSum a b p hp I t₀ hz)

private lemma log_pinnedSum_mono_inside {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) {I J : Set V} (hIJ : I ⊆ J)
    (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) :
    Real.log (Field.pinnedSum a b p I t₀ z) ≤
      Real.log (Field.pinnedSum a b p J t₀ z) := by
  apply Real.log_le_log (pinnedSum_pos a b p hp I t₀ hz)
  exact pinnedSum_mono_inside a b p (bernoulli_weight_nonneg p hp) hIJ t₀ hz

/-! ### The spacetime trace representation -/

private lemma trace_mul_diagonal_test {V : Type} [Fintype V]
    (M : Matrix V V ℝ) (f : V → ℝ) :
    Matrix.trace (M * Matrix.diagonal f) = ∑ v, M v v * f v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

set_option maxHeartbeats 800000 in
private lemma pinned_colorSum_trace {V : Type} [Fintype V] {N : ℕ}
    (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (E : Set (Fin (N + 1) × V)) (z : ℝ) :
    Field.colorSum π t₀ E z (fun _ => True) =
      Matrix.trace (SlotColor.matrix π *
        Matrix.diagonal (fun σ : Fin (N + 1) × V → Bool =>
          if ∀ x ∈ E, σ x = true then
            z ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card else 0)) := by
  rw [SlotColor.trace_diagonal]
  unfold Field.colorSum
  refine Finset.sum_congr ?_ ?_
  · ext σ
    simp only [Finset.mem_univ]
  · intro σ _
    by_cases h : ∀ x, σ (π x) = σ x
    · simp only [h, implies_true, true_and, and_true, ite_true]
    · simp only [h, false_and, and_true, ite_false]

set_option maxHeartbeats 800000 in
private lemma unpinned_colorSum_trace {V : Type} [Fintype V] {N : ℕ}
    (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1)) (z : ℝ) :
    Field.colorSum π t₀ {x | x.2 ∉ (Set.univ : Set V)} z (fun _ => True) =
      Matrix.trace (SlotColor.matrix π *
        Matrix.diagonal (fun σ : Fin (N + 1) × V → Bool =>
          z ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card)) := by
  rw [SlotColor.trace_diagonal]
  unfold Field.colorSum
  refine Finset.sum_congr ?_ ?_
  · ext σ
    simp only [Finset.mem_univ]
  · intro σ _
    simp only [Set.mem_setOf_eq, Set.mem_univ, not_true_eq_false,
      false_implies, implies_true, and_true]

private lemma pinnedSum_univ_trace {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (t₀ : Fin (N + 1)) (z : ℝ) :
    Field.pinnedSum a b p Set.univ t₀ z =
      ∑ c, Bernoulli.weight p c *
        Matrix.trace (SlotColor.matrix (Field.picture a b c) *
          Matrix.diagonal (fun σ : Fin (N + 1) × V → Bool =>
            z ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card)) := by
  unfold Field.pinnedSum
  refine Finset.sum_congr ?_ ?_
  · ext c
    simp only [Finset.mem_univ]
  · intro c _
    exact congrArg (fun x : ℝ => Bernoulli.weight p c * x)
      (unpinned_colorSum_trace (Field.picture a b c) t₀ z)

section SerialTrace

attribute [local irreducible] SlotColor.matrix Matrix.trace Matrix.diagonal Serial.product

set_option maxHeartbeats 800000 in
/-- The supplied mesh trace identity, expressed using `Field.pinnedSum`. -/
private lemma color_trace_serial {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (z : ℝ) :
    Field.pinnedSum a b p Set.univ 0 z =
      ∑ σ : V → Bool,
        (Serial.product (N + 1) (fun j => Surface.colorCoin (a j) (b j) (p j))) σ σ *
          z ^ (Finset.univ.filter fun v => σ v = false).card := by
  calc
    _ = Matrix.trace
        (Serial.product (N + 1) (fun j => Surface.colorCoin (a j) (b j) (p j)) *
          Matrix.diagonal (fun σ : V → Bool =>
            z ^ (Finset.univ.filter fun v => σ v = false).card)) := by
      have h := Surface.mesh_trace_product N a b p
        (fun σ => z ^ (Finset.univ.filter fun v => σ v = false).card)
      rw [pinnedSum_univ_trace]
      refine Eq.trans ?_ h
      refine Finset.sum_congr ?_ ?_
      · ext c
        simp only [Finset.mem_univ]
      · intro c _
        refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
        · rfl
        · refine congrArg Matrix.trace ?_
          refine congrArg₂
            (fun A B : Matrix (Fin (N + 1) × V → Bool)
              (Fin (N + 1) × V → Bool) ℝ => A * B) ?_ ?_
          · refine congrArg SlotColor.matrix ?_
            first
            | rfl
            | (ext x; rfl)
          · apply congrArg Matrix.diagonal
            funext σ
            apply congrArg (fun n : ℕ => z ^ n)
            apply congrArg Finset.card
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

end SerialTrace

/-- The remaining clock normalization needed to convert the serial product to the stated prefix. -/
private lemma rotate_zero_clock (N : ℕ) (j : Fin (N + 1)) :
    (finRotate (N + 1) ^ j.val) 0 = j := by
  have hpow (k : ℕ) :
      (finRotate (N + 1) ^ k) (0 : Fin (N + 1)) = (k : Fin (N + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
      simp only [Nat.cast_add, Nat.cast_one]
  rw [hpow]
  apply Fin.ext
  change j.val % (N + 1) = j.val
  exact Nat.mod_eq_of_lt j.isLt

/-- Without pins the color sum is a trace of the product of the layers. -/
theorem color_trace {V : Type} [Fintype V] {N : ℕ} (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (z : ℝ) : Field.pinnedSum a b p Set.univ 0 z =
      ∑ σ : V → Bool, (MeshPair.prefixMatrix (fun l => Surface.colorCoin
        (a ((finRotate (N + 1) ^ l) 0)) (b ((finRotate (N + 1) ^ l) 0))
          (p ((finRotate (N + 1) ^ l) 0))) (N + 1)) σ σ *
        z ^ (Finset.univ.filter fun v => σ v = false).card := by
  rw [color_trace_serial, Serial.prefix_product]
  simp only [rotate_zero_clock]

/-! ### Unequal nonnegative clock rates -/

section WeightedClocks

open OAI.Heisenberg.ExchangeMatrix
open scoped Matrix.Norms.Operator

variable {V : Type} [Fintype V]

private def weightedColorClocks (a b : ℕ → V) (r : ℕ → ℝ≥0) :
    ℕ → List (Clock (V → Bool))
  | 0 => []
  | n + 1 =>
      (r n, SlotColor.permute (Equiv.swap (a n) (b n))) ::
        weightedColorClocks a b r n

private lemma weighted_color_prefix (a b : ℕ → V) (r : ℕ → ℝ≥0)
    (q : ℕ) (δ : ℝ) :
    MeshPair.prefixMatrix
        (fun j => Surface.colorCoin (a j) (b j) ((r j : ℝ) * δ)) q =
      linearMesh (weightedColorClocks a b r q) δ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [MeshPair.prefixMatrix, ih, weightedColorClocks, linearMesh]
    rfl

private lemma weighted_color_generator (a b : ℕ → V) (r : ℕ → ℝ≥0)
    (q : ℕ) :
    clockGenerator (weightedColorClocks a b r q) =
      ∑ j ∈ Finset.range q,
        (r j : ℝ) • (SlotColor.matrix (Equiv.swap (a j) (b j)) - 1) := by
  induction q with
  | zero => simp [weightedColorClocks, clockGenerator]
  | succ q ih =>
    rw [weightedColorClocks, clockGenerator, ih, Finset.sum_range_succ]
    rw [Surface.color_matrix_permutation]
    exact add_comm _ _

lemma weighted_color_clock_limit (a b : ℕ → V) (r : ℕ → ℝ≥0)
    (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun n : ℕ =>
        (MeshPair.prefixMatrix
          (fun j => Surface.colorCoin (a j) (b j)
            ((r j : ℝ) * (t / (n + 1 : ℝ)))) q) ^ (n + 1))
      Filter.atTop
      (𝓝 (NormedSpace.exp
        (t • ∑ j ∈ Finset.range q,
          (r j : ℝ) • (SlotColor.matrix (Equiv.swap (a j) (b j)) - 1)))) := by
  simp_rw [weighted_color_prefix]
  rw [← weighted_color_generator]
  exact linear_mesh_converges _ _ ht

end WeightedClocks

/-! ### Bond and crossing layers -/

private lemma pattern_bond_kind {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) {i : ℕ} (hi : i < P.q) :
    (P.b i).1.val - (P.a i).1.val ∈ C.support ∧
      P.w i = C.J ((P.b i).1.val - (P.a i).1.val) / C.wSite ∧
      P.σ i = 0 := by
  have hiQ : i < P.Q := lt_of_lt_of_le hi P.le
  have hne : (P.a i).1 ≠ (P.b i).1 := (P.first i hiQ).mp hi
  rcases P.round.kind i hiQ with hbond | hsite
  · exact hbond
  · exact (hne hsite.1).elim

private lemma pattern_rate_of_bond {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (R : ℕ) (δ : ℝ)
    {t : Fin (P.last R + 1)} (ht : t.val % P.Q < P.q) :
    P.rate R δ t = δ * P.w (t.val % P.Q) / 2 := by
  have hσ := (pattern_bond_kind P ht).2.2
  simp only [Pattern.rate, hσ, ite_self, add_zero]

private lemma pattern_crossing_is_bond {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ))
    {i : ℕ} (hi : i < P.Q)
    (hcross : ¬ ((P.a i).1.val ∈ D ↔ (P.b i).1.val ∈ D)) :
    i < P.q := by
  apply (P.first i hi).mpr
  intro hab
  apply hcross
  rw [hab]

private lemma pattern_rate_of_crossing {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) (R : ℕ) (δ : ℝ)
    {t : Fin (P.last R + 1)}
    (hcross : ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)) :
    P.rate R δ t = δ * P.w (t.val % P.Q) / 2 := by
  apply pattern_rate_of_bond P R δ
  apply pattern_crossing_is_bond P D (Nat.mod_lt _ P.round.pos)
  exact hcross

private lemma pattern_onsite_sites {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) {i : ℕ} (hi : i < P.Q) (hqi : P.q ≤ i) :
    (P.a i).1 = (P.b i).1 := by
  by_contra hne
  exact (not_lt_of_ge hqi) ((P.first i hi).mpr hne)

private lemma pattern_crossing_rate_bounds {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) (R : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) {t : Fin (P.last R + 1)}
    (hcross : ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)) :
    0 ≤ P.rate R δ t ∧ P.rate R δ t ≤ δ / 2 := by
  rw [pattern_rate_of_crossing P D R δ hcross]
  have hw := P.w_unit (Nat.mod_lt t.val P.round.pos)
  constructor
  · exact div_nonneg (mul_nonneg hδ hw.1) (by norm_num)
  · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw.2 hδ

/-! ### The numerical cost of suppressing crossing coins -/

private lemma exp_neg_two_mul_le_one_sub {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-2 * p) ≤ 1 - p := by
  have hpos : 0 < 1 - p := by linarith
  have hquad : 0 ≤ p * (1 - 2 * p) :=
    mul_nonneg hp (by linarith)
  have hinv : (1 - p)⁻¹ ≤ 1 + 2 * p := by
    rw [← one_div]
    apply (div_le_iff₀ hpos).2
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hbound : -2 * p ≤ Real.log (1 - p) := by
    linarith
  calc
    Real.exp (-2 * p) ≤ Real.exp (Real.log (1 - p)) :=
      Real.exp_le_exp.mpr hbound
    _ = 1 - p := Real.exp_log hpos

private lemma exp_neg_two_sum_le_prod_one_sub {ι : Type*}
    (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, p i) ≤ ∏ i ∈ s, (1 - p i) := by
  classical
  revert hp
  induction s using Finset.induction_on with
  | empty =>
    intro hp
    simp
  | @insert i s hi ih =>
    intro hp
    have hpi := hp i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, mul_add, Real.exp_add]
    exact mul_le_mul
      (exp_neg_two_mul_le_one_sub hpi.1 hpi.2) hs
      (Real.exp_pos _).le (by linarith [hpi.2])

private lemma pattern_crossing_survival {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) (R : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {t : Fin (P.last R + 1)}
    (hcross : ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)) :
    Real.exp (-2 * P.rate R δ t) ≤ 1 - P.rate R δ t := by
  have hr := pattern_crossing_rate_bounds P D R hδ hcross
  apply exp_neg_two_mul_le_one_sub hr.1
  linarith [hr.2]

/-- A bound on the total crossing rate bounds the cost of suppressing all crossing coins. -/
private lemma pattern_crossing_product_lower {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) (R : ℕ)
    {δ A : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : 2 * (∑ t ∈ Finset.univ.filter
      (fun t : Fin (P.last R + 1) =>
        ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)),
      P.rate R δ t) ≤ A) :
    Real.exp (-A) ≤ ∏ t ∈ Finset.univ.filter
      (fun t : Fin (P.last R + 1) =>
        ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)),
      (1 - P.rate R δ t) := by
  calc
    Real.exp (-A) ≤ Real.exp (-2 * (∑ t ∈ Finset.univ.filter
        (fun t : Fin (P.last R + 1) =>
          ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)),
        P.rate R δ t)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      apply exp_neg_two_sum_le_prod_one_sub
      intro t ht
      have hcross := (Finset.mem_filter.mp ht).2
      have hr := pattern_crossing_rate_bounds P D R hδ hcross
      exact ⟨hr.1, by linarith [hr.2]⟩

/-! ### Passing an exponential sandwich to logarithmic pressure bounds -/

private lemma logPoly_empty {S : Type} (ℓ : ℕ) (c : S → S → ℝ≥0)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    logPoly ℓ c z ∅ = 0 := by
  apply le_antisymm
  · simpa using HeisenbergDyson.LeeYang.logPoly_le ℓ c hz hz1 (∅ : Finset S)
  · exact HeisenbergDyson.LeeYang.logPoly_nonneg ℓ c hz.le ∅

private lemma pattern_log_pinnedSum_empty {C : FiniteRangeCoupling d}
    {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (R : ℕ) (δ z : ℝ) :
    Real.log (Field.pinnedSum (P.ma R) (P.mb R) (P.rate R δ)
      (Pattern.inside B Λ ∅) 0 z) = 0 := by
  have hi : Pattern.inside B Λ ∅ = (∅ : Set (Slots (B := B) Λ)) := by
    ext x
    simp [Pattern.inside]
  rw [hi, pinnedSum_empty, Real.log_one]

private lemma log_sandwich_of_exp {X Z A : ℝ} (hZ : 0 < Z)
    (hlo : Real.exp (-A) * Z ≤ X) (hhi : X ≤ Z) :
    Real.log Z - A ≤ Real.log X ∧ Real.log X ≤ Real.log Z := by
  have hprod : 0 < Real.exp (-A) * Z := mul_pos (Real.exp_pos _) hZ
  have hX : 0 < X := hprod.trans_le hlo
  constructor
  · calc
      Real.log Z - A = Real.log (Real.exp (-A) * Z) := by
        rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hZ), Real.log_exp]
        ring
      _ ≤ Real.log X := Real.log_le_log hprod hlo
  · exact Real.log_le_log hX hhi

private lemma pressure_bounds_of_log_error {X Z L A ε : ℝ}
    (hsand : Real.log Z - A ≤ Real.log X ∧ Real.log X ≤ Real.log Z)
    (herr : |Real.log Z - L| ≤ ε) :
    Real.log X ≤ L + ε ∧ L - A - ε ≤ Real.log X := by
  rcases abs_le.mp herr with ⟨hlo, hhi⟩
  constructor <;> linarith [hsand.1, hsand.2]

private lemma eventually_log_error (Z : ℕ → ℝ) (L : ℝ)
    (hZ : Filter.Tendsto Z Filter.atTop (𝓝 L)) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in Filter.atTop, |Real.log (Z R) - Real.log L| ≤ ε := by
  have hlog : Filter.Tendsto (fun R => Real.log (Z R)) Filter.atTop
      (𝓝 (Real.log L)) :=
    (Real.continuousAt_log (ne_of_gt hL)).tendsto.comp hZ
  filter_upwards [(Metric.tendsto_nhds.mp hlog) ε hε] with R hR
  exact le_of_lt (by simpa only [Real.dist_eq] using hR)

private lemma eventually_pressure_bounds (X Z : ℕ → ℝ) (L A : ℝ)
    (hZ : Filter.Tendsto Z Filter.atTop (𝓝 L)) (hL : 0 < L)
    (hpos : ∀ᶠ R : ℕ in Filter.atTop, 0 < Z R)
    (hsand : ∀ᶠ R : ℕ in Filter.atTop,
      Real.exp (-A) * Z R ≤ X R ∧ X R ≤ Z R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in Filter.atTop,
      Real.log (X R) ≤ Real.log L + ε ∧
        Real.log L - A - ε ≤ Real.log (X R) := by
  filter_upwards [hpos, hsand, eventually_log_error Z L hZ hL hε]
    with R hZR hSR hER
  exact pressure_bounds_of_log_error
    (log_sandwich_of_exp hZR hSR.1 hSR.2) hER

private lemma pattern_pressure_of_sandwich
    (C : FiniteRangeCoupling d) {m₀ : ℕ}
    (Λ D : Finset (Fin d → ℤ)) (P : Pattern C (Fin C.S_twice) Λ m₀)
    (β z K : ℝ) (hz : 0 ≤ z) (Z : ℕ → ℝ)
    (hZ : Filter.Tendsto Z Filter.atTop
      (𝓝 (realPoly C.S_twice (fun x y : D => pairWeight C β x y) z)))
    (hpos : ∀ᶠ R : ℕ in Filter.atTop, 0 < Z R)
    (hsand : ∀ᶠ R : ℕ in Filter.atTop,
      Real.exp (-(K * β * surface C D)) * Z R ≤
        Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
          (Pattern.inside (Fin C.S_twice) Λ D) 0 z ∧
      Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
        (Pattern.inside (Fin C.S_twice) Λ D) 0 z ≤ Z R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in Filter.atTop,
      Real.log (Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
        (Pattern.inside (Fin C.S_twice) Λ D) 0 z) ≤
          logPoly C.S_twice (pairWeight C β) z D + ε ∧
      logPoly C.S_twice (pairWeight C β) z D - K * β * surface C D - ε ≤
        Real.log (Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
          (Pattern.inside (Fin C.S_twice) Λ D) 0 z) := by
  exact eventually_pressure_bounds
    (fun R => Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
      (Pattern.inside (Fin C.S_twice) Λ D) 0 z)
    Z (realPoly C.S_twice (fun x y : D => pairWeight C β x y) z)
    (K * β * surface C D) hZ
    (realPoly_pos C.S_twice (fun x y : D => pairWeight C β x y) hz)
    hpos hsand hε

/-! ### The inner layers and the partition polynomial -/

/-- The slot trace of the exchange semigroup is the partition polynomial. -/
private lemma slot_trace_realPoly {X : Type} [Fintype X] (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℝ) :
    ∑ s : X × Fin ℓ → Bool, (Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c)) s s *
      z ^ (Finset.univ.filter fun w => s w = false).card = realPoly ℓ c z := by
  have h := fugacityTrace_eq_spin ℓ c (z : ℂ)
  have h1 : fugacityTrace (Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c)) (z : ℂ) =
      ((∑ s : X × Fin ℓ → Bool, (Surface.colorSymmetrizer X ℓ *
        NormedSpace.exp (slotExchange ℓ c)) s s *
          z ^ (Finset.univ.filter fun w => s w = false).card : ℝ) : ℂ) := by
    unfold fugacityTrace down
    push_cast
    congr!
  refine Complex.ofReal_injective (h1.symm.trans (h.trans ?_))
  unfold realPoly
  push_cast
  congr!

private lemma trace_mul_diagonal {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (f : V → ℝ) :
    Matrix.trace (M * Matrix.diagonal f) = ∑ v, M v v * f v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

open scoped Matrix.Norms.Operator in
lemma trace_limit {V : Type} [Fintype V] [DecidableEq V] (S E T : Matrix V V ℝ)
    {A : ℕ → Matrix V V ℝ} (hA : Filter.Tendsto A Filter.atTop (𝓝 E)) :
    Filter.Tendsto (fun n => Matrix.trace (S * A n * T)) Filter.atTop
      (𝓝 (Matrix.trace (S * E * T))) :=
  Surface.trace_tendsto ((tendsto_const_nhds.mul hA).mul_const T)

/-- The sum of the inner layers of the mesh with `R` rounds. -/
private def meshInner {C : FiniteRangeCoupling d} {m₀ ℓ : ℕ} {Λ D : Finset (Fin d → ℤ)}
    (P : Pattern C (Fin ℓ) Λ m₀) (hD : D ⊆ Λ) (w₀ : Slots (B := Fin ℓ) D) (β z : ℝ) (R : ℕ) : ℝ :=
  Compress.innerSum (Compress.incl (Fin ℓ) hD) w₀ (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R)) z

/-- The inner layers are the symmetrizer times the power of the product of the inner bonds. -/
private lemma meshInner_succ {C : FiniteRangeCoupling d} {m₀ ℓ : ℕ} {Λ D : Finset (Fin d → ℤ)}
    (P : Pattern C (Fin ℓ) Λ m₀) (hD : D ⊆ Λ) (w₀ : Slots (B := Fin ℓ) D) (β z : ℝ) (k : ℕ) :
    meshInner P hD w₀ β z (k + 1) =
      Matrix.trace (Surface.colorSymmetrizer D ℓ * (MeshPair.prefixMatrix (fun j => Surface.colorCoin
          (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).1
          (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).2
          (((C.wSite * P.w j / 2).toNNReal : ℝ) * (β / (k + 1 : ℝ)))) P.q) ^ (k + 1) *
        Matrix.diagonal (fun s : Slots (B := Fin ℓ) D → Bool =>
          z ^ (Finset.univ.filter fun w => s w = false).card)) := by
  have hQ : P.q + (P.Q - P.q) = P.Q := Nat.add_sub_cancel' P.le
  have hseam := Compress.seam_inner hD w₀ (q := P.q) (c := P.Q - P.q) (hQ.symm ▸ P.round)
    (fun i hi => (Compress.pattern_bond P hi).2.2)
    (fun i h1 h2 => (Compress.pattern_onsite P h1 (hQ ▸ h2)).1)
  have hbond : MeshPair.prefixMatrix (fun i => Compress.innerCoin (Compress.incl (Fin ℓ) hD) w₀
      (P.a i) (P.b i) (C.wSite * β / ((k + 1 : ℕ) : ℝ) * P.w i / 2)) P.q =
        MeshPair.prefixMatrix (fun j => Surface.colorCoin
          (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).1
          (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).2
          (((C.wSite * P.w j / 2).toNNReal : ℝ) * (β / (k + 1 : ℝ)))) P.q := by
    refine Serial.prefix_congr _ _ _ fun j hj => ?_
    have h0 : 0 ≤ C.wSite * P.w j / 2 :=
      div_nonneg (mul_nonneg (Compress.wSite_pos' P).le (P.w_unit (lt_of_lt_of_le hj P.le)).1)
        zero_le_two
    rw [Compress.innerCoin, Real.coe_toNNReal _ h0]
    congr 1
    push_cast
    ring
  rw [trace_mul_diagonal, meshInner, Compress.innerSum, Compress.pattern_product, hseam, hbond]

/-- **The limit of the inner layers** is the partition polynomial of the interior. -/
private lemma meshInner_tendsto {C : FiniteRangeCoupling d} {m₀ ℓ : ℕ} {Λ D : Finset (Fin d → ℤ)}
    (P : Pattern C (Fin ℓ) Λ m₀) (hD : D ⊆ Λ) (w₀ : Slots (B := Fin ℓ) D) {β : ℝ} (hβ : 0 < β)
    (z : ℝ) :
    Filter.Tendsto (meshInner P hD w₀ β z) Filter.atTop
      (𝓝 (realPoly ℓ (fun x y : D => pairWeight C β x y) z)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1, ← slot_trace_realPoly, ← trace_mul_diagonal]
  simp only [meshInner_succ]
  have h := weighted_color_clock_limit
    (fun j => (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).1)
    (fun j => (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).2)
    (fun j => (C.wSite * P.w j / 2).toNNReal) P.q hβ.le
  have hgen : β • ∑ j ∈ Finset.range P.q, (((C.wSite * P.w j / 2).toNNReal : ℝ≥0) : ℝ) •
      (SlotColor.matrix (Equiv.swap (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).1
        (Compress.innerPair (Compress.incl (Fin ℓ) hD) w₀ (P.a j) (P.b j)).2) - 1) =
      slotExchange ℓ fun x y : D => pairWeight C β x y := by
    rw [← Compress.inner_generator P hD w₀ hβ]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Real.coe_toNNReal]
    exact div_nonneg (mul_nonneg (Compress.wSite_pos' P).le
      (P.w_unit (lt_of_lt_of_le (Finset.mem_range.mp hj) P.le)).1) zero_le_two
  rw [hgen] at h
  exact trace_limit _ _ _ h

/-! ### The crossing layers -/

/-- Twice the total rate of the crossing layers is at most a multiple of the surface. -/
private lemma crossing_rate_total {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) (D : Finset (Fin d → ℤ)) {R : ℕ}
    (hR : 0 < R) {β : ℝ} (hβ : 0 < β) :
    2 * (∑ t ∈ Finset.univ.filter (fun t : Fin (P.last R + 1) =>
        ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)), P.rate R (C.wSite * β / R) t) ≤
      |C.wSite| * (Fintype.card B : ℝ) ^ 2 * β * surface C D := by
  have hw := Compress.wSite_pos' P
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hδ : 0 ≤ C.wSite * β / R := by positivity
  have h1 : (∑ t ∈ Finset.univ.filter (fun t : Fin (P.last R + 1) =>
      ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)), P.rate R (C.wSite * β / R) t) ≤
        ((Finset.univ.filter fun t : Fin (P.last R + 1) =>
          ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)).card : ℝ) * (C.wSite * β / R / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun t ht =>
      (pattern_crossing_rate_bounds P D R hδ (Finset.mem_filter.mp ht).2).2
  have h2 : ((Finset.univ.filter fun t : Fin (P.last R + 1) =>
      ¬ ((P.ma R t).1.val ∈ D ↔ (P.mb R t).1.val ∈ D)).card : ℝ) ≤
        R * (surface C D * (Fintype.card B : ℝ) ^ 2) := by
    have h := Compress.crossing_layers P D hR
    unfold surface
    exact_mod_cast h
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C.wSite * β / R)
  have h4 : R * (surface C D * (Fintype.card B : ℝ) ^ 2) * (C.wSite * β / R) =
      |C.wSite| * (Fintype.card B : ℝ) ^ 2 * β * surface C D := by
    rw [abs_of_pos hw]
    field_simp
  linarith

/-- **The sandwich on the mesh.** -/
private lemma mesh_sandwich {C : FiniteRangeCoupling d} {m₀ ℓ : ℕ} {Λ D : Finset (Fin d → ℤ)}
    (P : Pattern C (Fin ℓ) Λ m₀) (hD : D ⊆ Λ) (w₀ : Slots (B := Fin ℓ) D) {β z : ℝ} (hβ : 0 < β)
    (hz : 0 ≤ z) {R : ℕ} (hR : 0 < R) (hδ1 : C.wSite * β / R ≤ 1) :
    Real.exp (-(|C.wSite| * (ℓ : ℝ) ^ 2 * β * surface C D)) * meshInner P hD w₀ β z R ≤
        Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
          (Pattern.inside (Fin ℓ) Λ D) 0 z ∧
      Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
        (Pattern.inside (Fin ℓ) Λ D) 0 z ≤ meshInner P hD w₀ β z R := by
  have hw := Compress.wSite_pos' P
  have hδ : 0 ≤ C.wSite * β / R := by positivity
  have hp := P.rate_unit R ⟨hδ, hδ1.trans one_le_two⟩
  have h := Compress.pinnedSum_sandwich (Compress.incl_injective (Fin ℓ) hD) w₀ (P.ma R) (P.mb R)
    (P.rate R (C.wSite * β / R)) hp hz
  rw [Compress.range_incl, Compress.prod_factor] at h
  simp only [Compress.mem_range_incl] at h
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ ?_) h.1, h.2⟩
  · refine pattern_crossing_product_lower P D R hδ hδ1 ?_
    have h1 := crossing_rate_total P D hR hβ
    rwa [Fintype.card_fin] at h1
  · exact le_trans (pinnedSum_pos _ _ _ hp _ _ hz).le h.2

private lemma eventually_small_step (c : ℝ) :
    ∀ᶠ R : ℕ in Filter.atTop, 0 < R ∧ c / R ≤ 1 := by
  filter_upwards [Filter.eventually_ge_atTop (⌈c⌉₊ + 1)] with R hR
  have hR0 : 0 < R := lt_of_lt_of_le (Nat.succ_pos _) hR
  refine ⟨hR0, (div_le_one (Nat.cast_pos.mpr hR0)).mpr ((Nat.le_ceil c).trans ?_)⟩
  exact_mod_cast (Nat.le_succ _).trans hR

/-- **The pinned color sum on a fine mesh.** -/
theorem mesh_pressure (C : FiniteRangeCoupling d) (m₀ : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Λ D : Finset (Fin d → ℤ)) (P : Pattern C (Fin C.S_twice) Λ m₀) (β z ε : ℝ), D ⊆ Λ →
      (∀ x ∈ D, ∀ v ∈ C.support, x + v ∈ Λ) → 0 < β → 0 < z → z ≤ 1 → 0 < ε →
      ∀ᶠ R : ℕ in Filter.atTop,
        Real.log (Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
          (Pattern.inside (Fin C.S_twice) Λ D) 0 z) ≤ logPoly C.S_twice (pairWeight C β) z D + ε ∧
        logPoly C.S_twice (pairWeight C β) z D - K * β * surface C D - ε ≤
          Real.log (Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
            (Pattern.inside (Fin C.S_twice) Λ D) 0 z) := by
  refine ⟨|C.wSite| * (C.S_twice : ℝ) ^ 2,
    mul_nonneg (abs_nonneg _) (sq_nonneg _), ?_⟩
  intro Λ D P β z ε hD hframe hβ hz hz1 hε
  by_cases hEmpty : D = ∅
  · subst D
    apply Filter.Eventually.of_forall
    intro R
    simp only [pattern_log_pinnedSum_empty,
      logPoly_empty C.S_twice (pairWeight C β) hz hz1,
      surface_empty, Nat.cast_zero, mul_zero]
    constructor <;> linarith
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let w₀ : Slots (B := Fin C.S_twice) D := (⟨x, hx⟩, ⟨0, C.hS_pos⟩)
    have hsand : ∀ᶠ R : ℕ in Filter.atTop,
        Real.exp (-(|C.wSite| * (C.S_twice : ℝ) ^ 2 * β * surface C D)) * meshInner P hD w₀ β z R ≤
          Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
            (Pattern.inside (Fin C.S_twice) Λ D) 0 z ∧
        Field.pinnedSum (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
          (Pattern.inside (Fin C.S_twice) Λ D) 0 z ≤ meshInner P hD w₀ β z R := by
      filter_upwards [eventually_small_step (C.wSite * β)] with R hR
      exact mesh_sandwich P hD w₀ hβ hz.le hR.1 hR.2
    have hlim := meshInner_tendsto P hD w₀ hβ z
    exact pattern_pressure_of_sandwich C Λ D P β z _ hz.le (meshInner P hD w₀ β z) hlim
      (hlim.eventually (eventually_gt_nhds (realPoly_pos C.S_twice _ hz.le))) hsand hε

end HeisenbergDyson
