-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FieldIdentity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The logarithm of the pinned color sum

The pinned color sum is a polynomial in the fugacity with nonnegative coefficients. Its logarithmic
derivative is the sum of the probabilities that a slot is `false`. This is the integrated form.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg

namespace HeisenbergDyson.Field

variable {V : Type} [Fintype V] {N : ℕ}

/-- The sum over the coins and over the colorings that are `true` at all times outside `I`. -/
def pinnedSum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (z : ℝ) : ℝ :=
  ∑ c, Bernoulli.weight p c * colorSum (picture a b c) t₀ {x | x.2 ∉ I} z fun _ => True

private lemma bernoulli_weight_nonneg (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    (c : Fin (N + 1) → Bool) : 0 ≤ Bernoulli.weight p c := by
  unfold Bernoulli.weight
  refine Finset.prod_nonneg fun t _ => ?_
  split_ifs
  · exact (hp t).1
  · linarith [(hp t).2]

private lemma bernoulli_weight_sum (p : Fin (N + 1) → ℝ) :
    ∑ c : Fin (N + 1) → Bool, Bernoulli.weight p c = 1 := by
  have h : ∑ c : Fin (N + 1) → Bool, Bernoulli.weight p c =
      ∑ c : Fin (N + 1) → Bool, ∏ t : Fin (N + 1), if c t then p t else 1 - p t := by
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold Bernoulli.weight
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs <;> rfl
  rw [h, ← Fintype.prod_sum (fun (t : Fin (N + 1)) (b : Bool) => if b then p t else 1 - p t)]
  refine Finset.prod_eq_one fun t _ => ?_
  have h1 : (∑ b : Bool, if b then p t else 1 - p t) = p t + (1 - p t) := by
    simp [Fintype.sum_bool]
  rw [h1]
  ring

private lemma colorSum_nonneg (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (D : Set (Fin (N + 1) × V)) {z : ℝ} (hz : 0 ≤ z) (Q : (Fin (N + 1) × V → Bool) → Prop) :
    0 ≤ colorSum π t₀ D z Q := by
  unfold colorSum
  refine Finset.sum_nonneg fun σ _ => ?_
  split_ifs
  · exact pow_nonneg hz _
  · exact le_rfl

private lemma one_le_colorSum (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (D : Set (Fin (N + 1) × V)) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ colorSum π t₀ D z fun _ => True := by
  unfold colorSum
  refine le_trans ?_ (Finset.single_le_sum (fun σ _ => ?_) (Finset.mem_univ (fun _ => true)))
  · simp
  · split_ifs
    · exact pow_nonneg hz _
    · exact le_rfl

theorem one_le_pinnedSum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ pinnedSum a b p I t₀ z := by
  unfold pinnedSum
  calc
    (1 : ℝ) = ∑ c : Fin (N + 1) → Bool, Bernoulli.weight p c * 1 := by
      simp [bernoulli_weight_sum]
    _ ≤ ∑ c : Fin (N + 1) → Bool,
        Bernoulli.weight p c * colorSum (picture a b c) t₀ {x | x.2 ∉ I} z fun _ => True := by
      refine Finset.sum_le_sum fun c _ => ?_
      exact mul_le_mul_of_nonneg_left (one_le_colorSum _ _ _ hz) (bernoulli_weight_nonneg p hp c)

theorem downProbability_nonneg (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) (i : V) :
    0 ≤ downProbability a b p I t₀ z i := by
  unfold downProbability
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (bernoulli_weight_nonneg p hp c) (colorSum_nonneg _ _ _ hz _)
  · exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (bernoulli_weight_nonneg p hp c) (colorSum_nonneg _ _ _ hz _)

theorem downProbability_outside (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (z : ℝ) {i : V} (hi : i ∉ I) : downProbability a b p I t₀ z i = 0 := by
  unfold downProbability
  have hnum : ∀ c, colorSum (picture a b c) t₀ {x | x.2 ∉ I} z (fun σ => σ (t₀, i) = false) = 0 := by
    intro c
    unfold colorSum
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    rintro ⟨_, hpin, hfalse⟩
    have htrue : σ (t₀, i) = true := hpin (t₀, i) hi
    rw [htrue] at hfalse
    cases hfalse
  simp [hnum]

private lemma layerPartition_nonneg (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) :
    0 ≤ Exposure.layerPartition (finRotate (N + 1)) a b P p := by
  linarith [Exposure.layerPartition_one_le (finRotate (N + 1)) a b P p hp]

private lemma layerMass_nonneg (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (base : Fin (N + 1) → Bool) :
    0 ≤ Exposure.layerMass (finRotate (N + 1)) a b P p base :=
  Exposure.layerMass_nonneg (finRotate (N + 1)) a b P p hp base

private lemma sum_eq_of_fintype {α : Type*} {i₁ i₂ : Fintype α} (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = @Finset.sum α ℝ _ (@Finset.univ α i₂) f := by
  have h : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst h
  rfl

private lemma layerMass_sum (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) :
    ∑ base, Exposure.layerMass (finRotate (N + 1)) a b P p base = 1 :=
  (sum_eq_of_fintype (Exposure.layerMass (finRotate (N + 1)) a b P p)).trans
    (Exposure.layerMass_sum (finRotate (N + 1)) a b P p hp)

open OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair in
private lemma periodMatrix_substochastic (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (i : V) (F : Finset V)
    (base : Fin (N + 1) → Bool) :
    MatrixContraction.DoublySubstochastic (periodMatrix a b p I t₀ i F base) := by
  unfold periodMatrix
  apply prefix_substochastic
  intros
  exact exposedStep_substochastic (finRotate (N + 1)) a b base (pins I t₀ i F) I p hp _

private lemma mul_zero_outside {A B : Matrix V V ℝ} {I : Set V}
    (hA : ∀ x y, x ∉ I ∨ y ∉ I → A x y = 0)
    (hB : ∀ x y, x ∉ I ∨ y ∉ I → B x y = 0)
    (x y : V) (hxy : x ∉ I ∨ y ∉ I) : (A * B) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases hxy with hx | hy
  · rw [hA x k (Or.inl hx), zero_mul]
  · rw [hB k y (Or.inr hy), mul_zero]

open OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair in
private lemma killedBetween_zero_outside {D E I : Set V} (hD : D ⊆ I) (hE : E ⊆ I)
    (σ : Equiv.Perm V) (x y : V) (hxy : x ∉ I ∨ y ∉ I) :
    killedBetween D E σ x y = 0 := by
  dsimp only [killedBetween]
  rw [if_neg]
  rintro ⟨hyD, hxE, _⟩
  rcases hxy with hx | hy
  · exact hx (hE hxE)
  · exact hy (hD hyD)

open OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair in
private lemma exposedStep_zero_outside (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (I : Set V) (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) (t : Fin (N + 1))
    (x y : V) (hxy : x ∉ I ∨ y ∉ I) :
    exposedStep (finRotate (N + 1)) a b base P I p t x y = 0 := by
  rw [← exposedStep_cutFactors N a b p P I base t]
  dsimp only [cutFactors]
  rw [← residualBetween_mean p
    (layerRevealed (fun j => Equiv.swap (a j) (b j))
      (Cycle.MissingSet (layerHistory (finRotate (N + 1)) (fun j => Equiv.swap (a j) (b j)) base) P))
    base _ _ (a t) (b t) t x y]
  refine Finset.sum_eq_zero fun c _ => ?_
  refine mul_eq_zero_of_right _ ?_
  exact killedBetween_zero_outside Set.inter_subset_right Set.inter_subset_right _ x y hxy

open OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair in
private lemma prefixMatrix_zero_outside (K : ℕ → Matrix V V ℝ) (I : Set V)
    (hK : ∀ l x y, x ∉ I ∨ y ∉ I → K l x y = 0) :
    ∀ n : ℕ, ∀ x y : V, x ∉ I ∨ y ∉ I → prefixMatrix K (n + 1) x y = 0 := by
  intro n
  induction n with
  | zero =>
    intro x y hxy
    have h1 : prefixMatrix K (0 + 1) = K 0 * prefixMatrix K 0 := rfl
    have h0 : prefixMatrix K 0 = 1 := rfl
    rw [h1, h0, Matrix.mul_one]
    exact hK 0 x y hxy
  | succ n ih =>
    intro x y hxy
    have hstep : prefixMatrix K (n + 1 + 1) = K (n + 1) * prefixMatrix K (n + 1) := rfl
    rw [hstep]
    exact mul_zero_outside (hK (n + 1)) ih x y hxy

open OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair in
private lemma periodMatrix_zero_outside (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (I : Set V) (t₀ : Fin (N + 1)) (i : V) (F : Finset V) (base : Fin (N + 1) → Bool)
    (x y : V) (hxy : x ∉ I ∨ y ∉ I) :
    periodMatrix a b p I t₀ i F base x y = 0 := by
  unfold periodMatrix
  exact prefixMatrix_zero_outside _ I
    (fun l x y h => exposedStep_zero_outside a b p I (pins I t₀ i F) base
      ((finRotate (N + 1) ^ l) t₀) x y h)
    N x y hxy

private lemma pinWeight_nonneg (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) (i : V) (F : Finset V) :
    0 ≤ pinWeight a b p I t₀ z i F := by
  unfold pinWeight
  refine mul_nonneg ?_ (layerPartition_nonneg a b (pins I t₀ i F) p hp)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hz1) _) (pow_nonneg hz _)

/-- A slot is `false` with probability at most `z`. -/
theorem downProbability_le (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (i : V) : downProbability a b p I t₀ z i ≤ z := by
  by_cases hi : i ∈ I
  · obtain ⟨hr0, hdp⟩ := field_identity a b hab p hp I t₀ hz hz1 hi
    rw [hdp]
    refine le_trans (div_le_self hr0 (by linarith)) ?_
    set den := ∑ F : Finset V, pinWeight a b p I t₀ z i F
    have hden_nonneg : 0 ≤ den :=
      Finset.sum_nonneg fun F _ =>
        pinWeight_nonneg a b p hp I t₀ (le_of_lt hz) (le_of_lt hz1) i F
    have hnum_le :
        (∑ F : Finset V, pinWeight a b p I t₀ z i F *
          ∑ base, Exposure.layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base *
            returnValue (periodMatrix a b p I t₀ i F base) z i) ≤ z * den := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun F _ => ?_
      have hinner :
          (∑ base, Exposure.layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base *
            returnValue (periodMatrix a b p I t₀ i F base) z i) ≤ z := by
        calc
          (∑ base, Exposure.layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base *
              returnValue (periodMatrix a b p I t₀ i F base) z i)
            ≤ ∑ base, Exposure.layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base * z := by
              refine Finset.sum_le_sum fun base _ => ?_
              have hret : returnValue (periodMatrix a b p I t₀ i F base) z i ≤ z :=
                (returnValue_hitting (periodMatrix a b p I t₀ i F base)
                  (periodMatrix_substochastic a b p hp I t₀ i F base) I
                  (periodMatrix_zero_outside a b p I t₀ i F base)
                  (le_of_lt hz) hz1 hi).2.1
              exact mul_le_mul_of_nonneg_left hret
                (layerMass_nonneg a b (pins I t₀ i F) p hp base)
          _ = (∑ base, Exposure.layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base) * z :=
              (Finset.sum_mul ..).symm
          _ = z := by
              rw [layerMass_sum a b (pins I t₀ i F) p hp, one_mul]
      calc
        pinWeight a b p I t₀ z i F *
            ∑ base, Exposure.layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base *
              returnValue (periodMatrix a b p I t₀ i F base) z i
          ≤ pinWeight a b p I t₀ z i F * z :=
            mul_le_mul_of_nonneg_left hinner
              (pinWeight_nonneg a b p hp I t₀ (le_of_lt hz) (le_of_lt hz1) i F)
        _ = z * pinWeight a b p I t₀ z i F := mul_comm _ _
    exact div_le_of_le_mul₀ hden_nonneg (le_of_lt hz) hnum_le
  · rw [downProbability_outside a b p I t₀ z hi]
    exact le_of_lt hz

private def downNum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (i : V) (z : ℝ) : ℝ :=
  ∑ c, Bernoulli.weight p c * colorSum (picture a b c) t₀ {x | x.2 ∉ I} z fun σ => σ (t₀, i) = false

private lemma continuous_colorSum (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (D : Set (Fin (N + 1) × V)) (Q : (Fin (N + 1) × V → Bool) → Prop) :
    Continuous (fun z : ℝ => colorSum π t₀ D z Q) := by
  unfold colorSum
  refine continuous_finset_sum _ fun σ _ => ?_
  by_cases h : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ Q σ
  · simp only [if_pos h]
    exact continuous_pow _
  · simp only [if_neg h]
    exact continuous_const

private lemma continuous_pinnedSum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) : Continuous (pinnedSum a b p I t₀) := by
  unfold pinnedSum
  exact continuous_finset_sum _ fun c _ =>
    continuous_const.mul (continuous_colorSum _ _ _ _)

private lemma continuous_downNum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (i : V) : Continuous (downNum a b p I t₀ i) := by
  unfold downNum
  exact continuous_finset_sum _ fun c _ =>
    continuous_const.mul (continuous_colorSum _ _ _ _)

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (u : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) u) :
    HasDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, f' i) u := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using hasDerivAt_const u (0 : ℝ)
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma nat_mul_pow_pred_eq_div (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (n : ℝ) * u ^ (n - 1) = ((n : ℝ) * u ^ n) / u := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hu]

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {a b u : ℝ} (h : HasDerivAt f a u) (hab : a = b) :
    HasDerivAt f b u := hab ▸ h

private lemma hasDerivAt_colorSum (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (D : Set (Fin (N + 1) × V)) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun z => colorSum π t₀ D z fun _ => True)
      ((∑ i : V, colorSum π t₀ D u fun σ => σ (t₀, i) = false) / u) u := by
  unfold colorSum
  dsimp only
  refine hasDerivAt_of_eq
    (hasDerivAt_finset_sum _ _
      (fun σ : Fin (N + 1) × V → Bool =>
        (∑ i : V,
          if (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ σ (t₀, i) = false then
            u ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card else 0) / u)
      u fun σ _ => ?_)
    ?_
  · by_cases h : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true)
    · have h1 : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ True := ⟨h.1, h.2, trivial⟩
      simp only [if_pos h1]
      refine hasDerivAt_of_eq (hasDerivAt_pow _ u) ?_
      rw [nat_mul_pow_pred_eq_div _ hu]
      congr 1
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : σ (t₀, i) = false
      · rw [if_pos hi, if_pos ⟨h.1, h.2, hi⟩]
      · rw [if_neg hi, if_neg (fun h' => hi h'.2.2)]
    · have h1 : ¬ ((∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ True) :=
        fun h' => h ⟨h'.1, h'.2.1⟩
      simp only [if_neg h1]
      have hzero : (∑ i : V,
          if (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ σ (t₀, i) = false then
            u ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
      rw [hzero, zero_div]
      exact hasDerivAt_const u 0
  · rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ σ (t₀, i) = false
    · simp only [if_pos h]
    · simp only [if_neg h]

private lemma hasDerivAt_pinnedSum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (pinnedSum a b p I t₀) ((∑ i : V, downNum a b p I t₀ i u) / u) u := by
  unfold pinnedSum
  refine hasDerivAt_of_eq
    (hasDerivAt_finset_sum _ _ _ u fun c _ =>
      (hasDerivAt_colorSum (picture a b c) t₀ {x | x.2 ∉ I} hu).const_mul (Bernoulli.weight p c))
    ?_
  unfold downNum
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **The logarithm of the pinned sum.** -/
theorem log_pinnedSum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) :
    IntervalIntegrable (fun u => (∑ i, downProbability a b p I t₀ u i) / u) MeasureTheory.volume x y ∧
    Real.log (pinnedSum a b p I t₀ y) - Real.log (pinnedSum a b p I t₀ x) =
      ∫ u in x..y, (∑ i, downProbability a b p I t₀ u i) / u := by
  have hcont : ContinuousOn (fun u => (∑ i, downProbability a b p I t₀ u i) / u) (Set.uIcc x y) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine continuousOn_finset_sum _ fun i _ => ?_
      change ContinuousOn (fun u => downNum a b p I t₀ i u / pinnedSum a b p I t₀ u) (Set.uIcc x y)
      refine (continuous_downNum a b p I t₀ i).continuousOn.div
        (continuous_pinnedSum a b p I t₀).continuousOn ?_
      intro u hu
      rw [Set.uIcc_of_le hxy] at hu
      have hu0 : 0 ≤ u := le_trans (le_of_lt hx) hu.1
      linarith [one_le_pinnedSum a b p hp I t₀ hu0]
    · intro u hu
      rw [Set.uIcc_of_le hxy] at hu
      linarith [hu.1]
  have hint : IntervalIntegrable (fun u => (∑ i, downProbability a b p I t₀ u i) / u)
      MeasureTheory.volume x y := hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  have hderiv : ∀ u ∈ Set.uIcc x y,
      HasDerivAt (fun z => Real.log (pinnedSum a b p I t₀ z))
        ((∑ i, downProbability a b p I t₀ u i) / u) u := by
    intro u hu
    rw [Set.uIcc_of_le hxy] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx hu.1
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hsum_ne : pinnedSum a b p I t₀ u ≠ 0 := by
      linarith [one_le_pinnedSum a b p hp I t₀ (le_of_lt hu_pos)]
    have hlog := (hasDerivAt_pinnedSum a b p I t₀ hu_ne).log hsum_ne
    convert hlog using 1
    change (∑ i, downNum a b p I t₀ i u / pinnedSum a b p I t₀ u) / u =
      ((∑ i, downNum a b p I t₀ i u) / u) / pinnedSum a b p I t₀ u
    rw [← Finset.sum_div, div_right_comm]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

end HeisenbergDyson.Field
