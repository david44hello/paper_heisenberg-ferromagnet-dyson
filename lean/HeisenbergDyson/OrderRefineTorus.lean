-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.OrderRefineIntervals
public import HeisenbergDyson.OrderRefineOutcomes
public import HeisenbergDyson.OrderRefineScales
public import HeisenbergDyson.OrderRefineStep
public import HeisenbergDyson.TorusMesh

@[expose] public section

/-!
# One step of the refinement on the torus
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Torus (Cells weightedSpin)

namespace HeisenbergDyson.Refine

variable {k : ℕ} (C : FiniteRangeCoupling (k + 1))

/-- The mean of the squares of the averages of the component `i` over the cells. -/
def cellSquare (β : ℝ) {L R : ℕ} [NeZero L] (P : Cells (k + 1) L R) (i : Fin 3) : ℝ :=
  ∑ c, gibbsExpectation (torusHamiltonian C L) β 0
      ((∑ x ∈ P.sites c, atSite x (spinMatrix C.S_twice i)) ^ 2) /
    ((P.sites c).card * (L : ℝ) ^ (k + 1))

private lemma gibbs_eq {X : Type} [Fintype X] {ℓ : ℕ} (H O : Observable X ℓ) (β : ℝ) :
    gibbsExpectation H β 0 O = spinMean (NormedSpace.exp (-(β : ℂ) • H)) O := by
  rw [gibbsExpectation, partitionFunction, spinMean, Complex.ofReal_zero, zero_smul, sub_zero]

/-- The joint law of the components `i` of all spins in a Gibbs state that is invariant under
rotations. -/
private lemma gibbs_outcomes {X : Type} [Fintype X] [Nonempty X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : H.IsHermitian) (hc : ∀ a, Commute H (totalSpin ℓ a)) (β : ℝ) (i : Fin 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (η : Ω → X → ℝ), (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧
      (∀ ω x, |η ω x| ≤ (ℓ : ℝ) / 2) ∧
      (∀ A : Finset X, gibbsExpectation H β 0 ((∑ x ∈ A, atSite x (spinMatrix ℓ i)) ^ 2) =
        ∑ ω, p ω * (∑ x ∈ A, η ω x) ^ 2) ∧
      ∀ (f : X → ℝ) (s : ℝ), gibbsExpectation H β 0
        (NormedSpace.exp ((s : ℂ) • ∑ x, (f x : ℂ) • atSite x (spinMatrix ℓ i))) =
          ∑ ω, p ω * Real.exp (s * ∑ x, f x * η ω x) := by
  have hG := gibbs_invariant hH hc β
  obtain ⟨p, h0, h1, h2, h3⟩ := outcomes hG.pos hG.trace_pos i
  exact ⟨_, inferInstance, p, level, h0, h1, abs_level_le, fun A => (gibbs_eq _ _ _).trans (h2 A),
    fun f s => (gibbs_eq _ _ _).trans (h3 f s)⟩

/-- The same law, for all instances on the configurations. -/
private lemma gibbs_outcomes' {X : Type} [Fintype X] [Nonempty X] {ℓ : ℕ}
    [Fintype (X → Fin (ℓ + 1))] [DecidableEq (X → Fin (ℓ + 1))] {H : Observable X ℓ}
    (hH : H.IsHermitian) (hc : ∀ a, Commute H (totalSpin ℓ a)) (β : ℝ) (i : Fin 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (η : Ω → X → ℝ), (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧
      (∀ ω x, |η ω x| ≤ (ℓ : ℝ) / 2) ∧
      (∀ A : Finset X, gibbsExpectation H β 0 ((∑ x ∈ A, atSite x (spinMatrix ℓ i)) ^ 2) =
        ∑ ω, p ω * (∑ x ∈ A, η ω x) ^ 2) ∧
      ∀ (f : X → ℝ) (s : ℝ), gibbsExpectation H β 0
        (NormedSpace.exp ((s : ℂ) • ∑ x, (f x : ℂ) • atSite x (spinMatrix ℓ i))) =
          ∑ ω, p ω * Real.exp (s * ∑ x, f x * η ω x) := by
  have h := gibbs_outcomes (X := X) (ℓ := ℓ) hH (by convert hc) β i
  convert h

/-- The joint law of the components `i` of all spins of the torus. -/
theorem torus_outcomes (β : ℝ) (L : ℕ) [NeZero L] (i : Fin 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (η : Ω → TorusSite (k + 1) L → ℝ),
      (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ (∀ ω x, |η ω x| ≤ (C.S_twice : ℝ) / 2) ∧
      (∀ A : Finset (TorusSite (k + 1) L), gibbsExpectation (torusHamiltonian C L) β 0
          ((∑ x ∈ A, atSite x (spinMatrix C.S_twice i)) ^ 2) =
        ∑ ω, p ω * (∑ x ∈ A, η ω x) ^ 2) ∧
      ∀ (f : TorusSite (k + 1) L → ℝ) (s : ℝ), gibbsExpectation (torusHamiltonian C L) β 0
        (NormedSpace.exp ((s : ℂ) • weightedSpin C.S_twice L i f)) =
          ∑ ω, p ω * Real.exp (s * ∑ x, f x * η ω x) :=
  gibbs_outcomes' (torus_invariant C L).1 (torus_invariant C L).2 β i

private lemma cellSquare_eq {β : ℝ} {L R : ℕ} [NeZero L] (P : Cells (k + 1) L R) (i : Fin 3)
    {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {η : Ω → TorusSite (k + 1) L → ℝ}
    (hp : ∀ A : Finset (TorusSite (k + 1) L), gibbsExpectation (torusHamiltonian C L) β 0
          ((∑ x ∈ A, atSite x (spinMatrix C.S_twice i)) ^ 2) =
        ∑ ω, p ω * (∑ x ∈ A, η ω x) ^ 2) :
    cellSquare C β P i = (∑ ω, p ω * ∑ c, (∑ x ∈ P.sites c, η ω x) ^ 2 / (P.sites c).card) /
      (L : ℝ) ^ (k + 1) := by
  simp only [cellSquare, hp, ← div_div, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The number of cells. -/
theorem card_cells_le {L r : ℕ} [NeZero L] (Q : Cells (k + 1) L r) :
    (Q.card : ℝ) * (r : ℝ) ^ (k + 1) ≤ 2 ^ (k + 1) * (L : ℝ) ^ (k + 1) := by
  have h1 : (Q.card : ℝ) * ((r : ℝ) / 2) ^ (k + 1) ≤ (L : ℝ) ^ (k + 1) := by
    rw [← Q.sum_card]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun c _ => Q.card_ge c)
    simp
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
  linarith

/-- The error of one step. -/
private lemma step_error {ℓ κ K l V a n : ℝ} (hℓ : 0 ≤ ℓ) (hκ : 0 < κ) (hl : 0 < l) (hV : 0 < V)
    (ha : 0 < a) {N : ℝ} (hn : n * a⁻¹ ≤ N * V) :
    4 * (ℓ / 2) / (κ * a * l) * (n + K * a * V) / V ≤ 2 * ℓ / κ * (N + K) / l := by
  have h1 : n ≤ N * a * V := by
    have h2 := mul_le_mul_of_nonneg_right hn ha.le
    rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one] at h2
    linarith
  have h3 : 4 * (ℓ / 2) / (κ * a * l) * (n + K * a * V) / V ≤
      4 * (ℓ / 2) / (κ * a * l) * (N * a * V + K * a * V) / V := by
    gcongr
  refine h3.trans (le_of_eq ?_)
  field_simp
  ring

/-- **One step of the refinement on the torus.** -/
theorem torus_step (hk : 2 ≤ k) {β K κ : ℝ} (hκ : 0 < κ) {L R r : ℕ} [NeZero L] (hR : 2 ≤ R)
    (hr : (R : ℝ) ^ (9 / 10 : ℝ) ≤ r) (P : Cells (k + 1) L R) (Q : Cells (k + 1) L r)
    {up : Fin Q.card → Fin P.card} (hup : ∀ c, Q.sites c ⊆ P.sites (up c)) (i : Fin 3)
    (htilt : ∀ f : TorusSite (k + 1) L → ℝ, (∀ x, |f x| ≤ 1) → (∀ c, ∑ x ∈ P.sites c, f x = 0) →
      ∀ s : ℝ, |s| ≤ κ * (R : ℝ) ^ (-(5 / 2 : ℝ)) * Real.log R →
        gibbsExpectation (torusHamiltonian C L) β 0
          (NormedSpace.exp ((s : ℂ) • weightedSpin C.S_twice L i f)) ≤
            Real.exp (K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1))) :
    cellSquare C β Q i ≤
      cellSquare C β P i + 2 * C.S_twice / κ * (2 ^ (k + 1) + K) / Real.log R := by
  obtain ⟨Ω, hΩ, p, η, hp0, hp1, hη, hsq, hexp⟩ := torus_outcomes C β L i
  obtain ⟨cell, hcell⟩ := Q.exists_cell
  obtain ⟨cell', hcell'⟩ := P.exists_cell
  have hB (x) (c) : x ∈ P.sites c ↔ up (cell x) = c := by
    rw [hcell', (hcell' x _).1 (hup _ ((hcell x _).2 rfl))]
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have ha : 0 < (R : ℝ) ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hR0 _
  have hs : 0 < κ * (R : ℝ) ^ (-(5 / 2 : ℝ)) * Real.log R := by positivity
  have hV : 0 < (L : ℝ) ^ (k + 1) := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have h1 := step hp0 hp1 (M := (C.S_twice : ℝ) / 2) (by positivity) hη hcell hB hs
    (E := K * (R : ℝ) ^ (-(5 / 2 : ℝ)) * (L : ℝ) ^ (k + 1))
    (fun f hf hf0 => by rw [← hexp]; exact htilt f hf hf0 _ (abs_of_pos hs).le)
  have h2 : (Q.card : ℝ) * ((R : ℝ) ^ (-(5 / 2 : ℝ)))⁻¹ ≤ 2 ^ (k + 1) * (L : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_neg hR0.le, neg_neg]
    refine le_trans ?_ (card_cells_le Q)
    exact mul_le_mul_of_nonneg_left (scale_volume hk (by omega) hr) (Nat.cast_nonneg _)
  have h3 := step_error (K := K) (Nat.cast_nonneg (α := ℝ) C.S_twice) hκ hlog hV ha h2
  rw [cellSquare_eq C Q i hsq, cellSquare_eq C P i hsq]
  rw [Fintype.card_fin] at h1
  have h4 := div_le_div_of_nonneg_right h1 hV.le
  rw [add_div] at h4
  linarith

/-- The mean of the squares for the whole torus. -/
theorem cellSquare_whole {β : ℝ} {L : ℕ} [NeZero L] {P : Cells (k + 1) L L} (h1 : P.card = 1)
    (h2 : ∀ c, P.sites c = Finset.univ) (i : Fin 3) :
    cellSquare C β P i = gibbsExpectation (torusHamiltonian C L) β 0 (totalSpin C.S_twice i ^ 2) /
      ((L : ℝ) ^ (k + 1)) ^ 2 := by
  have h3 : ((Finset.univ : Finset (TorusSite (k + 1) L)).card : ℝ) = (L : ℝ) ^ (k + 1) := by
    have h4 : ∀ c, ((P.sites c).card : ℝ) = (Finset.univ : Finset (TorusSite (k + 1) L)).card :=
      fun c => by rw [h2 c]
    rw [← P.sum_card, Finset.sum_congr rfl fun c _ => h4 c, Finset.sum_const,
      Finset.card_fin, h1, one_smul]
  simp only [cellSquare, h2, h3]
  rw [Finset.sum_const, Finset.card_fin, h1, one_smul, ← sq]
  rfl

end HeisenbergDyson.Refine
