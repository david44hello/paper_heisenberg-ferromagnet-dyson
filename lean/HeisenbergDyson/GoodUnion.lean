-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.GoodPieces

@[expose] public section

/-!
# The probability that a picture is not typical

Union bounds. Few exposed strands near every point: the sets of `2 d` slots near the points of a ball.
Few moves and short ways: one event for each block, or for each slot of a ball. Many good rounds: the
expected number of bad rounds in a block, outside the seam.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

/-! ### Weights of events -/

section Weights
variable {Ω : Type} [Fintype Ω] {W : Ω → ℝ}

/-- The indicator of a statement. -/
def ind (A : Prop) : ℝ := if A then 1 else 0

lemma ind_true {A : Prop} (h : A) : ind A = 1 := ite_eq_left h

lemma ind_false {A : Prop} (h : ¬ A) : ind A = 0 := ite_eq_right h

lemma ind_nonneg (A : Prop) : 0 ≤ ind A := by unfold ind; split_ifs <;> norm_num

/-- The weight of an event. -/
def pr (W : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, W ω * ind (A ω)

omit [Fintype Ω] in
/-- The indicator does not depend on the way in which the statement is decided. -/
lemma ind_eq (A : Prop) [h : Decidable A] : ind A = @ite ℝ A h 1 0 := by
  by_cases hA : A
  · rw [ind_true hA, ite_eq_left hA]
  · rw [ind_false hA, ite_eq_right hA]

/-- An event is bounded by any nonnegative function that is at least one on it. -/
lemma pr_le_sum (hW : ∀ ω, 0 ≤ W ω) {A : Ω → Prop} {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω)
    (h1 : ∀ ω, A ω → 1 ≤ f ω) : pr W A ≤ ∑ ω, W ω * f ω := by
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hW ω)
  by_cases hA : A ω
  · rw [ind_true hA]
    exact h1 ω hA
  · rw [ind_false hA]
    exact h0 ω

lemma pr_mono (hW : ∀ ω, 0 ≤ W ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : pr W A ≤ pr W B :=
  pr_le_sum hW (fun _ => ind_nonneg _) fun ω hA => (ind_true (h ω hA)).ge

lemma pr_or (hW : ∀ ω, 0 ≤ W ω) (A B : Ω → Prop) :
    pr W (fun ω => A ω ∨ B ω) ≤ pr W A + pr W B := by
  refine (pr_le_sum hW (f := fun ω => ind (A ω) + ind (B ω))
    (fun ω => add_nonneg (ind_nonneg _) (ind_nonneg _)) fun ω h => ?_).trans (le_of_eq ?_)
  · have h1 := ind_nonneg (A ω)
    have h2 := ind_nonneg (B ω)
    rcases h with h | h
    · linarith [ind_true h]
    · linarith [ind_true h]
  · unfold pr
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _

lemma sum_pr {ι : Type} (I : Finset ι) (B : ι → Ω → Prop) :
    ∑ ω, W ω * ∑ i ∈ I, ind (B i ω) = ∑ i ∈ I, pr W (B i) := by
  unfold pr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _

lemma pr_exists (hW : ∀ ω, 0 ≤ W ω) {ι : Type} (I : Finset ι) (B : ι → Ω → Prop) {ε : ℝ}
    (hB : ∀ i ∈ I, pr W (B i) ≤ ε) : pr W (fun ω => ∃ i ∈ I, B i ω) ≤ I.card * ε := by
  refine (pr_le_sum hW (f := fun ω => ∑ i ∈ I, ind (B i ω))
    (fun ω => Finset.sum_nonneg fun i _ => ind_nonneg _) fun ω h => ?_).trans ?_
  · obtain ⟨i, hi, hiB⟩ := h
    have h2 := Finset.single_le_sum (f := fun i => ind (B i ω)) (fun i _ => ind_nonneg _) hi
    simp only [ind_true hiB] at h2
    exact h2
  · rw [sum_pr]
    refine (Finset.sum_le_sum hB).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]

/-- **Many good rounds.** If each round of a block outside the seam is bad with a small probability,
then at least half of the rounds of the block are good, up to four times this probability. -/
theorem pr_few_good (hW : ∀ ω, 0 ≤ W ω) {j n R s : ℕ} (hn : 4 ≤ n) (hnR : n ≤ R)
    (Ok : Ω → ℕ → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ r, r % R ≠ s → pr W (fun ω => ¬ Ok ω r) ≤ ε) :
    pr W (fun ω => ¬ (n / 2 : ℝ) ≤ ((Finset.Ico (j * n) ((j + 1) * n)).filter (Ok ω)).card) ≤
      4 * ε := by
  have hn0 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set I := Finset.Ico (j * n) ((j + 1) * n) with hI
  have hIcard : I.card = n := by rw [hI, Nat.card_Ico, Nat.succ_mul]; omega
  have hseam : (I.filter fun r => r % R = s).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r hr r' hr'
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hr
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hr'
    obtain ⟨h6, h7⟩ := Finset.mem_Ico.mp h2
    obtain ⟨h8, h9⟩ := Finset.mem_Ico.mp h4
    rw [Nat.succ_mul] at h7 h9
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h6
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h8
    have h10 : u ≡ v [MOD R] := Nat.ModEq.add_left_cancel' (j * n) (h3.trans h5.symm)
    rw [h10.eq_of_lt_of_lt (by omega) (by omega)]
  set J := I.filter fun r => r % R ≠ s with hJ
  have hsum : pr W (fun ω => ¬ (n / 2 : ℝ) ≤ (I.filter (Ok ω)).card) ≤
      ∑ ω, W ω * (4 / n * ∑ r ∈ J, ind (¬ Ok ω r)) := by
    refine pr_le_sum hW (fun ω => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun r _ => ind_nonneg _)) fun ω h => ?_
    have h0 : ∑ r ∈ J, ind (¬ Ok ω r) = (J.filter fun r => ¬ Ok ω r).card := by
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun r _ => ind_eq _
    have h1 := Finset.card_filter_add_card_filter_not (s := I) (Ok ω)
    have h2 : (I.filter fun r => ¬ Ok ω r) ⊆
        (I.filter fun r => r % R = s) ∪ J.filter fun r => ¬ Ok ω r := by
      intro r hr
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hr
      by_cases h5 : r % R = s
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h3, h5⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h3, h5⟩, h4⟩)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    rw [hIcard] at h1
    have h4 : (n : ℝ) ≤ (I.filter (Ok ω)).card + 1 + (J.filter fun r => ¬ Ok ω r).card := by
      exact_mod_cast (by omega : n ≤ (I.filter (Ok ω)).card + 1 + (J.filter fun r => ¬ Ok ω r).card)
    rw [not_le] at h
    rw [h0, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  refine hsum.trans ?_
  calc ∑ ω, W ω * (4 / n * ∑ r ∈ J, ind (¬ Ok ω r))
      = 4 / n * ∑ r ∈ J, pr W (fun ω => ¬ Ok ω r) := by
        rw [← sum_pr, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _
    _ ≤ 4 / n * (n * ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.sum_le_sum fun r hr => hbad r (Finset.mem_filter.mp hr).2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hε
        exact_mod_cast (Finset.card_filter_le _ _).trans hIcard.le
    _ = 4 * ε := by field_simp

end Weights

/-! ### Counting -/

section Count
variable {d : ℕ}

/-- The sites at distance at most `S` from `x₀`. -/
def nearSites (x₀ : Fin d → ℤ) (S : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (x₀ i - ⌊S⌋) (x₀ i + ⌊S⌋)

lemma mem_nearSites {x₀ u : Fin d → ℤ} {S : ℝ} (h : ‖u - x₀‖ ≤ S) : u ∈ nearSites x₀ S := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have h1 := (norm_le_pi_norm (u - x₀) i).trans h
  rw [Pi.sub_apply, Int.norm_eq_abs] at h1
  have h2 : |u i - x₀ i| ≤ ⌊S⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  rw [abs_le] at h2
  rw [Finset.mem_Icc]
  omega

lemma card_nearSites (x₀ : Fin d → ℤ) {S : ℝ} (hS : 1 ≤ S) :
    ((nearSites x₀ S).card : ℝ) ≤ (3 * S) ^ d := by
  have h0 : 0 ≤ ⌊S⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : ∀ i, ((Finset.Icc (x₀ i - ⌊S⌋) (x₀ i + ⌊S⌋)).card : ℝ) ≤ 3 * S := by
    intro i
    rw [Int.card_Icc]
    have h2 : ((x₀ i + ⌊S⌋ + 1 - (x₀ i - ⌊S⌋)).toNat : ℤ) = 2 * ⌊S⌋ + 1 := by omega
    have h3 : (((x₀ i + ⌊S⌋ + 1 - (x₀ i - ⌊S⌋)).toNat : ℕ) : ℝ) = 2 * (⌊S⌋ : ℝ) + 1 := by
      exact_mod_cast h2
    rw [h3]
    have h4 := Int.floor_le S
    linarith
  unfold nearSites
  rw [Fintype.card_piFinset]
  push_cast
  refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}

/-- The slots over the sites at distance at most `S` from `x₀`. -/
def nearSlots (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (S : ℝ) : Finset (Slots (B := B) Λ) :=
  Finset.univ.filter fun o => ‖st o - x₀‖ ≤ S

lemma card_nearSlots (x₀ : Fin d → ℤ) {S : ℝ} (hS : 1 ≤ S) :
    ((nearSlots (B := B) Λ x₀ S).card : ℝ) ≤ (3 * S) ^ d * Fintype.card B := by
  have h1 : (nearSlots (B := B) Λ x₀ S).card ≤
      (nearSites x₀ S ×ˢ (Finset.univ : Finset B)).card := by
    refine Finset.card_le_card_of_injOn (fun o => (st o, o.2)) ?_ ?_
    · intro o ho
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨mem_nearSites (Finset.mem_filter.mp (Finset.mem_coe.mp ho)).2, Finset.mem_univ _⟩)
    · intro o _ o' _ h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      exact Prod.ext (Subtype.ext h2) h3
  rw [Finset.card_product, Finset.card_univ] at h1
  refine le_trans (by exact_mod_cast h1 : _ ≤ (((nearSites x₀ S).card * Fintype.card B : ℕ) : ℝ)) ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (card_nearSites x₀ hS) (Nat.cast_nonneg _)

end Count

/-! ### The events of one block -/

section Events
variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type} [Fintype Ω] {W : Ω → ℝ}

/-- **Few exposed strands near every point**, from the bounds for given sets of slots. -/
theorem pr_crowded (hW : ∀ ω, 0 ≤ W ω) (H : Ω → Set (Slots (B := B) Λ)) {p : ℝ}
    (hp : 0 ≤ p) (hpin : ∀ J : Finset (Slots (B := B) Λ), J.card ≤ 2 * d →
      pr W (fun ω => ∀ j ∈ J, j ∉ H ω) ≤ p ^ J.card) (x₀ : Fin d → ℤ) {S R₁ : ℝ} (hS : 1 ≤ S)
    (hR : 1 ≤ R₁) :
    pr W (fun ω => ∃ u, ‖u - x₀‖ ≤ S ∧
      ¬ (Finset.univ.filter fun o => o ∉ H ω ∧ ‖st o - u‖ ≤ R₁).card < 2 * d) ≤
        (3 * S) ^ d * (((3 * R₁) ^ d * Fintype.card B) ^ (2 * d) * p ^ (2 * d)) := by
  have hone : ∀ u : Fin d → ℤ, pr W (fun ω => ¬ (Finset.univ.filter fun o : Slots (B := B) Λ =>
      o ∉ H ω ∧ ‖st o - u‖ ≤ R₁).card < 2 * d) ≤
        ((3 * R₁) ^ d * Fintype.card B) ^ (2 * d) * p ^ (2 * d) := by
    intro u
    refine (pr_mono hW (B := fun ω => ∃ J ∈ (nearSlots (B := B) Λ u R₁).powersetCard (2 * d),
      ∀ j ∈ J, j ∉ H ω) fun ω h => ?_).trans
        ((pr_exists hW _ _ (ε := p ^ (2 * d)) fun J hJ => ?_).trans ?_)
    · obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (not_lt.mp h)
      refine ⟨J, Finset.mem_powersetCard.mpr ⟨fun o ho => ?_, hJc⟩, fun j hj => ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hJ ho)).2.2⟩
      · exact (Finset.mem_filter.mp (hJ hj)).2.1
    · have hJc := (Finset.mem_powersetCard.mp hJ).2
      rw [← hJc]
      exact hpin J hJc.le
    · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      rw [Finset.card_powersetCard]
      have h1 : ((nearSlots (B := B) Λ u R₁).card.choose (2 * d) : ℝ) ≤
          ((nearSlots (B := B) Λ u R₁).card : ℝ) ^ (2 * d) := by
        exact_mod_cast Nat.choose_le_pow _ _
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_nearSlots u hR) _)
  refine (pr_mono hW (B := fun ω => ∃ u ∈ nearSites x₀ S,
    ¬ (Finset.univ.filter fun o : Slots (B := B) Λ => o ∉ H ω ∧ ‖st o - u‖ ≤ R₁).card < 2 * d)
      fun ω h => ?_).trans ((pr_exists hW _ _ fun u _ => hone u).trans ?_)
  · obtain ⟨u, hu, h1⟩ := h
    exact ⟨u, mem_nearSites hu, h1⟩
  · exact mul_le_mul_of_nonneg_right (card_nearSites x₀ hS) (by positivity)

/-- **Most pictures are typical.** -/
theorem pr_not_typical (hW : ∀ ω, 0 ≤ W ω) (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ)
    {Q n L A₀ A : ℕ} {S R₁ D₀ p ec el : ℝ} (hp : 0 ≤ p) (hel : 0 ≤ el) (hS : 1 ≤ S) (hR : 1 ≤ R₁)
    (hpin : ∀ (l : ℕ) (J : Finset (Slots (B := B) Λ)), J.card ≤ 2 * d →
      pr W (fun ω => ∀ j ∈ J, j ∉ (E ω).H l) ≤ p ^ J.card)
    (hcalm : ∀ j : ℕ, pr W (fun ω => ∃ α, (∃ i ≤ 2 * n * Q,
      ‖st ((E ω).pos (j * n * Q) i α) - x₀‖ ≤ 3 * S) ∧
        A₀ < (E ω).moves (j * n * Q) (2 * n * Q) α) ≤ ec)
    (hlone : ∀ (j : ℕ) (α : Slots (B := B) Λ), ‖st α - x₀‖ ≤ 2 * S →
      pr W (fun ω => α ∉ (E ω).H (j * n * Q) ∧ (∀ i < n * Q, (E ω).Touch (j * n * Q) i α →
        (E ω).Mixed (j * n * Q + i)) ∧ D₀ < ‖st ((E ω).pos (j * n * Q) (n * Q) α) - st α‖) ≤ el)
    (hact : ∀ ω, ∀ j ≤ L, ∀ α, (E ω).moves (j * n * Q) (2 * n * Q) α ≤ A₀ →
      (E ω).activity (j * n * Q) (n * Q) α ≤ A) :
    pr W (fun ω => ¬ Typical (E ω) st x₀ Q n L A₀ A S R₁ D₀) ≤
      ((L : ℝ) + 1) * ((3 * S) ^ d * (((3 * R₁) ^ d * Fintype.card B) ^ (2 * d) * p ^ (2 * d)) +
        ec + (3 * (2 * S)) ^ d * Fintype.card B * el) := by
  let F₁ : ℕ → Ω → Prop := fun j ω => ∃ u, ‖u - x₀‖ ≤ S ∧ ¬ (Finset.univ.filter
    fun o : Slots (B := B) Λ => o ∉ (E ω).H (j * n * Q) ∧ ‖st o - u‖ ≤ R₁).card < 2 * d
  let F₂ : ℕ → Ω → Prop := fun j ω => ∃ α, (∃ i ≤ 2 * n * Q,
    ‖st ((E ω).pos (j * n * Q) i α) - x₀‖ ≤ 3 * S) ∧ A₀ < (E ω).moves (j * n * Q) (2 * n * Q) α
  let F₃ : ℕ → Ω → Prop := fun j ω => ∃ α ∈ nearSlots (B := B) Λ x₀ (2 * S),
    α ∉ (E ω).H (j * n * Q) ∧ (∀ i < n * Q, (E ω).Touch (j * n * Q) i α →
      (E ω).Mixed (j * n * Q + i)) ∧ D₀ < ‖st ((E ω).pos (j * n * Q) (n * Q) α) - st α‖
  have hblock : ∀ j ∈ Finset.range (L + 1), pr W (fun ω => (F₁ j ω ∨ F₂ j ω) ∨ F₃ j ω) ≤
      (3 * S) ^ d * (((3 * R₁) ^ d * Fintype.card B) ^ (2 * d) * p ^ (2 * d)) + ec +
        (3 * (2 * S)) ^ d * Fintype.card B * el := by
    intro j _
    refine (pr_or hW _ _).trans (add_le_add ((pr_or hW _ _).trans (add_le_add ?_ (hcalm j))) ?_)
    · exact pr_crowded hW (fun ω => (E ω).H (j * n * Q)) hp (hpin _) x₀ hS hR
    · refine (pr_exists hW _ _ fun α hα => hlone j α (Finset.mem_filter.mp hα).2).trans ?_
      exact mul_le_mul_of_nonneg_right (card_nearSlots x₀ (by linarith)) hel
  refine (pr_mono hW (B := fun ω => ∃ j ∈ Finset.range (L + 1), (F₁ j ω ∨ F₂ j ω) ∨ F₃ j ω)
    fun ω h => ?_).trans ((pr_exists hW _ _ hblock).trans (le_of_eq ?_))
  · by_contra hno
    apply h
    have hno' : ∀ j ≤ L, ¬ F₁ j ω ∧ ¬ F₂ j ω ∧ ¬ F₃ j ω := by
      intro j hj
      refine ⟨fun h1 => hno ?_, fun h1 => hno ?_, fun h1 => hno ?_⟩
      · exact ⟨j, Finset.mem_range.mpr (by omega), Or.inl (Or.inl h1)⟩
      · exact ⟨j, Finset.mem_range.mpr (by omega), Or.inl (Or.inr h1)⟩
      · exact ⟨j, Finset.mem_range.mpr (by omega), Or.inr h1⟩
    have hmoves : ∀ j ≤ L, ∀ α, (∃ i ≤ 2 * n * Q,
        ‖st ((E ω).pos (j * n * Q) i α) - x₀‖ ≤ 3 * S) →
          (E ω).moves (j * n * Q) (2 * n * Q) α ≤ A₀ := by
      intro j hj α hα
      by_contra h1
      exact (hno' j hj).2.1 ⟨α, hα, not_le.mp h1⟩
    refine ⟨fun j hj u hu => ?_, hmoves, fun j hj α hα => hact ω j hj α (hmoves j hj α hα),
      fun j hj α hαH hα hmix => ?_⟩
    · by_contra h1
      exact (hno' j hj).1 ⟨u, hu, h1⟩
    · by_contra h1
      exact (hno' j hj).2.2 ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, hαH, hmix,
        not_le.mp h1⟩
  · rw [Finset.card_range]
    push_cast
    ring

end Events

/-! ### Rounds that are not quiet -/

/-- **A round outside the seam is quiet**, up to the sum of the rates of its layers. -/
theorem pr_not_quiet {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) {R : ℕ} {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (D : Finset (Fin d → ℤ)) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (hR : 0 < R)
    {r : ℕ} (hr : r % R ≠ R - 1) :
    pr (P.prob R δ D i F) (fun base => ¬ (P.env R δ hδ D i F base).Quiet P.a P.b P.w P.Q δ
      (r * P.Q)) ≤ δ * P.Q := by
  have hF := fun base => P.env_follows hδ D i F base hR (r + 1) r (by omega)
  have hrate : ∀ q < P.Q, P.rate R δ (tick 0 (r * P.Q + q)) = δ * P.w q / 2 := by
    intro q hq
    have h1 := (hF (fun _ => false) q hq).2.2
    rw [ite_eq_right hr, add_zero] at h1
    exact h1
  set T := (Finset.range P.Q).image fun q => tick (0 : Fin (P.last R + 1)) (r * P.Q + q) with hT
  have h1 := Exposure.layer_nonquiet_bound (finRotate (P.last R + 1)) (P.ma R) (P.mb R)
    (Field.pins (Pattern.inside B Λ D) 0 i F) (P.rate R δ) (P.rate_unit R hδ) T
  have h2 : ∑ t ∈ T, 2 * P.rate R δ t ≤ δ * P.Q := by
    calc ∑ t ∈ T, 2 * P.rate R δ t
        ≤ ∑ q ∈ Finset.range P.Q, 2 * P.rate R δ (tick 0 (r * P.Q + q)) :=
          Finset.sum_image_le_of_nonneg (f := fun t => 2 * P.rate R δ t) fun t _ => by
            have := (P.rate_unit R hδ t).1
            linarith
      _ ≤ ∑ q ∈ Finset.range P.Q, δ := by
          apply Finset.sum_le_sum
          intro q hq
          have hq' := Finset.mem_range.mp hq
          rw [hrate q hq']
          have h3 := mul_le_mul_of_nonneg_left (P.w_unit hq').2 hδ.1
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have h1' : (∑ base, if ∃ t ∈ T, base t = true then P.prob R δ D i F base else 0) ≤
      ∑ t ∈ T, 2 * P.rate R δ t := by
    unfold Pattern.prob
    convert h1 using 2
    all_goals first | (ext; simp) | congr!
  refine le_trans (Finset.sum_le_sum fun base _ => ?_) (h1'.trans h2)
  have h0 := P.prob_nonneg hδ D i F base
  by_cases hq : (P.env R δ hδ D i F base).Quiet P.a P.b P.w P.Q δ (r * P.Q)
  · rw [ind_false (not_not.mpr hq), mul_zero]
    split_ifs
    exacts [h0, le_rfl]
  · have h3 : ∃ t ∈ T, base t = true := by
      by_contra hno
      apply hq
      intro q hq'
      obtain ⟨h4, h5, h6⟩ := hF base q hq'
      rw [ite_eq_right hr, add_zero] at h6
      refine ⟨h4, h5, h6, ?_⟩
      by_contra h7
      exact hno ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq'),
        (Bool.not_eq_false _).mp h7⟩
    rw [ind_true hq, ite_eq_left h3, mul_one]

/-! ### Powers of a large inverse temperature -/

section Numbers
open Filter Real

/-- A larger power wins against every constant. -/
lemma ev_pow (c : ℝ) {a b : ℝ} (h : a < b) : ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop c,
    eventually_gt_atTop 0] with x h1 h0
  calc c * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right h1 (rpow_nonneg h0.le _)
    _ = x ^ b := by rw [← rpow_add h0]; congr 1; ring

/-- A stretched exponential wins against every power. -/
lemma ev_exp (c : ℝ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * exp (-(q * x ^ ε)) ≤ x ^ b := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop hq (b / ε)).bound
    (show 0 < (|c| + 1)⁻¹ by positivity)
  filter_upwards [(tendsto_rpow_atTop hε).eventually h1, eventually_gt_atTop 0] with x h2 h0
  rw [← rpow_mul h0.le, mul_div_cancel₀ _ hε.ne', norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (rpow_nonneg h0.le _), neg_mul] at h2
  have h3 : 0 < exp (-(q * x ^ ε)) := exp_pos _
  have h4 : (0 : ℝ) < |c| + 1 := by positivity
  have h5 : (|c| + 1) * exp (-(q * x ^ ε)) ≤ x ^ b := by
    have h6 := mul_le_mul_of_nonneg_left h2 h4.le
    rwa [mul_inv_cancel_left₀ h4.ne'] at h6
  have h7 : c * exp (-(q * x ^ ε)) ≤ (|c| + 1) * exp (-(q * x ^ ε)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) h3.le
  exact h7.trans h5

variable {d : ℕ} {D : ℝ}

/-- The price of the crowded points: `β` blocks, `S ^ d` points, `2 d` exposed slots near one point. -/
lemma crowded_small (hD : (d : ℝ) = D) (hd : 0 < D) {c₁ ℓ G : ℝ} (_hc : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (hG : 0 ≤ G) : ∀ᶠ β : ℝ in atTop, ∀ S R₁ : ℝ, 0 ≤ S → 0 ≤ R₁ → R₁ ≤ c₁ * β ^ (1 / (100 * D)) →
      3 * β * ((3 * S) ^ d * (((3 * R₁) ^ d * ℓ) ^ (2 * d) * (G * β ^ (-(D / 2))) ^ (2 * d))) ≤
        S ^ d * β ^ (1 + D / 20 - D ^ 2) / 8 := by
  filter_upwards [ev_pow (8 * (3 * 3 ^ d * ((3 * c₁) ^ d * ℓ) ^ (2 * d) * G ^ (2 * d)))
    (show 1 + D / 50 - D ^ 2 < 1 + D / 20 - D ^ 2 by linarith), eventually_gt_atTop 0]
    with β h1 h0 S R₁ hS hR hRc
  have h2 : (3 * R₁) ^ d ≤ (3 * c₁) ^ d * (β ^ (1 / (100 * D))) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : ((3 * R₁) ^ d * ℓ) ^ (2 * d) ≤
      ((3 * c₁) ^ d * ℓ) ^ (2 * d) * ((β ^ (1 / (100 * D))) ^ d) ^ (2 * d) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc (3 * R₁) ^ d * ℓ ≤ (3 * c₁) ^ d * (β ^ (1 / (100 * D))) ^ d * ℓ :=
          mul_le_mul_of_nonneg_right h2 hℓ
      _ = _ := by ring
  have h4 : β * (((β ^ (1 / (100 * D))) ^ d) ^ (2 * d) * (β ^ (-(D / 2))) ^ (2 * d)) =
      β ^ (1 + D / 50 - D ^ 2) := by
    rw [← rpow_natCast (β ^ (1 / (100 * D))) d, ← rpow_natCast _ (2 * d),
      ← rpow_natCast (β ^ (-(D / 2))) (2 * d), ← rpow_mul h0.le, ← rpow_mul h0.le,
      ← rpow_mul h0.le, ← rpow_add h0]
    nth_rewrite 1 [← rpow_one β]
    rw [← rpow_add h0]
    congr 1
    push_cast
    rw [hD]
    field_simp
    ring
  calc _ ≤ 3 * β * ((3 * S) ^ d * ((((3 * c₁) ^ d * ℓ) ^ (2 * d) *
          ((β ^ (1 / (100 * D))) ^ d) ^ (2 * d)) * (G * β ^ (-(D / 2))) ^ (2 * d))) := by gcongr
    _ = S ^ d * (8 * (3 * 3 ^ d * ((3 * c₁) ^ d * ℓ) ^ (2 * d) * G ^ (2 * d)) *
          (β * (((β ^ (1 / (100 * D))) ^ d) ^ (2 * d) * (β ^ (-(D / 2))) ^ (2 * d)))) / 8 := by
        rw [mul_pow 3 S, mul_pow G]
        ring
    _ ≤ _ := by
        rw [h4]
        gcongr

/-- The price of a stretched exponential for each of `S ^ d` slots in `β` blocks. -/
lemma exp_small (c : ℝ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ S : ℝ, 0 ≤ S →
      c * S ^ d * (β * exp (-(q * β ^ ε))) ≤ S ^ d * β ^ (1 + D / 20 - D ^ 2) / 8 := by
  filter_upwards [ev_exp (8 * c) hq hε (D / 20 - D ^ 2), eventually_gt_atTop 0] with β h1 h0 S hS
  have h2 : β ^ (1 + D / 20 - D ^ 2) = β * β ^ (D / 20 - D ^ 2) := by
    rw [show 1 + D / 20 - D ^ 2 = 1 + (D / 20 - D ^ 2) by ring, rpow_add h0, rpow_one]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ S ^ d * β by positivity)
  rw [h2]
  linarith

/-- The first part of the price of the irregular slices. -/
lemma irregular_small (hD : (d : ℝ) = D) (hd : 0 < D) {G : ℝ} (hG : 0 ≤ G) :
    ∀ᶠ β : ℝ in atTop, ∀ S r : ℝ, 1 ≤ S → S ≤ β ^ (7 / 4 : ℝ) → 0 ≤ r →
      r ≤ 2 * S ^ (41 / 40 : ℝ) →
        8 * β * (G * (r ^ d * β ^ (-(D ^ 2)))) ≤ S ^ d * β ^ (1 + D / 20 - D ^ 2) / 8 := by
  filter_upwards [ev_pow (8 * (8 * G * 2 ^ d))
    (show 1 + 7 / 160 * D - D ^ 2 < 1 + D / 20 - D ^ 2 by linarith), eventually_gt_atTop 0]
    with β h1 h0 S r hS hSβ hr hrS
  have hS0 : 0 < S := by linarith
  have h2 : S ^ (41 / 40 : ℝ) ≤ S * β ^ (7 / 160 : ℝ) := by
    have h3 := rpow_le_rpow hS0.le hSβ (show (0 : ℝ) ≤ 1 / 40 by norm_num)
    rw [← rpow_mul h0.le] at h3
    rw [show (41 / 40 : ℝ) = 1 + 1 / 40 by norm_num, rpow_add hS0, rpow_one,
      show (7 / 160 : ℝ) = 7 / 4 * (1 / 40) by norm_num]
    exact mul_le_mul_of_nonneg_left h3 hS0.le
  have h3 : r ^ d ≤ 2 ^ d * S ^ d * (β ^ (7 / 160 : ℝ)) ^ d := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ hr (by linarith) _
  have h4 : β * ((β ^ (7 / 160 : ℝ)) ^ d * β ^ (-(D ^ 2))) = β ^ (1 + 7 / 160 * D - D ^ 2) := by
    rw [← rpow_natCast, ← rpow_mul h0.le, ← rpow_add h0]
    nth_rewrite 1 [← rpow_one β]
    rw [← rpow_add h0, hD]
    congr 1
    ring
  calc _ ≤ 8 * β * (G * (2 ^ d * S ^ d * (β ^ (7 / 160 : ℝ)) ^ d * β ^ (-(D ^ 2)))) := by gcongr
    _ = S ^ d * (8 * (8 * G * 2 ^ d) *
          (β * ((β ^ (7 / 160 : ℝ)) ^ d * β ^ (-(D ^ 2))))) / 8 := by ring
    _ ≤ _ := by
        rw [h4]
        gcongr

/-- The second part of the price of the irregular slices. -/
lemma irregular_tail (hd : 0 < D) {G β S r : ℝ} (hG : 0 ≤ G) (hS : 1 ≤ S)
    (hβS : β ≤ S) (hr : S ^ (41 / 40 : ℝ) ≤ r) :
    8 * β * (G * r ^ (-(4 * D))) ≤ 8 * G * S ^ (1 - 4 * D) := by
  have hS0 : 0 < S := by linarith
  have h1 : S ≤ r := by
    refine le_trans ?_ hr
    nth_rewrite 1 [← rpow_one S]
    exact rpow_le_rpow_of_exponent_le hS (by norm_num)
  have h2 : r ^ (-(4 * D)) ≤ S ^ (-(4 * D)) := rpow_le_rpow_of_nonpos hS0 h1 (by linarith)
  have h3 : S ^ (1 - 4 * D) = S * S ^ (-(4 * D)) := by
    rw [sub_eq_add_neg, rpow_add hS0, rpow_one]
  have h4 : 0 ≤ r ^ (-(4 * D)) := rpow_nonneg (by linarith) _
  have h5 := mul_le_mul hβS h2 h4 hS0.le
  rw [h3]
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 8 * G by positivity)
  linarith

/-- The radius `S ^ (41 / 40)` is large enough for the charge bound on balls of radius `C₂ * S`. -/
lemma scale_fits {k : ℕ} (hk : 2 ≤ k) (C₂ : ℝ) (r₀ : ℕ) :
    ∀ᶠ S : ℝ in atTop, ∀ s r : ℕ, (s : ℝ) ≤ C₂ * S → S ^ (41 / 40 : ℝ) ≤ r →
      r₀ ≤ r ∧ 4 * s ≤ r ∧ (s : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ ((k : ℝ) - 1 - 1 / 50) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  filter_upwards [ev_pow (4 * C₂) (show (1 : ℝ) < 41 / 40 by norm_num),
    ev_pow (C₂ ^ (k - 1)) (show ((k - 1 : ℕ) : ℝ) < 41 / 40 * ((k : ℝ) - 1 - 1 / 50) by
      rw [hcast]; linarith),
    eventually_ge_atTop 1, eventually_ge_atTop (r₀ : ℝ)] with S h1 h2 hS hSr s r hs hr
  have hS0 : 0 < S := by linarith
  have h3 : S ≤ S ^ (41 / 40 : ℝ) := by
    nth_rewrite 1 [← rpow_one S]
    exact rpow_le_rpow_of_exponent_le hS (by norm_num)
  rw [rpow_one] at h1
  refine ⟨by exact_mod_cast hSr.trans (h3.trans hr), ?_, ?_⟩
  · have h4 : (4 : ℝ) * s ≤ r := by linarith
    exact_mod_cast h4
  · calc (s : ℝ) ^ (k - 1) ≤ (C₂ * S) ^ (k - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hs _
      _ = C₂ ^ (k - 1) * S ^ ((k - 1 : ℕ) : ℝ) := by rw [mul_pow, rpow_natCast]
      _ ≤ (S ^ (41 / 40 : ℝ)) ^ ((k : ℝ) - 1 - 1 / 50) := by rwa [← rpow_mul hS0.le]
      _ ≤ _ := rpow_le_rpow (rpow_nonneg hS0.le _) hr (by linarith)

end Numbers

end HeisenbergDyson
