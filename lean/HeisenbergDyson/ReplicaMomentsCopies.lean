-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaMomentsCompress
public import HeisenbergDyson.CrossTilt
public import HeisenbergDyson.SiteEnergy

@[expose] public section

/-!
# Several copies of the sites

The square of a sum over the copies, compressed to the spins, is the sum of the squares in the copies
and of the products over pairs of copies. The exchange on independent copies is the sum of the
exchanges.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open OAI.Heisenberg HeisenbergDyson.LeeYang

namespace HeisenbergDyson


variable {X Y : Type} [Fintype X] [Fintype Y] {ℓ : ℕ}

/-! ### Matrices at given sites -/

lemma placed_add (ι : Y → X) (A B : Observable Y ℓ) :
    placed ι (A + B) = placed ι A + placed ι B := by
  ext σ τ
  simp only [placed, Matrix.add_apply]
  split_ifs <;> simp

lemma placed_neg (ι : Y → X) (A : Observable Y ℓ) : placed ι (-A) = -placed ι A := by
  ext σ τ
  simp only [placed, Matrix.neg_apply]
  split_ifs <;> simp

lemma placed_sub (ι : Y → X) (A B : Observable Y ℓ) :
    placed ι (A - B) = placed ι A - placed ι B := by
  rw [sub_eq_add_neg, placed_add, placed_neg, sub_eq_add_neg]

lemma placed_one (ι : Y → X) : placed ι (1 : Observable Y ℓ) = 1 := by
  ext σ τ
  simp only [placed, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · refine (h (funext fun x => ?_)).elim
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := hx
        exact congrFun h2 y
      · exact h1 x hx
    · rfl
    · rfl

lemma placed_mul' {ι : Y → X} (hι : Function.Injective ι) [F : Fintype (Y → Fin (ℓ + 1))]
    [F' : Fintype (X → Fin (ℓ + 1))] (A B : Observable Y ℓ) :
    placed ι (A * B) = placed ι A * placed ι B := by
  have h := placed_mul hι A B
  convert h using 1
  · congr!
  · congr!

lemma inCopy_injective {j : ℕ} (a : Fin j) : Function.Injective (fun x : X => (x, a)) :=
  fun _ _ h => congrArg Prod.fst h

lemma copies_add (j : ℕ) (A B : Observable X ℓ) : copies j (A + B) = copies j A + copies j B := by
  simp only [copies, placed_add, Finset.sum_add_distrib]

lemma copies_sub (j : ℕ) (A B : Observable X ℓ) : copies j (A - B) = copies j A - copies j B := by
  simp only [copies, placed_sub, Finset.sum_sub_distrib]

lemma copies_smul (j : ℕ) (c : ℂ) (A : Observable X ℓ) : copies j (c • A) = c • copies j A := by
  simp only [copies, placed_smul_siteEnergy, Finset.smul_sum]

lemma copies_one (j : ℕ) : copies j (1 : Observable X ℓ) = (j : ℂ) • 1 := by
  simp only [copies, placed_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

/-! ### The square of a sum over the copies -/

/-- The slot sum of the copy `a`. -/
private def slotCopy {j : ℕ} (v : X × Fin ℓ → ℝ) (b : Fin 3) (a : Fin j) :
    Matrix (((X × Fin j) × Fin ℓ) → Bool) (((X × Fin j) × Fin ℓ) → Bool) ℂ :=
  ∑ p : X × Fin ℓ, (v p : ℂ) • atSlot ((p.1, a), p.2) (slotSpin b)

private lemma slotSum_copies {j : ℕ} (v : X × Fin ℓ → ℝ) (b : Fin 3) :
    slotSum (fun i : (X × Fin j) × Fin ℓ => v (i.1.1, i.2)) b = ∑ a : Fin j, slotCopy v b a := by
  unfold slotSum slotCopy
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

/-- The mean over the slots of a site, in the copy `a`. -/
def meanCoef {j : ℕ} (v : X × Fin ℓ → ℝ) (a : Fin j) : X × Fin j → ℂ := fun p =>
  if p.2 = a then (((ℓ : ℝ)⁻¹ * ∑ i, v (p.1, i) : ℝ) : ℂ) else 0

private lemma spinField_mean {j : ℕ} (v : X × Fin ℓ → ℝ) (b : Fin 3) (a : Fin j) :
    spinField ℓ b (meanCoef v a) = ∑ p : X × Fin ℓ, (v p : ℂ) •
      atSite ((p.1, a) : X × Fin j) ((ℓ : ℂ)⁻¹ • spinMatrix ℓ b) := by
  unfold spinField
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single a, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [meanCoef, if_true, atSite_smul, smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_mul]
    congr 1
    push_cast
    ring
  · intro c _ hc
    simp [meanCoef, hc]
  · simp

private lemma slotCopy_mul {j : ℕ} (v : X × Fin ℓ → ℝ) (b : Fin 3) (a a' : Fin j) :
    compress ℓ (slotCopy v b a * slotCopy v b a') = ∑ p : X × Fin ℓ, ∑ q : X × Fin ℓ,
      ((v p : ℂ) * v q) • compress ℓ (atSlot ((p.1, a), p.2) (slotSpin b) *
        atSlot ((q.1, a'), q.2) (slotSpin b)) := by
  unfold slotCopy
  rw [Finset.sum_mul_sum, compress_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [compress_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, compress_smul]

private lemma compress_copy_ne {j : ℕ} (v : X × Fin ℓ → ℝ) (b : Fin 3) {a a' : Fin j} (h : a ≠ a') :
    compress ℓ (slotCopy v b a * slotCopy v b a') =
      spinField ℓ b (meanCoef v a) * spinField ℓ b (meanCoef v a') := by
  rw [slotCopy_mul, spinField_mean, spinField_mean, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have h1 : ((p.1, a) : X × Fin j) ≠ (q.1, a') := fun h1 => h (congrArg Prod.snd h1)
  rw [compress_pair_ne' h1, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]

private lemma compress_pair_copy {j : ℕ} (b : Fin 3) (a : Fin j) (p q : X × Fin ℓ) :
    compress ℓ (atSlot (((p.1, a) : X × Fin j), p.2) (slotSpin b) *
        atSlot (((q.1, a) : X × Fin j), q.2) (slotSpin b)) =
      placed (fun x => (x, a)) (compress ℓ (atSlot p (slotSpin b) * atSlot q (slotSpin b))) := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  by_cases h : x = y
  · subst h
    rw [compress_pair_same', compress_pair_same', placed_atSite (inCopy_injective a)]
  · have h1 : ((x, a) : X × Fin j) ≠ (y, a) := fun h1 => h (congrArg Prod.fst h1)
    rw [compress_pair_ne' h, compress_pair_ne' h1, placed_mul' (inCopy_injective a), placed_atSite (inCopy_injective a),
      placed_atSite (inCopy_injective a)]

private lemma compress_copy_same {j : ℕ} (v : X × Fin ℓ → ℝ) (b : Fin 3) (a : Fin j) :
    compress ℓ (slotCopy v b a * slotCopy v b a) =
      placed (fun x => (x, a)) (compress ℓ (slotSum v b ^ 2)) := by
  rw [slotCopy_mul, sq, slotSum, Finset.sum_mul_sum, compress_sum, placed_sum_siteEnergy]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [compress_sum, placed_sum_siteEnergy]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, compress_smul, placed_smul_siteEnergy, compress_pair_copy]

/-- **The square of a sum over the copies.** -/
theorem compress_square_copies (j : ℕ) (v : X × Fin ℓ → ℝ) (b : Fin 3) :
    compress ℓ (slotSum (fun i : (X × Fin j) × Fin ℓ => v (i.1.1, i.2)) b ^ 2) =
      copies j (compress ℓ (slotSum v b ^ 2)) + ∑ a : Fin j, ∑ a' : Fin j,
        if a = a' then 0 else spinField ℓ b (meanCoef v a) * spinField ℓ b (meanCoef v a') := by
  rw [slotSum_copies, sq, Finset.sum_mul_sum, compress_sum, copies, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [compress_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), compress_copy_same,
    ← Finset.add_sum_erase _ (fun a' => if a = a' then 0 else
      spinField ℓ b (meanCoef v a) * spinField ℓ b (meanCoef v a')) (Finset.mem_univ a), if_pos rfl,
    zero_add]
  congr 1
  refine Finset.sum_congr rfl fun a' ha' => ?_
  have h : a ≠ a' := (Finset.ne_of_mem_erase ha').symm
  rw [if_neg h, compress_copy_ne v b h]

/-! ### Independent copies of the exchange -/

/-- **The exchange on independent copies.** -/
theorem spinExchange_copies (j : ℕ) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) :
    (spinExchange ℓ (copyWeight j c)).map Complex.ofReal =
      copies j (∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) -
        ((j * groundWeight ℓ c : ℝ) : ℂ) • 1 := by
  have h0 : ∀ p : X × Fin j, copyWeight j c p p = 0 := fun p => by simp [copyWeight, hc]
  have h1 := sum_spinDot ℓ (copyWeight j c) h0
  have h2 : ∑ p : X × Fin j, ∑ q : X × Fin j, ((copyWeight j c p q : ℝ) : ℂ) • spinDot ℓ p q =
      copies j (∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, copies]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [placed_sum_siteEnergy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [placed_sum_siteEnergy, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [placed_smul_siteEnergy, placed_spinDot (inCopy_injective a), Finset.sum_eq_single a]
    · simp [copyWeight]
    · intro a' _ ha'
      simp [copyWeight, ha'.symm]
    · simp
  have h3 : groundWeight ℓ (copyWeight j c) = j * groundWeight ℓ c := by
    have h4 (x : X) (a : Fin j) : ∑ q : X × Fin j, (copyWeight j c (x, a) q : ℝ) = ∑ y, (c x y : ℝ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [copyWeight]
      · intro a' _ ha'
        simp [copyWeight, ha'.symm]
      · simp
    rw [groundWeight, groundWeight, Fintype.sum_prod_type]
    simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [h2, h3] at h1
  rw [h1, add_sub_cancel_right]

end HeisenbergDyson
