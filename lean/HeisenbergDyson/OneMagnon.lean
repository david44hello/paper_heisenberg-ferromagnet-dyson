-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PartitionPoly

@[expose] public section

/-!
# The one-magnon sector

On the configurations with exactly one deviation the exchange matrix is the generator of a walk of
the deviation. So the linear coefficient of the partition polynomial is the trace of the exponential
of this generator.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots
  OAI.Heisenberg.SlotTensor

namespace HeisenbergDyson.LeeYang

variable {X : Type} [Fintype X]

/-- The generator of the walk of one deviation: the jump rate from `x` to `y` is
`(ℓ / 2) (c x y + c y x)`. -/
def magnonGenerator (ℓ : ℕ) (c : X → X → ℝ≥0) : Matrix X X ℝ :=
  Matrix.of (fun x y => (ℓ : ℝ) / 2 * ((c x y : ℝ) + c y x)) -
    Matrix.diagonal fun x => ∑ y, (ℓ : ℝ) / 2 * ((c x y : ℝ) + c y x)

/-! ### Entries of one bond -/

/-- The entries of a product of two one-site operators at different sites. -/
private lemma pair_entry {α : Type} [Fintype α] [DecidableEq α] [DecidableEq X] {x y : X}
    (h : x ≠ y) (A B : Matrix α α ℝ) (σ τ : X → α) :
    (onsite x A * onsite y B) σ τ =
      if ∀ z, z ≠ x → z ≠ y → σ z = τ z then A (σ x) (τ x) * B (σ y) (τ y) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ x (τ x))]
  · rw [local_entry_ite, local_entry_ite,
      ite_eq_left (fun z hz => (Function.update_of_ne hz _ _).symm)]
    simp only [Function.update_self, Function.update_of_ne h.symm]
    by_cases hz : ∀ z, z ≠ x → z ≠ y → σ z = τ z
    · rw [ite_eq_left hz, ite_eq_left]
      intro z hzy
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]; exact hz z hzx hzy
    · rw [ite_eq_right hz, ite_eq_right, mul_zero]
      intro hh
      apply hz
      intro z hzx hzy
      have := hh z hzy
      rwa [Function.update_of_ne hzx] at this
  · intro ρ _ hρ
    rw [local_entry_ite, local_entry_ite]
    by_cases h1 : ∀ z, z ≠ x → σ z = ρ z
    · rw [ite_eq_right (c := ∀ z, z ≠ y → ρ z = τ z), mul_zero]
      intro h2
      apply hρ
      funext z
      by_cases hzx : z = x
      · subst hzx; rw [Function.update_self]; exact h2 z h
      · rw [Function.update_of_ne hzx]; exact (h1 z hzx).symm
    · rw [ite_eq_right h1, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

private lemma bond_entry [DecidableEq X] (ℓ : ℕ) {x y : X} (h : x ≠ y) (σ τ : X → Fin (ℓ + 1)) :
    spinBond ℓ x y σ τ = if ∀ z, z ≠ x → z ≠ y → σ z = τ z then
      1 / 2 * (physicalPlus ℓ (σ x) (τ x) * physicalPlus ℓ (τ y) (σ y) +
        physicalPlus ℓ (τ x) (σ x) * physicalPlus ℓ (σ y) (τ y)) +
        physicalZ ℓ (σ x) (τ x) * physicalZ ℓ (σ y) (τ y) else 0 := by
  rw [spinBond, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, pair_entry h, pair_entry h,
    pair_entry h]
  split_ifs <;> simp

private lemma bond_symm [DecidableEq X] (ℓ : ℕ) {x y : X} (h : x ≠ y) :
    spinBond ℓ x y = spinBond ℓ y x := by
  rw [spinBond, spinBond, (local_commute h (physicalPlus ℓ) (physicalPlus ℓ)ᵀ).eq,
    (local_commute h (physicalPlus ℓ)ᵀ (physicalPlus ℓ)).eq,
    (local_commute h (physicalZ ℓ) (physicalZ ℓ)).eq, add_comm (onsite y (physicalPlus ℓ)ᵀ * _)]

/-! ### The configurations with one deviation -/

/-- The level below the top one. -/
private def below (ℓ : ℕ) : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩

/-- The configuration with one deviation, at the site `x`. -/
private def oneDown (ℓ : ℕ) (x : X) : X → Fin (ℓ + 1) :=
  fun z => if z = x then below ℓ else Fin.last ℓ

omit [Fintype X] in
private lemma oneDown_self (ℓ : ℕ) (x : X) : oneDown ℓ x x = below ℓ := ite_eq_left rfl

omit [Fintype X] in
private lemma oneDown_ne (ℓ : ℕ) {x z : X} (h : z ≠ x) : oneDown ℓ x z = Fin.last ℓ := ite_eq_right h

private lemma below_ne_last {ℓ : ℕ} (hℓ : 0 < ℓ) : below ℓ ≠ Fin.last ℓ := by
  intro h
  have := congrArg Fin.val h
  simp only [below, Fin.val_last] at this
  omega

omit [Fintype X] in
private lemma oneDown_injective {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Function.Injective (oneDown ℓ : X → X → Fin (ℓ + 1)) := by
  intro x y h
  by_contra hxy
  have h1 := congrFun h x
  rw [oneDown_self, oneDown_ne ℓ hxy] at h1
  exact below_ne_last hℓ h1

private lemma deviations_oneDown {ℓ : ℕ} (hℓ : 0 < ℓ) (x : X) : deviations ℓ (oneDown ℓ x) = 1 := by
  rw [deviations, Finset.sum_eq_single x]
  · rw [oneDown_self, below]
    change ℓ - (ℓ - 1) = 1
    omega
  · intro z _ hz
    rw [oneDown_ne ℓ hz, Fin.val_last, Nat.sub_self]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma exists_oneDown {ℓ : ℕ} {k : X → Fin (ℓ + 1)} (h : deviations ℓ k = 1) :
    ∃ x, k = oneDown ℓ x := by
  have hne : ∃ x, ℓ - (k x).val ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [deviations, Finset.sum_eq_zero fun x _ => hc x] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := hne
  have hsplit : (ℓ - (k x).val) + ∑ z ∈ Finset.univ.erase x, (ℓ - (k z).val) = 1 := by
    rw [Finset.add_sum_erase _ (fun z => ℓ - (k z).val) (Finset.mem_univ x)]
    exact h
  have hrest : ∑ z ∈ Finset.univ.erase x, (ℓ - (k z).val) = 0 := by omega
  refine ⟨x, funext fun z => ?_⟩
  by_cases hz : z = x
  · subst hz
    rw [oneDown_self]
    apply Fin.ext
    simp only [below]
    omega
  · rw [oneDown_ne ℓ hz]
    apply Fin.ext
    have h0 := Finset.sum_eq_zero_iff.mp hrest z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)
    have hlt := (k z).isLt
    rw [Fin.val_last]
    omega

omit [Fintype X] in
/-- A configuration is `oneDown ℓ u` when it agrees with it off two sites and at these sites. -/
private lemma eq_oneDown_iff (ℓ : ℕ) (x y u : X) (σ : X → Fin (ℓ + 1)) :
    σ = oneDown ℓ u ↔ (∀ z, z ≠ x → z ≠ y → σ z = oneDown ℓ u z) ∧
      σ x = oneDown ℓ u x ∧ σ y = oneDown ℓ u y := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
  · rintro ⟨h, hx, hy⟩
    funext z
    by_cases hzx : z = x
    · rw [hzx, hx]
    · by_cases hzy : z = y
      · rw [hzy, hy]
      · exact h z hzx hzy

/-! ### One-site entries at the two top levels -/

private lemma plus_last (ℓ : ℕ) (m : Fin (ℓ + 1)) : physicalPlus ℓ m (Fin.last ℓ) = 0 := by
  rw [physicalPlus, ite_eq_right]
  have := m.isLt
  rw [Fin.val_last]
  omega

private lemma plus_below {ℓ : ℕ} (hℓ : 0 < ℓ) (m : Fin (ℓ + 1)) :
    physicalPlus ℓ m (below ℓ) = if m = Fin.last ℓ then Real.sqrt ℓ else 0 := by
  have hiff : m.val = (below ℓ).val + 1 ↔ m = Fin.last ℓ := by
    rw [Fin.ext_iff, Fin.val_last]
    simp only [below]
    omega
  have hval : (((ℓ - (below ℓ).val : ℕ) : ℝ) * ((below ℓ).val + 1)) = ℓ := by
    have h1 : ℓ - (below ℓ).val = 1 := by simp only [below]; omega
    have h2 : (below ℓ).val + 1 = ℓ := by simp only [below]; omega
    rw [h1, Nat.cast_one, one_mul]
    exact_mod_cast h2
  rw [physicalPlus, hval]
  simp only [hiff]

private lemma last_plus {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin (ℓ + 1)) :
    physicalPlus ℓ (Fin.last ℓ) k = if k = below ℓ then Real.sqrt ℓ else 0 := by
  by_cases h : k = below ℓ
  · rw [h, plus_below hℓ, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, physicalPlus, ite_eq_right]
    intro hk
    apply h
    apply Fin.ext
    rw [Fin.val_last] at hk
    simp only [below]
    omega

private lemma z_entry (ℓ : ℕ) (m k : Fin (ℓ + 1)) :
    physicalZ ℓ m k = if m = k then (k.val : ℝ) - ℓ / 2 else 0 := by
  rw [physicalZ, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

private lemma below_val {ℓ : ℕ} (hℓ : 0 < ℓ) : ((below ℓ).val : ℝ) = ℓ - 1 := by
  simp only [below]
  rw [Nat.cast_sub hℓ, Nat.cast_one]

/-! ### One bond on the configurations with one deviation -/

/-- A deviation away from the bond. -/
private lemma bond_off [DecidableEq X] (ℓ : ℕ) {x y u : X} (h : x ≠ y) (hx : x ≠ u) (hy : y ≠ u)
    (σ : X → Fin (ℓ + 1)) :
    spinBond ℓ x y σ (oneDown ℓ u) = if σ = oneDown ℓ u then (ℓ : ℝ) ^ 2 / 4 else 0 := by
  simp only [bond_entry ℓ h, eq_oneDown_iff ℓ x y u σ]
  rw [oneDown_ne ℓ hx, oneDown_ne ℓ hy, plus_last,
    plus_last, z_entry, z_entry, Fin.val_last]
  by_cases h0 : ∀ z, z ≠ x → z ≠ y → σ z = oneDown ℓ u z
  · by_cases h1 : σ x = Fin.last ℓ
    · by_cases h2 : σ y = Fin.last ℓ
      · simp only [eq_true h0, h1, h2, ite_true, true_and]
        ring
      · simp [eq_true h0, h1, h2]
    · simp [eq_true h0, h1]
  · simp only [eq_false h0, ite_false, false_and]

/-- A deviation at the first site of the bond. -/
private lemma bond_on [DecidableEq X] {ℓ : ℕ} (hℓ : 0 < ℓ) {x y : X} (h : x ≠ y)
    (σ : X → Fin (ℓ + 1)) :
    spinBond ℓ x y σ (oneDown ℓ x) =
      (if σ = oneDown ℓ x then (ℓ : ℝ) ^ 2 / 4 - ℓ / 2 else 0) +
        if σ = oneDown ℓ y then (ℓ : ℝ) / 2 else 0 := by
  have hagree : (∀ z, z ≠ x → z ≠ y → σ z = oneDown ℓ y z) ↔
      ∀ z, z ≠ x → z ≠ y → σ z = oneDown ℓ x z := by
    refine forall_congr' fun z => forall_congr' fun hzx => forall_congr' fun hzy => ?_
    rw [oneDown_ne ℓ hzx, oneDown_ne ℓ hzy]
  have hs : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (Nat.cast_nonneg ℓ)
  simp only [bond_entry ℓ h, eq_oneDown_iff ℓ x y x σ, eq_oneDown_iff ℓ x y y σ, hagree]
  rw [oneDown_self, oneDown_self, oneDown_ne ℓ h, oneDown_ne ℓ h.symm, plus_last, plus_below hℓ, last_plus hℓ,
    z_entry, z_entry, Fin.val_last, below_val hℓ]
  have hne := below_ne_last hℓ
  by_cases h0 : ∀ z, z ≠ x → z ≠ y → σ z = oneDown ℓ x z
  · by_cases h1 : σ x = Fin.last ℓ
    · by_cases h2 : σ y = below ℓ
      · simp only [eq_true h0, h1, h2, hne, hne.symm, ite_true, ite_false, true_and, and_true,
          false_and, hs]
        ring
      · simp [eq_true h0, h1, h2, hne.symm]
    · by_cases h3 : σ x = below ℓ
      · by_cases h2 : σ y = Fin.last ℓ
        · simp only [eq_true h0, h2, h3, hne, ite_true, ite_false, true_and, and_true, false_and]
          ring
        · simp [eq_true h0, h2, h3, hne]
      · simp [eq_true h0, h1, h3]
  · simp only [eq_false h0, ite_false, false_and, add_zero]

/-- One bond acts on the configurations with one deviation as `-(ℓ / 2)` times the square of the
difference between its two sites. -/
private lemma bond_column [DecidableEq X] {ℓ : ℕ} (hℓ : 0 < ℓ) {x y : X} (h : x ≠ y) (u : X)
    (σ : X → Fin (ℓ + 1)) :
    spinBond ℓ x y σ (oneDown ℓ u) - (ℓ : ℝ) ^ 2 / 4 * (if σ = oneDown ℓ u then 1 else 0) =
      -((ℓ : ℝ) / 2) * (((if σ = oneDown ℓ x then 1 else 0) - if σ = oneDown ℓ y then 1 else 0) *
        ((if x = u then 1 else 0) - if y = u then 1 else 0)) := by
  by_cases hx : x = u
  · subst hx
    rw [bond_on hℓ h, ite_eq_left rfl, ite_eq_right h.symm]
    split_ifs <;> ring
  · by_cases hy : y = u
    · subst hy
      rw [bond_symm ℓ h, bond_on hℓ h.symm, ite_eq_right h, ite_eq_left rfl]
      split_ifs <;> ring
    · rw [bond_off ℓ h hx hy, ite_eq_right hx, ite_eq_right hy]
      split_ifs <;> ring

/-! ### The exchange matrix on the configurations with one deviation -/

/-- The columns of the configurations with one deviation. -/
private def columns (ℓ : ℕ) : Matrix (X → Fin (ℓ + 1)) X ℝ :=
  Matrix.of fun σ u => if σ = oneDown ℓ u then 1 else 0

private lemma mul_columns {Z : Type*} (ℓ : ℕ) (A : Matrix Z (X → Fin (ℓ + 1)) ℝ) (i : Z) (u : X) :
    (A * (columns ℓ : Matrix (X → Fin (ℓ + 1)) X ℝ)) i u = A i (oneDown ℓ u) := by
  simp [Matrix.mul_apply, columns]

private lemma exchange_column {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0) (σ : X → Fin (ℓ + 1))
    (u : X) :
    spinExchange ℓ c σ (oneDown ℓ u) = ∑ x, ∑ y, (c x y : ℝ) *
      (-((ℓ : ℝ) / 2) * ((columns ℓ σ x - columns ℓ σ y) *
        ((if x = u then 1 else 0) - if y = u then 1 else 0))) := by
  rw [spinExchange, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst h
    simp
  · simp only [columns, Matrix.of_apply]
    rw [← bond_column hℓ h u σ, ite_eq_right h, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul]

/-- The quadratic form of the walk, summed over the pairs of sites. -/
private lemma sum_pairs (r : ℝ) (w : X → X → ℝ) (d : X → ℝ) (u : X) :
    ∑ x, ∑ y, w x y * (-r * ((d x - d y) * ((if x = u then 1 else 0) - if y = u then 1 else 0))) =
      ∑ v, d v * (r * (w v u + w u v)) - d u * ∑ y, r * (w u y + w y u) := by
  have h1 : ∑ x, ∑ y, w x y * (-r * ((d x - d y) * (if x = u then 1 else 0))) =
      ∑ y, w u y * (-r * (d u - d y)) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hx; simp [hx]
    · intro hn; exact absurd (Finset.mem_univ u) hn
  have h2 : ∑ x, ∑ y, w x y * (-r * ((d x - d y) * (if y = u then 1 else 0))) =
      ∑ x, w x u * (-r * (d x - d u)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro y _ hy; simp [hy]
    · intro hn; exact absurd (Finset.mem_univ u) hn
  have h3 (x y : X) :
      w x y * (-r * ((d x - d y) * ((if x = u then 1 else 0) - if y = u then 1 else 0))) =
        w x y * (-r * ((d x - d y) * (if x = u then 1 else 0))) -
          w x y * (-r * ((d x - d y) * (if y = u then 1 else 0))) := by ring
  simp only [h3, Finset.sum_sub_distrib]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma exchange_intertwines {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0) :
    spinExchange ℓ c * (columns ℓ : Matrix (X → Fin (ℓ + 1)) X ℝ) =
      (columns ℓ : Matrix (X → Fin (ℓ + 1)) X ℝ) * magnonGenerator ℓ c := by
  ext σ u
  rw [mul_columns, exchange_column hℓ, sum_pairs ((ℓ : ℝ) / 2) (fun x y => (c x y : ℝ))
    (fun v => columns ℓ σ v) u, magnonGenerator, Matrix.mul_sub, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.mul_apply]
  rfl

private lemma exp_oneDown {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0) (u : X) :
    (NormedSpace.exp (spinExchange ℓ c)) (oneDown ℓ u) (oneDown ℓ u) =
      (NormedSpace.exp (magnonGenerator ℓ c)) u u := by
  have h := congrFun (congrFun (exp_intertwines _ _ _ (exchange_intertwines hℓ c)) (oneDown ℓ u)) u
  rw [mul_columns, Matrix.mul_apply, Finset.sum_eq_single u] at h
  · rw [h, columns, Matrix.of_apply, ite_eq_left rfl, one_mul]
  · intro v _ hv
    rw [columns, Matrix.of_apply, ite_eq_right fun hh => hv (oneDown_injective hℓ hh).symm, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ u) hn

/-- A sum over the configurations with one deviation is a sum over the sites. -/
private lemma sum_one_deviation {ℓ : ℕ} (hℓ : 0 < ℓ) (f : (X → Fin (ℓ + 1)) → ℝ) :
    ∑ k : X → Fin (ℓ + 1), (if deviations ℓ k = 1 then f k else 0) = ∑ u, f (oneDown ℓ u) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij fun u _ => oneDown ℓ u
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, deviations_oneDown hℓ u⟩
  · intro u _ v _ h
    exact oneDown_injective hℓ h
  · intro k hk
    obtain ⟨u, hu⟩ := exists_oneDown (Finset.mem_filter.mp hk).2
    exact ⟨u, Finset.mem_univ u, hu.symm⟩
  · intro u _
    rfl

private lemma deriv_pow_zero (n : ℕ) : deriv (fun z : ℂ => z ^ n) 0 = if n = 1 then 1 else 0 := by
  rw [deriv_pow_field]
  rcases n with _ | _ | n <;> simp

/-- The trace over the configurations with one deviation. -/
theorem one_magnon_trace {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0) :
    ∑ k : X → Fin (ℓ + 1), (if deviations ℓ k = 1 then
        (NormedSpace.exp (spinExchange ℓ c)) k k else 0) =
      (NormedSpace.exp (magnonGenerator ℓ c)).trace := by
  rw [sum_one_deviation hℓ fun k => (NormedSpace.exp (spinExchange ℓ c)) k k, Matrix.trace]
  exact Finset.sum_congr rfl fun u _ => exp_oneDown hℓ c u

/-- The linear coefficient of the partition polynomial. -/
theorem partitionPoly_deriv_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (c : X → X → ℝ≥0) :
    deriv (partitionPoly ℓ c) 0 = ((NormedSpace.exp (magnonGenerator ℓ c)).trace : ℂ) := by
  have hterm (k : X → Fin (ℓ + 1)) : DifferentiableAt ℂ
      (fun z : ℂ => ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * z ^ deviations ℓ k) 0 := by
    fun_prop
  have hfun : partitionPoly ℓ c = fun z => ∑ k : X → Fin (ℓ + 1),
      ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * z ^ deviations ℓ k := rfl
  rw [hfun, deriv_fun_sum fun k _ => hterm k, ← one_magnon_trace hℓ c, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [deriv_const_mul_field, deriv_pow_zero]
  split_ifs <;> simp

end HeisenbergDyson.LeeYang
