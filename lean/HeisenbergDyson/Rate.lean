-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.RateField

/-!
# One radius for all ergodic equilibrium states
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg

namespace HeisenbergDyson

open RateFrames (spinFieldObs)

variable {d : ℕ}

private lemma state_map_add {ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A + B) = ω.functional A + ω.functional B :=
  ω.functional.map_add A B

private lemma state_map_sub {ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A - B) = ω.functional A - ω.functional B := by
  have h := state_map_add ω (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma state_map_smul {ℓ : ℕ} (ω : State d ℓ) (c : ℂ) (A : QuasiLocal d ℓ) :
    ω.functional (c • A) = c * ω.functional A := by
  simpa [smul_eq_mul] using ω.functional.map_smul c A

private lemma state_map_zero {ℓ : ℕ} (ω : State d ℓ) :
    ω.functional 0 = 0 := by
  have h := state_map_smul ω 0 0
  rw [zero_smul, zero_mul] at h
  exact h

private lemma state_map_sum {ι : Type*} {ℓ : ℕ} (ω : State d ℓ) (s : Finset ι)
    (f : ι → QuasiLocal d ℓ) :
    ω.functional (∑ i ∈ s, f i) = ∑ i ∈ s, ω.functional (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, state_map_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, state_map_add, ih, Finset.sum_insert ha]

private lemma energy_add {ℓ : ℕ} {Δ : Finset (Fin d → ℤ)} (A B : Observable Δ ℓ) (ω : State d ℓ) :
    energy (A + B) ω = energy A ω + energy B ω := by
  rw [energy, energy, energy, map_add, state_map_add, Complex.add_re]

private lemma energy_sub {ℓ : ℕ} {Δ : Finset (Fin d → ℤ)} (A B : Observable Δ ℓ) (ω : State d ℓ) :
    energy (A - B) ω = energy A ω - energy B ω := by
  rw [energy, energy, energy, map_sub, state_map_sub, Complex.sub_re]

private lemma energy_smul_real {ℓ : ℕ} {Δ : Finset (Fin d → ℤ)} (r : ℝ) (A : Observable Δ ℓ)
    (ω : State d ℓ) :
    energy ((r : ℂ) • A) ω = r * energy A ω := by
  rw [energy, energy, map_smul, state_map_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma corner_subset_corner {n W : ℕ} (h : n ≤ W) : corner d n ⊆ corner d W := by
  intro x hx
  simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro j
  exact ⟨(hx j).1, le_trans (hx j).2 (Nat.cast_le.mpr h)⟩

private lemma corner_zero : corner d 0 = {0} := by
  ext x
  simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_zero, Finset.mem_singleton]
  constructor
  · intro hx
    funext j
    exact le_antisymm (hx j).2 (hx j).1
  · rintro rfl j
    exact ⟨le_rfl, le_rfl⟩

private lemma corner_card' (d n : ℕ) : (corner d n).card = (n + 1) ^ d := by
  simp only [corner, Fintype.card_piFinset, Int.card_Icc, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1

private def spinComp (d ℓ : ℕ) (a : Fin 3) (x : Fin d → ℤ) : QuasiLocal d ℓ :=
  match a with
  | ⟨0, _⟩ => spinX d ℓ x
  | ⟨1, _⟩ => spinY d ℓ x
  | ⟨2, _⟩ => spinZ d ℓ x

private lemma loc_atSite_spinMatrix {ℓ : ℕ} {Λ : Finset (Fin d → ℤ)} (x : Λ) (a : Fin 3) :
    loc Λ (atSite x (spinMatrix ℓ a)) = spinComp d ℓ a x.val := by
  fin_cases a
  · exact (loc_spin x).1
  · exact (loc_spin x).2.1
  · exact (loc_spin x).2.2

private lemma stateSpin_apply {ℓ : ℕ} (ω : State d ℓ) (a : Fin 3) :
    stateSpin ω a = (ω.functional (spinComp d ℓ a 0)).re := by
  fin_cases a <;> simp [stateSpin, spinComp]

private lemma loc_coreSum {ℓ n W : ℕ} (hnW : n ≤ W) (a : Fin 3) :
    loc (corner d W) (coreSum (d := d) ℓ n W a) = ∑ y ∈ corner d n, spinComp d ℓ a y := by
  unfold coreSum
  rw [map_sum]
  have hterm : ∀ x : corner d W,
      loc (corner d W) (if x.1 ∈ corner d n then atSite x (spinMatrix ℓ a) else 0) =
        if x.1 ∈ corner d n then spinComp d ℓ a x.1 else 0 := by
    intro x
    split_ifs
    · exact loc_atSite_spinMatrix x a
    · exact map_zero _
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (corner d W) (fun y => if y ∈ corner d n then spinComp d ℓ a y else 0)]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (corner_subset_corner hnW)]

private lemma loc_coreSum_eq {ℓ n W : ℕ} (hnW : n ≤ W) (a : Fin 3) :
    loc (corner d W) (coreSum (d := d) ℓ n W a) = loc (corner d n) (coreSum (d := d) ℓ n n a) := by
  rw [loc_coreSum hnW, loc_coreSum le_rfl]

private lemma energy_coreSum_sq {ℓ n W : ℕ} (hnW : n ≤ W) (a : Fin 3) (ω : State d ℓ) :
    energy (coreSum (d := d) ℓ n W a ^ 2) ω = energy (coreSum (d := d) ℓ n n a ^ 2) ω := by
  simp only [energy, map_pow, loc_coreSum_eq hnW]

private lemma loc_coreSum_zero (ℓ W : ℕ) (a : Fin 3) :
    loc (corner d W) (coreSum (d := d) ℓ 0 W a) = spinComp d ℓ a 0 := by
  rw [loc_coreSum (Nat.zero_le W), corner_zero, Finset.sum_singleton]

private lemma energy_coreSum_zero (ℓ W : ℕ) (a : Fin 3) (ω : State d ℓ) :
    energy (coreSum (d := d) ℓ 0 W a) ω = stateSpin ω a := by
  simp only [energy, loc_coreSum_zero, stateSpin_apply]

private lemma energy_rateObs {ℓ b W : ℕ} (hbW : b ≤ W) (D x : ℝ) (ω : State d ℓ) :
    energy (rateObs d ℓ b W D x) ω =
      -(energy (coreSum (d := d) ℓ b b 1 ^ 2) ω / (((b : ℝ) + 1) ^ d) ^ 2) -
        D * (energy (coreSum (d := d) ℓ W W 0 ^ 2) ω / (((W : ℝ) + 1) ^ d) ^ 2 +
             energy (coreSum (d := d) ℓ W W 2 ^ 2) ω / (((W : ℝ) + 1) ^ d) ^ 2) +
        x * stateSpin ω 1 := by
  unfold rateObs
  rw [energy_add, energy_sub, energy_smul_real, energy_smul_real, energy_add, energy_smul_real,
    energy_coreSum_sq hbW, energy_coreSum_zero]
  ring

open scoped Matrix in
private lemma spinMatrix_isHermitian (ℓ : ℕ) (a : Fin 3) :
    (spinMatrix ℓ a).IsHermitian := by
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm (spinRaise ℓ)ᴴ (spinRaise ℓ)]
    congr 1
    simp [Complex.star_def]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hI : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]
      ring
    rw [hI, neg_smul, ← smul_neg, neg_sub]
  · change (spin3 ℓ)ᴴ = spin3 ℓ
    unfold spin3
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp [Complex.star_def]

open scoped Matrix in
private lemma atSite_isHermitian {X : Type} [Fintype X] {ℓ : ℕ} (x : X)
    {A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ} (hA : A.IsHermitian) :
    (atSite x A).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, atSite]
  have heq : (∀ y, y ≠ x → τ y = σ y) ↔ (∀ y, y ≠ x → σ y = τ y) :=
    forall_congr' fun y => imp_congr_right fun _ => eq_comm
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos (heq.mpr h), if_pos h]
    simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq (σ x)) (τ x)
  · rw [if_neg (fun h' => h (heq.mp h')), if_neg h, star_zero]

open scoped Matrix in
private lemma coreSum_isHermitian (ℓ n W : ℕ) (a : Fin 3) :
    (coreSum (d := d) ℓ n W a).IsHermitian := by
  change (∑ x : corner d W, if x.1 ∈ corner d n then atSite x (spinMatrix ℓ a) else 0)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact atSite_isHermitian x (spinMatrix_isHermitian ℓ a)
  · exact Matrix.conjTranspose_zero

open scoped Matrix in
private lemma isHermitian_sq {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ}
    (hA : A.IsHermitian) : (A ^ 2).IsHermitian := by
  change (A ^ 2)ᴴ = A ^ 2
  rw [sq, Matrix.conjTranspose_mul, hA.eq]

open scoped Matrix in
private lemma rateObs_isHermitian (ℓ b W : ℕ) (D x : ℝ) :
    (rateObs d ℓ b W D x).IsHermitian := by
  have h1 : (coreSum (d := d) ℓ b W 1 ^ 2).IsHermitian :=
    isHermitian_sq (coreSum_isHermitian ℓ b W 1)
  have h0 : (coreSum (d := d) ℓ W W 0 ^ 2).IsHermitian :=
    isHermitian_sq (coreSum_isHermitian ℓ W W 0)
  have h2 : (coreSum (d := d) ℓ W W 2 ^ 2).IsHermitian :=
    isHermitian_sq (coreSum_isHermitian ℓ W W 2)
  have h3 : (coreSum (d := d) ℓ 0 W 1).IsHermitian :=
    coreSum_isHermitian ℓ 0 W 1
  change (rateObs d ℓ b W D x)ᴴ = rateObs d ℓ b W D x
  unfold rateObs
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, h1.eq, h0.eq, h2.eq, h3.eq]

private lemma loc_coreSum_star (ℓ n W : ℕ) (a : Fin 3) :
    star (loc (corner d W) (coreSum (d := d) ℓ n W a)) =
      loc (corner d W) (coreSum (d := d) ℓ n W a) := by
  rw [← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose]
  exact (coreSum_isHermitian ℓ n W a).eq

private lemma energy_coreSum_sq_nonneg (ℓ n W : ℕ) (a : Fin 3) (ω : State d ℓ) :
    0 ≤ energy (coreSum (d := d) ℓ n W a ^ 2) ω := by
  let A := loc (corner d W) (coreSum (d := d) ℓ n W a)
  have hA : star A = A := loc_coreSum_star ℓ n W a
  have hpos := (ω.positive A).2
  rw [hA] at hpos
  rw [energy, sq, map_mul]
  exact hpos

private lemma widen_isHermitian {ℓ : ℕ} {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    {A : Observable Λ ℓ} (hA : A.IsHermitian) : (widen h A).IsHermitian := by
  rw [widen_eq_placed]
  exact placed_isHermitian _ hA

private lemma energy_widen {ℓ : ℕ} {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    (A : Observable Λ ℓ) (ω : State d ℓ) :
    energy (widen h A) ω = energy A ω := by
  simp only [energy, loc_widen]

private lemma isEquilibrium_widen {ℓ : ℕ} {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    (A : Observable Λ ℓ) (ω : State d ℓ) :
    IsEquilibrium (widen h A) ω ↔ IsEquilibrium A ω := by
  simp only [IsEquilibrium, energy_widen]

private lemma exists_isRate (C : FiniteRangeCoupling d) (β : ℝ) (b W : ℕ) (D : ℝ) :
    ∃ s : ℝ → ℝ, IsRate C β b W D s := by
  have hd : 1 ≤ d := by have := C.hd; omega
  let Δ : Finset (Fin d → ℤ) := star0 C ∪ corner d W
  let h : Observable Δ C.S_twice := widen Finset.subset_union_left (siteEnergy C β)
  have hh : h.IsHermitian := widen_isHermitian _ (siteEnergy_hermitian C β)
  have hmax : ∀ x : ℝ, ∃ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω ∧
      ∀ ω' : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω' →
        energy (rateObs d C.S_twice b W D x) ω' ≤ energy (rateObs d C.S_twice b W D x) ω := by
    intro x
    let a : Observable Δ C.S_twice := widen Finset.subset_union_right (rateObs d C.S_twice b W D x)
    have ha : a.IsHermitian := widen_isHermitian _ (rateObs_isHermitian C.S_twice b W D x)
    let P : ℝ → ℝ := fun t => (variational_principle hd (line_isHermitian hh ha t)).choose
    have hP : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => torusLog n (h + (t : ℂ) • a)) atTop (𝓝 (P t)) :=
      fun t _ => (variational_principle hd (line_isHermitian hh ha t)).choose_spec.1
    rcases tangent_formula hd hh ha hP with ⟨ω, hω, hle, _⟩
    refine ⟨ω, (isEquilibrium_widen _ _ _).mp hω, fun ω' hω' => ?_⟩
    have h1 := hle ω' ((isEquilibrium_widen _ _ _).mpr hω')
    simpa only [a, energy_widen] using h1
  refine ⟨fun x => energy (rateObs d C.S_twice b W D x) (hmax x).choose, fun x => ?_⟩
  exact ⟨⟨(hmax x).choose, (hmax x).choose_spec.1, rfl⟩, (hmax x).choose_spec.2⟩

open private state_cauchy_schwarz stateSemi stateSemi_sq stateSemi_nonneg state_boxAverage_eq
  star_boxAverage from HeisenbergDyson.ErgodicAverage in
private lemma mean_sq_le {ℓ : ℕ} {ω : State d ℓ} (hω : TranslationInvariant ω) (r : Fin 3 → ℝ)
    (n : ℕ) : (∑ c, r c * stateSpin ω c) ^ 2 ≤ RateFrames.meanSq ω r n := by
  set A := boxAverage n (RateFrames.mixAt d ℓ r 0) with hA
  have hstar : star A = A := by rw [hA, star_boxAverage, RateFrames.star_mixAt]
  have h1 := state_cauchy_schwarz ω 1 A
  have h2 : stateSemi ω 1 ^ 2 = 1 := by
    rw [stateSemi_sq, star_one, one_mul, ω.normalized, Complex.one_re]
  have h3 : stateSemi ω A ^ 2 = RateFrames.meanSq ω r n := by rw [stateSemi_sq, hstar]; rfl
  have h4 : ω.functional A = ((∑ c, r c * stateSpin ω c : ℝ) : ℂ) := by
    rw [hA, state_boxAverage_eq hω, RateFrames.mean_mixAt]
  rw [star_one, one_mul, h4, Complex.norm_real, Real.norm_eq_abs] at h1
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs, mul_pow, h2, one_mul, h3] at h5

private lemma stateSpin_sq_le_energy_coreSum_sq {ℓ : ℕ} {ω : State d ℓ}
    (hω : TranslationInvariant ω) (b : ℕ) (a : Fin 3) :
    stateSpin ω a ^ 2 ≤ energy (coreSum (d := d) ℓ b b a ^ 2) ω / (((b : ℝ) + 1) ^ d) ^ 2 := by
  have h1 : coreSum (d := d) ℓ b b a =
      RateFrames.frameSum d ℓ b b (mixSpin ℓ (Pi.single a 1)) := by
    rw [RateFrames.mixSpin_single]; rfl
  have h2 : ∑ c, (Pi.single a 1 : Fin 3 → ℝ) c * stateSpin ω c = stateSpin ω a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · exact fun h => (h (Finset.mem_univ a)).elim
  have h3 := mean_sq_le hω (Pi.single a 1) b
  rw [h2] at h3
  rw [h1, RateFrames.energy_frameSum_sq le_rfl, mul_div_cancel_left₀ _ (by positivity)]
  exact h3

private lemma sqrt_sq_add_self (s a : ℕ) (ha : a ≤ s) : Nat.sqrt (s * s + a) = s := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith))
  · exact Nat.le_sqrt.mpr (by nlinarith)

private def ratEnum (k : ℕ) : ℝ :=
  let s := Nat.sqrt k
  let a := k - s * s
  let n := s - a
  ((a + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

private lemma ratEnum_pair (a n : ℕ) :
    ratEnum ((a + n) * (a + n) + a) = ((a + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  unfold ratEnum
  have hsq : Nat.sqrt ((a + n) * (a + n) + a) = a + n :=
    sqrt_sq_add_self (a + n) a (Nat.le_add_right a n)
  simp [hsq]

private lemma rat_approx {x δ η : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ k : ℕ, |ratEnum k - x| < δ ∧ ((k : ℝ) + 1)⁻¹ < η := by
  set c : ℝ := min δ η
  have hc : 0 < c := lt_min hδ hη
  rcases exists_nat_gt c⁻¹ with ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv : ((n : ℝ) + 1)⁻¹ < c := by
    rw [inv_lt_comm₀ hn_pos hc]
    linarith
  set a : ℕ := Nat.floor (x * ((n : ℝ) + 1))
  have ha_le : (a : ℝ) ≤ x * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
  have ha_gt : x * ((n : ℝ) + 1) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  set k : ℕ := (a + n) * (a + n) + a
  refine ⟨k, ?_, ?_⟩
  · have hrat : ratEnum k = ((a : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [show k = (a + n) * (a + n) + a from rfl, ratEnum_pair]
      push_cast
      rfl
    rw [hrat]
    have hlow : x < ((a : ℝ) + 1) / ((n : ℝ) + 1) := by
      rwa [lt_div_iff₀ hn_pos]
    have hhigh : ((a : ℝ) + 1) / ((n : ℝ) + 1) ≤ x + ((n : ℝ) + 1)⁻¹ := by
      rw [div_le_iff₀ hn_pos]
      have : (x + ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1) = x * ((n : ℝ) + 1) + 1 := by
        field_simp
      linarith
    have hsub : 0 < ((a : ℝ) + 1) / ((n : ℝ) + 1) - x := by linarith
    rw [abs_of_pos hsub]
    have hcδ : c ≤ δ := min_le_left δ η
    linarith
  · have hnk : n ≤ k := by
      have := Nat.le_mul_self (a + n)
      dsimp only [k]
      omega
    have hnk' : ((n : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hnk 1
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
      inv_anti₀ hn_pos hnk'
    have hcη : c ≤ η := min_le_right δ η
    linarith

/-! ### Spin field and largest mean spin -/

open scoped Matrix in
private lemma spinFieldObs_isHermitian (C : FiniteRangeCoupling d) (u : EuclideanSpace ℝ (Fin 3)) :
    (spinFieldObs C u).IsHermitian := by
  change (∑ a : Fin 3, (u a : ℂ) • atSite (⟨0, Finset.mem_insert_self _ _⟩ : star0 C)
    (spinMatrix C.S_twice a))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (atSite_isHermitian _ (spinMatrix_isHermitian C.S_twice a)).eq]

private lemma energy_spinFieldObs (C : FiniteRangeCoupling d) (u : EuclideanSpace ℝ (Fin 3))
    (ω : State d C.S_twice) :
    energy (spinFieldObs C u) ω = ∑ a : Fin 3, u a * stateSpin ω a := by
  unfold energy spinFieldObs
  rw [map_sum, state_map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, state_map_smul, loc_atSite_spinMatrix]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    stateSpin_apply]

private lemma euclidean_inner_eq_sum (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = ∑ a : Fin 3, u a * v a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma euclidean_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_sum, Fin.sum_univ_three]
  ring

private lemma torusLog_spinField_tendsto (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => torusLog n (siteEnergy C β + (t : ℂ) • spinFieldObs C u)) atTop
      (𝓝 (β * pressure C β (t / β))) := by
  exact RateFrames.torusLog_spinField C hβ u hu t ht

private lemma max_spin_along (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∃ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω ∧
      (∀ ω' : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω' →
        inner ℝ u (stateSpin ω') ≤ magnetization C β 0) ∧
      inner ℝ u (stateSpin ω) = magnetization C β 0 := by
  have hd : 1 ≤ d := by have := C.hd; omega
  have hh : (siteEnergy C β).IsHermitian := siteEnergy_hermitian C β
  have ha : (spinFieldObs C u).IsHermitian := spinFieldObs_isHermitian C u
  let P : ℝ → ℝ := fun t => β * pressure C β (t / β)
  have hP : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n => torusLog n (siteEnergy C β + (t : ℂ) • spinFieldObs C u)) atTop (𝓝 (P t)) :=
    fun t ht => torusLog_spinField_tendsto C hβ u hu t ht
  rcases tangent_formula hd hh ha hP with ⟨ω, hω, hle, hderiv⟩
  have hmap : Tendsto (fun s : ℝ => β * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun s : ℝ => β * s) (𝓝 0) (𝓝 (β * 0)) :=
        (continuous_const_mul β).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hβ hs
  have hslope : Tendsto (slope (pressure C β) 0) (𝓝[>] 0) (𝓝 (energy (spinFieldObs C u) ω)) := by
    refine (hderiv.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have hβne : β ≠ 0 := ne_of_gt hβ
    dsimp only [Function.comp_apply, P]
    rw [slope_def_field, sub_zero, zero_div, mul_div_cancel_left₀ s hβne]
    field_simp
  have hdiff_set : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (Ne.symm h2), fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩
  have hhas : HasDerivWithinAt (pressure C β) (energy (spinFieldObs C u) ω) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
    exact hslope
  have hmag : energy (spinFieldObs C u) ω = magnetization C β 0 := by
    rw [magnetization, if_pos rfl]
    exact (hhas.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm
  refine ⟨ω, hω, fun ω' hω' => ?_, ?_⟩
  · rw [← hmag, euclidean_inner_eq_sum, ← energy_spinFieldObs C u ω']
    exact hle ω' hω'
  · rw [euclidean_inner_eq_sum, ← energy_spinFieldObs C u ω, hmag]

/-- **The largest mean spin.** No equilibrium state has a longer mean spin than the magnetization, and
one has it in the second direction. -/
theorem max_spin (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) :
    (∀ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω → ‖stateSpin ω‖ ≤ magnetization C β 0) ∧
      ∃ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω ∧
        stateSpin ω = EuclideanSpace.single 1 (magnetization C β 0) := by
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [euclidean_norm_sq]
      simp [e1, EuclideanSpace.single]
    nlinarith [norm_nonneg e1]
  have hbound : ∀ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω →
      ‖stateSpin ω‖ ≤ magnetization C β 0 := by
    intro ω hω
    by_cases hv : stateSpin ω = 0
    · rcases max_spin_along C hβ e1 he1_norm with ⟨_, _, hle, _⟩
      have h0 := hle ω hω
      rw [hv, inner_zero_right] at h0
      rw [hv, norm_zero]
      exact h0
    · have hpos : 0 < ‖stateSpin ω‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin 3) := ‖stateSpin ω‖⁻¹ • stateSpin ω
      have hu : ‖u‖ = 1 := by
        simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
          inv_mul_cancel₀ hpos.ne']
      rcases max_spin_along C hβ u hu with ⟨_, _, hle, _⟩
      have h1 := hle ω hω
      have h2 : inner ℝ u (stateSpin ω) = ‖stateSpin ω‖ := by
        change inner ℝ (‖stateSpin ω‖⁻¹ • stateSpin ω) (stateSpin ω) = _
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
      rwa [h2] at h1
  refine ⟨hbound, ?_⟩
  rcases max_spin_along C hβ e1 he1_norm with ⟨ω, hω, _, h1⟩
  have hm1 : stateSpin ω 1 = magnetization C β 0 := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_three] at h1
    simpa [e1, EuclideanSpace.single] using h1
  have hnorm : ‖stateSpin ω‖ ≤ magnetization C β 0 := hbound ω hω
  have hsq : stateSpin ω 0 ^ 2 + stateSpin ω 1 ^ 2 + stateSpin ω 2 ^ 2 ≤
      magnetization C β 0 ^ 2 := by
    rw [← euclidean_norm_sq]
    nlinarith [norm_nonneg (stateSpin ω)]
  rw [hm1] at hsq
  have hm0 : stateSpin ω 0 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (stateSpin ω 2)]
  have hm2 : stateSpin ω 2 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (stateSpin ω 0)]
  refine ⟨ω, hω, ?_⟩
  apply PiLp.ext
  intro a
  fin_cases a <;> simp [EuclideanSpace.single, hm0, hm1, hm2]

/-- **Averages of the spin in a state with the largest mean spin** have no fluctuations. -/
theorem max_average (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) {ω : State d C.S_twice}
    (hω : IsEquilibrium (siteEnergy C β) ω)
    (hm : stateSpin ω = EuclideanSpace.single 1 (magnetization C β 0)) (a : Fin 3) :
    Tendsto (fun n : ℕ => energy (coreSum C.S_twice n n a ^ 2) ω / (((n : ℝ) + 1) ^ d) ^ 2) atTop
      (𝓝 (stateSpin ω a ^ 2)) := by
  exact RateFrames.average_of_max C (max_spin C hβ).1 hω hm a

/-- **The rate is at least that of the state with the largest mean spin.** -/
theorem rate_lower_max (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ D : ℝ, 0 ≤ D → ∀ᶠ W : ℕ in atTop, ∀ s : ℝ → ℝ, IsRate C β b W D s →
      x * magnetization C β 0 - magnetization C β 0 ^ 2 - ε ≤ s x := by
  rcases (max_spin C hβ).2 with ⟨ω, hω, hm⟩
  have hm1 : stateSpin ω 1 = magnetization C β 0 := by
    rw [hm]; simp [EuclideanSpace.single]
  have hm0 : stateSpin ω 0 = 0 := by
    rw [hm]; simp [EuclideanSpace.single]
  have hm2 : stateSpin ω 2 = 0 := by
    rw [hm]; simp [EuclideanSpace.single]
  have h1 := max_average C hβ hω hm 1
  rw [hm1] at h1
  have h0 := max_average C hβ hω hm 0
  rw [hm0, zero_pow two_ne_zero] at h0
  have h2 := max_average C hβ hω hm 2
  rw [hm2, zero_pow two_ne_zero] at h2
  have hb_ev : ∀ᶠ b : ℕ in atTop,
      energy (coreSum C.S_twice b b 1 ^ 2) ω / (((b : ℝ) + 1) ^ d) ^ 2 <
        magnetization C β 0 ^ 2 + ε / 2 :=
    h1.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hb_ev
  rcases hb_ev with ⟨b₀, hb₀⟩
  refine ⟨b₀, fun b hb D hD => ?_⟩
  have hsum : Tendsto (fun W : ℕ =>
      D * (energy (coreSum C.S_twice W W 0 ^ 2) ω / (((W : ℝ) + 1) ^ d) ^ 2 +
           energy (coreSum C.S_twice W W 2 ^ 2) ω / (((W : ℝ) + 1) ^ d) ^ 2)) atTop (𝓝 0) := by
    simpa using (h0.add h2).const_mul D
  have hW_ev : ∀ᶠ W : ℕ in atTop,
      D * (energy (coreSum C.S_twice W W 0 ^ 2) ω / (((W : ℝ) + 1) ^ d) ^ 2 +
           energy (coreSum C.S_twice W W 2 ^ 2) ω / (((W : ℝ) + 1) ^ d) ^ 2) < ε / 2 :=
    hsum.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop b, hW_ev] with W hbW hW s hs
  have hle : energy (rateObs d C.S_twice b W D x) ω ≤ s x := (hs x).2 ω hω
  rw [energy_rateObs hbW, hm1] at hle
  have hb_bound := hb₀ b hb
  linarith

/-- **The rate does not depend on the axes**: for an ergodic equilibrium state with a mean spin in any
direction the rate is at least that of the rotated observable. -/
theorem rate_lower (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) {ω : State d C.S_twice}
    (hω : IsEquilibrium (siteEnergy C β) ω) (he : IsErgodic ω) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ D : ℝ, 0 ≤ D → ∀ᶠ W : ℕ in atTop, ∀ s : ℝ → ℝ, IsRate C β b W D s →
      x * ‖stateSpin ω‖ - ‖stateSpin ω‖ ^ 2 - ε ≤ s x := by
  exact RateFrames.rate_lower_frame C hω he x hε

/-- **One radius.** -/
theorem radius_of_moments (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) (h : RateMoments C β) :
    OneRadius C β := by
  intro ω he hω
  set m : ℝ := magnetization C β 0
  set m' : ℝ := ‖stateSpin ω‖
  have hm' : 0 ≤ m' := norm_nonneg _
  have hle : m' ≤ m := (max_spin C hβ).1 ω hω
  refine le_antisymm hle ?_
  by_contra hlt_neg
  have hlt : m' < m := lt_of_le_of_ne hle (fun heq => hlt_neg heq.ge)
  have hm_pos : 0 < m := lt_of_le_of_lt hm' hlt
  have hB1_ex : ∀ k : ℕ, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ D : ℝ, 0 ≤ D →
      ∀ᶠ W : ℕ in atTop, ∀ s : ℝ → ℝ, IsRate C β b W D s →
        ratEnum k * m - m ^ 2 - ((k : ℝ) + 1)⁻¹ ≤ s (ratEnum k) :=
    fun k => rate_lower_max C hβ (ratEnum k) (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
  have hB2_ex : ∀ k : ℕ, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ D : ℝ, 0 ≤ D →
      ∀ᶠ W : ℕ in atTop, ∀ s : ℝ → ℝ, IsRate C β b W D s →
        ratEnum k * m' - m' ^ 2 - ((k : ℝ) + 1)⁻¹ ≤ s (ratEnum k) :=
    fun k => rate_lower C hβ hω he (ratEnum k) (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
  let B1 : ℕ → ℕ := fun k => (hB1_ex k).choose
  let B2 : ℕ → ℕ := fun k => (hB2_ex k).choose
  let D : ℕ → ℝ := fun b => (h b).choose
  have hD : ∀ b, 0 ≤ D b := fun b => (h b).choose_spec.1
  let W0 : ℕ → ℕ := fun b => (h b).choose_spec.2.choose
  have hW0 : ∀ b W, W0 b ≤ W → b ≤ W → ∀ s, IsRate C β b W (D b) s → Selection.Moments s :=
    fun b => (h b).choose_spec.2.choose_spec
  have hW1_ex : ∀ b k : ℕ, ∃ W₁ : ℕ, B1 k ≤ b → ∀ W : ℕ, W₁ ≤ W → ∀ s : ℝ → ℝ,
      IsRate C β b W (D b) s → ratEnum k * m - m ^ 2 - ((k : ℝ) + 1)⁻¹ ≤ s (ratEnum k) := by
    intro b k
    by_cases hk : B1 k ≤ b
    · rcases Filter.eventually_atTop.mp ((hB1_ex k).choose_spec b hk (D b) (hD b)) with ⟨W₁, hW₁⟩
      exact ⟨W₁, fun _ => hW₁⟩
    · exact ⟨0, fun h' => absurd h' hk⟩
  have hW2_ex : ∀ b k : ℕ, ∃ W₂ : ℕ, B2 k ≤ b → ∀ W : ℕ, W₂ ≤ W → ∀ s : ℝ → ℝ,
      IsRate C β b W (D b) s → ratEnum k * m' - m' ^ 2 - ((k : ℝ) + 1)⁻¹ ≤ s (ratEnum k) := by
    intro b k
    by_cases hk : B2 k ≤ b
    · rcases Filter.eventually_atTop.mp ((hB2_ex k).choose_spec b hk (D b) (hD b)) with ⟨W₂, hW₂⟩
      exact ⟨W₂, fun _ => hW₂⟩
    · exact ⟨0, fun h' => absurd h' hk⟩
  let W1 : ℕ → ℕ → ℕ := fun b k => (hW1_ex b k).choose
  let W2 : ℕ → ℕ → ℕ := fun b k => (hW2_ex b k).choose
  let W : ℕ → ℕ := fun b =>
    max (max (W0 b) b) ((Finset.range (b + 1)).sup fun k => max (W1 b k) (W2 b k))
  have hW_ge_W0 : ∀ b, W0 b ≤ W b := fun b => le_trans (le_max_left _ _) (le_max_left _ _)
  have hW_ge_b : ∀ b, b ≤ W b := fun b => le_trans (le_max_right _ _) (le_max_left _ _)
  let s : ℕ → ℝ → ℝ := fun b => (exists_isRate C β b (W b) (D b)).choose
  have hs : ∀ b, IsRate C β b (W b) (D b) (s b) :=
    fun b => (exists_isRate C β b (W b) (D b)).choose_spec
  have hLip : ∀ b x y, |s b x - s b y| ≤ m * |x - y| := by
    intro b x y
    have hstep : ∀ u v : ℝ, s b u - s b v ≤ m * |u - v| := by
      intro u v
      rcases (hs b u).1 with ⟨ωu, hωu, hsu⟩
      have hsv : energy (rateObs d C.S_twice b (W b) (D b) v) ωu ≤ s b v := (hs b v).2 ωu hωu
      have hdiff : s b u - s b v ≤ (u - v) * stateSpin ωu 1 := by
        rw [← hsu]
        have hu := energy_rateObs (hW_ge_b b) (D b) u ωu
        have hv := energy_rateObs (hW_ge_b b) (D b) v ωu
        linarith
      have hspin : |stateSpin ωu 1| ≤ m := by
        have h1 : |stateSpin ωu 1| ≤ ‖stateSpin ωu‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (stateSpin ωu) 1
        exact le_trans h1 ((max_spin C hβ).1 ωu hωu)
      have hprod : (u - v) * stateSpin ωu 1 ≤ m * |u - v| := by
        calc (u - v) * stateSpin ωu 1
            ≤ |(u - v) * stateSpin ωu 1| := le_abs_self _
          _ = |u - v| * |stateSpin ωu 1| := abs_mul _ _
          _ ≤ |u - v| * m := mul_le_mul_of_nonneg_left hspin (abs_nonneg _)
          _ = m * |u - v| := mul_comm _ _
      exact le_trans hdiff hprod
    rw [abs_sub_le_iff]
    exact ⟨hstep x y, by simpa [abs_sub_comm] using hstep y x⟩
  have hg_ex : ∀ b, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Selection.right ∧
      (∀ x : ℝ, 0 < x → g x = (s b x : ℂ)) ∧
      ∀ ζ ∈ Selection.right, (g ζ).re ≤ s b ζ.re :=
    fun b => Selection.holomorphic_rate (hLip b) (hW0 b (W b) (hW_ge_W0 b) (hW_ge_b b) (s b) (hs b))
  let g : ℕ → ℂ → ℂ := fun b => (hg_ex b).choose
  have hg : ∀ b, DifferentiableOn ℂ (g b) Selection.right := fun b => (hg_ex b).choose_spec.1
  have hgs : ∀ b (x : ℝ), 0 < x → g b x = (s b x : ℂ) := fun b => (hg_ex b).choose_spec.2.1
  have hre : ∀ b, ∀ ζ ∈ Selection.right, (g b ζ).re ≤ m * ζ.re := by
    intro b ζ hζ
    have h1 : (g b ζ).re ≤ s b ζ.re := (hg_ex b).choose_spec.2.2 ζ hζ
    rcases (hs b ζ.re).1 with ⟨ωz, hωz, hsz⟩
    have h2 : s b ζ.re ≤ m * ζ.re := by
      rw [← hsz, energy_rateObs (hW_ge_b b)]
      have hsq1 : 0 ≤ energy (coreSum (d := d) C.S_twice b b 1 ^ 2) ωz / (((b : ℝ) + 1) ^ d) ^ 2 :=
        div_nonneg (energy_coreSum_sq_nonneg _ _ _ _ _) (by positivity)
      have hsq0 : 0 ≤ energy (coreSum (d := d) C.S_twice (W b) (W b) 0 ^ 2) ωz /
          (((W b : ℝ) + 1) ^ d) ^ 2 :=
        div_nonneg (energy_coreSum_sq_nonneg _ _ _ _ _) (by positivity)
      have hsq2 : 0 ≤ energy (coreSum (d := d) C.S_twice (W b) (W b) 2 ^ 2) ωz /
          (((W b : ℝ) + 1) ^ d) ^ 2 :=
        div_nonneg (energy_coreSum_sq_nonneg _ _ _ _ _) (by positivity)
      have hDterm : 0 ≤ D b * (energy (coreSum (d := d) C.S_twice (W b) (W b) 0 ^ 2) ωz /
          (((W b : ℝ) + 1) ^ d) ^ 2 +
          energy (coreSum (d := d) C.S_twice (W b) (W b) 2 ^ 2) ωz /
          (((W b : ℝ) + 1) ^ d) ^ 2) := mul_nonneg (hD b) (add_nonneg hsq0 hsq2)
      have hspin : stateSpin ωz 1 ≤ m := by
        have h1' : |stateSpin ωz 1| ≤ ‖stateSpin ωz‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (stateSpin ωz) 1
        exact le_trans (le_abs_self _) (le_trans h1' ((max_spin C hβ).1 ωz hωz))
      have hζ_pos : 0 < ζ.re := hζ
      nlinarith
    exact le_trans h1 h2
  have hlow : ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      x * m - m ^ 2 - ε ≤ s b x ∧ x * m' - m' ^ 2 - ε ≤ s b x := by
    intro x hx ε hε
    rcases rat_approx hx (show 0 < ε / (4 * m) by positivity) (show 0 < ε / 2 by positivity) with
      ⟨k, hkx, hkε⟩
    rw [Filter.eventually_atTop]
    refine ⟨max k (max (B1 k) (B2 k)), fun b hb => ?_⟩
    have hkb : k ≤ b := le_trans (le_max_left _ _) hb
    have hB1b : B1 k ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
    have hB2b : B2 k ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
    have hkmem : k ∈ Finset.range (b + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkb)
    have hW1_le : W1 b k ≤ W b :=
      le_trans (le_max_left _ _)
        (le_trans (Finset.le_sup (f := fun j => max (W1 b j) (W2 b j)) hkmem) (le_max_right _ _))
    have hW2_le : W2 b k ≤ W b :=
      le_trans (le_max_right _ _)
        (le_trans (Finset.le_sup (f := fun j => max (W1 b j) (W2 b j)) hkmem) (le_max_right _ _))
    have hlow1 : ratEnum k * m - m ^ 2 - ((k : ℝ) + 1)⁻¹ ≤ s b (ratEnum k) :=
      (hW1_ex b k).choose_spec hB1b (W b) hW1_le (s b) (hs b)
    have hlow2 : ratEnum k * m' - m' ^ 2 - ((k : ℝ) + 1)⁻¹ ≤ s b (ratEnum k) :=
      (hW2_ex b k).choose_spec hB2b (W b) hW2_le (s b) (hs b)
    have hlip_kx : s b (ratEnum k) - s b x ≤ m * |ratEnum k - x| :=
      le_trans (le_abs_self _) (hLip b (ratEnum k) x)
    have hmd : m * |ratEnum k - x| < ε / 4 := by
      have : m * (ε / (4 * m)) = ε / 4 := by field_simp
      nlinarith
    have hkx_ge : -|ratEnum k - x| ≤ ratEnum k - x := neg_abs_le _
    constructor
    · nlinarith
    · have hm'd : m' * |ratEnum k - x| ≤ m * |ratEnum k - x| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      nlinarith
  have hup : ∀ x : ℝ, 2 * m < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      s b x ≤ x * m - m ^ 2 + ε := by
    intro x hx ε hε
    refine Filter.Eventually.of_forall fun b => ?_
    rcases (hs b x).1 with ⟨ωx, hωx, hsx⟩
    rw [← hsx, energy_rateObs (hW_ge_b b)]
    have hsq1 : stateSpin ωx 1 ^ 2 ≤
        energy (coreSum (d := d) C.S_twice b b 1 ^ 2) ωx / (((b : ℝ) + 1) ^ d) ^ 2 :=
      stateSpin_sq_le_energy_coreSum_sq hωx.1 b 1
    have hsq0 : 0 ≤ energy (coreSum (d := d) C.S_twice (W b) (W b) 0 ^ 2) ωx /
        (((W b : ℝ) + 1) ^ d) ^ 2 :=
      div_nonneg (energy_coreSum_sq_nonneg _ _ _ _ _) (by positivity)
    have hsq2 : 0 ≤ energy (coreSum (d := d) C.S_twice (W b) (W b) 2 ^ 2) ωx /
        (((W b : ℝ) + 1) ^ d) ^ 2 :=
      div_nonneg (energy_coreSum_sq_nonneg _ _ _ _ _) (by positivity)
    have hDterm : 0 ≤ D b * (energy (coreSum (d := d) C.S_twice (W b) (W b) 0 ^ 2) ωx /
        (((W b : ℝ) + 1) ^ d) ^ 2 +
        energy (coreSum (d := d) C.S_twice (W b) (W b) 2 ^ 2) ωx /
        (((W b : ℝ) + 1) ^ d) ^ 2) := mul_nonneg (hD b) (add_nonneg hsq0 hsq2)
    have hspin : stateSpin ωx 1 ≤ m := by
      have h1' : |stateSpin ωx 1| ≤ ‖stateSpin ωx‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (stateSpin ωx) 1
      exact le_trans (le_abs_self _) (le_trans h1' ((max_spin C hβ).1 ωx hωx))
    have hquad : 0 ≤ (m - stateSpin ωx 1) * (x - (m + stateSpin ωx 1)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact Selection.single_radius hm' hlt s g hg hgs hre hlow hup

end HeisenbergDyson
