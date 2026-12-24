-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Subadditive functions of finite sets of lattice sites

A nonnegative, translation-invariant function of the finite subsets of `ℤ^d` that is subadditive for
disjoint unions and bounded on single sites has a limit per site along the cubes `{-N, …, N}^d`.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter

namespace HeisenbergDyson.Fekete

variable {d : ℕ}

/-- The box `{0, …, n - 1}^d`. -/
def box (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) n

lemma mem_box {n : ℕ} {x : Fin d → ℤ} : x ∈ box d n ↔ ∀ i, 0 ≤ x i ∧ x i < n := by
  simp [box, Fintype.mem_piFinset]

lemma card_box (d n : ℕ) : (box d n).card = n ^ d := by
  simp [box, Fintype.card_piFinset]

/-- The hypotheses on the function. -/
structure Subadditive (F : Finset (Fin d → ℤ) → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ F A
  empty : F ∅ = 0
  union : ∀ A B, Disjoint A B → F (A ∪ B) ≤ F A + F B
  shift : ∀ (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ), F (A.image fun x => x + v) = F A
  single : ∀ x, F {x} ≤ a

variable {F : Finset (Fin d → ℤ) → ℝ} {a : ℝ}

lemma Subadditive.sum_le (hF : Subadditive F a) {ι : Type*} (s : Finset ι)
    (A : ι → Finset (Fin d → ℤ)) (hA : (s : Set ι).PairwiseDisjoint A) :
    F (s.biUnion A) ≤ ∑ i ∈ s, F (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [hF.empty]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine (hF.union _ _ ?_).trans (add_le_add le_rfl (ih (hA.subset (by simp))))
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hA (by simp) (by simp [hj]) (fun h => hi (h ▸ hj))

lemma Subadditive.card_le (hF : Subadditive F a) (A : Finset (Fin d → ℤ)) :
    F A ≤ A.card * a := by
  have h := hF.sum_le A (fun x => {x}) (by
    intro x _ y _ hxy
    simpa using hxy)
  rw [Finset.biUnion_singleton_eq_self] at h
  refine h.trans ((Finset.sum_le_sum fun x _ => hF.single x).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The block with the index `j`. -/
def block (m : ℕ) (j : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (box d m).image fun x => x + fun i => (m : ℤ) * j i

lemma mem_block {m : ℕ} {j x : Fin d → ℤ} :
    x ∈ block m j ↔ ∀ i, (m : ℤ) * j i ≤ x i ∧ x i < m * j i + m := by
  constructor
  · intro h i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have := mem_box.mp hy i
    simp only [Pi.add_apply]
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨fun i => x i - m * j i, mem_box.mpr fun i => ?_, ?_⟩
    · have := h i
      omega
    · funext i
      simp

lemma block_disjoint {m : ℕ} {j l : Fin d → ℤ} (h : j ≠ l) :
    Disjoint (block m j) (block m l) := by
  rw [Finset.disjoint_left]
  intro x hj hl
  apply h
  funext i
  have h1 := mem_block.mp hj i
  have h2 := mem_block.mp hl i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (m : ℤ) * j i + m ≤ m * l i := by
      have : j i + 1 ≤ l i := hlt
      nlinarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)]
    omega
  · have : (m : ℤ) * l i + m ≤ m * j i := by
      have : l i + 1 ≤ j i := hlt
      nlinarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)]
    omega

/-- A box of side `n` against `(n / m) ^ d` boxes of side `m`. -/
lemma Subadditive.box_le (hF : Subadditive F a) (m n : ℕ) :
    F (box d n) ≤ ((n / m : ℕ) : ℝ) ^ d * F (box d m) +
      ((n : ℝ) ^ d - ((m * (n / m) : ℕ) : ℝ) ^ d) * a := by
  set q := n / m with hq
  have hmq : m * q ≤ n := Nat.mul_div_le n m
  let T := (box d q).biUnion (block m)
  have hT : T ⊆ box d n := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    apply mem_box.mpr
    intro i
    have h1 := mem_box.mp hj i
    have h2 := mem_block.mp hxj i
    have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    have h3 : (m : ℤ) * j i + m ≤ m * q := by
      have : j i + 1 ≤ q := h1.2
      nlinarith
    have h4 : (m : ℤ) * q ≤ n := by exact_mod_cast hmq
    have h5 : 0 ≤ (m : ℤ) * j i := mul_nonneg hm h1.1
    omega
  have hcardT : T.card = (m * q) ^ d := by
    rw [Finset.card_biUnion (fun j _ l _ h => block_disjoint h)]
    have : ∀ j ∈ box d q, (block m j).card = m ^ d := by
      intro j _
      rw [block, Finset.card_image_of_injective _ (add_left_injective _), card_box]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_box, smul_eq_mul, mul_pow, mul_comm]
  have h1 : F T ≤ (q : ℝ) ^ d * F (box d m) := by
    refine (hF.sum_le _ _ (fun j _ l _ h => block_disjoint h)).trans (le_of_eq ?_)
    have hsame : ∀ j ∈ box d q, F (block m j) = F (box d m) := fun j _ => hF.shift (box d m) _
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, card_box, nsmul_eq_mul]
    push_cast
    ring
  have h2 : F (box d n \ T) ≤ ((n : ℝ) ^ d - ((m * q : ℕ) : ℝ) ^ d) * a := by
    refine (hF.card_le _).trans (le_of_eq ?_)
    rw [Finset.card_sdiff_of_subset hT, card_box, hcardT,
      Nat.cast_sub (Nat.pow_le_pow_left hmq d)]
    push_cast
    ring
  calc F (box d n) = F (T ∪ (box d n \ T)) := by rw [Finset.union_sdiff_of_subset hT]
    _ ≤ F T + F (box d n \ T) := hF.union _ _ Finset.disjoint_sdiff
    _ ≤ _ := add_le_add h1 h2

/-- **The limit per site exists.** -/
theorem Subadditive.tendsto_box (hF : Subadditive F a) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n : ℕ => F (box d n) / (n : ℝ) ^ d) atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n => F (box d n) / (n : ℝ) ^ d
  have hu0 (n) : 0 ≤ u n := div_nonneg (hF.nonneg _) (by positivity)
  let S : Set ℝ := u '' Set.Ici 1
  have hSne : S.Nonempty := ⟨u 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨n, _, rfl⟩; exact hu0 n⟩
  set L := sInf S with hL
  have hL0 : 0 ≤ L := le_csInf hSne (by rintro _ ⟨n, _, rfl⟩; exact hu0 n)
  refine ⟨L, hL0, ?_⟩
  have hlow : ∀ᶠ n : ℕ in atTop, L ≤ u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact csInf_le hSbdd ⟨n, hn, rfl⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨_, ⟨m, hm, rfl⟩, hmL⟩ := exists_lt_of_csInf_lt hSne (show L < L + ε / 2 by linarith)
  have hm1 : 1 ≤ m := hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  -- the covered fraction tends to one
  have hfrac : Tendsto (fun n : ℕ => (((m * (n / m) : ℕ) : ℝ) / n) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ((m * (n / m) : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - (m : ℝ) / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hnR, sub_mul, one_mul, div_mul_cancel₀ _ hnR.ne']
        have h3 : n ≤ m * (n / m) + m := by
          have := Nat.div_add_mod n m
          have := Nat.mod_lt n hm1
          omega
        have : (n : ℝ) ≤ ((m * (n / m) : ℕ) : ℝ) + m := by exact_mod_cast h3
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_one hnR]
        exact_mod_cast Nat.mul_div_le n m
    simpa using h1.pow d
  have hbound : ∀ᶠ n : ℕ in atTop, u n ≤
      u m + (1 - (((m * (n / m) : ℕ) : ℝ) / n) ^ d) * |a| := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hnd : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    have hmd : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    have hle : ((m * (n / m) : ℕ) : ℝ) ^ d ≤ (n : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_div_le n m) d
    have h1 := hF.box_le m n
    have h2 : F (box d n) ≤ (n : ℝ) ^ d * u m +
        ((n : ℝ) ^ d - ((m * (n / m) : ℕ) : ℝ) ^ d) * |a| := by
      have e1 : ((n / m : ℕ) : ℝ) ^ d * F (box d m) =
          ((m * (n / m) : ℕ) : ℝ) ^ d * u m := by
        dsimp only [u]
        push_cast
        rw [mul_pow]
        field_simp
      have e2 := mul_le_mul_of_nonneg_right hle (hu0 m)
      have e3 := mul_le_mul_of_nonneg_left (le_abs_self a) (sub_nonneg.mpr hle)
      linarith
    calc u n ≤ ((n : ℝ) ^ d * u m +
          ((n : ℝ) ^ d - ((m * (n / m) : ℕ) : ℝ) ^ d) * |a|) / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right h2 hnd.le
      _ = _ := by rw [div_pow]; field_simp
  have hgap : ∀ᶠ n : ℕ in atTop,
      (1 - (((m * (n / m) : ℕ) : ℝ) / n) ^ d) * |a| < ε / 2 := by
    have : Tendsto (fun n : ℕ => (1 - (((m * (n / m) : ℕ) : ℝ) / n) ^ d) * |a|) atTop (𝓝 0) := by
      simpa using (hfrac.const_sub 1).mul_const |a|
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlow.and (hbound.and hgap))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hn₀ n (le_of_lt hn)
  rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ u n - L)]
  linarith

/-- The cube `{-N, …, N}^d` is a translate of the box of side `2 N + 1`. -/
lemma cube_eq (N : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N) =
      (box d (2 * N + 1)).image fun x => x + fun _ => -(N : ℤ) := by
  ext x
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro h
    refine ⟨fun i => x i + N, mem_box.mpr fun i => ?_, ?_⟩
    · have := h i
      push_cast
      omega
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩ i
    have := mem_box.mp hy i
    push_cast at this
    simp only [Pi.add_apply]
    omega

theorem Subadditive.tendsto_cube (hF : Subadditive F a) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun N : ℕ =>
      F (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N) /
        ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N).card : ℝ)) atTop (𝓝 L) := by
  obtain ⟨L, hL, h⟩ := hF.tendsto_box
  refine ⟨L, hL, ?_⟩
  have h1 : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => (by omega : N ≤ 2 * N + 1)) tendsto_id
  refine (h.comp h1).congr fun N => ?_
  rw [Function.comp_apply, cube_eq, hF.shift,
    Finset.card_image_of_injective _ (add_left_injective _), card_box]
  push_cast
  ring

end HeisenbergDyson.Fekete
