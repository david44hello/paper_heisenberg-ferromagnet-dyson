-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import Mathlib

/-!
# A uniform permutation as a product of independent swaps

Finitely many independent swaps with suitable probabilities, one after the other, give a uniformly
distributed permutation of `ℓ` points.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Seam

/-- The product of the swaps `(u i, v i)`, `i < c`, that are chosen by the coins; the swap with the
smallest index acts first. -/
def swapProd {ℓ : ℕ} (c : ℕ) (u v : ℕ → Fin ℓ) (coin : ℕ → Bool) : Equiv.Perm (Fin ℓ) :=
  match c with
  | 0 => 1
  | c + 1 => (if coin c then Equiv.swap (u c) (v c) else 1) * swapProd c u v coin

/-- The coins `i < c`, continued by `false`. -/
def extendCoin {c : ℕ} (coin : Fin c → Bool) (i : ℕ) : Bool := if h : i < c then coin ⟨i, h⟩ else false

private theorem swapProd_congr {ℓ : ℕ} (c : ℕ) (u v : ℕ → Fin ℓ)
    (coin₁ coin₂ : ℕ → Bool) :
    (∀ i, i < c → coin₁ i = coin₂ i) →
      swapProd c u v coin₁ = swapProd c u v coin₂ := by
  induction c with
  | zero =>
      intro _
      rfl
  | succ c ih =>
      intro h
      simp only [swapProd]
      rw [h c (Nat.lt_succ_self c),
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private def snocCoin {c : ℕ} (coin : Fin c → Bool) (b : Bool) :
    Fin (c + 1) → Bool :=
  Fin.lastCases b coin

private theorem snocCoin_castSucc {c : ℕ} (coin : Fin c → Bool) (b : Bool)
    (i : Fin c) :
    snocCoin coin b i.castSucc = coin i := by
  simp [snocCoin]

private theorem snocCoin_last {c : ℕ} (coin : Fin c → Bool) (b : Bool) :
    snocCoin coin b (Fin.last c) = b := by
  simp [snocCoin]

private def snocCoinEquiv (c : ℕ) :
    ((Fin c → Bool) × Bool) ≃ (Fin (c + 1) → Bool) where
  toFun q := snocCoin q.1 q.2
  invFun coin := (fun i => coin i.castSucc, coin (Fin.last c))
  left_inv := by
    rintro ⟨coin, b⟩
    apply Prod.ext
    · funext i
      exact snocCoin_castSucc coin b i
    · exact snocCoin_last coin b
  right_inv := by
    intro coin
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact snocCoin_last _ _
    · exact snocCoin_castSucc _ _ j

private def coinWeight {c : ℕ} (p : ℕ → ℝ) (coin : Fin c → Bool) : ℝ :=
  ∏ i, if coin i then p i else 1 - p i

private theorem coinWeight_snoc {c : ℕ} (p : ℕ → ℝ)
    (coin : Fin c → Bool) (b : Bool) :
    coinWeight p (snocCoin coin b) =
      coinWeight p coin * (if b then p c else 1 - p c) := by
  simp [coinWeight, Fin.prod_univ_castSucc, snocCoin]

private theorem swapProd_snoc {ℓ c : ℕ} (u v : ℕ → Fin ℓ)
    (coin : Fin c → Bool) (b : Bool) :
    swapProd (c + 1) u v (extendCoin (snocCoin coin b)) =
      (if b then Equiv.swap (u c) (v c) else 1) *
        swapProd c u v (extendCoin coin) := by
  have hlast : extendCoin (snocCoin coin b) c = b := by
    rw [extendCoin, dif_pos (Nat.lt_succ_self c)]
    change snocCoin coin b (Fin.last c) = b
    exact snocCoin_last coin b
  have hpref :
      swapProd c u v (extendCoin (snocCoin coin b)) =
        swapProd c u v (extendCoin coin) := by
    apply swapProd_congr
    intro i hi
    rw [extendCoin, dif_pos (Nat.lt_succ_of_lt hi),
      extendCoin, dif_pos hi]
    change snocCoin coin b (⟨i, hi⟩ : Fin c).castSucc = coin ⟨i, hi⟩
    exact snocCoin_castSucc coin b ⟨i, hi⟩
  change
    (if extendCoin (snocCoin coin b) c then Equiv.swap (u c) (v c) else 1) *
        swapProd c u v (extendCoin (snocCoin coin b)) = _
  rw [hlast, hpref]

private theorem sum_bool (f : Bool → ℝ) :
    (∑ b, f b) = f false + f true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h]
  simp

private def coinAverage {ℓ : ℕ} (c : ℕ) (u v : ℕ → Fin ℓ)
    (p : ℕ → ℝ) (F : Equiv.Perm (Fin ℓ) → ℝ) : ℝ :=
  ∑ coin : Fin c → Bool,
    coinWeight p coin * F (swapProd c u v (extendCoin coin))

private def swapAvg {ℓ : ℕ} (c : ℕ) (u v : ℕ → Fin ℓ)
    (p : ℕ → ℝ) (F : Equiv.Perm (Fin ℓ) → ℝ) : ℝ :=
  match c with
  | 0 => F 1
  | c + 1 =>
      (1 - p c) * swapAvg c u v p F +
        p c * swapAvg c u v p (fun σ => F (Equiv.swap (u c) (v c) * σ))

private theorem coinAverage_succ {ℓ : ℕ} (c : ℕ) (u v : ℕ → Fin ℓ)
    (p : ℕ → ℝ) (F : Equiv.Perm (Fin ℓ) → ℝ) :
    coinAverage (c + 1) u v p F =
      (1 - p c) * coinAverage c u v p F +
        p c * coinAverage c u v p (fun σ => F (Equiv.swap (u c) (v c) * σ)) := by
  unfold coinAverage
  calc
    (∑ coin : Fin (c + 1) → Bool,
        coinWeight p coin * F (swapProd (c + 1) u v (extendCoin coin))) =
        ∑ q : (Fin c → Bool) × Bool,
          coinWeight p (snocCoin q.1 q.2) *
            F (swapProd (c + 1) u v (extendCoin (snocCoin q.1 q.2))) := by
      symm
      exact Fintype.sum_equiv (snocCoinEquiv c) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_bool, coinWeight_snoc, swapProd_snoc,
        Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro coin _
        ring
      · apply Finset.sum_congr rfl
        intro coin _
        ring

private theorem coinAverage_eq_swapAvg {ℓ : ℕ} (c : ℕ)
    (u v : ℕ → Fin ℓ) (p : ℕ → ℝ) (F : Equiv.Perm (Fin ℓ) → ℝ) :
    coinAverage c u v p F = swapAvg c u v p F := by
  induction c generalizing F with
  | zero =>
      simp [coinAverage, coinWeight, swapProd, swapAvg]
  | succ c ih =>
      rw [coinAverage_succ]
      simp only [swapAvg, ih]

/-- Permutations fixing all points whose indices are at least `k`. -/
private def initialPerms (ℓ k : ℕ) : Finset (Equiv.Perm (Fin ℓ)) :=
  Finset.univ.filter (fun σ => ∀ i : Fin ℓ, k ≤ (i : ℕ) → σ i = i)

private theorem initialPerms_zero (ℓ : ℕ) :
    initialPerms ℓ 0 = {1} := by
  ext σ
  simp only [initialPerms, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    apply Equiv.ext
    intro i
    exact h i (Nat.zero_le _)
  · rintro rfl
    intro i _
    rfl

private theorem initialPerms_top (ℓ : ℕ) :
    initialPerms ℓ ℓ = Finset.univ := by
  ext σ
  simp only [initialPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro _
    trivial
  · intro _ i hi
    exact False.elim ((not_le_of_gt i.isLt) hi)

private def UniformInitial (ℓ k : ℕ) : Prop :=
  ∃ (c : ℕ) (u v : ℕ → Fin ℓ) (p : ℕ → ℝ),
    (∀ i < c, u i ≠ v i) ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ F : Equiv.Perm (Fin ℓ) → ℝ,
      swapAvg c u v p F =
        (k.factorial : ℝ)⁻¹ * ∑ σ ∈ initialPerms ℓ k, F σ

private theorem uniformInitial_zero (ℓ : ℕ) (hℓ : 0 < ℓ) :
    UniformInitial ℓ 0 := by
  refine ⟨0, (fun _ => ⟨0, hℓ⟩), (fun _ => ⟨0, hℓ⟩),
    (fun _ => 0), ?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro i
    constructor <;> norm_num
  · intro F
    simp [swapAvg, initialPerms_zero]

private theorem mem_initialPerms {ℓ k : ℕ} {σ : Equiv.Perm (Fin ℓ)} :
    σ ∈ initialPerms ℓ k ↔
      ∀ i : Fin ℓ, k ≤ (i : ℕ) → σ i = i := by
  simp only [initialPerms, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem initialPerms_mono {ℓ k m : ℕ} (hkm : k ≤ m)
    {σ : Equiv.Perm (Fin ℓ)} (hσ : σ ∈ initialPerms ℓ k) :
    σ ∈ initialPerms ℓ m := by
  apply mem_initialPerms.mpr
  intro i hi
  exact (mem_initialPerms.mp hσ) i (hkm.trans hi)

private theorem initialPerms_mul {ℓ k : ℕ} {σ τ : Equiv.Perm (Fin ℓ)}
    (hσ : σ ∈ initialPerms ℓ k) (hτ : τ ∈ initialPerms ℓ k) :
    σ * τ ∈ initialPerms ℓ k := by
  apply mem_initialPerms.mpr
  intro i hi
  change σ (τ i) = i
  rw [(mem_initialPerms.mp hτ) i hi, (mem_initialPerms.mp hσ) i hi]

private theorem initialPerms_inv {ℓ k : ℕ} {σ : Equiv.Perm (Fin ℓ)}
    (hσ : σ ∈ initialPerms ℓ k) :
    σ⁻¹ ∈ initialPerms ℓ k := by
  apply mem_initialPerms.mpr
  intro i hi
  apply σ.injective
  change σ (σ.symm i) = σ i
  rw [σ.apply_symm_apply, (mem_initialPerms.mp hσ) i hi]

private theorem initialPerms_step_iff {ℓ k : ℕ} (hk : k < ℓ)
    {σ : Equiv.Perm (Fin ℓ)} :
    σ ∈ initialPerms ℓ k ↔
      σ ∈ initialPerms ℓ (k + 1) ∧ σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
  constructor
  · intro hσ
    exact ⟨initialPerms_mono (Nat.le_succ k) hσ,
      (mem_initialPerms.mp hσ) ⟨k, hk⟩ (Nat.le_refl k)⟩
  · rintro ⟨hσ, hfix⟩
    apply mem_initialPerms.mpr
    intro i hi
    by_cases hi' : k + 1 ≤ (i : ℕ)
    · exact (mem_initialPerms.mp hσ) i hi'
    · have heq : i = ⟨k, hk⟩ := by
        apply Fin.ext
        change (i : ℕ) = k
        omega
      simpa only [heq] using hfix

private theorem initialPerms_apply_lt {ℓ k : ℕ} {σ : Equiv.Perm (Fin ℓ)}
    (hσ : σ ∈ initialPerms ℓ k) (i : Fin ℓ) (hi : (i : ℕ) < k) :
    (σ i : ℕ) < k := by
  by_contra hn
  have hfix := (mem_initialPerms.mp hσ) (σ i) (Nat.le_of_not_gt hn)
  have heq : σ i = i := σ.injective hfix
  apply hn
  simpa only [heq] using hi

private theorem swap_mem_initialPerms {ℓ k : ℕ} (a b : Fin ℓ)
    (ha : (a : ℕ) < k) (hb : (b : ℕ) < k) :
    Equiv.swap a b ∈ initialPerms ℓ k := by
  apply mem_initialPerms.mpr
  intro i hi
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    subst i
    omega
  · intro heq
    subst i
    omega

private def initialSum (ℓ k : ℕ) (F : Equiv.Perm (Fin ℓ) → ℝ) : ℝ :=
  ∑ σ ∈ initialPerms ℓ k, F σ

private theorem initialSum_mul {ℓ k : ℕ} {τ : Equiv.Perm (Fin ℓ)}
    (hτ : τ ∈ initialPerms ℓ k) (F : Equiv.Perm (Fin ℓ) → ℝ) :
    initialSum ℓ k (fun σ => F (τ * σ)) = initialSum ℓ k F := by
  unfold initialSum
  refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact initialPerms_mul hτ hσ
  · intro σ hσ ρ hρ heq
    exact mul_left_cancel heq
  · intro σ hσ
    refine ⟨τ⁻¹ * σ, initialPerms_mul (initialPerms_inv hτ) hσ, ?_⟩
    simp [← mul_assoc]
  · intro σ hσ
    rfl

private def insertionPoint {ℓ : ℕ} (k : ℕ) (hk : k < ℓ) (i : ℕ) : Fin ℓ :=
  ⟨min i k, lt_of_le_of_lt (min_le_right i k) hk⟩

private theorem insertionPoint_val {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    (i : ℕ) (hi : i ≤ k) :
    (insertionPoint k hk i : ℕ) = i := by
  simp only [insertionPoint, min_eq_left hi]

private def starSwap {ℓ : ℕ} (k : ℕ) (hk : k < ℓ) (i : ℕ) :
    Equiv.Perm (Fin ℓ) :=
  Equiv.swap ⟨k, hk⟩ (insertionPoint k hk i)

private theorem starSwap_last {ℓ : ℕ} (k : ℕ) (hk : k < ℓ) :
    starSwap k hk k = 1 := by
  simp [starSwap, insertionPoint]
  rfl

private theorem starSwap_apply_new {ℓ : ℕ} (k : ℕ) (hk : k < ℓ) (i : ℕ) :
    starSwap k hk i ⟨k, hk⟩ = insertionPoint k hk i := by
  exact Equiv.swap_apply_left _ _

private theorem starSwap_mem {ℓ : ℕ} (k : ℕ) (hk : k < ℓ) (i : ℕ) :
    starSwap k hk i ∈ initialPerms ℓ (k + 1) := by
  apply swap_mem_initialPerms
  · exact Nat.lt_succ_self k
  · change min i k < k + 1
    exact Nat.lt_succ_of_le (min_le_right i k)

private theorem initialSum_star_stable {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    {i j : ℕ} (hij : i < j) (hj : j < k)
    (F : Equiv.Perm (Fin ℓ) → ℝ) :
    initialSum ℓ k (fun σ => F (starSwap k hk j * (starSwap k hk i * σ))) =
      initialSum ℓ k (fun σ => F (starSwap k hk i * σ)) := by
  let x : Fin ℓ := ⟨k, hk⟩
  let a : Fin ℓ := insertionPoint k hk i
  let b : Fin ℓ := insertionPoint k hk j
  have hi' : i ≤ k := by omega
  have hj' : j ≤ k := by omega
  have hax : a ≠ x := by
    intro heq
    have hv := congrArg Fin.val heq
    change (insertionPoint k hk i : ℕ) = k at hv
    rw [insertionPoint_val k hk i hi'] at hv
    omega
  have hab : a ≠ b := by
    intro heq
    have hv := congrArg Fin.val heq
    change (insertionPoint k hk i : ℕ) = (insertionPoint k hk j : ℕ) at hv
    rw [insertionPoint_val k hk i hi', insertionPoint_val k hk j hj'] at hv
    omega
  let g := starSwap k hk i * (starSwap k hk j * starSwap k hk i)
  have hg : g ∈ initialPerms ℓ k := by
    apply (initialPerms_step_iff hk).mpr
    refine ⟨initialPerms_mul (starSwap_mem k hk i)
      (initialPerms_mul (starSwap_mem k hk j) (starSwap_mem k hk i)), ?_⟩
    change Equiv.swap x a (Equiv.swap x b (Equiv.swap x a x)) = x
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hax hab, Equiv.swap_apply_right]
  have heq (σ : Equiv.Perm (Fin ℓ)) :
      starSwap k hk i * (g * σ) =
        starSwap k hk j * (starSwap k hk i * σ) := by
    apply Equiv.ext
    intro z
    change Equiv.swap x a
      (Equiv.swap x a (Equiv.swap x b (Equiv.swap x a (σ z)))) =
        Equiv.swap x b (Equiv.swap x a (σ z))
    exact Equiv.swap_apply_self _ _ _
  calc
    initialSum ℓ k (fun σ => F (starSwap k hk j * (starSwap k hk i * σ))) =
        initialSum ℓ k (fun σ => F (starSwap k hk i * (g * σ))) := by
      unfold initialSum
      apply Finset.sum_congr rfl
      intro σ _
      exact (congrArg F (heq σ)).symm
    _ = _ := initialSum_mul hg (fun σ => F (starSwap k hk i * σ))

private theorem initialSum_succ {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    (F : Equiv.Perm (Fin ℓ) → ℝ) :
    initialSum ℓ (k + 1) F =
      ∑ j ∈ Finset.range (k + 1),
        initialSum ℓ k (fun σ => F (starSwap k hk j * σ)) := by
  unfold initialSum
  symm
  calc
    (∑ j ∈ Finset.range (k + 1),
        ∑ σ ∈ initialPerms ℓ k, F (starSwap k hk j * σ)) =
        ∑ a ∈ Finset.range (k + 1) ×ˢ initialPerms ℓ k,
          F (starSwap k hk a.1 * a.2) := by
      rw [Finset.sum_product]
    _ = ∑ σ ∈ initialPerms ℓ (k + 1), F σ := by
      refine Finset.sum_bij (fun a _ => starSwap k hk a.1 * a.2) ?_ ?_ ?_ ?_
      · intro a ha
        exact initialPerms_mul (starSwap_mem k hk a.1)
          (initialPerms_mono (Nat.le_succ k) (Finset.mem_product.mp ha).2)
      · intro a ha b hb heq
        rcases Finset.mem_product.mp ha with ⟨ha, haσ⟩
        rcases Finset.mem_product.mp hb with ⟨hb, hbσ⟩
        have ha' : a.1 < k + 1 := Finset.mem_range.mp ha
        have hb' : b.1 < k + 1 := Finset.mem_range.mp hb
        have hax : a.2 ⟨k, hk⟩ = ⟨k, hk⟩ :=
          (mem_initialPerms.mp haσ) ⟨k, hk⟩ (Nat.le_refl k)
        have hbx : b.2 ⟨k, hk⟩ = ⟨k, hk⟩ :=
          (mem_initialPerms.mp hbσ) ⟨k, hk⟩ (Nat.le_refl k)
        have hp : insertionPoint k hk a.1 = insertionPoint k hk b.1 := by
          have hv := congrArg (fun ρ : Equiv.Perm (Fin ℓ) => ρ ⟨k, hk⟩) heq
          simpa only [Equiv.Perm.mul_apply, hax, hbx, starSwap_apply_new] using hv
        have hab : a.1 = b.1 := by
          have hv := congrArg Fin.val hp
          simpa only [insertionPoint_val k hk a.1 (by omega),
            insertionPoint_val k hk b.1 (by omega)] using hv
        have hs : starSwap k hk a.1 = starSwap k hk b.1 :=
          congrArg (starSwap k hk) hab
        rw [← hs] at heq
        exact Prod.ext hab (mul_left_cancel heq)
      · intro σ hσ
        let x : Fin ℓ := ⟨k, hk⟩
        have hx : (σ x : ℕ) < k + 1 :=
          initialPerms_apply_lt hσ x (Nat.lt_succ_self k)
        let j : ℕ := (σ x : ℕ)
        have hj : j ≤ k := by
          dsimp [j]
          omega
        have hp : insertionPoint k hk j = σ x := by
          apply Fin.ext
          exact insertionPoint_val k hk j hj
        let τ := starSwap k hk j * σ
        have hτ : τ ∈ initialPerms ℓ k := by
          apply (initialPerms_step_iff hk).mpr
          refine ⟨initialPerms_mul (starSwap_mem k hk j) hσ, ?_⟩
          change Equiv.swap x (insertionPoint k hk j) (σ x) = x
          rw [hp, Equiv.swap_apply_right]
        refine ⟨(j, τ),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, hτ⟩, ?_⟩
        change starSwap k hk j * (starSwap k hk j * σ) = σ
        apply Equiv.ext
        intro z
        change Equiv.swap ⟨k, hk⟩ (insertionPoint k hk j)
          (Equiv.swap ⟨k, hk⟩ (insertionPoint k hk j) (σ z)) = σ z
        exact Equiv.swap_apply_self _ _ _
      · intro a ha
        rfl

private theorem swapAvg_congr {ℓ : ℕ} (c : ℕ)
    (u₁ v₁ u₂ v₂ : ℕ → Fin ℓ) (p₁ p₂ : ℕ → ℝ) :
    (∀ i, i < c → u₁ i = u₂ i) →
    (∀ i, i < c → v₁ i = v₂ i) →
    (∀ i, i < c → p₁ i = p₂ i) →
    ∀ F : Equiv.Perm (Fin ℓ) → ℝ,
      swapAvg c u₁ v₁ p₁ F = swapAvg c u₂ v₂ p₂ F := by
  induction c with
  | zero =>
      intro _ _ _ F
      rfl
  | succ c ih =>
      intro hu hv hp F
      have hu' : ∀ i, i < c → u₁ i = u₂ i :=
        fun i hi => hu i (Nat.lt_succ_of_lt hi)
      have hv' : ∀ i, i < c → v₁ i = v₂ i :=
        fun i hi => hv i (Nat.lt_succ_of_lt hi)
      have hp' : ∀ i, i < c → p₁ i = p₂ i :=
        fun i hi => hp i (Nat.lt_succ_of_lt hi)
      simp only [swapAvg]
      rw [hu c (Nat.lt_succ_self c), hv c (Nat.lt_succ_self c),
        hp c (Nat.lt_succ_self c), ih hu' hv' hp' F,
        ih hu' hv' hp' (fun σ => F (Equiv.swap (u₂ c) (v₂ c) * σ))]

private def Realizable (ℓ : ℕ)
    (A : (Equiv.Perm (Fin ℓ) → ℝ) → ℝ) : Prop :=
  ∃ (c : ℕ) (u v : ℕ → Fin ℓ) (p : ℕ → ℝ),
    (∀ i < c, u i ≠ v i) ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ F : Equiv.Perm (Fin ℓ) → ℝ, swapAvg c u v p F = A F

private theorem realizable_append {ℓ : ℕ}
    {A : (Equiv.Perm (Fin ℓ) → ℝ) → ℝ} (hA : Realizable ℓ A)
    (a b : Fin ℓ) (hab : a ≠ b) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) :
    Realizable ℓ (fun F =>
      (1 - q) * A F + q * A (fun σ => F (Equiv.swap a b * σ))) := by
  rcases hA with ⟨c, u, v, p, huv, hp, havg⟩
  let u' := Function.update u c a
  let v' := Function.update v c b
  let p' := Function.update p c q
  have hprefix (G : Equiv.Perm (Fin ℓ) → ℝ) :
      swapAvg c u' v' p' G = swapAvg c u v p G := by
    apply swapAvg_congr
    · intro i hi
      simp [u', show i ≠ c by omega, show c ≠ i by omega]
    · intro i hi
      simp [v', show i ≠ c by omega, show c ≠ i by omega]
    · intro i hi
      simp [p', show i ≠ c by omega, show c ≠ i by omega]
  refine ⟨c + 1, u', v', p', ?_, ?_, ?_⟩
  · intro i hi
    by_cases hic : i = c
    · subst i
      simpa [u', v'] using hab
    · have hi' : i < c := by omega
      simpa [u', v', hic, Ne.symm hic] using huv i hi'
  · intro i
    by_cases hic : i = c
    · subst i
      simpa [p'] using hq
    · simpa [p', hic, Ne.symm hic] using hp i
  · intro F
    have hu : u' c = a := by simp [u']
    have hv : v' c = b := by simp [v']
    have hp0 : p' c = q := by simp [p']
    change (1 - p' c) * swapAvg c u' v' p' F +
      p' c * swapAvg c u' v' p'
        (fun σ => F (Equiv.swap (u' c) (v' c) * σ)) = _
    simp only [hp0, hu, hv, hprefix, havg]

private def insertionAverage {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    (j : ℕ) (F : Equiv.Perm (Fin ℓ) → ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ((k : ℝ) + 1)⁻¹ *
    ((((k : ℝ) + 1) - (j : ℝ)) * initialSum ℓ k F +
      ∑ i ∈ Finset.range j,
        initialSum ℓ k (fun σ => F (starSwap k hk i * σ)))

private theorem insertionAverage_zero {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    (F : Equiv.Perm (Fin ℓ) → ℝ) :
    insertionAverage k hk 0 F =
      (k.factorial : ℝ)⁻¹ * initialSum ℓ k F := by
  have hf : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero k)
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold insertionAverage
  simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero]
  field_simp [hf, hn] <;> ring

private theorem insertionAverage_succ {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    (j : ℕ) (hj : j < k) (F : Equiv.Perm (Fin ℓ) → ℝ) :
    insertionAverage k hk (j + 1) F =
      (1 - (((k : ℝ) + 1) - (j : ℝ))⁻¹) * insertionAverage k hk j F +
        (((k : ℝ) + 1) - (j : ℝ))⁻¹ *
          insertionAverage k hk j (fun σ => F (starSwap k hk j * σ)) := by
  have hs :
      (∑ i ∈ Finset.range j,
        initialSum ℓ k (fun σ =>
          F (starSwap k hk j * (starSwap k hk i * σ)))) =
      ∑ i ∈ Finset.range j,
        initialSum ℓ k (fun σ => F (starSwap k hk i * σ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact initialSum_star_stable k hk (Finset.mem_range.mp hi) hj F
  have hjr : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj
  have hd : ((k : ℝ) + 1) - (j : ℝ) ≠ 0 := by linarith
  have hf : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero k)
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold insertionAverage
  simp only [Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]
  rw [hs]
  field_simp [hf, hn, hd] <;> ring

private theorem insertionAverage_top {ℓ : ℕ} (k : ℕ) (hk : k < ℓ)
    (F : Equiv.Perm (Fin ℓ) → ℝ) :
    insertionAverage k hk k F =
      ((k + 1).factorial : ℝ)⁻¹ * initialSum ℓ (k + 1) F := by
  rw [initialSum_succ k hk F]
  unfold insertionAverage
  rw [Finset.sum_range_succ]
  simp only [starSwap_last, one_mul]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero k)
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf, hn] <;> ring

/-- The remaining insertion step: append the swaps involving the new point `k`. -/
private theorem uniformInitial_succ (ℓ k : ℕ) (hk : k < ℓ)
    (h : UniformInitial ℓ k) : UniformInitial ℓ (k + 1) := by
  have hstart : Realizable ℓ (insertionAverage k hk 0) := by
    rcases h with ⟨c, u, v, p, huv, hp, havg⟩
    refine ⟨c, u, v, p, huv, hp, ?_⟩
    intro F
    rw [insertionAverage_zero]
    exact havg F
  have hsteps : ∀ j : ℕ, j ≤ k → Realizable ℓ (insertionAverage k hk j) := by
    intro j
    induction j with
    | zero =>
        intro _
        exact hstart
    | succ j ih =>
        intro hj
        have hjk : j < k := by omega
        let q : ℝ := (((k : ℝ) + 1) - (j : ℝ))⁻¹
        have hab : (⟨k, hk⟩ : Fin ℓ) ≠ insertionPoint k hk j := by
          intro heq
          have hv := congrArg Fin.val heq
          change k = (insertionPoint k hk j : ℕ) at hv
          rw [insertionPoint_val k hk j (by omega)] at hv
          omega
        have hjr : (j : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (show j ≤ k by omega)
        have hd : 1 ≤ ((k : ℝ) + 1) - (j : ℝ) := by linarith
        have hdpos : 0 < ((k : ℝ) + 1) - (j : ℝ) := by linarith
        have hq : 0 ≤ q ∧ q ≤ 1 := by
          dsimp [q]
          constructor
          · exact inv_nonneg.mpr (le_of_lt hdpos)
          · rw [← one_div, div_le_iff₀ hdpos]
            simpa only [one_mul] using hd
        have hnext := realizable_append (ih (by omega))
          ⟨k, hk⟩ (insertionPoint k hk j) hab q hq
        have heq :
            (fun F : Equiv.Perm (Fin ℓ) → ℝ =>
              (1 - q) * insertionAverage k hk j F +
                q * insertionAverage k hk j
                  (fun σ => F (Equiv.swap ⟨k, hk⟩ (insertionPoint k hk j) * σ))) =
            insertionAverage k hk (j + 1) := by
          funext F
          exact (insertionAverage_succ k hk j hjk F).symm
        rw [heq] at hnext
        exact hnext
  rcases hsteps k (Nat.le_refl k) with ⟨c, u, v, p, huv, hp, havg⟩
  refine ⟨c, u, v, p, huv, hp, ?_⟩
  intro F
  simpa only [insertionAverage_top, initialSum] using havg F

/-- **Independent swaps give the uniform law.** -/
theorem uniform_swaps (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ (c : ℕ) (u v : ℕ → Fin ℓ) (p : ℕ → ℝ), (∀ i < c, u i ≠ v i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ F : Equiv.Perm (Fin ℓ) → ℝ,
        ∑ coin : Fin c → Bool, (∏ i, if coin i then p i else 1 - p i) *
          F (swapProd c u v (extendCoin coin)) = (ℓ.factorial : ℝ)⁻¹ * ∑ σ, F σ := by
  have hstage : ∀ k : ℕ, k ≤ ℓ → UniformInitial ℓ k := by
    intro k
    induction k with
    | zero =>
        intro _
        exact uniformInitial_zero ℓ hℓ
    | succ k ih =>
        intro hk
        exact uniformInitial_succ ℓ k (by omega) (ih (by omega))
  rcases hstage ℓ (Nat.le_refl ℓ) with ⟨c, u, v, p, huv, hp, havg⟩
  refine ⟨c, u, v, p, huv, hp, ?_⟩
  intro F
  change coinAverage c u v p F = _
  rw [coinAverage_eq_swapAvg]
  simpa only [initialPerms_top] using havg F

end HeisenbergDyson.Seam
