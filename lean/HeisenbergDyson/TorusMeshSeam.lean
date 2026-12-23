-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.PatternExists
import HeisenbergDyson.MeshPressureSeam

/-!
# A seam with probabilities away from one

Finitely many independent swaps with probabilities at most `1 / 2` give a uniform permutation of the
slots of one site. One copy for every site, one site after the other, multiplies to the symmetrizer.
The number of swaps at one site and the smallest probability do not depend on the set of the sites.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open OAI.Heisenberg OAI.Heisenberg.MeshPair

namespace HeisenbergDyson.TorusSeam

open private swapAvg coinAverage coinAverage_eq_swapAvg initialPerms initialPerms_zero
  initialPerms_top initialSum insertionPoint insertionPoint_val insertionAverage
  insertionAverage_zero insertionAverage_succ insertionAverage_top swapAvg_congr
  from HeisenbergDyson.Seam

open private swapExpect swapExpect_sites prodBlocks prodBlocks_apply_full from
  HeisenbergDyson.PatternExists

/-! ### Swaps with probabilities at most one half -/

/-- The average `A` is the average over a product of swaps with probabilities at most `1 / 2`. -/
private def Mild (ℓ : ℕ) (A : (Equiv.Perm (Fin ℓ) → ℝ) → ℝ) : Prop :=
  ∃ (c : ℕ) (u v : ℕ → Fin ℓ) (p : ℕ → ℝ), (∀ i < c, u i ≠ v i) ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) ∧ ∀ F : Equiv.Perm (Fin ℓ) → ℝ, swapAvg c u v p F = A F

private lemma mild_append {ℓ : ℕ} {A : (Equiv.Perm (Fin ℓ) → ℝ) → ℝ} (hA : Mild ℓ A)
    (a b : Fin ℓ) (hab : a ≠ b) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1 / 2) :
    Mild ℓ (fun F => (1 - q) * A F + q * A (fun σ => F (Equiv.swap a b * σ))) := by
  obtain ⟨c, u, v, p, huv, hp, havg⟩ := hA
  have hprefix (G : Equiv.Perm (Fin ℓ) → ℝ) :
      swapAvg c (Function.update u c a) (Function.update v c b) (Function.update p c q) G =
        swapAvg c u v p G := by
    apply swapAvg_congr <;> intro i hi <;> rw [Function.update_of_ne hi.ne]
  refine ⟨c + 1, Function.update u c a, Function.update v c b, Function.update p c q, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne]
      exact huv i hi
    · rwa [Function.update_self, Function.update_self]
  · intro i
    by_cases hi : i = c
    · rw [hi, Function.update_self]
      exact hq
    · rw [Function.update_of_ne hi]
      exact hp i
  · intro F
    rw [swapAvg]
    simp only [Function.update_self, hprefix, havg]

private lemma mild_step {ℓ k : ℕ} (hk : k < ℓ)
    (h : Mild ℓ fun F => (k.factorial : ℝ)⁻¹ * initialSum ℓ k F) :
    Mild ℓ fun F => ((k + 1).factorial : ℝ)⁻¹ * initialSum ℓ (k + 1) F := by
  have hsteps : ∀ j : ℕ, j ≤ k → Mild ℓ (insertionAverage k hk j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rwa [show insertionAverage k hk 0 = fun F => (k.factorial : ℝ)⁻¹ * initialSum ℓ k F from
        funext fun F => insertionAverage_zero k hk F]
    | succ j ih =>
      intro hj
      have hjr : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      have hab : (⟨k, hk⟩ : Fin ℓ) ≠ insertionPoint k hk j := by
        intro heq
        have hv := congrArg Fin.val heq
        rw [insertionPoint_val k hk j (by omega)] at hv
        exact absurd hv (by simp only; omega)
      have hq : 0 ≤ (((k : ℝ) + 1) - (j : ℝ))⁻¹ ∧ (((k : ℝ) + 1) - (j : ℝ))⁻¹ ≤ 1 / 2 := by
        refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
        rw [one_div]
        exact inv_anti₀ two_pos (by linarith)
      have h1 := mild_append (ih (by omega)) _ _ hab _ hq
      rwa [show insertionAverage k hk (j + 1) = _ from
        funext fun F => insertionAverage_succ k hk j (by omega) F]
  have h1 := hsteps k le_rfl
  rwa [show insertionAverage k hk k = _ from funext fun F => insertionAverage_top k hk F] at h1

private lemma mild_uniform {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) (hk : k ≤ ℓ) :
    Mild ℓ fun F => (k.factorial : ℝ)⁻¹ * initialSum ℓ k F := by
  induction k with
  | zero =>
    refine ⟨0, fun _ => ⟨0, hℓ⟩, fun _ => ⟨0, hℓ⟩, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ => ⟨le_rfl, by norm_num⟩, fun F => ?_⟩
    have h1 : initialSum ℓ 0 F = ∑ σ ∈ initialPerms ℓ 0, F σ := rfl
    beta_reduce
    rw [swapAvg, h1, initialPerms_zero, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_mul]
  | succ k ih => exact mild_step hk (ih (Nat.le_of_succ_le hk))

private lemma exists_floor (c : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ ∀ i < c, p i = 0 ∨ c₀ ≤ p i := by
  induction c with
  | zero => exact ⟨1 / 2, by norm_num, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ c ih =>
    obtain ⟨c₀, h0, h1, h2⟩ := ih
    by_cases hc : p c = 0
    · refine ⟨c₀, h0, h1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h2 i hi
      · exact Or.inl hc
    · refine ⟨min c₀ (p c), lt_min h0 (lt_of_le_of_ne (hp c) (Ne.symm hc)),
        (min_le_left _ _).trans h1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact (h2 i hi).imp id fun h => (min_le_left _ _).trans h
      · exact Or.inr (min_le_right _ _)

/-- Independent swaps with probabilities that are `0` or lie between `c₀` and `1 - c₀` give the
uniform law. -/
theorem uniform_swaps_mild (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ (c : ℕ) (u v : ℕ → Fin ℓ) (p : ℕ → ℝ) (c₀ : ℝ), 0 < c₀ ∧ (∀ i < c, u i ≠ v i) ∧
      (∀ i < c, p i = 0 ∨ c₀ ≤ p i ∧ p i ≤ 1 - c₀) ∧
      ∀ F : Equiv.Perm (Fin ℓ) → ℝ,
        ∑ coin : Fin c → Bool, (∏ i : Fin c, if coin i then p i else 1 - p i) *
          F (Seam.swapProd c u v (Seam.extendCoin coin)) =
            (ℓ.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ), F σ := by
  obtain ⟨c, u, v, p, huv, hp, havg⟩ := mild_uniform hℓ ℓ le_rfl
  obtain ⟨c₀, h0, h1, h2⟩ := exists_floor c p fun i => (hp i).1
  refine ⟨c, u, v, p, c₀, h0, huv, fun i hi => (h2 i hi).imp id fun h => ⟨h, ?_⟩, fun F => ?_⟩
  · linarith [(hp i).2]
  · change coinAverage c u v p F = _
    have h3 : initialSum ℓ ℓ F = ∑ σ ∈ initialPerms ℓ ℓ, F σ := rfl
    rw [coinAverage_eq_swapAvg, havg]
    beta_reduce
    rw [h3, initialPerms_top]

/-! ### The product over the sites -/

/-- The site number `i` of an enumeration, continued by `x₀`. -/
private def siteAt {X : Type} {n₁ : ℕ} (e : Fin n₁ ≃ X) (x₀ : X) (i : ℕ) : X :=
  if h : i < n₁ then e ⟨i, h⟩ else x₀

private lemma block_div {c : ℕ} (i r : ℕ) (hr : r < c) : (i * c + r) / c = i := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

private lemma block_mod {c : ℕ} (i r : ℕ) (hr : r < c) : (i * c + r) % c = r := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma swapExpect_seam {X : Type} [Fintype X] {n₁ ℓ c : ℕ} (e : Fin n₁ ≃ X) (x₀ : X)
    (u v : ℕ → Fin ℓ) (p : ℕ → ℝ)
    (hunif : ∀ F : Equiv.Perm (Fin ℓ) → ℝ,
      ∑ coin : Fin c → Bool, (∏ i : Fin c, if coin i then p i else 1 - p i) *
        F (Seam.swapProd c u v (Seam.extendCoin coin)) =
          (ℓ.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ), F σ)
    (F : Equiv.Perm (X × Fin ℓ) → ℝ) :
    swapExpect (fun i => (siteAt e x₀ (i / c), u (i % c))) (fun i => (siteAt e x₀ (i / c), v (i % c)))
        (fun i => p (i % c)) (n₁ * c) F =
      ((ℓ.factorial : ℝ) ^ n₁)⁻¹ *
        ∑ κ : X → Equiv.Perm (Fin ℓ), F (SlotTensor.fiberPerm κ) := by
  have ha (w : ℕ → Fin ℓ) (i : ℕ) (hi : i < n₁) (r : ℕ) (hr : r < c) :
      (fun i => (siteAt e x₀ (i / c), w (i % c))) (0 + (i * c + r)) =
        (e ⟨i, hi⟩, (Equiv.refl (Fin ℓ)).symm (w r)) := by
    beta_reduce
    rw [zero_add, block_div i r hr, block_mod i r hr, siteAt, dif_pos hi]
    rfl
  have hσ (i : ℕ) (_ : i < n₁) (r : ℕ) (hr : r < c) :
      (fun i => p (i % c)) (0 + (i * c + r)) = p r := by
    beta_reduce
    rw [zero_add, block_mod i r hr]
  have h2 := swapExpect_sites (q := 0) e (Equiv.refl (Fin ℓ))
    (fun i => (siteAt e x₀ (i / c), u (i % c))) (fun i => (siteAt e x₀ (i / c), v (i % c)))
    (fun i => p (i % c)) u v p hunif
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (ha u) (ha v) hσ n₁ le_rfl F
  rw [zero_add] at h2
  rw [h2]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun f => ?_
  refine congrArg F (Equiv.ext fun w => ?_)
  obtain ⟨z, i⟩ := w
  rw [prodBlocks_apply_full e (Equiv.refl (Fin ℓ)) f z i]
  rfl

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance torusSeamDecEq (α : Type*) : DecidableEq α := Classical.decEq α

private lemma swapExpect_matrix {V : Type} [Fintype V] (a b : ℕ → V) (σ : ℕ → ℝ) (n : ℕ)
    (M : Matrix (V → Bool) (V → Bool) ℝ) (x y : V → Bool) :
    swapExpect a b σ n (fun π => (M * SlotColor.matrix π) x y) =
      (M * prefixMatrix (fun i => Surface.colorCoin (a i) (b i) (σ i)) n) x y := by
  induction n generalizing M with
  | zero =>
    rw [swapExpect, SlotColor.matrix_one, prefixMatrix]
  | succ n ih =>
    have h1 : (fun π : Equiv.Perm V => (M * SlotColor.matrix (Equiv.swap (a n) (b n) * π)) x y) =
        fun π => ((M * SlotColor.matrix (Equiv.swap (a n) (b n))) * SlotColor.matrix π) x y := by
      funext π
      rw [SlotColor.matrix_mul, Matrix.mul_assoc]
    rw [swapExpect, ih]
    refine (congrArg (fun r => _ + σ n * r) ((congrArg _ h1).trans (ih _))).trans ?_
    rw [prefixMatrix, Surface.colorCoin, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]

/-- **The seam.** There are a bound `m` for the number of layers at one site and a number `c₀ > 0`,
such that every finite set of sites has a list of on-site layers whose product is the symmetrizer. -/
theorem exists_seam (ℓ : ℕ) (hℓ : 0 < ℓ) : ∃ (m : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ (X : Type) [Fintype X] [Nonempty X], ∃ (c : ℕ) (a b : ℕ → X × Fin ℓ) (σ : ℕ → ℝ),
      (∀ i < c, (a i).1 = (b i).1 ∧ a i ≠ b i ∧ (σ i = 0 ∨ c₀ ≤ σ i ∧ σ i ≤ 1 - c₀)) ∧
      (∀ x, ((Finset.range c).filter fun i => (a i).1 = x).card ≤ m) ∧
      prefixMatrix (fun i => Surface.colorCoin (a i) (b i) (σ i)) c =
        Surface.colorSymmetrizer X ℓ := by
  obtain ⟨c, u, v, p, c₀, h0, huv, hp, hunif⟩ := uniform_swaps_mild ℓ hℓ
  refine ⟨c, c₀, h0, fun X _ _ => ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n₁, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ X) := ⟨_, ⟨(Fintype.equivFin X).symm⟩⟩
  refine ⟨n₁ * c, fun i => (siteAt e x₀ (i / c), u (i % c)),
    fun i => (siteAt e x₀ (i / c), v (i % c)), fun i => p (i % c), fun i hi => ?_, fun x => ?_, ?_⟩
  · have hc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    exact ⟨rfl, fun h => huv _ (Nat.mod_lt i hc) (congrArg Prod.snd h), hp _ (Nat.mod_lt i hc)⟩
  · have hsub : ((Finset.range (n₁ * c)).filter fun i => siteAt e x₀ (i / c) = x) ⊆
        (Finset.range c).image fun r => (e.symm x).val * c + r := by
      intro i hi
      obtain ⟨hi, hx⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hi
      have hc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hi
      have h1 : i / c < n₁ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      rw [siteAt, dif_pos h1] at hx
      refine Finset.mem_image.mpr ⟨i % c, Finset.mem_range.mpr (Nat.mod_lt i hc), ?_⟩
      rw [← hx, Equiv.symm_apply_apply]
      exact Nat.div_add_mod' i c
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range c).le)
  · funext x y
    have h1 := swapExpect_matrix (fun i => (siteAt e x₀ (i / c), u (i % c)))
      (fun i => (siteAt e x₀ (i / c), v (i % c))) (fun i => p (i % c)) (n₁ * c) 1 x y
    have h2 := swapExpect_seam e x₀ u v p hunif fun π =>
      ((1 : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ) * SlotColor.matrix π) x y
    refine Eq.trans (by rw [Matrix.one_mul]) ((h1.symm.trans h2).trans ?_)
    rw [Surface.colorSymmetrizer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine congrArg₂ (fun r r' : ℝ => r⁻¹ * r') ?_ ?_
    · rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Nat.cast_pow,
        ← Fintype.card_congr e, Fintype.card_fin]
    · refine Finset.sum_congr (by congr!) fun κ _ => ?_
      rw [Matrix.one_mul]

end HeisenbergDyson.TorusSeam
