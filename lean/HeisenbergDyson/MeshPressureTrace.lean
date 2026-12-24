-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LogIntegral
public import OAI.MathematicalPhysics.Heisenberg.MeshProduct
public import OAI.MathematicalPhysics.Heisenberg.SerialBlocks

@[expose] public section

/-!
# The pinned color sum as a trace over the colorings of the interior

The colorings that are `true` at all times outside the range of `ι : W → V` are followed layer by layer.
The pinned color sum is the trace of the product of the layers, each compressed to the colorings of `W`.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open OAI.Heisenberg OAI.Heisenberg.MeshPair

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance meshTraceDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.Compress

variable {V W : Type} [Fintype V] [Fintype W]

/-- The coloring of `V` that continues `s` by `true`. -/
def ext (ι : W → V) (s : W → Bool) : V → Bool := Function.extend ι s fun _ => true

omit [Fintype V] [Fintype W] in
lemma ext_apply {ι : W → V} (hι : Function.Injective ι) (s : W → Bool) (w : W) :
    ext ι s (ι w) = s w := hι.extend_apply _ _ _

omit [Fintype V] [Fintype W] in
lemma ext_outside {ι : W → V} (s : W → Bool) {v : V} (hv : v ∉ Set.range ι) : ext ι s v = true :=
  Function.extend_apply' _ _ _ hv

omit [Fintype V] [Fintype W] in
lemma ext_injective {ι : W → V} (hι : Function.Injective ι) : Function.Injective (ext ι) := by
  intro s s' h
  funext w
  rw [← ext_apply hι s, ← ext_apply hι s', h]

omit [Fintype V] [Fintype W] in
lemma ext_restrict {ι : W → V} (hι : Function.Injective ι) {σ : V → Bool}
    (hσ : ∀ v ∉ Set.range ι, σ v = true) : ext ι (fun w => σ (ι w)) = σ := by
  funext v
  by_cases hv : v ∈ Set.range ι
  · obtain ⟨w, rfl⟩ := hv
    exact ext_apply hι _ w
  · rw [ext_outside _ hv, hσ v hv]

omit [Fintype V] [Fintype W] in
lemma mem_range_ext {ι : W → V} (hι : Function.Injective ι) (σ : V → Bool) :
    σ ∈ Set.range (ext ι) ↔ ∀ v ∉ Set.range ι, σ v = true := by
  constructor
  · rintro ⟨s, rfl⟩ v hv
    exact ext_outside s hv
  · exact fun h => ⟨_, ext_restrict hι h⟩

/-- A matrix over the colorings of `V`, compressed to the colorings of `W`. -/
def compress (ι : W → V) (K : Matrix (V → Bool) (V → Bool) ℝ) : Matrix (W → Bool) (W → Bool) ℝ :=
  K.submatrix (ext ι) (ext ι)

/-- The coloring after `n` layers. -/
def walk (ρ : ℕ → Equiv.Perm V) (x : V → Bool) : ℕ → V → Bool
  | 0 => x
  | n + 1 => SlotColor.permute (ρ n) (walk ρ x n)

lemma prefix_compress {ι : W → V} (hι : Function.Injective ι) (ρ : ℕ → Equiv.Perm V) (n : ℕ)
    (s' s : W → Bool) :
    prefixMatrix (fun j => compress ι (SlotColor.matrix (ρ j))) n s' s =
      if walk ρ (ext ι s) n = ext ι s' ∧ ∀ j < n, walk ρ (ext ι s) j ∈ Set.range (ext ι)
        then 1 else 0 := by
  induction n generalizing s' with
  | zero =>
    simp only [prefixMatrix, walk, Matrix.one_apply, (ext_injective hι).eq_iff, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
    exact if_congr eq_comm rfl rfl
  | succ n ih =>
    rw [prefixMatrix, Matrix.mul_apply]
    simp only [ih]
    simp only [compress, Matrix.submatrix_apply, SlotColor.matrix, walk]
    by_cases h : ∀ j < n + 1, walk ρ (ext ι s) j ∈ Set.range (ext ι)
    · obtain ⟨u, hu⟩ := h n (Nat.lt_succ_self n)
      have h' : ∀ j < n, walk ρ (ext ι s) j ∈ Set.range (ext ι) :=
        fun j hj => h j (Nat.lt_succ_of_lt hj)
      rw [Finset.sum_eq_single u]
      · rw [if_pos (⟨hu.symm, h'⟩ : walk ρ (ext ι s) n = ext ι u ∧ _), mul_one, hu]
        exact if_congr (and_iff_left h).symm rfl rfl
      · intro y _ hy
        have hne : ¬ (walk ρ (ext ι s) n = ext ι y ∧
            ∀ j < n, walk ρ (ext ι s) j ∈ Set.range (ext ι)) :=
          fun hh => hy ((ext_injective hι) (hu.trans hh.1)).symm
        rw [if_neg hne, mul_zero]
      · exact fun hh => (hh (Finset.mem_univ _)).elim
    · refine Eq.trans (Finset.sum_eq_zero fun y _ => ?_) (if_neg fun hh => h hh.2).symm
      have hne : ¬ (walk ρ (ext ι s) n = ext ι y ∧
          ∀ j < n, walk ρ (ext ι s) j ∈ Set.range (ext ι)) := by
        rintro ⟨h1, h2⟩
        refine h fun j hj => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h2 j hj
        · exact ⟨y, h1.symm⟩
      rw [if_neg hne, mul_zero]

variable {N : ℕ}

omit [Fintype V] in
/-- A coloring that is constant along the strands follows the walk. -/
lemma walk_of_closed (τ : Fin (N + 1) → Equiv.Perm V) (σ : Fin (N + 1) × V → Bool)
    (hσ : ∀ x, σ (LayeredExchange.wiring (finRotate (N + 1)) τ x) = σ x) (j : ℕ) :
    walk (fun j => τ (j : Fin (N + 1))) (fun v => σ (0, v)) j = fun v => σ ((j : Fin (N + 1)), v) := by
  induction j with
  | zero => simp only [walk, Nat.cast_zero]
  | succ j ih =>
    rw [walk, ih]
    funext v
    have h := hσ ((j : Fin (N + 1)), (τ (j : Fin (N + 1))).symm v)
    rw [LayeredExchange.wiring_apply, Equiv.apply_symm_apply, finRotate_apply] at h
    rw [SlotColor.permute_apply, ← h, Nat.cast_succ]

omit [Fintype V] in
/-- A closed walk is constant along the strands. -/
lemma closed_of_walk (τ : Fin (N + 1) → Equiv.Perm V) (x : V → Bool)
    (hx : walk (fun j => τ (j : Fin (N + 1))) x (N + 1) = x) (y : Fin (N + 1) × V) :
    walk (fun j => τ (j : Fin (N + 1))) x (LayeredExchange.wiring (finRotate (N + 1)) τ y).1.val
        (LayeredExchange.wiring (finRotate (N + 1)) τ y).2 =
      walk (fun j => τ (j : Fin (N + 1))) x y.1.val y.2 := by
  obtain ⟨t, v⟩ := y
  rw [LayeredExchange.wiring_apply, finRotate_apply]
  have h1 : walk (fun j => τ (j : Fin (N + 1))) x (t + 1).val =
      walk (fun j => τ (j : Fin (N + 1))) x (t.val + 1) := by
    rw [Fin.val_add_one]
    split_ifs with h
    · rw [h, Fin.val_last, hx, walk]
    · rfl
  dsimp only
  rw [h1, walk, SlotColor.permute_apply, Fin.cast_val_eq_self, Equiv.symm_apply_apply]

omit [Fintype V] in
lemma walk_mem_range {ι : W → V} (hι : Function.Injective ι) (τ : Fin (N + 1) → Equiv.Perm V)
    (σ : Fin (N + 1) × V → Bool)
    (hσ : ∀ x, σ (LayeredExchange.wiring (finRotate (N + 1)) τ x) = σ x)
    (hpin : ∀ x ∈ {x : Fin (N + 1) × V | x.2 ∉ Set.range ι}, σ x = true) (j : ℕ) :
    walk (fun j => τ (j : Fin (N + 1))) (ext ι fun w => σ (0, ι w)) j ∈ Set.range (ext ι) ∧
      walk (fun j => τ (j : Fin (N + 1))) (ext ι fun w => σ (0, ι w)) j =
        fun v => σ ((j : Fin (N + 1)), v) := by
  have h0 : ext ι (fun w => σ (0, ι w)) = fun v => σ (0, v) :=
    ext_restrict (σ := fun v => σ (0, v)) hι fun v hv => hpin (0, v) hv
  rw [h0, walk_of_closed τ σ hσ j]
  exact ⟨(mem_range_ext hι _).mpr fun v hv => hpin (_, v) hv, rfl⟩

lemma card_false_ext {ι : W → V} (hι : Function.Injective ι) (s : W → Bool) :
    (Finset.univ.filter fun v => ext ι s v = false).card =
      (Finset.univ.filter fun w => s w = false).card := by
  symm
  refine Finset.card_nbij ι ?_ hι.injOn ?_
  · intro w hw
    simpa only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      ext_apply hι] using hw
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
    by_cases h : v ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := h
      refine ⟨w, ?_, rfl⟩
      simpa only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        ext_apply hι] using hv
    · rw [ext_outside s h] at hv
      exact absurd hv (by decide)

/-- The color sum of one picture, with the pins outside the range of `ι`. -/
theorem colorSum_compress {ι : W → V} (hι : Function.Injective ι) (τ : Fin (N + 1) → Equiv.Perm V)
    (z : ℝ) :
    Field.colorSum (LayeredExchange.wiring (finRotate (N + 1)) τ) 0 {x | x.2 ∉ Set.range ι} z
        (fun _ => True) =
      ∑ s : W → Bool, prefixMatrix (fun j => compress ι (SlotColor.matrix (τ (j : Fin (N + 1)))))
        (N + 1) s s * z ^ (Finset.univ.filter fun w => s w = false).card := by
  unfold Field.colorSum
  simp only [prefix_compress hι (fun j => τ (j : Fin (N + 1))), ite_mul, one_mul, zero_mul, and_true]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun σ _ => fun w => σ (0, ι w))
    (fun s _ => fun x => walk (fun j => τ (j : Fin (N + 1))) (ext ι s) x.1.val x.2) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨by simp only [Finset.mem_univ], ?_, fun j _ => (walk_mem_range hι τ σ h1 h2 j).1⟩
    rw [(walk_mem_range hι τ σ h1 h2 (N + 1)).2]
    rw [ext_restrict (σ := fun v => σ (0, v)) hι fun v hv => h2 (0, v) hv]
    funext v
    rw [show ((N + 1 : ℕ) : Fin (N + 1)) = 0 from Fin.natCast_self _]
  · intro s hs
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨by simp only [Finset.mem_univ], closed_of_walk τ _ h1, ?_⟩
    intro x hx
    exact (mem_range_ext hι _).mp (h2 x.1.val x.1.isLt) x.2 hx
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    funext x
    rw [(walk_mem_range hι τ σ h1 h2 x.1.val).2, Fin.cast_val_eq_self]
  · intro s _
    funext w
    exact ext_apply hι s w
  · intro σ hσ
    obtain ⟨-, h2⟩ := (Finset.mem_filter.mp hσ).2
    rw [← card_false_ext hι, ext_restrict (σ := fun v => σ (0, v)) hι fun v hv => h2 (0, v) hv]

/-- **The pinned color sum is a trace over the colorings of the interior.** -/
theorem pinnedSum_compress {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) (z : ℝ) :
    Field.pinnedSum a b p (Set.range ι) 0 z =
      ∑ s : W → Bool, Serial.product (N + 1)
        (fun j => compress ι (Surface.colorCoin (a j) (b j) (p j))) s s *
          z ^ (Finset.univ.filter fun w => s w = false).card := by
  have hcoin (j : Fin (N + 1)) : compress ι (Surface.colorCoin (a j) (b j) (p j)) =
      ∑ c : Bool, (if c then p j else 1 - p j) •
        compress ι (SlotColor.matrix (if c then Equiv.swap (a j) (b j) else 1)) := by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, SlotColor.matrix_one, Surface.colorCoin]
    rw [add_comm]
    rfl
  simp only [hcoin]
  rw [← Serial.mean_product (B := Bool) (N + 1) (fun j c => if c then p j else 1 - p j)
    (fun j c => compress ι (SlotColor.matrix (if c then Equiv.swap (a j) (b j) else 1)))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold Field.pinnedSum
  refine Finset.sum_congr (by congr!) fun c _ => ?_
  have h := colorSum_compress hι (fun t => if c t then Equiv.swap (a t) (b t) else 1) z
  have h2 : Field.picture a b c = LayeredExchange.wiring (finRotate (N + 1))
      (fun t => if c t then Equiv.swap (a t) (b t) else 1) := by
    unfold Field.picture Exposure.layerHistory
    congr!
  rw [h2, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Serial.prefix_product]
  simp only [Fin.cast_val_eq_self, mul_assoc]
  unfold Bernoulli.weight
  congr!

end HeisenbergDyson.Compress
