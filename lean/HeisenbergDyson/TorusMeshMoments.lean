-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusMeshTrace

@[expose] public section

/-!
# Two second moments on a mesh with stationary partners

The trace with the square of a sum of color changes is a sum of Green functions. The trace with the
square of a sum of colors is at least the mean square of half the sum over the holes at the time `0`.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open OAI.Heisenberg OAI.Heisenberg.MeshPair OAI.Heisenberg.Exposure

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance torusMomentsDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.TorusTrace

/-! ### Colorings of one picture -/

section Picture
variable {U W : Type} [Fintype U] [Fintype W]

lemma sum_pinned (π : Equiv.Perm U) (E : Set U) (F : (U → Bool) → ℝ) :
    ∑ σ : U → Bool, (if (∀ x, σ (π x) = σ x) ∧ ∀ x ∈ E, σ x = true then F σ else 0) =
      ∑ σ : Surface.PinnedColor π E, F σ.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun σ => by simp) F

lemma count_pinned (π : Equiv.Perm U) (E : Set U) :
    ∑ σ : U → Bool, (if (∀ x, σ (π x) = σ x) ∧ ∀ x ∈ E, σ x = true then (1 : ℝ) else 0) =
      2 ^ Cycle.missingCount π E := by
  rw [sum_pinned π E fun _ => 1, Finset.sum_const, Finset.card_univ, Surface.card_pinnedColor,
    nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- Strands with a pin are `true`, the others are fair signs: the mean square of a sum of signs is
at least the square of its mean. -/
lemma square_pinned (π : Equiv.Perm U) (E : Set U) (κ : W → U) (g : W → ℝ) :
    2 ^ Cycle.missingCount π E *
        ((∑ w, if Return.HasHit π E (κ w) then g w else 0) / 2) ^ 2 ≤
      ∑ σ : U → Bool, (if (∀ x, σ (π x) = σ x) ∧ ∀ x ∈ E, σ x = true then
        (∑ w, g w * if σ (κ w) then (1 : ℝ) / 2 else -1 / 2) ^ 2 else 0) := by
  rw [sum_pinned π E fun σ => (∑ w, g w * if σ (κ w) then (1 : ℝ) / 2 else -1 / 2) ^ 2]
  set n : ℝ := 2 ^ Cycle.missingCount π E with hn
  set H : ℝ := ∑ w, if Return.HasHit π E (κ w) then g w else 0 with hH
  have hpos : 0 < n := by positivity
  have h1 : ∑ σ : Surface.PinnedColor π E, ∑ w, g w * (if σ.val (κ w) then (1 : ℝ) / 2 else -1 / 2) =
      n * (H / 2) := by
    rw [Finset.sum_comm, hH, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    refine (congrArg (g w * ·) (Surface.sum_pinned_spin π E (κ w))).trans ?_
    split_ifs
    · rw [hn]
      ring
    · ring
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Surface.PinnedColor π E)))
    (f := fun σ => ∑ w, g w * (if σ.val (κ w) then (1 : ℝ) / 2 else -1 / 2))
  rw [h1, Finset.card_univ, Surface.card_pinnedColor] at h2
  push_cast at h2
  rw [← hn] at h2
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h2) hpos
  ring

end Picture

variable {V W : Type} [Fintype V] [Fintype W] {N : ℕ}

/-- The trace of the mesh is the partition sum of the pictures. -/
theorem trace_mesh {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) :
    (meshMatrix ι a b p).trace =
      layerPartition (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p := by
  have h := mean_closed hι a b p fun _ => 1
  rw [Matrix.diagonal_one, Matrix.mul_one] at h
  rw [← h, layerPartition]
  refine Finset.sum_congr (by congr!) fun c _ => congrArg _ ?_
  rw [count_pinned]
  rfl

lemma hole_iff (a b : Fin (N + 1) → V) (I : Set V) (c : Fin (N + 1) → Bool) (v : V) :
    v ∈ holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) c (Field.outer I) 0 ↔
      Return.HasHit (Field.picture a b c) (Field.outer I) (0, v) := by
  have h := Surface.missing_iff_nohit (Field.picture a b c) (Field.outer I) (0, v)
  have h2 : v ∈ holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) c (Field.outer I) 0 ↔
      ¬ ∀ j ∈ Field.outer (N := N) I, Cycle.classOf (Field.picture a b c) (0, v) ≠
        Cycle.classOf (Field.picture a b c) j := Iff.rfl
  rw [h2, h, not_not]

/-- **The holes.** -/
theorem holes_le {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (g : W → ℝ)
    {M : Matrix (W → Bool) (W → Bool) ℝ}
    (hM : M = Matrix.diagonal fun s => ∑ w, g w * if s w then (1 : ℝ) / 2 else -1 / 2) :
    ∑ base, layerMass (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p base *
        ((∑ w, if ι w ∈ holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base
          (Field.outer (Set.range ι)) 0 then g w else 0) / 2) ^ 2 ≤
      (meshMatrix ι a b p * (M * M)).trace / (meshMatrix ι a b p).trace := by
  have hZ : 0 < layerPartition (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p :=
    lt_of_lt_of_le one_pos (layerPartition_one_le _ _ _ _ _ hp)
  have h := mean_closed hι a b p fun s => (∑ w, g w * if s w then (1 : ℝ) / 2 else -1 / 2) ^ 2
  have hMM : M * M =
      Matrix.diagonal fun s => (∑ w, g w * if s w then (1 : ℝ) / 2 else -1 / 2) ^ 2 := by
    rw [hM, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    rw [sq]
  rw [trace_mesh hι, hMM, ← h, Finset.sum_div]
  refine le_of_eq_of_le (Finset.sum_congr (by congr!) fun c _ => rfl)
    (Finset.sum_le_sum (s := Finset.univ) fun c _ => ?_)
  simp only [hole_iff]
  rw [layerMass, div_mul_eq_mul_div, mul_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) hZ.le
  · exact square_pinned (Field.picture a b c) (Field.outer (Set.range ι)) (fun w => (0, ι w)) g
  · exact Bernoulli.weight_nonneg p hp c

/-- **The transverse square.** -/
theorem transverse_eq {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hsw : Torus.Switches (Set.range ι) N a b p θ) (f : W → ℝ)
    {M : Matrix (W → Bool) (W → Bool) ℝ} (hM : M = ∑ w, (f w / 2) • flipMatrix w) :
    (meshMatrix ι a b p * (M * M)).trace / (meshMatrix ι a b p).trace =
      (∑ w, f w ^ 2) / 4 + (∑ w, ∑ w', if w = w' then 0 else f w * f w' *
        ∑ base, layerMass (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p base *
          Field.green a b p (Set.range ι) 0 base (ι w) (ι w')) / 2 := by
  have hZ : 0 < layerPartition (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p :=
    lt_of_lt_of_le one_pos (layerPartition_one_le _ _ _ _ _ hp)
  set Z := layerPartition (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p with hZdef
  set G : W → W → ℝ := fun w w' =>
    ∑ base, layerMass (finRotate (N + 1)) a b (Field.outer (Set.range ι)) p base *
      Field.green a b p (Set.range ι) 0 base (ι w) (ι w') with hG
  have hpair (w w' : W) : (meshMatrix ι a b p * (flipMatrix w * flipMatrix w')).trace =
      Z * if w = w' then 1 else G w w' + G w' w := by
    by_cases h : w = w'
    · rw [if_pos h, h, flipMatrix_sq, Matrix.mul_one, trace_mesh hι, mul_one]
    · rw [if_neg h, ← mean_flip hι a b p h]
      have h1 := Field.flip_green_switches a b p hp (Set.range ι) hθ hθ1 hsw 0
        (Set.mem_range_self w) (Set.mem_range_self w') fun h' => h (hι h')
      refine Eq.trans ?_ (h1.trans ?_)
      · congr!
      · rw [hG, ← Finset.sum_add_distrib]
        simp only [mul_add]
        congr!
  have hsq : (meshMatrix ι a b p * (M * M)).trace =
      ∑ w, ∑ w', (f w / 2) * (f w' / 2) * (Z * if w = w' then 1 else G w w' + G w' w) := by
    rw [hM, Finset.sum_mul_sum, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, hpair, smul_eq_mul]
  have hswap : ∑ w, ∑ w', (if w = w' then 0 else f w * f w' * G w' w) =
      ∑ w, ∑ w', if w = w' then 0 else f w * f w' * G w w' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    refine if_congr eq_comm rfl ?_
    ring
  have hterm (w w' : W) : (f w / 2) * (f w' / 2) * (Z * if w = w' then 1 else G w w' + G w' w) =
      Z * ((if w = w' then f w * f w' else 0) / 4 + ((if w = w' then 0 else f w * f w' * G w w') +
        if w = w' then 0 else f w * f w' * G w' w) / 4) := by
    split_ifs <;> ring
  rw [hsq, trace_mesh hι]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [mul_div_cancel_left₀ _ hZ.ne', hswap]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← sq]
  ring

end HeisenbergDyson.TorusTrace
