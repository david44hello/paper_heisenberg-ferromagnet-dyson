-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OAI.MathematicalPhysics.Heisenberg.QuietSweeps

@[expose] public section

/-!
# The sources of one layer

A profile `φ` on all slots is carried by the free layer `φ ↦ φ + p (φ ∘ swap - φ)`. The true layer of
an exposed picture acts on the holes only. The two differ at one slot, and only if the layer joins a
hole and an exposed strand. The difference is exactly the change of the free profile along the
exposed strand, so the total source of a strand telescopes.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Cycle OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair

namespace HeisenbergDyson.Source

variable {T V : Type} [Fintype T] [Fintype V]

/-- The free layer: with the probability `p` the slots `u` and `v` are exchanged. -/
def freeLayer (p : ℝ) (u v : V) (φ : V → ℝ) (x : V) : ℝ :=
  φ x + p * (φ (Equiv.swap u v x) - φ x)

/-- The coin as a number. -/
def coin (c : Bool) : ℝ := if c then 1 else 0

lemma killed_apply (D E : Set V) (σ : Equiv.Perm V) (f : V → ℝ) (x : V) :
    ∑ j, killedBetween D E σ x j * f j = if x ∈ E ∧ σ.symm x ∈ D then f (σ.symm x) else 0 := by
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp only [killedBetween, Equiv.apply_symm_apply, and_true, ite_mul, one_mul, zero_mul]
    simp only [and_comm]
  · intro j _ hj
    rw [killedBetween, if_neg, zero_mul]
    rintro ⟨_, _, h⟩
    exact hj (by rw [h, Equiv.symm_apply_apply])
  · simp

omit [Fintype V] in
lemma layer_symm (c : Bool) (u v : V) :
    (if c then Equiv.swap u v else 1 : Equiv.Perm V).symm = if c then Equiv.swap u v else 1 := by
  cases c
  · rfl
  · simp

variable (s : Equiv.Perm T) (a b : T → V) (base : T → Bool) (P : Set (T × V))

/-- The holes at the time `t`. -/
abbrev holes (t : T) : Set V := holeCut s (fun i => Equiv.swap (a i) (b i)) base P t

/-- The layer at the time `t` joins a hole and an exposed strand. -/
def Mixed (t : T) : Prop := ¬ (a t ∈ holes s a b base P t ↔ b t ∈ holes s a b base P t)

/-- The source of the layer at the slot `x`. -/
def source (p : T → ℝ) (I : Set V) (t : T) (φ : V → ℝ) (x : V) : ℝ :=
  if x ∈ holes s a b base P (s t) ∩ I ∧ Mixed s a b base P t then
    (p t - coin (base t)) * (φ x - φ (Equiv.swap (a t) (b t) x)) else 0

lemma mem_next (t : T) (x : V) :
    x ∈ holes s a b base P (s t) ↔
      (if base t then Equiv.swap (a t) (b t) else 1) x ∈ holes s a b base P t := by
  have h := holeCut_transport s (fun i => Equiv.swap (a i) (b i)) base P t
    ((if base t then Equiv.swap (a t) (b t) else 1) x)
  cases hc : base t
  · simpa [hc] using h
  · simpa [hc] using h

/-- **The source of one layer.** -/
theorem exposed_layer (p : T → ℝ) (I : Set V) (t : T) (hab : a t ≠ b t) (φ : V → ℝ)
    (hφ : ∀ x, x ∉ I → φ x = 0) (x : V) :
    ∑ j, exposedStep s a b base P I p t x j *
        (if j ∈ holes s a b base P t ∩ I then φ j else 0) =
      (if x ∈ holes s a b base P (s t) ∩ I then freeLayer (p t) (a t) (b t) φ x else 0) +
        source s a b base P p I t φ x := by
  set H := holes s a b base P t with hH
  set H' := holes s a b base P (s t) with hH'
  have hnext := mem_next s a b base P t
  rw [← hH, ← hH'] at hnext
  have hval (y : V) (hy : y ∈ H) : (if y ∈ H ∩ I then φ y else 0) = φ y := by
    split_ifs with h
    · rfl
    · exact (hφ y fun hI => h ⟨hy, hI⟩).symm
  have hkill (σ : Equiv.Perm V) (hσ : ∀ y ∈ H', σ.symm y ∈ H) :
      ∑ j, killedBetween (H ∩ I) (H' ∩ I) σ x j * (if j ∈ H ∩ I then φ j else 0) =
        if x ∈ H' ∩ I then φ (σ.symm x) else 0 := by
    rw [killed_apply]
    by_cases hx : x ∈ H' ∩ I
    · have h1 := hσ x hx.1
      rw [if_pos hx]
      by_cases h2 : σ.symm x ∈ H ∩ I
      · rw [if_pos ⟨hx, h2⟩, if_pos h2]
      · rw [if_neg fun h => h2 h.2]
        exact (hφ _ fun hI => h2 ⟨h1, hI⟩).symm
    · rw [if_neg fun h => hx h.1, if_neg hx]
  have hrev : layerRevealed (fun i => Equiv.swap (a i) (b i))
      (MissingSet (layerHistory s (fun i => Equiv.swap (a i) (b i)) base) P) t ↔
        (a t ∉ H ∨ b t ∉ H) := by
    rw [layerRevealed_swap a b _ t hab, hH]
    simp only [holes, holeCut, Set.mem_ofPred_eq, not_not]
  have hswap (y : V) (h1 : a t ∈ H) (h2 : b t ∈ H) (hy : y ∈ H) :
      Equiv.swap (a t) (b t) y ∈ H := by
    rcases Equiv.swap_apply_eq_iff.mp (rfl : Equiv.swap (a t) (b t) y = _) with _
    by_cases hya : y = a t
    · rw [hya, Equiv.swap_apply_left]; exact h2
    · by_cases hyb : y = b t
      · rw [hyb, Equiv.swap_apply_right]; exact h1
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hy
  unfold exposedStep
  change ∑ j, residualBetween (H ∩ I) (H' ∩ I) _ (base t) (a t) (b t) (p t) x j * _ = _
  unfold source
  rw [← hH', residualBetween]
  by_cases hr : a t ∉ H ∨ b t ∉ H
  · rw [if_pos (hrev.mpr hr)]
    have hσ : ∀ y ∈ H', (if base t then Equiv.swap (a t) (b t) else 1 : Equiv.Perm V).symm y ∈ H := by
      intro y hy
      rw [layer_symm]
      exact (hnext y).mp hy
    rw [hkill _ hσ, layer_symm]
    by_cases hx : x ∈ H' ∩ I
    · rw [if_pos hx, if_pos hx]
      by_cases hxab : Equiv.swap (a t) (b t) x = x
      · -- the layer does not touch the slot
        have h0 : (if base t then Equiv.swap (a t) (b t) else 1 : Equiv.Perm V) x = x := by
          cases base t
          · rfl
          · exact hxab
        rw [h0, freeLayer, hxab]
        simp
      · -- the slot is one of the two, so exactly one of them is a hole
        have hmem := (hnext x).mp hx.1
        have hmixed : Mixed s a b base P t := by
          unfold Mixed
          rw [← hH]
          intro hiff
          have hnone : a t ∉ H ∧ b t ∉ H := by
            rcases hr with h | h
            · exact ⟨h, fun hb => h (hiff.mpr hb)⟩
            · exact ⟨fun ha => h (hiff.mp ha), h⟩
          have hx2 : x = a t ∨ x = b t := by
            by_contra! hne
            exact hxab (Equiv.swap_apply_of_ne_of_ne hne.1 hne.2)
          cases hc : base t
          · rw [hc] at hmem
            rcases hx2 with rfl | rfl
            · exact hnone.1 (by simpa using hmem)
            · exact hnone.2 (by simpa using hmem)
          · rw [hc] at hmem
            rcases hx2 with rfl | rfl
            · exact hnone.2 (by simpa using hmem)
            · exact hnone.1 (by simpa using hmem)
        have hsrc : (if x ∈ H' ∩ I ∧ Mixed s a b base P t then
            (p t - coin (base t)) * (φ x - φ (Equiv.swap (a t) (b t) x)) else 0) =
              (p t - coin (base t)) * (φ x - φ (Equiv.swap (a t) (b t) x)) := if_pos ⟨hx, hmixed⟩
        rw [hsrc, freeLayer]
        cases hc : base t
        · simp only [coin, Bool.false_eq_true, if_false, Equiv.Perm.one_apply]
          ring
        · simp only [coin, if_true]
          ring
    · rw [if_neg hx, if_neg hx, if_neg fun h => hx h.1, add_zero]
  · -- two holes
    rw [if_neg (fun h => hr (hrev.mp h))]
    push Not at hr
    have hsame : ∀ y, y ∈ H' ↔ y ∈ H := by
      intro y
      rw [hnext]
      cases base t
      · rfl
      · constructor
        · intro h
          have := hswap _ hr.1 hr.2 h
          simpa using this
        · exact hswap y hr.1 hr.2
    have hnot : ¬ Mixed s a b base P t := by
      unfold Mixed
      rw [← hH]
      exact not_not.mpr ⟨fun _ => hr.2, fun _ => hr.1⟩
    have h1 := hkill 1 (fun y hy => (hsame y).mp hy)
    have h2 := hkill (Equiv.swap (a t) (b t)) (fun y hy => by
      rw [Equiv.symm_swap]
      exact hswap y hr.1 hr.2 ((hsame y).mp hy))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    have hsrc : (if x ∈ H' ∩ I ∧ Mixed s a b base P t then
        (p t - coin (base t)) * (φ x - φ (Equiv.swap (a t) (b t) x)) else 0) = 0 :=
      if_neg fun h => hnot h.2
    rw [hsrc, add_zero, Equiv.symm_swap]
    split_ifs
    · rw [freeLayer]
      change (1 - p t) * φ x + _ = _
      ring
    · ring

/-- **The strand identity.** In a layer that joins a hole and an exposed strand, the change of the
free profile along the exposed strand, from the slot `o` to its next slot, is the source at the
hole. -/
theorem strand_change (p : T → ℝ) (t : T) (φ : V → ℝ) (o : V) :
    let o' := (if base t then Equiv.swap (a t) (b t) else 1 : Equiv.Perm V) o
    freeLayer (p t) (a t) (b t) φ o' - φ o =
      (p t - coin (base t)) * (φ (Equiv.swap (a t) (b t) o') - φ o') := by
  cases hc : base t
  · simp only [freeLayer, coin, Bool.false_eq_true, if_false, Equiv.Perm.one_apply]
    ring
  · simp only [freeLayer, coin, if_true, Equiv.swap_apply_self]
    ring

end HeisenbergDyson.Source
