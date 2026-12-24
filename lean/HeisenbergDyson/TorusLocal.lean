-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFrame
public import HeisenbergDyson.RangeReturns

@[expose] public section

/-!
# The probability to leave a ball of the torus
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure HeisenbergDyson.Range

variable {k L : ℕ} [NeZero L] {C : FiniteRangeCoupling (k + 1)}

/-- A bound for the number of pairs of the list at one site of the torus. -/
def torusDegree (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B] : ℕ :=
  2 * Fintype.card B * (2 * C.support.card * Fintype.card B)

/-- Distance coordinates give a real-valued realization of the rescaled torus metric. -/
private def distanceCoords (C : FiniteRangeCoupling (k + 1))
    (x : TorusSite (k + 1) L) : TorusSite (k + 1) L → ℝ :=
  fun y => dist (pos x) (pos y) / ((C.range : ℝ) + 1)

private lemma dist_distanceCoords (x y : TorusSite (k + 1) L) :
    dist (distanceCoords C x) (distanceCoords C y) =
      dist (pos x) (pos y) / ((C.range : ℝ) + 1) := by
  have hc : 0 < (C.range : ℝ) + 1 := by positivity
  have hnonneg : 0 ≤ dist (pos x) (pos y) / ((C.range : ℝ) + 1) :=
    div_nonneg dist_nonneg hc.le
  apply le_antisymm
  · refine (dist_pi_le_iff hnonneg).2 ?_
    intro z
    change dist
      (dist (pos x) (pos z) / ((C.range : ℝ) + 1))
      (dist (pos y) (pos z) / ((C.range : ℝ) + 1)) ≤
        dist (pos x) (pos y) / ((C.range : ℝ) + 1)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc]
    have h1 := dist_triangle (pos x) (pos y) (pos z)
    have h2 := dist_triangle (pos y) (pos x) (pos z)
    rw [dist_comm (pos y) (pos x)] at h2
    apply (div_le_div_iff₀ hc hc).2
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith, by linarith⟩) hc.le
  · have hcoord :
        dist (distanceCoords C x y) (distanceCoords C y y) ≤
          dist (distanceCoords C x) (distanceCoords C y) :=
      (dist_pi_le_iff
        (dist_nonneg : 0 ≤ dist (distanceCoords C x) (distanceCoords C y))).1 le_rfl y
    simpa only [distanceCoords, dist_self, zero_div, Real.dist_eq, sub_zero,
      abs_of_nonneg hnonneg] using hcoord

private lemma distanceCoords_injective :
    Function.Injective (distanceCoords (L := L) C) := by
  intro x y h
  have hc : 0 < (C.range : ℝ) + 1 := by positivity
  have hd : dist (pos x) (pos y) / ((C.range : ℝ) + 1) = 0 := by
    rw [← dist_distanceCoords (C := C) x y, h, dist_self]
  have hd0 : dist (pos x) (pos y) = 0 := by
    apply le_antisymm ?_ dist_nonneg
    have hle := (div_le_iff₀ hc).mp (le_of_eq hd)
    simpa only [zero_mul] using hle
  obtain ⟨z, hz, hnorm⟩ := exists_move y x
  have hz0 : z = 0 := norm_eq_zero.mp (hnorm.trans hd0)
  rw [hz0, move_zero] at hz
  exact hz.symm

private lemma torus_norm_le_range {z : Fin (k + 1) → ℤ}
    (h : z ∈ C.support) : ‖z‖ ≤ C.range := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have h1 : (z i).natAbs ≤ Finset.univ.sup fun j => (z j).natAbs :=
    Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j => (z j).natAbs) ≤ C.range :=
    Finset.le_sup
      (f := fun z : Fin (k + 1) → ℤ => Finset.univ.sup fun j => (z j).natAbs) h
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

private lemma distanceCoords_bond {x y : TorusSite (k + 1) L}
    (h : ∃ z ∈ C.support, y = move x z) :
    dist (distanceCoords C y) (distanceCoords C x) ≤ 1 := by
  obtain ⟨z, hz, hxy⟩ := h
  have h1 := dist_move_le x z 0
  rw [move_zero, sub_zero] at h1
  have h2 : dist (pos y) (pos x) ≤ (C.range : ℝ) := by
    rw [hxy]
    exact h1.trans (torus_norm_le_range hz)
  rw [dist_distanceCoords, div_le_iff₀ (by positivity)]
  linarith

section Pairs

variable {B : Type} [Fintype B]
  {a₀ b₀ : ℕ → TSlots (k + 1) L B} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ}

private def torusPairsAt (C : FiniteRangeCoupling (k + 1))
    (a₀ b₀ : ℕ → TSlots (k + 1) L B) (q : ℕ)
    (x : TorusSite (k + 1) L → ℝ) : Finset (Fin q) :=
  Finset.univ.filter fun e =>
    distanceCoords C (a₀ e).1 = x ∨ distanceCoords C (b₀ e).1 = x

private lemma torusPairsAt_card (h : TorusPattern C a₀ b₀ w q w₀)
    (x : TorusSite (k + 1) L → ℝ) :
    (torusPairsAt C a₀ b₀ q x).card ≤ torusDegree C B := by
  let S : Finset (TSlots (k + 1) L B) :=
    Finset.univ.filter fun v => distanceCoords C v.1 = x
  have hS : S.card ≤ 2 * Fintype.card B := by
    have hS' : S.card ≤ Fintype.card (B ⊕ B) := by
      refine Finset.card_le_card_of_injOn (t := Finset.univ) (fun v => v.2)
        (fun _ _ => Finset.mem_univ _) ?_
      intro u hu v hv huv
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hv).2
      exact Prod.ext (distanceCoords_injective (h1.trans h2.symm)) huv
    simpa only [Fintype.card_sum, two_mul] using hS'
  let U : TSlots (k + 1) L B → Finset ℕ := fun v =>
    (Finset.range q).filter fun j => a₀ j = v ∨ b₀ j = v
  have h1 : (torusPairsAt C a₀ b₀ q x).card ≤ (S.biUnion U).card := by
    refine Finset.card_le_card_of_injOn (fun e : Fin q => e.val) ?_
      Fin.val_injective.injOn
    intro e he
    rcases (Finset.mem_filter.mp he).2 with h2 | h2
    · exact Finset.mem_biUnion.mpr
        ⟨a₀ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr
        ⟨b₀ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, Or.inr rfl⟩⟩
  calc
    _ ≤ (S.biUnion U).card := h1
    _ ≤ S.card * (2 * C.support.card * Fintype.card B) :=
      Finset.card_biUnion_le_card_mul _ _ _ fun v _ => h.degree v
    _ ≤ _ := Nat.mul_le_mul_right _ hS

private def torusOtherEnd (C : FiniteRangeCoupling (k + 1))
    (a₀ b₀ : ℕ → TSlots (k + 1) L B) (q : ℕ)
    (x : TorusSite (k + 1) L → ℝ) (e : Fin q) :
    TorusSite (k + 1) L → ℝ :=
  if distanceCoords C (a₀ e).1 = x then distanceCoords C (b₀ e).1
  else distanceCoords C (a₀ e).1

private lemma swap_distanceCoords_dist (h : TorusPattern C a₀ b₀ w q w₀)
    (e : Fin q) (v : TSlots (k + 1) L B) :
    dist (distanceCoords C (Equiv.swap (a₀ e) (b₀ e) v).1)
      (distanceCoords C v.1) ≤ 1 := by
  have h1 := distanceCoords_bond (h.bond e e.isLt)
  by_cases ha : v = a₀ e
  · subst ha
    rwa [Equiv.swap_apply_left]
  by_cases hb : v = b₀ e
  · subst hb
    rwa [Equiv.swap_apply_right, dist_comm]
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb, dist_self]
    exact zero_le_one

omit [Fintype B] in
private lemma swap_distanceCoords_move (e : Fin q) (v : TSlots (k + 1) L B)
    (hv : distanceCoords C (Equiv.swap (a₀ e) (b₀ e) v).1 ≠ distanceCoords C v.1) :
    e ∈ torusPairsAt C a₀ b₀ q (distanceCoords C v.1) ∧
      distanceCoords C (Equiv.swap (a₀ e) (b₀ e) v).1 =
        torusOtherEnd C a₀ b₀ q (distanceCoords C v.1) e := by
  by_cases ha : v = a₀ e
  · subst ha
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
    rw [Equiv.swap_apply_left, torusOtherEnd, ite_eq_left rfl]
  by_cases hb : v = b₀ e
  · subst hb
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
    rw [Equiv.swap_apply_right] at hv ⊢
    rw [torusOtherEnd, ite_eq_right hv]
  · exact absurd (by rw [Equiv.swap_apply_of_ne_of_ne ha hb]) hv

end Pairs

private lemma torus_far_of_not_near (ch : Charts C)
    {y x : TorusSite (k + 1) L} {R r : ℕ}
    (hR : ch.scale * (1 + (C.range + 1) * r) ≤ R)
    (hx : ¬ NearAt ch y R x) :
    (r : ℝ) < dist (distanceCoords C x) (distanceCoords C y) := by
  obtain ⟨z, hz, hnorm⟩ := exists_move y x
  obtain ⟨⟨γ, u⟩, hu⟩ := ch.bijective.2 z
  change ch.chart γ u = z at hu
  by_contra hr
  apply hx
  refine ⟨γ, u, ?_, ?_⟩
  · rw [hu]
    exact hz
  · rw [not_lt, dist_distanceCoords, div_le_iff₀ (by positivity)] at hr
    have h1 :=
      ch.cross γ (Function.surjInv ch.bijective.2 0).1 u (centre ch)
    rw [hu, chart_centre, sub_zero, hnorm] at h1
    have h2 :
        (ch.scale : ℝ) * (1 + ((C.range : ℝ) + 1) * (r : ℝ)) ≤ (R : ℝ) := by
      exact_mod_cast hR
    rw [dist_eq_norm]
    refine h1.trans
      (le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h2)
    nlinarith only [hr]

/-- **Localization.** The averaged mass that leaves the ball of radius `R` around the starting site is
bounded by the probability of `r` exchanges. -/
theorem torus_localization (ch : Charts C) {B : Type} [Fintype B]
    {a₀ b₀ : ℕ → TSlots (k + 1) L B} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ} [NeZero q]
    (hpat : TorusPattern C a₀ b₀ w q w₀)
    {T : Type} [Fintype T] {m Q : ℕ} [NeZero m] (s : Equiv.Perm T) (ι : Fin m ≃ T)
    (hι : ∀ j, s (ι j) = ι (finRotate m j)) (hQ : 0 < Q) (hqQ : q ≤ Q) (hdiv : Q ∣ m)
    (a b : T → TSlots (k + 1) L B)
    (hab : ∀ j : Fin m, j.val % Q < q → a (ι j) = a₀ (j.val % Q) ∧ b (ι j) = b₀ (j.val % Q))
    (hsite : ∀ j : Fin m, q ≤ j.val % Q → (a (ι j)).1 = (b (ι j)).1)
    (P : Set (T × TSlots (k + 1) L B)) (I : Set (TSlots (k + 1) L B)) (p : T → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hrate : ∀ j : Fin m, j.val % Q < q → 2 * p (ι j) ≤ δ)
    (t : Fin m) (n u R r : ℕ) (hn : n ≤ m) (hu : n ≤ u * Q)
    (hR : ch.scale * (1 + (C.range + 1) * r) ≤ R) (v : TSlots (k + 1) L B)
    (hv : ∀ base, v ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∩ I) :
    (∑ base, Exposure.layerMass s a b P p base *
      (∑ j, if NearAt ch v.1 R j.1 then 0 else
        prefixMatrix (fun l => exposedStep s a b base P I p (ι (run t l))) n j v)) ≤
      ((u + 1 + r).choose r : ℝ) * (2 * (torusDegree C B : ℝ) * δ) ^ r := by
  have hmain := indexed_cyclic_localization s ι hι hQ hqQ hdiv
    (fun v : TSlots (k + 1) L B => distanceCoords C v.1)
    (torusPairsAt C a₀ b₀ q) (torusOtherEnd C a₀ b₀ q)
    (torusDegree C B) (torusPairsAt_card hpat)
    (fun j => a₀ j) (fun j => b₀ j) a b hab
    (fun j hj => congrArg (distanceCoords C) (hsite j hj))
    (swap_distanceCoords_dist hpat)
    (fun e v => swap_distanceCoords_move e v)
    P I p hp δ hδ hrate t n u r hn hu v hv
  refine le_trans (Finset.sum_le_sum fun base _ => ?_) hmain
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
    (layerMass_nonneg s a b P p hp base)
  have h0 : 0 ≤
      prefixMatrix (fun l => exposedStep s a b base P I p (ι (run t l))) n j v :=
    (prefix_substochastic _ _ fun l _ =>
      exposedStep_substochastic s a b base P I p hp (ι (run t l))).nonneg j v
  by_cases hj : NearAt ch v.1 R j.1
  · rw [ite_eq_left hj]
    split_ifs
    exacts [h0, le_rfl]
  · rw [ite_eq_right hj,
      ite_eq_left (torus_far_of_not_near ch hR hj)]

end HeisenbergDyson.Torus
