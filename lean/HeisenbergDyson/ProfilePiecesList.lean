-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ProfileSpace
public import HeisenbergDyson.ProfileRound
public import HeisenbergDyson.ProfilePiecesLattice

@[expose] public section

/-!
# The generator of one round, on functions of the site and on one slot

A round contains every pair of slots over a bond once. On a function of the site its generator is
therefore the generator of the walk on the sites, as long as all neighbors lie in the volume. The
function `slotDiff` is the start slot minus the mean over its site; all its jumps leave the site, so
that it is an eigenfunction.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame HeisenbergDyson.Heat

namespace HeisenbergDyson.Pieces

variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
  {C : FiniteRangeCoupling d} {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ} {Q m₀ : ℕ}

lemma J_eq_zero (C : FiniteRangeCoupling d) {v : Fin d → ℤ} (hv : v ∉ C.support) : C.J v = 0 := by
  rw [C.hJ_support, not_lt] at hv
  exact le_antisymm hv (C.hJ_nonneg v)

lemma wSite_pos (C : FiniteRangeCoupling d) : 0 < C.wSite := by
  have hne : C.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : (fun _ : Fin d => (1 : ℤ)) ∈ AddSubgroup.closure (C.support : Set (Fin d → ℤ)) := by
      rw [C.hJ_gen]; trivial
    rw [h, Finset.coe_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at h1
    have h2 := congrFun h1 ⟨0, by have := C.hd; omega⟩
    simp at h2
  obtain ⟨v, hv⟩ := hne
  exact lt_of_lt_of_le ((C.hJ_support v).mp hv)
    (Finset.single_le_sum (fun u _ => C.hJ_nonneg u) hv)

/-- The layer `i` joins the slots `x` and `j`. -/
def Joins (a b : ℕ → Slots (B := B) Λ) (i : ℕ) (x j : Slots (B := B) Λ) : Prop :=
  a i = x ∧ b i = j ∨ a i = j ∧ b i = x

/-- One layer of the generator, as a sum over the other end. -/
lemma layer_term (hr : Round C a b w σ Q m₀) (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ)
    {i : ℕ} (hi : i < Q) : C.wSite * w i / 2 * (f (Equiv.swap (a i) (b i) x) - f x) =
      ∑ j : Slots (B := B) Λ, if Joins a b i x j then C.J (st j - st x) / 2 * (f j - f x) else 0 := by
  have hw : C.wSite * w i = C.J (st (b i) - st (a i)) := by
    rcases hr.kind i hi with ⟨-, h, -⟩ | ⟨h1, h2, -⟩
    · rw [h, mul_div_cancel₀ _ (wSite_pos C).ne']
    · rw [h2, mul_zero, show st (b i) = st (a i) by unfold st; rw [h1], sub_self, C.hJ_zero]
  rw [hw]
  by_cases hxa : x = a i
  · subst hxa
    rw [Equiv.swap_apply_left, Finset.sum_eq_single (b i),
      if_pos (show Joins a b i (a i) (b i) from Or.inl ⟨rfl, rfl⟩)]
    · intro j _ hj
      refine if_neg ?_
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact hj h.symm
      · exact hr.ne i h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hxb : x = b i
  · subst hxb
    rw [Equiv.swap_apply_right, Finset.sum_eq_single (a i),
      if_pos (show Joins a b i (b i) (a i) from Or.inr ⟨rfl, rfl⟩),
      ← C.hJ_symm (st (a i) - st (b i)), neg_sub]
    · intro j _ hj
      refine if_neg ?_
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hr.ne i h
      · exact hj h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, sub_self, mul_zero]
    refine (Finset.sum_eq_zero fun j _ => if_neg ?_).symm
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hxa h.symm
    · exact hxb h.symm

/-- The generator of a round is the generator of the walk on the slots. -/
theorem listGen_eq (hr : Round C a b w σ Q m₀) (f : Slots (B := B) Λ → ℝ) (x : Slots (B := B) Λ) :
    listGen C a b w Q f x = ∑ j : Slots (B := B) Λ, C.J (st j - st x) / 2 * (f j - f x) := by
  have h1 : listGen C a b w Q f x = ∑ i ∈ Finset.range Q, ∑ j : Slots (B := B) Λ,
      if Joins a b i x j then C.J (st j - st x) / 2 * (f j - f x) else 0 :=
    Finset.sum_congr rfl fun i hi => layer_term hr f x (Finset.mem_range.mp hi)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : st j - st x ∈ C.support
  · obtain ⟨i, ⟨hi, hij⟩, huniq⟩ := hr.once x j hj
    rw [Finset.sum_eq_single i, if_pos (show Joins a b i x j from hij)]
    · intro i' hi' hne
      exact if_neg fun h => hne (huniq i' ⟨Finset.mem_range.mp hi', h⟩)
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [J_eq_zero C hj]
    simp

/-- A sum over all slots of a function of the difference, for a function that lives on the bonds. -/
lemma slot_sum (hB : Fintype.card B = C.S_twice) (p : Fin d → ℤ) (g : (Fin d → ℤ) → ℝ)
    (h0 : ∀ v, v ∉ C.support → g v = 0) (hΛ : ∀ v ∈ C.support, p + v ∉ Λ → g v = 0) :
    ∑ j : Slots (B := B) Λ, g (st j - p) = C.S_twice * ∑ v ∈ C.support, g v := by
  have h1 : ∑ j : Slots (B := B) Λ, g (st j - p) = C.S_twice * ∑ v : Λ, g (v.val - p) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : ∀ e : B, g (st ((v, e) : Slots (B := B) Λ) - p) = g (v.val - p) := fun e => rfl
    simp only [h2, Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
  have h2 : ∑ v : Λ, g (v.val - p) = ∑ v ∈ Λ.image (fun v => v - p), g v := by
    rw [Finset.sum_image fun u _ v _ h => sub_left_injective h,
      ← Finset.sum_coe_sort Λ fun v => g (v - p)]
  have h3 : ∑ v ∈ Λ.image (fun v => v - p), g v = ∑ v ∈ Λ.image (fun v => v - p) ∪ C.support, g v := by
    refine Finset.sum_subset Finset.subset_union_left fun v hv hv' => ?_
    refine hΛ v ((Finset.mem_union.mp hv).resolve_left hv') fun h => hv' ?_
    exact Finset.mem_image.mpr ⟨p + v, h, add_sub_cancel_left p v⟩
  have h4 : ∑ v ∈ C.support, g v = ∑ v ∈ Λ.image (fun v => v - p) ∪ C.support, g v :=
    Finset.sum_subset Finset.subset_union_right fun v _ hv' => h0 v hv'
  rw [h1, h2, h3, h4]

/-- **Functions of the site.** -/
theorem listGen_site (hr : Round C a b w σ Q m₀) (hB : Fintype.card B = C.S_twice)
    {x₀ : Fin d → ℤ} {R : ℝ} (hΛ : ∀ v, ‖v - x₀‖ ≤ R + 3 * C.range → v ∈ Λ)
    {f : (Fin d → ℤ) → ℝ} (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) (x : Slots (B := B) Λ) :
    listGen C a b w Q (fun x => f (st x - x₀)) x = siteGen C f (st x - x₀) := by
  have hrA : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  rw [listGen_eq hr]
  have h1 := slot_sum (B := B) (Λ := Λ) hB (st x)
    (fun v => C.J v / 2 * (f (st x - x₀ + v) - f (st x - x₀)))
    (fun v hv => by simp [J_eq_zero C hv]) (fun v hv hv' => by
      have h2 : R + 3 * C.range < ‖st x + v - x₀‖ := not_le.mp fun h => hv' (hΛ _ h)
      have h3 : st x + v - x₀ = st x - x₀ + v := by abel
      rw [h3] at h2
      have h4 := (norm_add_le (st x - x₀) v).trans (add_le_add_right (norm_le_range C hv) _)
      have h5 : f (st x - x₀ + v) = 0 := by
        by_contra h; linarith [hf _ h]
      have h6 : f (st x - x₀) = 0 := by
        by_contra h; linarith [hf _ h]
      simp only [h5, h6, sub_self, mul_zero])
  have h7 : ∀ j : Slots (B := B) Λ, st x - x₀ + (st j - st x) = st j - x₀ := fun j => by abel
  simp only [h7] at h1
  rw [h1, siteGen, FiniteRangeCoupling.spin, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- The start slot, minus the mean over the slots of its site. -/
def slotDiff (C : FiniteRangeCoupling d) (i₀ x : Slots (B := B) Λ) : ℝ :=
  if st x = st i₀ then (if x.2 = i₀.2 then 1 else 0) - 1 / (C.S_twice : ℝ) else 0

lemma one_le_twice (C : FiniteRangeCoupling d) : (1 : ℝ) ≤ C.S_twice := by exact_mod_cast C.hS_pos

lemma slotDiff_abs (C : FiniteRangeCoupling d) (i₀ x : Slots (B := B) Λ) :
    |slotDiff C i₀ x| ≤ 1 := by
  have h1 := one_le_twice C
  have h2 : 1 / (C.S_twice : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h1
  have h3 : 0 ≤ 1 / (C.S_twice : ℝ) := by positivity
  unfold slotDiff
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma slotDiff_sum (hB : Fintype.card B = C.S_twice) (i₀ : Slots (B := B) Λ) (v : Λ) :
    ∑ e : B, slotDiff C i₀ (v, e) = 0 := by
  have h1 := one_le_twice C
  unfold slotDiff
  by_cases hv : v.val = st i₀
  · have h2 : ∀ e : B, st ((v, e) : Slots (B := B) Λ) = st i₀ := fun e => hv
    simp only [h2, if_true, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
    rw [mul_one_div_cancel (by linarith), sub_self]
  · have h2 : ∀ e : B, ¬ st ((v, e) : Slots (B := B) Λ) = st i₀ := fun e => hv
    simp only [h2, if_false, Finset.sum_const_zero]

/-- **The start slot decays at the rate of all jumps.** -/
theorem listGen_slotDiff (hr : Round C a b w σ Q m₀) (hB : Fintype.card B = C.S_twice)
    {i₀ : Slots (B := B) Λ} (hΛ : ∀ v, ‖v - st i₀‖ ≤ C.range → v ∈ Λ) (x : Slots (B := B) Λ) :
    listGen C a b w Q (slotDiff C i₀) x = -(C.spin * C.wSite) * slotDiff C i₀ x := by
  rw [listGen_eq hr]
  have h1 : ∑ j : Slots (B := B) Λ, C.J (st j - st x) / 2 * slotDiff C i₀ j = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h2 : ∀ e : B, C.J (st ((v, e) : Slots (B := B) Λ) - st x) / 2 * slotDiff C i₀ (v, e) =
        C.J (v.val - st x) / 2 * slotDiff C i₀ (v, e) := fun e => rfl
    simp only [h2]
    rw [← Finset.mul_sum, slotDiff_sum hB, mul_zero]
  have h3 : (∑ j : Slots (B := B) Λ, C.J (st j - st x) / 2) * slotDiff C i₀ x =
      C.spin * C.wSite * slotDiff C i₀ x := by
    by_cases hx : st x = st i₀
    · rw [slot_sum (B := B) (Λ := Λ) hB (st x) (fun v => C.J v / 2)
        (fun v hv => by simp [J_eq_zero C hv]) (fun v hv hv' => absurd (hΛ _ (by
          rw [hx, add_sub_cancel_left]; exact norm_le_range C hv)) hv'),
        ← Finset.sum_div, FiniteRangeCoupling.spin, FiniteRangeCoupling.wSite]
      ring
    · simp only [slotDiff, if_neg hx, mul_zero]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, h1, ← Finset.sum_mul, h3]
  ring

lemma listGen_add (C : FiniteRangeCoupling d) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
    (f g : Slots (B := B) Λ → ℝ) (q : ℝ) (x : Slots (B := B) Λ) :
    listGen C a b w Q (fun x => f x + q * g x) x =
      listGen C a b w Q f x + q * listGen C a b w Q g x := by
  unfold listGen
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma siteMean_site [Nonempty B] (f : (Fin d → ℤ) → ℝ) (x₀ : Fin d → ℤ) :
    siteMean (B := B) (Λ := Λ) (fun x => f (st x - x₀)) = fun x => f (st x - x₀) := by
  funext x
  have h1 : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : ∀ e : B, st ((x.1, e) : Slots (B := B) Λ) = st x := fun e => rfl
  simp only [siteMean, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ h1]

lemma siteMean_add (hB : Fintype.card B = C.S_twice) (i₀ : Slots (B := B) Λ)
    (f : Slots (B := B) Λ → ℝ) (q : ℝ) :
    siteMean (fun x => f x + q * slotDiff C i₀ x) = siteMean f := by
  funext x
  simp only [siteMean]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, slotDiff_sum hB, mul_zero, add_zero]

end HeisenbergDyson.Pieces
