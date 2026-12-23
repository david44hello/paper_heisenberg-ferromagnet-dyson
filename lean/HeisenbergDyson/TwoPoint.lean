-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TwoPointPaths
import HeisenbergDyson.TwoPointMinors

/-!
# The transverse two-point function on the time mesh

Two colour flips at the slots `i` and `j` of one time force both slots on one strand, and one of the
two arcs between them misses the pins. The sum over all pictures is the mean of the Green function of
the period matrix of the hole walk, for the law of the pictures that is tilted by the strands without
pins.
-/

noncomputable section
open scoped Classical BigOperators
open OAI OAI.Heisenberg OAI.Heisenberg.Serial OAI.Heisenberg.Schedule OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Field

variable {V : Type} [Fintype V] {N : ℕ}

/-- The pins at all times outside `I`. -/
def outer (I : Set V) : Set (Fin (N + 1) × V) := {x | x.2 ∉ I}

/-- The number of colorings that are constant along the strands of `π`, except for a change of the
color at the slots `i` and `j` at the time `t₀`, and `true` on the pins `D`. -/
def flipSum (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1)) (D : Set (Fin (N + 1) × V))
    (i j : V) : ℝ :=
  ∑ σ : Fin (N + 1) × V → Bool,
    if (∀ x, σ (π x) = if x = (t₀, i) ∨ x = (t₀, j) then !σ x else σ x) ∧ ∀ x ∈ D, σ x = true then
      1 else 0

/-- The transition matrix of the hole walk over one full period from the time `t₀`, killed outside
`I`, for the pins at all times outside `I`. The column is the start. -/
def turnMatrix (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (base : Fin (N + 1) → Bool) : Matrix V V ℝ :=
  prefixMatrix (fun l => exposedStep (finRotate (N + 1)) a b base (outer I) I p (run t₀ l)) (N + 1)

/-- The Green function of the hole walk. -/
def green (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (base : Fin (N + 1) → Bool) : Matrix V V ℝ := (1 - turnMatrix a b p I t₀ base)⁻¹

open private exposed revealed stepAt hits killSet pinSet turnKernel agrees residual_law mean_hits
  openSlots turnKernel_eq killed_indicator killed_sandwich invariant_of_agrees pin_not_exposed agrees_iff
  sameClass sameClass_equivalence sameClass_iff sum_agrees missingCount_congr mem_missing
  missing_eq_iff finRotate_pow from HeisenbergDyson.FieldIdentity

/-! ### The Green function at an exposed slot -/

section Rows

private lemma inv_zero_row {U : Matrix V V ℝ} {i j : V} (hij : i ≠ j) (h : ∀ k, U i k = 0) :
    (1 - U)⁻¹ i j = 0 := by
  by_cases hd : (1 - U).det = 0
  · rw [Matrix.inv_def, hd, Ring.inverse_zero, zero_smul]
    rfl
  · have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - U) (Ne.isUnit hd)) i) j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_eq_zero (fun k _ => by rw [h k, zero_mul]), sub_zero, Matrix.one_apply_ne hij] at h1
    exact h1

private lemma inv_zero_col {U : Matrix V V ℝ} {i j : V} (hij : i ≠ j) (h : ∀ k, U k j = 0) :
    (1 - U)⁻¹ i j = 0 := by
  by_cases hd : (1 - U).det = 0
  · rw [Matrix.inv_def, hd, Ring.inverse_zero, zero_smul]
    rfl
  · have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (1 - U) (Ne.isUnit hd)) i) j
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_eq_zero (fun k _ => by rw [h k, mul_zero]), sub_zero, Matrix.one_apply_ne hij] at h1
    exact h1

variable (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
  (c : Fin (N + 1) → Bool)

omit [Fintype V] in
private lemma step_zero (t : Fin (N + 1)) (v w : V)
    (h : (finRotate (N + 1) t, v) ∈ exposed a b (outer I) c ∨ (t, w) ∈ exposed a b (outer I) c) :
    exposedStep (finRotate (N + 1)) a b c (outer I) I p t v w = 0 := by
  have hk (σ : Equiv.Perm V) : killedBetween
      (holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) c (outer I) t ∩ I)
      (holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) c (outer I)
        (finRotate (N + 1) t) ∩ I) σ v w = 0 := by
    refine ite_eq_right fun h' => ?_
    rcases h with h | h
    · exact h'.2.1.1 h
    · exact h'.1.1 h
  simp only [exposedStep, residualBetween]
  split_ifs
  · exact hk _
  · exact hk _
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hk, hk]
    simp

private lemma turn_row (v w : V) (hv : (t₀, v) ∈ exposed a b (outer I) c) :
    turnMatrix a b p I t₀ c v w = 0 := by
  have hturn : finRotate (N + 1) (run t₀ N) = t₀ := by
    rw [← run_succ, run]
    simp
  rw [turnMatrix, prefixMatrix, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [step_zero a b p I c (run t₀ N) v k (Or.inl (by rwa [hturn])), zero_mul]

private lemma turn_col (v w : V) (hw : (t₀, w) ∈ exposed a b (outer I) c) :
    turnMatrix a b p I t₀ c v w = 0 := by
  have h (K : ℕ → Matrix V V ℝ) (hK : ∀ k, K 0 k w = 0) (n : ℕ) :
      prefixMatrix K (n + 1) v w = 0 := by
    rw [Nat.add_comm n 1, prefix_add, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [prefixMatrix, prefixMatrix, Matrix.mul_one, hK, mul_zero]
  exact h _ (fun k => step_zero a b p I c (run t₀ 0) k w (Or.inr (by rwa [run_zero]))) N

private lemma green_zero {i j : V} (hij : i ≠ j)
    (h : (t₀, i) ∈ exposed a b (outer I) c ∨ (t₀, j) ∈ exposed a b (outer I) c) :
    green a b p I t₀ c i j = 0 := by
  rcases h with h | h
  · exact inv_zero_row hij fun k => turn_row a b p I t₀ c i k h
  · exact inv_zero_col hij fun k => turn_col a b p I t₀ c k j h

end Rows

/-! ### One class of pictures -/

section Class

variable (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))

omit [Fintype V] in
private lemma pinSet_empty : pinSet I t₀ (∅ : Set V) = outer I := by
  ext x
  change (x.2 ∉ I ∨ x.1 = t₀ ∧ x.2 ∈ (∅ : Set V)) ↔ x.2 ∉ I
  simp

/-- The mean over the free coins of the arcs that meet no pin. -/
private lemma mean_arc (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) {i j : V}
    (hij : i ≠ j) (hi : (t₀, i) ∈ openSlots a b I P base) (hj : (t₀, j) ∈ openSlots a b I P base) :
    ∑ c, Bernoulli.weight p c *
        (if ∀ x, ∃ k ∈ insert (t₀, j) (killSet I t₀ (exposed a b P base) ∅),
            (picture a b (residualCoins (revealed a b P base) base c)).SameCycle x k then
          arc (picture a b (residualCoins (revealed a b P base) base c))
            (killSet I t₀ (exposed a b P base) ∅) (t₀, i) (t₀, j) else 0) =
      (1 - turnKernel (finRotate (N + 1)) t₀ (stepAt a b p I P base) 0).det *
        (1 - prefixMatrix (fun l => stepAt a b p I P base ((finRotate (N + 1) ^ l) t₀))
          (N + 1)).adjugate i j := by
  have hij' : ((t₀, i) : Fin (N + 1) × V) ≠ (t₀, j) := fun h => hij (congrArg Prod.snd h)
  have hq : (fun x => if x ∈ killSet I t₀ (exposed a b P base) ∅ then (0 : ℝ) else 1) =
      fun x => if x ∈ openSlots a b I P base then (1 : ℝ) else 0 := by
    rw [killed_indicator]
    funext x
    simp
  have hT := turnKernel_eq a b p I t₀ P base (fun _ => 1)
  simp only [ite_self, Matrix.diagonal_one, Matrix.one_mul] at hT
  rw [← adjugate_turnKernel t₀ _ hij, ← hT, ← killed_sandwich, Matrix.mul_assoc,
    ← adjugate_sandwich _ _ hij' hi hj, ← adjugate_law _ _ (residual_law a b p P base) _ hij', ← hq]
  exact Finset.sum_congr rfl fun c _ => by rw [adjugate_perm _ _ hij']

omit [Fintype V] in
private lemma step_congr {P P' : Set (Fin (N + 1) × V)} {base c : Fin (N + 1) → Bool}
    (h1 : exposed a b P' c = exposed a b P base) (h2 : agrees a b P base c) (t : Fin (N + 1)) :
    exposedStep (finRotate (N + 1)) a b c P' I p t =
      exposedStep (finRotate (N + 1)) a b base P I p t := by
  have h1' : Cycle.MissingSet (layerHistory (finRotate (N + 1))
      (fun t => Equiv.swap (a t) (b t)) c) P' = Cycle.MissingSet (layerHistory (finRotate (N + 1))
      (fun t => Equiv.swap (a t) (b t)) base) P := h1
  simp only [exposedStep, holeCut, h1', residualBetween]
  split_ifs with h h3 h4 h4
  all_goals first
    | rfl
    | (have := h2 t h; simp_all)

variable (i : V) (F : Finset V)

/-- If all other strands of a picture of the class meet the pins outside `I`, then these pins give
the same exposed set, the same weight and the same matrix. -/
private lemma outer_class {base c : Fin (N + 1) → Bool}
    (hc : agrees a b (pins I t₀ i F) base c)
    (hh : ∀ x, ∃ k ∈ killSet I t₀ (exposed a b (pins I t₀ i F) base) ∅,
      (picture a b c).SameCycle x k) :
    exposed a b (outer I) c = exposed a b (pins I t₀ i F) base ∧
      layerWeight (finRotate (N + 1)) a b (outer I) c =
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i F) base ∧
      turnMatrix a b p I t₀ c = periodMatrix a b p I t₀ i F base := by
  have hE : exposed a b (pins I t₀ i F) base = exposed a b (outer I) c := by
    refine (missing_eq_iff (invariant_of_agrees hc) (outer I)).mpr ⟨fun x hx => ?_, fun x => ?_⟩
    · exact pin_not_exposed a b _ base (Or.inl hx)
    · obtain ⟨k, hk, h⟩ := hh x
      rw [killSet, pinSet_empty] at hk
      exact ⟨k, hk, h⟩
  refine ⟨hE.symm, ?_, ?_⟩
  · refine (congrArg (fun n : ℕ => (2 : ℝ) ^ n) (missingCount_congr hE ?_)).symm
    exact (agrees_iff a b _ base c).mp hc
  · rw [turnMatrix, periodMatrix]
    congr 1
    funext l
    rw [finRotate_pow]
    exact step_congr a b p I hE.symm hc _

omit [Fintype V] in
private lemma hits_mono {c : Fin (N + 1) → Bool} {K K' : Set (Fin (N + 1) × V)} (h : K ⊆ K')
    (hh : ∀ x, ∃ k ∈ K, (picture a b c).SameCycle x k) :
    ∀ x, ∃ k ∈ K', (picture a b c).SameCycle x k := fun x => by
  obtain ⟨k, hk, hc⟩ := hh x
  exact ⟨k, h hk, hc⟩

/-- The pins of a class avoid its exposed set. -/
private lemma same_iff (base c : Fin (N + 1) → Bool) :
    sameClass a b I t₀ i (F, base) (F, c) ↔ agrees a b (pins I t₀ i F) base c ∧
      ∀ x, ∃ k ∈ killSet I t₀ (exposed a b (pins I t₀ i F) base) {v | v = i ∨ v ∈ F},
        (picture a b c).SameCycle x k := by
  rw [sameClass_iff]
  refine and_congr_right fun _ => and_iff_right fun v hv => ?_
  exact pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inr hv⟩)

/-- The summand of a class with the Green function. The other strands meet the pins outside `I`, or
one of the slots `i`, `F` is exposed by these pins, and then the summand vanishes. -/
private lemma green_summand (g : (Fin (N + 1) → Bool) → ℝ) (γ : ℝ) (base c : Fin (N + 1) → Bool)
    (h1 : turnMatrix a b p I t₀ c = periodMatrix a b p I t₀ i F base →
      (t₀, i) ∉ exposed a b (outer I) c → g c = γ)
    (h0 : (∃ v, (v = i ∨ v ∈ F) ∧ (t₀, v) ∈ exposed a b (outer I) c) → g c = 0) :
    (if sameClass a b I t₀ i (F, base) (F, c) then
        Bernoulli.weight p c * (layerWeight (finRotate (N + 1)) a b (outer I) c * g c) else 0) =
      Bernoulli.weight p c * if agrees a b (pins I t₀ i F) base c then
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i F) base *
          (hits a b I t₀ (exposed a b (pins I t₀ i F) base) ∅ c * γ) else 0 := by
  have hs := same_iff a b I t₀ i F base c
  by_cases hc : agrees a b (pins I t₀ i F) base c
  swap
  · rw [ite_eq_right (fun h => hc (hs.mp h).1), ite_eq_right hc, mul_zero]
  rw [ite_eq_left hc]
  by_cases hh : ∀ x, ∃ k ∈ killSet I t₀ (exposed a b (pins I t₀ i F) base) ∅,
      (picture a b c).SameCycle x k
  · obtain ⟨e1, e2, e3⟩ := outer_class a b p I t₀ i F hc hh
    have hsame : sameClass a b I t₀ i (F, base) (F, c) := by
      refine hs.mpr ⟨hc, hits_mono a b ?_ hh⟩
      rintro x (hx | hx | ⟨-, hx⟩)
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact hx.elim
    have hi : (t₀, i) ∉ exposed a b (outer I) c := by
      rw [e1]
      exact pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inl rfl⟩)
    rw [ite_eq_left hsame, hits, ite_eq_left hh, e2, h1 e3 hi, one_mul]
  · rw [hits, ite_eq_right hh, zero_mul, mul_zero, mul_zero]
    split_ifs with hsame
    swap
    · rfl
    rw [h0, mul_zero, mul_zero]
    by_contra hno
    push Not at hno
    apply hh
    intro x
    obtain ⟨k, hk, hxk⟩ := (hs.mp hsame).2 x
    rcases hk with hk | hk | ⟨ht, hk⟩
    · exact ⟨k, Or.inl hk, hxk⟩
    · exact ⟨k, Or.inr (Or.inl hk), hxk⟩
    · have h2 := hno k.2 hk
      have hke : (t₀, k.2) = k := Prod.ext ht.symm rfl
      have h3 : ¬ ∀ z ∈ outer I, ¬ (picture a b c).SameCycle (t₀, k.2) z :=
        fun h => h2 (mem_missing.mpr h)
      push Not at h3
      obtain ⟨z, hz, hkz⟩ := h3
      exact ⟨z, Or.inr (Or.inl hz), hxk.trans (hke ▸ hkz)⟩

/-- The summand of a class with an arc from `j` to `i`. -/
private lemma arc_summand {i j : V} (base c : Fin (N + 1) → Bool) :
    (if sameClass a b I t₀ i ({j}, base) ({j}, c) then Bernoulli.weight p c *
        (layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) c *
          arc (picture a b c) (outer I) (t₀, i) (t₀, j)) else 0) =
      Bernoulli.weight p c * if agrees a b (pins I t₀ i {j}) base c then
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) base *
          (if ∀ x, ∃ k ∈ insert (t₀, j)
              (killSet I t₀ (exposed a b (pins I t₀ i {j}) base) ∅),
              (picture a b c).SameCycle x k then
            arc (picture a b c) (killSet I t₀ (exposed a b (pins I t₀ i {j}) base) ∅)
              (t₀, i) (t₀, j) else 0) else 0 := by
  have hs := same_iff a b I t₀ i {j} base c
  by_cases hc : agrees a b (pins I t₀ i {j}) base c
  swap
  · rw [ite_eq_right (fun h => hc (hs.mp h).1), ite_eq_right hc, mul_zero]
  rw [ite_eq_left hc]
  by_cases hsame : sameClass a b I t₀ i ({j}, base) ({j}, c)
  · have hw : layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) base =
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) c :=
      congrArg (fun n : ℕ => (2 : ℝ) ^ n) (missingCount_congr hsame.1 hsame.2)
    have hiA : (t₀, i) ∉ exposed a b (pins I t₀ i {j}) base :=
      pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inl rfl⟩)
    have hjA : (t₀, j) ∉ exposed a b (pins I t₀ i {j}) base :=
      pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inr (Finset.mem_singleton_self j)⟩)
    rw [ite_eq_left hsame, hw, killSet, pinSet_empty,
      arc_union (invariant_of_agrees hc) (outer I) hiA hjA]
    congr 2
    by_cases harc : ∃ σ, FlipColor (picture a b c) (outer I) (t₀, i) (t₀, j) σ ∧ σ (t₀, i) = false
    swap
    · rw [arc, ite_eq_right harc, ite_self]
    obtain ⟨σ, hσ, hσi⟩ := harc
    rw [ite_eq_left]
    intro x
    obtain ⟨k, hk, hxk⟩ := (hs.mp hsame).2 x
    rcases hk with hk | hk | ⟨ht, hk | hk⟩
    · exact ⟨k, Or.inr (Or.inl hk), hxk⟩
    · exact ⟨k, Or.inr (Or.inr hk), hxk⟩
    · obtain rfl : k = (t₀, i) := Prod.ext ht hk
      exact ⟨(t₀, j), Or.inl rfl, hxk.trans (hσ.sameCycle hσi)⟩
    · obtain rfl : k = (t₀, j) := Prod.ext ht (Finset.mem_singleton.mp hk)
      exact ⟨(t₀, j), Or.inl rfl, hxk⟩
  · rw [ite_eq_right hsame, ite_eq_right, mul_zero, mul_zero]
    intro hh
    refine hsame (hs.mpr ⟨hc, hits_mono a b ?_ hh⟩)
    rintro x (hx | hx | hx | ⟨-, hx⟩)
    · exact Or.inr (Or.inr ⟨congrArg Prod.fst hx,
        Or.inr (Finset.mem_singleton.mpr (congrArg Prod.snd hx))⟩)
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact hx.elim

private lemma sum_const (m W : ℝ) (φ : (Fin (N + 1) → Bool) → ℝ) :
    m * ∑ c, Bernoulli.weight p c * (W * φ c) = m * W * ∑ c, Bernoulli.weight p c * φ c := by
  simp_rw [mul_left_comm _ W, ← Finset.mul_sum, mul_assoc]

/-- The arcs and the Green function have the same sum over a class. -/
private lemma flip_class {i j : V} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (base : Fin (N + 1) → Bool) (hdet : (1 - periodMatrix a b p I t₀ i {j} base).det ≠ 0) :
    ∑ c, (if sameClass a b I t₀ i ({j}, base) ({j}, c) then Bernoulli.weight p c *
        (layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) c *
          arc (picture a b c) (outer I) (t₀, i) (t₀, j)) else 0) =
      ∑ c, if sameClass a b I t₀ i ({j}, base) ({j}, c) then Bernoulli.weight p c *
        (layerWeight (finRotate (N + 1)) a b (outer I) c * green a b p I t₀ c i j) else 0 := by
  obtain ⟨m, hm⟩ := sum_agrees a b p (pins I t₀ i {j}) base
  have hiA : (t₀, i) ∉ exposed a b (pins I t₀ i {j}) base :=
    pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hjA : (t₀, j) ∉ exposed a b (pins I t₀ i {j}) base :=
    pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inr (Finset.mem_singleton_self j)⟩)
  rw [Finset.sum_congr rfl fun c _ => arc_summand a b p I t₀ base c,
    Finset.sum_congr rfl fun c _ => green_summand a b p I t₀ i {j}
      (fun c => green a b p I t₀ c i j) ((1 - periodMatrix a b p I t₀ i {j} base)⁻¹ i j) base c
      (fun h _ => by rw [green, h]) (fun ⟨v, hv, hvA⟩ => green_zero a b p I t₀ c hij (by
        rcases hv with rfl | hv
        · exact Or.inl hvA
        · exact Or.inr (Finset.mem_singleton.mp hv ▸ hvA))),
    hm, hm, sum_const, sum_const, mean_arc a b p I t₀ _ base hij ⟨hiA, hi⟩ ⟨hjA, hj⟩]
  simp_rw [← mul_assoc (Bernoulli.weight p _)]
  rw [← Finset.sum_mul, mean_hits]
  simp only [Set.mem_empty_iff_false, ite_false, Matrix.diagonal_one, Matrix.one_mul]
  change m * _ * (_ * (1 - periodMatrix a b p I t₀ i {j} base).adjugate i j) =
    m * _ * (_ * (1 - periodMatrix a b p I t₀ i {j} base).det * _)
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  field_simp

/-- At a hole the Green function has at most the weight of the class. -/
private lemma diag_class (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (i : V) (base : Fin (N + 1) → Bool) :
    ∑ c, (if sameClass a b I t₀ i (∅, base) (∅, c) then Bernoulli.weight p c *
        (layerWeight (finRotate (N + 1)) a b (outer I) c *
          if (t₀, i) ∉ exposed a b (outer I) c then green a b p I t₀ c i i else 0) else 0) ≤
      ∑ c, if sameClass a b I t₀ i (∅, base) (∅, c) then Bernoulli.weight p c *
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) c else 0 := by
  obtain ⟨m, hm⟩ := sum_agrees a b p (pins I t₀ i ∅) base
  set U := periodMatrix a b p I t₀ i ∅ base with hU
  have hr0 : 0 ≤ ∑ c, if sameClass a b I t₀ i (∅, base) (∅, c) then Bernoulli.weight p c *
      layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) c else 0 := by
    refine Finset.sum_nonneg fun c _ => ?_
    split_ifs
    · exact mul_nonneg (Bernoulli.weight_nonneg p hp c) (layerWeight_nonneg _ _ _ _ _)
    · exact le_rfl
  have hR (c : Fin (N + 1) → Bool) : (if sameClass a b I t₀ i (∅, base) (∅, c) then
      Bernoulli.weight p c * layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) c else 0) =
      Bernoulli.weight p c * if agrees a b (pins I t₀ i ∅) base c then
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) base *
          hits a b I t₀ (exposed a b (pins I t₀ i ∅) base) {v | v = i ∨ v ∈ (∅ : Finset V)} c
        else 0 := by
    have hs := same_iff a b I t₀ i ∅ base c
    by_cases hc : agrees a b (pins I t₀ i ∅) base c
    swap
    · rw [ite_eq_right (fun h => hc (hs.mp h).1), ite_eq_right hc, mul_zero]
    rw [ite_eq_left hc, hits]
    by_cases hsame : sameClass a b I t₀ i (∅, base) (∅, c)
    · have hw : layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) base =
          layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) c :=
        congrArg (fun n : ℕ => (2 : ℝ) ^ n) (missingCount_congr hsame.1 hsame.2)
      rw [ite_eq_left hsame, ite_eq_left (hs.mp hsame).2, hw, mul_one]
    · rw [ite_eq_right hsame, ite_eq_right (fun h => hsame (hs.mpr ⟨hc, h⟩)), mul_zero, mul_zero]
  have hL := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (N + 1) → Bool)) = Finset.univ)
    fun c _ => green_summand a b p I t₀ i ∅
      (fun c => if (t₀, i) ∉ exposed a b (outer I) c then green a b p I t₀ c i i else 0)
      ((1 - U)⁻¹ i i) base c
      (fun h hc => by rw [ite_eq_left hc, green, h])
      (fun ⟨v, hv, hvA⟩ => by
        obtain rfl : v = i := by simpa using hv
        exact ite_eq_right (not_not.mpr hvA))
  have hrow (q : V → ℝ) (hq : ∀ v, q v = if v = i then 0 else 1) :
      (1 - Matrix.diagonal q * U).det = (1 - U).adjugate i i := by
    rw [Matrix.adjugate_apply]
    congr 1
    ext v w
    by_cases hv : v = i
    · subst hv
      simp [hq, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [hq, hv]
  rw [hL, hm, sum_const]
  simp_rw [← mul_assoc (Bernoulli.weight p _)]
  rw [← Finset.sum_mul, mean_hits]
  simp only [Set.mem_empty_iff_false, ite_false, Matrix.diagonal_one, Matrix.one_mul]
  change m * _ * (_ * (1 - U).det * _) ≤ _
  by_cases hd : (1 - U).det = 0
  · rw [hd, mul_zero, zero_mul, mul_zero]
    exact hr0
  · refine le_of_eq ?_
    rw [Finset.sum_congr rfl fun c _ => hR c, hm, sum_const, mean_hits]
    change _ = m * _ * (_ * (1 - Matrix.diagonal _ * U).det)
    rw [hrow _ (fun v => by simp), Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    field_simp

end Class

/-! ### The sum over the classes -/

private lemma sum_le_of_classes {Ω : Type*} [Fintype Ω] {r : Ω → Ω → Prop} (hr : Equivalence r)
    {f g : Ω → ℝ}
    (h : ∀ x, ∑ y, (if r x y then f y else 0) ≤ ∑ y, if r x y then g y else 0) :
    ∑ x, f x ≤ ∑ x, g x := by
  let S : Setoid Ω := ⟨r, hr⟩
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk S) f,
    ← Finset.sum_fiberwise Finset.univ (Quotient.mk S) g]
  refine Finset.sum_le_sum fun q _ => ?_
  induction q using Quotient.inductionOn with | _ x =>
  have hq (y : Ω) : (Quotient.mk S y = Quotient.mk S x) ↔ r x y :=
    Quotient.eq.trans ⟨hr.symm, hr.symm⟩
  simp only [Finset.sum_filter, hq]
  convert h x using 2

private lemma class_equivalence (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1)) (i : V)
    (F : Finset V) : Equivalence fun c c' : Fin (N + 1) → Bool =>
      sameClass a b I t₀ i (F, c) (F, c') :=
  let h := sameClass_equivalence a b I t₀ i
  ⟨fun _ => h.refl _, fun h' => h.symm h', fun h' h'' => h.trans h' h''⟩

private lemma arc_green (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) {i j : V} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (hdet : ∀ base, (1 - periodMatrix a b p I t₀ i {j} base).det ≠ 0) :
    ∑ c, Bernoulli.weight p c * (layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) c *
        arc (picture a b c) (outer I) (t₀, i) (t₀, j)) =
      ∑ c, Bernoulli.weight p c *
        (layerWeight (finRotate (N + 1)) a b (outer I) c * green a b p I t₀ c i j) :=
  le_antisymm
    (sum_le_of_classes (class_equivalence a b I t₀ i {j}) fun base =>
      (flip_class a b p I t₀ hi hj hij base (hdet base)).le)
    (sum_le_of_classes (class_equivalence a b I t₀ i {j}) fun base =>
      (flip_class a b p I t₀ hi hj hij base (hdet base)).ge)

omit [Fintype V] in
private lemma pins_comm (I : Set V) (t₀ : Fin (N + 1)) (i j : V) :
    pins I t₀ i {j} = pins I t₀ j {i} := by
  ext x
  simp only [pins, Set.mem_ofPred_eq, Finset.mem_singleton]
  tauto

private lemma flipSum_eq (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1)) {i j : V}
    (hij : i ≠ j) (c : Fin (N + 1) → Bool) :
    flipSum (picture a b c) t₀ (outer I) i j =
      layerWeight (finRotate (N + 1)) a b (pins I t₀ i {j}) c *
        (arc (picture a b c) (outer I) (t₀, i) (t₀, j) +
          arc (picture a b c) (outer I) (t₀, j) (t₀, i)) := by
  have hij' : ((t₀, i) : Fin (N + 1) × V) ≠ (t₀, j) := fun h => hij (congrArg Prod.snd h)
  have h := flip_sum_eq (picture a b c) (E := outer I) (P := pins I t₀ i {j}) hij' fun x => by
    simp only [pins, outer, Set.mem_ofPred_eq, Finset.mem_singleton, Prod.ext_iff]
    tauto
  refine Eq.trans ?_ h
  unfold flipSum FlipColor
  congr!

/-- **The transverse two-point function**, when no hole that starts at `i`, `j` or at a pin can avoid
the pins for ever. The determinants belong to the pins outside `I` together with the slots `i` and `j`
at the time `t₀`. -/
theorem flip_green_pins (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {i j : V}
    (hdet : ∀ base, (1 - periodMatrix a b p I t₀ i {j} base).det ≠ 0) (hi : i ∈ I) (hj : j ∈ I)
    (hij : i ≠ j) :
    ∑ c, Bernoulli.weight p c * flipSum (picture a b c) t₀ (outer I) i j =
      layerPartition (finRotate (N + 1)) a b (outer I) p *
        ∑ base, layerMass (finRotate (N + 1)) a b (outer I) p base *
          (green a b p I t₀ base i j + green a b p I t₀ base j i) := by
  have hZ : layerPartition (finRotate (N + 1)) a b (outer I) p ≠ 0 :=
    (lt_of_lt_of_le one_pos (layerPartition_one_le _ _ _ _ _ hp)).ne'
  have hdet' : ∀ base, (1 - periodMatrix a b p I t₀ j {i} base).det ≠ 0 := by
    intro base
    have := hdet base
    rwa [periodMatrix, pins_comm] at this
  have h1 := arc_green a b p I t₀ hi hj hij hdet
  have h2 := arc_green a b p I t₀ hj hi hij.symm hdet'
  rw [← pins_comm I t₀ i j] at h2
  simp_rw [flipSum_eq a b I t₀ hij, mul_add]
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [layerMass]
  field_simp

/-- **The mean Green function at a hole** is at most one. -/
theorem green_diag (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1))
    (hdet : ∀ base, (1 - turnMatrix a b p I t₀ base).det ≠ 0) {i : V} (hi : i ∈ I) :
    ∑ base, layerMass (finRotate (N + 1)) a b (outer I) p base *
      (if i ∈ holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base (outer I) t₀ then
        green a b p I t₀ base i i else 0) ≤ 1 := by
  have hZ : 0 < layerPartition (finRotate (N + 1)) a b (outer I) p :=
    lt_of_lt_of_le one_pos (layerPartition_one_le _ _ _ _ _ hp)
  have h1 := sum_le_of_classes (class_equivalence a b I t₀ i ∅) fun base =>
    diag_class a b p I t₀ hp i base
  have h2 : ∑ c, Bernoulli.weight p c * layerWeight (finRotate (N + 1)) a b (pins I t₀ i ∅) c ≤
      layerPartition (finRotate (N + 1)) a b (outer I) p := by
    refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
      (Bernoulli.weight_nonneg p hp c)).trans
        (Finset.sum_congr (by ext; simp) fun _ _ => rfl :
          ∑ c, Bernoulli.weight p c * layerWeight (finRotate (N + 1)) a b (outer I) c = _).le
    exact pow_le_pow_right₀ (by norm_num)
      (Cycle.missingCount_antitone _ fun x hx => Or.inl hx)
  refine le_trans (le_of_eq ?_) ((div_le_one hZ).mpr (h1.trans h2))
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [layerMass, div_mul_eq_mul_div, mul_assoc]
  refine congrArg (fun y : ℝ => Bernoulli.weight p c *
    (layerWeight (finRotate (N + 1)) a b (outer I) c * y) / _) ?_
  by_cases h : (t₀, i) ∈ exposed a b (outer I) c
  · rw [ite_eq_right (not_not.mpr h), ite_eq_right fun h' => h' h]
  · rw [ite_eq_left h]
    exact ite_eq_left h

/-! ### The determinants of the pins outside `I` alone do not suffice -/

private lemma flipSum_nonneg (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1))
    (D : Set (Fin (N + 1) × V)) (i j : V) : 0 ≤ flipSum π t₀ D i j :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num

private lemma flipSum_pos {π : Equiv.Perm (Fin (N + 1) × V)} {t₀ : Fin (N + 1)}
    {D : Set (Fin (N + 1) × V)} {i j : V} (h : ∃ σ : Fin (N + 1) × V → Bool,
      (∀ x, σ (π x) = if x = (t₀, i) ∨ x = (t₀, j) then !σ x else σ x) ∧ ∀ x ∈ D, σ x = true) :
    0 < flipSum π t₀ D i j := by
  obtain ⟨σ, hσ⟩ := h
  refine Finset.sum_pos' (fun σ _ => by split_ifs <;> norm_num) ⟨σ, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left hσ]
  exact one_pos

/-- One time, two slots and no pins: the swap has two colorings with two changes, but both slots are
always exposed and the Green function is the identity. -/
theorem flip_green_counterexample :
    let a : Fin (0 + 1) → Bool := fun _ => false
    let b : Fin (0 + 1) → Bool := fun _ => true
    let p : Fin (0 + 1) → ℝ := fun _ => 1 / 2
    (∀ base, (1 - turnMatrix a b p Set.univ 0 base).det ≠ 0) ∧
      ∑ c, Bernoulli.weight p c * flipSum (picture a b c) 0 (outer Set.univ) false true ≠
        layerPartition (finRotate (0 + 1)) a b (outer Set.univ) p *
          ∑ base, layerMass (finRotate (0 + 1)) a b (outer Set.univ) p base *
            (green a b p Set.univ 0 base false true + green a b p Set.univ 0 base true false) := by
  intro a b p
  have hE (c : Fin (0 + 1) → Bool) (x : Fin (0 + 1) × Bool) :
      x ∈ exposed a b (outer Set.univ) c := mem_missing.mpr fun j hj => absurd (Set.mem_univ _) hj
  have hU (c : Fin (0 + 1) → Bool) : turnMatrix a b p Set.univ 0 c = 0 := by
    ext v w
    exact turn_row a b p Set.univ 0 c v w (hE c _)
  refine ⟨fun c => by rw [hU, sub_zero, Matrix.det_one]; exact one_ne_zero, ?_⟩
  have hG : ∀ c, green a b p Set.univ 0 c false true + green a b p Set.univ 0 c true false = 0 := by
    intro c
    rw [green_zero a b p Set.univ 0 c (by decide) (Or.inl (hE c _)),
      green_zero a b p Set.univ 0 c (by decide) (Or.inl (hE c _)), add_zero]
  simp only [hG, mul_zero, Finset.sum_const_zero]
  have hw (c : Fin (0 + 1) → Bool) : 0 < Bernoulli.weight p c :=
    Finset.prod_pos fun t _ => by simp only [p]; split_ifs <;> norm_num
  refine (Finset.sum_pos' (fun c _ => mul_nonneg (hw c).le (flipSum_nonneg _ _ _ _ _))
    ⟨fun _ => true, Finset.mem_univ _, mul_pos (hw _) (flipSum_pos ?_)⟩).ne'
  refine ⟨fun x => x.2, fun ⟨t, v⟩ => ?_, fun x hx => absurd (Set.mem_univ _) hx⟩
  obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  cases v <;> simp [picture, layerHistory, LayeredExchange.wiring_apply, a, b]

end HeisenbergDyson.Field
