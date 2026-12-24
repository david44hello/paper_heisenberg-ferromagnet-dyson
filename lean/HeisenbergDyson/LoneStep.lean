-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshFacts
public import HeisenbergDyson.StrandCount

@[expose] public section

/-!
# A strand that is alone moves like the free walk

An exposed strand that meets no other exposed strand in a window of the time `T` ends within the
distance `D₀` of its start, up to the probability of a large deviation of the free walk.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

variable {d : ℕ}

/-! ### Elementary exponential bounds -/

private lemma exp_sub_one_abs_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))]
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_nonpos hu, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu))]
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    have h3 : -u ≤ (-u) * Real.exp (-u) := by nlinarith
    linarith

private lemma exp_add_exp_neg_sub_two_le {u r : ℝ} (hu : |u| ≤ r) :
    Real.exp u + Real.exp (-u) - 2 ≤ u ^ 2 * Real.exp r := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v → v ≤ r → Real.exp v + Real.exp (-v) - 2 ≤ v ^ 2 * Real.exp r := by
    intro v hv hvr
    have h1 : Real.exp v - 1 ≤ v * Real.exp v := by
      have := exp_sub_one_abs_le v
      rw [abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hv))] at this
      exact this
    have h3 : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
    have h4 : 0 ≤ 1 - Real.exp (-v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h5 : Real.exp v + Real.exp (-v) - 2 = (Real.exp v - 1) * (1 - Real.exp (-v)) := by
      have hprod : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have h6 : Real.exp v ≤ Real.exp r := Real.exp_le_exp.mpr hvr
    rw [h5]
    calc (Real.exp v - 1) * (1 - Real.exp (-v))
        ≤ (v * Real.exp v) * v := mul_le_mul h1 h3 h4 (mul_nonneg hv (Real.exp_pos v).le)
      _ = v ^ 2 * Real.exp v := by ring
      _ ≤ v ^ 2 * Real.exp r := mul_le_mul_of_nonneg_left h6 (sq_nonneg v)
  rcases le_total 0 u with h | h
  · exact hnonneg u h (by rwa [abs_of_nonneg h] at hu)
  · have h' := hnonneg (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
    rw [neg_neg, neg_sq] at h'
    linarith

/-! ### Bridge lemmas to external modules -/

private lemma finset_univ_eq {α : Type*} (i₁ i₂ : Fintype α) :
    @Finset.univ α i₁ = @Finset.univ α i₂ := by
  cases Subsingleton.elim i₁ i₂
  rfl

private lemma swap_decEq_congr {V : Type*} (i₁ i₂ : DecidableEq V) (u v x : V) :
    @Equiv.swap V i₁ u v x = @Equiv.swap V i₂ u v x := by
  cases Subsingleton.elim i₁ i₂
  rfl

private lemma coupling_support_neg (C : FiniteRangeCoupling d) {v : Fin d → ℤ}
    (hv : v ∈ C.support) : -v ∈ C.support := by
  rw [C.hJ_support, C.hJ_symm, ← C.hJ_support]
  exact hv

private lemma coupling_J_neg (C : FiniteRangeCoupling d) {v : Fin d → ℤ}
    (_hv : v ∈ C.support) : C.J (-v) = C.J v :=
  C.hJ_symm v

private lemma coupling_range_bound (C : FiniteRangeCoupling d) {v : Fin d → ℤ}
    (hv : v ∈ C.support) : ‖v‖ ≤ (C.range : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (α := ℝ) C.range)]
  intro j
  rw [Int.norm_eq_abs]
  have h1 : (v j).natAbs ≤ Finset.univ.sup (fun i => (v i).natAbs) :=
    Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i => (v i).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun w => Finset.univ.sup fun i => (w i).natAbs) hv
  have h3 : (v j).natAbs ≤ C.range := le_trans h1 h2
  have h4 : -(C.range : ℤ) ≤ v j ∧ v j ≤ (C.range : ℤ) := by omega
  rw [abs_le]
  constructor
  · have hle : ((-(C.range : ℤ) : ℤ) : ℝ) ≤ ((v j : ℤ) : ℝ) := Int.cast_le.mpr h4.1
    push_cast at hle
    exact hle
  · have hle : ((v j : ℤ) : ℝ) ≤ ((C.range : ℤ) : ℝ) := Int.cast_le.mpr h4.2
    push_cast at hle
    exact hle

private lemma finRotate_injOn {N : ℕ} (t₀ : Fin (N + 1)) :
    Set.InjOn (fun j : ℕ => (finRotate (N + 1) ^ j) t₀) (Set.Iio (N + 1)) := by
  have h1 : (1 : Fin (N + 1)).val = 1 % (N + 1) := rfl
  have hval : ∀ j : ℕ, ((finRotate (N + 1) ^ j) t₀).val = (t₀.val + j) % (N + 1) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt t₀.isLt]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, h1,
        Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hmod : ∀ a < N + 1, (t₀.val + a) % (N + 1) =
      if t₀.val + a < N + 1 then t₀.val + a else t₀.val + a - (N + 1) := by
    intro a ha
    have ht := t₀.isLt
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Set.mem_Iio] at hj₁ hj₂
  dsimp only at heq
  have h := congrArg Fin.val heq
  rw [hval j₁, hval j₂, hmod j₁ hj₁, hmod j₂ hj₂] at h
  split_ifs at h <;> omega

private lemma perm_pow_apply {X : Type*} (π : Equiv.Perm X) (n : ℕ) (z : X) :
    (π ^ n) z = π^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma forall_not_sameCycle_iff_forall_iterate_not_mem {X : Type*} [Fintype X]
    (π : Equiv.Perm X) (P' : Set X) (z : X) :
    (∀ j ∈ P', ¬ π.SameCycle z j) ↔ ∀ n : ℕ, π^[n] z ∉ P' := by
  constructor
  · intro h n hn
    refine h (π^[n] z) hn ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, perm_pow_apply]
  · intro h j hj hsc
    have hfin : ∃ k : ℕ, 0 < k ∧ π ^ k = 1 := by
      have hlt : Fintype.card (Equiv.Perm X) < Fintype.card (Fin (Fintype.card (Equiv.Perm X) + 1)) := by
        simp
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun n : Fin (Fintype.card (Equiv.Perm X) + 1) => π ^ n.val) hlt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hlt'
      · refine ⟨b.val - a.val, by omega, ?_⟩
        have h1 : π ^ a.val * π ^ (b.val - a.val) = π ^ a.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt'), mul_one, ← heq]
        exact mul_left_cancel h1
      · refine ⟨a.val - b.val, by omega, ?_⟩
        have h1 : π ^ b.val * π ^ (a.val - b.val) = π ^ b.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt'), mul_one, heq]
        exact mul_left_cancel h1
    obtain ⟨k, hk, hπk⟩ := hfin
    obtain ⟨i, hi⟩ := hsc
    cases i with
    | ofNat n =>
      have hpow : π ^ (Int.ofNat n) = π ^ n := zpow_natCast π n
      rw [hpow, perm_pow_apply] at hi
      exact h n (hi ▸ hj)
    | negSucc m =>
      have hmk : m + 1 ≤ (m + 1) * k := Nat.le_mul_of_pos_right (m + 1) hk
      let q := (m + 1) * k - (m + 1)
      have hprod : π ^ (m + 1) * π ^ q = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hmk, mul_comm, pow_mul, hπk, one_pow]
      have hpow : π ^ (Int.negSucc m) = π ^ q := by
        rw [zpow_negSucc]
        exact inv_eq_of_mul_eq_one_right hprod
      rw [hpow, perm_pow_apply] at hi
      exact h q (hi ▸ hj)

private lemma layerHistory_eq_step {T V : Type} [Fintype T] [Fintype V]
    (s : Equiv.Perm T) (a b : T → V) (c : T → Bool) (z : T × V) :
    Exposure.layerHistory s (fun t => Equiv.swap (a t) (b t)) c z = Strand.step s a b c z := by
  rcases z with ⟨t, v⟩
  simp only [Exposure.layerHistory, LayeredExchange.wiring_apply, Strand.step]
  cases hc : c t
  · simp
  · simp only [ite_true]

private lemma not_mem_meshEnv_H_iff_free {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (P' : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) (l : ℕ) (x : V) :
    x ∉ (meshEnv a b hab p hp I t₀ P' base).H l ↔
      Strand.Free (finRotate (N + 1)) a b P' base (tick t₀ l, x) := by
  let π := Exposure.layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) base
  have hfn : (π : Fin (N + 1) × V → Fin (N + 1) × V) =
      Strand.step (finRotate (N + 1)) a b base :=
    funext (layerHistory_eq_step (finRotate (N + 1)) a b base)
  have h1 : x ∉ (meshEnv a b hab p hp I t₀ P' base).H l ↔
      ∀ j ∈ P', ¬ π.SameCycle (tick t₀ l, x) j := by
    change ¬ ((tick t₀ l, x) ∉ Cycle.MissingSet π P') ↔ _
    simp only [not_not, Cycle.MissingSet, Set.mem_setOf_eq, ne_eq, Cycle.classOf_eq_iff]
  rw [h1, forall_not_sameCycle_iff_forall_iterate_not_mem]
  unfold Strand.Free
  rw [hfn]

private lemma color_sameCycle {X : Type*} {π : Equiv.Perm X} {σ : X → Bool}
    (hinv : ∀ z, σ (π z) = σ z) {x y : X} (h : π.SameCycle x y) : σ x = σ y := by
  have hnat : ∀ (n : ℕ) (w : X), σ ((π ^ n) w) = σ w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
  obtain ⟨k, rfl⟩ := h
  cases k with
  | ofNat n =>
    change σ x = σ ((π ^ (n : ℤ)) x)
    rw [zpow_natCast, hnat n x]
  | negSucc m =>
    have hback : (π ^ (m + 1)) ((π ^ Int.negSucc m) x) = x := by
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
      rw [h0, zpow_zero, Equiv.Perm.one_apply]
    conv_lhs => rw [← hback]
    rw [hnat (m + 1)]

private lemma card_invariant_colorings {X : Type*} [Fintype X]
    (π : Equiv.Perm X) (P : Set X) :
    (Finset.univ.filter fun σ : X → Bool =>
      (∀ z, σ (π z) = σ z) ∧ ∀ z ∈ P, σ z = true).card =
      2 ^ Cycle.missingCount π P := by
  let S : Finset (X → Bool) :=
    Finset.univ.filter fun σ : X → Bool => (∀ z, σ (π z) = σ z) ∧ ∀ z ∈ P, σ z = true
  have hsurj : Function.Surjective (Cycle.classOf π) := fun q => Quotient.exists_rep q
  haveI : Finite (Cycle.Classes π) := Finite.of_surjective (Cycle.classOf π) hsurj
  letI : Fintype (Cycle.MissingClasses π P) := Fintype.ofFinite _
  let rep : Cycle.MissingClasses π P → X := fun m => Classical.choose (hsurj m.val)
  have hrep : ∀ m : Cycle.MissingClasses π P, Cycle.classOf π (rep m) = m.val :=
    fun m => Classical.choose_spec (hsurj m.val)
  let e : S ≃ (Cycle.MissingClasses π P → Bool) :=
    { toFun := fun σ m => σ.val (rep m)
      invFun := fun f =>
        ⟨fun z => if h : ∀ i ∈ P, Cycle.classOf π z ≠ Cycle.classOf π i then
            f ⟨Cycle.classOf π z, h⟩ else true, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun z => ?_, fun z hz => ?_⟩
          · by_cases h : ∀ i ∈ P, Cycle.classOf π z ≠ Cycle.classOf π i
            · have h' : ∀ i ∈ P, Cycle.classOf π (π z) ≠ Cycle.classOf π i := by
                simpa only [Cycle.classOf_apply] using h
              rw [dif_pos h', dif_pos h]
              congr 1
              exact Subtype.ext (Cycle.classOf_apply π z)
            · have h' : ¬ ∀ i ∈ P, Cycle.classOf π (π z) ≠ Cycle.classOf π i := by
                simpa only [Cycle.classOf_apply] using h
              rw [dif_neg h', dif_neg h]
          · have hnot : ¬ ∀ i ∈ P, Cycle.classOf π z ≠ Cycle.classOf π i :=
              fun h => h z hz rfl
            rw [dif_neg hnot]⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        apply Subtype.ext
        funext z
        dsimp only
        by_cases h : ∀ i ∈ P, Cycle.classOf π z ≠ Cycle.classOf π i
        · rw [dif_pos h]
          have hsc : π.SameCycle (rep ⟨Cycle.classOf π z, h⟩) z :=
            (Cycle.classOf_eq_iff π _ _).mp (hrep ⟨Cycle.classOf π z, h⟩)
          exact color_sameCycle hσ.1 hsc
        · rw [dif_neg h]
          push_neg at h
          obtain ⟨i, hiP, hiq⟩ := h
          have hsc : π.SameCycle z i := (Cycle.classOf_eq_iff π _ _).mp hiq
          exact ((color_sameCycle hσ.1 hsc).trans (hσ.2 i hiP)).symm
      right_inv := fun f => by
        funext m
        dsimp only
        have hm : ∀ i ∈ P, Cycle.classOf π (rep m) ≠ Cycle.classOf π i := by
          intro i hi
          rw [hrep m]
          exact m.property i hi
        rw [dif_pos hm]
        congr 1
        exact Subtype.ext (hrep m) }
  calc S.card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ = Fintype.card (Cycle.MissingClasses π P → Bool) := Fintype.card_congr e
    _ = (Fintype.card Bool) ^ Fintype.card (Cycle.MissingClasses π P) := Fintype.card_fun
    _ = 2 ^ Cycle.missingCount π P := by
        rw [Fintype.card_bool, Cycle.missingCount, Nat.card_eq_fintype_card]

private lemma colorings_eq_layerWeight {T V : Type} [Fintype T] [Fintype V]
    (s : Equiv.Perm T) (a b : T → V) (P' : Set (T × V)) (c : T → Bool) :
    (Strand.colorings s a b P' c : ℝ) = Exposure.layerWeight s a b P' c := by
  let π := Exposure.layerHistory s (fun j => Equiv.swap (a j) (b j)) c
  have hfn : (π : T × V → T × V) = Strand.step s a b c :=
    funext (layerHistory_eq_step s a b c)
  have hcard : Strand.colorings s a b P' c = 2 ^ Cycle.missingCount π P' := by
    rw [← card_invariant_colorings π P']
    unfold Strand.colorings
    apply congrArg Finset.card
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfn]
  rw [hcard, Exposure.layerWeight]
  push_cast
  rfl

private lemma bernoulli_weight_eq_coinWeight {T : Type} [Fintype T] (p : T → ℝ) (c : T → Bool) :
    Bernoulli.weight p c = Strand.coinWeight p c := by
  unfold Bernoulli.weight Strand.coinWeight
  refine Finset.prod_congr (finset_univ_eq _ _) fun t _ => ?_
  cases c t <;> simp

private lemma layerPartition_eq_strand {T V : Type} [Fintype T] [DecidableEq T] [Fintype V]
    (s : Equiv.Perm T) (a b : T → V) (P' : Set (T × V)) (p : T → ℝ) :
    Exposure.layerPartition s a b P' p =
      ∑ c : T → Bool, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) := by
  unfold Exposure.layerPartition
  refine Finset.sum_congr (finset_univ_eq _ _) fun c _ => ?_
  rw [bernoulli_weight_eq_coinWeight, ← colorings_eq_layerWeight] <;> ring

private lemma layerMass_eq_strand {T V : Type} [Fintype T] [DecidableEq T] [Fintype V]
    (s : Equiv.Perm T) (a b : T → V) (P' : Set (T × V)) (p : T → ℝ) (base : T → Bool) :
    Exposure.layerMass s a b P' p base =
      Strand.coinWeight p base * (Strand.colorings s a b P' base : ℝ) /
        ∑ c : T → Bool, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) := by
  unfold Exposure.layerMass
  simp only [bernoulli_weight_eq_coinWeight, ← colorings_eq_layerWeight, layerPartition_eq_strand,
    div_eq_mul_inv] <;> ring

/-! ### Part 1: Reduction to the free walk via `Strand.strand_le_walk` -/

private lemma finRotate_pow_tick {N : ℕ} (t₀ : Fin (N + 1)) (k i : ℕ) :
    (finRotate (N + 1) ^ i) (tick t₀ k) = tick t₀ (k + i) := by
  unfold tick
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm i k]

private lemma sum_coinWeight_eq_one {T : Type} [Fintype T] [DecidableEq T] (p : T → ℝ) :
    ∑ c : T → Bool, Strand.coinWeight p c = 1 := by
  unfold Strand.coinWeight
  rw [← Fintype.prod_sum (fun (t : T) (b : Bool) => if b then p t else 1 - p t)]
  apply Finset.prod_eq_one
  intro t _
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

private lemma one_le_colorings {T V : Type} [Fintype T] [Fintype V]
    (s : Equiv.Perm T) (a b : T → V) (P' : Set (T × V)) (c : T → Bool) :
    1 ≤ Strand.colorings s a b P' c := by
  unfold Strand.colorings
  refine Finset.one_le_card.mpr ⟨fun _ => true, ?_⟩
  simp

private lemma sum_coinWeight_colorings_pos {T V : Type} [Fintype T] [DecidableEq T] [Fintype V]
    (s : Equiv.Perm T) (a b : T → V) (P' : Set (T × V)) {p : T → ℝ}
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) :
    0 < ∑ c : T → Bool, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) := by
  have hcw : ∀ c : T → Bool, 0 ≤ Strand.coinWeight p c := fun c => by
    unfold Strand.coinWeight
    exact Finset.prod_nonneg fun t _ => by
      split_ifs
      · exact (hp t).1
      · linarith [(hp t).2]
  have hle : ∑ c : T → Bool, Strand.coinWeight p c ≤
      ∑ c : T → Bool, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) := by
    apply Finset.sum_le_sum
    intro c _
    have h1 : (1 : ℝ) ≤ (Strand.colorings s a b P' c : ℝ) := by
      exact_mod_cast one_le_colorings s a b P' c
    nlinarith [hcw c]
  linarith [sum_coinWeight_eq_one p]

private lemma step_iterate_meshEnv {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (P' : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) (k : ℕ) (α : V) :
    ∀ j : ℕ, (Strand.step (finRotate (N + 1)) a b base)^[j] (tick t₀ k, α) =
      (tick t₀ (k + j), (meshEnv a b hab p hp I t₀ P' base).pos k j α)
  | 0 => by simp [Env.pos]
  | j + 1 => by
    rw [Function.iterate_succ_apply', step_iterate_meshEnv a b hab p hp I t₀ P' base k α j]
    unfold Strand.step
    apply Prod.ext
    · simpa [Nat.add_assoc] using (tick_succ t₀ (k + j)).symm
    · rw [Env.pos_succ]
      unfold Env.move meshEnv
      simp only []
      cases h : base (tick t₀ (k + j)) <;> simp [h]

private lemma alone_of_touch_mixed {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (P' : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) (k m : ℕ) (α : V)
    (hα : α ∉ (meshEnv a b hab p hp I t₀ P' base).H k)
    (hmix : ∀ j < m, (meshEnv a b hab p hp I t₀ P' base).Touch k j α →
      (meshEnv a b hab p hp I t₀ P' base).Mixed (k + j)) :
    Strand.Alone (finRotate (N + 1)) a b P' base (tick t₀ k, α) m := by
  intro j hj y hy
  have hit := step_iterate_meshEnv a b hab p hp I t₀ P' base k α j
  rw [hit] at hy ⊢
  dsimp only at hy ⊢
  set E := meshEnv a b hab p hp I t₀ P' base
  have hpos_not_mem : E.pos k j α ∉ E.H (k + j) := by
    rwa [E.pos_mem]
  have htouch : E.Touch k j α := by
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hM : E.Mixed (k + j) := hmix j hj htouch
  have hy_mem : y ∈ E.H (k + j) := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha_not : E.a (k + j) ∉ E.H (k + j) := by
        change a (tick t₀ (k + j)) ∉ E.H (k + j)
        rwa [← h1]
      rw [h2]
      by_contra hb_not
      exact hM ⟨fun h => (ha_not h).elim, fun h => (hb_not h).elim⟩
    · have hb_not : E.b (k + j) ∉ E.H (k + j) := by
        change b (tick t₀ (k + j)) ∉ E.H (k + j)
        rwa [← h1]
      rw [h2]
      by_contra ha_not
      exact hM ⟨fun h => (ha_not h).elim, fun h => (hb_not h).elim⟩
  intro hfree
  exact (not_mem_meshEnv_H_iff_free a b hab p hp I t₀ P' base (k + j) y).mpr hfree hy_mem

private lemma prob_le_two_mul_walk {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {R : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (D : Finset (Fin d → ℤ)) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ))
    (r₀ : ℕ) {n : ℕ} (hn : n ≤ R) (α : Slots (B := B) Λ) (D₀ : ℝ) :
    (∑ base, P.prob R δ D i F base *
      (if α ∉ (P.env R δ hδ D i F base).H (r₀ * P.Q) ∧
          (∀ j < n * P.Q, (P.env R δ hδ D i F base).Touch (r₀ * P.Q) j α →
            (P.env R δ hδ D i F base).Mixed (r₀ * P.Q + j)) ∧
          D₀ < ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) (n * P.Q) α) - st α‖
        then (1 : ℝ) else 0)) ≤
      2 * ∑ base, Strand.coinWeight (P.rate R δ) base *
        if D₀ < ‖st (((Strand.step (finRotate (P.last R + 1)) (P.ma R) (P.mb R) base)^[n * P.Q]
          (tick (0 : Fin (P.last R + 1)) (r₀ * P.Q), α)).2) - st α‖
        then (1 : ℝ) else 0 := by
  let s := finRotate (P.last R + 1)
  let a := P.ma R
  let b := P.mb R
  let p := P.rate R δ
  let P' := Field.pins (Pattern.inside B Λ D) (0 : Fin (P.last R + 1)) i F
  let z₀ : Fin (P.last R + 1) × Slots (B := B) Λ := (tick (0 : Fin (P.last R + 1)) (r₀ * P.Q), α)
  let m := n * P.Q
  let A : Set (ℕ → Slots (B := B) Λ) := {y | D₀ < ‖st (y m) - st α‖}
  have hm_le : m ≤ P.last R + 1 := by
    rw [P.last_succ hR]
    exact Nat.mul_le_mul_right P.Q hn
  have hm_inj : Set.InjOn (fun j : ℕ => (s ^ j) z₀.1) (Set.Iio m) :=
    (finRotate_injOn z₀.1).mono fun j hj => lt_of_lt_of_le hj hm_le
  have hZ : 0 < ∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) :=
    sum_coinWeight_colorings_pos s a b P' (P.rate_unit R hδ)
  have hstrand :
      (∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) *
          if Strand.Free s a b P' c z₀ ∧ Strand.Alone s a b P' c z₀ m ∧
              Strand.path s a b c z₀ m ∈ A then (1 : ℝ) else 0) ≤
        2 * (∑ c, Strand.coinWeight p c * if Strand.path s a b c z₀ m ∈ A then (1 : ℝ) else 0) *
          ∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) := by
    have hraw := Strand.strand_le_walk s a b (fun _ => P.round.ne _) p (P.rate_unit R hδ)
      P' z₀ m hm_inj A
    have huniv : @Finset.univ (Fin (P.last R + 1) → Bool)
        (@Pi.instFintype (Fin (P.last R + 1)) (fun _ => Bool)
          (fun a b => Classical.propDecidable (a = b)) _ _) =
        Finset.univ := finset_univ_eq _ _
    simpa only [huniv] using hraw
  have hpath_eq : ∀ c, Strand.path s a b c z₀ m m = ((Strand.step s a b c)^[m] z₀).2 := by
    intro c; simp [Strand.path]
  have hterm : ∀ base,
      P.prob R δ D i F base *
        (if α ∉ (P.env R δ hδ D i F base).H (r₀ * P.Q) ∧
            (∀ j < m, (P.env R δ hδ D i F base).Touch (r₀ * P.Q) j α →
              (P.env R δ hδ D i F base).Mixed (r₀ * P.Q + j)) ∧
            D₀ < ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) m α) - st α‖
          then (1 : ℝ) else 0) ≤
      (Strand.coinWeight p base * (Strand.colorings s a b P' base : ℝ) *
        if Strand.Free s a b P' base z₀ ∧ Strand.Alone s a b P' base z₀ m ∧
            Strand.path s a b base z₀ m ∈ A
        then (1 : ℝ) else 0) /
        ∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) := by
    intro base
    have hprob_eq : P.prob R δ D i F base =
        Strand.coinWeight p base * (Strand.colorings s a b P' base : ℝ) /
          ∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) :=
      layerMass_eq_strand s a b P' p base
    rw [hprob_eq, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hZ.le
    have hcw_nonneg : 0 ≤ Strand.coinWeight p base * (Strand.colorings s a b P' base : ℝ) := by
      apply mul_nonneg
      · unfold Strand.coinWeight
        exact Finset.prod_nonneg fun t _ => by
          split_ifs
          · exact (P.rate_unit R hδ t).1
          · linarith [(P.rate_unit R hδ t).2]
      · exact Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_left _ hcw_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨?_, ?_, ?_⟩
      · exact (not_mem_meshEnv_H_iff_free a b (fun _ => P.round.ne _) p (P.rate_unit R hδ)
          (Pattern.inside B Λ D) 0 P' base (r₀ * P.Q) α).mp h1.1
      · exact alone_of_touch_mixed a b (fun _ => P.round.ne _) p (P.rate_unit R hδ)
          (Pattern.inside B Λ D) 0 P' base (r₀ * P.Q) m α h1.1 h1.2.1
      · change D₀ < ‖st (Strand.path s a b base z₀ m m) - st α‖
        rw [hpath_eq base,
          step_iterate_meshEnv a b (fun _ => P.round.ne _) p (P.rate_unit R hδ)
            (Pattern.inside B Λ D) 0 P' base (r₀ * P.Q) α m]
        exact h1.2.2
    · exact zero_le_one
    · exact le_rfl
  calc ∑ base, P.prob R δ D i F base *
        (if α ∉ (P.env R δ hδ D i F base).H (r₀ * P.Q) ∧
            (∀ j < m, (P.env R δ hδ D i F base).Touch (r₀ * P.Q) j α →
              (P.env R δ hδ D i F base).Mixed (r₀ * P.Q + j)) ∧
            D₀ < ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) m α) - st α‖
          then (1 : ℝ) else 0)
      ≤ ∑ base, (Strand.coinWeight p base * (Strand.colorings s a b P' base : ℝ) *
          if Strand.Free s a b P' base z₀ ∧ Strand.Alone s a b P' base z₀ m ∧
              Strand.path s a b base z₀ m ∈ A
          then (1 : ℝ) else 0) /
          ∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) :=
        Finset.sum_le_sum fun base _ => hterm base
    _ = (∑ base, Strand.coinWeight p base * (Strand.colorings s a b P' base : ℝ) *
          if Strand.Free s a b P' base z₀ ∧ Strand.Alone s a b P' base z₀ m ∧
              Strand.path s a b base z₀ m ∈ A
          then (1 : ℝ) else 0) /
          ∑ c, Strand.coinWeight p c * (Strand.colorings s a b P' c : ℝ) :=
        (Finset.sum_div _ _ _).symm
    _ ≤ 2 * ∑ base, Strand.coinWeight p base * if Strand.path s a b base z₀ m ∈ A then 1 else 0 := by
        exact (div_le_iff₀ hZ).mpr hstrand
    _ = 2 * ∑ base, Strand.coinWeight p base *
          if D₀ < ‖st (((Strand.step s a b base)^[m] z₀).2) - st α‖ then (1 : ℝ) else 0 := by
        congr 1
        apply Finset.sum_congr rfl
        intro base _
        congr 1
        simp only [A, Set.mem_setOf_eq, hpath_eq base]

/-! ### Part 2: Stopped walk and exact Markov expectation -/

private def stopStep {T V : Type} (s : Equiv.Perm T) (a b : T → V) (Bset : Set V)
    (c : T → Bool) (z : T × V) : T × V :=
  if z.2 ∈ Bset then Strand.step s a b c z else (s z.1, z.2)

private def stopExp {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V) (p : T → ℝ)
    (Bset : Set V) : T → ℕ → (V → ℝ) → V → ℝ
  | _, 0, F, x => F x
  | t, m + 1, F, x =>
    if x ∈ Bset then
      p t * stopExp s a b p Bset (s t) m F (Equiv.swap (a t) (b t) x) +
      (1 - p t) * stopExp s a b p Bset (s t) m F x
    else F x

private lemma stopStep_fst {T V : Type} (s : Equiv.Perm T) (a b : T → V) (Bset : Set V)
    (c : T → Bool) (z : T × V) : ∀ j : ℕ, ((stopStep s a b Bset c)^[j] z).1 = (s ^ j) z.1
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← stopStep_fst s a b Bset c z j]
    unfold stopStep Strand.step
    split_ifs <;> rfl

private lemma stopStep_iterate_of_not_mem {T V : Type} (s : Equiv.Perm T) (a b : T → V)
    (Bset : Set V) (c : T → Bool) :
    ∀ (m : ℕ) (z : T × V), z.2 ∉ Bset → ((stopStep s a b Bset c)^[m] z).2 = z.2
  | 0, _, _ => rfl
  | m + 1, z, hz => by
    rw [Function.iterate_succ_apply]
    have hstep : stopStep s a b Bset c z = (s z.1, z.2) := by
      unfold stopStep
      rw [if_neg hz]
    rw [hstep]
    exact stopStep_iterate_of_not_mem s a b Bset c m (s z.1, z.2) hz

private lemma stopStep_exit_of_step_exit {T V : Type} (s : Equiv.Perm T) (a b : T → V)
    (Bset : Set V) (c : T → Bool) :
    ∀ (m : ℕ) (z : T × V), ((Strand.step s a b c)^[m] z).2 ∉ Bset →
      ((stopStep s a b Bset c)^[m] z).2 ∉ Bset
  | 0, _, hz => hz
  | m + 1, z, hz => by
    by_cases hB : z.2 ∈ Bset
    · rw [Function.iterate_succ_apply] at hz ⊢
      have hstep : stopStep s a b Bset c z = Strand.step s a b c z := by
        unfold stopStep
        rw [if_pos hB]
      rw [hstep]
      exact stopStep_exit_of_step_exit s a b Bset c m (Strand.step s a b c z) hz
    · rw [stopStep_iterate_of_not_mem s a b Bset c (m + 1) z hB]
      exact hB

private lemma stopStep_iterate_congr {T V : Type} (s : Equiv.Perm T) (a b : T → V)
    (Bset : Set V) (c c' : T → Bool) (t : T) (x : V) :
    ∀ (m : ℕ), (∀ j < m, c' ((s ^ j) t) = c ((s ^ j) t)) →
      (stopStep s a b Bset c')^[m] (t, x) = (stopStep s a b Bset c)^[m] (t, x)
  | 0, _ => rfl
  | m + 1, hc => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      stopStep_iterate_congr s a b Bset c c' t x m (fun j hj => hc j (Nat.lt_succ_of_lt hj))]
    have hfst : ((stopStep s a b Bset c)^[m] (t, x)).1 = (s ^ m) t :=
      stopStep_fst s a b Bset c (t, x) m
    set w := (stopStep s a b Bset c)^[m] (t, x)
    unfold stopStep Strand.step
    rw [hfst, hc m (Nat.lt_succ_self m)]

private lemma sum_coinWeight_split {T : Type} [Fintype T] [DecidableEq T] (p : T → ℝ) (t : T)
    (g : Bool → (T → Bool) → ℝ) (hg : ∀ b c b', g b (Function.update c t b') = g b c) :
    ∑ c : T → Bool, Strand.coinWeight p c * g (c t) c =
      p t * (∑ c : T → Bool, Strand.coinWeight p c * g true c) +
      (1 - p t) * (∑ c : T → Bool, Strand.coinWeight p c * g false c) := by
  let rest : (T → Bool) → ℝ := fun c => ∏ u ∈ Finset.univ.erase t, if c u then p u else 1 - p u
  have hcw : ∀ c, Strand.coinWeight p c = (if c t then p t else 1 - p t) * rest c := fun c =>
    (Finset.mul_prod_erase Finset.univ (fun u => if c u then p u else 1 - p u) (Finset.mem_univ t)).symm
  have hrest : ∀ c b', rest (Function.update c t b') = rest c := by
    intro c b'
    apply Finset.prod_congr rfl
    intro u hu
    simp [Finset.ne_of_mem_erase hu]
  let flip : (T → Bool) → (T → Bool) := fun c => Function.update c t (!c t)
  have hflip_inv : Function.Involutive flip := by
    intro c
    ext u
    by_cases hu : u = t
    · subst hu; simp [flip]
    · simp [flip, hu]
  have hhalf : ∀ h : (T → Bool) → ℝ, (∀ c b', h (Function.update c t b') = h c) →
      ∑ c : T → Bool, (if c t = false then rest c * h c else 0) =
      ∑ c : T → Bool, (if c t = true then rest c * h c else 0) := by
    intro h hh
    refine Fintype.sum_equiv (Equiv.ofBijective flip hflip_inv.bijective) _ _ fun c => ?_
    change (if c t = false then rest c * h c else 0) =
      if flip c t = true then rest (flip c) * h (flip c) else 0
    rw [hrest c (!c t), hh c (!c t)]
    cases hc : c t <;> simp [flip, hc]
  have htotal : ∀ h : (T → Bool) → ℝ, (∀ c b', h (Function.update c t b') = h c) →
      ∑ c : T → Bool, Strand.coinWeight p c * h c =
      ∑ c : T → Bool, (if c t = true then rest c * h c else 0) := by
    intro h hh
    have hsplit : ∀ c : T → Bool, Strand.coinWeight p c * h c =
        p t * (if c t = true then rest c * h c else 0) +
        (1 - p t) * (if c t = false then rest c * h c else 0) := by
      intro c
      rw [hcw c]
      cases hc : c t <;> simp [hc] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hhalf h hh]
    ring
  rw [htotal (g true) (hg true), htotal (g false) (hg false)]
  have hsplit : ∀ c : T → Bool, Strand.coinWeight p c * g (c t) c =
      p t * (if c t = true then rest c * g true c else 0) +
      (1 - p t) * (if c t = false then rest c * g false c else 0) := by
    intro c
    rw [hcw c]
    cases hc : c t <;> simp [hc] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hhalf (g false) (hg false)]

private lemma sum_coinWeight_stopStep {T V : Type} [Fintype T] [DecidableEq T]
    [Fintype V] [DecidableEq V]
    (s : Equiv.Perm T) (a b : T → V) (p : T → ℝ) (Bset : Set V)
    (F : V → ℝ) :
    ∀ (m : ℕ) (t : T) (x : V), Set.InjOn (fun j : ℕ => (s ^ j) t) (Set.Iio m) →
      ∑ c : T → Bool, Strand.coinWeight p c * F (((stopStep s a b Bset c)^[m] (t, x)).2) =
        stopExp s a b p Bset t m F x
  | 0, t, x, _ => by
    simp [stopExp, ← Finset.sum_mul, sum_coinWeight_eq_one]
  | m + 1, t, x, hm => by
    simp only [stopExp]
    by_cases hB : x ∈ Bset
    · rw [if_pos hB]
      let g : Bool → (T → Bool) → ℝ := fun b₀ c =>
        F (((stopStep s a b Bset c)^[m]
          (s t, match b₀ with | true => Equiv.swap (a t) (b t) x | false => x)).2)
      have hstep_eq : ∀ c : T → Bool,
          F (((stopStep s a b Bset c)^[m + 1] (t, x)).2) = g (c t) c := by
        intro c
        rw [Function.iterate_succ_apply]
        cases hc : c t
        · simp [g, stopStep, Strand.step, hB, hc]
        · simp only [g, stopStep, Strand.step, if_pos hB, hc, ite_true]
          have hsw : @Equiv.swap V (Classical.decEq V) (a t) (b t) x = Equiv.swap (a t) (b t) x :=
            swap_decEq_congr _ _ _ _ _
          rw [hsw]
      simp_rw [hstep_eq]
      have hg : ∀ b₀ c b', g b₀ (Function.update c t b') = g b₀ c := by
        intro b₀ c b'
        dsimp only [g]
        congr 2
        apply stopStep_iterate_congr
        intro j hj
        have hne : (s ^ j) (s t) ≠ t := by
          have heq : (s ^ j) (s t) = (s ^ (j + 1)) t := by
            rw [pow_succ, Equiv.Perm.mul_apply]
          rw [heq]
          intro hcontra
          have h0 : (s ^ (j + 1)) t = (s ^ 0) t := by simpa using hcontra
          have := hm (show j + 1 ∈ Set.Iio (m + 1) by simp; omega)
            (show 0 ∈ Set.Iio (m + 1) by simp) h0
          omega
        simp [hne]
      rw [sum_coinWeight_split p t g hg]
      have hm' : Set.InjOn (fun j : ℕ => (s ^ j) (s t)) (Set.Iio m) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : (s ^ (j₁ + 1)) t = (s ^ (j₂ + 1)) t := by
          simpa [pow_succ, Equiv.Perm.mul_apply] using heq
        have := hm (show j₁ + 1 ∈ Set.Iio (m + 1) by simp at hj₁ ⊢; omega)
          (show j₂ + 1 ∈ Set.Iio (m + 1) by simp at hj₂ ⊢; omega) h1
        omega
      dsimp only [g]
      rw [sum_coinWeight_stopStep s a b p Bset F m (s t) (Equiv.swap (a t) (b t) x) hm',
        sum_coinWeight_stopStep s a b p Bset F m (s t) x hm']
    · rw [if_neg hB]
      have hconst : ∀ c : T → Bool, ((stopStep s a b Bset c)^[m + 1] (t, x)).2 = x := fun c =>
        stopStep_iterate_of_not_mem s a b Bset c (m + 1) (t, x) hB
      simp_rw [hconst]
      rw [← Finset.sum_mul, sum_coinWeight_eq_one, one_mul]

private lemma stopExp_of_not_mem {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V)
    (p : T → ℝ) (Bset : Set V) (F : V → ℝ) :
    ∀ (m : ℕ) (t : T) (x : V), x ∉ Bset → stopExp s a b p Bset t m F x = F x
  | 0, _, _, _ => rfl
  | _ + 1, _, _, hx => by simp only [stopExp, if_neg hx]

private lemma stopExp_add {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V)
    (p : T → ℝ) (Bset : Set V) (F : V → ℝ) :
    ∀ (m₁ m₂ : ℕ) (t : T) (x : V),
      stopExp s a b p Bset t (m₁ + m₂) F x =
        stopExp s a b p Bset t m₁ (stopExp s a b p Bset ((s ^ m₁) t) m₂ F) x
  | 0, m₂, t, x => by simp [stopExp]
  | m₁ + 1, m₂, t, x => by
    rw [Nat.succ_add]
    simp only [stopExp]
    by_cases hx : x ∈ Bset
    · rw [if_pos hx, if_pos hx,
        stopExp_add s a b p Bset F m₁ m₂ (s t) (Equiv.swap (a t) (b t) x),
        stopExp_add s a b p Bset F m₁ m₂ (s t) x]
      have hs : (s ^ m₁) (s t) = (s ^ (m₁ + 1)) t := by rw [pow_succ, Equiv.Perm.mul_apply]
      rw [hs]
    · rw [if_neg hx, if_neg hx, stopExp_of_not_mem s a b p Bset F m₂ _ x hx]

private lemma stopExp_mono {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V)
    {p : T → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (Bset : Set V) {F₁ F₂ : V → ℝ}
    (hF : ∀ x, F₁ x ≤ F₂ x) :
    ∀ (m : ℕ) (t : T) (x : V), stopExp s a b p Bset t m F₁ x ≤ stopExp s a b p Bset t m F₂ x
  | 0, _, x => hF x
  | m + 1, t, x => by
    simp only [stopExp]
    split_ifs
    · have h1 := stopExp_mono s a b hp Bset hF m (s t) (Equiv.swap (a t) (b t) x)
      have h2 := stopExp_mono s a b hp Bset hF m (s t) x
      have hp0 := (hp t).1
      have hp1 : 0 ≤ 1 - p t := by linarith [(hp t).2]
      nlinarith
    · exact hF x

private lemma stopExp_const_mul {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V)
    (p : T → ℝ) (Bset : Set V) (c : ℝ) (F : V → ℝ) :
    ∀ (m : ℕ) (t : T) (x : V),
      stopExp s a b p Bset t m (fun y => c * F y) x = c * stopExp s a b p Bset t m F x
  | 0, _, _ => rfl
  | m + 1, t, x => by
    simp only [stopExp]
    split_ifs
    · rw [stopExp_const_mul s a b p Bset c F m (s t) (Equiv.swap (a t) (b t) x),
        stopExp_const_mul s a b p Bset c F m (s t) x]
      ring
    · rfl

private lemma stopExp_rounds {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V)
    {p : T → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (Bset : Set V) (Q : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (F : V → ℝ) :
    ∀ (n : ℕ) (t : T),
      (∀ r < n, ∀ x, stopExp s a b p Bset ((s ^ (r * Q)) t) Q F x ≤ M * F x) →
      ∀ x, stopExp s a b p Bset t (n * Q) F x ≤ M ^ n * F x
  | 0, t, _, x => by simp [stopExp]
  | n + 1, t, hround, x => by
    rw [Nat.succ_mul, stopExp_add]
    have hlast : ∀ y, stopExp s a b p Bset ((s ^ (n * Q)) t) Q F y ≤ M * F y :=
      hround n (Nat.lt_succ_self n)
    have h1 : stopExp s a b p Bset t (n * Q) (stopExp s a b p Bset ((s ^ (n * Q)) t) Q F) x ≤
        stopExp s a b p Bset t (n * Q) (fun y => M * F y) x :=
      stopExp_mono s a b hp Bset hlast (n * Q) t x
    rw [stopExp_const_mul] at h1
    have h2 := stopExp_rounds s a b hp Bset Q M hM F n t
      (fun r hr => hround r (Nat.lt_succ_of_lt hr)) x
    calc stopExp s a b p Bset t (n * Q) (stopExp s a b p Bset ((s ^ (n * Q)) t) Q F) x
        ≤ M * stopExp s a b p Bset t (n * Q) F x := h1
      _ ≤ M * (M ^ n * F x) := mul_le_mul_of_nonneg_left h2 hM
      _ = M ^ (n + 1) * F x := by rw [pow_succ']; ring

private lemma stopExp_invariant {T V : Type} [DecidableEq V] (s : Equiv.Perm T) (a b : T → V)
    (p : T → ℝ) (Bset : Set V) (F : V → ℝ) :
    ∀ (m : ℕ) (t : T),
      (∀ j < m, ∀ x, F (Equiv.swap (a ((s ^ j) t)) (b ((s ^ j) t)) x) = F x) →
      ∀ x, stopExp s a b p Bset t m F x = F x
  | 0, _, _, _ => rfl
  | m + 1, t, hinv, x => by
    simp only [stopExp]
    split_ifs
    · have hinv' : ∀ j < m, ∀ y,
          F (Equiv.swap (a ((s ^ j) (s t))) (b ((s ^ j) (s t))) y) = F y := by
        intro j hj y
        have hs : (s ^ j) (s t) = (s ^ (j + 1)) t := by rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hs]
        exact hinv (j + 1) (Nat.succ_lt_succ hj) y
      rw [stopExp_invariant s a b p Bset F m (s t) hinv',
        stopExp_invariant s a b p Bset F m (s t) hinv']
      have h0 : F (Equiv.swap (a t) (b t) x) = F x := by
        simpa using hinv 0 (Nat.zero_lt_succ m) x
      rw [h0]
      ring
    · rfl

/-! ### Part 3: One-round exponential martingale bound -/

private lemma zero_not_mem_support {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) (α : Slots (B := B) Λ) :
    (0 : Fin d → ℤ) ∉ C.support := by
  intro h0
  have hdiff : α.1.val - α.1.val ∈ C.support := by simpa using h0
  obtain ⟨i, ⟨_, hi⟩, _⟩ := P.round.once α α hdiff
  rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact P.round.ne i (ha.trans hb.symm)
  · exact P.round.ne i (ha.trans hb.symm)

private lemma pattern_layer_eq {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {R : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (r i : ℕ) (hi : i < P.Q) :
    P.ma R (tick (0 : Fin (P.last R + 1)) (r * P.Q + i)) = P.a i ∧
    P.mb R (tick (0 : Fin (P.last R + 1)) (r * P.Q + i)) = P.b i ∧
    P.rate R δ (tick (0 : Fin (P.last R + 1)) (r * P.Q + i)) =
      δ * P.w i / 2 + if r % R = R - 1 then P.σ i else 0 :=
  P.env_follows hδ ∅ (P.a 0) ∅ (fun _ => false) hR (r + 1) r (Nat.lt_succ_self r) i hi

private lemma pattern_bond_kind {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) {j : ℕ} (hj : j < P.q) :
    (P.b j).1.val - (P.a j).1.val ∈ C.support ∧
      P.w j = C.J ((P.b j).1.val - (P.a j).1.val) / C.wSite ∧ P.σ j = 0 := by
  have hjQ : j < P.Q := lt_of_lt_of_le hj P.le
  have hne : (P.a j).1 ≠ (P.b j).1 := (P.first j hjQ).mp hj
  rcases P.round.kind j hjQ with h1 | h2
  · exact h1
  · exact (hne h2.1).elim

private lemma pattern_bond_swap_mem {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) {j : ℕ} (hj : j < P.q)
    {z : Slots (B := B) Λ} (hz : P.a j = z ∨ P.b j = z) :
    st (Equiv.swap (P.a j) (P.b j) z) - st z ∈ C.support ∧
      P.w j = C.J (st (Equiv.swap (P.a j) (P.b j) z) - st z) / C.wSite := by
  obtain ⟨hsupp, hw, _⟩ := pattern_bond_kind P hj
  rcases hz with ha | hb
  · rw [← ha, Equiv.swap_apply_left]
    exact ⟨hsupp, hw⟩
  · rw [← hb, Equiv.swap_apply_right]
    have hneg : st (P.a j) - st (P.b j) = -((P.b j).1.val - (P.a j).1.val) := by abel
    rw [hneg]
    exact ⟨coupling_support_neg C hsupp, by rw [coupling_J_neg C hsupp, hw]⟩

private lemma bond_degree_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) (x : Slots (B := B) Λ) :
    ((Finset.range P.q).filter fun j => P.a j = x ∨ P.b j = x).card ≤
      2 * C.support.card * Fintype.card B := by
  let S₁ := (Finset.range P.q).filter fun j => P.a j = x
  let S₂ := (Finset.range P.q).filter fun j => P.b j = x
  have hsub : ((Finset.range P.q).filter fun j => P.a j = x ∨ P.b j = x) ⊆ S₁ ∪ S₂ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union, S₁, S₂] at hj ⊢
    rcases hj.2 with h | h
    · exact Or.inl ⟨hj.1, h⟩
    · exact Or.inr ⟨hj.1, h⟩
  have h1 : S₁.card ≤ C.support.card * Fintype.card B := by
    have hcard : (C.support ×ˢ (Finset.univ : Finset B)).card = C.support.card * Fintype.card B := by
      simp [Finset.card_product]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun j => (st (P.b j) - st x, (P.b j).2)) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S₁] at hj
      have hsupp := (pattern_bond_kind P hj.1).1
      rw [hj.2] at hsupp
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hsupp, Finset.mem_univ _⟩)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S₁] at hj₁ hj₂
      simp only [Prod.mk.injEq] at heq
      have hsite : (P.b j₁).1 = (P.b j₂).1 := Subtype.ext (sub_left_inj.mp heq.1)
      have hb : P.b j₁ = P.b j₂ := Prod.ext hsite heq.2
      have hsupp := (pattern_bond_kind P hj₁.1).1
      rw [hj₁.2] at hsupp
      obtain ⟨_, _, huniq⟩ := P.round.once x (P.b j₁) hsupp
      have h₁ := huniq j₁ ⟨lt_of_lt_of_le hj₁.1 P.le, Or.inl ⟨hj₁.2, rfl⟩⟩
      have h₂ := huniq j₂ ⟨lt_of_lt_of_le hj₂.1 P.le, Or.inl ⟨hj₂.2, hb.symm⟩⟩
      exact h₁.trans h₂.symm
  have h2 : S₂.card ≤ C.support.card * Fintype.card B := by
    have hcard : (C.support ×ˢ (Finset.univ : Finset B)).card = C.support.card * Fintype.card B := by
      simp [Finset.card_product]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun j => (st x - st (P.a j), (P.a j).2)) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S₂] at hj
      have hsupp := (pattern_bond_kind P hj.1).1
      rw [hj.2] at hsupp
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hsupp, Finset.mem_univ _⟩)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S₂] at hj₁ hj₂
      simp only [Prod.mk.injEq] at heq
      have hsite : (P.a j₁).1 = (P.a j₂).1 := Subtype.ext (sub_right_inj.mp heq.1)
      have ha : P.a j₁ = P.a j₂ := Prod.ext hsite heq.2
      have hsupp := (pattern_bond_kind P hj₁.1).1
      rw [hj₁.2] at hsupp
      obtain ⟨_, _, huniq⟩ := P.round.once (P.a j₁) x hsupp
      have h₁ := huniq j₁ ⟨lt_of_lt_of_le hj₁.1 P.le, Or.inl ⟨rfl, hj₁.2⟩⟩
      have h₂ := huniq j₂ ⟨lt_of_lt_of_le hj₂.1 P.le, Or.inl ⟨ha.symm, hj₂.2⟩⟩
      exact h₁.trans h₂.symm
  calc ((Finset.range P.q).filter fun j => P.a j = x ∨ P.b j = x).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ C.support.card * Fintype.card B + C.support.card * Fintype.card B := Nat.add_le_add h1 h2
    _ = 2 * C.support.card * Fintype.card B := by ring

private def expFn {B : Type} {Λ : Finset (Fin d → ℤ)} (α : Slots (B := B) Λ)
    (k : Fin d) (ε θ : ℝ) (x : Slots (B := B) Λ) : ℝ :=
  Real.exp (θ * ε * ((st x k - st α k : ℤ) : ℝ))

private lemma expFn_pos {B : Type} {Λ : Finset (Fin d → ℤ)} (α : Slots (B := B) Λ)
    (k : Fin d) (ε θ : ℝ) (x : Slots (B := B) Λ) : 0 < expFn α k ε θ x :=
  Real.exp_pos _

private lemma expFn_self {B : Type} {Λ : Finset (Fin d → ℤ)} (α : Slots (B := B) Λ)
    (k : Fin d) (ε θ : ℝ) : expFn α k ε θ α = 1 := by
  simp [expFn]

private lemma expFn_ratio {B : Type} {Λ : Finset (Fin d → ℤ)} (α : Slots (B := B) Λ)
    (k : Fin d) (ε θ : ℝ) (x y : Slots (B := B) Λ) :
    expFn α k ε θ y = Real.exp (θ * ε * ((st y k - st x k : ℤ) : ℝ)) * expFn α k ε θ x := by
  unfold expFn
  rw [← Real.exp_add]
  congr 1
  have hcast : ((st y k - st α k : ℤ) : ℝ) =
      ((st y k - st x k : ℤ) : ℝ) + ((st x k - st α k : ℤ) : ℝ) := by
    push_cast; ring
  rw [hcast]; ring

private lemma expFn_step_bounds {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    (α : Slots (B := B) Λ) (k : Fin d) {ε θ : ℝ} (hε : |ε| = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {j : ℕ} (hj : j < P.q) {z : Slots (B := B) Λ} (hz : P.a j = z ∨ P.b j = z) :
    expFn α k ε θ (Equiv.swap (P.a j) (P.b j) z) ≤ Real.exp (C.range : ℝ) * expFn α k ε θ z ∧
    |expFn α k ε θ (Equiv.swap (P.a j) (P.b j) z) - expFn α k ε θ z| ≤
      (C.range : ℝ) * Real.exp (C.range : ℝ) * θ * expFn α k ε θ z := by
  let y := Equiv.swap (P.a j) (P.b j) z
  have hsupp : st y - st z ∈ C.support := (pattern_bond_swap_mem P hj hz).1
  have hcoord : |((st y k - st z k : ℤ) : ℝ)| ≤ (C.range : ℝ) := by
    have h1 : ‖(st y - st z) k‖ ≤ ‖st y - st z‖ := norm_le_pi_norm (st y - st z) k
    rw [Pi.sub_apply, Int.norm_eq_abs] at h1
    exact le_trans h1 (coupling_range_bound C hsupp)
  let u := θ * ε * ((st y k - st z k : ℤ) : ℝ)
  have hu : |u| ≤ (C.range : ℝ) * θ := by
    dsimp only [u]
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0, hε, mul_one]
    nlinarith
  have hur : |u| ≤ (C.range : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) C.range]
  have hratio : expFn α k ε θ y = Real.exp u * expFn α k ε θ z := expFn_ratio α k ε θ z y
  have hfpos := (expFn_pos α k ε θ z).le
  refine ⟨?_, ?_⟩
  · rw [hratio]
    apply mul_le_mul_of_nonneg_right _ hfpos
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self u) hur)
  · rw [hratio]
    have hfactor : Real.exp u * expFn α k ε θ z - expFn α k ε θ z =
        (Real.exp u - 1) * expFn α k ε θ z := by ring
    rw [hfactor, abs_mul, abs_of_nonneg hfpos]
    apply mul_le_mul_of_nonneg_right _ hfpos
    calc |Real.exp u - 1|
        ≤ |u| * Real.exp |u| := exp_sub_one_abs_le u
      _ ≤ ((C.range : ℝ) * θ) * Real.exp (C.range : ℝ) :=
          mul_le_mul hu (Real.exp_le_exp.mpr hur) (Real.exp_pos _).le (by positivity)
      _ = (C.range : ℝ) * Real.exp (C.range : ℝ) * θ := by ring

private lemma ico_insert_eq {i q : ℕ} (hi : i < q) :
    Finset.Ico i q = insert i (Finset.Ico (i + 1) q) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

private lemma ico_filter_card_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) (a : ℕ) (z : Slots (B := B) Λ) :
    ((Finset.Ico a P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card ≤
      2 * C.support.card * Fintype.card B := by
  refine le_trans (Finset.card_le_card ?_) (bond_degree_le P z)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
  exact ⟨hj.1.2, hj.2⟩

private lemma bond_first_order {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {R : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (α : Slots (B := B) Λ) (D₀ : ℝ) (k : Fin d) {ε θ : ℝ}
    (hε : |ε| = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ) * δ ≤ 1 / 2)
    (r : ℕ) :
    ∀ m ≤ P.q, ∀ z : Slots (B := B) Λ,
      |stopExp (finRotate (P.last R + 1)) (P.ma R) (P.mb R) (P.rate R δ)
          {x | ‖st x - st α‖ ≤ D₀}
          ((finRotate (P.last R + 1) ^ (P.q - m)) (tick (0 : Fin (P.last R + 1)) (r * P.Q)))
          m (expFn α k ε θ) z - expFn α k ε θ z| ≤
        (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
          (((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
          θ * δ * expFn α k ε θ z := by
  have hδ0 : 0 ≤ δ := hδ.1
  let s := finRotate (P.last R + 1)
  let Bset : Set (Slots (B := B) Λ) := {x | ‖st x - st α‖ ≤ D₀}
  let t_r := tick (0 : Fin (P.last R + 1)) (r * P.Q)
  let f := expFn α k ε θ
  let rA : ℝ := (C.range : ℝ)
  let M_step : ℝ := Real.exp rA
  let g : ℕ := 2 * C.support.card * Fintype.card B
  let C₁ : ℝ := 2 * rA * M_step
  have hC₁ : 0 ≤ C₁ := by positivity
  have hsmall' : (g : ℝ) * M_step * δ ≤ 1 / 2 := hsmall
  intro m
  induction m with
  | zero =>
    intro _ z
    simp [stopExp]
  | succ m ih =>
    intro hm z
    let i := P.q - (m + 1)
    have hi : i < P.q := by omega
    have hsub : P.q - m = i + 1 := by omega
    have hm' : m ≤ P.q := by omega
    have hs : s ((s ^ i) t_r) = (s ^ (P.q - m)) t_r := by
      rw [hsub, pow_succ', Equiv.Perm.mul_apply]
    have htick : (s ^ i) t_r = tick (0 : Fin (P.last R + 1)) (r * P.Q + i) :=
      finRotate_pow_tick 0 (r * P.Q) i
    have hlay := pattern_layer_eq P hR hδ r i (lt_of_lt_of_le hi P.le)
    have hσ0 : P.σ i = 0 := (pattern_bond_kind P hi).2.2
    have ha_eq : P.ma R ((s ^ i) t_r) = P.a i := by rw [htick]; exact hlay.1
    have hb_eq : P.mb R ((s ^ i) t_r) = P.b i := by rw [htick]; exact hlay.2.1
    have hp_eq : P.rate R δ ((s ^ i) t_r) = δ * P.w i / 2 := by
      rw [htick, hlay.2.2, hσ0]; simp
    have hw := P.w_unit (lt_of_lt_of_le hi P.le)
    let pi := δ * P.w i / 2
    have hpi_nonneg : 0 ≤ pi := by dsimp only [pi]; nlinarith [hδ.1, hw.1]
    have hpi_le_δ : pi ≤ δ := by dsimp only [pi]; nlinarith [hδ.1, hw.2]
    have hpi_le_one : pi ≤ 1 := by dsimp only [pi]; nlinarith [hδ.1, hδ.2, hw.2]
    change |stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ i) t_r) (m + 1) f z - f z| ≤ _
    simp only [stopExp]
    by_cases hzB : z ∈ Bset
    · rw [if_pos hzB, hs, ha_eq, hb_eq, hp_eq]
      set h_m : Slots (B := B) Λ → ℝ :=
        fun w => stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ (P.q - m)) t_r) m f w
      let y := Equiv.swap (P.a i) (P.b i) z
      have hico : Finset.Ico i P.q = insert i (Finset.Ico (P.q - m) P.q) := by
        rw [hsub]; exact ico_insert_eq hi
      have hi_not_mem : i ∉ Finset.Ico (P.q - m) P.q := by
        simp only [Finset.mem_Ico]; omega
      by_cases hz : P.a i = z ∨ P.b i = z
      · have hcard : ((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card =
            ((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card + 1 := by
          rw [hico, Finset.filter_insert, if_pos hz, Finset.card_insert_of_notMem]
          intro hmem
          exact hi_not_mem (Finset.mem_filter.mp hmem).1
        have hdecomp : pi * h_m y + (1 - pi) * h_m z - f z =
            (1 - pi) * (h_m z - f z) + pi * (h_m y - f y) + pi * (f y - f z) := by ring
        have hstep := expFn_step_bounds P α k hε hθ0 hθ1 hi hz
        have hih_z := ih hm' z
        have hih_y := ih hm' y
        have hdeg_y : (((Finset.Ico (P.q - m) P.q).filter
            (fun j => P.a j = y ∨ P.b j = y)).card : ℝ) ≤ (g : ℝ) := by
          exact_mod_cast ico_filter_card_le P (P.q - m) y
        have hfz : 0 ≤ f z := (expFn_pos α k ε θ z).le
        have hfy : 0 ≤ f y := (expFn_pos α k ε θ y).le
        have ht1 : |(1 - pi) * (h_m z - f z)| ≤
            C₁ * (((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
              θ * δ * f z := by
          rw [abs_mul, abs_of_nonneg (by linarith [hpi_le_one] : 0 ≤ 1 - pi)]
          have h1 : 1 - pi ≤ 1 := by linarith [hpi_nonneg]
          calc (1 - pi) * |h_m z - f z|
              ≤ 1 * |h_m z - f z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = |h_m z - f z| := one_mul _
            _ ≤ _ := hih_z
        have ht2 : |pi * (h_m y - f y)| ≤ (C₁ / 2) * θ * δ * f z := by
          rw [abs_mul, abs_of_nonneg hpi_nonneg]
          have hy_le : |h_m y - f y| ≤ C₁ * (g : ℝ) * θ * δ * (M_step * f z) := by
            calc |h_m y - f y|
                ≤ C₁ * (((Finset.Ico (P.q - m) P.q).filter
                    (fun j => P.a j = y ∨ P.b j = y)).card : ℝ) * θ * δ * f y := hih_y
              _ = (((Finset.Ico (P.q - m) P.q).filter
                    (fun j => P.a j = y ∨ P.b j = y)).card : ℝ) * (C₁ * θ * δ * f y) := by ring
              _ ≤ (g : ℝ) * (C₁ * θ * δ * f y) :=
                  mul_le_mul_of_nonneg_right hdeg_y (by positivity)
              _ = C₁ * (g : ℝ) * θ * δ * f y := by ring
              _ ≤ C₁ * (g : ℝ) * θ * δ * (M_step * f z) :=
                  mul_le_mul_of_nonneg_left hstep.1 (by positivity)
          have hnonneg : 0 ≤ C₁ * θ * δ * f z := by positivity
          calc pi * |h_m y - f y|
              ≤ δ * (C₁ * (g : ℝ) * θ * δ * (M_step * f z)) :=
                mul_le_mul hpi_le_δ hy_le (abs_nonneg _) hδ0
            _ = ((g : ℝ) * M_step * δ) * (C₁ * θ * δ * f z) := by ring
            _ ≤ (1 / 2) * (C₁ * θ * δ * f z) := mul_le_mul_of_nonneg_right hsmall' hnonneg
            _ = (C₁ / 2) * θ * δ * f z := by ring
        have ht3 : |pi * (f y - f z)| ≤ (C₁ / 2) * θ * δ * f z := by
          rw [abs_mul, abs_of_nonneg hpi_nonneg]
          calc pi * |f y - f z|
              ≤ δ * (rA * M_step * θ * f z) :=
                mul_le_mul hpi_le_δ hstep.2 (abs_nonneg _) hδ0
            _ = (C₁ / 2) * θ * δ * f z := by dsimp only [C₁]; ring
        have htri : |pi * h_m y + (1 - pi) * h_m z - f z| ≤
            |(1 - pi) * (h_m z - f z)| + |pi * (h_m y - f y)| + |pi * (f y - f z)| := by
          rw [hdecomp]
          calc |(1 - pi) * (h_m z - f z) + pi * (h_m y - f y) + pi * (f y - f z)|
              ≤ |(1 - pi) * (h_m z - f z) + pi * (h_m y - f y)| + |pi * (f y - f z)| :=
                abs_add_le _ _
            _ ≤ |(1 - pi) * (h_m z - f z)| + |pi * (h_m y - f y)| + |pi * (f y - f z)| := by
                linarith [abs_add_le ((1 - pi) * (h_m z - f z)) (pi * (h_m y - f y))]
        change |pi * h_m y + (1 - pi) * h_m z - f z| ≤
          C₁ * (((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
            θ * δ * f z
        have hrhs : C₁ * ((((Finset.Ico (P.q - m) P.q).filter
              (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) + 1) * θ * δ * f z =
            C₁ * (((Finset.Ico (P.q - m) P.q).filter
              (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) * θ * δ * f z +
            (C₁ / 2) * θ * δ * f z + (C₁ / 2) * θ * δ * f z := by ring
        rw [hcard, Nat.cast_add, Nat.cast_one, hrhs]
        linarith
      · have hy_eq : y = z := by
          dsimp only [y]
          push_neg at hz
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.1) (Ne.symm hz.2)
        have hcard : ((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card =
            ((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card := by
          rw [hico, Finset.filter_insert, if_neg hz]
        change |pi * h_m y + (1 - pi) * h_m z - f z| ≤
          C₁ * (((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
            θ * δ * f z
        rw [hy_eq, hcard]
        have hsimp : pi * h_m z + (1 - pi) * h_m z - f z = h_m z - f z := by ring
        rw [hsimp]
        exact ih hm' z
    · rw [if_neg hzB, sub_self, abs_zero]
      have hfpos := (expFn_pos α k ε θ z).le
      positivity

private def bondTailSum {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    (δ : ℝ) (Bset : Set (Slots (B := B) Λ)) (f : Slots (B := B) Λ → ℝ)
    (m : ℕ) (z : Slots (B := B) Λ) : ℝ :=
  if z ∈ Bset then
    ∑ j ∈ (Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z),
      (δ * P.w j / 2) * (f (Equiv.swap (P.a j) (P.b j) z) - f z)
  else 0

private lemma bond_second_order {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {R : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (α : Slots (B := B) Λ) (D₀ : ℝ) (k : Fin d) {ε θ : ℝ}
    (hε : |ε| = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ) * δ ≤ 1 / 2)
    (r : ℕ) :
    ∀ m ≤ P.q, ∀ z : Slots (B := B) Λ,
      |stopExp (finRotate (P.last R + 1)) (P.ma R) (P.mb R) (P.rate R δ)
          {x | ‖st x - st α‖ ≤ D₀}
          ((finRotate (P.last R + 1) ^ (P.q - m)) (tick (0 : Fin (P.last R + 1)) (r * P.Q)))
          m (expFn α k ε θ) z - expFn α k ε θ z -
          bondTailSum P δ {x | ‖st x - st α‖ ≤ D₀} (expFn α k ε θ) m z| ≤
        (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
          ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ)) *
          (((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
          θ * δ ^ 2 * expFn α k ε θ z := by
  have hδ0 : 0 ≤ δ := hδ.1
  let s := finRotate (P.last R + 1)
  let Bset : Set (Slots (B := B) Λ) := {x | ‖st x - st α‖ ≤ D₀}
  let t_r := tick (0 : Fin (P.last R + 1)) (r * P.Q)
  let f := expFn α k ε θ
  let rA : ℝ := (C.range : ℝ)
  let M_step : ℝ := Real.exp rA
  let g : ℕ := 2 * C.support.card * Fintype.card B
  let C₁ : ℝ := 2 * rA * M_step
  have hC₁ : 0 ≤ C₁ := by positivity
  have hM1 : 1 ≤ M_step := Real.one_le_exp (Nat.cast_nonneg C.range)
  intro m
  induction m with
  | zero =>
    intro _ z
    simp [stopExp, bondTailSum]
  | succ m ih =>
    intro hm z
    let i := P.q - (m + 1)
    have hi : i < P.q := by omega
    have hsub : P.q - m = i + 1 := by omega
    have hm' : m ≤ P.q := by omega
    have hs : s ((s ^ i) t_r) = (s ^ (P.q - m)) t_r := by
      rw [hsub, pow_succ', Equiv.Perm.mul_apply]
    have htick : (s ^ i) t_r = tick (0 : Fin (P.last R + 1)) (r * P.Q + i) :=
      finRotate_pow_tick 0 (r * P.Q) i
    have hlay := pattern_layer_eq P hR hδ r i (lt_of_lt_of_le hi P.le)
    have hσ0 : P.σ i = 0 := (pattern_bond_kind P hi).2.2
    have ha_eq : P.ma R ((s ^ i) t_r) = P.a i := by rw [htick]; exact hlay.1
    have hb_eq : P.mb R ((s ^ i) t_r) = P.b i := by rw [htick]; exact hlay.2.1
    have hp_eq : P.rate R δ ((s ^ i) t_r) = δ * P.w i / 2 := by
      rw [htick, hlay.2.2, hσ0]; simp
    have hw := P.w_unit (lt_of_lt_of_le hi P.le)
    let pi := δ * P.w i / 2
    have hpi_nonneg : 0 ≤ pi := by dsimp only [pi]; nlinarith [hδ.1, hw.1]
    have hpi_le_δ : pi ≤ δ := by dsimp only [pi]; nlinarith [hδ.1, hw.2]
    change |stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ i) t_r) (m + 1) f z - f z -
      bondTailSum P δ Bset f (m + 1) z| ≤ _
    simp only [stopExp]
    by_cases hzB : z ∈ Bset
    · rw [if_pos hzB, hs, ha_eq, hb_eq, hp_eq]
      set h_m : Slots (B := B) Λ → ℝ :=
        fun w => stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ (P.q - m)) t_r) m f w
      let y := Equiv.swap (P.a i) (P.b i) z
      have hico : Finset.Ico i P.q = insert i (Finset.Ico (P.q - m) P.q) := by
        rw [hsub]; exact ico_insert_eq hi
      have hi_not_mem : i ∉ Finset.Ico (P.q - m) P.q := by
        simp only [Finset.mem_Ico]; omega
      by_cases hz : P.a i = z ∨ P.b i = z
      · have hcard : ((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card =
            ((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card + 1 := by
          rw [hico, Finset.filter_insert, if_pos hz, Finset.card_insert_of_notMem]
          intro hmem
          exact hi_not_mem (Finset.mem_filter.mp hmem).1
        have htail : bondTailSum P δ Bset f (m + 1) z =
            pi * (f y - f z) + bondTailSum P δ Bset f m z := by
          unfold bondTailSum
          rw [if_pos hzB, if_pos hzB]
          change (∑ j ∈ (Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z), _) = _
          rw [hico, Finset.filter_insert, if_pos hz, Finset.sum_insert]
          intro hmem
          exact hi_not_mem (Finset.mem_filter.mp hmem).1
        have hdecomp : pi * h_m y + (1 - pi) * h_m z - f z - bondTailSum P δ Bset f (m + 1) z =
            (h_m z - f z - bondTailSum P δ Bset f m z) + pi * ((h_m y - f y) - (h_m z - f z)) := by
          rw [htail]; ring
        have h1_y := bond_first_order P hR hδ α D₀ k hε hθ0 hθ1 hsmall r m hm' y
        have h1_z := bond_first_order P hR hδ α D₀ k hε hθ0 hθ1 hsmall r m hm' z
        have hdeg_y : (((Finset.Ico (P.q - m) P.q).filter
            (fun j => P.a j = y ∨ P.b j = y)).card : ℝ) ≤ (g : ℝ) := by
          exact_mod_cast ico_filter_card_le P (P.q - m) y
        have hdeg_z : (((Finset.Ico (P.q - m) P.q).filter
            (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) ≤ (g : ℝ) := by
          exact_mod_cast ico_filter_card_le P (P.q - m) z
        have hstep := (expFn_step_bounds P α k hε hθ0 hθ1 hi hz).1
        have hfz : 0 ≤ f z := (expFn_pos α k ε θ z).le
        have hfy : 0 ≤ f y := (expFn_pos α k ε θ y).le
        have hby : |h_m y - f y| ≤ C₁ * (g : ℝ) * M_step * θ * δ * f z := by
          calc |h_m y - f y|
              ≤ C₁ * (((Finset.Ico (P.q - m) P.q).filter
                  (fun j => P.a j = y ∨ P.b j = y)).card : ℝ) * θ * δ * f y := h1_y
            _ = (((Finset.Ico (P.q - m) P.q).filter
                  (fun j => P.a j = y ∨ P.b j = y)).card : ℝ) * (C₁ * θ * δ * f y) := by ring
            _ ≤ (g : ℝ) * (C₁ * θ * δ * f y) :=
                mul_le_mul_of_nonneg_right hdeg_y (by positivity)
            _ = C₁ * (g : ℝ) * θ * δ * f y := by ring
            _ ≤ C₁ * (g : ℝ) * θ * δ * (M_step * f z) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = C₁ * (g : ℝ) * M_step * θ * δ * f z := by ring
        have hbz : |h_m z - f z| ≤ C₁ * (g : ℝ) * M_step * θ * δ * f z := by
          have hMz : f z ≤ M_step * f z := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hM1 hfz
          calc |h_m z - f z|
              ≤ C₁ * (((Finset.Ico (P.q - m) P.q).filter
                  (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) * θ * δ * f z := h1_z
            _ = (((Finset.Ico (P.q - m) P.q).filter
                  (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) * (C₁ * θ * δ * f z) := by ring
            _ ≤ (g : ℝ) * (C₁ * θ * δ * f z) :=
                mul_le_mul_of_nonneg_right hdeg_z (by positivity)
            _ = C₁ * (g : ℝ) * θ * δ * f z := by ring
            _ ≤ C₁ * (g : ℝ) * θ * δ * (M_step * f z) :=
                mul_le_mul_of_nonneg_left hMz (by positivity)
            _ = C₁ * (g : ℝ) * M_step * θ * δ * f z := by ring
        have hrem : |pi * ((h_m y - f y) - (h_m z - f z))| ≤
            (2 * C₁ * (g : ℝ) * M_step) * θ * δ ^ 2 * f z := by
          rw [abs_mul, abs_of_nonneg hpi_nonneg]
          have hsub_abs : |(h_m y - f y) - (h_m z - f z)| ≤
              2 * C₁ * (g : ℝ) * M_step * θ * δ * f z := by
            have htri : |(h_m y - f y) - (h_m z - f z)| ≤ |h_m y - f y| + |h_m z - f z| := by
              have h := abs_add_le (h_m y - f y) (-(h_m z - f z))
              rw [abs_neg] at h
              rwa [sub_eq_add_neg]
            linarith
          calc pi * |(h_m y - f y) - (h_m z - f z)|
              ≤ δ * (2 * C₁ * (g : ℝ) * M_step * θ * δ * f z) :=
                mul_le_mul hpi_le_δ hsub_abs (abs_nonneg _) hδ0
            _ = (2 * C₁ * (g : ℝ) * M_step) * θ * δ ^ 2 * f z := by ring
        have hih_z := ih hm' z
        change |pi * h_m y + (1 - pi) * h_m z - f z - bondTailSum P δ Bset f (m + 1) z| ≤
          (2 * C₁ * (g : ℝ) * M_step) *
            (((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
            θ * δ ^ 2 * f z
        have hrhs : (2 * C₁ * (g : ℝ) * M_step) *
            ((((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) + 1) *
            θ * δ ^ 2 * f z =
            (2 * C₁ * (g : ℝ) * M_step) *
            (((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
            θ * δ ^ 2 * f z + (2 * C₁ * (g : ℝ) * M_step) * θ * δ ^ 2 * f z := by ring
        rw [hdecomp, hcard, Nat.cast_add, Nat.cast_one, hrhs]
        linarith [abs_add_le (h_m z - f z - bondTailSum P δ Bset f m z)
          (pi * ((h_m y - f y) - (h_m z - f z)))]
      · have hy_eq : y = z := by
          dsimp only [y]
          push_neg at hz
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.1) (Ne.symm hz.2)
        have hcard : ((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card =
            ((Finset.Ico (P.q - m) P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card := by
          rw [hico, Finset.filter_insert, if_neg hz]
        have htail : bondTailSum P δ Bset f (m + 1) z = bondTailSum P δ Bset f m z := by
          unfold bondTailSum
          rw [if_pos hzB, if_pos hzB]
          change (∑ j ∈ (Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z), _) = _
          rw [hico, Finset.filter_insert, if_neg hz]
        change |pi * h_m y + (1 - pi) * h_m z - f z - bondTailSum P δ Bset f (m + 1) z| ≤
          (2 * C₁ * (g : ℝ) * M_step) *
            (((Finset.Ico i P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
            θ * δ ^ 2 * f z
        rw [hy_eq, htail, hcard]
        have hsimp : pi * h_m z + (1 - pi) * h_m z - f z - bondTailSum P δ Bset f m z =
            h_m z - f z - bondTailSum P δ Bset f m z := by ring
        rw [hsimp]
        exact ih hm' z
    · rw [if_neg hzB]
      have htail0 : bondTailSum P δ Bset f (m + 1) z = 0 := by
        unfold bondTailSum; rw [if_neg hzB]
      rw [htail0, sub_self, sub_zero, abs_zero]
      have hfpos := (expFn_pos α k ε θ z).le
      positivity

private lemma bondTailSum_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (α : Slots (B := B) Λ) (D₀ : ℝ)
    (hΛ : ∀ v, ‖v - st α‖ ≤ D₀ + 2 * C.range → v ∈ Λ)
    (k : Fin d) {ε θ : ℝ} (hε : |ε| = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {z : Slots (B := B) Λ} (hzB : ‖st z - st α‖ ≤ D₀) :
    bondTailSum P δ {x | ‖st x - st α‖ ≤ D₀} (expFn α k ε θ) P.q z ≤
      ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
        θ ^ 2 * δ * expFn α k ε θ z := by
  let Bset : Set (Slots (B := B) Λ) := {x | ‖st x - st α‖ ≤ D₀}
  let f := expFn α k ε θ
  have hmemB : z ∈ Bset := hzB
  unfold bondTailSum
  rw [if_pos hmemB, Nat.sub_self]
  have hico0 : Finset.Ico 0 P.q = Finset.range P.q := by ext x; simp
  rw [hico0]
  have hzero : (0 : Fin d → ℤ) ∉ C.support := zero_not_mem_support P α
  have hbij :
      ∑ j ∈ (Finset.range P.q).filter (fun j => P.a j = z ∨ P.b j = z),
        (δ * P.w j / 2) * (f (Equiv.swap (P.a j) (P.b j) z) - f z) =
      ∑ vb ∈ C.support ×ˢ (Finset.univ : Finset B),
        (δ * (C.J vb.1 / C.wSite) / 2) * (Real.exp (θ * ε * ((vb.1 k : ℤ) : ℝ)) - 1) * f z := by
    refine Finset.sum_nbij
      (fun j => (st (Equiv.swap (P.a j) (P.b j) z) - st z, (Equiv.swap (P.a j) (P.b j) z).2))
      ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_product.mpr ⟨(pattern_bond_swap_mem P hj.1 hj.2).1, Finset.mem_univ _⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      simp only [Prod.mk.injEq] at heq
      have hsite : (Equiv.swap (P.a j₁) (P.b j₁) z).1 = (Equiv.swap (P.a j₂) (P.b j₂) z).1 :=
        Subtype.ext (sub_left_inj.mp heq.1)
      have hswap : Equiv.swap (P.a j₁) (P.b j₁) z = Equiv.swap (P.a j₂) (P.b j₂) z :=
        Prod.ext hsite heq.2
      set z' := Equiv.swap (P.a j₁) (P.b j₁) z
      have hsupp : z'.1.val - z.1.val ∈ C.support := (pattern_bond_swap_mem P hj₁.1 hj₁.2).1
      obtain ⟨_, _, huniq⟩ := P.round.once z z' hsupp
      have hpair : ∀ j, j < P.q → (P.a j = z ∨ P.b j = z) → Equiv.swap (P.a j) (P.b j) z = z' →
          P.a j = z ∧ P.b j = z' ∨ P.a j = z' ∧ P.b j = z := by
        intro j _ hor hsw
        rcases hor with ha | hb
        · left; refine ⟨ha, ?_⟩
          rw [← hsw, ← ha, Equiv.swap_apply_left]
        · right; refine ⟨?_, hb⟩
          rw [← hsw, ← hb, Equiv.swap_apply_right]
      have h₁ := huniq j₁ ⟨lt_of_lt_of_le hj₁.1 P.le, hpair j₁ hj₁.1 hj₁.2 rfl⟩
      have h₂ := huniq j₂ ⟨lt_of_lt_of_le hj₂.1 P.le, hpair j₂ hj₂.1 hj₂.2 hswap.symm⟩
      exact h₁.trans h₂.symm
    · intro vb hvb
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hvb
      have hv_in : st z + vb.1 ∈ Λ := by
        apply hΛ
        have htri : ‖(st z + vb.1) - st α‖ ≤ ‖st z - st α‖ + ‖vb.1‖ := by
          have : (st z + vb.1) - st α = (st z - st α) + vb.1 := by abel
          rw [this]
          exact norm_add_le _ _
        have hvr := coupling_range_bound C hvb
        linarith [Nat.cast_nonneg (α := ℝ) C.range]
      let z' : Slots (B := B) Λ := (⟨st z + vb.1, hv_in⟩, vb.2)
      have hdiff : z'.1.val - z.1.val ∈ C.support := by
        have : z'.1.val - z.1.val = vb.1 := by dsimp only [z']; abel
        rwa [this]
      obtain ⟨j, ⟨hjQ, hpair⟩, _⟩ := P.round.once z z' hdiff
      have hne_site : z.1 ≠ z'.1 := by
        intro heq
        have hv0 : vb.1 = 0 := by
          have : z'.1.val - z.1.val = 0 := by rw [heq, sub_self]
          have h1 : z'.1.val - z.1.val = vb.1 := by dsimp only [z']; abel
          rw [← h1, this]
        exact hzero (hv0 ▸ hvb)
      have hjq : j < P.q := by
        apply (P.first j hjQ).mpr
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact hne_site
        · rw [ha, hb]; exact hne_site.symm
      have hjmem : j ∈ (Finset.range P.q).filter (fun j => P.a j = z ∨ P.b j = z) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        rcases hpair with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ⟨hjq, Or.inl ha⟩
        · exact ⟨hjq, Or.inr hb⟩
      refine ⟨j, Finset.mem_coe.mpr hjmem, ?_⟩
      have hsw : Equiv.swap (P.a j) (P.b j) z = z' := by
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb, Equiv.swap_apply_left]
        · rw [ha, hb, Equiv.swap_apply_right]
      dsimp only
      rw [hsw]
      apply Prod.ext
      · dsimp only [z', st]; abel
      · rfl
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hw := (pattern_bond_swap_mem P hj.1 hj.2).2
      rw [hw]
      have hratio := expFn_ratio α k ε θ z (Equiv.swap (P.a j) (P.b j) z)
      change (δ * (C.J (st (Equiv.swap (P.a j) (P.b j) z) - st z) / C.wSite) / 2) *
          (f (Equiv.swap (P.a j) (P.b j) z) - f z) = _
      dsimp only
      have hsub_k : ((st (Equiv.swap (P.a j) (P.b j) z) - st z) k : ℤ) =
          st (Equiv.swap (P.a j) (P.b j) z) k - st z k := rfl
      rw [hsub_k, show f (Equiv.swap (P.a j) (P.b j) z) =
          Real.exp (θ * ε * ((st (Equiv.swap (P.a j) (P.b j) z) k - st z k : ℤ) : ℝ)) * f z from hratio]
      ring
  rw [hbij, Finset.sum_product]
  have hinner : ∀ v ∈ C.support,
      ∑ _b : B, (δ * (C.J v / C.wSite) / 2) * (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) - 1) * f z =
      (δ * (Fintype.card B : ℝ) / 2) * f z *
        ((C.J v / C.wSite) * (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) - 1)) := by
    intro v _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  let S := ∑ v ∈ C.support, (C.J v / C.wSite) * (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) - 1)
  have hS_neg : S = ∑ v ∈ C.support,
      (C.J v / C.wSite) * (Real.exp (-(θ * ε * ((v k : ℤ) : ℝ))) - 1) := by
    refine Finset.sum_equiv (Equiv.neg (Fin d → ℤ))
      (fun v => ⟨fun hv => coupling_support_neg C hv,
        fun hv => by simpa using coupling_support_neg C hv⟩)
      (fun v hv => ?_)
    change (C.J v / C.wSite) * (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) - 1) =
      (C.J (-v) / C.wSite) * (Real.exp (-(θ * ε * (((-v) k : ℤ) : ℝ))) - 1)
    rw [coupling_J_neg C hv]
    have harg : -(θ * ε * (((-v) k : ℤ) : ℝ)) = θ * ε * ((v k : ℤ) : ℝ) := by
      simp [Pi.neg_apply]
    rw [harg]
  have h2S : 2 * S = ∑ v ∈ C.support, (C.J v / C.wSite) *
      (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) + Real.exp (-(θ * ε * ((v k : ℤ) : ℝ))) - 2) := by
    have hadd : S + S = ∑ v ∈ C.support,
        ((C.J v / C.wSite) * (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) - 1) +
         (C.J v / C.wSite) * (Real.exp (-(θ * ε * ((v k : ℤ) : ℝ))) - 1)) := by
      conv_lhs => rhs; rw [hS_neg]
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
    calc 2 * S = S + S := by ring
      _ = _ := by
          rw [hadd]
          apply Finset.sum_congr rfl
          intro v _; ring
  have hcoeff_unit : ∀ v ∈ C.support, 0 ≤ C.J v / C.wSite ∧ C.J v / C.wSite ≤ 1 := by
    intro v hv
    have hJv : 0 < C.J v := (C.hJ_support v).mp hv
    have hle : C.J v ≤ C.wSite := Finset.single_le_sum (fun u _ => C.hJ_nonneg u) hv
    have hwpos : 0 < C.wSite := lt_of_lt_of_le hJv hle
    exact ⟨div_nonneg hJv.le hwpos.le, (div_le_one hwpos).mpr hle⟩
  have h2S_le : 2 * S ≤ (C.support.card : ℝ) * (θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) := by
    rw [h2S]
    calc ∑ v ∈ C.support, (C.J v / C.wSite) *
            (Real.exp (θ * ε * ((v k : ℤ) : ℝ)) + Real.exp (-(θ * ε * ((v k : ℤ) : ℝ))) - 2)
        ≤ ∑ _v ∈ C.support, (θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) := by
          apply Finset.sum_le_sum
          intro v hv
          have hcu := hcoeff_unit v hv
          have hvk : |((v k : ℤ) : ℝ)| ≤ (C.range : ℝ) := by
            have h1 := norm_le_pi_norm v k
            rw [Int.norm_eq_abs] at h1
            exact le_trans h1 (coupling_range_bound C hv)
          let u := θ * ε * ((v k : ℤ) : ℝ)
          have hu : |u| ≤ (C.range : ℝ) := by
            dsimp only [u]
            rw [abs_mul, abs_mul, abs_of_nonneg hθ0, hε, mul_one]
            nlinarith [hvk, hθ0, hθ1, abs_nonneg ((v k : ℤ) : ℝ)]
          have hexp := exp_add_exp_neg_sub_two_le hu
          have hu2 : u ^ 2 ≤ θ ^ 2 * (C.range : ℝ) ^ 2 := by
            have hε2 : ε ^ 2 = 1 := by
              have : |ε| ^ 2 = 1 := by rw [hε]; norm_num
              simpa [sq_abs] using this
            have hvk2 : ((v k : ℤ) : ℝ) ^ 2 ≤ (C.range : ℝ) ^ 2 := by
              rw [← sq_abs ((v k : ℤ) : ℝ)]
              exact sq_le_sq' (by linarith [abs_nonneg ((v k : ℤ) : ℝ), Nat.cast_nonneg (α := ℝ) C.range]) hvk
            have : u ^ 2 = θ ^ 2 * ε ^ 2 * ((v k : ℤ) : ℝ) ^ 2 := by dsimp only [u]; ring
            rw [this, hε2, mul_one]
            exact mul_le_mul_of_nonneg_left hvk2 (sq_nonneg θ)
          have hterm : Real.exp u + Real.exp (-u) - 2 ≤
              θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ) := by
            exact le_trans hexp (mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le)
          calc (C.J v / C.wSite) * (Real.exp u + Real.exp (-u) - 2)
              ≤ (C.J v / C.wSite) * (θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) :=
                mul_le_mul_of_nonneg_left hterm hcu.1
            _ ≤ 1 * (θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) :=
                mul_le_mul_of_nonneg_right hcu.2 (by positivity)
            _ = θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ) := one_mul _
      _ = (C.support.card : ℝ) * (θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hfz : 0 ≤ f z := (expFn_pos α k ε θ z).le
  have hfactor_nonneg : 0 ≤ (δ * (Fintype.card B : ℝ) / 4) * f z := by positivity
  calc (δ * (Fintype.card B : ℝ) / 2) * f z * S
      = (δ * (Fintype.card B : ℝ) / 4) * f z * (2 * S) := by ring
    _ ≤ (δ * (Fintype.card B : ℝ) / 4) * f z *
          ((C.support.card : ℝ) * (θ ^ 2 * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ))) :=
        mul_le_mul_of_nonneg_left h2S_le hfactor_nonneg
    _ = ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
          θ ^ 2 * δ * f z / 4 := by ring
    _ ≤ ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
          θ ^ 2 * δ * f z := by
        have hnonneg : 0 ≤ ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 *
            Real.exp (C.range : ℝ)) * θ ^ 2 * δ * f z := by positivity
        linarith

private lemma one_round_exp_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B]
    {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀)
    {R : ℕ} (hR : 0 < R) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (α : Slots (B := B) Λ) (D₀ : ℝ)
    (hΛ : ∀ v, ‖v - st α‖ ≤ D₀ + 2 * C.range → v ∈ Λ)
    (k : Fin d) {ε θ : ℝ} (hε : |ε| = 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ) * δ ≤ 1 / 2)
    {K₁ : ℝ}
    (hK₁_1 : (Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 *
      Real.exp (C.range : ℝ) ≤ K₁)
    (hK₁_2 : 2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
      ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) ^ 2 * Real.exp (C.range : ℝ) ≤ K₁)
    (hK₁_pos : 0 ≤ K₁) (r : ℕ) (z : Slots (B := B) Λ) :
    stopExp (finRotate (P.last R + 1)) (P.ma R) (P.mb R) (P.rate R δ)
      {x | ‖st x - st α‖ ≤ D₀} (tick (0 : Fin (P.last R + 1)) (r * P.Q)) P.Q (expFn α k ε θ) z ≤
      Real.exp (K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) * expFn α k ε θ z := by
  have hδ0 : 0 ≤ δ := hδ.1
  let s := finRotate (P.last R + 1)
  let Bset : Set (Slots (B := B) Λ) := {x | ‖st x - st α‖ ≤ D₀}
  let t_r := tick (0 : Fin (P.last R + 1)) (r * P.Q)
  let f := expFn α k ε θ
  have hQ_split : P.Q = P.q + (P.Q - P.q) := (Nat.add_sub_of_le P.le).symm
  have honsite : ∀ w, stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ P.q) t_r) (P.Q - P.q) f w = f w := by
    apply stopExp_invariant
    intro j hj w
    have hidx : P.q + j < P.Q := by omega
    have htick : (s ^ j) ((s ^ P.q) t_r) = tick (0 : Fin (P.last R + 1)) (r * P.Q + (P.q + j)) := by
      dsimp only [s, t_r]
      rw [finRotate_pow_tick, finRotate_pow_tick, Nat.add_assoc]
    have hlay := pattern_layer_eq P hR hδ r (P.q + j) hidx
    have ha_eq : P.ma R ((s ^ j) ((s ^ P.q) t_r)) = P.a (P.q + j) := by rw [htick]; exact hlay.1
    have hb_eq : P.mb R ((s ^ j) ((s ^ P.q) t_r)) = P.b (P.q + j) := by rw [htick]; exact hlay.2.1
    have hsame : (P.a (P.q + j)).1 = (P.b (P.q + j)).1 := by
      by_contra hne
      have := (P.first (P.q + j) hidx).mpr hne
      omega
    rw [ha_eq, hb_eq]
    have hst : st (Equiv.swap (P.a (P.q + j)) (P.b (P.q + j)) w) = st w := by
      by_cases hw1 : w = P.a (P.q + j)
      · rw [hw1, Equiv.swap_apply_left]; exact congrArg Subtype.val hsame.symm
      · by_cases hw2 : w = P.b (P.q + j)
        · rw [hw2, Equiv.swap_apply_right]; exact congrArg Subtype.val hsame
        · rw [Equiv.swap_apply_of_ne_of_ne hw1 hw2]
    dsimp only [f]
    unfold expFn
    rw [hst]
  have hred : stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t_r P.Q f z =
      stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t_r P.q f z := by
    conv_lhs => rw [hQ_split]
    rw [stopExp_add]
    have hfun : stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ P.q) t_r) (P.Q - P.q) f = f :=
      funext honsite
    rw [hfun]
  rw [hred]
  have hfz : 0 ≤ f z := (expFn_pos α k ε θ z).le
  by_cases hzB : z ∈ Bset
  · have h2 := bond_second_order P hR hδ α D₀ k hε hθ0 hθ1 hsmall r P.q le_rfl z
    simp only [Nat.sub_self, pow_zero, Equiv.Perm.one_apply] at h2
    have htail : bondTailSum P δ Bset f P.q z ≤
        ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
          θ ^ 2 * δ * f z :=
      bondTailSum_le P hδ0 α D₀ hΛ k hε hθ0 hθ1 hzB
    have hdeg : (((Finset.Ico 0 P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) ≤
        ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) := by
      exact_mod_cast ico_filter_card_le P 0 z
    have h2_upper : stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t_r P.q f z - f z -
        bondTailSum P δ Bset f P.q z ≤ K₁ * θ * δ ^ 2 * f z := by
      have hle1 := le_trans (le_abs_self _) h2
      have hle2 : (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
            ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ)) *
            (((Finset.Ico 0 P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
            θ * δ ^ 2 * f z ≤
          (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
            ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
            θ * δ ^ 2 * f z := by
        have hnonneg : 0 ≤ (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
            ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ)) *
            θ * δ ^ 2 * f z :=
          mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
              (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le))
              (Nat.cast_nonneg _)) (Real.exp_pos _).le)
            hθ0) (sq_nonneg δ)) hfz
        calc (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
                ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ)) *
                (((Finset.Ico 0 P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
                θ * δ ^ 2 * f z
            = (((Finset.Ico 0 P.q).filter (fun j => P.a j = z ∨ P.b j = z)).card : ℝ) *
                ((2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
                  ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ)) *
                  θ * δ ^ 2 * f z) := by ring
          _ ≤ ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) *
                ((2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
                  ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * Real.exp (C.range : ℝ)) *
                  θ * δ ^ 2 * f z) := mul_le_mul_of_nonneg_right hdeg hnonneg
          _ = (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
                ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
                θ * δ ^ 2 * f z := by ring
      have hle3 : (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
            ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
            θ * δ ^ 2 * f z ≤ K₁ * θ * δ ^ 2 * f z := by
        have hnonneg : 0 ≤ θ * δ ^ 2 * f z := mul_nonneg (mul_nonneg hθ0 (sq_nonneg δ)) hfz
        calc (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
                ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
                θ * δ ^ 2 * f z
            = (2 * (2 * (C.range : ℝ) * Real.exp (C.range : ℝ)) *
                ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
                (θ * δ ^ 2 * f z) := by ring
          _ ≤ K₁ * (θ * δ ^ 2 * f z) := mul_le_mul_of_nonneg_right hK₁_2 hnonneg
          _ = K₁ * θ * δ ^ 2 * f z := by ring
      exact le_trans hle1 (le_trans hle2 hle3)
    have htail_le : bondTailSum P δ Bset f P.q z ≤ K₁ * θ ^ 2 * δ * f z := by
      have hnonneg : 0 ≤ θ ^ 2 * δ * f z := mul_nonneg (mul_nonneg (sq_nonneg θ) hδ0) hfz
      calc bondTailSum P δ Bset f P.q z
          ≤ ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
              θ ^ 2 * δ * f z := htail
        _ = ((Fintype.card B : ℝ) * (C.support.card : ℝ) * (C.range : ℝ) ^ 2 * Real.exp (C.range : ℝ)) *
              (θ ^ 2 * δ * f z) := by ring
        _ ≤ K₁ * (θ ^ 2 * δ * f z) := mul_le_mul_of_nonneg_right hK₁_1 hnonneg
        _ = K₁ * θ ^ 2 * δ * f z := by ring
    have hlin : stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t_r P.q f z ≤
        (1 + K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) * f z := by
      have hrhs : (1 + K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) * f z =
          f z + K₁ * θ ^ 2 * δ * f z + K₁ * θ * δ ^ 2 * f z := by ring
      rw [hrhs]
      linarith
    have hexp : 1 + K₁ * (θ ^ 2 * δ + θ * δ ^ 2) ≤ Real.exp (K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) := by
      linarith [Real.add_one_le_exp (K₁ * (θ ^ 2 * δ + θ * δ ^ 2))]
    exact le_trans hlin (mul_le_mul_of_nonneg_right hexp hfz)
  · rw [stopExp_of_not_mem s (P.ma R) (P.mb R) (P.rate R δ) Bset f P.q t_r z hzB]
    have h1 : 1 ≤ Real.exp (K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) :=
      Real.one_le_exp (mul_nonneg hK₁_pos
        (add_nonneg (mul_nonneg (sq_nonneg θ) hδ0) (mul_nonneg hθ0 (sq_nonneg δ))))
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1 hfz

theorem lone_step (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Λ D : Finset (Fin d → ℤ)) (P : Pattern C B Λ m₀) (T D₀ : ℝ), 1 ≤ T →
      1 ≤ D₀ → D₀ ≤ T → ∀ (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 2)
        (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (r₀ n : ℕ) (α : Slots (B := B) Λ),
        0 < R → n ≤ R → δ * n ≤ T → K * (T * δ) ≤ 1 →
        (∀ v, ‖v - st α‖ ≤ D₀ + 2 * C.range → v ∈ Λ) →
        ∑ base, P.prob R δ D i F base *
          (if α ∉ (P.env R δ hδ D i F base).H (r₀ * P.Q) ∧
              (∀ j < n * P.Q, (P.env R δ hδ D i F base).Touch (r₀ * P.Q) j α →
                (P.env R δ hδ D i F base).Mixed (r₀ * P.Q + j)) ∧
              D₀ < ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) (n * P.Q) α) - st α‖
            then (1 : ℝ) else 0) ≤ K * Real.exp (-(D₀ ^ 2 / (K * T))) := by
  let rA : ℝ := (C.range : ℝ)
  let M_step : ℝ := Real.exp rA
  let g : ℕ := 2 * C.support.card * Fintype.card B
  let A₁ : ℝ := (Fintype.card B : ℝ) * (C.support.card : ℝ) * rA ^ 2 * M_step
  let A₂ : ℝ := 2 * (2 * rA * M_step) * (g : ℝ) ^ 2 * M_step
  let K₁ : ℝ := max 1 (max A₁ A₂)
  let K : ℝ := max (max 1 (4 * (d : ℝ) * Real.exp 1)) (max (4 * K₁) (2 * (g : ℝ) * M_step))
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hA₁_le : A₁ ≤ K₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA₂_le : A₂ ≤ K₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK_ge1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_ged : 4 * (d : ℝ) * Real.exp 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_ge4K₁ : 4 * K₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_geg : 2 * (g : ℝ) * M_step ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, hK_ge1, ?_⟩
  intro Λ D P T D₀ hT hD₀ hD₀T R δ hδ i F r₀ n α hR hn hδn hKTδ hΛ
  have hδ0 : 0 ≤ δ := hδ.1
  have hK₁0 : 0 < K₁ := by linarith
  have hT0 : 0 < T := by linarith
  have hD₀0 : 0 ≤ D₀ := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hstep1 := prob_le_two_mul_walk P hR hδ D i F r₀ hn α D₀
  let s := finRotate (P.last R + 1)
  let Bset : Set (Slots (B := B) Λ) := {x | ‖st x - st α‖ ≤ D₀}
  let t₀ := tick (0 : Fin (P.last R + 1)) (r₀ * P.Q)
  let m := n * P.Q
  have hsmall : (g : ℝ) * M_step * δ ≤ 1 / 2 := by
    have h1 : 2 * (g : ℝ) * M_step * δ ≤ K * δ := mul_le_mul_of_nonneg_right hK_geg hδ0
    have hKδ : 0 ≤ K * δ := by positivity
    have h2 : K * δ ≤ K * (T * δ) := by
      calc K * δ = (K * δ) * 1 := by ring
        _ ≤ (K * δ) * T := mul_le_mul_of_nonneg_left hT hKδ
        _ = K * (T * δ) := by ring
    linarith
  let θ : ℝ := D₀ / (2 * K₁ * T)
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    exact (div_le_one (by positivity)).mpr (by nlinarith [hD₀T, hK₁_ge1, hT])
  have hcw_nonneg : ∀ c : Fin (P.last R + 1) → Bool, 0 ≤ Strand.coinWeight (P.rate R δ) c := by
    intro c
    unfold Strand.coinWeight
    exact Finset.prod_nonneg fun t _ => by
      split_ifs
      · exact (P.rate_unit R hδ t).1
      · linarith [(P.rate_unit R hδ t).2]
  have hstop_le :
      (∑ c, Strand.coinWeight (P.rate R δ) c *
        if D₀ < ‖st (((Strand.step s (P.ma R) (P.mb R) c)^[m] (t₀, α)).2) - st α‖
        then (1 : ℝ) else 0) ≤
      Real.exp (-(θ * D₀)) *
        ∑ k : Fin d,
          (stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k 1 θ) α +
           stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k (-1) θ) α) := by
    have hind : ∀ y : Slots (B := B) Λ,
        (if y ∉ Bset then (1 : ℝ) else 0) ≤
          Real.exp (-(θ * D₀)) *
            ∑ k : Fin d, (expFn α k 1 θ y + expFn α k (-1) θ y) := by
      intro y
      by_cases hy : y ∈ Bset
      · rw [if_neg (not_not.mpr hy)]
        apply mul_nonneg (Real.exp_pos _).le
        exact Finset.sum_nonneg fun k' _ => by
          linarith [expFn_pos α k' 1 θ y, expFn_pos α k' (-1) θ y]
      · rw [if_pos hy]
        have hgt : D₀ < ‖st y - st α‖ := by simpa [Bset] using hy
        have hex : ∃ k : Fin d, D₀ < ‖(st y - st α) k‖ := by
          by_contra h
          push_neg at h
          exact not_le_of_gt hgt ((pi_norm_le_iff_of_nonneg hD₀0).2 h)
        obtain ⟨k, hk⟩ := hex
        rw [Pi.sub_apply, Int.norm_eq_abs] at hk
        have hterm : Real.exp (θ * D₀) ≤ expFn α k 1 θ y + expFn α k (-1) θ y := by
          rcases lt_abs.mp hk with hpos | hneg
          · have h1 : Real.exp (θ * D₀) ≤ expFn α k 1 θ y := by
              unfold expFn
              exact Real.exp_le_exp.mpr (by nlinarith [hθ0, hpos])
            linarith [expFn_pos α k (-1) θ y]
          · have h1 : Real.exp (θ * D₀) ≤ expFn α k (-1) θ y := by
              unfold expFn
              exact Real.exp_le_exp.mpr (by nlinarith [hθ0, hneg])
            linarith [expFn_pos α k 1 θ y]
        have hsum : Real.exp (θ * D₀) ≤ ∑ k' : Fin d, (expFn α k' 1 θ y + expFn α k' (-1) θ y) :=
          le_trans hterm (Finset.single_le_sum
            (f := fun k' => expFn α k' 1 θ y + expFn α k' (-1) θ y)
            (fun k' _ => by linarith [expFn_pos α k' 1 θ y, expFn_pos α k' (-1) θ y])
            (Finset.mem_univ k))
        have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-(θ * D₀))).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hm_inj : Set.InjOn (fun j : ℕ => (s ^ j) t₀) (Set.Iio m) := by
      have hm_le : m ≤ P.last R + 1 := by
        rw [P.last_succ hR]
        exact Nat.mul_le_mul_right P.Q hn
      exact (finRotate_injOn t₀).mono fun j hj => lt_of_lt_of_le hj hm_le
    calc (∑ c, Strand.coinWeight (P.rate R δ) c *
            if D₀ < ‖st (((Strand.step s (P.ma R) (P.mb R) c)^[m] (t₀, α)).2) - st α‖
            then (1 : ℝ) else 0)
        ≤ ∑ c, Strand.coinWeight (P.rate R δ) c *
            if ((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2 ∉ Bset
            then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro c _
          apply mul_le_mul_of_nonneg_left _ (hcw_nonneg c)
          by_cases h1 : D₀ < ‖st (((Strand.step s (P.ma R) (P.mb R) c)^[m] (t₀, α)).2) - st α‖
          · have h2 : ((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2 ∉ Bset :=
              stopStep_exit_of_step_exit s (P.ma R) (P.mb R) Bset c m (t₀, α)
                (by simpa [Bset] using h1)
            rw [if_pos h1, if_pos h2]
          · rw [if_neg h1]
            by_cases h2 : ((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2 ∉ Bset
            · rw [if_pos h2]; exact zero_le_one
            · rw [if_neg h2]
      _ ≤ ∑ c, Strand.coinWeight (P.rate R δ) c *
            (Real.exp (-(θ * D₀)) *
              ∑ k : Fin d, (expFn α k 1 θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2) +
                expFn α k (-1) θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2))) := by
          apply Finset.sum_le_sum
          intro c _
          exact mul_le_mul_of_nonneg_left (hind _) (hcw_nonneg c)
      _ = Real.exp (-(θ * D₀)) *
            ∑ k : Fin d,
              ((∑ c, Strand.coinWeight (P.rate R δ) c *
                  expFn α k 1 θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2)) +
               (∑ c, Strand.coinWeight (P.rate R δ) c *
                  expFn α k (-1) θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2))) := by
          have hrearr : ∀ c, Strand.coinWeight (P.rate R δ) c *
              (Real.exp (-(θ * D₀)) *
                ∑ k : Fin d, (expFn α k 1 θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2) +
                  expFn α k (-1) θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2))) =
              Real.exp (-(θ * D₀)) *
                ∑ k : Fin d, (Strand.coinWeight (P.rate R δ) c *
                    expFn α k 1 θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2) +
                  Strand.coinWeight (P.rate R δ) c *
                    expFn α k (-1) θ (((stopStep s (P.ma R) (P.mb R) Bset c)^[m] (t₀, α)).2)) := by
            intro c
            rw [← mul_assoc, mul_comm (Strand.coinWeight (P.rate R δ) c), mul_assoc, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro k _; ring
          simp_rw [hrearr, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_add_distrib]
      _ = Real.exp (-(θ * D₀)) *
            ∑ k : Fin d,
              (stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k 1 θ) α +
               stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k (-1) θ) α) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [sum_coinWeight_stopStep s (P.ma R) (P.mb R) (P.rate R δ) Bset (expFn α k 1 θ) m t₀ α hm_inj,
            sum_coinWeight_stopStep s (P.ma R) (P.mb R) (P.rate R δ) Bset (expFn α k (-1) θ) m t₀ α hm_inj]
  have hsingle_exp : ∀ (k : Fin d) (ε : ℝ), |ε| = 1 →
      stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k ε θ) α ≤
        Real.exp (K₁ * θ ^ 2 * T + 1) := by
    intro k ε hε
    have hround_le : ∀ r < n, ∀ z,
        stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset ((s ^ (r * P.Q)) t₀) P.Q (expFn α k ε θ) z ≤
          Real.exp (K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) * expFn α k ε θ z := by
      intro r _ z
      have htick_eq : (s ^ (r * P.Q)) t₀ = tick (0 : Fin (P.last R + 1)) ((r₀ + r) * P.Q) := by
        dsimp only [s, t₀]
        rw [finRotate_pow_tick, ← Nat.add_mul]
      rw [htick_eq]
      exact one_round_exp_bound P hR hδ α D₀ hΛ k hε hθ0 hθ1 hsmall hA₁_le hA₂_le
        hK₁0.le (r₀ + r) z
    have hn_bound := stopExp_rounds s (P.ma R) (P.mb R) (P.rate_unit R hδ) Bset P.Q
      (Real.exp (K₁ * (θ ^ 2 * δ + θ * δ ^ 2))) (Real.exp_pos _).le (expFn α k ε θ) n t₀ hround_le α
    rw [expFn_self, mul_one, ← Real.exp_nat_mul] at hn_bound
    refine le_trans hn_bound (Real.exp_le_exp.mpr ?_)
    have hTδ : 0 ≤ T * δ := by positivity
    have hK₁Tδ : K₁ * (T * δ) ≤ 1 := by
      have h1 : K₁ ≤ K := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 hTδ) hKTδ
    have hmul1 : (n : ℝ) * (K₁ * (θ ^ 2 * δ + θ * δ ^ 2)) =
        K₁ * θ ^ 2 * (δ * n) + K₁ * θ * δ * (δ * n) := by ring
    rw [hmul1]
    have h1 : K₁ * θ ^ 2 * (δ * n) ≤ K₁ * θ ^ 2 * T :=
      mul_le_mul_of_nonneg_left hδn (by positivity)
    have h2 : K₁ * θ * δ * (δ * n) ≤ K₁ * (T * δ) := by
      have hK₁θδ : 0 ≤ K₁ * θ * δ := by positivity
      have hK₁Tδ0 : 0 ≤ K₁ * (T * δ) := by positivity
      calc K₁ * θ * δ * (δ * n)
          ≤ K₁ * θ * δ * T := mul_le_mul_of_nonneg_left hδn hK₁θδ
        _ = θ * (K₁ * (T * δ)) := by ring
        _ ≤ 1 * (K₁ * (T * δ)) := mul_le_mul_of_nonneg_right hθ1 hK₁Tδ0
        _ = K₁ * (T * δ) := one_mul _
    linarith
  have hsum_d :
      ∑ k : Fin d,
        (stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k 1 θ) α +
         stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k (-1) θ) α) ≤
      2 * (d : ℝ) * Real.exp (K₁ * θ ^ 2 * T + 1) := by
    calc ∑ k : Fin d,
            (stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k 1 θ) α +
             stopExp s (P.ma R) (P.mb R) (P.rate R δ) Bset t₀ m (expFn α k (-1) θ) α)
        ≤ ∑ _k : Fin d, (Real.exp (K₁ * θ ^ 2 * T + 1) + Real.exp (K₁ * θ ^ 2 * T + 1)) := by
          apply Finset.sum_le_sum
          intro k _
          exact add_le_add (hsingle_exp k 1 (by norm_num)) (hsingle_exp k (-1) (by norm_num))
      _ = 2 * (d : ℝ) * Real.exp (K₁ * θ ^ 2 * T + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hexp_eq : -(θ * D₀) + K₁ * θ ^ 2 * T = -(D₀ ^ 2 / (4 * K₁ * T)) := by
    dsimp only [θ]
    have hK₁_ne : K₁ ≠ 0 := hK₁0.ne'
    have hT_ne : T ≠ 0 := hT0.ne'
    field_simp
    ring
  have hexp_mono : -(D₀ ^ 2 / (4 * K₁ * T)) ≤ -(D₀ ^ 2 / (K * T)) := by
    have hdiv : D₀ ^ 2 / (K * T) ≤ D₀ ^ 2 / (4 * K₁ * T) :=
      div_le_div_of_nonneg_left (sq_nonneg D₀) (by positivity) (mul_le_mul_of_nonneg_right hK_ge4K₁ hT0.le)
    linarith
  calc ∑ base, P.prob R δ D i F base *
        (if α ∉ (P.env R δ hδ D i F base).H (r₀ * P.Q) ∧
            (∀ j < n * P.Q, (P.env R δ hδ D i F base).Touch (r₀ * P.Q) j α →
              (P.env R δ hδ D i F base).Mixed (r₀ * P.Q + j)) ∧
            D₀ < ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) (n * P.Q) α) - st α‖
          then (1 : ℝ) else 0)
      ≤ 2 * (Real.exp (-(θ * D₀)) *
          (2 * (d : ℝ) * Real.exp (K₁ * θ ^ 2 * T + 1))) := by
        have := le_trans hstop_le (mul_le_mul_of_nonneg_left hsum_d (Real.exp_pos _).le)
        linarith
    _ = (4 * (d : ℝ) * Real.exp 1) * Real.exp (-(θ * D₀) + K₁ * θ ^ 2 * T) := by
        rw [Real.exp_add (K₁ * θ ^ 2 * T) 1, Real.exp_add (-(θ * D₀)) (K₁ * θ ^ 2 * T)]
        ring
    _ = (4 * (d : ℝ) * Real.exp 1) * Real.exp (-(D₀ ^ 2 / (4 * K₁ * T))) := by
        rw [hexp_eq]
    _ ≤ K * Real.exp (-(D₀ ^ 2 / (K * T))) := by
        exact mul_le_mul hK_ged (Real.exp_le_exp.mpr hexp_mono) (Real.exp_pos _).le hK0

end HeisenbergDyson
