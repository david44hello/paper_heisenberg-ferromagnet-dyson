-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import HeisenbergFerromagnet.Core.Basic

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Quadratic form identity for `graphLaplacian` and isolated-corner counterexample -/

/-- Row action `(L_w f)(x) = ∑_y w(x, y) (f(x) - f(y))` of `graphLaplacian w`. -/
lemma graphLaplacian_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (f : V → ℝ) (x : V) :
    ((graphLaplacian w).mulVec f) x = ∑ y : V, w x y * (f x - f y) := by
  simp only [Matrix.mulVec, dotProduct, graphLaplacian, Matrix.of_apply]
  have h1 : (∑ y : V, (if x = y then (∑ z : V, w x z) - w x x else -w x y) * f y) =
      ((∑ z : V, w x z) - w x x) * f x + ∑ y ∈ Finset.univ.erase x, (-w x y) * f y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [hne]
  have h2 : ∑ y : V, w x y * f y = w x x * f x + ∑ y ∈ Finset.univ.erase x, w x y * f y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have h3 : ∑ y : V, w x y * (f x - f y) = (∑ y : V, w x y) * f x - ∑ y : V, w x y * f y := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h1, h3, h2]
  have hneg : ∑ y ∈ Finset.univ.erase x, (-w x y) * f y = -∑ y ∈ Finset.univ.erase x, w x y * f y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hneg]
  ring

/-- Exact quadratic-form identity `⟨f, L_w f⟩ = (1/2) ∑_{x,y} w(x,y) (f(x) - f(y))^2` for any
symmetric edge-weight function `w` on a finite vertex set. -/
lemma graphLaplacian_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (f : V → ℝ) :
    dotProduct f ((graphLaplacian w).mulVec f) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by
  have hlhs : dotProduct f ((graphLaplacian w).mulVec f) =
      ∑ x : V, ∑ y : V, w x y * f x * (f x - f y) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [graphLaplacian_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hswap : (∑ x : V, ∑ y : V, w x y * f x * (f x - f y)) =
      ∑ x : V, ∑ y : V, w x y * f y * (f y - f x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hw y x]
  have hsum : 2 * dotProduct f ((graphLaplacian w).mulVec f) =
      ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by
    calc 2 * dotProduct f ((graphLaplacian w).mulVec f)
        = (∑ x : V, ∑ y : V, w x y * f x * (f x - f y)) +
            (∑ x : V, ∑ y : V, w x y * f y * (f y - f x)) := by rw [hlhs, ← hswap]; ring
      _ = ∑ x : V, ∑ y : V, (w x y * f x * (f x - f y) + w x y * f y * (f y - f x)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  linarith

lemma mem_latticeCube_iff {d side : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeCube d side ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j < (side : ℤ) := by
  simp only [latticeCube, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (hf j)⟩
  · intro h
    refine ⟨fun j => (x j).toNat, fun j => ?_, ?_⟩
    · have h1 := (h j).1
      have h2 := (h j).2
      dsimp only
      omega
    · funext j
      dsimp only
      exact Int.toNat_of_nonneg (h j).1

lemma mem_latticeCollar_iff {d side r : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeCollar d side r ↔ ∀ j : Fin d, -(r : ℤ) ≤ x j ∧ x j < (side : ℤ) + (r : ℤ) := by
  simp only [latticeCollar, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h1 := hf j
    dsimp only
    omega
  · intro h
    refine ⟨fun j => (x j + (r : ℤ)).toNat, fun j => ?_, ?_⟩
    · have h1 := (h j).1
      have h2 := (h j).2
      dsimp only
      omega
    · funext j
      have h1 := (h j).1
      dsimp only
      omega

lemma card_latticeCube (d side : ℕ) : (latticeCube d side).card = side ^ d := by
  unfold latticeCube
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_piFinset, Finset.card_range]
  · intro f₁ f₂ h
    funext j
    have hj := congr_fun h j
    exact Int.ofNat.inj hj

lemma card_latticeCollar (d side r : ℕ) : (latticeCollar d side r).card = (side + 2 * r) ^ d := by
  unfold latticeCollar
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_piFinset, Finset.card_range]
  · intro f₁ f₂ h
    funext j
    have hj := congr_fun h j
    dsimp only at hj
    omega

/-- Part 1 of Target 08: isolated-corner counterexample in `d = 3`. -/
lemma t08_part1_isolated_corner :
    Matrix.det (Matrix.of ![cornerGen1, cornerGen2, cornerGen3]) = 1 ∧
    ∀ b₀ : ℕ, 2 ≤ b₀ →
      (0 : Fin 3 → ℤ) ∈ latticeCube 3 b₀ ∧
      (∀ v ∈ cornerCounterexampleSupport, v ∉ latticeCube 3 b₀) ∧
      let v₀ : latticeCube 3 b₀ × Fin 1 → ℝ := fun p => if p.1.1 = 0 then 1 else 0
      dotProduct v₀
        ((bondSlotLaplacian cornerCounterexample3D (latticeCube 3 b₀)).mulVec v₀) = 0 ∧
      0 < dotProduct v₀
        ((coreCompleteLaplacian 1 (latticeCube 3 b₀) (latticeCube 3 b₀)).mulVec v₀) := by
  refine ⟨by rw [Matrix.det_fin_three]; decide, fun b₀ hb₀ => ?_⟩
  have h0_mem : (0 : Fin 3 → ℤ) ∈ latticeCube 3 b₀ :=
    mem_latticeCube_iff.mpr fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩
  have hno_nbr : ∀ v ∈ cornerCounterexampleSupport, v ∉ latticeCube 3 b₀ := by
    intro v hv hcube
    have hnn := fun j => (mem_latticeCube_iff.mp hcube j).1
    simp only [cornerCounterexampleSupport, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · have := hnn 1; simp [cornerGen1] at this
    · have := hnn 0; simp [cornerGen1] at this
    · have := hnn 1; simp [cornerGen2] at this
    · have := hnn 0; simp [cornerGen2] at this
    · have := hnn 2; simp [cornerGen3] at this
    · have := hnn 0; simp [cornerGen3] at this
  refine ⟨h0_mem, hno_nbr, ?_, ?_⟩
  · -- Bond Laplacian quadratic form vanishes on `v₀`
    let v₀ : latticeCube 3 b₀ × Fin 1 → ℝ := fun p => if p.1.1 = 0 then 1 else 0
    have hqf := graphLaplacian_quadForm (V := latticeCube 3 b₀ × Fin 1)
      (fun p q => cornerCounterexample3D.J (q.1.1 - p.1.1))
      (fun p q => by
        have := cornerCounterexample3D.hJ_symm (q.1.1 - p.1.1)
        simpa [neg_sub] using this.symm) v₀
    change dotProduct v₀ ((graphLaplacian fun p q : latticeCube 3 b₀ × Fin 1 =>
      cornerCounterexample3D.J (q.1.1 - p.1.1)).mulVec v₀) = 0
    rw [hqf]
    have hzero : ∀ p q : latticeCube 3 b₀ × Fin 1,
        cornerCounterexample3D.J (q.1.1 - p.1.1) * (v₀ p - v₀ q) ^ 2 = 0 := by
      intro p q
      by_cases hp : p.1.1 = 0 <;> by_cases hq : q.1.1 = 0
      · simp [v₀, hp, hq]
      · have hnot : q.1.1 - p.1.1 ∉ cornerCounterexampleSupport := by
          rw [hp, sub_zero]
          intro hm; exact hno_nbr q.1.1 hm q.1.2
        have hJ0 : cornerCounterexample3D.J (q.1.1 - p.1.1) = 0 := by
          simp [cornerCounterexample3D, hnot]
        rw [hJ0, zero_mul]
      · have hnot : p.1.1 - q.1.1 ∉ cornerCounterexampleSupport := by
          rw [hq, sub_zero]
          intro hm; exact hno_nbr p.1.1 hm p.1.2
        have hJ0 : cornerCounterexample3D.J (q.1.1 - p.1.1) = 0 := by
          rw [← cornerCounterexample3D.hJ_symm, neg_sub]
          simp [cornerCounterexample3D, hnot]
        rw [hJ0, zero_mul]
      · simp [v₀, hp, hq]
    simp [hzero]
  · -- Complete Laplacian quadratic form is strictly positive on `v₀`
    let v₀ : latticeCube 3 b₀ × Fin 1 → ℝ := fun p => if p.1.1 = 0 then 1 else 0
    change 0 < dotProduct v₀ ((coreCompleteLaplacian 1 (latticeCube 3 b₀) (latticeCube 3 b₀)).mulVec v₀)
    rw [coreCompleteLaplacian, graphLaplacian_quadForm _ (fun p q => by
      by_cases hp : p.1.1 ∈ latticeCube 3 b₀ <;> by_cases hq : q.1.1 ∈ latticeCube 3 b₀ <;>
        simp [hp, hq])]
    have h1_mem : (![1, 0, 0] : Fin 3 → ℤ) ∈ latticeCube 3 b₀ :=
      mem_latticeCube_iff.mpr fun j => by fin_cases j <;> simp <;> omega
    let p₀ : latticeCube 3 b₀ × Fin 1 := (⟨0, h0_mem⟩, 0)
    let p₁ : latticeCube 3 b₀ × Fin 1 := (⟨![1, 0, 0], h1_mem⟩, 0)
    have hterm_pos : (0 : ℝ) <
        (if p₀.1.1 ∈ latticeCube 3 b₀ ∧ p₁.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
          (v₀ p₀ - v₀ p₁) ^ 2 := by
      have hne : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := by decide
      simp [p₀, p₁, v₀, h0_mem, h1_mem, hne]
    have hsum_ge :
        (if p₀.1.1 ∈ latticeCube 3 b₀ ∧ p₁.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
          (v₀ p₀ - v₀ p₁) ^ 2 ≤
        ∑ p : latticeCube 3 b₀ × Fin 1, ∑ q : latticeCube 3 b₀ × Fin 1,
          (if p.1.1 ∈ latticeCube 3 b₀ ∧ q.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
            (v₀ p - v₀ q) ^ 2 := by
      have hinner :
          (if p₀.1.1 ∈ latticeCube 3 b₀ ∧ p₁.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
            (v₀ p₀ - v₀ p₁) ^ 2 ≤
          ∑ q : latticeCube 3 b₀ × Fin 1,
            (if p₀.1.1 ∈ latticeCube 3 b₀ ∧ q.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
              (v₀ p₀ - v₀ q) ^ 2 :=
        Finset.single_le_sum
          (f := fun q => (if p₀.1.1 ∈ latticeCube 3 b₀ ∧ q.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
            (v₀ p₀ - v₀ q) ^ 2)
          (fun q _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
          (Finset.mem_univ p₁)
      have houter :
          (∑ q : latticeCube 3 b₀ × Fin 1,
            (if p₀.1.1 ∈ latticeCube 3 b₀ ∧ q.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
              (v₀ p₀ - v₀ q) ^ 2) ≤
          ∑ p : latticeCube 3 b₀ × Fin 1, ∑ q : latticeCube 3 b₀ × Fin 1,
            (if p.1.1 ∈ latticeCube 3 b₀ ∧ q.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
              (v₀ p - v₀ q) ^ 2 :=
        Finset.single_le_sum
          (f := fun p => ∑ q : latticeCube 3 b₀ × Fin 1,
            (if p.1.1 ∈ latticeCube 3 b₀ ∧ q.1.1 ∈ latticeCube 3 b₀ then (1 : ℝ) else 0) *
              (v₀ p - v₀ q) ^ 2)
          (fun p _ => Finset.sum_nonneg fun q _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
          (Finset.mem_univ p₀)
      exact hinner.trans houter
    linarith

/-! ### Part 2: General-`d ≥ 3` collar repair & PSD domination (eqs. (9.24)–(9.26)) -/

/-- Every lattice vector in `ℤ^d` is a finite list sum of generators in `C.support`. -/
lemma exists_support_word {d : ℕ} (C : FiniteRangeCoupling d) (x : Fin d → ℤ) :
    ∃ l : List (Fin d → ℤ), (∀ v ∈ l, v ∈ C.support) ∧ l.sum = x := by
  have hx : x ∈ AddSubgroup.closure (C.support : Set (Fin d → ℤ)) := by
    rw [C.hJ_gen]; trivial
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∃ l : List (Fin d → ℤ), (∀ v ∈ l, v ∈ C.support) ∧ l.sum = y)
    ?_ ?_ ?_ ?_ hx
  · intro v hv
    exact ⟨[v], by simpa using hv, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro y₁ y₂ _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun v hv => ?_, by simp⟩
    rcases List.mem_append.mp hv with h | h
    · exact hl₁ v h
    · exact hl₂ v h
  · rintro y _ ⟨l, hl, rfl⟩
    have hrev : ∀ l' : List (Fin d → ℤ), (l'.map Neg.neg).reverse.sum = -l'.sum := by
      intro l'
      induction l' with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.reverse_cons, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero, ih]
        abel
    refine ⟨(l.map Neg.neg).reverse, fun v hv => ?_, hrev l⟩
    rw [List.mem_reverse, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rw [C.hJ_support, C.hJ_symm, ← C.hJ_support]
    exact hl u hu

lemma support_nonempty {d : ℕ} (C : FiniteRangeCoupling d) : C.support.Nonempty := by
  have h1 : (signedBasisVec d ⟨0, by have := C.hd; omega⟩ true) ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, by have := C.hd; omega⟩
    simp [signedBasisVec] at this
  rcases exists_support_word C (signedBasisVec d ⟨0, by have := C.hd; omega⟩ true) with ⟨l, hl, hsum⟩
  cases l with
  | nil => simp at hsum; exact (h1 hsum.symm).elim
  | cons v _ => exact ⟨v, hl v List.mem_cons_self⟩

/-- Path Cauchy–Schwarz: for any list of vertices `u : Fin (k + 1) → V` with positive edge weights
`≥ c_min` at each step, `(f (u 0) - f (u k))^2 ≤ (k / c_min) * ∑_{x,y} w(x,y) (f x - f y)^2`. -/
lemma path_sq_le_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hw_nn : ∀ x y, 0 ≤ w x y)
    {c_min : ℝ} (hc_pos : 0 < c_min) (f : V → ℝ)
    {k : ℕ} (u : Fin (k + 1) → V)
    (hstep : ∀ t : Fin k, c_min ≤ w (u t.castSucc) (u t.succ))
    (hinj : Function.Injective u) :
    (f (u 0) - f (u (Fin.last k))) ^ 2 ≤
      ((k : ℝ) / c_min) * ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by
  have htel : f (u 0) - f (u (Fin.last k)) =
      ∑ t : Fin k, (f (u t.castSucc) - f (u t.succ)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun i => u i.castSucc) (fun t => hstep t.castSucc)
        (fun a b h => Fin.castSucc_injective _ (hinj h))
      have h0 : u (0 : Fin (m + 1)).castSucc = u 0 := rfl
      rw [h0] at hsub
      have hsum_eq : (∑ t : Fin m, (f (u t.castSucc.castSucc) - f (u t.succ.castSucc))) =
          ∑ t : Fin m, (f (u t.castSucc.castSucc) - f (u t.castSucc.succ)) :=
        Finset.sum_congr rfl fun t _ => by
          have : t.succ.castSucc = t.castSucc.succ := Fin.ext rfl
          rw [this]
      rw [hsum_eq] at hsub
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hsucc]
      linarith
  have hcs : (∑ t : Fin k, (f (u t.castSucc) - f (u t.succ))) ^ 2 ≤
      (k : ℝ) * ∑ t : Fin k, (f (u t.castSucc) - f (u t.succ)) ^ 2 := by
    let a : Fin k → ℝ := fun t => f (u t.castSucc) - f (u t.succ)
    have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2) =
        2 * (k : ℝ) * (∑ i : Fin k, (a i) ^ 2) - 2 * (∑ i : Fin k, a i) ^ 2 := by
      have hterm : ∀ i j : Fin k, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 :=
        fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin k, ∑ _j : Fin k, (a i) ^ 2) = (k : ℝ) * ∑ i : Fin k, (a i) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have h2 : (∑ _i : Fin k, ∑ j : Fin k, (a j) ^ 2) = (k : ℝ) * ∑ i : Fin k, (a i) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h3 : (∑ i : Fin k, ∑ j : Fin k, 2 * a i * a j) = 2 * (∑ i : Fin k, a i) ^ 2 := by
        have : ∀ i : Fin k, (∑ j : Fin k, 2 * a i * a j) = (2 * a i) * ∑ j : Fin k, a j :=
          fun i => (Finset.mul_sum _ _ _).symm
        simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sq]
        ring
      rw [h1, h2, h3]; ring
    linarith
  have hweight : c_min * ∑ t : Fin k, (f (u t.castSucc) - f (u t.succ)) ^ 2 ≤
      ∑ t : Fin k, w (u t.castSucc) (u t.succ) * (f (u t.castSucc) - f (u t.succ)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (hstep t) (sq_nonneg _)
  -- Distinct steps map injectively to pairs `(u t.castSucc, u t.succ) ∈ V × V`!
  have hpair_inj : Function.Injective (fun t : Fin k => (u t.castSucc, u t.succ)) := by
    intro t₁ t₂ h
    have h1 := congr_arg Prod.fst h
    exact Fin.castSucc_injective _ (hinj h1)
  have hsum_le : (∑ t : Fin k, w (u t.castSucc) (u t.succ) * (f (u t.castSucc) - f (u t.succ)) ^ 2) ≤
      ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.univ.image (fun t : Fin k => (u t.castSucc, u t.succ)))
      (t := (Finset.univ : Finset (V × V)))
      (f := fun p : V × V => w p.1 p.2 * (f p.1 - f p.2) ^ 2)
      (Finset.subset_univ _) (fun p _ _ => mul_nonneg (hw_nn p.1 p.2) (sq_nonneg _))
    rw [Finset.sum_image (fun a _ b _ h => hpair_inj h)] at h1
    exact h1
  rw [htel]
  have hdiv : (∑ t : Fin k, (f (u t.castSucc) - f (u t.succ)) ^ 2) ≤
      (1 / c_min) * ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos]
    linarith [hweight.trans hsum_le]
  calc (∑ t : Fin k, (f (u t.castSucc) - f (u t.succ))) ^ 2
      ≤ (k : ℝ) * ∑ t : Fin k, (f (u t.castSucc) - f (u t.succ)) ^ 2 := hcs
    _ ≤ (k : ℝ) * ((1 / c_min) * ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)
    _ = ((k : ℝ) / c_min) * ∑ x : V, ∑ y : V, w x y * (f x - f y) ^ 2 := by ring

/-- Extract a simple (injective) path from any walk in a finite graph, preserving edge steps
and never increasing length. -/
lemma simple_path_of_walk {V : Type*} [DecidableEq V] {E : V → V → Prop} :
    ∀ {k : ℕ} (u : Fin (k + 1) → V),
      (∀ t : Fin k, E (u t.castSucc) (u t.succ)) →
      ∃ (m : ℕ) (v : Fin (m + 1) → V),
        m ≤ k ∧ v 0 = u 0 ∧ v (Fin.last m) = u (Fin.last k) ∧
        (∀ t : Fin m, E (v t.castSucc) (v t.succ)) ∧ Function.Injective v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hE
    by_cases hinj : Function.Injective u
    · exact ⟨k, u, le_rfl, rfl, rfl, hE, hinj⟩
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨i, j, hij_eq, hij_ne⟩
      -- Without loss of generality `i < j`.
      have hex_lt : ∃ a b : Fin (k + 1), a.1 < b.1 ∧ u a = u b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
        · exact ⟨i, j, hlt, hij_eq⟩
        · exact ⟨j, i, hgt, hij_eq.symm⟩
      rcases hex_lt with ⟨a, b, hab_lt, hab_eq⟩
      let gap : ℕ := b.1 - a.1
      have hgap_pos : 0 < gap := by omega
      let k' : ℕ := k - gap
      have hk'_lt : k' < k := by omega
      let u' : Fin (k' + 1) → V := fun t =>
        if ht : t.1 ≤ a.1 then u ⟨t.1, by omega⟩ else u ⟨t.1 + gap, by omega⟩
      have hu'_0 : u' 0 = u 0 := by
        simp [u']
      have hu'_last : u' (Fin.last k') = u (Fin.last k) := by
        dsimp only [u', Fin.last]
        split_ifs with h
        · have ha_eq : a.1 = k' := by omega
          have hb_eq : b.1 = k := by omega
          have h1 : (⟨k', by omega⟩ : Fin (k + 1)) = a := Fin.ext ha_eq.symm
          have h2 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = b := Fin.ext hb_eq.symm
          rw [h1, h2, hab_eq]
        · congr 1; ext; dsimp; omega
      have hE' : ∀ t : Fin k', E (u' t.castSucc) (u' t.succ) := by
        intro t
        simp only [u', Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : t.1 < a.1
        · have hle1 : t.1 ≤ a.1 := h1.le
          have hle2 : t.1 + 1 ≤ a.1 := h1
          simp only [hle1, hle2, ↓reduceDIte]
          exact hE ⟨t.1, by omega⟩
        · by_cases h2 : t.1 = a.1
          · have hle1 : t.1 ≤ a.1 := h2.le
            have hgt2 : ¬ t.1 + 1 ≤ a.1 := by omega
            simp only [hle1, hgt2, ↓reduceDIte]
            have ha_fin : (⟨t.1, by omega⟩ : Fin (k + 1)) = a := Fin.ext h2
            rw [ha_fin, hab_eq]
            have hb_lt : b.1 < k := by omega
            have hstep := hE ⟨b.1, hb_lt⟩
            have hb1 : (⟨b.1, hb_lt⟩ : Fin k).castSucc = b := Fin.ext rfl
            have hb2 : (⟨b.1, hb_lt⟩ : Fin k).succ = ⟨t.1 + 1 + gap, by omega⟩ := by
              ext; simp [gap]; omega
            rw [hb1, hb2] at hstep
            exact hstep
          · have hgt1 : ¬ t.1 ≤ a.1 := by omega
            have hgt2 : ¬ t.1 + 1 ≤ a.1 := by omega
            simp only [hgt1, hgt2, ↓reduceDIte]
            have hlt_k : t.1 + gap < k := by omega
            have hstep := hE ⟨t.1 + gap, hlt_k⟩
            have h2eq : (⟨t.1 + gap, hlt_k⟩ : Fin k).succ = ⟨t.1 + 1 + gap, by omega⟩ := by
              ext; simp; omega
            rw [h2eq] at hstep
            exact hstep
      rcases ih k' hk'_lt u' hE' with ⟨m, v, hm_le, hv0, hvlast, hvE, hvinj⟩
      exact ⟨m, v, hm_le.trans hk'_lt.le, hv0.trans hu'_0, hvlast.trans hu'_last, hvE, hvinj⟩

/-- Large-cube collar-sum domination `R_F ⪰ 0` (eq. (9.25)), factored cleanly from `t08_part2`. -/
lemma t08_part2_large_cube {d : ℕ} (C : FiniteRangeCoupling d) (b₀ r : ℕ) (hb₀ : 2 ≤ b₀)
    {c_b₀ : ℝ} (hc_b₀_pos : 0 < c_b₀)
    (W : ℕ) (hW : 2 * (b₀ + 2 * r) ≤ W)
    (f : latticeCube d W × Fin C.slotMult → ℝ) :
    let bPlus : ℕ := b₀ + 2 * r
    let Collar := latticeCollar d b₀ r
    let BigCube := latticeCube d W
    let n_collar : ℕ := (W - bPlus + 1) ^ d
    let shifts : Finset (Fin d → ℤ) := latticeCube d (W - bPlus + 1)
    let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite
    (c_b₀ / (n_collar : ℝ)) *
      ∑ s : shifts,
        ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
          (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) *
            (f (⟨fun j => p.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW p.1.2 s.2⟩, p.2) -
             f (⟨fun j => q.1.1 j + s.1 j + (r : ℤ),
                  mem_latticeCube_of_mem_collar_add_shift_two_mul hW q.1.2 s.2⟩, q.2)) ^ 2 ≤
    D_b₀ * ((W : ℝ) ^ (2 * d))⁻¹ *
      dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f) := by
  dsimp only
  let bPlus : ℕ := b₀ + 2 * r
  let Collar := latticeCollar d b₀ r
  let BigCube := latticeCube d W
  let n_collar : ℕ := (W - bPlus + 1) ^ d
  let shifts : Finset (Fin d → ℤ) := latticeCube d (W - bPlus + 1)
  let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite
  have hW_pos : 0 < W := by omega
  have hℓ_pos : 0 < C.slotMult := C.hS_pos
  have hcard_big : (Fintype.card (BigCube × Fin C.slotMult) : ℝ) = (W : ℝ) ^ d * (C.slotMult : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_latticeCube]
    push_cast; rfl
  have hcard_big_pos : (0 : ℝ) < (Fintype.card (BigCube × Fin C.slotMult) : ℝ) := by
    rw [hcard_big]; positivity
  let μ : ℝ := (∑ u : BigCube × Fin C.slotMult, f u) / (Fintype.card (BigCube × Fin C.slotMult) : ℝ)
  let g : BigCube × Fin C.slotMult → ℝ := fun u => f u - μ
  have hg_sum0 : ∑ u : BigCube × Fin C.slotMult, g u = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    field_simp [hcard_big_pos.ne']
    ring
  have hL_big_eq :
      dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f) =
        ((W : ℝ) ^ d * (C.slotMult : ℝ)) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
    rw [coreCompleteLaplacian, graphLaplacian_quadForm _ (fun _ _ => if_congr and_comm rfl rfl)]
    have hdiff : ∀ u v : BigCube × Fin C.slotMult,
        (if u.1.1 ∈ BigCube ∧ v.1.1 ∈ BigCube then (1 : ℝ) else 0) * (f u - f v) ^ 2 =
          (g u) ^ 2 - 2 * g u * g v + (g v) ^ 2 := fun u v => by
      simp only [u.1.2, v.1.2, and_self, ↓reduceIte, one_mul, g]
      ring
    simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ u : BigCube × Fin C.slotMult, ∑ _v : BigCube × Fin C.slotMult, (g u) ^ 2) =
        (Fintype.card (BigCube × Fin C.slotMult) : ℝ) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (∑ _u : BigCube × Fin C.slotMult, ∑ v : BigCube × Fin C.slotMult, (g v) ^ 2) =
        (Fintype.card (BigCube × Fin C.slotMult) : ℝ) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ u : BigCube × Fin C.slotMult, ∑ v : BigCube × Fin C.slotMult, 2 * g u * g v) = 0 := by
      have : ∀ u : BigCube × Fin C.slotMult,
          (∑ v : BigCube × Fin C.slotMult, 2 * g u * g v) = (2 * g u) * ∑ v, g v :=
        fun u => (Finset.mul_sum _ _ _).symm
      simp_rw [this, hg_sum0, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, h3, hcard_big]; ring
  let emb : shifts → Collar × Fin C.slotMult → BigCube × Fin C.slotMult := fun s p =>
    (⟨fun j => p.1.1 j + s.1 j + (r : ℤ),
      mem_latticeCube_of_mem_collar_add_shift_two_mul hW p.1.2 s.2⟩, p.2)
  have hstep_sq : ∀ (s : shifts) (p q : Collar × Fin C.slotMult),
      (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f (emb s p) - f (emb s q)) ^ 2 ≤
        C.J (q.1.1 - p.1.1) * ((g (emb s p)) ^ 2 + (g (emb s q)) ^ 2) := fun s p q => by
    have heq : f (emb s p) - f (emb s q) = g (emb s p) - g (emb s q) := by dsimp [g]; ring
    rw [heq]
    have h2 : (g (emb s p) - g (emb s q)) ^ 2 ≤ 2 * ((g (emb s p)) ^ 2 + (g (emb s q)) ^ 2) := by
      nlinarith [sq_nonneg (g (emb s p) + g (emb s q))]
    have hnn := C.hJ_nonneg (q.1.1 - p.1.1)
    nlinarith
  have hdeg_bd : ∀ p : Collar × Fin C.slotMult,
      (∑ q : Collar × Fin C.slotMult, C.J (q.1.1 - p.1.1)) ≤ (C.slotMult : ℝ) * C.wSite := by
    intro p
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hsite : (∑ q : Collar, C.J (q.1 - p.1.1)) ≤ C.wSite := by
      have hinj : Function.Injective (fun q : Collar => q.1 - p.1.1) := fun a b h =>
        Subtype.ext (sub_left_inj.mp h)
      calc ∑ q : Collar, C.J (q.1 - p.1.1)
          = ∑ v ∈ Finset.univ.image (fun q : Collar => q.1 - p.1.1), C.J v :=
            (Finset.sum_image (fun a _ b _ h => hinj h)).symm
        _ = ∑ v ∈ (Finset.univ.image (fun q : Collar => q.1 - p.1.1)) ∩ C.support, C.J v := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun v hv_img hnot => ?_
            have hv : v ∉ C.support := fun hs => hnot (Finset.mem_inter.mpr ⟨hv_img, hs⟩)
            by_contra hne
            have hpos : 0 < C.J v := lt_of_le_of_ne (C.hJ_nonneg v) (Ne.symm hne)
            exact hv ((C.hJ_support v).mpr hpos)
        _ ≤ ∑ v ∈ C.support, C.J v :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ => C.hJ_nonneg v
        _ = C.wSite := rfl
    exact mul_le_mul_of_nonneg_left hsite (Nat.cast_nonneg _)
  have hcollar_sum_bd :
      (∑ s : shifts, ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
        (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f (emb s p) - f (emb s q)) ^ 2) ≤
      2 * (C.slotMult : ℝ) * C.wSite * ((bPlus : ℝ) ^ d) *
        ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
    have h1 :
        (∑ s : shifts, ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
          (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f (emb s p) - f (emb s q)) ^ 2) ≤
        ∑ s : shifts, ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
          C.J (q.1.1 - p.1.1) * ((g (emb s p)) ^ 2 + (g (emb s q)) ^ 2) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
        hstep_sq s p q
    have hsym : ∀ s : shifts,
        (∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
          C.J (q.1.1 - p.1.1) * ((g (emb s p)) ^ 2 + (g (emb s q)) ^ 2)) =
        2 * ∑ p : Collar × Fin C.slotMult,
          (∑ q : Collar × Fin C.slotMult, C.J (q.1.1 - p.1.1)) * (g (emb s p)) ^ 2 := fun s => by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hswap :
          (∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
            C.J (q.1.1 - p.1.1) * (g (emb s q)) ^ 2) =
          ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
            C.J (q.1.1 - p.1.1) * (g (emb s p)) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          have := C.hJ_symm (p.1.1 - q.1.1); simp [neg_sub] at this; rw [this]
      rw [hswap, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
    have h2 :
        (∑ s : shifts, ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
          C.J (q.1.1 - p.1.1) * ((g (emb s p)) ^ 2 + (g (emb s q)) ^ 2)) ≤
        2 * (C.slotMult : ℝ) * C.wSite *
          ∑ s : shifts, ∑ p : Collar × Fin C.slotMult, (g (emb s p)) ^ 2 := by
      simp_rw [hsym]
      calc ∑ s : shifts, 2 * ∑ p : Collar × Fin C.slotMult,
              (∑ q : Collar × Fin C.slotMult, C.J (q.1.1 - p.1.1)) * (g (emb s p)) ^ 2
          ≤ ∑ s : shifts, 2 * ∑ p : Collar × Fin C.slotMult,
              ((C.slotMult : ℝ) * C.wSite) * (g (emb s p)) ^ 2 :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hdeg_bd p) (sq_nonneg _))
              (by norm_num)
        _ = 2 * (C.slotMult : ℝ) * C.wSite *
              ∑ s : shifts, ∑ p : Collar × Fin C.slotMult, (g (emb s p)) ^ 2 := by
            simp_rw [← Finset.mul_sum]; ring
    have hfiber :
        (∑ s : shifts, ∑ p : Collar × Fin C.slotMult, (g (emb s p)) ^ 2) ≤
        ((bPlus : ℝ) ^ d) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
      have hfiber_x : ∀ x : Collar,
          (∑ a : Fin C.slotMult, ∑ s : shifts, (g (emb s (x, a))) ^ 2) ≤
          ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
        intro x
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_le_sum fun a _ => ?_
        have hinj : Function.Injective (fun s : shifts => (emb s (x, a)).1) := by
          intro s₁ s₂ h
          ext j
          have hj := congr_fun (congr_arg Subtype.val h) j
          dsimp [emb] at hj
          omega
        calc ∑ s : shifts, (g (emb s (x, a))) ^ 2
            = ∑ y ∈ Finset.univ.image (fun s : shifts => (emb s (x, a)).1), (g (y, a)) ^ 2 := by
              change ∑ s : shifts, (g ((emb s (x, a)).1, a)) ^ 2 = _
              exact (Finset.sum_image (f := fun y : BigCube => (g (y, a)) ^ 2)
                (fun s₁ _ s₂ _ h => hinj h)).symm
          _ ≤ ∑ y : BigCube, (g (y, a)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      calc ∑ x : Collar, ∑ a : Fin C.slotMult, ∑ s : shifts, (g (emb s (x, a))) ^ 2
          ≤ ∑ _x : Collar, ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 :=
            Finset.sum_le_sum fun x _ => hfiber_x x
        _ = ((bPlus : ℝ) ^ d) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              show Collar = latticeCollar d b₀ r from rfl, card_latticeCollar, Nat.cast_pow]
    have hw_nn : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
    calc _ ≤ 2 * (C.slotMult : ℝ) * C.wSite *
            ∑ s : shifts, ∑ p : Collar × Fin C.slotMult, (g (emb s p)) ^ 2 := h1.trans h2
      _ ≤ 2 * (C.slotMult : ℝ) * C.wSite *
            (((bPlus : ℝ) ^ d) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2) :=
          mul_le_mul_of_nonneg_left hfiber (by positivity)
      _ = 2 * (C.slotMult : ℝ) * C.wSite * ((bPlus : ℝ) ^ d) *
            ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 := by ring
  have hn_ge : ((W : ℝ) / 2) ^ d ≤ (n_collar : ℝ) := by
    dsimp only [n_collar]
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have hnat : W ≤ 2 * (W - bPlus + 1) := by omega
    have hreal : (W : ℝ) ≤ 2 * ((W - bPlus + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hn_pos : (0 : ℝ) < (n_collar : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  have hinv_le : 1 / (n_collar : ℝ) ≤ (2 : ℝ) ^ d / (W : ℝ) ^ d := by
    rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
    rw [div_pow] at hn_ge
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hn_ge
    linarith
  have hg_sq_nn : 0 ≤ ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_nn : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
  rw [hL_big_eq]
  calc (c_b₀ / (n_collar : ℝ)) *
          ∑ s : shifts, ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
            (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) * (f (emb s p) - f (emb s q)) ^ 2
      ≤ (c_b₀ / (n_collar : ℝ)) *
          (2 * (C.slotMult : ℝ) * C.wSite * ((bPlus : ℝ) ^ d) *
            ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2) :=
        mul_le_mul_of_nonneg_left hcollar_sum_bd (by positivity)
    _ = (1 / (n_collar : ℝ)) * (2 * c_b₀ * (C.slotMult : ℝ) * C.wSite * ((bPlus : ℝ) ^ d) *
          ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2) := by ring
    _ ≤ ((2 : ℝ) ^ d / (W : ℝ) ^ d) * (2 * c_b₀ * (C.slotMult : ℝ) * C.wSite * ((bPlus : ℝ) ^ d) *
          ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = (2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite) * ((W : ℝ) ^ (2 * d))⁻¹ *
          (((W : ℝ) ^ d * (C.slotMult : ℝ)) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2) := by
        have hWne : (W : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hW_pos.ne')
        have hpow2 : (W : ℝ) ^ (2 * d) = ((W : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [pow_succ, hpow2]
        field_simp [hWne]
    _ ≤ D_b₀ * ((W : ℝ) ^ (2 * d))⁻¹ *
          (((W : ℝ) ^ d * (C.slotMult : ℝ)) * ∑ u : BigCube × Fin C.slotMult, (g u) ^ 2) := by
        have hD : 2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite ≤ D_b₀ := by
          dsimp [D_b₀]; linarith
        gcongr

/-- Part 2 of Target 08: general-`d ≥ 3` collar repair, `ker H_C ⊆ ker L_full`, `Q_C ⪰ 0`,
large-cube `R_F ⪰ 0`, and ferromagnetic sign preservation (eqs. (9.24)–(9.26)). -/
lemma t08_part2_collar_repair (d : ℕ) (C : FiniteRangeCoupling d) (b₀ : ℕ) (hb₀ : 2 ≤ b₀) :
    ∃ (r : ℕ) (c_b₀ : ℝ), 0 < c_b₀ ∧
      let bPlus : ℕ := b₀ + 2 * r
      let Core := latticeCube d b₀
      let Collar := latticeCollar d b₀ r
      let H_C := bondSlotLaplacian C Collar
      let L_full := coreCompleteLaplacian C.slotMult Core Collar
      let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite
      (∀ f : Collar × Fin C.slotMult → ℝ, H_C.mulVec f = 0 → L_full.mulVec f = 0) ∧
      (∀ f : Collar × Fin C.slotMult → ℝ,
        0 ≤ dotProduct f
          ((c_b₀ • H_C - (((b₀ : ℝ) ^ (2 * d))⁻¹ • L_full)).mulVec f)) ∧
      (∀ (W : ℕ) (hW : 2 * bPlus ≤ W),
        let BigCube := latticeCube d W
        let n_collar : ℕ := (W - bPlus + 1) ^ d
        let shifts : Finset (Fin d → ℤ) := latticeCube d (W - bPlus + 1)
        ∀ f : BigCube × Fin C.slotMult → ℝ,
          (c_b₀ / (n_collar : ℝ)) *
            ∑ s : shifts,
              ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
                (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) *
                  (f (⟨fun j => p.1.1 j + s.1 j + (r : ℤ),
                        mem_latticeCube_of_mem_collar_add_shift_two_mul hW p.1.2 s.2⟩, p.2) -
                   f (⟨fun j => q.1.1 j + s.1 j + (r : ℤ),
                        mem_latticeCube_of_mem_collar_add_shift_two_mul hW q.1.2 s.2⟩, q.2)) ^ 2 ≤
          D_b₀ * ((W : ℝ) ^ (2 * d))⁻¹ *
            dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f)) ∧
      (∀ (W L : ℕ) (β t : ℝ),
        2 * bPlus ≤ W → 2 * max W C.range < L →
        0 < β → 0 < t → t < β / (2 * c_b₀ * ((bPlus : ℝ) ^ d)) →
        ∀ v ∈ C.support,
          0 ≤ C.J v * (β - 2 * t * c_b₀ *
            ∏ a : Fin d, ((bPlus - (v a).natAbs : ℕ) : ℝ))) := by
  have hd_pos : 0 < d := by have := C.hd; omega
  have hℓ_pos : 0 < C.slotMult := C.hS_pos
  -- Choose generating words for each standard basis vector `e_a`.
  have hex_word : ∀ a : Fin d, ∃ l : List (Fin d → ℤ),
      (∀ v ∈ l, v ∈ C.support) ∧ l.sum = signedBasisVec d a true :=
    fun a => exists_support_word C (signedBasisVec d a true)
  choose word hword_mem hword_sum using hex_word
  -- Collar thickness `r`: maximum sup-norm of all prefixes of all `d` basis words.
  let r : ℕ := Finset.univ.sup fun a : Fin d =>
    (Finset.range ((word a).length + 1)).sup fun k =>
      Finset.univ.sup fun j : Fin d => (((word a).take k).sum j).natAbs
  let bPlus : ℕ := b₀ + 2 * r
  let Core := latticeCube d b₀
  let Collar := latticeCollar d b₀ r
  let H_C := bondSlotLaplacian C Collar
  let L_full := coreCompleteLaplacian C.slotMult Core Collar
  have hA_ne : C.support.Nonempty := support_nonempty C
  let c_min : ℝ := (C.support.image C.J).min' (hA_ne.image C.J)
  have hc_min_pos : 0 < c_min := by
    have hmem : c_min ∈ C.support.image C.J := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨v, hv, heq⟩
    rw [← heq]
    exact (C.hJ_support v).mp hv
  have hc_min_le : ∀ v ∈ C.support, c_min ≤ C.J v := fun v hv =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem C.J hv)
  -- Key graph connectivity on `Collar × Fin ℓ`: every two core slots are connected by a walk
  -- of positive-weight bonds (`C.J ≥ c_min`).
  let E : (Collar × Fin C.slotMult) → (Collar × Fin C.slotMult) → Prop :=
    fun p q => q.1.1 - p.1.1 ∈ C.support
  have hE_symm : ∀ p q, E p q → E q p := fun p q h => by
    dsimp [E] at h ⊢
    rw [C.hJ_support, ← C.hJ_symm, neg_sub, ← C.hJ_support]
    exact h
  -- Reachability relation on `Collar × Fin ℓ`.
  let Reach : (Collar × Fin C.slotMult) → (Collar × Fin C.slotMult) → Prop :=
    fun p q => ∃ (k : ℕ) (u : Fin (k + 1) → Collar × Fin C.slotMult),
      u 0 = p ∧ u (Fin.last k) = q ∧ ∀ t : Fin k, E (u t.castSucc) (u t.succ)
  have hReach_refl : ∀ p, Reach p p := fun p => ⟨0, fun _ => p, rfl, rfl, fun t => Fin.elim0 t⟩
  have hReach_symm : ∀ {p q}, Reach p q → Reach q p := by
    rintro p q ⟨k, u, hu0, hulast, hstep⟩
    refine ⟨k, fun i => u i.rev, ?_, ?_, ?_⟩
    · simpa [Fin.rev_zero] using hulast
    · simpa [Fin.rev_last] using hu0
    · intro t
      have h1 := hstep t.rev
      have heq1 : t.rev.castSucc = t.succ.rev := by ext; simp [Fin.rev]
      have heq2 : t.rev.succ = t.castSucc.rev := by ext; simp [Fin.rev]; omega
      rw [heq1, heq2] at h1
      exact hE_symm _ _ h1
  have hReach_trans : ∀ {p q w}, Reach p q → Reach q w → Reach p w := by
    rintro p q w ⟨k₁, u₁, h10, h1l, hs1⟩ ⟨k₂, u₂, h20, h2l, hs2⟩
    refine ⟨k₁ + k₂, fun i =>
      if hi : i.1 ≤ k₁ then u₁ ⟨i.1, by omega⟩ else u₂ ⟨i.1 - k₁, by omega⟩, ?_, ?_, ?_⟩
    · simp [h10]
    · dsimp only [Fin.last]
      split_ifs with h
      · have hk2 : k₂ = 0 := by omega
        subst hk2
        have h1 : (⟨k₁ + 0, Nat.lt_succ_self (k₁ + 0)⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; simp
        have h2 : (0 : Fin 1) = Fin.last 0 := rfl
        rw [h1, h1l, ← h20, h2, h2l]
      · have heq : (⟨k₁ + k₂ - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
          ext; simp
        rw [heq, h2l]
    · intro t
      by_cases h1 : t.1 < k₁
      · have hle1 : t.1 ≤ k₁ := h1.le
        have hle2 : t.1 + 1 ≤ k₁ := h1
        simp only [Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
        exact hs1 ⟨t.1, h1⟩
      · by_cases h2 : t.1 = k₁
        · have hle1 : t.1 ≤ k₁ := h2.le
          have hgt2 : ¬ t.1 + 1 ≤ k₁ := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hle1, hgt2, ↓reduceDIte]
          have hf1 : (⟨t.1, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := Fin.ext h2
          rw [hf1, h1l, ← h20]
          have hpos2 : 0 < k₂ := by omega
          have hs := hs2 ⟨0, hpos2⟩
          have hf2 : (⟨0, hpos2⟩ : Fin k₂).succ = ⟨t.1 + 1 - k₁, by omega⟩ := by
            ext; simp; omega
          rw [hf2] at hs
          exact hs
        · have hgt1 : ¬ t.1 ≤ k₁ := by omega
          have hgt2 : ¬ t.1 + 1 ≤ k₁ := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hgt1, hgt2, ↓reduceDIte]
          have hlt2 : t.1 - k₁ < k₂ := by omega
          have hs := hs2 ⟨t.1 - k₁, hlt2⟩
          have hf2 : (⟨t.1 - k₁, hlt2⟩ : Fin k₂).succ = ⟨t.1 + 1 - k₁, by omega⟩ := by
            ext; simp; omega
          rw [hf2] at hs
          exact hs
  -- Coordinate step along `word a` inside `Collar` connecting `(x, s)` to `(x + e_a, s')`!
  have hstep_basis : ∀ (x : Fin d → ℤ) (hx : x ∈ Core) (a : Fin d)
      (hxa : x + signedBasisVec d a true ∈ Core) (s s' : Fin C.slotMult),
      Reach (⟨x, mem_latticeCollar_iff.mpr fun j => by
          have := mem_latticeCube_iff.mp hx j; omega⟩, s)
        (⟨x + signedBasisVec d a true, mem_latticeCollar_iff.mpr fun j => by
          have := mem_latticeCube_iff.mp hxa j; omega⟩, s') := by
    intro x hx a hxa s s'
    have hne : (word a).length ≠ 0 := by
      intro h0
      have hnil : word a = [] := List.eq_nil_of_length_eq_zero h0
      have hsum := hword_sum a
      rw [hnil, List.sum_nil] at hsum
      have := congr_fun hsum a
      simp [signedBasisVec] at this
    have hpos : 0 < (word a).length := Nat.pos_of_ne_zero hne
    have hpref_mem : ∀ k : ℕ, k ≤ (word a).length →
        x + ((word a).take k).sum ∈ Collar := by
      intro k hk
      rw [mem_latticeCollar_iff]
      intro j
      have hxj := mem_latticeCube_iff.mp hx j
      have hnat_le : (((word a).take k).sum j).natAbs ≤ r := by
        have h1 : (((word a).take k).sum j).natAbs ≤
            Finset.univ.sup fun j' : Fin d => (((word a).take k).sum j').natAbs :=
          Finset.le_sup (f := fun j' : Fin d => (((word a).take k).sum j').natAbs) (Finset.mem_univ j)
        have h2 : (Finset.univ.sup fun j' : Fin d => (((word a).take k).sum j').natAbs) ≤
            (Finset.range ((word a).length + 1)).sup fun k' =>
              Finset.univ.sup fun j' : Fin d => (((word a).take k').sum j').natAbs :=
          Finset.le_sup
            (f := fun k' => Finset.univ.sup fun j' : Fin d => (((word a).take k').sum j').natAbs)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        have h3 := Finset.le_sup
          (f := fun a' : Fin d =>
            (Finset.range ((word a').length + 1)).sup fun k' =>
              Finset.univ.sup fun j' : Fin d => (((word a').take k').sum j').natAbs)
          (Finset.mem_univ a)
        exact h1.trans (h2.trans h3)
      have habs : -((r : ℤ)) ≤ ((word a).take k).sum j ∧ ((word a).take k).sum j ≤ (r : ℤ) := by
        omega
      simp only [Pi.add_apply]
      omega
    refine ⟨(word a).length, fun i =>
      (⟨x + ((word a).take i.1).sum, hpref_mem i.1 (Nat.le_of_lt_succ i.2)⟩,
       if i.1 = 0 then s else s'), ?_, ?_, ?_⟩
    · ext
      · simp
      · simp
    · ext
      · simp [List.take_length, hword_sum a]
      · simp [hne]
    · intro t
      dsimp only [E]
      have htake : ((word a).take (t.1 + 1)).sum =
          ((word a).take t.1).sum + (word a)[t.1]'t.2 := by
        rw [List.take_succ_eq_append_getElem t.2, List.sum_append, List.sum_singleton]
      have hdiff : (x + ((word a).take (t.1 + 1)).sum) - (x + ((word a).take t.1).sum) =
          (word a)[t.1]'t.2 := by
        rw [htake]; abel
      simpa [hdiff] using hword_mem a _ (List.getElem_mem t.2)
  -- Every core slot `(x, s)` is reachable from `(0, ⟨0, hℓ_pos⟩)`!
  have h0_core : (0 : Fin d → ℤ) ∈ Core :=
    mem_latticeCube_iff.mpr fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩
  have h0_collar : (0 : Fin d → ℤ) ∈ Collar :=
    mem_latticeCollar_iff.mpr fun _ => by simp only [Pi.zero_apply]; omega
  let root : Collar × Fin C.slotMult := (⟨0, h0_collar⟩, ⟨0, hℓ_pos⟩)
  have hreach_core : ∀ p : Collar × Fin C.slotMult, p.1.1 ∈ Core → Reach root p := by
    intro ⟨⟨x, hx_col⟩, s⟩ hx_core
    -- First connect `(0, 0)` to `(x, s)` by stepping along each coordinate `0, ..., d-1`,
    -- and if `x = 0` use a 2-step excursion `(0, 0) → (e_0, 0) → (0, s)`!
    have hsame_site : ∀ (y : Fin d → ℤ) (hy : y ∈ Core) (hyc : y ∈ Collar) (s₁ s₂ : Fin C.slotMult),
        Reach (⟨y, hyc⟩, s₁) (⟨y, hyc⟩, s₂) := by
      intro y hy hyc s₁ s₂
      let a₀ : Fin d := ⟨0, hd_pos⟩
      by_cases hy0 : y a₀ = 0
      · have hya : y + signedBasisVec d a₀ true ∈ Core := by
          rw [mem_latticeCube_iff]
          intro j
          have hj := mem_latticeCube_iff.mp hy j
          by_cases hja : j = a₀
          · subst hja; simp [signedBasisVec, hy0]; omega
          · simp [signedBasisVec, hja]; exact hj
        exact hReach_trans (hstep_basis y hy a₀ hya s₁ s₂)
          (hReach_symm (hstep_basis y hy a₀ hya s₂ s₂))
      · let y' : Fin d → ℤ := y - signedBasisVec d a₀ true
        have hy' : y' ∈ Core := by
          rw [mem_latticeCube_iff]
          intro j
          have hj := mem_latticeCube_iff.mp hy j
          by_cases hja : j = a₀
          · subst hja; simp [y', signedBasisVec]; omega
          · simp [y', signedBasisVec, hja]; exact hj
        have hy'a : y' + signedBasisVec d a₀ true = y := by dsimp [y']; abel
        have h1 := hstep_basis y' hy' a₀ (by rw [hy'a]; exact hy) s₁ s₁
        have h2 := hstep_basis y' hy' a₀ (by rw [hy'a]; exact hy) s₁ s₂
        have hstep1 : Reach (⟨y, hyc⟩, s₁)
            (⟨y', mem_latticeCollar_iff.mpr fun j => by have := mem_latticeCube_iff.mp hy' j; omega⟩, s₁) := by
          have h1' := hReach_symm h1
          convert h1' using 2
          ext j; exact (congr_fun hy'a j).symm
        have hstep2 : Reach
            (⟨y', mem_latticeCollar_iff.mpr fun j => by have := mem_latticeCube_iff.mp hy' j; omega⟩, s₁)
            (⟨y, hyc⟩, s₂) := by
          convert h2 using 2
          ext j; exact (congr_fun hy'a j).symm
        exact hReach_trans hstep1 hstep2
    -- Now induct on `∑ j, (x j).toNat` to walk from `0` to `x` inside `Core`!
    have hwalk_from_zero : ∀ (n : ℕ) (y : Fin d → ℤ) (hy : y ∈ Core) (hyc : y ∈ Collar),
        (∑ j : Fin d, (y j).toNat) = n → Reach root (⟨y, hyc⟩, ⟨0, hℓ_pos⟩) := by
      intro n
      induction n with
      | zero =>
        intro y hy hyc hsum0
        have hy0 : y = 0 := by
          funext j
          have hj := (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j)
          have hnn := (mem_latticeCube_iff.mp hy j).1
          simp only [Pi.zero_apply]
          omega
        have heq : (⟨y, hyc⟩, ⟨0, hℓ_pos⟩) = root := by
          ext j
          · exact congr_fun hy0 j
          · rfl
        rw [heq]; exact hReach_refl root
      | succ m ih =>
        intro y hy hyc hsum
        have hex : ∃ a : Fin d, 0 < (y a).toNat := by
          by_contra hnot; push Not at hnot
          have h0 : ∑ j : Fin d, (y j).toNat = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hnot j)
          omega
        rcases hex with ⟨a, ha_pos⟩
        let y' : Fin d → ℤ := y - signedBasisVec d a true
        have hy' : y' ∈ Core := by
          rw [mem_latticeCube_iff]
          intro j
          have hj := mem_latticeCube_iff.mp hy j
          by_cases hja : j = a
          · subst hja; simp [y', signedBasisVec]; omega
          · simp [y', signedBasisVec, hja]; exact hj
        have hy'c : y' ∈ Collar :=
          mem_latticeCollar_iff.mpr fun j => by have := mem_latticeCube_iff.mp hy' j; omega
        have hsum' : ∑ j : Fin d, (y' j).toNat = m := by
          have hsplit : ∀ j : Fin d, (y' j).toNat = if j = a then (y a).toNat - 1 else (y j).toNat := by
            intro j
            have hj := mem_latticeCube_iff.mp hy j
            by_cases hja : j = a
            · subst hja; simp [y', signedBasisVec]
            · simp [y', signedBasisVec, hja]
          have hrew : (∑ j : Fin d, (y' j).toNat) + 1 = ∑ j : Fin d, (y j).toNat := by
            rw [← Finset.add_sum_erase Finset.univ (fun j => (y' j).toNat) (Finset.mem_univ a),
              ← Finset.add_sum_erase Finset.univ (fun j => (y j).toNat) (Finset.mem_univ a)]
            have h1 : (y' a).toNat + 1 = (y a).toNat := by rw [hsplit a]; simp; omega
            have h2 : ∑ j ∈ Finset.univ.erase a, (y' j).toNat =
                ∑ j ∈ Finset.univ.erase a, (y j).toNat :=
              Finset.sum_congr rfl fun j hj => by simp [hsplit j, Finset.ne_of_mem_erase hj]
            omega
          omega
        have hprev := ih y' hy' hy'c hsum'
        have hy'a : y' + signedBasisVec d a true = y := by dsimp [y']; abel
        have hnext := hstep_basis y' hy' a (by rw [hy'a]; exact hy) ⟨0, hℓ_pos⟩ ⟨0, hℓ_pos⟩
        have hnext' : Reach (⟨y', hy'c⟩, ⟨0, hℓ_pos⟩) (⟨y, hyc⟩, ⟨0, hℓ_pos⟩) := by
          convert hnext using 2
          ext j; exact (congr_fun hy'a j).symm
        exact hReach_trans hprev hnext'
    exact hReach_trans (hwalk_from_zero _ x hx_core hx_col rfl) (hsame_site x hx_core hx_col ⟨0, hℓ_pos⟩ s)
  -- Hence every two core slots `p, q` are connected by a SIMPLE path of length `≤ |Collar × Fin ℓ|`!
  let M_len : ℕ := Fintype.card (Collar × Fin C.slotMult)
  have hsimple_core : ∀ p q : Collar × Fin C.slotMult, p.1.1 ∈ Core → q.1.1 ∈ Core →
      ∃ (m : ℕ) (v : Fin (m + 1) → Collar × Fin C.slotMult),
        m ≤ M_len ∧ v 0 = p ∧ v (Fin.last m) = q ∧
        (∀ t : Fin m, E (v t.castSucc) (v t.succ)) ∧ Function.Injective v := by
    intro p q hp hq
    rcases hReach_trans (hReach_symm (hreach_core p hp)) (hreach_core q hq) with ⟨k, u, hu0, hul, hs⟩
    rcases simple_path_of_walk u hs with ⟨m, v, _, hv0, hvl, hvs, hvinj⟩
    have hm_le : m ≤ M_len := by
      have hcard := Fintype.card_le_of_injective v hvinj
      simp only [Fintype.card_fin] at hcard
      omega
    exact ⟨m, v, hm_le, hv0.trans hu0, hvl.trans hul, hvs, hvinj⟩
  -- Define explicit positive `c_b₀` from the path Cauchy–Schwarz bound!
  let c_b₀ : ℝ := ((C.slotMult : ℝ) ^ 2 * (M_len : ℝ) / c_min) + 1
  have hc_b₀_pos : 0 < c_b₀ := by dsimp [c_b₀]; positivity
  refine ⟨r, c_b₀, hc_b₀_pos, ?_, ?_, ?_, ?_⟩
  · -- (a) `ker H_C ⊆ ker L_full`
    intro f hf0
    have hqf0 : dotProduct f (H_C.mulVec f) = 0 := by rw [hf0, dotProduct_zero]
    rw [show H_C = bondSlotLaplacian C Collar from rfl, bondSlotLaplacian,
      graphLaplacian_quadForm _ (fun p q => by
        have := C.hJ_symm (q.1.1 - p.1.1); simpa [neg_sub] using this.symm)] at hqf0
    have hsum0 : ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
        C.J (q.1.1 - p.1.1) * (f p - f q) ^ 2 = 0 := by linarith
    have hconst_core : ∀ p q : Collar × Fin C.slotMult, p.1.1 ∈ Core → q.1.1 ∈ Core → f p = f q := by
      intro p q hp hq
      rcases hsimple_core p q hp hq with ⟨m, v, _, hv0, hvl, hvs, hvinj⟩
      have hsq := path_sq_le_quadForm (fun a b : Collar × Fin C.slotMult => C.J (b.1.1 - a.1.1))
        (fun _ _ => C.hJ_nonneg _) hc_min_pos f v (fun t => hc_min_le _ (hvs t)) hvinj
      rw [hv0, hvl, hsum0, mul_zero] at hsq
      have hdiff0 : f p - f q = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
    funext p
    rw [coreCompleteLaplacian, graphLaplacian_mulVec_apply]
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · rw [hconst_core p q h.1 h.2, sub_self, mul_zero]
    · rw [zero_mul]
  · -- (b) `Q_C = c_b₀ • H_C - b₀^(-2d) • L_full ⪰ 0`
    intro f
    have hsplit : dotProduct f ((c_b₀ • H_C - (((b₀ : ℝ) ^ (2 * d))⁻¹ • L_full)).mulVec f) =
        c_b₀ * dotProduct f (H_C.mulVec f) - (((b₀ : ℝ) ^ (2 * d))⁻¹) * dotProduct f (L_full.mulVec f) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hsplit, sub_nonneg]
    rw [show H_C = bondSlotLaplacian C Collar from rfl, bondSlotLaplacian,
      graphLaplacian_quadForm _ (fun p q => by
        have := C.hJ_symm (q.1.1 - p.1.1); simpa [neg_sub] using this.symm)]
    rw [show L_full = coreCompleteLaplacian C.slotMult Core Collar from rfl, coreCompleteLaplacian,
      graphLaplacian_quadForm _ (fun p q => by
        by_cases hp : p.1.1 ∈ Core <;> by_cases hq : q.1.1 ∈ Core <;> simp [hp, hq])]
    set E_H : ℝ := ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
      C.J (q.1.1 - p.1.1) * (f p - f q) ^ 2
    have hE_H_nn : 0 ≤ E_H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (C.hJ_nonneg _) (sq_nonneg _)
    have hpair_bd : ∀ p q : Collar × Fin C.slotMult,
        (if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) * (f p - f q) ^ 2 ≤
          (if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) * (((M_len : ℝ) / c_min) * E_H) := by
      intro p q
      by_cases h : p.1.1 ∈ Core ∧ q.1.1 ∈ Core
      · simp only [h, and_self, ↓reduceIte, one_mul]
        rcases hsimple_core p q h.1 h.2 with ⟨m, v, hm_le, hv0, hvl, hvs, hvinj⟩
        have hsq := path_sq_le_quadForm (fun a b : Collar × Fin C.slotMult => C.J (b.1.1 - a.1.1))
          (fun _ _ => C.hJ_nonneg _) hc_min_pos f v (fun t => hc_min_le _ (hvs t)) hvinj
        rw [hv0, hvl] at hsq
        have hsq' : (f p - f q) ^ 2 ≤ ((m : ℝ) / c_min) * E_H := hsq
        have hm_real : (m : ℝ) / c_min ≤ (M_len : ℝ) / c_min :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hm_le) hc_min_pos.le
        exact hsq'.trans (mul_le_mul_of_nonneg_right hm_real hE_H_nn)
      · simp only [h, ↓reduceIte, zero_mul, le_rfl]
    have hcard_core_collar :
        (∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
          (if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0)) =
        ((b₀ : ℝ) ^ d * (C.slotMult : ℝ)) ^ 2 := by
      have hfactor : ∀ p : Collar × Fin C.slotMult,
          (∑ q : Collar × Fin C.slotMult, if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) =
          (if p.1.1 ∈ Core then (1 : ℝ) else 0) *
            ∑ q : Collar × Fin C.slotMult, if q.1.1 ∈ Core then (1 : ℝ) else 0 := fun p => by
        by_cases hp : p.1.1 ∈ Core <;> simp [hp]
      simp_rw [hfactor, ← Finset.sum_mul, ← sq]
      have h1 : (∑ p : Collar × Fin C.slotMult, if p.1.1 ∈ Core then (1 : ℝ) else 0) =
          (b₀ : ℝ) ^ d * (C.slotMult : ℝ) := by
        rw [Fintype.sum_prod_type]
        change ∑ x : Collar, ∑ _s : Fin C.slotMult, (if x.1 ∈ Core then (1 : ℝ) else 0) = _
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        have hsub : Core ⊆ Collar := fun x hx =>
          mem_latticeCollar_iff.mpr fun j => by have := mem_latticeCube_iff.mp hx j; omega
        have hcnt : (∑ x : Collar, if x.1 ∈ Core then (1 : ℝ) else 0) = (Core.card : ℝ) := by
          rw [Finset.sum_boole]
          congr 1
          have hbij : (Finset.univ.filter fun x : Collar => x.1 ∈ Core).card = Core.card := by
            refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
              (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, hsub hy⟩, by simp [hy], rfl⟩)
          exact hbij
        rw [hcnt, show Core = latticeCube d b₀ from rfl, card_latticeCube, Nat.cast_pow]
        ring
      rw [h1]
    have hL_le : (∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
        (if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) * (f p - f q) ^ 2) ≤
        ((b₀ : ℝ) ^ d * (C.slotMult : ℝ)) ^ 2 * (((M_len : ℝ) / c_min) * E_H) := by
      calc _ ≤ ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
              (if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) * (((M_len : ℝ) / c_min) * E_H) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpair_bd p q
        _ = (∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
              if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) * (((M_len : ℝ) / c_min) * E_H) := by
            simp_rw [← Finset.sum_mul]
        _ = ((b₀ : ℝ) ^ d * (C.slotMult : ℝ)) ^ 2 * (((M_len : ℝ) / c_min) * E_H) := by
            rw [hcard_core_collar]
    have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by positivity
    have hpow : ((b₀ : ℝ) ^ d) ^ 2 = (b₀ : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
    calc ((b₀ : ℝ) ^ (2 * d))⁻¹ * ((1 / 2 : ℝ) *
            ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
              (if p.1.1 ∈ Core ∧ q.1.1 ∈ Core then (1 : ℝ) else 0) * (f p - f q) ^ 2)
        ≤ ((b₀ : ℝ) ^ (2 * d))⁻¹ * ((1 / 2 : ℝ) *
            (((b₀ : ℝ) ^ d * (C.slotMult : ℝ)) ^ 2 * (((M_len : ℝ) / c_min) * E_H))) := by
          gcongr
      _ = ((C.slotMult : ℝ) ^ 2 * (M_len : ℝ) / c_min) * ((1 / 2 : ℝ) * E_H) := by
          rw [mul_pow, hpow]
          have hne : (b₀ : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ hb₀_pos.ne'
          field_simp [hne, hc_min_pos.ne']
      _ ≤ c_b₀ * ((1 / 2 : ℝ) * E_H) := by
          have hc_le : (C.slotMult : ℝ) ^ 2 * (M_len : ℝ) / c_min ≤ c_b₀ := by dsimp [c_b₀]; linarith
          exact mul_le_mul_of_nonneg_right hc_le (by positivity)
  · -- (c) Large-cube domination `R_F ⪰ 0` (eq. (9.25))
    intro W hW
    dsimp only
    intro f
    exact t08_part2_large_cube C b₀ r hb₀ hc_b₀_pos W hW f
  · -- (d) Ferromagnetic sign preservation (eq. (9.26))
    intro W L β t _ _ hβ ht_pos ht_lt v _
    refine mul_nonneg (C.hJ_nonneg v) ?_
    have hprod_le : (∏ a : Fin d, ((bPlus - (v a).natAbs : ℕ) : ℝ)) ≤ (bPlus : ℝ) ^ d := by
      calc (∏ a : Fin d, ((bPlus - (v a).natAbs : ℕ) : ℝ))
          ≤ ∏ _a : Fin d, (bPlus : ℝ) := by
            gcongr with a _
            exact Nat.cast_le.mpr (Nat.sub_le bPlus _)
        _ = (bPlus : ℝ) ^ d := by simp
    have hbPlus_pos : (0 : ℝ) < (bPlus : ℝ) := by dsimp [bPlus]; positivity
    have hlt : 2 * t * c_b₀ * ((bPlus : ℝ) ^ d) < β := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c_b₀ * ((bPlus : ℝ) ^ d))).mp ht_lt
      linarith
    have hle : 2 * t * c_b₀ * (∏ a : Fin d, ((bPlus - (v a).natAbs : ℕ) : ℝ)) ≤
        2 * t * c_b₀ * ((bPlus : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith

/-! ### Parts 3–5: Klein's inequality, single-radius analytic contradiction, and interval moments -/

/-- Part 3 of Target 08: Klein's relative entropy inequality in eigen-overlap form. -/
lemma t08_part3_klein (n : ℕ) (p q : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hW_nn : ∀ i j, 0 ≤ W i j)
    (hW_row : ∀ i, ∑ j, W i j = 1) (hW_col : ∀ j, ∑ i, W i j = 1) :
    ∑ i, p i - ∑ j, q j ≤ ∑ i, ∑ j, W i j * (p i * Real.log (p i / q j)) := by
  have hpt : ∀ i j : Fin n, p i - q j ≤ p i * Real.log (p i / q j) := fun i j => by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq j) (hp i))
    have hinv : Real.log (q j / p i) = -Real.log (p i / q j) := by
      rw [Real.log_div (hq j).ne' (hp i).ne', Real.log_div (hp i).ne' (hq j).ne']
      ring
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hp i).le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp i).ne'] at hmul
    linarith
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, W i j * (p i - q j) = ∑ i, p i - ∑ j, q j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hW_row i, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hW_col j, one_mul]
  rw [← hsum_eq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hpt i j) (hW_nn i j)

/-- Part 4 of Target 08: single-radius real-analytic contradiction (eq. (9.32)). -/
lemma t08_part4_single_radius (S m m' : ℝ) (v : ℝ → ℝ)
    (hm : 0 < m) (hm'_nn : 0 ≤ m') (hm'_le : m' ≤ m) (hm_le : m ≤ S)
    (hv_an : AnalyticOnNhd ℝ v (Set.Ioi 0))
    (hv_tail : ∀ x > 2 * S, v x = x * m - m ^ 2)
    (hv_lb : ∀ x > 0, max (x * m - m ^ 2) (x * m' - m' ^ 2) ≤ v x) :
    m' = m := by
  let g : ℝ → ℝ := fun x => x * m - m ^ 2
  have hg_an : AnalyticOnNhd ℝ g (Set.Ioi 0) :=
    (analyticOnNhd_id.mul analyticOnNhd_const).sub analyticOnNhd_const
  let x₀ : ℝ := 2 * S + 1
  have hx₀_pos : x₀ ∈ Set.Ioi (0 : ℝ) := show (0 : ℝ) < 2 * S + 1 by linarith
  have hev : v =ᶠ[𝓝 x₀] g := by
    have hmem : Set.Ioi (2 * S) ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds (show 2 * S < 2 * S + 1 by linarith)
    exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi (2 * S), hmem, fun x hx => hv_tail x hx⟩
  have hv_eq : Set.EqOn v g (Set.Ioi 0) :=
    hv_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_Ioi hx₀_pos hev
  by_contra hne
  have hlt : m' < m := lt_of_le_of_ne hm'_le hne
  let x : ℝ := (m + m') / 2
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have h1 : x * m' - m' ^ 2 ≤ v x := (le_max_right _ _).trans (hv_lb x hx_pos)
  rw [hv_eq hx_pos] at h1
  dsimp only [g, x] at h1
  nlinarith

/-- Part 5 of Target 08: interval moment integral `(1/2) ∫_{-1}^1 y^k dy` (eq. (9.35)). -/
lemma t08_part5_interval_moment (k : ℕ) :
    (1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k =
      if Even k then ((k + 1 : ℝ))⁻¹ else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow]
  rw [one_pow]
  by_cases he : Even k
  · simp only [he, ↓reduceIte]
    have hodd : Odd (k + 1) := he.add_one
    rw [hodd.neg_one_pow]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  · simp only [he, ↓reduceIte]
    have hodd : Odd k := Nat.not_even_iff_odd.mp he
    have heven : Even (k + 1) := hodd.add_one
    rw [heven.neg_one_pow]
    ring

theorem t08_collar_laplacian_isolated_corner_and_spherical_engines :
    (Matrix.det (Matrix.of ![cornerGen1, cornerGen2, cornerGen3]) = 1 ∧
      ∀ b₀ : ℕ, 2 ≤ b₀ →
        (0 : Fin 3 → ℤ) ∈ latticeCube 3 b₀ ∧
        (∀ v ∈ cornerCounterexampleSupport, v ∉ latticeCube 3 b₀) ∧
        let v₀ : latticeCube 3 b₀ × Fin 1 → ℝ := fun p => if p.1.1 = 0 then 1 else 0
        dotProduct v₀
          ((bondSlotLaplacian cornerCounterexample3D (latticeCube 3 b₀)).mulVec v₀) = 0 ∧
        0 < dotProduct v₀
          ((coreCompleteLaplacian 1 (latticeCube 3 b₀) (latticeCube 3 b₀)).mulVec v₀)) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (b₀ : ℕ), 2 ≤ b₀ →
      ∃ (r : ℕ) (c_b₀ : ℝ), 0 < c_b₀ ∧
        let bPlus : ℕ := b₀ + 2 * r
        let Core := latticeCube d b₀
        let Collar := latticeCollar d b₀ r
        let H_C := bondSlotLaplacian C Collar
        let L_full := coreCompleteLaplacian C.slotMult Core Collar
        let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite
        (∀ f : Collar × Fin C.slotMult → ℝ, H_C.mulVec f = 0 → L_full.mulVec f = 0) ∧
        (∀ f : Collar × Fin C.slotMult → ℝ,
          0 ≤ dotProduct f
            ((c_b₀ • H_C - (((b₀ : ℝ) ^ (2 * d))⁻¹ • L_full)).mulVec f)) ∧
        (∀ (W : ℕ) (hW : 2 * bPlus ≤ W),
          let BigCube := latticeCube d W
          let n_collar : ℕ := (W - bPlus + 1) ^ d
          let shifts : Finset (Fin d → ℤ) := latticeCube d (W - bPlus + 1)
          ∀ f : BigCube × Fin C.slotMult → ℝ,
            (c_b₀ / (n_collar : ℝ)) *
              ∑ s : shifts,
                ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
                  (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) *
                    (f (⟨fun j => p.1.1 j + s.1 j + (r : ℤ),
                          mem_latticeCube_of_mem_collar_add_shift_two_mul hW p.1.2 s.2⟩, p.2) -
                     f (⟨fun j => q.1.1 j + s.1 j + (r : ℤ),
                          mem_latticeCube_of_mem_collar_add_shift_two_mul hW q.1.2 s.2⟩, q.2)) ^ 2 ≤
            D_b₀ * ((W : ℝ) ^ (2 * d))⁻¹ *
              dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f)) ∧
        (∀ (W L : ℕ) (β t : ℝ),
          2 * bPlus ≤ W → 2 * max W C.range < L →
          0 < β → 0 < t → t < β / (2 * c_b₀ * ((bPlus : ℝ) ^ d)) →
          ∀ v ∈ C.support,
            0 ≤ C.J v * (β - 2 * t * c_b₀ *
              ∏ a : Fin d, ((bPlus - (v a).natAbs : ℕ) : ℝ)))) ∧
    (∀ (n : ℕ) (p q : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, 0 < p i) → (∀ j, 0 < q j) →
      (∀ i j, 0 ≤ W i j) →
      (∀ i, ∑ j, W i j = 1) → (∀ j, ∑ i, W i j = 1) →
      ∑ i, p i - ∑ j, q j ≤ ∑ i, ∑ j, W i j * (p i * Real.log (p i / q j))) ∧
    (∀ (S m m' : ℝ) (v : ℝ → ℝ),
      0 < m → 0 ≤ m' → m' ≤ m → m ≤ S →
      AnalyticOnNhd ℝ v (Set.Ioi 0) →
      (∀ x > 2 * S, v x = x * m - m ^ 2) →
      (∀ x > 0, max (x * m - m ^ 2) (x * m' - m' ^ 2) ≤ v x) →
      m' = m) ∧
    (∀ k : ℕ,
      (1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k =
        if Even k then ((k + 1 : ℝ))⁻¹ else 0) :=
  ⟨t08_part1_isolated_corner, t08_part2_collar_repair, t08_part3_klein,
    t08_part4_single_radius, t08_part5_interval_moment⟩

end HeisenbergFerromagnet
