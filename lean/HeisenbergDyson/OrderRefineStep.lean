-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# One step of the refinement

A finite set `X` is divided into parts `A j`, and these are grouped into larger parts `B i`. If the
exponential moments of all sums `∑ f_x η_x` with `|f| ≤ 1` and mean zero on the parts `B i` are bounded,
then the averages of `η` over the parts `A j` are close to the averages over the parts `B i`.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Refine

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

/-- A sum over the parts of a partition. -/
private lemma sum_parts {cell : X → J} {A : J → Finset X} (hA : ∀ x j, x ∈ A j ↔ cell x = j)
    (u : X → ℝ) (g : J → ℝ) : ∑ j, g j * ∑ x ∈ A j, u x = ∑ x, g (cell x) * u x := by
  have h1 (j : J) : A j = Finset.univ.filter fun x => cell x = j := by
    ext x
    simp [hA]
  rw [← Finset.sum_fiberwise Finset.univ cell fun x => g (cell x) * u x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

/-- The average over a finite set. -/
def avg (s : Finset X) (u : X → ℝ) : ℝ := (∑ x ∈ s, u x) / s.card

private lemma card_mul_avg (s : Finset X) (u : X → ℝ) : (s.card : ℝ) * avg s u = ∑ x ∈ s, u x := by
  rw [avg]
  by_cases h : (s.card : ℝ) = 0
  · have h1 : s = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast h)
    simp [h1]
  · field_simp

private lemma abs_avg_le (s : Finset X) {u : X → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |u x| ≤ M) :
    |avg s u| ≤ M := by
  rw [avg, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hM0 ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine (Finset.sum_le_sum fun x _ => hM x).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

variable {cell : X → J} {up : J → I} {A : J → Finset X} {B : I → Finset X}

/-- **The mean squares of the averages** over the parts and over the groups of parts. -/
private lemma sq_split (hA : ∀ x j, x ∈ A j ↔ cell x = j) (hB : ∀ x i, x ∈ B i ↔ up (cell x) = i)
    (u : X → ℝ) : ∑ j, (∑ x ∈ A j, u x) ^ 2 / (A j).card =
      ∑ i, (∑ x ∈ B i, u x) ^ 2 / (B i).card +
        ∑ j, ((A j).card : ℝ) * (avg (A j) u - avg (B (up j)) u) ^ 2 := by
  have h1 (s : Finset X) : (∑ x ∈ s, u x) ^ 2 / (s.card : ℝ) = avg s u * ∑ x ∈ s, u x := by
    rw [avg]
    ring
  have h2 : ∑ j, avg (B (up j)) u * ∑ x ∈ A j, u x = ∑ i, avg (B i) u * ∑ x ∈ B i, u x := by
    rw [sum_parts hA u fun j => avg (B (up j)) u, sum_parts hB u fun i => avg (B i) u]
  have h3 : ∑ j, avg (B (up j)) u ^ 2 * ((A j).card : ℝ) = ∑ i, avg (B i) u * ∑ x ∈ B i, u x := by
    have h4 (s : Finset X) : (s.card : ℝ) = ∑ x ∈ s, (1 : ℝ) := by simp
    calc _ = ∑ j, avg (B (up j)) u ^ 2 * ∑ x ∈ A j, (1 : ℝ) := by simp only [← h4]
      _ = ∑ i, avg (B i) u ^ 2 * ∑ x ∈ B i, (1 : ℝ) := by
        rw [sum_parts hA _ fun j => avg (B (up j)) u ^ 2, sum_parts hB _ fun i => avg (B i) u ^ 2]
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [← h4, ← card_mul_avg]
        ring
  have h5 : ∑ j, ((A j).card : ℝ) * (avg (A j) u - avg (B (up j)) u) ^ 2 =
      ∑ j, avg (A j) u * ∑ x ∈ A j, u x - 2 * ∑ j, avg (B (up j)) u * ∑ x ∈ A j, u x +
        ∑ j, avg (B (up j)) u ^ 2 * ((A j).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← card_mul_avg]
    ring
  simp only [h1]
  rw [h5, h2, h3]
  ring

/-- The distance of the averages over the parts from the averages over the groups. -/
def gap (A : J → Finset X) (B : I → Finset X) (up : J → I) (u : X → ℝ) : ℝ :=
  ∑ j, ((A j).card : ℝ) * |avg (A j) u - avg (B (up j)) u|

private lemma sq_le_gap (hA : ∀ x j, x ∈ A j ↔ cell x = j) (hB : ∀ x i, x ∈ B i ↔ up (cell x) = i)
    {u : X → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |u x| ≤ M) :
    ∑ j, (∑ x ∈ A j, u x) ^ 2 / (A j).card ≤
      ∑ i, (∑ x ∈ B i, u x) ^ 2 / (B i).card + 2 * M * gap A B up u := by
  rw [sq_split hA hB, gap, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
  have h1 : |avg (A j) u - avg (B (up j)) u| ≤ 2 * M := by
    refine (abs_sub _ _).trans ?_
    linarith [abs_avg_le (A j) hM0 hM, abs_avg_le (B (up j)) hM0 hM]
  rw [← sq_abs]
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (avg (A j) u - avg (B (up j)) u))
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (A j).card)
  linarith

/-- The sign of a coin. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- Signs on the parts, with the mean in every group subtracted. -/
def tiltFn (cell : X → J) (up : J → I) (B : I → Finset X) (σ : J → Bool) (x : X) : ℝ :=
  (sgn (σ (cell x)) - avg (B (up (cell x))) fun y => sgn (σ (cell y))) / 2

private lemma abs_tiltFn_le (σ : J → Bool) (x : X) : |tiltFn cell up B σ x| ≤ 1 := by
  have h1 := abs_avg_le (B (up (cell x))) zero_le_one fun y => (abs_sgn (σ (cell y))).le
  rw [tiltFn, abs_div, abs_two, div_le_one two_pos]
  refine (abs_sub _ _).trans ?_
  linarith [abs_sgn (σ (cell x))]

private lemma sum_tiltFn (hB : ∀ x i, x ∈ B i ↔ up (cell x) = i) (σ : J → Bool) (i : I) :
    ∑ x ∈ B i, tiltFn cell up B σ x = 0 := by
  have h1 : ∑ x ∈ B i, tiltFn cell up B σ x =
      ∑ x ∈ B i, (sgn (σ (cell x)) - avg (B i) fun y => sgn (σ (cell y))) / 2 :=
    Finset.sum_congr rfl fun x hx => by rw [tiltFn, (hB x i).1 hx]
  rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_mul_avg,
    sub_self, zero_div]

/-- The sum of `η` against the signs. -/
private lemma sum_tiltFn_mul (hA : ∀ x j, x ∈ A j ↔ cell x = j)
    (hB : ∀ x i, x ∈ B i ↔ up (cell x) = i) (σ : J → Bool) (u : X → ℝ) :
    ∑ x, tiltFn cell up B σ x * u x =
      (∑ j, sgn (σ j) * (((A j).card : ℝ) * (avg (A j) u - avg (B (up j)) u))) / 2 := by
  have h1 : ∑ x, (avg (B (up (cell x))) fun y => sgn (σ (cell y))) * u x =
      ∑ x, avg (B (up (cell x))) u * sgn (σ (cell x)) := by
    rw [← sum_parts hB u fun i => avg (B i) fun y => sgn (σ (cell y)),
      ← sum_parts hB (fun x => sgn (σ (cell x))) fun i => avg (B i) u]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_mul_avg, ← card_mul_avg]
    ring
  have h2 : ∑ x, tiltFn cell up B σ x * u x =
      (∑ x, sgn (σ (cell x)) * u x -
        ∑ x, (avg (B (up (cell x))) fun y => sgn (σ (cell y))) * u x) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tiltFn]
    ring
  rw [h2, h1, ← Finset.sum_sub_distrib]
  congr 1
  calc _ = ∑ x, sgn (σ (cell x)) * (u x - avg (B (up (cell x))) u) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ j, sgn (σ j) * ∑ x ∈ A j, (u x - avg (B (up j)) u) := by
        rw [← sum_parts hA (fun x => u x - avg (B (up (cell x))) u) fun j => sgn (σ j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact Finset.sum_congr rfl fun x hx => by rw [(hA x j).1 hx]
    _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← card_mul_avg]
        ring

/-- The best signs give half the distance. -/
private lemma exists_signs (hA : ∀ x j, x ∈ A j ↔ cell x = j)
    (hB : ∀ x i, x ∈ B i ↔ up (cell x) = i) (u : X → ℝ) :
    ∃ σ : J → Bool, ∑ x, tiltFn cell up B σ x * u x = gap A B up u / 2 := by
  refine ⟨fun j => decide (0 ≤ avg (A j) u - avg (B (up j)) u), ?_⟩
  rw [sum_tiltFn_mul hA hB, gap]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 ≤ avg (A j) u - avg (B (up j)) u
  · rw [abs_of_nonneg h, decide_eq_true h, sgn, if_pos rfl, one_mul]
  · rw [abs_of_neg (not_le.1 h), decide_eq_false h, sgn, if_neg Bool.false_ne_true]
    ring

/-- **One step**: the mean of the squares of the averages grows by at most the logarithm of the
exponential moments and of the number of signs. -/
theorem step {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {η : Ω → X → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ω x, |η ω x| ≤ M)
    (hA : ∀ x j, x ∈ A j ↔ cell x = j) (hB : ∀ x i, x ∈ B i ↔ up (cell x) = i)
    {s E : ℝ} (hs : 0 < s)
    (htilt : ∀ f : X → ℝ, (∀ x, |f x| ≤ 1) → (∀ i, ∑ x ∈ B i, f x = 0) →
      ∑ ω, p ω * Real.exp (s * ∑ x, f x * η ω x) ≤ Real.exp E) :
    ∑ ω, p ω * ∑ j, (∑ x ∈ A j, η ω x) ^ 2 / (A j).card ≤
      ∑ ω, p ω * ∑ i, (∑ x ∈ B i, η ω x) ^ 2 / (B i).card +
        4 * M / s * (Fintype.card J + E) := by
  -- the exponential moment of the distance
  have h1 : ∑ ω, p ω * Real.exp (s * (gap A B up (η ω) / 2)) ≤
      Real.exp (Fintype.card J + E) := by
    have h2 (ω : Ω) : Real.exp (s * (gap A B up (η ω) / 2)) ≤
        ∑ σ : J → Bool, Real.exp (s * ∑ x, tiltFn cell up B σ x * η ω x) := by
      obtain ⟨σ, hσ⟩ := exists_signs hA hB (η ω)
      rw [← hσ]
      exact Finset.single_le_sum
        (f := fun σ : J → Bool => Real.exp (s * ∑ x, tiltFn cell up B σ x * η ω x))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
    calc _ ≤ ∑ ω, p ω * ∑ σ : J → Bool, Real.exp (s * ∑ x, tiltFn cell up B σ x * η ω x) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h2 ω) (hp0 ω)
      _ = ∑ σ : J → Bool, ∑ ω, p ω * Real.exp (s * ∑ x, tiltFn cell up B σ x * η ω x) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _σ : J → Bool, Real.exp E :=
          Finset.sum_le_sum fun σ _ => htilt _ (abs_tiltFn_le σ) (sum_tiltFn hB σ)
      _ = 2 ^ Fintype.card J * Real.exp E := by simp
      _ ≤ Real.exp 1 ^ Fintype.card J * Real.exp E := by
          have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          gcongr
      _ = _ := by rw [← Real.exp_nat_mul, mul_one, Real.exp_add]
  -- the mean of the distance, by convexity of the exponential
  have h4 : ∑ ω, p ω * gap A B up (η ω) ≤ 2 / s * (Fintype.card J + E) := by
    have h5 := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
      (p := fun ω => s * (gap A B up (η ω) / 2)) (fun ω _ => hp0 ω) hp1 (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h5
    have h6 := Real.exp_le_exp.1 (h5.trans h1)
    have h7 : ∑ ω, p ω * (s * (gap A B up (η ω) / 2)) = s / 2 * ∑ ω, p ω * gap A B up (η ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h7] at h6
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  calc _ ≤ ∑ ω, p ω * (∑ i, (∑ x ∈ B i, η ω x) ^ 2 / (B i).card + 2 * M * gap A B up (η ω)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (sq_le_gap hA hB hM0 (hM ω)) (hp0 ω)
    _ = ∑ ω, p ω * ∑ i, (∑ x ∈ B i, η ω x) ^ 2 / (B i).card +
        2 * M * ∑ ω, p ω * gap A B up (η ω) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := by
        have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * M)
        have h9 : 2 * M * (2 / s * (Fintype.card J + E)) = 4 * M / s * (Fintype.card J + E) := by
          ring
        linarith

end HeisenbergDyson.Refine
