-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Side

@[expose] public section

/-!
# One block against a slowly varying function, and the maximum over many blocks

The deviation of one block is paired with a function `b` that varies slowly. The net mass of a strand
is small if the strand is alone, so the size of `b` counts with the factor `theta`; its slope and the
escaping mass count with the total variation. The defects of the profile lie far from the centre.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B]
  {Λ : Finset (Fin d → ℤ)}

/-- **A slowly varying function**: near the site `v` its values are at most `bv v` and its slope is at
most `bs v`. -/
structure Slow (ρ : ℝ) (b : Slots (B := B) Λ → ℝ) (bv bs : (Fin d → ℤ) → ℝ) : Prop where
  unit : ∀ x, 0 ≤ b x ∧ b x ≤ 1
  value : ∀ v x, ‖st x - v‖ ≤ ρ → b x ≤ bv v
  slope : ∀ v x y, ‖st x - v‖ ≤ ρ → ‖st y - v‖ ≤ ρ → |b x - b y| ≤ (1 + ‖st x - st y‖) * bs v
  slope_nonneg : ∀ v, 0 ≤ bs v

section Facts
variable {E : Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ}
  {u : Nums} {G : ℕ → Finset ℕ}

/-- **One block against a slowly varying function.** -/
theorem Side.single (h : Side C E x₀ a b w u G) {φ : ℕ → Slots (B := B) Λ → ℝ}
    {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j : ℕ} (hj : j < u.m)
    (hp : ProfileBlock E st x₀ φ (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ g r₁ rs)
    {f : Slots (B := B) Λ → ℝ} {fv fs : (Fin d → ℤ) → ℝ} (hf : Slow u.ρ f fv fs) {rb : ℝ}
    (hrb : ∑ i ∈ Finset.range (u.n * u.Q), ∑ y, |E.defect φ (j * u.n * u.Q + i) y| *
      min 1 (fv (st y)) ≤ rb) :
    |∑ x, E.dev φ (j * u.n * u.Q) (u.n * u.Q) x * f x| ≤
      ∑ α ∈ blockRegion E x₀ u j, tvb C.range u.A g (st α) *
        (theta E st (j * u.n * u.Q) u.R₁ u.η α * fv (st α) +
          (1 + C.range * u.M) * fs (st α) + 2 * u.lk d) + (rb + u.lk d * r₁) := by
  have hs := h.block hj hp
  have hρ : 0 ≤ u.ρ := le_trans (by positivity) h.reach
  have hself : ∀ x : Slots (B := B) Λ, ‖st x - st x‖ ≤ u.ρ := fun x => by
    rw [sub_self, norm_zero]; exact hρ
  have hlk : 0 ≤ u.lk d := leak_nonneg _ _ _ _ _
  have hfv : ∀ x : Slots (B := B) Λ, 0 ≤ fv (st x) := fun x =>
    (hf.unit x).1.trans (hf.value _ x (hself x))
  have hrA : (0 : ℝ) ≤ C.range * u.M := by positivity
  have hRs : u.Rs + C.range ≤ u.S := by
    have h1 := h.large
    have h2 : (0 : ℝ) ≤ C.range * u.A := by positivity
    linarith
  have hrest : |∑ x, E.rest φ (j * u.n * u.Q) (u.n * u.Q) (u.n * u.Q) x * f x| ≤
      rb + u.lk d * r₁ := by
    have h1 := hs.rest_local (n' := u.n * u.Q) le_rfl (by nlinarith) hRs f
      (fun y => min 1 (fv (st y))) hf.unit (fun x y hxy =>
        le_min (hf.unit x).2 (hf.value _ x (hxy.trans h.reach)))
      (fun y => le_min zero_le_one (hfv y))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (h1.trans ?_))
    · exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hf.unit x).1]
    · have h2 : ∑ i ∈ Finset.range (u.n * u.Q), ∑ y, |E.defect φ (j * u.n * u.Q + i) y| *
          (min 1 (fv (st y)) + u.lk d) =
          ∑ i ∈ Finset.range (u.n * u.Q), ∑ y, |E.defect φ (j * u.n * u.Q + i) y| *
            min 1 (fv (st y)) + u.lk d * ∑ i ∈ Finset.range (u.n * u.Q),
              ∑ y, |E.defect φ (j * u.n * u.Q + i) y| := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
      refine (le_of_eq h2).trans (add_le_add hrb ?_)
      exact mul_le_mul_of_nonneg_left hp.defect_l1 hlk
  have hagainst := hs.against (h.inside hp.supp) h.net f f (fun v => (1 + C.range * u.M) * fs v)
    (fun x => by rw [abs_of_nonneg (hf.unit x).1]; exact (hf.unit x).2)
    (fun x => by rw [abs_of_nonneg (hf.unit x).1]; exact (hf.unit x).2)
    (fun v => mul_nonneg (by positivity) (hf.slope_nonneg v))
    (fun α _ x hx => (hf.slope (st α) x α (hx.trans h.reach) (hself α)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hf.slope_nonneg _))) hrest
  refine hagainst.trans (add_le_add (Finset.sum_le_sum fun α _ => ?_) le_rfl)
  apply mul_le_mul_of_nonneg_left _ (tvb_nonneg hp.nonneg _)
  have hθ : 0 ≤ theta E st (j * u.n * u.Q) u.R₁ u.η α := by
    unfold theta
    split_ifs
    exacts [h.η_nonneg, zero_le_one]
  have h1 := mul_le_mul_of_nonneg_left (hf.value _ α (hself α)) hθ
  rw [abs_of_nonneg (hf.unit α).1]
  exact add_le_add (add_le_add h1 le_rfl) le_rfl

/-- **The maximum of the deviation over `k` blocks.** `gm` bounds the total variation of the strands of
the region. -/
theorem Side.sup_blocks (h : Side C E x₀ a b w u G) {φ : ℕ → Slots (B := B) Λ → ℝ}
    {g : ℕ → (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j k : ℕ} (hjk : j + k ≤ u.m)
    (hp : ∀ i < k, ProfileBlock E st x₀ φ ((j + i) * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g (j + i))
      r₁ rs) (gm : ℕ → ℝ)
    (hgm : ∀ i < k, ∀ v, tvb C.range u.A (g (j + i)) v ≤ gm i) (x : Slots (B := B) Λ) :
    |E.dev φ (j * u.n * u.Q) (k * (u.n * u.Q)) x| ≤ ∑ i ∈ Finset.range k,
      (2 * d * gm i + u.lk d * sum1 C E x₀ u (g (j + i)) (j + i) + rs) := by
  have hM : 2 * ((C.range : ℝ) * u.M) ≤ u.R₁ := by
    refine le_trans ?_ h.room
    push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ u.Ko), (by positivity : (0 : ℝ) ≤ C.range * u.A)]
  have hc : ∀ i, j * u.n * u.Q + i * (u.n * u.Q) = (j + i) * u.n * u.Q := fun i => by ring
  have hgm0 : ∀ i < k, 0 ≤ gm i := fun i hi =>
    (tvb_nonneg (hp i hi).nonneg x₀).trans (hgm i hi x₀)
  apply E.dev_sup_blocks φ (j * u.n * u.Q) (u.n * u.Q) k
    (fun i => 2 * d * gm i + u.lk d * sum1 C E x₀ u (g (j + i)) (j + i) + rs)
  · intro i hi
    have h1 := (h.defects_nonneg (hp i hi)).2
    have h2 := sum1_nonneg (C := C) (E := E) (x₀ := x₀) (u := u) (hp i hi).nonneg (j + i)
    have h3 : 0 ≤ u.lk d := leak_nonneg _ _ _ _ _
    have h4 := hgm0 i hi
    positivity
  · intro i hi y
    rw [hc]
    exact (h.block (by omega) (hp i hi)).sup hM (fun α _ => hgm i hi _) (hgm0 i hi) y

/-- **The total mass of the deviation over `k` blocks.** -/
theorem Side.l1_blocks (h : Side C E x₀ a b w u G) {φ : ℕ → Slots (B := B) Λ → ℝ}
    {g : ℕ → (Fin d → ℤ) → ℝ} {r₁ rs : ℝ} {j k : ℕ} (hjk : j + k ≤ u.m)
    (hp : ∀ i < k, ProfileBlock E st x₀ φ ((j + i) * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g (j + i))
      r₁ rs) :
    ∑ x, |E.dev φ (j * u.n * u.Q) (k * (u.n * u.Q)) x| ≤ ∑ i ∈ Finset.range k,
      (sum1 C E x₀ u (g (j + i)) (j + i) + r₁) := by
  apply E.dev_l1_blocks φ (j * u.n * u.Q) (u.n * u.Q) k
  intro i hi
  have hc : j * u.n * u.Q + i * (u.n * u.Q) = (j + i) * u.n * u.Q := by ring
  rw [hc]
  exact (h.norms (by omega) (hp i hi)).1

end Facts

end HeisenbergDyson
