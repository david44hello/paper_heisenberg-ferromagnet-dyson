-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Mean
public import HeisenbergDyson.SideScalar

@[expose] public section

/-!
# Means over the good pictures

`Fam` is a family of pictures with weights, all of them good in one direction of time wherever the
weight is not zero, in which few given slots are exposed at one time only with a small probability.
The square norm of the deviation over an interval of blocks is averaged over such a family. The result
contains only sums over the sites of the region.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
  {Ω : Type} [Fintype Ω]

/-- **A family of good pictures** with the weights `μ`. -/
structure Fam (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type}
    [Fintype Ω] (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ)
    (w : ℕ → ℝ) (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) : Prop where
  side : ∀ ω, μ ω ≠ 0 → Side C (E ω) x₀ a b w u (G ω)
  weight : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω ≤ 1
  sparse : ∀ c, Moments.Sparse μ (fun ω => Finset.univ.filter fun o => o ∉ (E ω).H c) lam
  near : ∀ α : Slots (B := B) Λ, (Finset.univ.filter fun o : Slots (B := B) Λ =>
    ‖st o - st α‖ ≤ u.R₁).card ≤ Kc
  lam_nonneg : 0 ≤ lam
  η_unit : 0 ≤ u.η ∧ u.η ≤ 1
  R₁_nonneg : 0 ≤ u.R₁
  δ_pos : 0 < u.δ
  n_pos : 0 < u.n
  KC_nonneg : 0 ≤ u.KC
  KP_nonneg : 0 ≤ u.KP C

/-- The sum of the total variations over the region. -/
def reg1 (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (g : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α)

/-- The sum of the squares over the region. -/
def reg2 (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (g : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) ^ 2

/-- The energy over the region. -/
def regN (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (g : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ α ∈ inRegion B Λ x₀ u.S, ∑ α' ∈ inRegion B Λ x₀ u.S,
    tvb C.range u.A g (st α) * tvb C.range u.A g (st α') * kern (st α) (st α')

/-- The mean of the price of a block. -/
def meanPrice (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ) (g : (Fin d → ℤ) → ℝ) (r₁ rs : ℝ) : ℝ :=
  3 * (u.KP C * (lam * reg2 C B Λ x₀ u g) + u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) *
    ((lam + Kc * lam ^ 2) * reg2 C B Λ x₀ u g +
      (u.η ^ 2 * lam ^ 2 + 2 * Kc * lam ^ 3) * regN C B Λ x₀ u g) +
    u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)))

/-- The mean of the square norm of a block. -/
def meanSq (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (g : (Fin d → ℤ) → ℝ) (r₁ rs : ℝ) : ℝ :=
  8 * d * (lam * reg2 C B Λ x₀ u g) + 4 * (u.lk d ^ 2 * (lam * reg2 C B Λ x₀ u g +
    lam ^ 2 * reg1 C B Λ x₀ u g ^ 2)) + 2 * (rs * r₁)

/-- The mean of the error of a block. -/
def meanErr (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ))
    (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (g : (Fin d → ℤ) → ℝ) (r₁ : ℝ) : ℝ :=
  u.lk d * (2 * (lam * reg1 C B Λ x₀ u g) + r₁)

section Facts
variable {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ}
  {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ} {lam : ℝ} {Kc : ℕ}

/-- The mean of a constant is at most the constant. -/
lemma Fam.const (h : Fam C E x₀ a b w u G μ lam Kc) {c : ℝ} (hc : 0 ≤ c) : ∑ ω, μ ω * c ≤ c := by
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hc h.total

/-- An estimate that holds on the good pictures holds in the mean. -/
lemma Fam.mono (h : Fam C E x₀ a b w u G μ lam Kc) {X Y : Ω → ℝ} (hXY : ∀ ω, μ ω ≠ 0 → X ω ≤ Y ω) :
    ∑ ω, μ ω * X ω ≤ ∑ ω, μ ω * Y ω := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases h0 : μ ω = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hXY ω h0) (h.weight ω)

variable {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ}

theorem Fam.mean_err (h : Fam C E x₀ a b w u G μ lam Kc) (hg : ∀ v, 0 ≤ g v) (hr₁ : 0 ≤ r₁) (j : ℕ) :
    ∑ ω, μ ω * blockErr C (E ω) x₀ u g r₁ j ≤ meanErr C B Λ x₀ u lam g r₁ := by
  obtain ⟨h1, -⟩ := mean_sums C E x₀ u g j μ lam Kc h.weight h.lam_nonneg h.η_unit h.R₁_nonneg hg
    (h.sparse _) h.near
  have hlk : 0 ≤ u.lk d := leak_nonneg _ _ _ _ _
  have h2 := h.const hr₁
  unfold blockErr meanErr reg1
  calc _ = u.lk d * (2 * ∑ ω, μ ω * sum1 C (E ω) x₀ u g j + ∑ ω, μ ω * r₁) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two) h2) hlk

theorem Fam.mean_sq (h : Fam C E x₀ a b w u G μ lam Kc) (hg : ∀ v, 0 ≤ g v) (hr₁ : 0 ≤ r₁)
    (hrs : 0 ≤ rs) (j : ℕ) :
    ∑ ω, μ ω * blockSq C (E ω) x₀ u g r₁ rs j ≤ meanSq C B Λ x₀ u lam g r₁ rs := by
  obtain ⟨-, h1, h2, -⟩ := mean_sums C E x₀ u g j μ lam Kc h.weight h.lam_nonneg h.η_unit
    h.R₁_nonneg hg (h.sparse _) h.near
  have h3 := h.const (mul_nonneg zero_le_two (mul_nonneg hrs hr₁))
  unfold blockSq meanSq reg1 reg2
  calc _ = 8 * d * ∑ ω, μ ω * sum2 C (E ω) x₀ u g j +
        4 * (u.lk d ^ 2 * ∑ ω, μ ω * sum1 C (E ω) x₀ u g j ^ 2) + ∑ ω, μ ω * (2 * (rs * r₁)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by norm_num))) h3

theorem Fam.mean_price (h : Fam C E x₀ a b w u G μ lam Kc) (hg : ∀ v, 0 ≤ g v)
    (hrest : 0 ≤ u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁))) (j : ℕ) :
    ∑ ω, μ ω * blockPrice C (E ω) x₀ u g r₁ rs j ≤ meanPrice C B Λ x₀ u lam Kc g r₁ rs := by
  obtain ⟨-, h1, -, h2, -⟩ := mean_sums C E x₀ u g j μ lam Kc h.weight h.lam_nonneg h.η_unit
    h.R₁_nonneg hg (h.sparse _) h.near
  have h3 := h.const hrest
  have hKC : 0 ≤ u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) := mul_nonneg h.KC_nonneg (by positivity)
  unfold blockPrice meanPrice reg2 regN
  calc _ = 3 * (u.KP C * ∑ ω, μ ω * sum2 C (E ω) x₀ u g j +
        u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) * ∑ ω, μ ω * sumN C (E ω) x₀ u g j +
          ∑ ω, μ ω * (u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 h.KP_nonneg) (mul_le_mul_of_nonneg_left h2 hKC)) h3)
          (by norm_num)

/-- **The mean square norm of the deviation over `k + 1` blocks.** -/
theorem Fam.interval [Nonempty B] (h : Fam C E x₀ a b w u G μ lam Kc)
    {φ : Ω → ℕ → Slots (B := B) Λ → ℝ} {g : ℕ → (Fin d → ℤ) → ℝ}
    (hp : ∀ ω, μ ω ≠ 0 → ∀ j < u.m,
      ProfileBlock (E ω) st x₀ (φ ω) (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g j) r₁ rs)
    (hg : ∀ j v, 0 ≤ g j v) (hr₁ : 0 ≤ r₁) (hrs : 0 ≤ rs) (hCk : 0 ≤ u.Ck) (hϱ : 0 ≤ u.ϱ) {j k : ℕ}
    (hjk : j + k < u.m) :
    ∑ ω, μ ω * sqn ((E ω).dev (φ ω) (j * u.n * u.Q) ((k + 1) * (u.n * u.Q))) ≤
      4 * ((∑ i ∈ Finset.range k, meanPrice C B Λ x₀ u lam Kc (g (j + i)) r₁ rs) /
        (u.δ * (u.n / 2))) + 4 * ∑ i ∈ Finset.range k, meanErr C B Λ x₀ u lam (g (j + i)) r₁ +
          2 * meanSq C B Λ x₀ u lam (g (j + k)) r₁ rs := by
  have hδn : 0 < u.δ * (u.n / 2 : ℝ) := by
    have h1 := h.n_pos
    have h2 := h.δ_pos
    positivity
  have hrest : 0 ≤ u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)) :=
    mul_nonneg h.KC_nonneg (mul_nonneg hr₁ (add_nonneg (mul_nonneg hrs (mul_nonneg hCk (sq_nonneg _)))
      (mul_nonneg (Real.rpow_nonneg hϱ _) hr₁)))
  refine (h.mono fun ω hω => (h.side ω hω).interval (hp ω hω) hjk).trans ?_
  calc _ = 4 * ((∑ i ∈ Finset.range k, ∑ ω, μ ω * blockPrice C (E ω) x₀ u (g (j + i)) r₁ rs (j + i)) /
        (u.δ * (u.n / 2))) + 4 * ∑ i ∈ Finset.range k, ∑ ω, μ ω * blockErr C (E ω) x₀ u
          (g (j + i)) r₁ (j + i) +
        2 * ∑ ω, μ ω * blockSq C (E ω) x₀ u (g (j + k)) r₁ rs (j + k) := by
        rw [Finset.sum_comm (s := Finset.range k), Finset.sum_comm (s := Finset.range k),
          Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ => h.mean_price (hg _) hrest _) hδn.le) (by norm_num))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h.mean_err (hg _) hr₁ _)
            (by norm_num))) (mul_le_mul_of_nonneg_left (h.mean_sq (hg _) hr₁ hrs _) zero_le_two)

end Facts

end HeisenbergDyson
