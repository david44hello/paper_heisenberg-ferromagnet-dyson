-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.BudgetSingle
public import HeisenbergDyson.DirCapacity
public import HeisenbergDyson.SideScalar

@[expose] public section

/-!
# The single blocks of the scalar term

The deviation over one block paired with the reversed profile at the end of the block, in the mean
over the good pictures and summed over the blocks of the period.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The bounds of a profile may be enlarged. -/
lemma ProfileBlock.enlarge {V : Type} [Fintype V] {E : Env V} {site : V → Fin d → ℤ}
    {x₀ : Fin d → ℤ} {φ : ℕ → V → ℝ} {c m : ℕ} {Rs ρ r₁ rs : ℝ} {g g' : (Fin d → ℤ) → ℝ}
    (h : ProfileBlock E site x₀ φ c m Rs ρ g r₁ rs) (hg : ∀ v, g v ≤ g' v) :
    ProfileBlock E site x₀ φ c m Rs ρ g' r₁ rs where
  unit := h.unit
  supp := h.supp
  nonneg v := (h.nonneg v).trans (hg v)
  lip i hi v x y hx hy := (h.lip i hi v x y hx hy).trans
    (mul_le_mul_of_nonneg_left (hg v) (by positivity))
  drift v x hx := (h.drift v x hx).trans (hg v)
  path v x hx := (h.path v x hx).trans (hg v)
  defect_l1 := h.defect_l1
  defect_sup := h.defect_sup

/-- The allowed size of the scalar term. -/
def goal₂ (d : ℕ) (β : ℝ) : ℝ := β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 8)

/-- `β⁻¹ R ^ (2 - d)`: the size of the profile near the cutoff. -/
def edge (d : ℕ) (β : ℝ) : ℝ := β⁻¹ * cutR d β ^ (2 - (d : ℝ))

namespace Dir
variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type}
  [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ}
  {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ} {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ}
  {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
  (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ)
include h

lemma pointValue_nonneg {s : ℝ} (hs : 0 ≤ s) (v : Fin d → ℤ) : 0 ≤ pointValue d u.ρ s v :=
  (pointSlope_le C.hd h.scale.ρ.1 hs v).2.2.1

lemma smoothG_nonneg (v : Fin d → ℤ) : 0 ≤ Sums.smoothG β v := by
  have := h.β_pos
  unfold Sums.smoothG; positivity

lemma valueT_nonneg {s : ℝ} (hs : 0 ≤ s) (v : Fin d → ℤ) : 0 ≤ valueT c β u.ρ x₀ s v :=
  add_nonneg (mul_nonneg h.c_pos.le (h.smoothG_nonneg _))
    (mul_nonneg h.c_pos.le (h.pointValue_nonneg hs _))

lemma slopeT_nonneg {s : ℝ} (hs : 0 ≤ s) (v : Fin d → ℤ) : 0 ≤ slopeT c β u.ρ x₀ s v :=
  add_nonneg (h.slopeS_nonneg v) (h.slopeP_nonneg hs v)

/-- The smooth part at the start of a block varies slowly. -/
lemma slow_smooth {ω : Ω} (hω : μ ω ≠ 0) {j : ℕ} (hj : j < u.m) :
    Slow u.ρ (φ ω (j * u.n * u.Q)) (valueT c β u.ρ x₀ (j * T)) (slopeT c β u.ρ x₀ (j * T)) where
  unit := (h.smooth ω hω j hj).unit _
  value v x hx := (h.smooth_le ω hω j hj v x hx).trans
    (le_add_of_nonneg_right (mul_nonneg h.c_pos.le (h.pointValue_nonneg (h.time_nonneg j) _)))
  slope v x y hx hy := by
    have h1 := (h.smooth ω hω j hj).lip 0 (Nat.zero_le _) v x y hx hy
    rw [add_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (h.slopeP_nonneg (h.time_nonneg j) v)) (by positivity))
  slope_nonneg v := h.slopeT_nonneg (h.time_nonneg j) v

/-- The point part at the start of a block varies slowly. -/
lemma slow_point {ω : Ω} (hω : μ ω ≠ 0) {j : ℕ} (hj : j < u.m) :
    Slow u.ρ (ψ ω (j * u.n * u.Q)) (valueT c β u.ρ x₀ (j * T)) (slopeT c β u.ρ x₀ (j * T)) where
  unit := (h.point ω hω j hj).unit _
  value v x hx := (h.point_le ω hω j hj v x hx).trans
    (le_add_of_nonneg_left (mul_nonneg h.c_pos.le (h.smoothG_nonneg _)))
  slope v x y hx hy := by
    have h1 := (h.point ω hω j hj).lip 0 (Nat.zero_le _) v x y hx hy
    rw [add_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (h.slopeS_nonneg v)) (by positivity))
  slope_nonneg v := h.slopeT_nonneg (h.time_nonneg j) v

/-- The mean of the strands of one block against slowly varying functions. -/
lemma strands_mean {g fv fs : (Fin d → ℤ) → ℝ} (hg : ∀ v, 0 ≤ g v) (hfv : ∀ v, 0 ≤ fv v)
    (hfs : ∀ v, 0 ≤ fs v) (j : ℕ) :
    ∑ ω, μ ω * ∑ α ∈ blockRegion (E ω) x₀ u j, tvb C.range u.A g (st α) *
      (theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * fv (st α) +
        (1 + C.range * u.M) * fs (st α) + 2 * u.lk d) ≤
      singleMean C B Λ x₀ u lam Kc g fv fs := by
  have htv : ∀ v, 0 ≤ tvb C.range u.A g v := fun v => tvb_nonneg hg v
  have h1 := (mean_sums C E x₀ u g j μ lam Kc h.fam.weight h.fam.lam_nonneg h.fam.η_unit
    h.fam.R₁_nonneg hg (h.fam.sparse _) h.fam.near).2.2.2.2
      (fun v => tvb C.range u.A g v * fv v) fun v => mul_nonneg (htv v) (hfv v)
  have h2 := mean_plain E x₀ u j μ lam (h.fam.sparse _) (fun v => tvb C.range u.A g v * fs v)
    fun v => mul_nonneg (htv v) (hfs v)
  have h3 := mean_plain E x₀ u j μ lam (h.fam.sparse _) (fun v => tvb C.range u.A g v) htv
  have hrM : (0 : ℝ) ≤ 1 + C.range * u.M := by positivity
  calc _ = ∑ ω, μ ω * ∑ α ∈ blockRegion (E ω) x₀ u j,
          theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * (tvb C.range u.A g (st α) * fv (st α)) +
        (1 + C.range * u.M) * ∑ ω, μ ω * ∑ α ∈ blockRegion (E ω) x₀ u j,
          tvb C.range u.A g (st α) * fs (st α) +
        2 * u.lk d * ∑ ω, μ ω * ∑ α ∈ blockRegion (E ω) x₀ u j, tvb C.range u.A g (st α) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_left_comm (1 + (C.range : ℝ) * u.M), mul_left_comm (2 * u.lk d), ← mul_add,
          ← mul_add, Finset.mul_sum _ _ (1 + (C.range : ℝ) * u.M), Finset.mul_sum _ _ (2 * u.lk d),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ (u.η * lam + Kc * lam ^ 2) *
          ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) * fv (st α) +
        (1 + C.range * u.M) *
          (lam * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) * fs (st α)) +
        2 * u.lk d * (lam * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α)) :=
        add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hrM))
          (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) h.lk_nonneg))
    _ = _ := by unfold singleMean reg1; ring

lemma edge_nonneg : 0 ≤ edge d β := by
  have := h.β_pos; have := h.cutR_pos
  unfold edge; positivity

/-- What is allowed at the edge of the region. -/
lemma edge_le : edge d β ≤ goal₂ d β := by
  have hβ := h.β_pos; have hd := h.d_ge; have hε := h.delta_nonneg
  unfold edge goal₂ cutR
  rw [← Real.rpow_mul hβ.le, ← Real.rpow_neg_one, ← Real.rpow_add hβ]
  refine Real.rpow_le_rpow_of_exponent_le h.scale.β_ge ?_
  nlinarith

lemma cutR_neg_le : cutR d β ^ (-(d : ℝ)) ≤ goal₂ d β := by
  have hβ := h.β_pos; have hd := h.d_ge; have hε := h.delta_nonneg; have hε' := h.delta_le
  unfold goal₂ cutR
  rw [← Real.rpow_mul hβ.le]
  refine Real.rpow_le_rpow_of_exponent_le h.scale.β_ge ?_
  nlinarith

lemma lk_le : u.lk d ≤ goal₂ d β := by
  have hd := h.d_ge; have hε' := h.delta_le
  exact h.scale.lk.trans (Real.rpow_le_rpow_of_exponent_le h.scale.β_ge (by linarith))

end Dir

/-- **The profile near the cutoff.** -/
theorem dir_edge (d : ℕ) (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (KC : ℝ)
      (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      ∀ s : ℝ, 0 ≤ s → s ≤ β → ∀ v : Fin d → ℤ, cutR d β / 4 ≤ ‖v - x₀‖ →
        valueT c β u.ρ x₀ s v ≤ K * edge d β := by
  refine ⟨|c| * (4 ^ ((d : ℝ) - 2) + (2 * d).factorial * 16 ^ (2 * d)), by positivity, ?_⟩
  intro C B _ KC Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h s hs hsβ v hv
  have hβ := h.β_pos; have hβ1 := h.scale.β_ge; have hR := h.cutR_pos; have hd := h.d_ge
  have hsq0 : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hsq1 : 1 ≤ Real.sqrt β := Real.one_le_sqrt.2 hβ1
  have hsqβ : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  have h1 : Sums.smoothG β (v - x₀) ≤ 4 ^ ((d : ℝ) - 2) * edge d β := by
    unfold Sums.smoothG edge
    have h2 : (Real.sqrt β + ‖v - x₀‖) ^ (2 - (d : ℝ)) ≤ (cutR d β / 4) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h3 : (cutR d β / 4) ^ (2 - (d : ℝ)) = 4 ^ ((d : ℝ) - 2) * cutR d β ^ (2 - (d : ℝ)) := by
      rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) hR.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_sub]
    rw [h3] at h2
    calc _ ≤ β⁻¹ * (4 ^ ((d : ℝ) - 2) * cutR d β ^ (2 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hβ.le)
      _ = _ := by ring
  have h4 : pointValue d u.ρ s (v - x₀) ≤ (2 * d).factorial * 16 ^ (2 * d) * edge d β := by
    have hW : wide u.ρ s ≤ 2 * Real.sqrt β := by
      refine max_le ?_ ?_
      · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith
      · have := Real.le_sqrt_of_sq_le h.ρ_sq
        linarith
    have hW0 : 0 < wide u.ρ s := lt_of_lt_of_le (by linarith [h.scale.ρ.1]) (le_max_right _ _)
    have hRβ : β * Real.sqrt β ≤ cutR d β := by
      unfold cutR
      calc β * Real.sqrt β = β ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one β]
            rw [← Real.rpow_add hβ]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith [h.delta_nonneg])
    have h5 : β / 16 ≤ ‖v - x₀‖ / (2 * wide u.ρ s) := by
      rw [le_div_iff₀ (by positivity)]
      calc β / 16 * (2 * wide u.ρ s) ≤ β / 16 * (2 * (2 * Real.sqrt β)) := by gcongr
        _ = β * Real.sqrt β / 4 := by ring
        _ ≤ _ := le_trans (by linarith) hv
    have h6 : Real.exp (-(‖v - x₀‖ / (2 * wide u.ρ s))) ≤
        (2 * d).factorial * 16 ^ (2 * d) * β ^ (-(2 * (d : ℝ))) := by
      have h7 := Real.pow_div_factorial_le_exp (β / 16) (by positivity) (2 * d)
      have h8 : 0 < (β / 16) ^ (2 * d) / ((2 * d).factorial : ℝ) := by positivity
      calc _ ≤ Real.exp (-(β / 16)) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (β / 16))⁻¹ := Real.exp_neg _
        _ ≤ ((β / 16) ^ (2 * d) / ((2 * d).factorial : ℝ))⁻¹ := inv_anti₀ h8 h7
        _ = _ := by
            rw [inv_div, div_pow, div_div_eq_mul_div, Real.rpow_neg hβ.le,
              show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
              div_eq_mul_inv]
    have h9 : β ^ (-(2 * (d : ℝ))) ≤ edge d β := by
      unfold edge
      have h10 : cutR d β ≤ β ^ (2 : ℝ) := by
        unfold cutR
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith [h.delta_le])
      calc _ ≤ β⁻¹ * (β ^ (2 : ℝ)) ^ (2 - (d : ℝ)) := by
            rw [← Real.rpow_mul hβ.le, ← Real.rpow_neg_one, ← Real.rpow_add hβ]
            exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR h10 (by linarith))
            (inv_nonneg.2 hβ.le)
    unfold pointValue
    calc _ ≤ 1 * Real.exp (-(‖v - x₀‖ / (2 * wide u.ρ s))) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by linarith)) (Real.exp_pos _).le
      _ ≤ (2 * d).factorial * 16 ^ (2 * d) * β ^ (-(2 * (d : ℝ))) := by rw [one_mul]; exact h6
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
  rw [abs_of_pos h.c_pos]
  unfold valueT
  have := h.c_pos
  calc _ ≤ c * (4 ^ ((d : ℝ) - 2) * edge d β) +
        c * ((2 * d).factorial * 16 ^ (2 * d) * edge d β) := by gcongr
    _ = _ := by ring

/-- **The single blocks of the scalar term.** -/
theorem single_mean (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E E' : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b a' b' : ℕ → Slots (B := B) Λ)
      (w w' : ℕ → ℝ) (u : Nums) (G G' : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ φ' ψ' : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      Dir C E' x₀ a' b' w' u G' μ lam Kc β T c KC φ' ψ' →
        ∑ j ∈ Finset.range u.m, ∑ ω, μ ω *
          |∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
              (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
            (φ' ω ((u.m - 1 - j) * u.n * u.Q) x + ψ' ω ((u.m - 1 - j) * u.n * u.Q) x)| ≤
          c' * goal₂ d β := by
  obtain ⟨c₁, h1, hb⟩ := budget_single C B c
  obtain ⟨K, hK, hedge⟩ := dir_edge d c
  refine ⟨4 * c₁ + 4 * |c| * (K + 2), ?_, ?_⟩
  · have : 0 ≤ 4 * |c| * (K + 2) := by positivity
    linarith
  intro Λ Ω _ E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h'
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos; have hw := h.fam.weight
  rw [abs_of_pos hc]
  have hgoal : 0 ≤ goal₂ d β := by unfold goal₂; positivity
  have he0 := h.edge_nonneg; have hlk0 := h.lk_nonneg
  have hRd : 0 ≤ cutR d β ^ (-(d : ℝ)) := by have := h.cutR_pos; positivity
  obtain ⟨k₀, hk₀, hpow⟩ := h.pow
  have hm8 : 8 ≤ u.m := by
    rw [hpow]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk₀)
  have hlen := h.length
  set rest := c * (T * β⁻¹) * (K * edge d β + cutR d β ^ (-(d : ℝ)) + u.lk d) with hrest
  have hrest0 : 0 ≤ rest := by positivity
  have hone : ∀ j ∈ Finset.range u.m, ∑ ω, μ ω *
      |∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
          (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
        (φ' ω ((u.m - 1 - j) * u.n * u.Q) x + ψ' ω ((u.m - 1 - j) * u.n * u.Q) x)| ≤
      4 * singleMean C B Λ x₀ u lam Kc (slopeT c β u.ρ x₀ (j * T))
          (valueT c β u.ρ x₀ ((u.m - 1 - j : ℕ) * T)) (slopeT c β u.ρ x₀ ((u.m - 1 - j : ℕ) * T)) +
        4 * rest := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    set i := u.m - 1 - j with hi
    have him : i < u.m := by omega
    set g := slopeT c β u.ρ x₀ (j * T) with hg
    set fv := valueT c β u.ρ x₀ ((i : ℕ) * T) with hfv
    set fs := slopeT c β u.ρ x₀ ((i : ℕ) * T) with hfs
    have hfv0 : ∀ v, 0 ≤ fv v := fun v => h.valueT_nonneg (h.time_nonneg i) v
    set Str : Ω → ℝ := fun ω => ∑ α ∈ blockRegion (E ω) x₀ u j, tvb C.range u.A g (st α) *
      (theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * fv (st α) +
        (1 + C.range * u.M) * fs (st α) + 2 * u.lk d) with hStr
    have hmean : ∑ ω, μ ω * Str ω ≤ singleMean C B Λ x₀ u lam Kc g fv fs :=
      h.strands_mean (fun v => h.slopeT_nonneg (h.time_nonneg j) v) hfv0
        (fun v => h.slopeT_nonneg (h.time_nonneg i) v) j
    have hpt : ∀ ω, μ ω ≠ 0 →
        |∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
          (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
            (φ' ω (i * u.n * u.Q) x + ψ' ω (i * u.n * u.Q) x)| ≤ 4 * Str ω + 4 * rest := by
      intro ω hω
      have hs := h.fam.side ω hω
      have hpS := (h.smooth ω hω j hj').enlarge (g' := g) fun v =>
        le_add_of_nonneg_right (h.slopeP_nonneg (h.time_nonneg j) v)
      have hpP := (h.point ω hω j hj').enlarge (g' := g) fun v =>
        le_add_of_nonneg_left (h.slopeS_nonneg v)
      have htiny : c * tiny d β T = c * (T * β⁻¹) * cutR d β ^ (-(d : ℝ)) := by unfold tiny; ring
      have hcT : 0 ≤ c * (T * β⁻¹) := by positivity
      have hRd1 : cutR d β ^ (-(d : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (h.scale.β_ge.trans h.cutR_ge)
          (by linarith [h.d_ge])
      have hrbS : ∑ r ∈ Finset.range (u.n * u.Q), ∑ y, |(E ω).defect (φ ω) (j * u.n * u.Q + r) y| *
          min 1 (fv (st y)) ≤ c * (T * β⁻¹ * (K * edge d β)) + c * tiny d β T := by
        refine h.annulus ω hω j hj' (fun y => min 1 (fv (st y))) _
          (mul_nonneg hK he0)
          (fun y => ⟨le_min zero_le_one (hfv0 _), min_le_left _ _⟩) fun y hy => ?_
        exact (min_le_right _ _).trans (hedge C B KC Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h _
          (h.time_nonneg i) (h.time_le him.le) _ hy)
      have hrbP : ∑ r ∈ Finset.range (u.n * u.Q), ∑ y, |(E ω).defect (ψ ω) (j * u.n * u.Q + r) y| *
          min 1 (fv (st y)) ≤ c * tiny d β T := by
        refine le_trans (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun y _ => ?_)
          (h.point ω hω j hj').defect_l1
        exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
      have eS : c * (T * β⁻¹ * (K * edge d β)) + c * tiny d β T + u.lk d * (c * (T * β⁻¹)) =
          rest := by rw [htiny, hrest]; ring
      have eP : c * tiny d β T + u.lk d * (c * tiny d β T) ≤ rest := by
        rw [htiny, hrest]
        have p1 : u.lk d * (c * (T * β⁻¹) * cutR d β ^ (-(d : ℝ))) ≤ c * (T * β⁻¹) * u.lk d := by
          calc _ = c * (T * β⁻¹) * u.lk d * cutR d β ^ (-(d : ℝ)) := by ring
            _ ≤ _ := mul_le_of_le_one_right (by positivity) hRd1
        have p2 : 0 ≤ c * (T * β⁻¹) * (K * edge d β) := by positivity
        calc _ ≤ c * (T * β⁻¹) * cutR d β ^ (-(d : ℝ)) + c * (T * β⁻¹) * u.lk d :=
              add_le_add le_rfl p1
          _ ≤ c * (T * β⁻¹) * (K * edge d β) + (c * (T * β⁻¹) * cutR d β ^ (-(d : ℝ)) +
              c * (T * β⁻¹) * u.lk d) := le_add_of_nonneg_left p2
          _ = _ := by ring
      have q1 := hs.single hj' hpS (h'.slow_smooth hω him) hrbS
      have q2 := hs.single hj' hpS (h'.slow_point hω him) hrbS
      have q3 := hs.single hj' hpP (h'.slow_smooth hω him) hrbP
      have q4 := hs.single hj' hpP (h'.slow_point hω him) hrbP
      rw [eS] at q1 q2
      replace q3 := q3.trans (add_le_add le_rfl eP)
      replace q4 := q4.trans (add_le_add le_rfl eP)
      have hsplit : ∑ x, ((E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x +
          (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x) *
            (φ' ω (i * u.n * u.Q) x + ψ' ω (i * u.n * u.Q) x) =
          (∑ x, (E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x * φ' ω (i * u.n * u.Q) x +
            ∑ x, (E ω).dev (φ ω) (j * u.n * u.Q) (u.n * u.Q) x * ψ' ω (i * u.n * u.Q) x) +
          (∑ x, (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x * φ' ω (i * u.n * u.Q) x +
            ∑ x, (E ω).dev (ψ ω) (j * u.n * u.Q) (u.n * u.Q) x * ψ' ω (i * u.n * u.Q) x) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2))
        ((abs_add_le _ _).trans (add_le_add q3 q4))).trans (le_of_eq ?_))
      simp only [hStr]
      ring
    calc _ ≤ ∑ ω, μ ω * (4 * Str ω + 4 * rest) := h.fam.mono hpt
      _ = 4 * ∑ ω, μ ω * Str ω + ∑ ω, μ ω * (4 * rest) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmean (by norm_num))
          (h.fam.const (by positivity))
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := hb Λ x₀ u lam Kc β T c u.m h.scale h.walk hc.le le_rfl hm8 hlen h.ρ_sq
  have h3 : (u.m : ℝ) * (4 * rest) ≤ 4 * c * (K + 2) * goal₂ d β := by
    calc _ = 4 * c * ((u.m * T) * β⁻¹) * (K * edge d β + cutR d β ^ (-(d : ℝ)) + u.lk d) := by
          rw [hrest]; ring
      _ = 4 * c * (K * edge d β + cutR d β ^ (-(d : ℝ)) + u.lk d) := by
          rw [hlen, mul_inv_cancel₀ hβ.ne', mul_one]
      _ ≤ 4 * c * (K * goal₂ d β + goal₂ d β + goal₂ d β) := by
          have := h.edge_le; have := h.cutR_neg_le; have := h.lk_le
          gcongr
      _ = _ := by ring
  calc _ ≤ 4 * (c₁ * goal₂ d β) + 4 * c * (K + 2) * goal₂ d β :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
    _ = _ := by ring

end HeisenbergDyson
