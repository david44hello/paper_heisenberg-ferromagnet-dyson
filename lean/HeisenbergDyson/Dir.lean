-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Budget
public import HeisenbergDyson.SideDual
public import HeisenbergDyson.SideEarly

@[expose] public section

/-!
# One direction of a family with its two profiles

`Dir` collects what is known about one direction of time of a family of good pictures: the pictures
are good, the numbers have the right sizes, and the profile is the sum of a smooth part `φ` (the later
periods) and a part `ψ` that starts at one slot.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- `(T / β) * R ^ (- d)`: the size of the defects of the point part. -/
def tiny (d : ℕ) (β T : ℝ) : ℝ := T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))

/-- `(T / β) * R ^ (- 2 d)`. -/
def tiny₂ (d : ℕ) (β T : ℝ) : ℝ := T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ))))

/-- **One direction of a family of good pictures with its profiles.** -/
structure Dir (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type}
    [Fintype Ω] (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ)
    (w : ℕ → ℝ) (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T c KC : ℝ)
    (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ) : Prop where
  fam : Fam C E x₀ a b w u G μ lam Kc
  scale : Scale C u lam Kc β T c
  smooth : ∀ ω, μ ω ≠ 0 → ∀ j < u.m, ProfileBlock (E ω) st x₀ (φ ω) (j * u.n * u.Q) (u.n * u.Q)
    u.Rs u.ρ (slopeS c β x₀) (c * (T * β⁻¹)) (c * tiny d β T)
  point : ∀ ω, μ ω ≠ 0 → ∀ j < u.m, ProfileBlock (E ω) st x₀ (ψ ω) (j * u.n * u.Q) (u.n * u.Q)
    u.Rs u.ρ (slopeP c u.ρ x₀ (j * T)) (c * tiny d β T) (c * tiny₂ d β T)
  annulus : ∀ ω, μ ω ≠ 0 → ∀ i < u.m, ∀ (Ψ : Slots (B := B) Λ → ℝ) (Ψ₀ : ℝ),
    0 ≤ Ψ₀ → (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) → (∀ x, cutR d β / 4 ≤ ‖st x - x₀‖ → Ψ x ≤ Ψ₀) →
      ∑ j ∈ Finset.range (u.n * u.Q), ∑ x, |(E ω).defect (φ ω) (i * u.n * u.Q + j) x| * Ψ x ≤
        c * (T * β⁻¹ * Ψ₀) + c * tiny d β T
  smooth_le : ∀ ω, μ ω ≠ 0 → ∀ i < u.m, ∀ v x, ‖st x - v‖ ≤ u.ρ →
    φ ω (i * u.n * u.Q) x ≤ c * Sums.smoothG β (v - x₀)
  point_le : ∀ ω, μ ω ≠ 0 → ∀ i < u.m, ∀ v x, ‖st x - v‖ ≤ u.ρ →
    ψ ω (i * u.n * u.Q) x ≤ c * pointValue d u.ρ (i * T) (v - x₀)
  periodic : ∀ ω, (E ω).Periodic (u.m * u.n * u.Q)
  length : (u.m : ℝ) * T = β
  pow : ∃ k : ℕ, 3 ≤ k ∧ u.m = 2 ^ k
  T_le_ρ : T ≤ u.ρ
  ρ_sq : u.ρ ^ 2 ≤ β
  walk : (C.range : ℝ) * u.M ≤ c * T
  round_le : u.δ * u.n ≤ c * T
  KC_eq : u.KC = KC
  Rs_le : u.Rs ≤ 2 * cutR d β
  margin : u.Rs + 2 * ((u.m + 2) * (C.range * u.M)) ≤ u.S
  fine : u.ε * (1 + Fintype.card (Slots (B := B) Λ)) ≤ β ^ (-(2 * (d : ℝ) + 2))

section Facts
variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type}
  [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ}
  {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ} {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ}
  {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}

/-- The size of the block of the point part that starts at the time `s`. -/
def pointSize (d : ℕ) (β T s : ℝ) : ℝ :=
  T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)

/-- The mean total mass of the point part in the block `i`, without the constant. -/
def massSize (d : ℕ) (β T ρ : ℝ) (i : ℕ) : ℝ :=
  β ^ (-(d : ℝ) / 2) * (T * ((wide ρ (i * T) / Real.sqrt (1 + i * T)) ^ (d + 2) *
    (wide ρ (i * T))⁻¹))

/-- The allowed size of one period: `β ^ (- (d + 2) / 2 - ε / 4)`. -/
def goal (d : ℕ) (β : ℝ) : ℝ := β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)

/-- The deviation of a sum of two profiles. -/
theorem Env.dev_sum {V : Type} [Fintype V] (E : Env V) (φ ψ : ℕ → V → ℝ) (j n : ℕ) :
    E.dev (fun l x => φ l x + ψ l x) j n = E.dev φ j n + E.dev ψ j n := by
  have h : E.cut j (fun x => φ j x + ψ j x) = E.cut j (φ j) + E.cut j (ψ j) := by
    funext x; simp only [cut, Pi.add_apply]; split_ifs <;> simp
  have h' : E.cut (j + n) (fun x => φ (j + n) x + ψ (j + n) x) =
      E.cut (j + n) (φ (j + n)) + E.cut (j + n) (ψ (j + n)) := by
    funext x; simp only [cut, Pi.add_apply]; split_ifs <;> simp
  unfold dev
  rw [h, h', Matrix.mulVec_add]
  abel

namespace Dir
variable (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ)
include h

lemma c_pos : 0 < c := lt_of_lt_of_le one_pos h.scale.c_ge

lemma β_pos : 0 < β := lt_of_lt_of_le one_pos h.scale.β_ge

lemma T_ge_one : 1 ≤ T :=
  (Real.one_le_rpow h.scale.β_ge (by unfold deltaExp; positivity)).trans h.scale.T_ge

lemma T_pos : 0 < T := lt_of_lt_of_le one_pos h.T_ge_one

lemma cutR_ge : β ≤ cutR d β := by
  unfold cutR
  calc β = β ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.scale.β_ge (by
      have : 0 ≤ deltaExp d := by unfold deltaExp; positivity
      linarith)

lemma cutR_pos : 0 < cutR d β := h.β_pos.trans_le h.cutR_ge

lemma cutR_pow {e : ℝ} (he : 0 ≤ e) : cutR d β ^ (-e) ≤ β ^ (-e) :=
  Real.rpow_le_rpow_of_nonpos h.β_pos h.cutR_ge (by linarith)

lemma tiny_nonneg : 0 ≤ tiny d β T := by
  have := h.T_pos; have := h.β_pos; have := h.cutR_pos
  unfold tiny; positivity

lemma tiny₂_nonneg : 0 ≤ tiny₂ d β T := by
  have := h.T_pos; have := h.β_pos; have := h.cutR_pos
  unfold tiny₂; positivity

lemma tiny_le : tiny d β T ≤ T * (β⁻¹ * β ^ (-(d : ℝ))) := by
  have := h.T_pos; have := h.β_pos
  unfold tiny
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cutR_pow (Nat.cast_nonneg _))
    (inv_nonneg.2 h.β_pos.le)) h.T_pos.le

lemma tiny₂_le : tiny₂ d β T ≤ T * (β⁻¹ * β ^ (-(2 * (d : ℝ)))) := by
  have := h.T_pos; have := h.β_pos
  unfold tiny₂
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cutR_pow (by positivity))
    (inv_nonneg.2 h.β_pos.le)) h.T_pos.le

lemma time_le {i : ℕ} (hi : i ≤ u.m) : (i : ℝ) * T ≤ β := by
  rw [← h.length]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.T_pos.le

lemma small_nonneg : 0 ≤ small d β T := by
  have := h.T_pos; have := h.β_pos
  unfold small; positivity

lemma slopeS_nonneg (v : Fin d → ℤ) : 0 ≤ slopeS c β x₀ v := by
  have := h.c_pos; have := h.β_pos
  unfold slopeS Sums.smoothW; positivity

lemma slopeP_nonneg {s : ℝ} (hs : 0 ≤ s) (v : Fin d → ℤ) : 0 ≤ slopeP c u.ρ x₀ s v :=
  mul_nonneg h.c_pos.le (pointSlope_le C.hd h.scale.ρ.1 hs _).1

lemma time_nonneg (i : ℕ) : 0 ≤ (i : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) h.T_pos.le

lemma pointSize_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pointSize d β T s := by
  have := h.T_pos; have := h.β_pos
  unfold pointSize; positivity

lemma massSize_nonneg (i : ℕ) : 0 ≤ massSize d β T u.ρ i := by
  have := h.T_pos; have := h.β_pos
  have : 0 < wide u.ρ (i * T) := lt_of_lt_of_le (by linarith [h.scale.ρ.1]) (le_max_right _ _)
  unfold massSize; positivity

/-- `(T / β) β ^ (- d)` squared is smaller than the size of any block. -/
lemma tiny_sq_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ β) :
    tiny d β T ^ 2 ≤ 2 ^ (((d : ℝ) + 2) / 2) * pointSize d β T s := by
  have hβ := h.β_pos; have hT := h.T_pos; have hβ1 := h.scale.β_ge
  have h1 : tiny d β T ^ 2 ≤ T ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2)) := by
    calc tiny d β T ^ 2 ≤ (T * (β⁻¹ * β ^ (-(d : ℝ)))) ^ 2 := by
          exact pow_le_pow_left₀ h.tiny_nonneg h.tiny_le 2
      _ = T ^ 2 * β ^ (-(2 * ((d : ℝ) + 1))) := by
          rw [mul_pow, ← Real.rpow_neg_one, ← Real.rpow_add hβ, ← Real.rpow_mul_natCast hβ.le]
          congr 2; push_cast; ring
      _ ≤ _ := by
          rw [← Real.rpow_add hβ]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 ?_) (by positivity)
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
          linarith
  have h2 : β ^ (-((d : ℝ) + 2) / 2) ≤
      2 ^ (((d : ℝ) + 2) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2) := by
    have h3 : (2 * β) ^ (-((d : ℝ) + 2) / 2) ≤ (1 + s) ^ (-((d : ℝ) + 2) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        linarith)
    calc β ^ (-((d : ℝ) + 2) / 2) =
          2 ^ (((d : ℝ) + 2) / 2) * (2 * β) ^ (-((d : ℝ) + 2) / 2) := by
          rw [Real.mul_rpow (by norm_num) hβ.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]
          rw [show ((d : ℝ) + 2) / 2 + -((d : ℝ) + 2) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : T ^ 2 ≤ T ^ (2 * d + 6) := pow_le_pow_right₀ h.T_ge_one (by omega)
  calc _ ≤ T ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2)) := h1
    _ ≤ T ^ (2 * d + 6) * (β ^ (-(d : ℝ) / 2) *
        (2 ^ (((d : ℝ) + 2) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) := by gcongr
    _ = _ := by unfold pointSize; ring

/-- The numbers of an interval of blocks, put together. -/
lemma interval_le {χ : Ω → ℕ → Slots (B := B) Λ → ℝ} [Nonempty B] {g : ℕ → (Fin d → ℤ) → ℝ}
    {r₁ rs P c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hP : 0 ≤ P)
    (hp : ∀ ω, μ ω ≠ 0 → ∀ j < u.m,
      ProfileBlock (E ω) st x₀ (χ ω) (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g j) r₁ rs)
    (hg : ∀ j v, 0 ≤ g j v) (hr₁ : 0 ≤ r₁) (hrs : 0 ≤ rs) {j k : ℕ} (hjk : j + k < u.m)
    (hb : ∀ i ≤ k, meanPrice C B Λ x₀ u lam Kc (g (j + i)) r₁ rs ≤ c₁ * (T * P) ∧
      meanSq C B Λ x₀ u lam (g (j + i)) r₁ rs ≤ c₁ * P ∧
      meanErr C B Λ x₀ u lam (g (j + i)) r₁ ≤ c₁ * P) :
    ∑ ω, μ ω * sqn ((E ω).dev (χ ω) (j * u.n * u.Q) ((k + 1) * (u.n * u.Q))) ≤
      8 * c * c₁ * ((k + 1) * P) := by
  have hT := h.T_pos
  have hc := h.scale.c_ge
  have hround := h.scale.round
  have hpos : 0 < c⁻¹ * T := mul_pos (inv_pos.2 h.c_pos) hT
  have hϱ : 0 ≤ u.ϱ := by rw [h.scale.ϱ]; exact h.cutR_pos.le
  refine (h.fam.interval hp hg hr₁ hrs h.scale.Ck.1 hϱ hjk).trans ?_
  have h1 : ∑ i ∈ Finset.range k, meanPrice C B Λ x₀ u lam Kc (g (j + i)) r₁ rs ≤
      k * (c₁ * (T * P)) := by
    refine (Finset.sum_le_sum fun i hi => (hb i (Finset.mem_range.1 hi).le).1).trans ?_
    simp
  have h2 : ∑ i ∈ Finset.range k, meanErr C B Λ x₀ u lam (g (j + i)) r₁ ≤ k * (c₁ * P) := by
    refine (Finset.sum_le_sum fun i hi => (hb i (Finset.mem_range.1 hi).le).2.2).trans ?_
    simp
  have h3 := (hb k le_rfl).2.1
  have h4 : (∑ i ∈ Finset.range k, meanPrice C B Λ x₀ u lam Kc (g (j + i)) r₁ rs) /
      (u.δ * (u.n / 2)) ≤ c * (k * (c₁ * P)) := by
    rw [div_le_iff₀ (hpos.trans_le hround)]
    calc _ ≤ k * (c₁ * (T * P)) := h1
      _ = c * (k * (c₁ * P)) * (c⁻¹ * T) := by field_simp [h.c_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hround (by have := h.c_pos; positivity)
  have h5 : (k : ℝ) * (c₁ * P) ≤ c * (k * (c₁ * P)) := le_mul_of_one_le_left (by positivity) hc
  have h6 : c₁ * P ≤ c * (c₁ * P) := le_mul_of_one_le_left (by positivity) hc
  have h7 : 0 ≤ c * (c₁ * P) := by have := h.c_pos; positivity
  calc _ ≤ 4 * (c * (k * (c₁ * P))) + 4 * (c * (k * (c₁ * P))) + 2 * (c * (c₁ * P)) := by
        gcongr
        · exact h2.trans h5
        · exact h3.trans h6
    _ ≤ _ := by nlinarith

end Dir

end Facts

end HeisenbergDyson
