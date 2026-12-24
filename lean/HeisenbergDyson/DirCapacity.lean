-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DirDecay

@[expose] public section

/-!
# The deviation over the period against a test vector
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

namespace Dir
variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Ω : Type}
  [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {a b : ℕ → Slots (B := B) Λ}
  {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ} {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ}
  {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
  (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ)
include h

lemma goal_nonneg : 0 ≤ goal d β := Real.rpow_nonneg h.β_pos.le _

lemma tin_nonneg (y : Slots (B := B) Λ → ℝ) (ω : Ω) (hω : μ ω ≠ 0) : 0 ≤ u.tin (sqn y) :=
  mul_nonneg (mul_nonneg (mul_nonneg (h.fam.side ω hω).ε_nonneg h.fam.δ_pos.le) (by positivity))
    (sqn_nonneg _)

/-- The blocks from `j` to the end of the period against a vector, in the mean. -/
lemma late_mean [Nonempty B] {χ : Ω → ℕ → Slots (B := B) Λ → ℝ} {g : ℕ → (Fin d → ℤ) → ℝ}
    {r₁ rs P c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hP : 0 ≤ P)
    (hp : ∀ ω, μ ω ≠ 0 → ∀ j < u.m,
      ProfileBlock (E ω) st x₀ (χ ω) (j * u.n * u.Q) (u.n * u.Q) u.Rs u.ρ (g j) r₁ rs)
    (hg : ∀ j v, 0 ≤ g j v) (hr₁ : 0 ≤ r₁) (hrs : 0 ≤ rs) {j k : ℕ} (hjk : j + k + 1 = u.m)
    (hb : ∀ i ≤ k, meanPrice C B Λ x₀ u lam Kc (g (j + i)) r₁ rs ≤ c₁ * (T * P) ∧
      meanSq C B Λ x₀ u lam (g (j + i)) r₁ rs ≤ c₁ * P ∧
      meanErr C B Λ x₀ u lam (g (j + i)) r₁ ≤ c₁ * P) :
    ∃ A err : Ω → ℝ, (∀ ω, 0 ≤ A ω ∧ 0 ≤ err ω) ∧
      (∀ ω, μ ω ≠ 0 → ∀ y : Slots (B := B) Λ → ℝ, (∀ x, |y x| ≤ 1) →
        (∀ x, x ∉ (E ω).H 0 ∩ (E ω).I → y x = 0) →
        |∑ x, (E ω).dev (χ ω) (j * u.n * u.Q) ((k + 1) * (u.n * u.Q)) x * y x| ≤
          Real.sqrt (A ω) * Real.sqrt (2 * (E ω).loss (u.m * u.n * u.Q) y + u.tin (sqn y)) +
            err ω) ∧
      ∑ ω, μ ω * A ω ≤ 6 * c * c₁ * (u.m * P) ∧ ∑ ω, μ ω * err ω ≤ c₁ * (u.m * P) := by
  have hT := h.T_pos
  have hc := h.scale.c_ge
  have hround := h.scale.round
  have hpos : 0 < c⁻¹ * T := mul_pos (inv_pos.2 h.c_pos) hT
  have hδn : 0 < u.δ * (u.n / 2) := hpos.trans_le hround
  have hϱ : 0 < u.ϱ := by rw [h.scale.ϱ]; exact h.cutR_pos
  have hrest : 0 ≤ u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)) := by
    have := h.scale.KC.1; have := h.scale.Ck.1
    positivity
  have hm : (1 : ℝ) ≤ u.m := by
    have : 1 ≤ u.m := by omega
    exact_mod_cast this
  have hkm : ((k + 1 : ℕ) : ℝ) ≤ u.m := by
    have : k + 1 ≤ u.m := by omega
    exact_mod_cast this
  let A₀ : Ω → ℝ := fun ω => 3 * ((∑ i ∈ Finset.range (k + 1),
    blockPrice C (E ω) x₀ u (g (j + i)) r₁ rs (j + i)) / (u.δ * (u.n / 2)) +
      blockSq C (E ω) x₀ u (g (j + k)) r₁ rs (j + k))
  let err₀ : Ω → ℝ := fun ω => ∑ i ∈ Finset.range (k + 1), blockErr C (E ω) x₀ u (g (j + i)) r₁ (j + i)
  have herr0 : ∀ ω, 0 ≤ err₀ ω := fun ω => Finset.sum_nonneg fun i _ =>
    mul_nonneg h.lk_nonneg (by have := sum1_nonneg (C := C) (E := E ω) (x₀ := x₀) (u := u) (hg (j + i)) (j + i); positivity)
  have hA0 : ∀ ω, μ ω ≠ 0 → 0 ≤ A₀ ω := fun ω hω => by
    have h1 : 0 ≤ ∑ i ∈ Finset.range (k + 1),
        blockPrice C (E ω) x₀ u (g (j + i)) r₁ rs (j + i) := Finset.sum_nonneg fun i hi =>
      (h.fam.side ω hω).price_nonneg (hp ω hω (j + i) (by have := Finset.mem_range.1 hi; omega)) _
    have h2 : 0 ≤ blockSq C (E ω) x₀ u (g (j + k)) r₁ rs (j + k) := by
      have := sum2_nonneg (C := C) (E := E ω) (x₀ := x₀) (u := u) (g (j + k)) (j + k)
      unfold blockSq; positivity
    exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg h1 hδn.le) h2)
  refine ⟨fun ω => max (A₀ ω) 0, err₀, fun ω => ⟨le_max_right _ _, herr0 ω⟩, ?_, ?_, ?_⟩
  · intro ω hω y hy hys
    obtain ⟨e, he0, he1, he2⟩ := (h.fam.side ω hω).late (h.periodic ω) hjk
      (fun i hi => hp ω hω (j + i) (by omega)) y hy hys
    refine he1.trans (add_le_add ?_ le_rfl)
    rw [← Real.sqrt_mul (le_max_right _ _)]
    refine Real.le_sqrt_of_sq_le (he2.trans ?_)
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
    have := (E ω).loss_nonneg (u.m * u.n * u.Q) y
    have := h.tin_nonneg y ω hω
    positivity
  · have h1 : ∑ i ∈ Finset.range (k + 1), meanPrice C B Λ x₀ u lam Kc (g (j + i)) r₁ rs ≤
        u.m * (c₁ * (T * P)) := by
      refine (Finset.sum_le_sum fun i hi =>
        (hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).1).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hkm (by positivity)
    calc _ ≤ ∑ ω, μ ω * A₀ ω := h.fam.mono fun ω hω => (max_eq_left (hA0 ω hω)).le
      _ = 3 * ((∑ i ∈ Finset.range (k + 1), ∑ ω, μ ω *
            blockPrice C (E ω) x₀ u (g (j + i)) r₁ rs (j + i)) / (u.δ * (u.n / 2)) +
          ∑ ω, μ ω * blockSq C (E ω) x₀ u (g (j + k)) r₁ rs (j + k)) := by
          rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum]
          simp only [A₀]
          ring
      _ ≤ 3 * (u.m * (c₁ * (T * P)) / (u.δ * (u.n / 2)) + c₁ * P) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · refine div_le_div_of_nonneg_right (le_trans (Finset.sum_le_sum fun i _ => ?_) h1) hδn.le
            exact h.fam.mean_price (hg _) hrest _
          · exact (h.fam.mean_sq (hg _) hr₁ hrs _).trans (hb k le_rfl).2.1
      _ ≤ 3 * (c * (c₁ * (u.m * P)) + c * (c₁ * (u.m * P))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · rw [div_le_iff₀ hδn]
            calc _ = c * (c₁ * (u.m * P)) * (c⁻¹ * T) := by field_simp [h.c_pos.ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left hround (by have := h.c_pos; positivity)
          · calc c₁ * P ≤ c₁ * (u.m * P) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP hm) hc₁
              _ ≤ _ := le_mul_of_one_le_left (by positivity) hc
      _ = _ := by ring
  · calc _ = ∑ i ∈ Finset.range (k + 1), ∑ ω, μ ω * blockErr C (E ω) x₀ u (g (j + i)) r₁ (j + i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), c₁ * P := Finset.sum_le_sum fun i hi =>
          (h.fam.mean_err (hg _) hr₁ _).trans (hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2.2
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc _ ≤ (u.m : ℝ) * (c₁ * P) := mul_le_mul_of_nonneg_right hkm (by positivity)
            _ = _ := by ring

/-- Powers of `T` cost little. -/
lemma T_pow_le : T ^ (2 * d + 6) ≤ 2 ^ (2 * d + 6) * β ^ (1 / 25 : ℝ) := by
  have hd := h.d_ge
  calc _ ≤ (2 * β ^ deltaExp d) ^ (2 * d + 6) := pow_le_pow_left₀ h.T_pos.le h.scale.T_le _
    _ = 2 ^ (2 * d + 6) * β ^ (deltaExp d * (2 * d + 6 : ℕ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast h.β_pos.le]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.scale.β_ge ?_)
          (by positivity)
        unfold deltaExp
        push_cast
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith

lemma delta_le : deltaExp d ≤ 1 / 300 := by
  unfold deltaExp
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.d_ge])

lemma delta_nonneg : 0 ≤ deltaExp d := by unfold deltaExp; positivity

/-- The size that comes from the early blocks. -/
lemma early_goal : T ^ (2 * d + 6) * β ^ (-(d : ℝ)) ≤ 2 ^ (2 * d + 6) * goal d β := by
  have hβ := h.β_pos; have hd := h.d_ge; have hε := h.delta_le
  calc _ ≤ 2 ^ (2 * d + 6) * β ^ (1 / 25 : ℝ) * β ^ (-(d : ℝ)) :=
        mul_le_mul_of_nonneg_right h.T_pow_le (by positivity)
    _ = 2 ^ (2 * d + 6) * β ^ (1 / 25 + -(d : ℝ)) := by rw [Real.rpow_add hβ]; ring
    _ ≤ _ := by
        unfold goal
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.scale.β_ge
          (by linarith)) (by positivity)

lemma half {k : ℕ} (hk : 3 ≤ k) (hm : u.m = 2 ^ k) : ∃ q, 1 ≤ q ∧ u.m = 4 * q := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨2 * 2 ^ i, by have := Nat.one_le_two_pow (n := i); omega, by rw [hm, pow_add]; ring⟩

end Dir

/-- **The point part of the first half of the period against a vector.** -/
theorem dir_first_half (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B]
    (c KC : ℝ) (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ → c' ≤ β →
      ∀ q : ℕ, 1 ≤ q → u.m = 4 * q → ∀ ω, μ ω ≠ 0 →
        ∀ y : Slots (B := B) Λ → ℝ, (∀ x, |y x| ≤ 1) →
        (∀ x, x ∉ (E ω).H 0 ∩ (E ω).I → y x = 0) →
        |∑ x, ((E ω).T (2 * q * u.n * u.Q) (2 * q * (u.n * u.Q)) *ᵥ
          (E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q))) x * y x| ≤
          Real.sqrt (c' * (β ^ (-(d : ℝ) / 2) * (∑ i ∈ Finset.range (2 * q),
            (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T)) ^ 2 +
              β ^ (-(2 * (d : ℝ))))) *
            Real.sqrt (2 * (E ω).loss (u.m * u.n * u.Q) y + u.tin (sqn y)) +
              c' * β ^ (-(d : ℝ)) := by
  obtain ⟨c₁, h1, hdec⟩ := dir_decay C B c KC hKC
  obtain ⟨Kv, hKv, hv⟩ := slots_card d B
  set c₂ := max c 1 with hc₂
  have hc₂1 : 1 ≤ c₂ := le_max_right _ _
  set c₃ := 4 * c₂ * c₂ * (c₂ * c₁ * 4 ^ ((d : ℝ) / 2) + 1) with hc₃
  have h4d : (1 : ℝ) ≤ 4 ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hc₃0 : c₁ ≤ c₃ := by
    have : c₁ ≤ c₂ * c₁ * 4 ^ ((d : ℝ) / 2) := by
      calc c₁ = 1 * c₁ * 1 := by ring
        _ ≤ _ := by gcongr
    have h5 : 1 ≤ 4 * c₂ * c₂ := by nlinarith
    calc c₁ ≤ 1 * (c₂ * c₁ * 4 ^ ((d : ℝ) / 2) + 1) := by linarith
      _ ≤ _ := by rw [hc₃]; gcongr
  refine ⟨c₃ + 4 * Kv * 2 ^ d, by have : 0 < 4 * Kv * 2 ^ d := by positivity
                                  linarith, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h hlarge q hq hm ω hω y hy hys
  have hKv0 : 0 < 4 * Kv * 2 ^ d := by positivity
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos; have hβ1 := h.scale.β_ge
  have hd := h.d_ge
  have hs := h.fam.side ω hω
  have hp := h.point ω hω
  have hprof := hp 0 (by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqT : 4 * (q * T) = β := by rw [← h.length, hm]; push_cast; ring
  set M₁ := ∑ i ∈ Finset.range (2 * q),
    (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T) with hM₁
  have hl1 : ∑ x, |(E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q)) x| ≤ M₁ := by
    have h1 := hs.l1_blocks (g := fun i => slopeP c u.ρ x₀ (i * T)) (j := 0) (k := 2 * q) (by omega)
      (φ := ψ ω) (r₁ := c * tiny d β T) (rs := c * tiny₂ d β T) fun i hi => hp (0 + i) (by omega)
    simpa only [zero_add] using h1
  set v := (E ω).T (2 * q * u.n * u.Q) (q * u.n * u.Q) *ᵥ
    (E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q)) with hv'
  have hdecω := hdec Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h (by linarith) ω hω (2 * q) q hq (by omega)
  have hvol : ∀ l, ∑ x, ψ ω l x ≤ Kv * (2 * cutR d β) ^ d := fun l =>
    (sum_le_slots (ψ ω l) x₀ (2 * cutR d β) (fun x => (hprof.unit l x).2) fun x hx =>
      (hprof.supp l x hx).trans h.Rs_le).trans (hv Λ x₀ _ (by linarith [h.cutR_ge]))
  have hvs : ∀ x, x ∉ (E ω).H (3 * q * u.n * u.Q) ∩ (E ω).I → v x = 0 := by
    intro x hx
    refine (E ω).T_support _ _ (fun y hy => (E ω).dev_support (ψ ω) (hs.vanish hprof.supp) _ _ ?_) ?_
    · rwa [show 0 * u.n * u.Q + 2 * q * (u.n * u.Q) = 2 * q * u.n * u.Q by ring]
    · rwa [show 2 * q * u.n * u.Q + q * u.n * u.Q = 3 * q * u.n * u.Q by ring]
  have hcomp : ∀ i, (E ω).T (3 * q * u.n * u.Q) i *ᵥ v = (E ω).T (2 * q * u.n * u.Q)
      (q * u.n * u.Q + i) *ᵥ (E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q)) := by
    intro i
    rw [hv', Matrix.mulVec_mulVec, (E ω).T_add,
      show 2 * q * u.n * u.Q + q * u.n * u.Q = 3 * q * u.n * u.Q by ring]
  have hτ : ∀ i ≤ q * u.n, (∑ x, if u.S' < ‖st x - x₀‖ then
      |((E ω).T (3 * q * u.n * u.Q) (i * u.Q) *ᵥ v) x| else 0) ≤
        4 * Kv * 2 ^ d * β ^ (-(d : ℝ)) := by
    intro i hi
    have hSS : u.Rs + (u.m + 2) * (C.range * u.M) ≤ u.S := by
      have := h.margin
      have h0 : (0 : ℝ) ≤ (u.m + 2) * (C.range * u.M) := by positivity
      linarith
    have hfar := hs.dev_far (ψ := ψ ω) (vol := Kv * (2 * cutR d β) ^ d)
      (fun l x => (hprof.unit l x).1) hprof.supp hvol (j := 0) (k := 2 * q) (k' := 2 * q)
      (i := q * u.n + i) (by omega) (by nlinarith) le_rfl hSS
    refine le_trans ?_ (hfar.trans (h.tail_le hKv.le))
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hcomp, show q * u.n * u.Q + i * u.Q = (q * u.n + i) * u.Q by ring, zero_add]
    have hout : u.S ≤ u.S' := by
      have := hs.outer
      have h0 : (0 : ℝ) ≤ C.range * u.M := by positivity
      linarith
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt (hSS.trans hout) h2) h3
    · exact abs_nonneg _
    · exact le_rfl
  obtain ⟨e, he0, he1, he2⟩ := hs.early (h.periodic ω) (j := 3 * q) (k := q) (by omega) hq v
    (ϱ := Real.sqrt β) (M₁ := M₁) (Real.one_le_sqrt.2 hβ1) hvs
    ((l1_mulVec ((E ω).T_sub _ _) _).trans hl1) hdecω hτ y hy hys
  have hsum : ∑ x, ((E ω).T (2 * q * u.n * u.Q) (2 * q * (u.n * u.Q)) *ᵥ
      (E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q))) x * y x =
      ∑ x, ((E ω).T (3 * q * u.n * u.Q) (q * u.n * u.Q) *ᵥ v) x * y x := by
    rw [hcomp, show 2 * q * (u.n * u.Q) = q * u.n * u.Q + q * u.n * u.Q by ring]
  rw [hsum]
  have hD : 0 ≤ 2 * (E ω).loss (u.m * u.n * u.Q) y + u.tin (sqn y) := by
    have := (E ω).loss_nonneg (u.m * u.n * u.Q) y
    have := h.tin_nonneg y ω hω
    positivity
  set Dl := 2 * (E ω).loss (u.m * u.n * u.Q) y + u.tin (sqn y) with hDl
  set X := β ^ (-(d : ℝ) / 2) * M₁ ^ 2 with hX
  set Z := β ^ (-(2 * (d : ℝ))) with hZ
  have hX0 : 0 ≤ X := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hcc : c ≤ c₂ := le_max_left _ _
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hsqβ' : Real.sqrt β ^ (2 - (d : ℝ)) * M₁ ^ 2 = β * X := by
    rw [hX, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le, ← mul_assoc]
    congr 1
    nth_rw 2 [← Real.rpow_one β]
    rw [← Real.rpow_add hβ]; congr 1; ring
  have hqpow : (q * T) ^ (-(d : ℝ) / 2) = 4 ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    rw [← hqT, Real.mul_rpow (x := 4) (y := q * T) (by norm_num) (by positivity), ← mul_assoc,
      ← Real.rpow_add (by norm_num), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero,
      one_mul]
  have hs₂ : c₁ * ((q * T) ^ (-(d : ℝ) / 2) * M₁ ^ 2 + Z) ≤ c₁ * 4 ^ ((d : ℝ) / 2) * (X + Z) := by
    rw [hqpow]
    have h5 : c₁ * Z ≤ c₁ * 4 ^ ((d : ℝ) / 2) * Z :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h4d) hZ0
    calc _ = c₁ * 4 ^ ((d : ℝ) / 2) * X + c₁ * Z := by rw [hX]; ring
      _ ≤ _ := by linarith
  have hδ : (4 * c₂)⁻¹ * β ≤ u.δ * (q * (u.n / 2)) := by
    have h5 : c₂⁻¹ * T ≤ u.δ * (u.n / 2) := by
      refine le_trans ?_ h.scale.round
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hcc) hT.le
    calc _ = q * (c₂⁻¹ * T) := by rw [← hqT, mul_inv]; ring
      _ ≤ q * (u.δ * (u.n / 2)) := mul_le_mul_of_nonneg_left h5 hq0.le
      _ = _ := by ring
  have hfinal : e ^ 2 ≤ c₃ * (X + Z) * Dl := by
    have hKC' := h.scale.KC; have hCk := h.scale.Ck
    have h6 : u.KC * (u.Ck * Real.sqrt β ^ 2 * (c₁ * ((q * T) ^ (-(d : ℝ) / 2) * M₁ ^ 2 + Z)) +
        Real.sqrt β ^ (2 - (d : ℝ)) * M₁ ^ 2) ≤
        c₂ * (c₂ * β * (c₁ * 4 ^ ((d : ℝ) / 2) * (X + Z)) + β * (X + Z)) := by
      rw [hsqβ, hsqβ']
      have hin : 0 ≤ c₁ * ((q * T) ^ (-(d : ℝ) / 2) * M₁ ^ 2 + Z) := by positivity
      have := hCk.1
      refine mul_le_mul (hKC'.2.trans hcc) (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right
        (hCk.2.trans hcc) hβ.le) hs₂ hin (by positivity)) (by nlinarith)) (by positivity)
        (by linarith)
    have h7 : 0 < (4 * c₂)⁻¹ * β := by positivity
    calc e ^ 2 ≤ _ := he2
      _ = u.KC * (u.Ck * Real.sqrt β ^ 2 * (c₁ * ((q * T) ^ (-(d : ℝ) / 2) * M₁ ^ 2 + Z)) +
          Real.sqrt β ^ (2 - (d : ℝ)) * M₁ ^ 2) * (Dl / (u.δ * (q * (u.n / 2)))) := by
          rw [div_div]
      _ ≤ c₂ * (c₂ * β * (c₁ * 4 ^ ((d : ℝ) / 2) * (X + Z)) + β * (X + Z)) *
          (Dl / ((4 * c₂)⁻¹ * β)) := by
          refine mul_le_mul h6 (div_le_div_of_nonneg_left hD h7 hδ)
            (div_nonneg hD (h7.le.trans hδ)) (by positivity)
      _ = _ := by rw [hc₃]; field_simp
  refine he1.trans (add_le_add ?_ ?_)
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le (hfinal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hD))
  · exact mul_le_mul_of_nonneg_right (by linarith [h1]) (by positivity)

set_option maxHeartbeats 800000 in
/-- **The deviation over the period against a test vector.** -/
theorem dir_capacity (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B]
    (c KC : ℝ) (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ → c' ≤ β →
      ∃ X err : Ω → ℝ, (∀ ω, 0 ≤ X ω ∧ 0 ≤ err ω) ∧
        (∀ ω, μ ω ≠ 0 → ∀ y : Slots (B := B) Λ → ℝ, (∀ x, |y x| ≤ 1) →
          (∀ x, x ∉ (E ω).H 0 ∩ (E ω).I → y x = 0) →
          |∑ x, ((E ω).dev (φ ω) 0 (u.m * u.n * u.Q) x + (E ω).dev (ψ ω) 0 (u.m * u.n * u.Q) x) *
            y x| ≤ X ω * Real.sqrt (2 * (E ω).loss (u.m * u.n * u.Q) y + u.tin (sqn y)) + err ω) ∧
        ∑ ω, μ ω * X ω ^ 2 ≤ c' * goal d β ∧ ∑ ω, μ ω * err ω ≤ c' * goal d β := by
  obtain ⟨c₁, h1, hbS⟩ := budget_smooth C B c
  obtain ⟨c₂, h2, hbP⟩ := budget_point C B c
  obtain ⟨c₃, h3, hhalf⟩ := dir_first_half C B c KC hKC
  obtain ⟨c₄, h4, hmass⟩ := dir_mass C B c KC
  set c₀ := max c 1 with hc₀
  have hc₀1 : 1 ≤ c₀ := le_max_right _ _
  set D₁ : ℝ := 2 ^ (2 * d + 6) with hD₁
  set D₂ : ℝ := 2 ^ (((d : ℝ) + 2) / 2) with hD₂
  have hD₁1 : 1 ≤ D₁ := one_le_pow₀ (by norm_num)
  have hD₂0 : 0 < D₂ := by positivity
  set a₁ := 6 * c₀ * c₁ with ha₁
  set a₂ := 6 * c₀ * c₂ * (D₂ * D₁) with ha₂
  set a₃ := c₃ * (c₄ * D₁ + D₁) with ha₃
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  have ha₃0 : 0 ≤ a₃ := by positivity
  refine ⟨3 * (a₁ + a₂ + a₃) + (c₁ + c₂ * (D₂ * D₁) + c₃ * D₁) + c₃, ?_, ?_⟩
  · have : 0 ≤ c₂ * (D₂ * D₁) := by positivity
    have : 0 ≤ c₃ * D₁ := by positivity
    linarith
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h hlarge
  have hT := h.T_pos; have hβ := h.β_pos; have hc := h.c_pos; have hβ1 := h.scale.β_ge
  have hd := h.d_ge; have hT1 := h.T_ge_one
  have hcc : c ≤ c₀ := le_max_left _ _
  have hgoal := h.goal_nonneg
  obtain ⟨k₀, hk₀, hpow⟩ := h.pow
  obtain ⟨q, hq, hm⟩ := h.half hk₀ hpow
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqT : 4 * (q * T) = β := by rw [← h.length, hm]; push_cast; ring
  have hmβ : (u.m : ℝ) * small d β T = goal d β := by
    unfold small goal
    rw [← mul_assoc, ← mul_div_assoc, h.length, div_self hβ.ne', one_mul]
  have hbase : β ^ (-(d : ℝ)) ≤ D₁ * goal d β := by
    refine le_trans ?_ h.early_goal
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT1)
  have hZ : β ^ (-(2 * (d : ℝ))) ≤ D₁ * goal d β :=
    (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)).trans hbase
  -- the smooth part
  obtain ⟨A₁, e₁, hA₁, hy₁, hE₁, hr₁⟩ := h.late_mean (χ := φ) (g := fun _ => slopeS c β x₀)
    (c₁ := c₁) (P := small d β T) (by linarith) h.small_nonneg h.smooth
    (fun _ v => h.slopeS_nonneg v) (by positivity) (mul_nonneg hc.le h.tiny_nonneg)
    (j := 0) (k := u.m - 1) (by omega) fun i _ =>
      hbS Λ x₀ u lam Kc β T c _ _ h.scale hc.le le_rfl (by positivity) le_rfl
        (mul_nonneg hc.le h.tiny_nonneg) le_rfl
  rw [hmβ] at hE₁ hr₁
  -- the late half of the point part
  set P := T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * ((2 * q : ℕ) * T) ^ (-((d : ℝ) + 2) / 2) with hP
  have h2q : (0 : ℝ) < ((2 * q : ℕ) : ℝ) * T := by push_cast; positivity
  have hP0 : 0 ≤ P := by positivity
  have hmP : (u.m : ℝ) * P ≤ D₂ * D₁ * goal d β := by
    have h5 : (((2 * q : ℕ) : ℝ) * T) ^ (-((d : ℝ) + 2) / 2) =
        D₂ * β ^ (-((d : ℝ) + 2) / 2) := by
      have h6 : β = 2 * (((2 * q : ℕ) : ℝ) * T) := by rw [← hqT]; push_cast; ring
      rw [h6, Real.mul_rpow (x := 2) (by norm_num) h2q.le, hD₂, ← mul_assoc,
        ← Real.rpow_add (by norm_num),
        show ((d : ℝ) + 2) / 2 + -((d : ℝ) + 2) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    calc _ ≤ β * P := mul_le_mul_of_nonneg_right h.m_le hP0
      _ = D₂ * (T ^ (2 * d + 6) *
          (β ^ (1 : ℝ) * β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2))) := by
          rw [hP, h5, Real.rpow_one]; ring
      _ = D₂ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ))) := by
          rw [← Real.rpow_add hβ, ← Real.rpow_add hβ]; congr 3; ring
      _ ≤ D₂ * (D₁ * goal d β) := mul_le_mul_of_nonneg_left h.early_goal hD₂0.le
      _ = _ := by ring
  obtain ⟨A₂, e₂, hA₂, hy₂, hE₂, hr₂⟩ := h.late_mean (χ := ψ)
    (g := fun i => slopeP c u.ρ x₀ (i * T)) (c₁ := c₂) (P := P) (by linarith) hP0 h.point
    (fun i v => h.slopeP_nonneg (h.time_nonneg i) v) (mul_nonneg hc.le h.tiny_nonneg)
    (mul_nonneg hc.le h.tiny₂_nonneg) (j := 2 * q) (k := 2 * q - 1) (by omega) fun i hi => by
      have hs := h.time_nonneg (2 * q + i)
      have hsβ := h.time_le (i := 2 * q + i) (by omega)
      obtain ⟨b1, b2, b3, -, -⟩ := hbP Λ x₀ u lam Kc β T c (c * tiny d β T) (c * tiny₂ d β T)
        ((2 * q + i : ℕ) * T) h.scale hc.le le_rfl hs hsβ (mul_nonneg hc.le h.tiny_nonneg) le_rfl
        (mul_nonneg hc.le h.tiny₂_nonneg) le_rfl
      have h5 : (1 + (2 * q + i : ℕ) * T) ^ (-((d : ℝ) + 2) / 2) ≤
          ((2 * q : ℕ) * T) ^ (-((d : ℝ) + 2) / 2) := by
        refine Real.rpow_le_rpow_of_nonpos h2q ?_ (by linarith)
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hT.le]
      have h6 : c₂ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) *
          (1 + (2 * q + i : ℕ) * T) ^ (-((d : ℝ) + 2) / 2)) ≤ c₂ * P :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) (by linarith)
      exact ⟨(b1.trans h6).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP0 hT1)
        (by linarith)), b2.trans h6, b3.trans h6⟩
  -- the early half of the point part
  set M : Ω → ℝ := fun ω => ∑ i ∈ Finset.range (2 * q),
    (sum1 C (E ω) x₀ u (slopeP c u.ρ x₀ (i * T)) i + c * tiny d β T) with hM
  set A₃ : Ω → ℝ := fun ω => c₃ * (β ^ (-(d : ℝ) / 2) * M ω ^ 2 + β ^ (-(2 * (d : ℝ)))) with hA₃
  have hA₃0 : ∀ ω, 0 ≤ A₃ ω := fun ω => by simp only [hA₃]; positivity
  have hy₃ := hhalf Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h (by
    have : 0 ≤ c₂ * (D₂ * D₁) := by positivity
    have : 0 ≤ c₃ * D₁ := by positivity
    linarith) q hq hm
  have hE₃ : ∑ ω, μ ω * A₃ ω ≤ a₃ * goal d β := by
    have h5 := hmass Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h (2 * q) (by omega)
    calc _ = c₃ * β ^ (-(d : ℝ) / 2) * ∑ ω, μ ω * M ω ^ 2 +
          ∑ ω, μ ω * (c₃ * β ^ (-(2 * (d : ℝ)))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by simp only [hA₃]; ring
      _ ≤ c₃ * β ^ (-(d : ℝ) / 2) * (c₄ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2))) +
          c₃ * β ^ (-(2 * (d : ℝ))) := add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity))
            (h.fam.const (by positivity))
      _ = c₃ * (c₄ * (T ^ (2 * d + 6) * β ^ (-(d : ℝ)))) + c₃ * β ^ (-(2 * (d : ℝ))) := by
          have h6 : β ^ (-(d : ℝ)) = β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_add hβ]; congr 1; ring
          rw [h6]; ring
      _ ≤ c₃ * (c₄ * (D₁ * goal d β)) + c₃ * (D₁ * goal d β) := by
          have := h.early_goal
          gcongr
      _ = _ := by rw [ha₃]; ring
  refine ⟨fun ω => Real.sqrt (A₁ ω) + Real.sqrt (A₂ ω) + Real.sqrt (A₃ ω),
    fun ω => e₁ ω + e₂ ω + c₃ * β ^ (-(d : ℝ)), fun ω => ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩
  · have := (hA₁ ω).2; have := (hA₂ ω).2
    positivity
  · intro ω hω y hy hys
    have z₁ := hy₁ ω hω y hy hys
    have z₂ := hy₂ ω hω y hy hys
    have z₃ := hy₃ ω hω y hy hys
    have hd₁ : (E ω).dev (φ ω) (0 * u.n * u.Q) ((u.m - 1 + 1) * (u.n * u.Q)) =
        (E ω).dev (φ ω) 0 (u.m * u.n * u.Q) := by
      rw [show u.m - 1 + 1 = u.m by omega, show u.m * (u.n * u.Q) = u.m * u.n * u.Q by ring,
        zero_mul, zero_mul]
    have hd₂ : (E ω).dev (ψ ω) 0 (u.m * u.n * u.Q) =
        (E ω).T (2 * q * u.n * u.Q) (2 * q * (u.n * u.Q)) *ᵥ
          (E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q)) +
        (E ω).dev (ψ ω) (2 * q * u.n * u.Q) ((2 * q - 1 + 1) * (u.n * u.Q)) := by
      have h6 := (E ω).dev_add (ψ ω) 0 (2 * q * u.n * u.Q) (2 * q * (u.n * u.Q))
      rw [zero_add] at h6
      rw [show u.m * u.n * u.Q = 2 * q * u.n * u.Q + 2 * q * (u.n * u.Q) by rw [hm]; ring, h6,
        show 2 * q - 1 + 1 = 2 * q by omega, zero_mul, zero_mul,
        show 2 * q * (u.n * u.Q) = 2 * q * u.n * u.Q by ring]
    rw [hd₁] at z₁
    have hsum : ∑ x, ((E ω).dev (φ ω) 0 (u.m * u.n * u.Q) x +
        (E ω).dev (ψ ω) 0 (u.m * u.n * u.Q) x) * y x =
        ∑ x, (E ω).dev (φ ω) 0 (u.m * u.n * u.Q) x * y x +
        (∑ x, ((E ω).T (2 * q * u.n * u.Q) (2 * q * (u.n * u.Q)) *ᵥ
          (E ω).dev (ψ ω) (0 * u.n * u.Q) (2 * q * (u.n * u.Q))) x * y x +
        ∑ x, (E ω).dev (ψ ω) (2 * q * u.n * u.Q) ((2 * q - 1 + 1) * (u.n * u.Q)) x * y x) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hd₂, Pi.add_apply]; ring
    rw [hsum]
    refine (abs_add_le _ _).trans ((add_le_add z₁ ((abs_add_le _ _).trans (add_le_add z₃ z₂))).trans
      (le_of_eq ?_))
    ring
  · calc _ ≤ ∑ ω, μ ω * (3 * (A₁ ω + A₂ ω + A₃ ω)) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (h.fam.weight ω)
          have s₁ := Real.sq_sqrt (hA₁ ω).1
          have s₂ := Real.sq_sqrt (hA₂ ω).1
          have s₃ := Real.sq_sqrt (hA₃0 ω)
          nlinarith [sq_nonneg (Real.sqrt (A₁ ω) - Real.sqrt (A₂ ω)),
            sq_nonneg (Real.sqrt (A₁ ω) - Real.sqrt (A₃ ω)),
            sq_nonneg (Real.sqrt (A₂ ω) - Real.sqrt (A₃ ω))]
      _ = 3 * (∑ ω, μ ω * A₁ ω + ∑ ω, μ ω * A₂ ω + ∑ ω, μ ω * A₃ ω) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ 3 * (a₁ * goal d β + a₂ * goal d β + a₃ * goal d β) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) hE₃) (by norm_num)
          · refine hE₁.trans (mul_le_mul_of_nonneg_right ?_ hgoal)
            rw [ha₁]; gcongr
          · calc _ ≤ 6 * c * c₂ * (u.m * P) := hE₂
              _ ≤ 6 * c₀ * c₂ * (D₂ * D₁ * goal d β) := by gcongr
              _ = _ := by rw [ha₂]; ring
      _ = 3 * (a₁ + a₂ + a₃) * goal d β := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hgoal
          have : 0 ≤ c₂ * (D₂ * D₁) := by positivity
          have : 0 ≤ c₃ * D₁ := by positivity
          linarith
  · calc _ = ∑ ω, μ ω * e₁ ω + ∑ ω, μ ω * e₂ ω + ∑ ω, μ ω * (c₃ * β ^ (-(d : ℝ))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ c₁ * goal d β + c₂ * (D₂ * D₁ * goal d β) + c₃ * (D₁ * goal d β) := by
          refine add_le_add (add_le_add hr₁ (hr₂.trans ?_)) ((h.fam.const (by positivity)).trans ?_)
          · exact mul_le_mul_of_nonneg_left hmP (by linarith)
          · exact mul_le_mul_of_nonneg_left hbase (by linarith)
      _ = (c₁ + c₂ * (D₂ * D₁) + c₃ * D₁) * goal d β := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hgoal
          linarith

end HeisenbergDyson
