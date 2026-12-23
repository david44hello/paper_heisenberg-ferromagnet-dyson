-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.DirSmooth
public import HeisenbergDyson.DirPoint
public import HeisenbergDyson.DirSup
public import HeisenbergDyson.DirCapacity
public import HeisenbergDyson.TreeSum

@[expose] public section

/-!
# Two neighboring intervals

The forward deviation over one interval paired with the backward deviation over the next one, in the
mean over the good pictures. At least one of the two intervals is far from the end of the period at
which its own point source sits.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The Cauchy-Schwarz inequality in the mean. -/
theorem mean_cs {Ω V : Type} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (F F' : Ω → V → ℝ) {A A' : ℝ} (hA : ∑ ω, μ ω * sqn (F ω) ≤ A)
    (hA' : ∑ ω, μ ω * sqn (F' ω) ≤ A') :
    ∑ ω, μ ω * |∑ x, F ω x * F' ω x| ≤ Real.sqrt (A * A') := by
  have h0 : 0 ≤ A := le_trans (Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sqn_nonneg _)) hA
  calc _ ≤ ∑ ω, Real.sqrt (μ ω * sqn (F ω)) * Real.sqrt (μ ω * sqn (F' ω)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have h1 : |∑ x, F ω x * F' ω x| ≤ Real.sqrt (sqn (F ω) * sqn (F' ω)) :=
          Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
        rw [← Real.sqrt_mul (mul_nonneg (hμ ω) (sqn_nonneg _)),
          show μ ω * sqn (F ω) * (μ ω * sqn (F' ω)) = μ ω ^ 2 * (sqn (F ω) * sqn (F' ω)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hμ ω)]
        exact mul_le_mul_of_nonneg_left h1 (hμ ω)
    _ ≤ Real.sqrt (∑ ω, μ ω * sqn (F ω)) * Real.sqrt (∑ ω, μ ω * sqn (F' ω)) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun ω => mul_nonneg (hμ ω) (sqn_nonneg _))
          fun ω => mul_nonneg (hμ ω) (sqn_nonneg _)
    _ ≤ Real.sqrt A * Real.sqrt A' :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hA') (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := (Real.sqrt_mul h0 _).symm

/-- The deviation of the whole profile over the blocks `j, ..., j + τ - 1`. -/
def devT {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} (E : Env (Slots (B := B) Λ)) (u : Nums)
    (φ ψ : ℕ → Slots (B := B) Λ → ℝ) (j τ : ℕ) : Slots (B := B) Λ → ℝ :=
  E.dev φ (j * u.n * u.Q) (τ * (u.n * u.Q)) + E.dev ψ (j * u.n * u.Q) (τ * (u.n * u.Q))

/-- The interval of `τ` blocks after the block `j` lies far from the start, or it starts there and
can be halved. -/
def Placed (j τ : ℕ) : Prop := τ ≤ j ∨ j = 0 ∧ 2 ∣ τ

/-- **The square norm of the whole deviation** over one interval. -/
theorem dir_sqn (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ)
    (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ → c' ≤ β →
      ∀ j τ : ℕ, 1 ≤ τ → j + τ ≤ u.m → Placed j τ →
        ∑ ω, μ ω * sqn (devT (E ω) u (φ ω) (ψ ω) j τ) ≤
          c' * (τ * (small d β T + T ^ (2 * d + 7) * β ^ (-(d : ℝ) / 2) *
            ((max j τ : ℕ) * T) ^ (-((d : ℝ) + 2) / 2))) := by
  obtain ⟨c₁, h1, hS⟩ := dir_smooth C B c KC
  obtain ⟨c₂, h2, hL⟩ := dir_point_late C B c KC
  obtain ⟨c₃, h3, hE⟩ := dir_point_early C B c KC hKC
  have h2d : (1 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨2 * c₁ + 2 * c₂ + 2 * (c₃ * 2 ^ ((d : ℝ) / 2)), by nlinarith, ?_⟩
  intro Λ Ω _ E x₀ a b w u G μ lam Kc β T φ ψ h hlarge j τ hτ hjτ hpl
  have hT := h.T_pos; have hβ := h.β_pos; have hT1 := h.T_ge_one; have hd := h.d_ge
  have hs := h.small_nonneg
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hmax : (0 : ℝ) < (max j τ : ℕ) := by exact_mod_cast lt_of_lt_of_le hτ (le_max_right j τ)
  have hτ1 : ((τ - 1 : ℕ) : ℝ) + 1 = τ := by rw [Nat.cast_sub hτ]; push_cast; ring
  set Y := T ^ (2 * d + 7) * β ^ (-(d : ℝ) / 2) * ((max j τ : ℕ) * T) ^ (-((d : ℝ) + 2) / 2)
    with hY
  have hY0 : 0 ≤ Y := by positivity
  have e1 : ∑ ω, μ ω * sqn ((E ω).dev (φ ω) (j * u.n * u.Q) (τ * (u.n * u.Q))) ≤
      c₁ * (τ * small d β T) := by
    have := hS Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h j (τ - 1) (by omega)
    rwa [Nat.sub_add_cancel hτ, hτ1] at this
  have e2 : ∑ ω, μ ω * sqn ((E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q))) ≤
      (c₂ + c₃ * 2 ^ ((d : ℝ) / 2)) * (τ * Y) := by
    have hc₃0 : 0 ≤ c₃ * 2 ^ ((d : ℝ) / 2) := by positivity
    rcases hpl with hj | ⟨rfl, k, rfl⟩
    · have := hL Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h j (τ - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hτ, hτ1] at this
      refine this.trans ?_
      have h4 : T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (j * T) ^ (-((d : ℝ) + 2) / 2) ≤ Y := by
        rw [hY, max_eq_left hj]
        gcongr
        norm_num
      calc _ ≤ c₂ * (τ * Y) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hk : 1 ≤ k := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have := hE Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h (by nlinarith) k hk (by omega)
      rw [zero_mul, zero_mul]
      refine this.trans ?_
      have h4 : (k * T) ^ (-(d : ℝ) / 2) =
          2 ^ ((d : ℝ) / 2) * ((((2 * k : ℕ) : ℝ) * T) * (((2 * k : ℕ) : ℝ) * T) ^ (-((d : ℝ) + 2) / 2)) := by
        have hx : (0 : ℝ) < ((2 * k : ℕ) : ℝ) * T := by push_cast; positivity
        have h5 : k * T = 2⁻¹ * (((2 * k : ℕ) : ℝ) * T) := by push_cast; ring
        rw [h5, Real.mul_rpow (by norm_num) hx.le, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
        congr 1
        nth_rw 2 [← Real.rpow_one (((2 * k : ℕ) : ℝ) * T)]
        rw [← Real.rpow_add hx]; congr 1; ring
      calc _ = c₃ * 2 ^ ((d : ℝ) / 2) * (((2 * k : ℕ) : ℝ) * Y) := by
            rw [h4, hY, max_eq_right (Nat.zero_le _)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ ∑ ω, μ ω * (2 * sqn ((E ω).dev (φ ω) (j * u.n * u.Q) (τ * (u.n * u.Q))) +
        2 * sqn ((E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sqn_add_le _ _) (h.fam.weight ω)
    _ = 2 * ∑ ω, μ ω * sqn ((E ω).dev (φ ω) (j * u.n * u.Q) (τ * (u.n * u.Q))) +
        2 * ∑ ω, μ ω * sqn ((E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ 2 * (c₁ * (τ * small d β T)) + 2 * ((c₂ + c₃ * 2 ^ ((d : ℝ) / 2)) * (τ * Y)) := by
        linarith
    _ ≤ _ := by
        have p1 : 0 ≤ τ * small d β T := by positivity
        have p2 : 0 ≤ τ * Y := by positivity
        have p3 : 0 ≤ c₂ + c₃ * 2 ^ ((d : ℝ) / 2) := by positivity
        nlinarith [mul_nonneg p3 p1, mul_nonneg (by linarith : 0 ≤ c₁) p2]

/-- The point part of a late interval is not larger than the smooth part. -/
lemma Dir.late_size {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    {Ω : Type} [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ}
    {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ}
    {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ} {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
    (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ) {x : ℝ} (hx : β ≤ 8 * x) :
    T ^ (2 * d + 7) * β ^ (-(d : ℝ) / 2) * x ^ (-((d : ℝ) + 2) / 2) ≤
      8 ^ (((d : ℝ) + 2) / 2) * 2 ^ (2 * d + 6) * small d β T := by
  have hT := h.T_pos; have hβ := h.β_pos; have hd := h.d_ge
  have h1 : x ^ (-((d : ℝ) + 2) / 2) ≤ 8 ^ (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2) := by
    calc _ ≤ (8⁻¹ * β) ^ (-((d : ℝ) + 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) hβ.le, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 2; ring
  calc _ ≤ T ^ (2 * d + 7) * β ^ (-(d : ℝ) / 2) *
        (8 ^ (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)) := by gcongr
    _ = 8 ^ (((d : ℝ) + 2) / 2) * (T / β) * (T ^ (2 * d + 6) *
        (β ^ (1 : ℝ) * β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2))) := by
        rw [Real.rpow_one, pow_succ T (2 * d + 6)]; field_simp
    _ = 8 ^ (((d : ℝ) + 2) / 2) * (T / β) * (T ^ (2 * d + 6) * β ^ (-(d : ℝ))) := by
        rw [← Real.rpow_add hβ, ← Real.rpow_add hβ]; congr 3; ring
    _ ≤ 8 ^ (((d : ℝ) + 2) / 2) * (T / β) * (2 ^ (2 * d + 6) * goal d β) :=
        mul_le_mul_of_nonneg_left h.early_goal (by positivity)
    _ = _ := by unfold small goal; ring

/-- The block length is small against `√β`. -/
lemma Dir.T_sqrt {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    {Ω : Type} [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ}
    {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {u : Nums} {G : Ω → ℕ → Finset ℕ} {μ : Ω → ℝ}
    {lam : ℝ} {Kc : ℕ} {β T c KC : ℝ} {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
    (h : Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ) (hβ : 2 ^ 20 ≤ β) :
    16 * T ≤ Real.sqrt β ∧ 1024 * Real.sqrt β ≤ β := by
  have hβ0 := h.β_pos
  have h1 : (1024 : ℝ) ≤ Real.sqrt β := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h2 : (32 : ℝ) ≤ Real.sqrt (Real.sqrt β) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
  have hss : Real.sqrt (Real.sqrt β) * Real.sqrt (Real.sqrt β) = Real.sqrt β :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have h3 : T ≤ 2 * Real.sqrt (Real.sqrt β) := by
    refine h.scale.T_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ0.le]
    exact Real.rpow_le_rpow_of_exponent_le h.scale.β_ge (by linarith [h.delta_le])
  exact ⟨by nlinarith, by nlinarith⟩

lemma gate_nonneg {β T : ℝ} (hT : 0 ≤ T) (j τ : ℕ) : 0 ≤ gate β T j τ := by
  unfold gate; split_ifs <;> positivity

set_option maxHeartbeats 1000000 in
/-- **Two intervals, the second one late.** -/
theorem cross_half (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ)
    (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E E' : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b a' b' : ℕ → Slots (B := B) Λ)
      (w w' : ℕ → ℝ) (u : Nums) (G G' : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ φ' ψ' : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      Dir C E' x₀ a' b' w' u G' μ lam Kc β T c KC φ' ψ' → c' ≤ β →
      ∀ j τ j' : ℕ, 1 ≤ τ → j + 2 * τ + j' = u.m → (τ ≤ j ∨ j = 0) → (τ ≤ j' ∨ j' = 0) →
        (τ = 1 ∨ 2 ∣ τ) → u.m ≤ 8 * max j' τ →
        ∑ ω, μ ω * |∑ x, devT (E ω) u (φ ω) (ψ ω) j τ x * devT (E' ω) u (φ' ω) (ψ' ω) j' τ x| ≤
          c' * nodeSize d β T u.ρ τ j j' := by
  obtain ⟨c₁, h1, hS⟩ := dir_smooth C B c KC
  obtain ⟨c₂, h2, hF⟩ := dir_sqn C B c KC hKC
  obtain ⟨c₃, h3, hsup⟩ := dir_sup C B c KC
  obtain ⟨c₄, h4, hl1⟩ := dir_l1 C B c KC
  set D : ℝ := 8 ^ (((d : ℝ) + 2) / 2) * 2 ^ (2 * d + 6) with hD
  have hD0 : 0 < D := by positivity
  set c₅ := c₂ * (1 + D) with hc₅
  have hc₅1 : c₂ ≤ c₅ := by nlinarith
  refine ⟨2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄, by nlinarith, ?_⟩
  intro Λ Ω _ E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h' hlarge
    j τ j' hτ hsum hj hj' hτ2 hlate
  have hT := h.T_pos; have hβ := h.β_pos; have hT1 := h.T_ge_one; have hd := h.d_ge
  have hs := h.small_nonneg; have hw := h.fam.weight
  have hc₅0 : 0 ≤ c₅ := by linarith
  have h20 : (2 : ℝ) ^ 20 ≤ β := by nlinarith
  have hc₂β : c₂ ≤ β := by nlinarith
  obtain ⟨hTs, hsβ⟩ := h.T_sqrt h20
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hlen := h.length
  have hlateR : β ≤ 8 * (((max j' τ : ℕ) : ℝ) * T) := by
    rw [← hlen]
    have : (u.m : ℝ) ≤ 8 * ((max j' τ : ℕ) : ℝ) := by exact_mod_cast hlate
    nlinarith
  have hpl' : Placed j' τ := by
    rcases hj' with h5 | h5
    · exact Or.inl h5
    · rcases hτ2 with h6 | h6
      · exfalso
        rw [h5, h6] at hlateR
        norm_num at hlateR
        have := Real.sqrt_nonneg β
        linarith
      · exact Or.inr ⟨h5, h6⟩
  have hF' : ∑ ω, μ ω * sqn (devT (E' ω) u (φ' ω) (ψ' ω) j' τ) ≤ c₅ * (τ * small d β T) := by
    refine (hF Λ Ω E' x₀ a' b' w' u G' μ lam Kc β T φ' ψ' h' hc₂β j' τ hτ (by omega) hpl').trans ?_
    calc _ ≤ c₂ * (τ * (small d β T + D * small d β T)) := by
          have := h.late_size hlateR
          gcongr
      _ = _ := by rw [hc₅]; ring
  set s₁ := T ^ (d + 4) * β ^ (-((d : ℝ) + 2) / 2) with hs₁
  have hs₁0 : 0 ≤ s₁ := by positivity
  set s₂ := T * β ^ (-((d : ℝ) + 1) / 2) with hs₂
  have hs₂0 : 0 ≤ s₂ := by positivity
  have hg := gate_nonneg (β := β) hT.le j τ
  have hg' := gate_nonneg (β := β) hT.le j' τ
  have hρ := h.scale.ρ.1
  have he : ∀ i, 0 ≤ early d β T u.ρ i τ := fun i => by
    unfold early; split_ifs
    · exact Finset.sum_nonneg fun r _ => h.massSize_nonneg _
    · exact le_rfl
  have hnode : ∀ X₁ X₂ X₃ : ℝ, 0 ≤ X₁ → X₁ ≤ 2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄ → 0 ≤ X₂ →
      X₂ ≤ 2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄ → 0 ≤ X₃ →
      X₃ ≤ 2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄ →
      X₁ * (τ * small d β T) + X₂ * (τ * s₁ * gate β T j τ) + X₃ * (τ * s₂ * early d β T u.ρ j τ) ≤
        (2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄) * nodeSize d β T u.ρ τ j j' := by
    intro X₁ X₂ X₃ _ hX₁ _ hX₂ _ hX₃
    unfold nodeSize
    have he0 := he j; have he0' := he j'
    calc _ ≤ (2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄) * (τ * small d β T) +
          (2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄) * (τ * s₁ * (gate β T j τ + gate β T j' τ)) +
          (2 ^ 20 + c₂ + c₅ + c₁ * c₅ + c₃ * c₄) *
            (τ * s₂ * (early d β T u.ρ j τ + early d β T u.ρ j' τ)) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · gcongr
          · exact mul_le_mul hX₂ (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by positivity) (by positivity)
          · exact mul_le_mul hX₃ (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by positivity) (by positivity)
      _ = _ := by ring
  have hc₁c₅ : 0 ≤ c₁ * c₅ := by positivity
  have hc₃c₄ : 0 ≤ c₃ * c₄ := by positivity
  by_cases hx : Real.sqrt β ≤ (max j τ : ℕ) * T
  · -- both intervals are away from the ends
    have hpl : Placed j τ := by
      rcases hj with h5 | h5
      · exact Or.inl h5
      · rcases hτ2 with h6 | h6
        · exfalso
          rw [h5, h6] at hx
          norm_num at hx
          linarith
        · exact Or.inr ⟨h5, h6⟩
    set x := ((max j τ : ℕ) : ℝ) * T with hxdef
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    set Y := T ^ (2 * d + 7) * β ^ (-(d : ℝ) / 2) * x ^ (-((d : ℝ) + 2) / 2) with hY
    have hY0 : 0 ≤ Y := by positivity
    have hsY : small d β T * Y ≤ (s₁ * x ^ (-(5 / 4 : ℝ))) ^ 2 := by
      have hε := h.delta_nonneg
      have e1 : small d β T ≤ T * β ^ (-(d : ℝ) / 2 - 2) := by
        unfold small
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hβ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.scale.β_ge
          (by linarith)) hT.le
      have e2 : x ^ (-((d : ℝ) + 2) / 2) ≤ x ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      calc _ ≤ T * β ^ (-(d : ℝ) / 2 - 2) *
            (T ^ (2 * d + 7) * β ^ (-(d : ℝ) / 2) * x ^ (-(5 / 2 : ℝ))) := by
            rw [hY]; gcongr
        _ = _ := by
            have e3 : β ^ (-(d : ℝ) / 2 - 2) * β ^ (-(d : ℝ) / 2) =
                (β ^ (-((d : ℝ) + 2) / 2)) ^ 2 := by
              rw [← Real.rpow_add hβ, ← Real.rpow_mul_natCast hβ.le]; congr 1; push_cast; ring
            have e4 : x ^ (-(5 / 2 : ℝ)) = (x ^ (-(5 / 4 : ℝ))) ^ 2 := by
              rw [← Real.rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
            rw [e4, mul_pow, hs₁, mul_pow, ← e3]; ring
    have hFj := hF Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h hc₂β j τ hτ (by omega) hpl
    refine (mean_cs hw _ _ hFj hF').trans ?_
    have hgate : gate β T j τ = x ^ (-(5 / 4 : ℝ)) := by unfold gate; rw [if_pos hx]
    have hroot : Real.sqrt (c₂ * (τ * (small d β T + Y)) * (c₅ * (τ * small d β T))) ≤
        c₅ * (τ * small d β T) + c₅ * (τ * s₁ * gate β T j τ) := by
      rw [hgate]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have p1 : 0 ≤ small d β T * (s₁ * x ^ (-(5 / 4 : ℝ))) := by positivity
      calc _ = c₂ * c₅ * τ ^ 2 * (small d β T ^ 2 + small d β T * Y) := by ring
        _ ≤ c₅ * c₅ * τ ^ 2 * (small d β T ^ 2 + (s₁ * x ^ (-(5 / 4 : ℝ))) ^ 2) := by gcongr
        _ ≤ c₅ * c₅ * τ ^ 2 * (small d β T + s₁ * x ^ (-(5 / 4 : ℝ))) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
        _ = _ := by ring
    refine hroot.trans (le_trans (le_of_eq ?_) (hnode c₅ c₅ 0 hc₅0 (by linarith) hc₅0 (by linarith)
      le_rfl (by linarith)))
    ring
  · -- the first interval lies at its end of the period
    push Not at hx
    have hmaxj : (j : ℝ) ≤ (max j τ : ℕ) := by exact_mod_cast le_max_left j τ
    have hmaxτ : (τ : ℝ) ≤ (max j τ : ℕ) := by exact_mod_cast le_max_right j τ
    have hj'8 : u.m ≤ 8 * j' := by
      by_contra h5
      push Not at h5
      have h6 : (8 : ℝ) * j' ≤ u.m := by exact_mod_cast h5.le
      have h7 : (j : ℝ) + 2 * τ + j' = u.m := by exact_mod_cast hsum
      have h8 : (u.m : ℝ) * T ≤ 4 * ((max j τ : ℕ) * T) := by nlinarith
      rw [hlen] at h8
      have := Real.sqrt_nonneg β
      linarith
    have hφ : ∑ ω, μ ω * sqn ((E ω).dev (φ ω) (j * u.n * u.Q) (τ * (u.n * u.Q))) ≤
        c₁ * (τ * small d β T) := by
      have := hS Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h j (τ - 1) (by omega)
      rwa [Nat.sub_add_cancel hτ, show ((τ - 1 : ℕ) : ℝ) + 1 = τ by
        rw [Nat.cast_sub hτ]; push_cast; ring] at this
    have k1 := mean_cs hw (fun ω => (E ω).dev (φ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)))
      (fun ω => devT (E' ω) u (φ' ω) (ψ' ω) j' τ) hφ hF'
    have k2 : ∑ ω, μ ω * |∑ x, (E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)) x *
        devT (E' ω) u (φ' ω) (ψ' ω) j' τ x| ≤
          c₃ * c₄ * (τ * s₂ * early d β T u.ρ j τ) := by
      have k3 := hl1 Λ Ω E x₀ a b w u G μ lam Kc β T φ ψ h j τ (by omega)
      have hsup' : ∀ ω, μ ω ≠ 0 → ∀ x, |devT (E' ω) u (φ' ω) (ψ' ω) j' τ x| ≤ c₃ * (τ * s₂) := by
        intro ω hω x
        refine (abs_add_le _ _).trans ((hsup Λ Ω E' x₀ a' b' w' u G' μ lam Kc β T φ' ψ' h' ω hω
          j' τ hj'8 (by omega) x).trans (le_of_eq ?_))
        rw [hs₂]; ring
      calc _ ≤ ∑ ω, μ ω * (c₃ * (τ * s₂) *
            ∑ x, |(E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)) x|) := by
            refine h.fam.mono fun ω hω => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hsup' ω hω x) (abs_nonneg _)
        _ = c₃ * (τ * s₂) * ∑ ω, μ ω *
            ∑ x, |(E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)) x| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ c₃ * (τ * s₂) * (c₄ * ∑ i ∈ Finset.range τ, massSize d β T u.ρ (j + i)) :=
            mul_le_mul_of_nonneg_left k3 (by positivity)
        _ = _ := by unfold early; rw [if_pos hx]; ring
    have hroot : Real.sqrt (c₁ * (τ * small d β T) * (c₅ * (τ * small d β T))) ≤
        c₁ * c₅ * (τ * small d β T) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have p1 : 1 ≤ c₁ * c₅ := by nlinarith
      calc _ = c₁ * c₅ * (τ * small d β T) ^ 2 := by ring
        _ ≤ c₁ * c₅ * (c₁ * c₅) * (τ * small d β T) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc₁c₅ p1) (sq_nonneg _)
        _ = _ := by ring
    calc _ ≤ ∑ ω, (μ ω * |∑ x, (E ω).dev (φ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)) x *
            devT (E' ω) u (φ' ω) (ψ' ω) j' τ x| +
          μ ω * |∑ x, (E ω).dev (ψ ω) (j * u.n * u.Q) (τ * (u.n * u.Q)) x *
            devT (E' ω) u (φ' ω) (ψ' ω) j' τ x|) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (abs_add_le _ _)) (hw ω)
          rw [← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← add_mul]; rfl
      _ ≤ c₁ * c₅ * (τ * small d β T) + c₃ * c₄ * (τ * s₂ * early d β T u.ρ j τ) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (k1.trans hroot) k2
      _ ≤ _ := by
          refine le_trans (le_of_eq ?_) (hnode (c₁ * c₅) 0 (c₃ * c₄) hc₁c₅ (by linarith) le_rfl
            (by linarith) hc₃c₄ (by linarith))
          ring

/-- **Two neighboring intervals.** -/
theorem cross_mean (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ)
    (hKC : 0 < KC) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E E' : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b a' b' : ℕ → Slots (B := B) Λ)
      (w w' : ℕ → ℝ) (u : Nums) (G G' : Ω → ℕ → Finset ℕ) (μ : Ω → ℝ) (lam : ℝ) (Kc : ℕ) (β T : ℝ)
      (φ ψ φ' ψ' : Ω → ℕ → Slots (B := B) Λ → ℝ), Dir C E x₀ a b w u G μ lam Kc β T c KC φ ψ →
      Dir C E' x₀ a' b' w' u G' μ lam Kc β T c KC φ' ψ' → c' ≤ β →
      ∀ j τ j' : ℕ, 1 ≤ τ → j + 2 * τ + j' = u.m → (τ ≤ j ∨ j = 0) → (τ ≤ j' ∨ j' = 0) →
        (τ = 1 ∨ 2 ∣ τ) →
        ∑ ω, μ ω * |∑ x, devT (E ω) u (φ ω) (ψ ω) j τ x * devT (E' ω) u (φ' ω) (ψ' ω) j' τ x| ≤
          c' * nodeSize d β T u.ρ τ j j' := by
  obtain ⟨c', h1, hh⟩ := cross_half C B c KC hKC
  refine ⟨c', h1, ?_⟩
  intro Λ Ω _ E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h' hlarge
    j τ j' hτ hsum hj hj' hτ2
  by_cases hlate : u.m ≤ 8 * max j' τ
  · exact hh Λ Ω E E' x₀ a b a' b' w w' u G G' μ lam Kc β T φ ψ φ' ψ' h h' hlarge j τ j' hτ hsum
      hj hj' hτ2 hlate
  · have h2 := hh Λ Ω E' E x₀ a' b' a b w' w u G' G μ lam Kc β T φ' ψ' φ ψ h' h hlarge j' τ j hτ
      (by omega) hj' hj hτ2 (by omega)
    have h3 : nodeSize d β T u.ρ τ j' j = nodeSize d β T u.ρ τ j j' := by unfold nodeSize; ring
    rw [h3] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h2
    congr 2
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _

end HeisenbergDyson
