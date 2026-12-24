-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FamilyExists
public import HeisenbergDyson.ScalarMean
public import HeisenbergDyson.OneSlot
public import HeisenbergDyson.FieldTheorem

@[expose] public section

/-!
# The return probability on fine meshes

The capacity comparison in every good picture, the means over the pictures and over the additional
pins, and the field identity give the probability that a deep slot is `false`.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter OAI.Heisenberg OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

lemma goal_le_goal₂ {β : ℝ} (hβ : 1 ≤ β) : goal d β ≤ goal₂ d β := by
  have hε : 0 ≤ deltaExp d := by unfold deltaExp; positivity
  exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)

/-- **The good pictures of one slot.** -/
theorem good_slot (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (c KC : ℝ)
    (hc : 1 ≤ c) (hKC : 0 < KC) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Ω : Type) [Fintype Ω]
      (E : Ω → Env (Slots (B := B) Λ)) (i₀ : Slots (B := B) Λ) (a b : ℕ → Slots (B := B) Λ)
      (w : ℕ → ℝ) (μ : Ω → ℝ) (β T z : ℝ) (m n Q : ℕ), K ≤ β → 0 ≤ z → z < 1 → 0 < Q →
      SlotFamily C E i₀ a b w μ β T z c KC m n Q →
      (∀ ω, i₀ ∈ (E ω).H 0 ∩ (E ω).I) →
        ∑ ω, μ ω * |Field.returnValue ((E ω).T 0 (m * n * Q)) z i₀ - (1 - normC C β z)| ≤
          z * (K * goal₂ d β) := by
  obtain ⟨c₁, h1, hscal⟩ := scalar_mean C B c KC hKC
  obtain ⟨c₂, h2, hcap⟩ := dir_capacity C B c KC hKC
  refine ⟨c₁ + 48 * c₂ + 4 * c, by linarith, ?_⟩
  intro Λ Ω _ E i₀ a b w μ β T z m n Q hlarge hz hz1 hQ
  rintro ⟨u, G, G', lam, Kc, φ, ψ, φ', ψ', h, rfl, rfl, rfl, hD, hD', hh, hhi, hends⟩ hi₀
  have hβ := hD.β_pos; have hβ1 := hD.scale.β_ge; have hw := hD.fam.weight; have hT := hD.T_pos
  have hgoal : 0 ≤ goal₂ d β := by unfold goal₂; positivity
  have hgg := goal_le_goal₂ (d := d) hβ1
  have hrevP : 2 * (u.m * u.n) * u.Q = 2 * (u.m * u.n * u.Q) := by ring
  obtain ⟨X, err, hX, hb, hEX, hEerr⟩ := hcap Λ Ω E (st i₀) a b w u G μ lam Kc β T φ ψ hD
    (by linarith)
  obtain ⟨X', err', hX', hb', hEX', hEerr'⟩ := hcap Λ Ω _ (st i₀) _ _ _ u G' μ lam Kc β T φ' ψ' hD'
    (by linarith)
  have hS := hscal Λ Ω E _ (st i₀) a b _ _ w _ u G G' μ lam Kc β T φ ψ φ' ψ' hD hD' (by linarith)
    fun ω => by rw [hrevP]
  set P := u.m * u.n * u.Q with hP
  have hm0 : 0 < u.m := by obtain ⟨k, -, hk⟩ := hD.pow; rw [hk]; positivity
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.mul_pos hm0 hD.fam.n_pos) hQ
  -- the error of the mesh
  set τ : ℝ := 2 * c * goal₂ d β with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have htin : ∀ ω, μ ω ≠ 0 → ∀ y : Slots (B := B) Λ → ℝ, (∀ x, |y x| ≤ 1) → u.tin (sqn y) ≤ τ := by
    intro ω hω y hy
    have hs := hD.fam.side ω hω
    have hsq : sqn y ≤ Fintype.card (Slots (B := B) Λ) := by
      unfold sqn
      calc _ ≤ ∑ _x : Slots (B := B) Λ, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            have := hy x
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
        _ = _ := by simp
    have hm1 : ((u.m + 1 : ℕ) : ℝ) ≤ 2 * u.m := by
      have : u.m + 1 ≤ 2 * u.m := by omega
      exact_mod_cast this
    have hε0 := hs.ε_nonneg
    have hcard : (0 : ℝ) ≤ Fintype.card (Slots (B := B) Λ) := Nat.cast_nonneg _
    have hfine : u.ε * sqn y ≤ β ^ (-(2 * (d : ℝ) + 2)) :=
      (mul_le_mul_of_nonneg_left (hsq.trans (by linarith)) hε0).trans hD.fine
    have hδn : 0 ≤ u.δ * u.n := mul_nonneg hs.δ_pos.le (Nat.cast_nonneg _)
    calc u.tin (sqn y) = u.ε * sqn y * (u.δ * u.n) * ((u.m + 1 : ℕ) : ℝ) := by unfold Nums.tin; ring
      _ ≤ β ^ (-(2 * (d : ℝ) + 2)) * (c * T) * (2 * u.m) := by
          have := sqn_nonneg y
          have := hD.round_le
          gcongr
      _ = 2 * c * (β ^ (-(2 * (d : ℝ) + 2)) * (u.m * T)) := by ring
      _ = 2 * c * β ^ (-(2 * (d : ℝ) + 2) + 1) := by rw [hD.length, Real.rpow_add hβ, Real.rpow_one]
      _ ≤ _ := by
          rw [hτ]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 ?_) (by linarith)
          linarith [hD.d_ge, hD.delta_le]
  have hpt : ∀ ω, μ ω ≠ 0 →
      |Field.returnValue ((E ω).T 0 P) z i₀ - (1 - normC C β z)| ≤
        z * (|∑ x, ((E ω).dev (φ ω) 0 P x + (E ω).dev (ψ ω) 0 P x) * (φ' ω 0 x + ψ' ω 0 x)| +
          20 * (X ω ^ 2 + X' ω ^ 2) + 2 * τ + 4 * (err ω + err' ω)) := by
    intro ω hω
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hends ω hω
    have hper := hD.periodic ω
    have hH0 : ((E ω).rev (2 * (u.m * u.n) * u.Q)).H 0 = (E ω).H 0 := by
      change (E ω).H (2 * (u.m * u.n) * u.Q - 0) = _
      rw [Nat.sub_zero, hrevP, two_mul, hper.H _ le_rfl]
      have := hper.H 0 (Nat.zero_le _)
      rwa [add_zero] at this
    have hXω := hX ω; have hXω' := hX' ω
    have key := one_picture (E ω) hP1 hper hz hz1 (hi₀ ω) h hh hhi (normC C β z)
      (fun l x => φ ω l x + ψ ω l x) (fun l x => φ' ω l x + ψ' ω l x) hs1 hs2
      (fun x => by convert hs3 x) (fun x => by convert hs4 x)
      (X := X ω + X' ω) (err := err ω + err' ω) (τ := τ) (by linarith [hXω.1, hXω'.1])
      (by linarith [hXω.2, hXω'.2]) hτ0
      (fun y hy hy0 => by
        simp only [Env.dev_sum, Pi.add_apply]
        refine (hb ω hω y hy hy0).trans (add_le_add (mul_le_mul (by linarith [hXω'.1])
          (Real.sqrt_le_sqrt (by linarith [htin ω hω y hy])) (Real.sqrt_nonneg _)
          (by linarith [hXω.1, hXω'.1])) (by linarith [hXω'.2])))
      (fun y hy hy0 => by
        simp only [Env.dev_sum, Pi.add_apply]
        have h5 := hb' ω hω y hy (by
          change ∀ x, x ∉ ((E ω).rev (2 * (u.m * u.n) * u.Q)).H 0 ∩ (E ω).I → y x = 0
          rw [hH0]; exact hy0)
        rw [hrevP, (E ω).rev_period_loss hper] at h5
        refine h5.trans (add_le_add (mul_le_mul (by linarith [hXω.1])
          (Real.sqrt_le_sqrt (by linarith [htin ω hω y hy])) (Real.sqrt_nonneg _)
          (by linarith [hXω.1, hXω'.1])) (by linarith [hXω.2])))
    refine key.trans (mul_le_mul_of_nonneg_left ?_ hz)
    simp only [Env.dev_sum, Pi.add_apply, hs2]
    nlinarith [sq_nonneg (X ω - X' ω)]
  calc _ ≤ ∑ ω, μ ω * (z * (|∑ x, ((E ω).dev (φ ω) 0 P x + (E ω).dev (ψ ω) 0 P x) *
          (φ' ω 0 x + ψ' ω 0 x)| + 20 * (X ω ^ 2 + X' ω ^ 2) + 2 * τ + 4 * (err ω + err' ω))) :=
        hD.fam.mono hpt
    _ = z * (∑ ω, μ ω * |∑ x, ((E ω).dev (φ ω) 0 P x + (E ω).dev (ψ ω) 0 P x) *
          (φ' ω 0 x + ψ' ω 0 x)| + 20 * (∑ ω, μ ω * X ω ^ 2 + ∑ ω, μ ω * X' ω ^ 2) +
          ∑ ω, μ ω * (2 * τ) + 4 * (∑ ω, μ ω * err ω + ∑ ω, μ ω * err' ω)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ z * (c₁ * goal₂ d β + 20 * (c₂ * goal₂ d β + c₂ * goal₂ d β) + 2 * τ +
          4 * (c₂ * goal₂ d β + c₂ * goal₂ d β)) := by
        have hc₂ : 0 ≤ c₂ := by linarith
        have g1 := hEX.trans (mul_le_mul_of_nonneg_left hgg hc₂)
        have g2 := hEX'.trans (mul_le_mul_of_nonneg_left hgg hc₂)
        have g3 := hEerr.trans (mul_le_mul_of_nonneg_left hgg hc₂)
        have g4 := hEerr'.trans (mul_le_mul_of_nonneg_left hgg hc₂)
        have g5 := hD.fam.const (c := 2 * τ) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ hz
        linarith
    _ = _ := by rw [hτ]; ring

/-- The part of the good pictures and the part of the others. -/
lemma split_good {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (good : Ω → Prop) (q : Ω → ℝ) {s z A A' : ℝ} (hz : 0 ≤ z) (hq : ∀ ω, |q ω - s| ≤ z)
    (hA : ∑ ω, (if good ω then p ω else 0) * |q ω - s| ≤ A)
    (hA' : ∑ ω, p ω * (if good ω then 0 else 1) ≤ A') : |∑ ω, p ω * q ω - s| ≤ A + z * A' := by
  have h1 : ∑ ω, p ω * q ω - s = ∑ ω, p ω * (q ω - s) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ ω, ((if good ω then p ω else 0) * |q ω - s| +
        z * (p ω * (if good ω then 0 else 1))) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hp ω)]
        split_ifs
        · simp
        · have := mul_le_mul_of_nonneg_left (hq ω) (hp ω)
          linarith
    _ = ∑ ω, (if good ω then p ω else 0) * |q ω - s| +
        z * ∑ ω, p ω * (if good ω then 0 else 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add hA (mul_le_mul_of_nonneg_left hA' hz)

/-- A weighted mean of numbers close to `s` is close to `s`. -/
lemma weighted_close {ι : Type} [Fintype ι] (W q : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (hpos : 0 < ∑ i, W i)
    {s A : ℝ} (hq : ∀ i, |q i - s| ≤ A) : |(∑ i, W i * q i) / ∑ i, W i - s| ≤ A := by
  have h1 : (∑ i, W i * q i) / ∑ i, W i - s = (∑ i, W i * (q i - s)) / ∑ i, W i := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, mul_div_cancel_left₀ _ hpos.ne']
  rw [h1, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hW i), mul_comm A]
  exact mul_le_mul_of_nonneg_left (hq i) (hW i)

/-- From the return probability to the probability of the color `false`. -/
lemma ratio_close {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    |r / (1 + r) - v| ≤ |r - (1 - 1 / (1 + v))| + 2 * v ^ 2 := by
  set s := 1 - 1 / (1 + v) with hs
  have hs1 : s = v / (1 + v) := by rw [hs]; field_simp; ring
  have hs0 : 0 ≤ s := by rw [hs1]; positivity
  have h1 : |r / (1 + r) - s / (1 + s)| ≤ |r - s| := by
    have h2 : r / (1 + r) - s / (1 + s) = (r - s) / ((1 + r) * (1 + s)) := by field_simp; ring
    rw [h2, abs_div, abs_of_pos (show 0 < (1 + r) * (1 + s) by positivity)]
    exact div_le_self (abs_nonneg _) (by nlinarith [mul_nonneg hr hs0])
  have h3 : |s / (1 + s) - v| ≤ 2 * v ^ 2 := by
    have h4 : s / (1 + s) - v = -(2 * v ^ 2 / (1 + 2 * v)) := by
      rw [hs1]; field_simp; ring
    rw [h4, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  calc _ = |(r / (1 + r) - s / (1 + s)) + (s / (1 + s) - v)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h3)

section Mesh
variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {m₀ : ℕ}

/-- The pinned slot is a hole at the time `0`. -/
lemma pinned_hole (P : Pattern C B Λ m₀) (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (D : Finset (Fin d → ℤ)) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ))
    (base : Fin (P.last R + 1) → Bool) : i ∈ (P.env R δ hδ D i F base).H 0 := by
  intro hmiss
  exact hmiss (tick 0 0, i) (Or.inr ⟨rfl, Or.inl rfl⟩) rfl

end Mesh

/-- `v_z(i)` is at most a constant times `z β ^ (- d / 2)`. -/
lemma later_origin_le (C : FiniteRangeCoupling d) : ∃ K : ℝ, 0 < K ∧ ∀ β z : ℝ, 1 ≤ β → 0 ≤ z →
    z ≤ 1 → Heat.later C β z 0 0 ≤ K * z * β ^ (-(d : ℝ) / 2) := by
  obtain ⟨K, hK, h⟩ := Heat.later_le C
  refine ⟨K, hK, fun β z hβ hz hz1 => ?_⟩
  have hβ0 : 0 < β := by linarith
  refine (h β z 0 0 hβ hz hz1 le_rfl hβ0.le).trans (le_of_eq ?_)
  unfold Sums.smoothG
  rw [norm_zero, add_zero, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ0.le, ← Real.rpow_neg_one,
    ← Real.rpow_add hβ0]
  congr 2; ring

/-- **Theorem 6.4 on fine meshes.** -/
theorem meshReturn (C : FiniteRangeCoupling d) : MeshReturn C := by
  intro m₀
  have hℓ : 0 < C.S_twice := C.hS_pos
  haveI : Nonempty (Fin C.S_twice) := ⟨⟨0, hℓ⟩⟩
  obtain ⟨c, KC, β₀, hc, hKC, hβ₀, hfam⟩ := family_exists C (Fin C.S_twice) (Fintype.card_fin _) m₀
  obtain ⟨K, hK, hgood⟩ := good_slot C (Fin C.S_twice) c KC hc hKC
  obtain ⟨Kl, hKl, hlater⟩ := later_origin_le C
  refine ⟨max β₀ (max K (Kl + 1)), K + c + 2 * Kl ^ 2, hβ₀.trans (le_max_left _ _),
    by positivity, fun β hβ => ?_⟩
  have hβ1 : β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβK : K ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβl : Kl + 1 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβ1' : 1 ≤ β := hβ₀.trans hβ1
  have hβ0 : 0 < β := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast C.hd
  obtain ⟨m, T, depth, hm, hT, hmT, hF⟩ := hfam β hβ1
  refine ⟨max depth 0, m, hm, ?_⟩
  intro z hz hz1 Λ D P hD hframe i hdeep
  have hiD : st i ∈ D := hdeep _ (by rw [sub_self, norm_zero]; exact le_max_right _ _)
  have hn2 : ∀ᶠ n : ℕ in atTop, C.wSite * T / n ≤ 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (C.wSite * T)).eventually (ge_mem_nhds two_pos)
  have hw : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
  filter_upwards [hF z hz.le hz1.le Λ D P hD hframe i
    fun v hv => hdeep v (hv.trans (le_max_left _ _)), hn2] with n hn hn2
  obtain ⟨hn0, hfamn⟩ := hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrate : C.wSite * β / ((m * n : ℕ) : ℝ) = C.wSite * T / n := by
    rw [← hmT]; push_cast; field_simp
  rw [hrate]
  have hδ : 0 ≤ C.wSite * T / n ∧ C.wSite * T / n ≤ 2 := ⟨by positivity, hn2⟩
  have hR : 0 < m * n := Nat.mul_pos hm hn0
  have hPQ : 1 ≤ m * n * P.Q := Nat.mul_pos hR P.round.pos
  set v := Heat.later C β z 0 0 / C.S_twice with hv
  have hℓ1 : (1 : ℝ) ≤ C.S_twice := by exact_mod_cast hℓ
  have hlat0 : 0 ≤ Heat.later C β z 0 0 := Heat.later_nonneg C hβ1' hz.le le_rfl 0
  have hv0 : 0 ≤ v := by positivity
  have hvle : v ≤ Kl * z * β ^ (-(d : ℝ) / 2) :=
    (div_le_self hlat0 hℓ1).trans (hlater β z hβ1' hz.le hz1.le)
  have hc1 : normC C β z = 1 / (1 + v) := rfl
  have hs0 : 0 ≤ 1 - normC C β z := by
    rw [hc1, sub_nonneg]; exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hsz : 1 - normC C β z ≤ z := by
    have h1 : 1 - 1 / (1 + v) ≤ v := by
      rw [show 1 - 1 / (1 + v) = v / (1 + v) by field_simp; ring]
      exact div_le_self hv0 (by linarith)
    have h2 : Kl * β ^ (-(d : ℝ) / 2) ≤ 1 := by
      calc _ ≤ β * β ^ (-1 : ℝ) := mul_le_mul (by linarith)
            (Real.rpow_le_rpow_of_exponent_le hβ1' (by linarith)) (by positivity) hβ0.le
        _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hβ0.ne']
    rw [hc1]
    calc _ ≤ v := h1
      _ ≤ z * (Kl * β ^ (-(d : ℝ) / 2)) := hvle.trans (le_of_eq (by ring))
      _ ≤ z * 1 := mul_le_mul_of_nonneg_left h2 hz.le
      _ = z := mul_one z
  have hgoal : 0 ≤ goal₂ d β := by unfold goal₂; positivity
  -- one choice of the additional pins
  have hslot : ∀ F : Finset (Slots (B := Fin C.S_twice) Λ),
      |∑ base, P.prob (m * n) (C.wSite * T / n) D i F base * Field.returnValue
        (Field.periodMatrix (P.ma (m * n)) (P.mb (m * n)) (P.rate (m * n) (C.wSite * T / n))
          (Pattern.inside (Fin C.S_twice) Λ D) 0 i F base) z i - (1 - normC C β z)| ≤
        z * (K * goal₂ d β) + z * (c * goal₂ d β) := by
    intro F
    obtain ⟨good, hfamily, hbad⟩ := hfamn hδ F
    have hhole : ∀ base, i ∈ (P.env (m * n) (C.wSite * T / n) hδ D i F base).H 0 ∩
        (P.env (m * n) (C.wSite * T / n) hδ D i F base).I := fun base =>
      ⟨pinned_hole P _ _ hδ D i F base, hiD⟩
    have h1 := hgood Λ _ (fun base => P.env (m * n) (C.wSite * T / n) hδ D i F base) i P.a P.b P.w _
      β T z m n P.Q hβK hz.le hz1 P.round.pos hfamily hhole
    refine split_good _ (P.prob_nonneg hδ D i F) (P.prob_sum hδ D i F) good _ hz.le
      (fun base => ?_) ?_ hbad
    · set E := P.env (m * n) (C.wSite * T / n) hδ D i F base with hE
      rw [← P.env_T hδ D i F base hR, ← hE]
      have hsub := E.T_sub 0 (m * n * P.Q)
      obtain ⟨q0, q1, -⟩ := Field.returnValue_hitting (E.T 0 (m * n * P.Q))
        ⟨hsub.nonneg, hsub.row, hsub.col⟩ E.I (fun x y hxy => hxy.elim
          (fun hx => E.T_row_zero hPQ (fun hx' => hx hx'.2) y)
          fun hy => E.T_col_zero hPQ (fun hy' => hy hy'.2) x) hz.le hz1 (hhole base).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun base _ => ?_)) h1
      rw [P.env_T hδ D i F base hR]
  -- the mean over the additional pins
  have hid := Field.field_identity (P.ma (m * n)) (P.mb (m * n)) (fun _ => P.round.ne _)
    (P.rate (m * n) (C.wSite * T / n)) (P.rate_unit (m * n) hδ)
    (Pattern.inside (Fin C.S_twice) Λ D) 0 hz hz1 (i := i) hiD
  obtain ⟨hr0, hdown⟩ := hid
  set r := (∑ F : Finset (Slots (B := Fin C.S_twice) Λ), Field.pinWeight (P.ma (m * n))
      (P.mb (m * n)) (P.rate (m * n) (C.wSite * T / n)) (Pattern.inside (Fin C.S_twice) Λ D) 0 z i F *
        ∑ base, Exposure.layerMass (finRotate (P.last (m * n) + 1)) (P.ma (m * n)) (P.mb (m * n))
          (Field.pins (Pattern.inside (Fin C.S_twice) Λ D) 0 i F) (P.rate (m * n) (C.wSite * T / n))
            base * Field.returnValue (Field.periodMatrix (P.ma (m * n)) (P.mb (m * n))
              (P.rate (m * n) (C.wSite * T / n)) (Pattern.inside (Fin C.S_twice) Λ D) 0 i F base) z i) /
      ∑ F : Finset (Slots (B := Fin C.S_twice) Λ), Field.pinWeight (P.ma (m * n)) (P.mb (m * n))
        (P.rate (m * n) (C.wSite * T / n)) (Pattern.inside (Fin C.S_twice) Λ D) 0 z i F with hr
  have hpart : ∀ F : Finset (Slots (B := Fin C.S_twice) Λ), 0 < Exposure.layerPartition
      (finRotate (P.last (m * n) + 1)) (P.ma (m * n)) (P.mb (m * n))
        (Field.pins (Pattern.inside (Fin C.S_twice) Λ D) 0 i F) (P.rate (m * n) (C.wSite * T / n)) :=
    fun F => lt_of_lt_of_le one_pos (Exposure.layerPartition_one_le _ _ _ _ _ (P.rate_unit (m * n) hδ))
  have hW0 : ∀ F : Finset (Slots (B := Fin C.S_twice) Λ), 0 ≤ Field.pinWeight (P.ma (m * n))
      (P.mb (m * n)) (P.rate (m * n) (C.wSite * T / n)) (Pattern.inside (Fin C.S_twice) Λ D) 0 z i F := by
    intro F
    unfold Field.pinWeight
    refine mul_nonneg ?_ (hpart F).le
    split_ifs
    · exact le_rfl
    · have : 0 ≤ 1 - z := by linarith
      positivity
  have hWpos : 0 < ∑ F : Finset (Slots (B := Fin C.S_twice) Λ), Field.pinWeight (P.ma (m * n))
      (P.mb (m * n)) (P.rate (m * n) (C.wSite * T / n)) (Pattern.inside (Fin C.S_twice) Λ D) 0 z i F := by
    refine Finset.sum_pos' (fun F _ => hW0 F) ⟨∅, Finset.mem_univ _, ?_⟩
    unfold Field.pinWeight
    refine mul_pos ?_ (hpart ∅)
    rw [if_neg (Finset.notMem_empty _)]
    have : 0 < 1 - z := by linarith
    positivity
  have hrs : |r - (1 - normC C β z)| ≤ z * (K * goal₂ d β) + z * (c * goal₂ d β) :=
    weighted_close _ _ hW0 hWpos hslot
  have hσ : goal₂ d β = β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) := by
    unfold goal₂ sigmaExp deltaExp
    congr 2
    rw [div_div]; congr 1; ring
  rw [← hσ, hdown]
  have hv2 : v ^ 2 ≤ Kl ^ 2 * z * goal₂ d β := by
    have h1 : β ^ (-(d : ℝ)) ≤ goal₂ d β := by
      unfold goal₂
      refine Real.rpow_le_rpow_of_exponent_le hβ1' ?_
      have : deltaExp d ≤ 1 / 300 := by
        unfold deltaExp
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h2 : (β ^ (-(d : ℝ) / 2)) ^ 2 = β ^ (-(d : ℝ)) := by
      rw [← Real.rpow_mul_natCast hβ0.le]; congr 1; push_cast; ring
    calc v ^ 2 ≤ (Kl * z * β ^ (-(d : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hv0 hvle 2
      _ = Kl ^ 2 * (z * z) * β ^ (-(d : ℝ)) := by rw [mul_pow, h2]; ring
      _ ≤ Kl ^ 2 * (z * 1) * goal₂ d β := by gcongr
      _ = _ := by ring
  rw [hc1] at hrs
  calc _ ≤ |r - (1 - 1 / (1 + v))| + 2 * v ^ 2 := ratio_close hr0 hv0
    _ ≤ z * (K * goal₂ d β) + z * (c * goal₂ d β) + 2 * (Kl ^ 2 * z * goal₂ d β) := by linarith
    _ = _ := by ring

/-- **Comparison with the ideal magnon gas**, the input of Theorems 1.1 and 1.3 and of Corollary 1.2. -/
theorem comparison (C : FiniteRangeCoupling d) : Main.Comparison C :=
  comparison_of_meshReturn C (meshReturn C)

end HeisenbergDyson
