-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshFacts
public import HeisenbergDyson.RangePins

@[expose] public section

/-!
# Snapshots of the mesh

At one time at most `2 d` given slots are all exposed only with a small probability, and a slice is
irregular only with a small probability. The bounds are uniform in the volume, in the additional pins
and in the mesh.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

variable {k : ℕ}

private lemma wSite_pos (C : FiniteRangeCoupling (k + 1)) : 0 < C.wSite := by
  apply Finset.sum_pos
  · intro v hv
    exact (C.hJ_support v).mp hv
  · by_contra hne
    have hempty : C.support = ∅ := by
      ext x
      simp
      intro hx
      exact hne ⟨x, hx⟩
    have h1 : (fun _ : Fin (k + 1) => (1 : ℤ)) ∈ (⊤ : AddSubgroup (Fin (k + 1) → ℤ)) :=
      AddSubgroup.mem_top _
    rw [← C.hJ_gen, hempty] at h1
    simp only [Finset.coe_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at h1
    exact one_ne_zero (congr_fun h1 0)

private lemma mem_field_pins {B : Type} [Fintype B] {Λ D : Finset (Fin (k + 1) → ℤ)} {N : ℕ}
    (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ))
    (z : Fin (N + 1) × Slots (B := B) Λ) (hz : z.2.1.val ∉ D) :
    z ∈ Field.pins (Pattern.inside B Λ D) 0 i F :=
  Or.inl hz

private lemma env_H_eq {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
    {Λ D : Finset (Fin (k + 1) → ℤ)} {m₀ : ℕ}
    (P : Pattern C B Λ m₀) (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ))
    (base : Fin (P.last R + 1) → Bool) (l : ℕ) :
    (P.env R δ hδ D i F base).H l =
      Exposure.holeCut (finRotate (P.last R + 1)) (fun t => Equiv.swap (P.ma R t) (P.mb R t))
        base (Field.pins (Pattern.inside B Λ D) 0 i F) (tick 0 l) := by
  dsimp only [Pattern.env, meshEnv]
  congr!

private lemma floor_scale_bounds {κ β : ℝ} {r₁ : ℕ} (hκ : 0 < κ) (hr₁ : 1 ≤ r₁)
    (hβ : max 1 (8 * ((r₁ : ℝ) + 1) / κ) ≤ β) :
    r₁ ≤ ⌊κ * β / 8⌋₊ ∧ (κ / 16) * β ≤ (⌊κ * β / 8⌋₊ : ℝ) ∧ (⌊κ * β / 8⌋₊ : ℝ) ≤ κ * β / 8 := by
  have hβ_low : 8 * ((r₁ : ℝ) + 1) / κ ≤ β := le_trans (le_max_right _ _) hβ
  have h8 : 8 * ((r₁ : ℝ) + 1) ≤ β * κ := (div_le_iff₀ hκ).mp hβ_low
  have hκβ : (r₁ : ℝ) + 1 ≤ κ * β / 8 := by linarith [mul_comm β κ]
  have hr₁_real : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
  have hfl_lt : κ * β / 8 < (⌊κ * β / 8⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (κ * β / 8)
  have hfl_le : (⌊κ * β / 8⌋₊ : ℝ) ≤ κ * β / 8 := Nat.floor_le (by linarith)
  refine ⟨?_, ?_, hfl_le⟩
  · have hle : (r₁ : ℝ) ≤ (⌊κ * β / 8⌋₊ : ℝ) := by linarith
    exact_mod_cast hle
  · have hring : (κ / 16) * β = κ * β / 16 := by ring
    linarith

private lemma room_of_ge_three {κ β : ℝ} {r₀ R : ℕ} (hκ : 0 < κ) (hβ : 0 < β)
    (hr₀ : (r₀ : ℝ) ≤ κ * β / 8) (hR : 3 ≤ R) :
    2 * (⌊(r₀ : ℝ) / (κ * β / (R : ℝ))⌋₊ + 1) ≤ R := by
  have hκβ : 0 < κ * β := mul_pos hκ hβ
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hδ_pos : 0 < κ * β / (R : ℝ) := div_pos hκβ hR_pos
  have hdiv : (r₀ : ℝ) / (κ * β / (R : ℝ)) ≤ (R : ℝ) / 8 := by
    calc (r₀ : ℝ) / (κ * β / (R : ℝ))
        ≤ (κ * β / 8) / (κ * β / (R : ℝ)) :=
          div_le_div_of_nonneg_right hr₀ hδ_pos.le
      _ = (R : ℝ) / 8 := by
          rw [div_eq_iff hδ_pos.ne', div_mul_div_comm, mul_comm (R : ℝ) (κ * β),
            mul_div_mul_right (κ * β) 8 hR_pos.ne']
  have hfl_le : (⌊(r₀ : ℝ) / (κ * β / (R : ℝ))⌋₊ : ℝ) ≤ (r₀ : ℝ) / (κ * β / (R : ℝ)) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg r₀) hδ_pos.le)
  have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hreal : ((2 * (⌊(r₀ : ℝ) / (κ * β / (R : ℝ))⌋₊ + 1) : ℕ) : ℝ) ≤ (R : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

private lemma rpow_scale_le {κ β : ℝ} {r₀ : ℕ} (hκ : 0 < κ) (hβ : 0 < β)
    (hr₀ : (κ / 16) * β ≤ (r₀ : ℝ)) {e : ℝ} (he : e ≤ 0) :
    (r₀ : ℝ) ^ e ≤ (κ / 16) ^ e * β ^ e := by
  have hκ16 : 0 < κ / 16 := div_pos hκ (by norm_num)
  calc (r₀ : ℝ) ^ e
      ≤ ((κ / 16) * β) ^ e :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hκ16 hβ) hr₀ he
    _ = (κ / 16) ^ e * β ^ e := by
        rw [Real.mul_rpow hκ16.le hβ.le]

theorem mesh_pins (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C) (B : Type)
    [Fintype B] [Nonempty B] (m₀ M : ℕ) : ∃ G : ℝ, 0 ≤ G ∧ ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (Λ D : Finset (Fin (k + 1) → ℤ)) (P : Pattern C B Λ m₀), D ⊆ Λ →
        (∀ z ∈ D, ∀ u ∈ C.support, z + u ∈ Λ) →
        ∀ᶠ R : ℕ in Filter.atTop, ∀ (hδ : 0 ≤ C.wSite * β / R ∧ C.wSite * β / R ≤ 2)
          (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (l : ℕ),
          (∀ J : Finset (Slots (B := B) Λ), J.card ≤ 2 * (k + 1) →
            ∑ base, P.prob R (C.wSite * β / R) D i F base *
              (if ∀ j ∈ J, j ∉ (P.env R (C.wSite * β / R) hδ D i F base).H l then (1 : ℝ) else 0) ≤
                (G * β ^ (-((k + 1 : ℝ) / 2))) ^ J.card) ∧
          ∀ (x : Fin ch.cosets → Fin (k + 1) → ℤ) (r : ℕ), 1 ≤ r →
            ∑ base, P.prob R (C.wSite * β / R) D i F base *
              (if ¬ Range.RegularSlice ch Λ ((P.env R (C.wSite * β / R) hδ D i F base).H l) x r M
                then (1 : ℝ) else 0) ≤
              G * ((r : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2)) + (r : ℝ) ^ (-(4 * (k + 1 : ℝ)))) := by
  obtain ⟨w₀, hw₀_pos, _, hcov⟩ := weight_covers C
  obtain ⟨G, hG, r₁, hr₁, hpin⟩ := Range.range_mesh_pin_bound hk ch B w₀ hw₀_pos M
  have hκ : 0 < C.wSite := wSite_pos C
  have hκ16 : 0 ≤ C.wSite / 16 := div_nonneg hκ.le (by norm_num)
  let a₁ : ℝ := (C.wSite / 16) ^ (-((k + 1 : ℝ) / 2))
  let a₂ : ℝ := (C.wSite / 16) ^ (-((k + 1 : ℝ) ^ 2))
  have ha₁ : 0 ≤ a₁ := Real.rpow_nonneg hκ16 _
  have ha₂ : 0 ≤ a₂ := Real.rpow_nonneg hκ16 _
  let G' : ℝ := G * (1 + a₁ + a₂)
  refine ⟨G', mul_nonneg hG (by linarith), max 1 (8 * ((r₁ : ℝ) + 1) / C.wSite),
    le_max_left _ _, ?_⟩
  intro β hβ Λ D P hD hframe
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let r₀ : ℕ := ⌊C.wSite * β / 8⌋₊
  obtain ⟨hr₁_le, hr₀_low, hr₀_high⟩ := floor_scale_bounds hκ hr₁ hβ
  have hPcov : CoversBonds C Λ P.a P.b P.w P.Q w₀ := hcov B Λ P.a P.b P.w P.σ P.Q m₀ P.round
  have hbond : Range.BondPattern C Λ P.a P.b P.w P.q w₀ :=
    (P.scheme (R := 2) (δ := 1) (r := 0) (by norm_num) hD hframe hPcov hw₀_pos (by simp)).1
  haveI : NeZero P.q := ⟨P.q_pos.ne'⟩
  have hδ_ev := hpin r₀ hr₁_le Λ D P.q P.a P.b P.w hbond
  have hR_ev := (tendsto_const_div_atTop_nhds_zero_nat (C.wSite * β)).eventually hδ_ev
  have hr_pow₁ : (r₀ : ℝ) ^ (-((k + 1 : ℝ) / 2)) ≤ a₁ * β ^ (-((k + 1 : ℝ) / 2)) :=
    rpow_scale_le hκ hβ0 hr₀_low (neg_nonpos.mpr (by positivity))
  have hr_pow₂ : (r₀ : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) ≤ a₂ * β ^ (-((k + 1 : ℝ) ^ 2)) :=
    rpow_scale_le hκ hβ0 hr₀_low (neg_nonpos.mpr (sq_nonneg _))
  filter_upwards [hR_ev, Filter.eventually_ge_atTop 3] with R hR_pin hR3
  intro hδ i F l
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hδ_pos : 0 < C.wSite * β / (R : ℝ) := div_pos (mul_pos hκ hβ0) hR_pos
  have hroom : 2 * (⌊(r₀ : ℝ) / (C.wSite * β / (R : ℝ))⌋₊ + 1) ≤ R :=
    room_of_ge_three hκ hβ0 hr₀_high hR3
  have hscheme := (P.scheme hδ hD hframe hPcov hw₀_pos hroom).2
  have ⟨h1, h2⟩ := hR_pin hδ_pos (P.last R) P.Q (P.ma R) (P.mb R) (P.rate R (C.wSite * β / R))
    hscheme (Field.pins (Pattern.inside B Λ D) 0 i F) (mem_field_pins i F)
  refine ⟨?_, ?_⟩
  · intro J hJ
    refine le_trans (le_of_eq ?_) (le_trans (h1 (tick 0 l) J hJ) ?_)
    · refine Finset.sum_congr rfl fun base _ => ?_
      rewrite [env_H_eq]
      rfl
    · have ha₁_le : G * a₁ ≤ G' := by
        change G * a₁ ≤ G * (1 + a₁ + a₂)
        exact mul_le_mul_of_nonneg_left (by linarith) hG
      have hbase : G * (r₀ : ℝ) ^ (-((k + 1 : ℝ) / 2)) ≤ G' * β ^ (-((k + 1 : ℝ) / 2)) := by
        calc G * (r₀ : ℝ) ^ (-((k + 1 : ℝ) / 2))
            ≤ G * (a₁ * β ^ (-((k + 1 : ℝ) / 2))) := mul_le_mul_of_nonneg_left hr_pow₁ hG
          _ = (G * a₁) * β ^ (-((k + 1 : ℝ) / 2)) := by ring
          _ ≤ G' * β ^ (-((k + 1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right ha₁_le (Real.rpow_nonneg hβ0.le _)
      exact pow_le_pow_left₀ (mul_nonneg hG (Real.rpow_nonneg (Nat.cast_nonneg r₀) _)) hbase J.card
  · intro x s hs
    refine le_trans (le_of_eq ?_) (le_trans (h2 (tick 0 l) x s hs) ?_)
    · refine Finset.sum_congr rfl fun base _ => ?_
      rewrite [env_H_eq]
      rfl
    · have ha₂_le : G * a₂ ≤ G' := by
        change G * a₂ ≤ G * (1 + a₁ + a₂)
        exact mul_le_mul_of_nonneg_left (by linarith) hG
      have hG_le : G ≤ G' := by
        change G ≤ G * (1 + a₁ + a₂)
        calc G = G * 1 := (mul_one G).symm
          _ ≤ G * (1 + a₁ + a₂) := mul_le_mul_of_nonneg_left (by linarith) hG
      have hterm1 : G * ((s : ℝ) ^ (k + 1) * (r₀ : ℝ) ^ (-((k + 1 : ℝ) ^ 2))) ≤
          G' * ((s : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2))) := by
        have hs_pow : 0 ≤ (s : ℝ) ^ (k + 1) := pow_nonneg (Nat.cast_nonneg s) (k + 1)
        calc G * ((s : ℝ) ^ (k + 1) * (r₀ : ℝ) ^ (-((k + 1 : ℝ) ^ 2)))
            ≤ G * ((s : ℝ) ^ (k + 1) * (a₂ * β ^ (-((k + 1 : ℝ) ^ 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_pow₂ hs_pow) hG
          _ = (G * a₂) * ((s : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2))) := by ring
          _ ≤ G' * ((s : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right ha₂_le (mul_nonneg hs_pow (Real.rpow_nonneg hβ0.le _))
      have hterm2 : G * (s : ℝ) ^ (-(4 * (k + 1 : ℝ))) ≤ G' * (s : ℝ) ^ (-(4 * (k + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hG_le (Real.rpow_nonneg (Nat.cast_nonneg s) _)
      calc G * ((s : ℝ) ^ (k + 1) * (r₀ : ℝ) ^ (-((k + 1 : ℝ) ^ 2)) +
              (s : ℝ) ^ (-(4 * (k + 1 : ℝ))))
          = G * ((s : ℝ) ^ (k + 1) * (r₀ : ℝ) ^ (-((k + 1 : ℝ) ^ 2))) +
              G * (s : ℝ) ^ (-(4 * (k + 1 : ℝ))) := mul_add _ _ _
        _ ≤ G' * ((s : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2))) +
              G' * (s : ℝ) ^ (-(4 * (k + 1 : ℝ))) := add_le_add hterm1 hterm2
        _ = G' * ((s : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2)) +
              (s : ℝ) ^ (-(4 * (k + 1 : ℝ)))) := (mul_add _ _ _).symm

end HeisenbergDyson
