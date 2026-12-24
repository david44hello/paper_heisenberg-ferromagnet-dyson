-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FamilyNumbers
public import HeisenbergDyson.Profile

@[expose] public section

/-!
# One direction of the family of one slot

The pictures of one direction of time run through equal rounds, their exposed strands are sparse, and
where they are good they have a profile. These facts give the structure `Dir`.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **The facts of one direction** that hold for all pictures. A period has `m` blocks of `n` rounds of
`Q` layers, and `p` is the probability. -/
structure Turn (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    (D : Finset (Fin d → ℤ)) {Ω : Type} [Fintype Ω] (E : Ω → Env (Slots (B := B) Λ))
    (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (Q m₀ m n s : ℕ) (δ e lam w₀ : ℝ) (p : Ω → ℝ) :
    Prop where
  round : Round C a b w σ Q m₀
  follows : ∀ ω, Follows (E ω) a b w σ Q (m * n) s (2 * (m * n)) δ
  listed : ∀ ω l, ∃ i < Q, (E ω).a l = a i ∧ (E ω).b l = b i
  periodic : ∀ ω, (E ω).Periodic (m * n * Q)
  inside : ∀ ω, (E ω).I = Pattern.inside B Λ D
  covers : CoversBonds C Λ a b w Q w₀
  pins : ∀ c : ℕ, ∀ J : Finset (Slots (B := B) Λ), J.card ≤ 3 →
    ∑ ω, p ω * (if ∀ j ∈ J, j ∉ (E ω).H c then (1 : ℝ) else 0) ≤ lam ^ J.card
  energy : ∀ (E' : Env (Slots (B := B) Λ)) (j : ℕ), E'.Quiet a b w Q δ j →
    ∀ v : Slots (B := B) Λ → ℝ, (∀ x, x ∉ E'.H j ∩ E'.I → v x = 0) →
      (∑ x, (E'.T j Q *ᵥ v) x ^ 2 ≤
        ∑ x, v x ^ 2 - δ * Env.form a b w Q (E'.H j) v + e * δ * ∑ x, v x ^ 2) ∧
      (∑ x, ((E'.T j Q)ᵀ *ᵥ v) x ^ 2 ≤
        ∑ x, v x ^ 2 - δ * Env.form a b w Q (E'.H j) v + e * δ * ∑ x, v x ^ 2)

/-- The kernel summed over the slots in a ball. -/
theorem kern_slots (hd : 3 ≤ d) (B : Type) [Fintype B] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Λ : Finset (Fin d → ℤ)) (ϱ : ℝ), 1 ≤ ϱ → ∀ v : Fin d → ℤ,
      (∑ i : Slots (B := B) Λ, if ‖st i - v‖ ≤ ϱ then kern (st i) v else 0) ≤ K * ϱ ^ 2 := by
  obtain ⟨K, hK, h⟩ := kern_sum hd
  refine ⟨Fintype.card B * K, by positivity, fun Λ ϱ hϱ v => ?_⟩
  have h1 := sum_inRegion (B := B) (Λ := Λ) v ϱ (fun y => kern y v) fun y => (kern_pos y v).le
  have h2 := h (Λ.filter fun y => ‖y - v‖ ≤ ϱ) v ϱ hϱ fun y hy => (Finset.mem_filter.1 hy).2
  rw [← Finset.sum_filter]
  calc _ ≤ (Fintype.card B : ℝ) * (K * ϱ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ = _ := by ring

/-- The oscillation near the exposed strands with the constant `K`, for every volume. -/
def Oscillates (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (K : ℕ) : Prop :=
  ∀ (Λ : Finset (Fin d → ℤ)) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
    (w₀ : ℝ) (H : Set (Slots (B := B) Λ)) (O : Finset (Slots (B := B) Λ)) (m D₀ : ℕ), 0 < w₀ →
    CoversBonds C Λ a₀ b₀ w Q w₀ →
    (∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ m + K → v ∈ Λ) →
    (∀ α ∈ O, (Finset.univ.filter fun o : Slots (B := B) Λ =>
      o ∉ H ∧ ‖o.1.val - α.1.val‖ ≤ m + K).card < 2 * d) →
    (∀ u : Fin d → ℤ, (O.filter fun α => ‖α.1.val - u‖ ≤ m + K).card ≤ D₀) →
    ∀ s t : Slots (B := B) Λ → Slots (B := B) Λ,
      (∀ α ∈ O, s α ∈ H ∧ t α ∈ H ∧ ‖(s α).1.val - α.1.val‖ ≤ m ∧ ‖(t α).1.val - α.1.val‖ ≤ m) →
      ∀ Y : Slots (B := B) Λ → ℝ, ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤
        K * (m + 1) * D₀ * w₀⁻¹ * Env.form a₀ b₀ w Q H Y

section Build

variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Ko cA cR cρ : ℕ}
  {w₀ KC Ck Kv G c X : ℝ}
  (hc : Choice C Ko cA cR cρ w₀ KC Ck ((Fintype.card B : ℝ) ^ 2) Kv G c X) {β T : ℝ} {m : ℕ}
  (hb : Big d X β T m) (hosc : Oscillates C B Ko)
  (hker : ∀ (Λ : Finset (Fin d → ℤ)) (ϱ : ℝ), 1 ≤ ϱ → ∀ v : Fin d → ℤ,
    (∑ i : Slots (B := B) Λ, if ‖st i - v‖ ≤ ϱ then kern (st i) v else 0) ≤ Ck * ϱ ^ 2)
  (hcard : ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (r : ℝ), 1 ≤ r →
    ((inRegion B Λ x₀ r).card : ℝ) ≤ Kv * r ^ d)
  {Λ D : Finset (Fin d → ℤ)} {Ω : Type} [Fintype Ω] {E : Ω → Env (Slots (B := B) Λ)}
  {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ} {Q m₀ n s : ℕ} {e : ℝ} {p : Ω → ℝ}
  (ht : Turn C D E a b w σ Q m₀ m n s (C.wSite * T / n) e (G * β ^ (-(d : ℝ) / 2)) w₀ p)

/-- The numbers of the direction. -/
local notation "𝔲" => famNums C Ko cA cR cρ w₀ KC Ck ((Fintype.card B : ℝ) ^ 2) β T e m Q n

include hc hb hosc hker ht in
/-- **One good picture.** -/
theorem Turn.side (hn : 0 < n) (he : 0 ≤ e) (he' : e * (C.wSite * T * (m + 1)) ≤ 1)
    (hκ : C.wSite * T / n * (Fintype.card B : ℝ) ^ 2 ≤ 1 / 8) {x₀ : Fin d → ℤ}
    (hball : ∀ v, ‖v - x₀‖ ≤ 8 * cutR d β + cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ) → v ∈ Λ) {ω : Ω}
    {F : ℕ → Finset ℕ} (hF : GoodRun (E ω) st x₀ a b w (C.wSite * T / n) C.range Q n 0 (m + 1)
      (sizes C cA cR T (8 * cutR d β)).A (sizes C cA cR T (8 * cutR d β)).M
      (sizes C cA cR T (8 * cutR d β)).S (sizes C cA cR T (8 * cutR d β)).S'
      (sizes C cA cR T (8 * cutR d β)).R₁ (sizes C cA cR T (8 * cutR d β)).R₁
      (sizes C cA cR T (8 * cutR d β)).D₀ KC (n / 2) F) :
    Side C (E ω) x₀ a b w 𝔲 F := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT := hb.T_one hc
  have hs := famNums_side (Q := Q) hc hb he' hn
  have hδ : 0 < C.wSite * T / n := div_pos (mul_pos hc.wSite_pos (by linarith)) hn0
  exact
    { run := hF
      tame := (ht.follows ω).tame ht.round (ht.listed ω) hδ.le
      energy := fun j hq v hv => ht.energy (E ω) j hq v hv
      covers := ht.covers
      osc := fun H O m' D₀ h1 h2 h3 s' t' h4 Y =>
        hosc Λ a b w Q w₀ H O m' D₀ hc.w₀_pos ht.covers h1 h2 h3 s' t' h4 Y
      ball := hball
      kernel := hker Λ
      dim := hc.dim
      range_pos := hc.range_pos
      Q_pos := ht.round.pos
      n_pos := hn
      δ_pos := hδ
      ε_nonneg := he
      ε_small := hs.ε_small
      κ_small := hκ
      fits := hs.fits
      w₀_pos := hc.w₀_pos
      KC_nonneg := hc.KC_pos.le
      η_nonneg := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      ϱ_ge := hs.ϱ_ge
      net := hs.net
      radius := hs.radius
      reach := hs.reach
      large := hs.large
      room := hs.room
      wide := hs.wide
      outer := le_rfl }

/-- The number of slots near one slot. -/
def nearCount (cA cR : ℕ) (Kv T : ℝ) (d : ℕ) : ℕ := ⌈Kv * (cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ)) ^ d⌉₊

include hc hb hosc hker hcard ht in
/-- **The family of the good pictures.** -/
theorem Turn.fam (hn : 0 < n) (he : 0 ≤ e) (he' : e * (C.wSite * T * (m + 1)) ≤ 1)
    (hκ : C.wSite * T / n * (Fintype.card B : ℝ) ^ 2 ≤ 1 / 8) {x₀ : Fin d → ℤ}
    (hball : ∀ v, ‖v - x₀‖ ≤ 8 * cutR d β + cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ) → v ∈ Λ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {good : Ω → Prop} {F : Ω → ℕ → Finset ℕ}
    (hF : ∀ ω, good ω → GoodRun (E ω) st x₀ a b w (C.wSite * T / n) C.range Q n 0 (m + 1)
      (sizes C cA cR T (8 * cutR d β)).A (sizes C cA cR T (8 * cutR d β)).M
      (sizes C cA cR T (8 * cutR d β)).S (sizes C cA cR T (8 * cutR d β)).S'
      (sizes C cA cR T (8 * cutR d β)).R₁ (sizes C cA cR T (8 * cutR d β)).R₁
      (sizes C cA cR T (8 * cutR d β)).D₀ KC (n / 2) (F ω)) :
    Fam C E x₀ a b w 𝔲 F (fun ω => if good ω then p ω else 0) (G * β ^ (-(d : ℝ) / 2))
      (nearCount cA cR Kv T d) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT := hb.T_one hc
  have hA := hb.A_ge hc
  have hscale := famNums_scale (Q := Q) hc hb e hn
  have hcR : (1 : ℝ) ≤ cR := by
    have h1 := hc.cR_ge
    have h2 := hc.range_pos
    exact_mod_cast (show 1 ≤ cR by omega)
  have hle : ∀ ω, (if good ω then p ω else 0) ≤ p ω := fun ω => by
    split_ifs
    · exact le_rfl
    · exact hp ω
  refine ⟨?_, ?_, ?_, ?_, ?_, hscale.lam.1, ⟨hscale.η.1, (famNums_rest hc hb e hn _ rfl).1⟩, ?_,
    div_pos (mul_pos hc.wSite_pos (by linarith)) hn0, hn, hc.KC_pos.le, hscale.KP.1⟩
  · intro ω hω
    have hg : good ω := by
      by_contra h
      exact hω (if_neg h)
    exact ht.side hc hb hosc hker hn he he' hκ hball (hF ω hg)
  · intro ω
    split_ifs
    · exact hp ω
    · exact le_rfl
  · exact (Finset.sum_le_sum fun ω _ => hle ω).trans hp1.le
  · intro k J hJ
    refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (ht.pins k J hJ)
    have h1 : (J ⊆ Finset.univ.filter fun o => o ∉ (E ω).H k) ↔ ∀ j ∈ J, j ∉ (E ω).H k :=
      ⟨fun h j hj => (Finset.mem_filter.1 (h hj)).2,
        fun h j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, h j hj⟩⟩
    by_cases h : ∀ j ∈ J, j ∉ (E ω).H k
    · rw [if_pos h, if_pos (h1.2 h)]
      exact mul_le_mul_of_nonneg_right (hle ω) zero_le_one
    · rw [if_neg h, if_neg (mt h1.1 h), mul_zero, mul_zero]
  · intro α
    have h1 : (1 : ℝ) ≤ cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ) := by nlinarith
    have h2 := (hcard Λ (st α) _ h1).trans (Nat.le_ceil _)
    exact Nat.cast_le.1 h2
  · change 0 ≤ (cR : ℝ) * ((cA * ⌈T⌉₊ : ℕ) : ℝ)
    positivity

omit [Fintype B] in
private lemma block_enlarge {V : Type} [Fintype V] {E : Env V} {site : V → Fin d → ℤ}
    {x₀ : Fin d → ℤ} {φ : ℕ → V → ℝ} {c m : ℕ} {Rs ρ r₁ rs r₁' rs' : ℝ} {g g' : (Fin d → ℤ) → ℝ}
    (h : ProfileBlock E site x₀ φ c m Rs ρ g r₁ rs) (hg : ∀ v, g v ≤ g' v) (h1 : r₁ ≤ r₁')
    (h2 : rs ≤ rs') : ProfileBlock E site x₀ φ c m Rs ρ g' r₁' rs' :=
  { h.enlarge hg with
    defect_l1 := h.defect_l1.trans h1
    defect_sup := by
      obtain ⟨s, hs, hsum⟩ := h.defect_sup
      exact ⟨s, hs, hsum.trans h2⟩ }

include hc hb hosc hker hcard ht in
/-- **One direction of the family.** -/
theorem Turn.dir {Kp z : ℝ} (hKp : 1 ≤ Kp) (hKpc : Kp + 1 ≤ c) (hn : 0 < n) (he : 0 ≤ e)
    (he' : e * (C.wSite * T * (m + 1)) ≤ 1)
    (hfine : e * (1 + Fintype.card (Slots (B := B) Λ)) ≤ β ^ (-(2 * (d : ℝ) + 2)))
    (hκ : C.wSite * T / n * (Fintype.card B : ℝ) ^ 2 ≤ 1 / 8) {i₀ : Slots (B := B) Λ}
    (hball : ∀ v, ‖v - st i₀‖ ≤ 8 * cutR d β + cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ) → v ∈ Λ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {good : Ω → Prop} {F : Ω → ℕ → Finset ℕ}
    (hF : ∀ ω, good ω → GoodRun (E ω) st (st i₀) a b w (C.wSite * T / n) C.range Q n 0 (m + 1)
      (sizes C cA cR T (8 * cutR d β)).A (sizes C cA cR T (8 * cutR d β)).M
      (sizes C cA cR T (8 * cutR d β)).S (sizes C cA cR T (8 * cutR d β)).S'
      (sizes C cA cR T (8 * cutR d β)).R₁ (sizes C cA cR T (8 * cutR d β)).R₁
      (sizes C cA cR T (8 * cutR d β)).D₀ KC (n / 2) (F ω))
    {h : Slots (B := B) Λ → ℝ} {φ ψ : Ω → ℕ → Slots (B := B) Λ → ℝ}
    (hφ : ∀ ω, IsProfile C (E ω) i₀ Kp β z (cutR d β) (cρ * T) T (tiny₂ d β T) m n Q h (φ ω)
      (ψ ω)) :
    Dir C E (st i₀) a b w 𝔲 F (fun ω => if good ω then p ω else 0) (G * β ^ (-(d : ℝ) / 2))
      (nearCount cA cR Kv T d) β T c KC φ ψ := by
  have hT := hb.T_one hc
  have hT0 : 0 < T := by linarith
  have hβ := hb.β_ge
  have hβ0 : 0 < β := by linarith
  have hR := hb.β_le_cut hc
  have hR1 : 1 ≤ cutR d β := hβ.trans hR
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨-, h2, -, h4, h5, h6, h7, h8⟩ := famNums_rest (Q := Q) hc hb e hn _ rfl
  -- the small sizes
  have hTβ : 0 ≤ T * β⁻¹ := by positivity
  have ht2 : 0 ≤ tiny₂ d β T := by unfold tiny₂; positivity
  have ht21 : tiny₂ d β T ≤ tiny d β T := by
    unfold tiny tiny₂
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) (by positivity)) hT0.le
  have ht1 : 0 ≤ tiny d β T := ht2.trans ht21
  have ht1β : tiny d β T ≤ T * β⁻¹ := by
    unfold tiny
    refine mul_le_mul_of_nonneg_left ?_ hT0.le
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith))
  have hK1 : Kp ≤ c := by linarith
  have hW : ∀ y : Fin d → ℤ, 0 ≤ Sums.smoothW β y := fun y => by unfold Sums.smoothW; positivity
  have hG' : ∀ y : Fin d → ℤ, 0 ≤ Sums.smoothG β y := fun y => by unfold Sums.smoothG; positivity
  have hρ1 : (1 : ℝ) ≤ cρ * T := hT.trans h2
  have e1 : Kp * T * (β⁻¹ * cutR d β ^ (-(d : ℝ))) = Kp * tiny d β T := by unfold tiny; ring
  have e2 : Kp * T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ)))) = Kp * tiny₂ d β T := by unfold tiny₂; ring
  have b0 : Kp * T * β⁻¹ + tiny₂ d β T ≤ c * (T * β⁻¹) := by
    have := mul_le_mul_of_nonneg_right hKpc hTβ
    linarith
  have b1 : Kp * T * (β⁻¹ * cutR d β ^ (-(d : ℝ))) + tiny₂ d β T ≤ c * tiny d β T := by
    have := mul_le_mul_of_nonneg_right hKpc ht1
    linarith
  have b2 : Kp * T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ)))) + tiny₂ d β T ≤ c * tiny₂ d β T := by
    have := mul_le_mul_of_nonneg_right hKpc ht2
    linarith
  have hsT : ∀ i : ℕ, (0 : ℝ) ≤ i * T := fun i => mul_nonneg (Nat.cast_nonneg _) hT0.le
  exact
    { fam := ht.fam hc hb hosc hker hcard hn he he' hκ hball hp hp1 hF
      scale := famNums_scale hc hb e hn
      smooth := fun ω _ j hj => block_enlarge ((hφ ω).smooth j hj)
        (fun v => mul_le_mul_of_nonneg_right hK1 (hW _)) b0 b1
      point := fun ω _ j hj => block_enlarge ((hφ ω).point j hj)
        (fun v => mul_le_mul_of_nonneg_right hK1 (pointSlope_le hc.dim hρ1 (hsT j) _).1) b1 b2
      annulus := fun ω _ i hi Ψ Ψ₀ hΨ₀ hΨ hΨ' => by
        refine ((hφ ω).annulus i hi Ψ Ψ₀ hΨ hΨ').trans ?_
        have h9 := mul_le_mul_of_nonneg_right hK1 (mul_nonneg hTβ hΨ₀)
        have h10 := mul_le_mul_of_nonneg_right hc.c_ge ht1
        linarith
      smooth_le := fun ω _ i hi v x hx =>
        ((hφ ω).smooth_le i hi 0 (Nat.zero_le _) v x hx).trans
          (mul_le_mul_of_nonneg_right hK1 (hG' _))
      point_le := fun ω _ i hi v x hx =>
        ((hφ ω).point_le i hi 0 (Nat.zero_le _) v x hx).trans
          (mul_le_mul_of_nonneg_right hK1 (pointSlope_le hc.dim hρ1 (hsT i) _).2.2.1)
      periodic := ht.periodic
      length := hb.length
      pow := hb.pow
      T_le_ρ := h2
      ρ_sq := h4
      walk := h5
      round_le := h6
      KC_eq := rfl
      Rs_le := h7
      margin := h8
      fine := hfine }

end Build

end HeisenbergDyson
