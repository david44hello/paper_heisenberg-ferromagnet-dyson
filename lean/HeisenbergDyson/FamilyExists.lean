-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.FamilyTurns

@[expose] public section

/-!
# The family of good pictures of one slot

For a slot deep inside the volume and for given additional pins, the good pictures of a fine mesh
form a family in the sense of `Dir`, in both directions of time and with one common trial function;
the other pictures have a small probability.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **The family of one slot**: the pictures `E` with the weights `μ` are good in both directions of
time, with the profiles `φ + ψ` and `φ' + ψ'` of one trial function `h`. A period has `m` blocks of `n`
rounds of `Q` layers. -/
def SlotFamily (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    {Ω : Type} [Fintype Ω] (E : Ω → Env (Slots (B := B) Λ)) (i₀ : Slots (B := B) Λ)
    (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (μ : Ω → ℝ) (β T z c KC : ℝ) (m n Q : ℕ) : Prop :=
  ∃ (u : Nums) (G G' : Ω → ℕ → Finset ℕ) (lam : ℝ) (Kc : ℕ)
    (φ ψ φ' ψ' : Ω → ℕ → Slots (B := B) Λ → ℝ) (h : Slots (B := B) Λ → ℝ),
    u.m = m ∧ u.n = n ∧ u.Q = Q ∧ Dir C E (st i₀) a b w u G μ lam Kc β T c KC φ ψ ∧
      Dir C (fun ω => (E ω).rev (2 * (m * n) * Q)) (st i₀) (fun i => a (Q - 1 - i))
        (fun i => b (Q - 1 - i)) (fun i => w (Q - 1 - i)) u G' μ lam Kc β T c KC φ' ψ' ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ h i₀ = 1 ∧
      ∀ ω, μ ω ≠ 0 → (∀ x, φ ω 0 x + ψ ω 0 x = h x) ∧ (∀ x, φ' ω 0 x + ψ' ω 0 x = h x) ∧
        (∀ x, z * (φ ω (m * n * Q) x + ψ ω (m * n * Q) x) =
          h x - normC C β z * if x = i₀ then 1 else 0) ∧
        ∀ x, z * (φ' ω (m * n * Q) x + ψ' ω (m * n * Q) x) =
          h x - normC C β z * if x = i₀ then 1 else 0

/-! ### The constants -/

private lemma one_le_range {k : ℕ} (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C) :
    1 ≤ C.range := by
  obtain ⟨⟨γ, w⟩, -⟩ := ch.bijective.2 0
  have h1 := ch.step γ w 0
  set v := ch.chart γ (w + Pi.single 0 1) - ch.chart γ w with hv
  have h2 : v ≠ 0 := by
    intro h3
    rw [h3, C.hJ_support, C.hJ_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h2
  have h3 : (v j).natAbs ≤ Finset.univ.sup fun j => (v j).natAbs :=
    Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ j)
  have h4 : (Finset.univ.sup fun j => (v j).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun v : Fin (k + 1) → ℤ => Finset.univ.sup fun j => (v j).natAbs) h1
  have h5 : 0 < (v j).natAbs := Int.natAbs_pos.mpr hj
  omega

private lemma wSite_pos {k : ℕ} (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C) :
    0 < C.wSite := by
  obtain ⟨⟨γ, w⟩, -⟩ := ch.bijective.2 0
  have h1 := ch.step γ w 0
  exact lt_of_lt_of_le ((C.hJ_support _).mp h1)
    (Finset.single_le_sum (fun u _ => C.hJ_nonneg u) h1)

/-- The constants exist, with `c` and `X` larger than any given number. -/
private lemma exists_choice (C : FiniteRangeCoupling d) (hd : 3 ≤ d) (hr : 1 ≤ C.range)
    (hw : 0 < C.wSite) {Ko cA cR : ℕ} {w₀ KC Ck b₂ Kv G : ℝ} (hcA : 1 ≤ cA)
    (hcA' : 24 * C.wSite * b₂ ≤ cA) (hcR : 2 * (C.range * (4 * d + 12) + Ko + C.range) ≤ cR)
    (hw₀ : 0 < w₀) (hKC : 0 < KC) (hCk : 0 ≤ Ck) (hb₂ : 0 ≤ b₂) (hKv : 0 ≤ Kv) (hG : 0 ≤ G)
    (c₀ X₀ : ℝ) : ∃ (cρ : ℕ) (c X : ℝ), c₀ ≤ c ∧ X₀ ≤ X ∧
      Choice C Ko cA cR cρ w₀ KC Ck b₂ Kv G c X := by
  set cρ := C.range * (4 * d + 12) * (2 * cA + 2) + 2 with hcρ
  obtain ⟨c, hc⟩ := Finset.exists_le ({c₀, 1, 2 * cA * (1 + (C.range : ℝ)),
    (C.range : ℝ) * (4 * d + 12) * (2 * cA),
    (Ko : ℝ) * ((C.range : ℝ) * (4 * d + 12) * (2 * cA) + 1) * (2 * d) * w₀⁻¹, KC,
    KC * (1 + 4 * d) ^ ((d : ℝ) - 2), G, Kv * (cR * (2 * cA)) ^ d + 1, 8, Ck, (cρ : ℝ),
    2 / C.wSite, C.wSite} : Finset ℝ)
  obtain ⟨X, hX⟩ := Finset.exists_le ({X₀, 625, 2 * cA * (1 + (C.range : ℝ)),
    4 * ((C.range : ℝ) * (4 * d + 12) * (2 * cA)), (C.range : ℝ), (cρ : ℝ) ^ 2} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hc hX
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hc
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hX
  exact ⟨cρ, c, X, c1, x1, hd, hr, hw, hcA, hcA', hcR, hcρ, hw₀, hKC, hCk, hb₂, hKv, hG, c2, c3, c4,
    c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, x2, x3, x4, x5, x6⟩

/-- A choice of the runs where they exist. -/
private lemma choose_runs {Ω : Type} {good : Ω → Prop} {R : Ω → (ℕ → Finset ℕ) → Prop}
    (h : ∀ ω, good ω → ∃ F, R ω F) : ∃ F : Ω → ℕ → Finset ℕ, ∀ ω, good ω → R ω (F ω) := by
  have h1 : ∀ ω, ∃ F, good ω → R ω F := fun ω => by
    by_cases hg : good ω
    · obtain ⟨F, hF⟩ := h ω hg
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ => ∅, fun h' => (hg h').elim⟩
  choose F hF using h1
  exact ⟨F, hF⟩

/-! ### The assembly -/

/-- **The family exists**, and few pictures are left out. -/
theorem family_exists (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B]
    (hB : Fintype.card B = C.S_twice) (m₀ : ℕ) : ∃ c KC β₀ : ℝ, 1 ≤ c ∧ 0 < KC ∧ 1 ≤ β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ (m : ℕ) (T depth : ℝ), 0 < m ∧ 0 < T ∧ m * T = β ∧
        ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ (Λ D : Finset (Fin d → ℤ)) (P : Pattern C B Λ m₀), D ⊆ Λ →
          (∀ x ∈ D, ∀ v ∈ C.support, x + v ∈ Λ) → ∀ i₀ : Slots (B := B) Λ,
          (∀ v, ‖v - st i₀‖ ≤ depth → v ∈ D) → ∀ᶠ n : ℕ in atTop, 0 < n ∧
            ∀ (hδ : 0 ≤ C.wSite * T / n ∧ C.wSite * T / n ≤ 2) (F : Finset (Slots (B := B) Λ)),
              ∃ good : (Fin (P.last (m * n) + 1) → Bool) → Prop,
                SlotFamily C (fun base => P.env (m * n) (C.wSite * T / n) hδ D i₀ F base) i₀
                  P.a P.b P.w
                  (fun base => if good base then P.prob (m * n) (C.wSite * T / n) D i₀ F base else 0)
                  β T z c KC m n P.Q ∧
                ∑ base, P.prob (m * n) (C.wSite * T / n) D i₀ F base *
                  (if good base then 0 else 1) ≤ c * goal₂ d β := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := C.hd; omega⟩
  have hd : 3 ≤ k + 1 := C.hd
  have hk : 2 ≤ k := by omega
  obtain ⟨ch⟩ := Range.charts_exist C
  have hw := wSite_pos C ch
  obtain ⟨G, hG, β₁, hβ₁, hpins⟩ := mesh_pins hk C ch B m₀ 1
  obtain ⟨Ko, hKo, hosc⟩ := oscillation C B
  obtain ⟨w₀, hw₀, -, hcov⟩ := weight_covers C
  obtain ⟨Kp, hKp, hprof⟩ := exists_profile C B hB
  obtain ⟨Ck, hCk, hker⟩ := kern_slots hd B
  obtain ⟨Kv, hKv, hcard⟩ := slots_card (k + 1) B
  obtain ⟨KC, hKC, hgood⟩ := good_event hk C B m₀
  obtain ⟨cA, hcA₀, hcA1, hgood⟩ := hgood ⌈24 * C.wSite * (Fintype.card B : ℝ) ^ 2⌉₊
  obtain ⟨cR, hcR⟩ : ∃ cR, cR = max (C.range * (4 * (k + 1) + 24))
    (2 * (C.range * (4 * (k + 1) + 12) + Ko + C.range)) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁, hgood⟩ := hgood cR (hcR ▸ le_max_left _ _)
  obtain ⟨cρ, c, X, hc₀, hX₀, hc⟩ := exists_choice C hd (one_le_range C ch) hw (Ko := Ko) (cR := cR)
    (b₂ := (Fintype.card B : ℝ) ^ 2) hcA1 ((Nat.le_ceil _).trans (by exact_mod_cast hcA₀))
    (hcR ▸ le_max_right _ _) hw₀ hKC hCk (by positivity) hKv.le hG (max (Kp + 1) (8 ^ (k + 1) + K₁))
    (max K₁ (max β₁ Kp))
  have hKpc : Kp + 1 ≤ c := (le_max_left _ _).trans hc₀
  have hK₁c : 8 ^ (k + 1) + K₁ ≤ c := (le_max_right _ _).trans hc₀
  have hXK : K₁ ≤ X := (le_max_left _ _).trans hX₀
  have hXβ : β₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX₀)
  have hXp : Kp ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX₀)
  obtain ⟨β₀, hβ₀, hbig⟩ := exists_big hd X (by linarith [hc.X_T])
  refine ⟨c, KC, β₀, hc.c_ge, hKC, hβ₀, fun β hβ => ?_⟩
  obtain ⟨m, T, hb⟩ := hbig β hβ
  have hT := hb.T_one hc
  have hT0 : 0 < T := by linarith
  have hβ1 := hb.β_ge
  have hβ0 : 0 < β := by linarith
  have hR := hb.β_le_cut hc
  have hm2 : 2 ≤ m := by
    obtain ⟨κ, hκ, hm⟩ := hb.pow
    rw [hm]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm0 : 0 < m := by omega
  refine ⟨m, T, max (max (K₁ * (8 * cutR (k + 1) β))
    (8 * cutR (k + 1) β + cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ))) (cutR (k + 1) β + 3 * C.range), hm0, hT0,
    hb.length, fun z hz0 hz1 Λ D P hD hframe i₀ hball => ?_⟩
  -- the profile
  obtain ⟨-, r2, r3, r4, -⟩ := famNums_rest (Q := 1) hc hb 0 one_pos _ rfl
  obtain ⟨h, hh, hh1, -, hφ⟩ := hprof β z (cutR (k + 1) β) (cρ * T) T m (hXp.trans hb.β_big) hz0 hz1
    hR hT hb.length r2 r3 r4 Λ D i₀ (fun v hv => hball v (hv.trans (le_max_right _ _))) hD
  have ht2 : 0 < tiny₂ (k + 1) β T := by
    have : 0 < cutR (k + 1) β := by linarith
    unfold tiny₂
    positivity
  -- the error of the mesh
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e * (C.wSite * T * (m + 1)) ≤ 1 ∧
      e * (1 + Fintype.card (Slots (B := B) Λ)) ≤ β ^ (-(2 * ((k + 1 : ℕ) : ℝ) + 2)) := by
    have h1 : 0 < C.wSite * T * (m + 1) := by positivity
    have h2 : (0 : ℝ) < 1 + Fintype.card (Slots (B := B) Λ) := by positivity
    have h3 : 0 < β ^ (-(2 * ((k + 1 : ℕ) : ℝ) + 2)) := Real.rpow_pos_of_pos hβ0 _
    refine ⟨min (1 / (C.wSite * T * (m + 1)))
      (β ^ (-(2 * ((k + 1 : ℕ) : ℝ) + 2)) / (1 + Fintype.card (Slots (B := B) Λ))),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le).trans (div_mul_cancel₀ _ h1.ne').le
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le).trans (div_mul_cancel₀ _ h2.ne').le
  have hδlim : Tendsto (fun n : ℕ => C.wSite * T / n) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hκlim : ∀ᶠ n : ℕ in atTop, C.wSite * T / n * (Fintype.card B : ℝ) ^ 2 ≤ 1 / 8 := by
    have h1 := hδlim.mul_const ((Fintype.card B : ℝ) ^ 2)
    rw [zero_mul] at h1
    exact h1.eventually_le_const (by norm_num)
  have hcomp : Tendsto (fun n : ℕ => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm0) tendsto_id
  have hexp : -(((k + 1 : ℕ) : ℝ)) / 2 = -((k + 1 : ℝ) / 2) := by push_cast; ring
  filter_upwards [eventually_gt_atTop 0, hκlim,
    hδlim.eventually (Env.quiet_energy P.a P.b P.w P.Q (fun i _ => P.round.ne i) he0),
    hδlim.eventually (Env.quiet_energy (fun i => P.a (P.Q - 1 - i)) (fun i => P.b (P.Q - 1 - i))
      (fun i => P.w (P.Q - 1 - i)) P.Q (fun i _ => P.round.ne _) he0),
    hcomp.eventually (hpins β (hXβ.trans hb.β_big) Λ D P hD hframe),
    hgood β T (8 * cutR (k + 1) β) m (hXK.trans hb.β_big) hb.T_ge hb.T_le hm2 hb.length (by linarith)
      hb.seven Λ D P (st i₀) hD hframe
      (fun v hv => hball v (hv.trans ((le_max_left _ _).trans (le_max_left _ _)))),
    hφ P.a P.b P.w P.σ P.Q m₀ P.round _ ht2,
    hφ _ _ _ _ P.Q m₀ P.round.rev _ ht2] with n hn hκ Ef Er Hp Hg Hf Hr
  refine ⟨hn, fun hδ F => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : 0 < m * n := Nat.mul_pos hm0 hn
  have hδ0 : 0 < C.wSite * T / n := by positivity
  have hrate : C.wSite * β / ((m * n : ℕ) : ℝ) = C.wSite * T / n := by
    rw [← hb.length]
    push_cast
    field_simp
  rw [hrate] at Hp
  have hpins' : ∀ (l : ℕ) (J : Finset (Slots (B := B) Λ)), J.card ≤ 3 →
      ∑ base, P.prob (m * n) (C.wSite * T / n) D i₀ F base *
        (if ∀ j ∈ J, j ∉ (P.env (m * n) (C.wSite * T / n) hδ D i₀ F base).H l then (1 : ℝ) else 0) ≤
          (G * β ^ (-((k + 1 : ℕ) : ℝ) / 2)) ^ J.card := fun l J hJ => by
    rw [hexp]
    exact (Hp hδ i₀ F l).1 J (by omega)
  have hballΛ : ∀ v, ‖v - st i₀‖ ≤ 8 * cutR (k + 1) β + cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ) → v ∈ Λ :=
    fun v hv => hD (hball v (hv.trans ((le_max_right _ _).trans (le_max_left _ _))))
  -- the two directions
  have tf := P.turn hmn hδ D i₀ F hpins' (hcov B Λ _ _ _ _ _ _ P.round) (Ef hδ0)
  have tb := P.turn_rev hmn hδ D i₀ F hpins' (hcov B Λ _ _ _ _ _ _ P.round.rev) (Er hδ0)
  choose φ ψ hφψ using fun base => Hf (m * n - 1) (P.env (m * n) (C.wSite * T / n) hδ D i₀ F base)
    (by omega) rfl (P.env_follows hδ D i₀ F base hmn _)
  choose φ' ψ' hφψ' using fun base => Hr 0
    ((P.env (m * n) (C.wSite * T / n) hδ D i₀ F base).rev (2 * (m * n) * P.Q)) hmn rfl
    (fun r hr => tb.follows base r (by omega))
  refine ⟨fun base => GoodPicture C (P.env (m * n) (C.wSite * T / n) hδ D i₀ F base) (st i₀) P.a P.b
    P.w (C.wSite * T / n) KC P.Q n m (sizes C cA cR T (8 * cutR (k + 1) β)), ?_, ?_⟩
  · obtain ⟨F₁, hF₁⟩ := choose_runs fun base (hg : GoodPicture C
      (P.env (m * n) (C.wSite * T / n) hδ D i₀ F base) (st i₀) P.a P.b P.w (C.wSite * T / n) KC P.Q n
      m (sizes C cA cR T (8 * cutR (k + 1) β))) => hg.1
    obtain ⟨F₂, hF₂⟩ := choose_runs fun base (hg : GoodPicture C
      (P.env (m * n) (C.wSite * T / n) hδ D i₀ F base) (st i₀) P.a P.b P.w (C.wSite * T / n) KC P.Q n
      m (sizes C cA cR T (8 * cutR (k + 1) β))) => hg.2
    have hp := fun base => P.prob_nonneg (R := m * n) hδ D i₀ F base
    have hp1 := P.prob_sum (R := m * n) hδ D i₀ F
    exact ⟨_, F₁, F₂, _, _, φ, ψ, φ', ψ', h, rfl, rfl, rfl,
      tf.dir hc hb hosc hker hcard hKp hKpc hn he0.le he1 he2 hκ hballΛ hp hp1 hF₁ hφψ,
      tb.dir hc hb hosc hker hcard hKp hKpc hn he0.le he1 he2 hκ hballΛ hp hp1 hF₂ hφψ',
      hh, hh1, fun base _ => ⟨(hφψ base).start, (hφψ' base).start, (hφψ base).stop,
        (hφψ' base).stop⟩⟩
  · have h1 := bad_le hd (show 0 ≤ K₁ by linarith) hβ1
    have h2 : 0 ≤ goal₂ (k + 1) β := Real.rpow_nonneg hβ0.le _
    have h3 := Hg hδ i₀ F
    push_cast at h1
    exact (h3.trans h1).trans (mul_le_mul_of_nonneg_right hK₁c h2)

end HeisenbergDyson
