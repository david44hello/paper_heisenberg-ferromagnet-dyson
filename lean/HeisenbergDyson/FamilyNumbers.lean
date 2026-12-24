-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.GoodEvent
public import HeisenbergDyson.ScalarSingle

@[expose] public section

/-!
# The numbers of the family of one slot

For a large inverse temperature `β` a period has `m = 2 ^ k` blocks of the length `T`, with
`β ^ ε ≤ T ≤ 2 β ^ ε`. All other numbers are multiples of `T` or of the radius of the cutoff.
-/

noncomputable section
open scoped Classical BigOperators
open Filter OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

private lemma eps_pos (hd : 3 ≤ d) : 0 < deltaExp d := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold deltaExp
  positivity

private lemma mul_eps (hd : 3 ≤ d) : (d : ℝ) * deltaExp d = 1 / 100 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold deltaExp
  field_simp

private lemma eps_le (hd : 3 ≤ d) : deltaExp d ≤ 1 / 300 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [mul_eps hd, eps_pos hd]

private lemma ev_rpow {e₁ e₂ : ℝ} (h : e₁ < e₂) (X : ℝ) :
    ∀ᶠ β : ℝ in atTop, X * β ^ e₁ ≤ β ^ e₂ := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop X,
    eventually_gt_atTop 0] with β hX hβ
  calc X * β ^ e₁ ≤ β ^ (e₂ - e₁) * β ^ e₁ :=
        mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hβ.le _)
    _ = β ^ e₂ := by rw [← Real.rpow_add hβ]; congr 1; ring

/-! ### A large inverse temperature -/

/-- **What a large inverse temperature gives**, with one large constant `X`. -/
structure Big (d : ℕ) (X β T : ℝ) (m : ℕ) : Prop where
  β_ge : 1 ≤ β
  β_big : X ≤ β
  T_ge : β ^ deltaExp d ≤ T
  T_le : T ≤ 2 * β ^ deltaExp d
  T_big : X ≤ T
  length : (m : ℝ) * T = β
  pow : ∃ k : ℕ, 3 ≤ k ∧ m = 2 ^ k
  lin : X * β ≤ cutR d β
  sq : X * T ^ 2 ≤ β
  seven : 8 * cutR d β ≤ β ^ (7 / 4 : ℝ)
  exp_one : Real.exp (-T) * (X * T) ≤ 1
  exp_pow : Real.exp (-T) ≤ β ^ (-(10 * (d : ℝ)))

private lemma exp_one_ev (X : ℝ) : ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → Real.exp (-T) * (X * T) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul X
  rw [mul_zero] at h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h.eventually_le_const one_pos)
  refine ⟨T₀, fun T hT => ?_⟩
  have := hT₀ T hT
  rw [pow_one] at this
  linarith

private lemma exp_pow_ev (hd : 3 ≤ d) : ∀ᶠ β : ℝ in atTop, ∀ T, β ^ deltaExp d ≤ T →
    Real.exp (-T) ≤ β ^ (-(10 * (d : ℝ))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  filter_upwards [(isLittleO_log_rpow_atTop (eps_pos hd)).bound
    (show (0 : ℝ) < 1 / (10 * d) by positivity), eventually_ge_atTop 1] with β hlog hβ T hT
  have hβ0 : 0 < β := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hβ), Real.norm_of_nonneg (Real.rpow_nonneg hβ0.le _),
    one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlog
  rw [Real.rpow_def_of_pos hβ0]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma exists_blocks {β e : ℝ} (hβ : 1 ≤ β) (h16 : 16 ≤ β ^ (1 - e)) :
    ∃ (k m : ℕ) (T : ℝ), 3 ≤ k ∧ m = 2 ^ k ∧ (m : ℝ) * T = β ∧ β ^ e ≤ T ∧ T ≤ 2 * β ^ e := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (show 1 ≤ β ^ (1 - e) by linarith)
    (show (1 : ℝ) < 2 by norm_num)
  have hk3 : 3 ≤ k := by
    by_contra hk
    have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsplit : β ^ (1 - e) * β ^ e = β := by
    rw [← Real.rpow_add hβ0, sub_add_cancel, Real.rpow_one]
  have he : 0 < β ^ e := Real.rpow_pos_of_pos hβ0 _
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨k, 2 ^ k, β / 2 ^ k, hk3, rfl, ?_, ?_, ?_⟩
  · push_cast
    field_simp
  · rw [le_div_iff₀ h2k]
    calc β ^ e * 2 ^ k ≤ β ^ e * β ^ (1 - e) := mul_le_mul_of_nonneg_left hk1 he.le
      _ = β := by rw [mul_comm, hsplit]
  · rw [div_le_iff₀ h2k]
    calc β = β ^ (1 - e) * β ^ e := hsplit.symm
      _ ≤ 2 ^ (k + 1) * β ^ e := mul_le_mul_of_nonneg_right hk2.le he.le
      _ = 2 * β ^ e * 2 ^ k := by rw [pow_succ]; ring

/-- For every large `β` there are blocks with these properties. -/
theorem exists_big (hd : 3 ≤ d) (X : ℝ) (hX : 0 ≤ X) : ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∃ (m : ℕ) (T : ℝ), Big d X β T m := by
  have he := eps_pos hd
  have he' := eps_le hd
  obtain ⟨T₀, hT₀⟩ := exp_one_ev X
  have key : ∀ᶠ β : ℝ in atTop, ∃ (m : ℕ) (T : ℝ), Big d X β T m := by
    filter_upwards [eventually_ge_atTop (max 1 X), exp_pow_ev hd,
      (tendsto_rpow_atTop he).eventually_ge_atTop (max X T₀),
      (tendsto_rpow_atTop (show 0 < 1 - deltaExp d by linarith)).eventually_ge_atTop 16,
      ev_rpow (show (1 : ℝ) < 3 / 2 + deltaExp d / 4 by linarith) X,
      ev_rpow (show 2 * deltaExp d < 1 by linarith) (4 * X),
      ev_rpow (show 3 / 2 + deltaExp d / 4 < 7 / 4 by linarith) 8]
      with β h1 h2 h3 h4 h5 h6 h7
    have hβ : 1 ≤ β := (le_max_left _ _).trans h1
    have hβ0 : 0 < β := by linarith
    obtain ⟨k, m, T, hk, hm, hl, hT1, hT2⟩ := exists_blocks hβ h4
    rw [Real.rpow_one] at h5 h6
    refine ⟨m, T, hβ, (le_max_right _ _).trans h1, hT1, hT2, ((le_max_left _ _).trans h3).trans hT1,
      hl, ⟨k, hk, hm⟩, h5, ?_, h7, hT₀ T (((le_max_right _ _).trans h3).trans hT1), h2 T hT1⟩
    have hT0 : 0 ≤ T := (Real.rpow_nonneg hβ0.le _).trans hT1
    calc X * T ^ 2 ≤ X * (2 * β ^ deltaExp d) ^ 2 := by gcongr
      _ = 4 * X * β ^ (2 * deltaExp d) := by
          rw [mul_pow, ← Real.rpow_natCast (β ^ deltaExp d), ← Real.rpow_mul hβ0.le,
            Nat.cast_ofNat, mul_comm (deltaExp d) 2]
          ring
      _ ≤ β := h6
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp key
  exact ⟨max 1 β₀, le_max_left _ _, fun β hβ => hβ₀ β ((le_max_right _ _).trans hβ)⟩

/-- The bad pictures are negligible. -/
theorem bad_le (hd : 3 ≤ d) {K β : ℝ} (hK : 0 ≤ K) (hβ : 1 ≤ β) :
    (8 * cutR d β) ^ d * β ^ (1 + (d : ℝ) / 20 - (d : ℝ) ^ 2) +
      K * (8 * cutR d β) ^ (1 - 4 * (d : ℝ)) ≤ (8 ^ d + K) * goal₂ d β := by
  have hβ0 : 0 < β := by linarith
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he := eps_pos hd
  have he' := eps_le hd
  have hme := mul_eps hd
  have hR : β ≤ 8 * cutR d β := by
    have h1 : β ≤ cutR d β := by
      calc β = β ^ (1 : ℝ) := (Real.rpow_one β).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
    linarith
  have h1 : (8 * cutR d β) ^ d * β ^ (1 + (d : ℝ) / 20 - (d : ℝ) ^ 2) ≤ 8 ^ d * goal₂ d β := by
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [cutR, goal₂, ← Real.rpow_natCast (β ^ _), ← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]
    refine Real.rpow_le_rpow_of_exponent_le hβ ?_
    nlinarith
  have h2 : (8 * cutR d β) ^ (1 - 4 * (d : ℝ)) ≤ goal₂ d β :=
    (Real.rpow_le_rpow_of_nonpos hβ0 hR (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hβ (by linarith))
  calc _ ≤ 8 ^ d * goal₂ d β + K * goal₂ d β := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hK)
    _ = _ := by ring

/-! ### The numbers -/

/-- **The numbers of one direction** for blocks of the length `T`. -/
def famNums (C : FiniteRangeCoupling d) (Ko cA cR cρ : ℕ) (w₀ KC Ck b₂ β T e : ℝ) (m Q n : ℕ) :
    Nums where
  Ko := Ko
  Q := Q
  n := n
  m := m
  A := cA * ⌈T⌉₊
  M := (4 * d + 12) * (cA * ⌈T⌉₊)
  N := 2 * (m * n)
  S := 8 * cutR d β
  S' := 8 * cutR d β + C.range * ((4 * d + 12) * (cA * ⌈T⌉₊) : ℕ)
  R₁ := cR * (cA * ⌈T⌉₊ : ℕ)
  D₀ := T ^ (3 / 4 : ℝ)
  Rs := cutR d β + C.range
  ρ := cρ * T
  δ := C.wSite * T / n
  ε := e
  κ := C.wSite * T / n * b₂
  w₀ := w₀
  KC := KC
  η := 5 * T ^ (-(1 / 4 : ℝ))
  ϱ := cutR d β
  Ck := Ck

/-- **The choice of the constants.** `X` is larger than all that depend on the others, `c` bounds the
relations between the numbers. -/
structure Choice (C : FiniteRangeCoupling d) (Ko cA cR cρ : ℕ) (w₀ KC Ck b₂ Kv G c X : ℝ) :
    Prop where
  dim : 3 ≤ d
  range_pos : 1 ≤ C.range
  wSite_pos : 0 < C.wSite
  cA_pos : 1 ≤ cA
  cA_ge : 24 * C.wSite * b₂ ≤ cA
  cR_ge : 2 * (C.range * (4 * d + 12) + Ko + C.range) ≤ cR
  cρ_eq : cρ = C.range * (4 * d + 12) * (2 * cA + 2) + 2
  w₀_pos : 0 < w₀
  KC_pos : 0 < KC
  Ck_nonneg : 0 ≤ Ck
  b₂_nonneg : 0 ≤ b₂
  Kv_nonneg : 0 ≤ Kv
  G_nonneg : 0 ≤ G
  c_ge : 1 ≤ c
  c_steps : 2 * cA * (1 + (C.range : ℝ)) ≤ c
  c_walk : (C.range : ℝ) * (4 * d + 12) * (2 * cA) ≤ c
  c_KP : (Ko : ℝ) * ((C.range : ℝ) * (4 * d + 12) * (2 * cA) + 1) * (2 * d) * w₀⁻¹ ≤ c
  c_KC : KC ≤ c
  c_KC' : KC * (1 + 4 * d) ^ ((d : ℝ) - 2) ≤ c
  c_G : G ≤ c
  c_Kc : Kv * (cR * (2 * cA)) ^ d + 1 ≤ c
  c_eight : 8 ≤ c
  c_Ck : Ck ≤ c
  c_ρ : (cρ : ℝ) ≤ c
  c_round : 2 / C.wSite ≤ c
  c_w : C.wSite ≤ c
  X_T : 625 ≤ X
  X_steps : 2 * cA * (1 + (C.range : ℝ)) ≤ X
  X_walk : 4 * ((C.range : ℝ) * (4 * d + 12) * (2 * cA)) ≤ X
  X_range : (C.range : ℝ) ≤ X
  X_ρ : (cρ : ℝ) ^ 2 ≤ X

section Numbers

variable {C : FiniteRangeCoupling d} {Ko cA cR cρ : ℕ} {w₀ KC Ck b₂ Kv G c X : ℝ}
  (hc : Choice C Ko cA cR cρ w₀ KC Ck b₂ Kv G c X) {β T : ℝ} {m : ℕ} (hb : Big d X β T m)

include hc hb

lemma Big.T_one : 1 ≤ T := by linarith [hc.X_T, hb.T_big]

lemma Big.A_ge : T ≤ ((cA * ⌈T⌉₊ : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ cA := by exact_mod_cast hc.cA_pos
  push_cast
  calc T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    _ ≤ cA * (⌈T⌉₊ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1

lemma Big.A_le : ((cA * ⌈T⌉₊ : ℕ) : ℝ) ≤ 2 * cA * T := by
  have hT := hb.T_one hc
  have h1 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith)]
  push_cast
  calc (cA : ℝ) * (⌈T⌉₊ : ℝ) ≤ cA * (2 * T) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

lemma Big.walk_le : (C.range : ℝ) * (((4 * d + 12) * (cA * ⌈T⌉₊) : ℕ) : ℝ) ≤
    (C.range : ℝ) * (4 * d + 12) * (2 * cA) * T := by
  have h := mul_le_mul_of_nonneg_left (hb.A_le hc)
    (show (0 : ℝ) ≤ (C.range : ℝ) * (4 * d + 12) by positivity)
  push_cast at h ⊢
  linarith

lemma Big.β_le_cut : β ≤ cutR d β := by
  have := hb.lin
  have h1 := hc.X_T
  nlinarith [hb.β_ge]

lemma Big.T_le_β : T ≤ β := by
  obtain ⟨k, -, hk⟩ := hb.pow
  have hm : (1 : ℝ) ≤ m := by rw [hk]; push_cast; exact one_le_pow₀ (by norm_num)
  rw [← hb.length]
  exact le_mul_of_one_le_left (by linarith [hb.T_one hc]) hm

/-- **The mass that a walk may carry away** is smaller than every power. -/
lemma Big.leak_le {n : ℕ} (hn : 0 < n) : leak d (cA * ⌈T⌉₊) ((4 * d + 12) * (cA * ⌈T⌉₊)) n
    (C.wSite * T / n * b₂) ≤ Real.exp (-T) := by
  have hT := hb.T_one hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA := hb.A_ge hc
  have h1 : C.wSite * T / n * b₂ * (2 * n + 1) ≤ 3 * (C.wSite * b₂ * T) := by
    have h2 : C.wSite * T / n * b₂ * (2 * n + 1) = C.wSite * b₂ * T * ((2 * n + 1) / n) := by
      field_simp
    have h3 : (2 * (n : ℝ) + 1) / n ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 0 ≤ C.wSite * b₂ * T :=
      mul_nonneg (mul_nonneg hc.wSite_pos.le hc.b₂_nonneg) (by linarith)
    rw [h2]
    nlinarith
  have h5 : 24 * C.wSite * b₂ * T ≤ ((cA * ⌈T⌉₊ : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul hc.cA_ge (Nat.le_ceil T) (by linarith) (Nat.cast_nonneg _)
  unfold leak
  refine Real.exp_le_exp.mpr ?_
  rw [Nat.cast_mul (4 * d + 12)]
  push_cast at hA h5 ⊢
  nlinarith

/-- **The numerical fields of `Side`.** -/
structure NumSide (C : FiniteRangeCoupling d) (u : Nums) : Prop where
  ε_small : u.ε * u.δ * ((u.m + 1 : ℕ) * u.n) ≤ 1
  fits : (u.m + 2) * u.n ≤ u.N
  ϱ_ge : 1 ≤ u.ϱ
  net : 3 + u.D₀ + leak d u.A u.M u.n u.κ * (u.A * (1 + C.range)) ≤ u.η * (u.A * (1 + C.range))
  radius : C.range * ((u.A : ℝ) + 1) ≤ u.ρ
  reach : (C.range : ℝ) * u.M ≤ u.ρ
  large : u.Rs + C.range * (u.A + 1) ≤ u.S
  room : 2 * ((C.range * u.M : ℕ) + (u.Ko : ℝ) + C.range * u.A) ≤ u.R₁
  wide : 2 * d ≤ C.range * u.M

omit hc hb in
private lemma quarter {T : ℝ} (hT : 0 < T) : T ^ (-(1 / 4 : ℝ)) * T = T ^ (3 / 4 : ℝ) := by
  nth_rewrite 2 [← Real.rpow_one T]
  rw [← Real.rpow_add hT]
  norm_num

lemma Big.net_le {n : ℕ} (hn : 0 < n) : 3 + T ^ (3 / 4 : ℝ) +
    leak d (cA * ⌈T⌉₊) ((4 * d + 12) * (cA * ⌈T⌉₊)) n (C.wSite * T / n * b₂) *
      (((cA * ⌈T⌉₊ : ℕ) : ℝ) * (1 + C.range)) ≤
        5 * T ^ (-(1 / 4 : ℝ)) * (((cA * ⌈T⌉₊ : ℕ) : ℝ) * (1 + C.range)) := by
  have hT := hb.T_one hc
  have hA := hb.A_ge hc
  have hA' := hb.A_le hc
  have hr : (1 : ℝ) ≤ C.range := by exact_mod_cast hc.range_pos
  set A := ((cA * ⌈T⌉₊ : ℕ) : ℝ)
  have h1 : A * (1 + C.range) ≤ X * T := by
    calc A * (1 + C.range) ≤ 2 * cA * T * (1 + C.range) :=
          mul_le_mul_of_nonneg_right hA' (by linarith)
      _ = 2 * cA * (1 + (C.range : ℝ)) * T := by ring
      _ ≤ X * T := mul_le_mul_of_nonneg_right hc.X_steps (by linarith)
  have h2 : leak d (cA * ⌈T⌉₊) ((4 * d + 12) * (cA * ⌈T⌉₊)) n (C.wSite * T / n * b₂) *
      (A * (1 + C.range)) ≤ 1 :=
    (mul_le_mul (hb.leak_le hc hn) h1 (mul_nonneg (by linarith) (by linarith))
      (Real.exp_pos _).le).trans hb.exp_one
  have h3 : 1 ≤ T ^ (3 / 4 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have h4 : 5 * T ^ (-(1 / 4 : ℝ)) * (T * 2) ≤ 5 * T ^ (-(1 / 4 : ℝ)) * (A * (1 + C.range)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hA (by linarith) (by norm_num) (by linarith))
      (by positivity)
  have h5 := quarter (show 0 < T by linarith)
  have h6 : 5 * T ^ (-(1 / 4 : ℝ)) * (T * 2) = 10 * T ^ (3 / 4 : ℝ) := by rw [← h5]; ring
  linarith

theorem famNums_side {e : ℝ} (he' : e * (C.wSite * T * (m + 1)) ≤ 1) {n Q : ℕ}
    (hn : 0 < n) : NumSide C (famNums C Ko cA cR cρ w₀ KC Ck b₂ β T e m Q n) := by
  have hT := hb.T_one hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := hb.A_ge hc
  have hA' := hb.A_le hc
  have hw := hb.walk_le hc
  have hβ := hb.β_ge
  have hR := hb.β_le_cut hc
  have hTβ := hb.T_le_β hc
  have hr : (1 : ℝ) ≤ C.range := by exact_mod_cast hc.range_pos
  have hcA : (1 : ℝ) ≤ cA := by exact_mod_cast hc.cA_pos
  have hcρ : (cρ : ℝ) = C.range * (4 * d + 12) * (2 * cA + 2) + 2 := by
    rw [hc.cρ_eq]; push_cast; ring
  have hlin := hb.lin
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hXT : X * T ≤ X * β := mul_le_mul_of_nonneg_left hTβ (by linarith [hc.X_T])
  -- `rA (A + 1)` is a multiple of `T`
  have hA1 : (C.range : ℝ) * (((cA * ⌈T⌉₊ : ℕ) : ℝ) + 1) ≤ C.range * (2 * cA + 1) * T := by
    calc (C.range : ℝ) * (((cA * ⌈T⌉₊ : ℕ) : ℝ) + 1) ≤ C.range * (2 * cA * T + T) := by gcongr
      _ = _ := by ring
  have hA2 : (C.range : ℝ) * (2 * cA + 1) ≤ C.range * (4 * d + 12) * (2 * cA) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  refine ⟨?_, ?_, ?_, hb.net_le hc hn, ?_, ?_, ?_, ?_, ?_⟩
  · change e * (C.wSite * T / n) * (((m + 1 : ℕ) : ℝ) * n) ≤ 1
    refine le_trans (le_of_eq ?_) he'
    push_cast
    field_simp
  · change (m + 2) * n ≤ 2 * (m * n)
    obtain ⟨k, hk, hm⟩ := hb.pow
    have : 2 ≤ m := by
      rw [hm]
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  · exact hβ.trans hR
  · change (C.range : ℝ) * (((cA * ⌈T⌉₊ : ℕ) : ℝ) + 1) ≤ cρ * T
    refine hA1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rw [hcρ]
    nlinarith
  · change (C.range : ℝ) * (((4 * d + 12) * (cA * ⌈T⌉₊) : ℕ) : ℝ) ≤ cρ * T
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rw [hcρ]
    nlinarith
  · change cutR d β + C.range + C.range * (((cA * ⌈T⌉₊ : ℕ) : ℝ) + 1) ≤ 8 * cutR d β
    have h1 : (C.range : ℝ) ≤ X * β := by
      have := hc.X_range
      have := hc.X_T
      nlinarith
    have h2 : (C.range : ℝ) * (2 * cA + 1) * T ≤ X * T :=
      mul_le_mul_of_nonneg_right (by linarith [hc.X_walk, show (0 : ℝ) ≤ C.range * (4 * d + 12) * (2 * cA) by positivity]) (by linarith)
    linarith
  · change 2 * (((C.range * ((4 * d + 12) * (cA * ⌈T⌉₊)) : ℕ) : ℝ) + (Ko : ℝ) +
      C.range * ((cA * ⌈T⌉₊ : ℕ) : ℝ)) ≤ cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ)
    have hcR : 2 * ((C.range : ℝ) * (4 * d + 12) + Ko + C.range) ≤ cR := by
      exact_mod_cast hc.cR_ge
    have hA3 : 1 ≤ ((cA * ⌈T⌉₊ : ℕ) : ℝ) := hT.trans hA
    have hKo : (0 : ℝ) ≤ Ko := Nat.cast_nonneg _
    set A := ((cA * ⌈T⌉₊ : ℕ) : ℝ) with hAdef
    have h1 : ((C.range * ((4 * d + 12) * (cA * ⌈T⌉₊)) : ℕ) : ℝ) = C.range * (4 * d + 12) * A := by
      rw [hAdef]; push_cast; ring
    rw [h1]
    calc _ ≤ 2 * ((C.range : ℝ) * (4 * d + 12) + Ko + C.range) * A := by nlinarith
      _ ≤ cR * A := mul_le_mul_of_nonneg_right hcR (by linarith)
  · change 2 * d ≤ C.range * ((4 * d + 12) * (cA * ⌈T⌉₊))
    have h1 : 1 ≤ cA * ⌈T⌉₊ := by exact_mod_cast hT.trans hA
    calc 2 * d ≤ 1 * ((4 * d + 12) * 1) := by omega
      _ ≤ _ := Nat.mul_le_mul hc.range_pos (Nat.mul_le_mul_left _ h1)

/-- **The relations between the numbers.** -/
theorem famNums_scale (e : ℝ) {n Q : ℕ} (hn : 0 < n) :
    Scale C (famNums C Ko cA cR cρ w₀ KC Ck b₂ β T e m Q n) (G * β ^ (-(d : ℝ) / 2))
      ⌈Kv * (cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ)) ^ d⌉₊ β T c := by
  have hT := hb.T_one hc
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := hb.A_ge hc
  have hA' := hb.A_le hc
  have hw := hb.walk_le hc
  have hβ := hb.β_ge
  have hR := hb.β_le_cut hc
  have hKo : (0 : ℝ) ≤ Ko := Nat.cast_nonneg _
  have hw₀ : 0 < w₀⁻¹ := inv_pos.mpr hc.w₀_pos
  have hpw : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hcρ : (1 : ℝ) ≤ cρ := by
    have : 1 ≤ cρ := by rw [hc.cρ_eq]; omega
    exact_mod_cast this
  refine ⟨hc.c_ge, hβ, hb.T_ge, hb.T_le, ?_, ⟨?_, ?_⟩, ⟨hc.KC_pos.le, hc.c_KC⟩, hc.c_KC',
    ⟨mul_nonneg hc.G_nonneg hpw, mul_le_mul_of_nonneg_right hc.c_G hpw⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl,
    ⟨hc.Ck_nonneg, hc.c_Ck⟩, ⟨?_, mul_le_mul_of_nonneg_right hc.c_ρ hT0.le⟩,
    (hb.leak_le hc hn).trans hb.exp_pow, ?_⟩
  · change ((cA * ⌈T⌉₊ : ℕ) : ℝ) * (1 + C.range) ≤ c * T
    calc _ ≤ 2 * cA * T * (1 + (C.range : ℝ)) := by gcongr
      _ = 2 * cA * (1 + (C.range : ℝ)) * T := by ring
      _ ≤ c * T := mul_le_mul_of_nonneg_right hc.c_steps hT0.le
  · change 0 ≤ (Ko : ℝ) * (((C.range * ((4 * d + 12) * (cA * ⌈T⌉₊)) : ℕ) : ℝ) + 1) *
      ((2 * d : ℕ) : ℝ) * w₀⁻¹
    positivity
  · change (Ko : ℝ) * (((C.range * ((4 * d + 12) * (cA * ⌈T⌉₊)) : ℕ) : ℝ) + 1) *
      ((2 * d : ℕ) : ℝ) * w₀⁻¹ ≤ c * T
    have h1 : ((C.range * ((4 * d + 12) * (cA * ⌈T⌉₊)) : ℕ) : ℝ) + 1 ≤
        ((C.range : ℝ) * (4 * d + 12) * (2 * cA) + 1) * T := by
      rw [Nat.cast_mul C.range]
      linarith
    have h2 : ((2 * d : ℕ) : ℝ) = 2 * d := by push_cast; ring
    rw [h2]
    calc _ ≤ (Ko : ℝ) * (((C.range : ℝ) * (4 * d + 12) * (2 * cA) + 1) * T) * (2 * d) * w₀⁻¹ := by
          gcongr
      _ = (Ko : ℝ) * ((C.range : ℝ) * (4 * d + 12) * (2 * cA) + 1) * (2 * d) * w₀⁻¹ * T := by ring
      _ ≤ c * T := mul_le_mul_of_nonneg_right hc.c_KP hT0.le
  · have h1 : 0 ≤ Kv * (cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ)) ^ d :=
      mul_nonneg hc.Kv_nonneg (by positivity)
    calc _ ≤ Kv * (cR * ((cA * ⌈T⌉₊ : ℕ) : ℝ)) ^ d + 1 := (Nat.ceil_lt_add_one h1).le
      _ ≤ Kv * (cR * (2 * cA * T)) ^ d + T ^ d := by
          have := hc.Kv_nonneg
          gcongr
          exact one_le_pow₀ hT
      _ = (Kv * (cR * (2 * cA)) ^ d + 1) * T ^ d := by rw [← mul_assoc, mul_pow _ T]; ring
      _ ≤ c * T ^ d := mul_le_mul_of_nonneg_right hc.c_Kc (by positivity)
  · change 0 ≤ 5 * T ^ (-(1 / 4 : ℝ))
    positivity
  · change 5 * T ^ (-(1 / 4 : ℝ)) ≤ c * T ^ (-(1 / 4 : ℝ))
    exact mul_le_mul_of_nonneg_right (by linarith [hc.c_eight]) (by positivity)
  · change 1 ≤ 8 * cutR d β
    linarith
  · change 8 * cutR d β ≤ c * cutR d β
    exact mul_le_mul_of_nonneg_right hc.c_eight (by linarith)
  · change 1 ≤ cρ * T
    nlinarith
  · change c⁻¹ * T ≤ C.wSite * T / n * (n / 2)
    have hc0 : 0 < c := by linarith [hc.c_ge]
    have h1 : c⁻¹ ≤ C.wSite / 2 := by
      rw [inv_le_comm₀ hc0 (by linarith [hc.wSite_pos]), inv_div]
      exact hc.c_round
    calc c⁻¹ * T ≤ C.wSite / 2 * T := mul_le_mul_of_nonneg_right h1 hT0.le
      _ = _ := by field_simp

/-- The other relations. -/
theorem famNums_rest (e : ℝ) {n Q : ℕ} (hn : 0 < n)
    (u : Nums) (hu : u = famNums C Ko cA cR cρ w₀ KC Ck b₂ β T e m Q n) :
    u.η ≤ 1 ∧ T ≤ u.ρ ∧ 2 * (C.range : ℝ) ≤ u.ρ ∧ u.ρ ^ 2 ≤ β ∧ (C.range : ℝ) * u.M ≤ c * T ∧
      u.δ * u.n ≤ c * T ∧ u.Rs ≤ 2 * cutR d β ∧
        u.Rs + 2 * ((u.m + 2) * (C.range * u.M)) ≤ u.S := by
  subst hu
  have hT := hb.T_one hc
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw := hb.walk_le hc
  have hβ := hb.β_ge
  have hr : (1 : ℝ) ≤ C.range := by exact_mod_cast hc.range_pos
  have hlin := hb.lin
  have hX := hc.X_T
  have hcρ : (cρ : ℝ) = C.range * (4 * d + 12) * (2 * cA + 2) + 2 := by
    rw [hc.cρ_eq]; push_cast; ring
  have hY : (0 : ℝ) ≤ C.range * (4 * d + 12) * (2 * cA) := by positivity
  have hrR : (C.range : ℝ) ≤ cutR d β := by
    have := hc.X_range
    nlinarith
  have hm8 : (2 : ℝ) ≤ m := by
    obtain ⟨k, hk, hm⟩ := hb.pow
    rw [hm]
    push_cast
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 5 * T ^ (-(1 / 4 : ℝ)) ≤ 1
    have h1 : T ^ (-(1 / 4 : ℝ)) ≤ (625 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (hX.trans hb.T_big) (by norm_num)
    have h2 : (625 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 5 := by
      rw [show (625 : ℝ) = 5 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  · change T ≤ cρ * T
    rw [hcρ]
    nlinarith [show (0 : ℝ) ≤ C.range * (4 * d + 12) * (2 * cA + 2) by positivity]
  · change 2 * (C.range : ℝ) ≤ cρ * T
    have h1 : 2 * (C.range : ℝ) ≤ cρ := by
      rw [hcρ]
      have : (0 : ℝ) ≤ C.range * (4 * d + 12) * (2 * cA) := hY
      have h2 : (0 : ℝ) ≤ C.range * d := by positivity
      nlinarith
    nlinarith
  · change (cρ * T) ^ 2 ≤ β
    calc (cρ * T) ^ 2 = (cρ : ℝ) ^ 2 * T ^ 2 := by ring
      _ ≤ X * T ^ 2 := mul_le_mul_of_nonneg_right hc.X_ρ (by positivity)
      _ ≤ β := hb.sq
  · exact hw.trans (mul_le_mul_of_nonneg_right hc.c_walk hT0.le)
  · change C.wSite * T / n * n ≤ c * T
    rw [div_mul_cancel₀ _ hn0.ne']
    exact mul_le_mul_of_nonneg_right hc.c_w hT0.le
  · change cutR d β + C.range ≤ 2 * cutR d β
    linarith
  · change cutR d β + C.range + 2 * (((m : ℝ) + 2) *
      (C.range * (((4 * d + 12) * (cA * ⌈T⌉₊) : ℕ) : ℝ))) ≤ 8 * cutR d β
    have h1 : ((m : ℝ) + 2) * (C.range * (((4 * d + 12) * (cA * ⌈T⌉₊) : ℕ) : ℝ)) ≤
        2 * m * ((C.range : ℝ) * (4 * d + 12) * (2 * cA) * T) :=
      mul_le_mul (by linarith) hw (by positivity) (by positivity)
    have h2 : 2 * m * ((C.range : ℝ) * (4 * d + 12) * (2 * cA) * T) =
        2 * ((C.range : ℝ) * (4 * d + 12) * (2 * cA)) * β := by rw [← hb.length]; ring
    have h3 : 4 * ((C.range : ℝ) * (4 * d + 12) * (2 * cA)) * β ≤ X * β :=
      mul_le_mul_of_nonneg_right hc.X_walk (by linarith)
    linarith

end Numbers

end HeisenbergDyson
