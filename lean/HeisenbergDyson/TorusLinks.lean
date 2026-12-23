-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TorusTurn

/-!
# Linked holes

The walk changes to another line at a contact with a probability proportional to the duration of the
contact. So the values of a function at two linked holes differ by at most the energy at these two holes,
and a set of holes that is closed under links is closed for the walk.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Field
open private finRotate_pow pin_not_exposed from HeisenbergDyson.FieldIdentity

private lemma tick_eq_run {N : ℕ} (t₀ : Fin (N + 1)) (l : ℕ) :
    HeisenbergDyson.tick t₀ l = OAI.Heisenberg.Schedule.run t₀ l :=
  finRotate_pow t₀ l

private lemma not_exposed_of_mem {V : Type} {N : ℕ}
    (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool)
    {x : Fin (N + 1) × V} (hx : x ∈ P) :
    x ∉ OAI.Heisenberg.Cycle.MissingSet
      (OAI.Heisenberg.Exposure.layerHistory (finRotate (N + 1))
        (fun t => Equiv.swap (a t) (b t)) base) P :=
  pin_not_exposed a b P base hx

end HeisenbergDyson.Field

namespace HeisenbergDyson.Torus.TorusRound

section EnvHelpers

private lemma decidableEq_eq {α : Type*} (d₁ d₂ : DecidableEq α) : d₁ = d₂ := by
  funext a b
  cases d₁ a b with
  | isFalse h1 =>
    cases d₂ a b with
    | isFalse h2 => rfl
    | isTrue h2 => exact (h1 h2).elim
  | isTrue h1 =>
    cases d₂ a b with
    | isFalse h2 => exact (h2 h1).elim
    | isTrue h2 => rfl

private lemma pow_le_pow_of_le_one' {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : ℕ}
    (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ]
    exact le_trans (mul_le_of_le_one_right (pow_nonneg ha0 _) ha1) ih

private lemma exists_step_ne {α : Type*} (f : ℕ → α) {a b : ℕ} (hab : a ≤ b)
    (hne : f a ≠ f b) : ∃ m, a ≤ m ∧ m < b ∧ f (m + 1) ≠ f m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact (hne rfl).elim
  | succ d ih =>
    by_cases h : f (a + d + 1) = f (a + d)
    · obtain ⟨m, hm1, hm2, hm3⟩ := ih (by rw [← h]; exact hne)
      exact ⟨m, hm1, by omega, hm3⟩
    · exact ⟨a + d, by omega, by omega, h⟩

private lemma sum_range_mul (r Q : ℕ) (φ : ℕ → ℝ) :
    ∑ l ∈ Finset.range (r * Q), φ l =
      ∑ m ∈ Finset.range r, ∑ j ∈ Finset.range Q, φ (m * Q + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sq_sub_le_two_mul_add (a b c : ℝ) :
    (a - b) ^ 2 ≤ 2 * ((a - c) ^ 2 + (b - c) ^ 2) := by
  nlinarith [sq_nonneg ((a - c) + (b - c))]

private lemma div_mul_cancel_aux (κ κ₂ α s : ℝ) (hα : α ≠ 0) :
    κ / α * (κ₂ * α * s) = κ * κ₂ * s := by
  rw [div_eq_mul_inv]
  calc κ * α⁻¹ * (κ₂ * α * s) = κ * κ₂ * (α * α⁻¹) * s := by ring
    _ = κ * κ₂ * s := by rw [mul_inv_cancel₀ hα, mul_one]

private lemma T_zero_self {V : Type} [Fintype V] (E : Env V) (j : ℕ) (x : V) :
    E.T j 0 x x = 1 := by
  rw [E.T_zero, Matrix.one_apply, if_pos rfl]

private lemma T_zero_of_ne {V : Type} [Fintype V] (E : Env V) (j : ℕ) {x y : V} (h : x ≠ y) :
    E.T j 0 x y = 0 := by
  rw [E.T_zero, Matrix.one_apply, if_neg h]

private def envSwap {V : Type} (E : Env V) (l : ℕ) (x : V) : V :=
  if x = E.a l then E.b l else if x = E.b l then E.a l else x

private lemma envSwap_a {V : Type} (E : Env V) (l : ℕ) : envSwap E l (E.a l) = E.b l := by
  simp [envSwap]

private lemma envSwap_b {V : Type} (E : Env V) (l : ℕ) : envSwap E l (E.b l) = E.a l := by
  simp [envSwap, (E.ne l).symm]

private lemma envSwap_of_ne {V : Type} (E : Env V) (l : ℕ) {x : V}
    (ha : x ≠ E.a l) (hb : x ≠ E.b l) : envSwap E l x = x := by
  simp [envSwap, ha, hb]

private lemma envSwap_self {V : Type} (E : Env V) (l : ℕ) (x : V) :
    envSwap E l (envSwap E l x) = x := by
  by_cases ha : x = E.a l
  · rw [ha, envSwap_a, envSwap_b]
  · by_cases hb : x = E.b l
    · rw [hb, envSwap_b, envSwap_a]
    · rw [envSwap_of_ne E l ha hb, envSwap_of_ne E l ha hb]

private lemma envSwap_eq_iff {V : Type} (E : Env V) (l : ℕ) (x y : V) :
    envSwap E l x = y ↔ x = envSwap E l y :=
  ⟨fun h => by rw [← h, envSwap_self], fun h => by rw [h, envSwap_self]⟩

private lemma swap_eq_envSwap {V : Type} (E : Env V) (l : ℕ) (x : V) :
    Equiv.swap (E.a l) (E.b l) x = envSwap E l x := by
  by_cases ha : x = E.a l
  · rw [ha, Equiv.swap_apply_left, envSwap_a]
  · by_cases hb : x = E.b l
    · rw [hb, Equiv.swap_apply_right, envSwap_b]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb, envSwap_of_ne E l ha hb]

private lemma move_eq {V : Type} (E : Env V) (l : ℕ) (x : V) :
    E.move l x = if E.coin l then envSwap E l x else x := by
  cases hc : E.coin l
  · simp [Env.move, hc]
  · simp [Env.move, hc, swap_eq_envSwap]

private lemma move_of_ne {V : Type} (E : Env V) (l : ℕ) {x : V}
    (ha : x ≠ E.a l) (hb : x ≠ E.b l) : E.move l x = x := by
  rw [move_eq, envSwap_of_ne E l ha hb, ite_self]

private lemma K_apply_of_mem {V : Type} [Fintype V] (E : Env V) (l : ℕ) {x y : V}
    (hy : y ∈ E.H l ∩ E.I) :
    E.K l x y =
      if x ∈ E.H (l + 1) ∩ E.I then
        if E.Mixed l then (if x = E.move l y then 1 else 0)
        else (if x = y then 1 - E.p l else 0) +
          (if envSwap E l x = y then E.p l else 0)
      else 0 := by
  let φ : ℕ → V → ℝ := fun m z => if m = l ∧ z = y then 1 else 0
  have hφ : ∀ z, z ∉ E.I → φ l z = 0 := by
    intro z hz
    have hzy : z ≠ y := fun h => hz (h ▸ hy.2)
    simp [φ, hzy]
  have hstep := congr_fun (E.layer_step φ l hφ) x
  have hcut_l : E.cut l (φ l) = fun z => if z = y then 1 else 0 := by
    funext z
    simp only [Env.cut, φ, true_and]
    by_cases hzy : z = y
    · subst hzy; simp [hy]
    · simp [hzy]
  have hmul : Matrix.mulVec (E.K l) (E.cut l (φ l)) x = E.K l x y := by
    rw [hcut_l, Matrix.mulVec, dotProduct]
    simp [mul_ite, Finset.sum_ite_eq']
  have hφ_next : φ (l + 1) x = 0 := by simp [φ]
  have hcut_next : E.cut (l + 1) (φ (l + 1)) x = 0 := by simp [Env.cut, hφ_next]
  rw [hmul, Pi.add_apply, Pi.add_apply, hcut_next, zero_add] at hstep
  rw [hstep]
  simp only [Env.source, Env.defect, Env.cut, Source.freeLayer, hφ_next, sub_zero, φ, true_and]
  by_cases hx : x ∈ E.H (l + 1) ∩ E.I
  · simp only [hx, true_and, ↓reduceIte, swap_eq_envSwap]
    by_cases hm : E.Mixed l
    · simp only [hm, ↓reduceIte]
      cases hc : E.coin l
      · simp only [Source.coin, Env.move, hc, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]
        split_ifs <;> ring
      · simp only [Source.coin, Env.move, hc, ↓reduceIte, swap_eq_envSwap, envSwap_eq_iff]
        split_ifs <;> ring
    · simp only [hm, ↓reduceIte, zero_add]
      split_ifs <;> ring
  · simp [hx]

private lemma K_eq_zero_of_not_mem {V : Type} [Fintype V] (E : Env V) (l : ℕ) {x y : V}
    (hy : y ∈ E.H l ∩ E.I) (hx : x ∉ E.H (l + 1) ∩ E.I) : E.K l x y = 0 := by
  rw [K_apply_of_mem E l hy, if_neg hx]

private lemma K_eq_zero_of_ne {V : Type} [Fintype V] (E : Env V) (l : ℕ) {x y : V}
    (hy : y ∈ E.H l ∩ E.I) (hxy : x ≠ y) (hsw : envSwap E l x ≠ y) : E.K l x y = 0 := by
  rw [K_apply_of_mem E l hy]
  by_cases hx : x ∈ E.H (l + 1) ∩ E.I
  · rw [if_pos hx]
    by_cases hMix : E.Mixed l
    · rw [if_pos hMix, if_neg]
      intro hmv
      rw [move_eq] at hmv
      cases hc : E.coin l
      · simp [hc] at hmv; exact hxy hmv
      · simp [hc] at hmv; exact hsw ((envSwap_eq_iff E l x y).mpr hmv)
    · rw [if_neg hMix, if_neg hxy, if_neg hsw, add_zero]
  · rw [if_neg hx]

private lemma K_self_of_ne_ab {V : Type} [Fintype V] (E : Env V) (l : ℕ) {x : V}
    (hx : x ∈ E.H l ∩ E.I) (hx1 : x ∈ E.H (l + 1) ∩ E.I)
    (ha : x ≠ E.a l) (hb : x ≠ E.b l) : E.K l x x = 1 := by
  rw [K_apply_of_mem E l hx, if_pos hx1]
  by_cases hMix : E.Mixed l
  · rw [if_pos hMix, move_of_ne E l ha hb, if_pos rfl]
  · rw [if_neg hMix, if_pos rfl, envSwap_of_ne E l ha hb, if_pos rfl]; ring

private lemma K_nonneg_of_mem {V : Type} [Fintype V] (E : Env V) (l : ℕ) {x y : V}
    (hy : y ∈ E.H l ∩ E.I) : 0 ≤ E.K l x y := by
  rw [K_apply_of_mem E l hy]
  have hp := E.unit l
  split_ifs <;> linarith

private lemma T_eq_zero_of_not_mem {V : Type} [Fintype V] (E : Env V) (j n : ℕ) {y z : V}
    (hz : z ∈ E.H j ∩ E.I) (hy : y ∉ E.H (j + n) ∩ E.I) : E.T j n y z = 0 := by
  induction n generalizing y with
  | zero =>
    rw [E.T_zero, Matrix.one_apply, if_neg]
    intro h; subst h; exact hy (by simpa using hz)
  | succ n ih =>
    rw [E.T_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w ∈ E.H (j + n) ∩ E.I
    · rw [K_eq_zero_of_not_mem E (j + n) hw (by simpa [Nat.add_assoc] using hy), zero_mul]
    · rw [ih hw, mul_zero]

private lemma T_nonneg_of_mem {V : Type} [Fintype V] (E : Env V) (j n : ℕ) {y z : V}
    (hz : z ∈ E.H j ∩ E.I) : 0 ≤ E.T j n y z := by
  induction n generalizing y with
  | zero =>
    rw [E.T_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [E.T_succ, Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro w _
    by_cases hw : w ∈ E.H (j + n) ∩ E.I
    · exact mul_nonneg (K_nonneg_of_mem E (j + n) hw) (ih (y := w))
    · rw [T_eq_zero_of_not_mem E j n hz hw, mul_zero]

private lemma mem_meshEnv_H_of_mem_P {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (P : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) (l : ℕ) {v : V} (hv : (tick t₀ l, v) ∈ P) :
    v ∈ (meshEnv a b hab p hp I t₀ P base).H l := by
  dsimp only [meshEnv]
  unfold holeCut
  exact Field.not_exposed_of_mem a b P base hv

end EnvHelpers

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ}
  {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} [NeZero L] {δ θ : ℝ}
  (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)

private lemma Q_pos : 0 < P.Q := by
  have := P.q_pos
  unfold Q
  omega

private lemma last_add_one (hr : 1 ≤ r) : P.last r + 1 = r * P.Q := by
  have hpos : 0 < r * P.Q := Nat.mul_pos (by omega) P.Q_pos
  unfold last
  omega

private lemma bonds_add_cn (hr : 1 ≤ r) : P.bonds r + P.c + P.n = P.last r + 1 := by
  rw [P.last_add_one hr]
  unfold bonds Q
  cases r with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.succ_mul]
    omega

private lemma bonds_le_mul (hr : 1 ≤ r) : P.bonds r ≤ r * P.Q := by
  have h1 := P.bonds_add_cn hr
  rw [P.last_add_one hr] at h1
  omega

private lemma tick_zero_val {l : ℕ} (hl : l < P.last r + 1) :
    (tick (0 : Fin (P.last r + 1)) l).val = l := by
  rw [Field.tick_eq_run, OAI.Heisenberg.Schedule.run_val]
  simp [Nat.mod_eq_of_lt hl]

private lemma env_H_zero : (P.env r hp base).H 0 = P.holes r base := by
  simp only [env, meshEnv, tick, holes, pow_zero, Equiv.Perm.one_apply]
  refine congrArg (fun τ => holeCut (finRotate (P.last r + 1)) τ base
    (Field.outer (realSlots (k + 1) L B)) 0) ?_
  funext t
  exact congrArg (fun d => @Equiv.swap _ d (P.ma r t) (P.mb r t)) (decidableEq_eq _ _)

private lemma env_H_period : (P.env r hp base).H (P.last r + 1) = P.holes r base := by
  have h : tick (0 : Fin (P.last r + 1)) (P.last r + 1) = 0 := by
    have h1 := tick_period (0 : Fin (P.last r + 1)) 0
    rw [zero_add] at h1
    rw [h1]
    simp [tick]
  simp only [env, meshEnv, h, holes]
  refine congrArg (fun τ => holeCut (finRotate (P.last r + 1)) τ base
    (Field.outer (realSlots (k + 1) L B)) 0) ?_
  funext t
  exact congrArg (fun d => @Equiv.swap _ d (P.ma r t) (P.mb r t)) (decidableEq_eq _ _)

private lemma env_a_of_lt {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).a l = P.a (l % P.Q) := by
  simp [env, meshEnv, ma, P.tick_zero_val hl]

private lemma env_b_of_lt {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).b l = P.b (l % P.Q) := by
  simp [env, meshEnv, mb, P.tick_zero_val hl]

private lemma env_p_of_lt {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).p l = P.rate r δ θ ⟨l, hl⟩ := by
  have ht : tick (0 : Fin (P.last r + 1)) l = ⟨l, hl⟩ := Fin.ext (P.tick_zero_val hl)
  simp [env, meshEnv, ht]

private lemma env_p_fin (t : Fin (P.last r + 1)) :
    (P.env r hp base).p t.val = P.rate r δ θ t := by
  rw [P.env_p_of_lt hp base t.isLt]

private lemma turnMatrix_eq_T :
    Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base =
      (P.env r hp base).T 0 (P.last r + 1) := by
  unfold Field.turnMatrix Env.T
  congr 1
  funext l
  rw [zero_add, ← Field.tick_eq_run]
  exact (meshEnv_K (P.ma r) (P.mb r) (fun _ => P.ne _) (P.rate r δ θ) hp
    (realSlots (k + 1) L B) 0 (Field.outer (realSlots (k + 1) L B)) base l).symm

private lemma step_eq_T (i j : P.Hole r base) :
    P.step r δ θ base i j = (1 - θ)⁻¹ * (P.env r hp base).T 0 (P.last r + 1) j.1 i.1 := by
  simp [step, P.turnMatrix_eq_T hp base]

include hp in
private lemma energyAt_ge_term (hθ : 0 ≤ θ ∧ θ < 1)
    (u : P.Hole r base → ℝ) (i v : P.Hole r base) :
    P.step r δ θ base i v * (u i - u v) ^ 2 ≤ P.energyAt r δ θ base u i := by
  unfold energyAt
  refine Finset.single_le_sum (f := fun w => P.step r δ θ base i w * (u i - u w) ^ 2)
    (fun w _ => ?_) (Finset.mem_univ v)
  have hi_mem : i.1 ∈ (P.env r hp base).H 0 ∩ (P.env r hp base).I :=
    ⟨by rw [P.env_H_zero]; exact i.2.1, i.2.2⟩
  have hstep_nn : 0 ≤ P.step r δ θ base i w := by
    rw [P.step_eq_T hp base i w]
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (T_nonneg_of_mem (P.env r hp base) 0 (P.last r + 1) hi_mem)
  exact mul_nonneg hstep_nn (sq_nonneg _)

private lemma env_p_eq_zero_of_nonbond (hr : 1 ≤ r) {l : ℕ} (hl : l < P.bonds r)
    (hmod : ¬ l % P.Q < P.q) : (P.env r hp base).p l = 0 := by
  have hl_lt : l < P.last r + 1 := by have := P.bonds_add_cn hr; omega
  rw [P.env_p_of_lt hp base hl_lt, rate]
  have hdiv : l / P.Q < r - 1 := by
    have hdm := Nat.div_add_mod l P.Q
    by_contra hge
    have hge' : r - 1 ≤ l / P.Q := by omega
    have hmul : P.Q * (r - 1) ≤ P.Q * (l / P.Q) := Nat.mul_le_mul_left P.Q hge'
    rw [Nat.mul_comm P.Q (r - 1)] at hmul
    unfold bonds at hl
    omega
  simp [hmod, ne_of_lt hdiv]

private lemma env_p_le_half (hr : 1 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {l : ℕ}
    (hl : l < P.bonds r) : (P.env r hp base).p l ≤ 1 / 2 := by
  by_cases hmod : l % P.Q < P.q
  · have hl_lt : l < P.last r + 1 := by have := P.bonds_add_cn hr; omega
    rw [P.env_p_of_lt hp base hl_lt, rate, if_pos hmod]
    have hw0 := P.pattern.nonneg (l % P.Q) hmod
    have hw1 := P.pattern.le_one (l % P.Q) hmod
    nlinarith
  · rw [P.env_p_eq_zero_of_nonbond hp base hr hl hmod]
    norm_num

private lemma track_mem_real_le (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (i : P.Hole r base)
    {l : ℕ} (hl : l ≤ P.bonds r) : (P.env r hp base).line i.1 l ∈ (P.env r hp base).I := by
  cases l with
  | zero => exact i.2.2
  | succ l => exact (P.track_move hp base hr hs i (by omega)).2.1

private lemma track_round_two_values (hr : 1 ≤ r) (hs : P.Sane r δ θ base)
    (i : P.Hole r base) {m j : ℕ} (hm : m < r) (hj : j < P.q) :
    (P.env r hp base).line i.1 (m * P.Q + j) = (P.env r hp base).line i.1 (m * P.Q) ∨
    (P.env r hp base).line i.1 (m * P.Q + j) = (P.env r hp base).line i.1 (m * P.Q + P.q) := by
  by_contra h
  push_neg at h
  obtain ⟨h0, h1⟩ := h
  have hmul_le : m * P.Q ≤ (r - 1) * P.Q := Nat.mul_le_mul_right P.Q (by omega)
  have hQ_pos : 0 < P.Q := P.Q_pos
  have hq_le_Q : P.q ≤ P.Q := by unfold Q; omega
  obtain ⟨l₁, hl₁_lo, hl₁_hi, hne₁⟩ :=
    exists_step_ne ((P.env r hp base).line i.1) (Nat.le_add_right (m * P.Q) j) (Ne.symm h0)
  have hl₁_bonds : l₁ < P.bonds r := by unfold bonds; omega
  obtain ⟨t₁, ht₁_val, ht₁_mark, _⟩ := (P.track_move hp base hr hs i hl₁_bonds).2.2 hne₁
  obtain ⟨l₂, hl₂_lo, hl₂_hi, hne₂⟩ :=
    exists_step_ne ((P.env r hp base).line i.1) (Nat.add_le_add_left (le_of_lt hj) (m * P.Q)) h1
  have hl₂_bonds : l₂ < P.bonds r := by unfold bonds; omega
  obtain ⟨t₂, ht₂_val, ht₂_mark, _⟩ := (P.track_move hp base hr hs i hl₂_bonds).2.2 hne₂
  have hround₁ : P.round r t₁ = m := by
    unfold round
    rw [ht₁_val]
    have hsub : l₁ - m * P.Q < P.Q := by omega
    have heq : l₁ = P.Q * m + (l₁ - m * P.Q) := by rw [Nat.mul_comm P.Q m]; omega
    rw [heq, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hsub, Nat.add_zero]
  have hround₂ : P.round r t₂ = m := by
    unfold round
    rw [ht₂_val]
    have hsub : l₂ - m * P.Q < P.Q := by omega
    have heq : l₂ = P.Q * m + (l₂ - m * P.Q) := by rw [Nat.mul_comm P.Q m]; omega
    rw [heq, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hsub, Nat.add_zero]
  have ht_eq : t₁ = t₂ := hs.2 t₁ t₂ ht₁_mark ht₂_mark (by rw [hround₁, hround₂])
  have hl_eq : l₁ = l₂ := by rw [← ht₁_val, ← ht₂_val, ht_eq]
  omega

private lemma lineRate_le (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hδ0 : 0 ≤ δ)
    (i : P.Hole r base) :
    (P.env r hp base).lineRate i.1 (P.bonds r) ≤
      ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * (δ * r) := by
  set E := P.env r hp base
  let h_term : ℕ → ℝ := fun l =>
    if l % P.Q < P.q ∧ (P.a (l % P.Q) = E.line i.1 l ∨ P.b (l % P.Q) = E.line i.1 l) then
      δ / 2 else 0
  have h_term_nn : ∀ l, 0 ≤ h_term l := by
    intro l; simp only [h_term]; split_ifs <;> linarith
  have hstep1 : E.lineRate i.1 (P.bonds r) ≤ ∑ l ∈ Finset.range (P.bonds r), h_term l := by
    unfold Env.lineRate
    apply Finset.sum_le_sum
    intro l hl
    have hl_lt : l < P.bonds r := Finset.mem_range.mp hl
    by_cases hmod : l % P.Q < P.q
    · have hl_per : l < P.last r + 1 := by have := P.bonds_add_cn hr; omega
      have hp_le : E.p l ≤ δ / 2 := by
        rw [P.env_p_of_lt hp base hl_per, rate, if_pos hmod]
        have hw := P.pattern.le_one (l % P.Q) hmod
        nlinarith
      have ha := P.env_a_of_lt hp base hl_per
      have hb := P.env_b_of_lt hp base hl_per
      by_cases hc : ¬ E.Mixed l ∧ (E.line i.1 l = E.a l ∨ E.line i.1 l = E.b l)
      · rw [if_pos hc]
        have hcond : l % P.Q < P.q ∧
            (P.a (l % P.Q) = E.line i.1 l ∨ P.b (l % P.Q) = E.line i.1 l) := by
          refine ⟨hmod, ?_⟩
          rcases hc.2 with h | h
          · left; exact (h.trans ha).symm
          · right; exact (h.trans hb).symm
        simpa [h_term, hcond] using hp_le
      · rw [if_neg hc]; exact h_term_nn l
    · have hp0 : E.p l = 0 := P.env_p_eq_zero_of_nonbond hp base hr hl_lt hmod
      rw [hp0, ite_self]
      exact h_term_nn l
  have hstep2 : ∑ l ∈ Finset.range (P.bonds r), h_term l ≤
      ∑ l ∈ Finset.range (r * P.Q), h_term l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (P.bonds_le_mul hr))
      (fun l _ _ => h_term_nn l)
  have hstep3 : ∑ l ∈ Finset.range (r * P.Q), h_term l ≤
      ∑ _m ∈ Finset.range r, ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * δ := by
    rw [sum_range_mul]
    apply Finset.sum_le_sum
    intro m hm
    have hm_lt : m < r := Finset.mem_range.mp hm
    have hq_le_Q : P.q ≤ P.Q := by unfold Q; omega
    have hshrink : ∑ j ∈ Finset.range P.Q, h_term (m * P.Q + j) =
        ∑ j ∈ Finset.range P.q, h_term (m * P.Q + j) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hq_le_Q)
      intro j hjQ hjq
      have hj_lt : j < P.Q := Finset.mem_range.mp hjQ
      have hj_ge : ¬ j < P.q := fun h => hjq (Finset.mem_range.mpr h)
      have hmod_eq : (m * P.Q + j) % P.Q = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      simp [h_term, hmod_eq, hj_ge]
    rw [hshrink]
    let v₀ := E.line i.1 (m * P.Q)
    let v₁ := E.line i.1 (m * P.Q + P.q)
    have hsplit_j : ∑ j ∈ Finset.range P.q, h_term (m * P.Q + j) ≤
        (∑ j ∈ Finset.range P.q, if P.a j = v₀ ∨ P.b j = v₀ then δ / 2 else 0) +
        (∑ j ∈ Finset.range P.q, if P.a j = v₁ ∨ P.b j = v₁ then δ / 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have hj_lt : j < P.q := Finset.mem_range.mp hj
      have hmod_eq : (m * P.Q + j) % P.Q = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hj_lt hq_le_Q)]
      have htwo := P.track_round_two_values hp base hr hs i hm_lt hj_lt
      simp only [h_term, hmod_eq, hj_lt, true_and]
      dsimp only [v₀, v₁]
      rcases htwo with hv | hv
      · rw [hv]; split_ifs <;> linarith
      · rw [hv]; split_ifs <;> linarith
    have hdeg : ∀ v : TSlots (k + 1) L B,
        (∑ j ∈ Finset.range P.q, if P.a j = v ∨ P.b j = v then δ / 2 else 0) ≤
          ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * (δ / 2) := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hd : (((Finset.range P.q).filter fun j => P.a j = v ∨ P.b j = v).card : ℝ) ≤
          ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) :=
        Nat.cast_le.mpr (P.pattern.degree v)
      exact mul_le_mul_of_nonneg_right hd (by linarith)
    have hsum_deg := add_le_add (hdeg v₀) (hdeg v₁)
    have hring : ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * (δ / 2) +
        ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * (δ / 2) =
        ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * δ := by ring
    exact le_trans hsplit_j (hsum_deg.trans_eq hring)
  have hstep4 : (∑ _m ∈ Finset.range r,
      ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * δ) =
      ((2 * C.support.card * Fintype.card B : ℕ) : ℝ) * (δ * r) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  exact le_trans hstep1 (le_trans hstep2 (hstep3.trans_eq hstep4))

private lemma seam_layer_info (hr : 1 ≤ r) {m : ℕ} (hm : m < P.c) :
    P.bonds r + m < P.last r + 1 ∧
    (P.env r hp base).a (P.bonds r + m) = P.a (P.q + m) ∧
    (P.env r hp base).b (P.bonds r + m) = P.b (P.q + m) ∧
    (P.env r hp base).p (P.bonds r + m) = P.σ m := by
  have hl_lt : P.bonds r + m < P.last r + 1 := by have := P.bonds_add_cn hr; omega
  have hqm_lt : P.q + m < P.Q := by unfold Q; omega
  have hbm : P.bonds r + m = P.Q * (r - 1) + (P.q + m) := by
    unfold bonds; rw [Nat.mul_comm P.Q (r - 1)]; omega
  have hmod : (P.bonds r + m) % P.Q = P.q + m := by
    rw [hbm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqm_lt]
  have hdiv : (P.bonds r + m) / P.Q = r - 1 := by
    rw [hbm, Nat.mul_add_div P.Q_pos, Nat.div_eq_of_lt hqm_lt, Nat.add_zero]
  refine ⟨hl_lt, ?_, ?_, ?_⟩
  · rw [P.env_a_of_lt hp base hl_lt, hmod]
  · rw [P.env_b_of_lt hp base hl_lt, hmod]
  · rw [P.env_p_of_lt hp base hl_lt, rate]
    simp only [hmod, hdiv]
    have h1 : ¬ P.q + m < P.q := by omega
    have h2 : P.q + m < P.q + P.c := by omega
    simp [h1, h2]

private lemma seam_exists_ne_zero (hr : 1 ≤ r) {s : TSlots (k + 1) L B}
    (hs : s ∈ (P.env r hp base).H (P.bonds r) ∩ (P.env r hp base).I) (m : ℕ) (hm : m ≤ P.c) :
    ∃ v, (P.env r hp base).T (P.bonds r) m v s ≠ 0 := by
  set E := P.env r hp base
  induction m with
  | zero =>
    exact ⟨s, by rw [T_zero_self]; exact one_ne_zero⟩
  | succ m ih =>
    obtain ⟨y, hy_ne⟩ := ih (by omega)
    have hm_lt : m < P.c := by omega
    let l := P.bonds r + m
    have hinfo := P.seam_layer_info hp base hr hm_lt
    have hseam := P.seam m hm_lt
    have haI : E.a l ∈ E.I := by rw [hinfo.2.1]; exact hseam.2.1
    have hbI : E.b l ∈ E.I := by rw [hinfo.2.2.1]; exact hseam.2.2.1
    have hy_mem : y ∈ E.H l ∩ E.I := by
      by_contra h; exact hy_ne (T_eq_zero_of_not_mem E (P.bonds r) m hs h)
    have hy_pos : 0 < E.T (P.bonds r) m y s :=
      lt_of_le_of_ne (T_nonneg_of_mem E (P.bonds r) m hs) hy_ne.symm
    have hswI : ∀ z ∈ E.I, envSwap E l z ∈ E.I := by
      intro z hz
      by_cases h1 : z = E.a l
      · rw [h1, envSwap_a]; exact hbI
      · by_cases h2 : z = E.b l
        · rw [h2, envSwap_b]; exact haI
        · rw [envSwap_of_ne E l h1 h2]; exact hz
    have hstep_pos : ∃ x, 0 < E.K l x y := by
      by_cases hMix : E.Mixed l
      · refine ⟨E.move l y, ?_⟩
        have hxH : E.move l y ∈ E.H (l + 1) := by
          rw [E.mem_next, E.move_move]; exact hy_mem.1
        have hxI : E.move l y ∈ E.I := by
          rw [move_eq]
          split_ifs
          · exact hswI y hy_mem.2
          · exact hy_mem.2
        rw [K_apply_of_mem E l hy_mem, if_pos ⟨hxH, hxI⟩, if_pos hMix, if_pos rfl]
        norm_num
      · have hiff : E.a l ∈ E.H l ↔ E.b l ∈ E.H l := not_not.mp hMix
        have hswH : envSwap E l y ∈ E.H l := by
          by_cases h1 : y = E.a l
          · rw [h1, envSwap_a]; exact hiff.mp (h1 ▸ hy_mem.1)
          · by_cases h2 : y = E.b l
            · rw [h2, envSwap_b]; exact hiff.mpr (h2 ▸ hy_mem.1)
            · rw [envSwap_of_ne E l h1 h2]; exact hy_mem.1
        have hy_next : y ∈ E.H (l + 1) := by
          rw [E.mem_next, move_eq]
          split_ifs
          · exact hswH
          · exact hy_mem.1
        have hsw_next : envSwap E l y ∈ E.H (l + 1) := by
          rw [E.mem_next, move_eq]
          split_ifs
          · rw [envSwap_self]; exact hy_mem.1
          · exact hswH
        have hpu := E.unit l
        by_cases hp1 : E.p l = 1
        · refine ⟨envSwap E l y, ?_⟩
          rw [K_apply_of_mem E l hy_mem, if_pos ⟨hsw_next, hswI y hy_mem.2⟩, if_neg hMix,
            envSwap_self, if_pos rfl, hp1]
          split_ifs <;> norm_num
        · refine ⟨y, ?_⟩
          rw [K_apply_of_mem E l hy_mem, if_pos ⟨hy_next, hy_mem.2⟩, if_neg hMix, if_pos rfl]
          split_ifs <;> linarith [lt_of_le_of_ne hpu.2 hp1]
    obtain ⟨x, hx_pos⟩ := hstep_pos
    refine ⟨x, ne_of_gt ?_⟩
    rw [E.T_succ, Matrix.mul_apply]
    have hterm : 0 < E.K (P.bonds r + m) x y * E.T (P.bonds r) m y s := mul_pos hx_pos hy_pos
    refine lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun w => E.K (P.bonds r + m) x w * E.T (P.bonds r) m w s)
        (fun w _ => ?_) (Finset.mem_univ y))
    by_cases hw : w ∈ E.H (P.bonds r + m) ∩ E.I
    · exact mul_nonneg (K_nonneg_of_mem E (P.bonds r + m) hw) (T_nonneg_of_mem E (P.bonds r) m hs)
    · rw [T_eq_zero_of_not_mem E (P.bonds r) m hs hw, mul_zero]

private lemma seam_lower_aux (hr : 1 ≤ r) (hc₀ : 0 < c₀) {s : TSlots (k + 1) L B}
    (hs : s ∈ (P.env r hp base).H (P.bonds r) ∩ (P.env r hp base).I) :
    ∀ m ≤ P.c, ∀ x, (P.env r hp base).T (P.bonds r) m x s ≠ 0 →
      x.1 = s.1 ∧
      (min c₀ 1) ^ (∑ j ∈ Finset.range m, if (P.a (P.q + j)).1 = s.1 then 1 else 0) ≤
        (P.env r hp base).T (P.bonds r) m x s := by
  set E := P.env r hp base
  intro m
  induction m with
  | zero =>
    intro _ x hx
    by_cases hxs : x = s
    · subst hxs; simp [T_zero_self]
    · exact (hx (T_zero_of_ne E (P.bonds r) hxs)).elim
  | succ m ih =>
    intro hm x hx
    have hm_lt : m < P.c := by omega
    let l := P.bonds r + m
    have hinfo := P.seam_layer_info hp base hr hm_lt
    have hseam := P.seam m hm_lt
    rw [E.T_succ, Matrix.mul_apply] at hx
    have hy_ex : ∃ y, E.K l x y * E.T (P.bonds r) m y s ≠ 0 := by
      by_contra h; push_neg at h; exact hx (Finset.sum_eq_zero fun y _ => h y)
    obtain ⟨y, hy_prod⟩ := hy_ex
    have hK_ne : E.K l x y ≠ 0 := left_ne_zero_of_mul hy_prod
    have hTy_ne : E.T (P.bonds r) m y s ≠ 0 := right_ne_zero_of_mul hy_prod
    obtain ⟨hy_site, hy_bound⟩ := ih (by omega) y hTy_ne
    have hy_mem : y ∈ E.H l ∩ E.I := by
      by_contra h; exact hTy_ne (T_eq_zero_of_not_mem E (P.bonds r) m hs h)
    have hx_mem : x ∈ E.H (l + 1) ∩ E.I := by
      by_contra h; exact hK_ne (K_eq_zero_of_not_mem E l hy_mem h)
    have hT_ge : E.K l x y * E.T (P.bonds r) m y s ≤ E.T (P.bonds r) (m + 1) x s := by
      rw [E.T_succ, Matrix.mul_apply]
      refine Finset.single_le_sum
        (f := fun w => E.K (P.bonds r + m) x w * E.T (P.bonds r) m w s)
        (fun w _ => ?_) (Finset.mem_univ y)
      by_cases hw : w ∈ E.H (P.bonds r + m) ∩ E.I
      · exact mul_nonneg (K_nonneg_of_mem E (P.bonds r + m) hw) (T_nonneg_of_mem E (P.bonds r) m hs)
      · rw [T_eq_zero_of_not_mem E (P.bonds r) m hs hw, mul_zero]
    have hc₀'_nn : 0 ≤ min c₀ 1 := le_min hc₀.le zero_le_one
    by_cases hsite : (P.a (P.q + m)).1 = s.1
    · have hx_site : x.1 = s.1 := by
        by_cases hxy : x = y
        · rw [hxy]; exact hy_site
        · have hsw_eq : envSwap E l x = y := by
            by_contra hne
            exact hK_ne (K_eq_zero_of_ne E l hy_mem hxy hne)
          by_cases hxa : x = E.a l
          · rw [hxa, hinfo.2.1]; exact hsite
          · by_cases hxb : x = E.b l
            · rw [hxb, hinfo.2.2.1, ← hseam.1]; exact hsite
            · rw [envSwap_of_ne E l hxa hxb] at hsw_eq
              exact (hxy hsw_eq).elim
      have hK_ge : min c₀ 1 ≤ E.K l x y := by
        rw [K_apply_of_mem E l hy_mem, if_pos hx_mem] at hK_ne ⊢
        by_cases hMix : E.Mixed l
        · rw [if_pos hMix] at hK_ne ⊢
          split_ifs at hK_ne ⊢
          · exact min_le_right c₀ 1
          · exact (hK_ne rfl).elim
        · rw [if_neg hMix, hinfo.2.2.2] at hK_ne ⊢
          rcases hseam.2.2.2 with hσ0 | ⟨hσ1, hσ2⟩
          · rw [hσ0] at hK_ne ⊢
            split_ifs at hK_ne ⊢
            · linarith [min_le_right c₀ 1]
            · linarith [min_le_right c₀ 1]
            · exact (hK_ne (by norm_num)).elim
            · exact (hK_ne (by norm_num)).elim
          · split_ifs at hK_ne ⊢
            · linarith [min_le_right c₀ 1]
            · linarith [min_le_left c₀ 1]
            · linarith [min_le_left c₀ 1]
            · exact (hK_ne (by norm_num)).elim
      refine ⟨hx_site, ?_⟩
      rw [Finset.sum_range_succ, if_pos hsite, pow_succ']
      exact le_trans (mul_le_mul hK_ge hy_bound (pow_nonneg hc₀'_nn _) (K_nonneg_of_mem E l hy_mem))
        hT_ge
    · have hya : y ≠ E.a l := fun h => hsite (by rw [← hinfo.2.1, ← h, hy_site])
      have hyb : y ≠ E.b l := fun h => hsite (by rw [hseam.1, ← hinfo.2.2.1, ← h, hy_site])
      have hsw_y : envSwap E l y = y := envSwap_of_ne E l hya hyb
      have hxy : x = y := by
        by_contra hne
        have hsw_ne : envSwap E l x ≠ y := fun h =>
          hne (by rw [← hsw_y, ← h, envSwap_self])
        exact hK_ne (K_eq_zero_of_ne E l hy_mem hne hsw_ne)
      subst hxy
      have hK1 : E.K l x x = 1 := K_self_of_ne_ab E l hy_mem hx_mem hya hyb
      refine ⟨hy_site, ?_⟩
      rw [Finset.sum_range_succ, if_neg hsite, Nat.add_zero]
      rw [hK1, one_mul] at hT_ge
      exact le_trans hy_bound hT_ge

private lemma seam_lower (hr : 1 ≤ r) (hc₀ : 0 < c₀) {s x : TSlots (k + 1) L B}
    (hs : s ∈ (P.env r hp base).H (P.bonds r) ∩ (P.env r hp base).I)
    (hx : (P.env r hp base).T (P.bonds r) P.c x s ≠ 0) :
    (min c₀ 1) ^ m₀ ≤ (P.env r hp base).T (P.bonds r) P.c x s := by
  have haux := (P.seam_lower_aux hp base hr hc₀ hs P.c le_rfl x hx).2
  have hcard : (∑ j ∈ Finset.range P.c, if (P.a (P.q + j)).1 = s.1 then 1 else 0) ≤ m₀ := by
    rw [← Finset.card_filter]
    convert P.few s.1
  exact le_trans (pow_le_pow_of_le_one' (le_min hc₀.le zero_le_one) (min_le_right c₀ 1) hcard) haux

private lemma switch_layer_info (hr : 1 ≤ r) {j : ℕ} (hj : j < P.n) :
    P.bonds r + P.c + j < P.last r + 1 ∧
    (P.env r hp base).a (P.bonds r + P.c + j) = ((P.slot ⟨j, hj⟩).1, Sum.inl (P.slot ⟨j, hj⟩).2) ∧
    (P.env r hp base).b (P.bonds r + P.c + j) = ((P.slot ⟨j, hj⟩).1, Sum.inr (P.slot ⟨j, hj⟩).2) ∧
    (P.env r hp base).p (P.bonds r + P.c + j) = θ := by
  have hl_lt : P.bonds r + P.c + j < P.last r + 1 := by have := P.bonds_add_cn hr; omega
  have hqcj_lt : P.q + P.c + j < P.Q := by unfold Q; omega
  have hbm : P.bonds r + P.c + j = P.Q * (r - 1) + (P.q + P.c + j) := by
    unfold bonds; rw [Nat.mul_comm P.Q (r - 1)]; omega
  have hmod : (P.bonds r + P.c + j) % P.Q = P.q + P.c + j := by
    rw [hbm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqcj_lt]
  have hdiv : (P.bonds r + P.c + j) / P.Q = r - 1 := by
    rw [hbm, Nat.mul_add_div P.Q_pos, Nat.div_eq_of_lt hqcj_lt, Nat.add_zero]
  have hsw := P.switch ⟨j, hj⟩
  dsimp at hsw
  refine ⟨hl_lt, ?_, ?_, ?_⟩
  · rw [P.env_a_of_lt hp base hl_lt, hmod, hsw.1]
  · rw [P.env_b_of_lt hp base hl_lt, hmod, hsw.2]
  · rw [P.env_p_of_lt hp base hl_lt, rate]
    simp only [hmod, hdiv]
    have h1 : ¬ P.q + P.c + j < P.q := by omega
    have h2 : ¬ P.q + P.c + j < P.q + P.c := by omega
    simp [h1, h2]

private lemma switch_diag (hr : 1 ≤ r) (m : ℕ) (hm : m ≤ P.n) {x y : TSlots (k + 1) L B}
    (hy : y ∈ (P.env r hp base).H (P.bonds r + P.c) ∩ (P.env r hp base).I) (hxy : x ≠ y) :
    (P.env r hp base).T (P.bonds r + P.c) m x y = 0 := by
  set E := P.env r hp base
  induction m generalizing x with
  | zero =>
    exact T_zero_of_ne E (P.bonds r + P.c) hxy
  | succ m ih =>
    rw [E.T_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hwy : w = y
    · subst hwy
      by_cases hw : w ∈ E.H (P.bonds r + P.c + m) ∩ E.I
      · have hinfo := P.switch_layer_info hp base hr (by omega : m < P.n)
        have hK0 : E.K (P.bonds r + P.c + m) x w = 0 := by
          by_cases hx : x ∈ E.H (P.bonds r + P.c + m + 1) ∩ E.I
          · have hxb : x ≠ E.b (P.bonds r + P.c + m) := by
              intro h; rcases hx.2 with ⟨b, hb⟩; rw [h, hinfo.2.2.1] at hb; cases hb
            have hwb : w ≠ E.b (P.bonds r + P.c + m) := by
              intro h; rcases hw.2 with ⟨b, hb⟩; rw [h, hinfo.2.2.1] at hb; cases hb
            have hsw_ne : envSwap E (P.bonds r + P.c + m) x ≠ w := by
              by_cases hxa : x = E.a (P.bonds r + P.c + m)
              · rw [hxa, envSwap_a]; exact hwb.symm
              · rw [envSwap_of_ne E _ hxa hxb]; exact hxy
            exact K_eq_zero_of_ne E (P.bonds r + P.c + m) hw hxy hsw_ne
          · exact K_eq_zero_of_not_mem E (P.bonds r + P.c + m) hw hx
        rw [hK0, zero_mul]
      · rw [T_eq_zero_of_not_mem E (P.bonds r + P.c) m hy hw, mul_zero]
    · rw [ih (by omega) hwy, mul_zero]

private lemma switch_lower (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1) {v : TSlots (k + 1) L B}
    (hvM : v ∈ (P.env r hp base).H (P.bonds r + P.c) ∩ (P.env r hp base).I)
    (hv0 : v ∈ P.holes r base) :
    1 - θ ≤ (P.env r hp base).T (P.bonds r + P.c) P.n v v := by
  set E := P.env r hp base
  set M := P.bonds r + P.c
  rcases hvM.2 with ⟨b₀, hb₀⟩
  have hv_eq : v = (v.1, Sum.inl b₀) := Prod.ext rfl hb₀
  let j₀ : Fin P.n := P.slot.symm (v.1, b₀)
  have ha_eq_iff : ∀ j : Fin P.n, E.a (M + j.val) = v ↔ j = j₀ := by
    intro j
    have hinfo := P.switch_layer_info hp base hr j.isLt
    rw [hinfo.2.1, hv_eq]
    constructor
    · intro h
      have h1 : (P.slot j).1 = v.1 := congr_arg Prod.fst h
      have h2 : (P.slot j).2 = b₀ := Sum.inl.inj (congr_arg Prod.snd h)
      have hp_eq : P.slot j = (v.1, b₀) := Prod.ext h1 h2
      exact P.slot.injective (by simp [j₀, hp_eq])
    · intro h; subst h; simp [j₀]
  have hvb_ne : ∀ j : Fin P.n, v ≠ E.b (M + j.val) := by
    intro j h
    have hinfo := P.switch_layer_info hp base hr j.isLt
    rw [h, hinfo.2.2.1] at hb₀
    cases hb₀
  have hmove_ne : ∀ j : Fin P.n, j ≠ j₀ → E.move (M + j.val) v = v := by
    intro j hj
    exact move_of_ne E (M + j.val) (fun h => hj ((ha_eq_iff j).mp h.symm)) (hvb_ne j)
  have hv_lo : ∀ m, m ≤ j₀.val → v ∈ E.H (M + m) := by
    intro m
    induction m with
    | zero => intro _; simpa using hvM.1
    | succ m ih =>
      intro hm
      have hlt : m < P.n := by omega
      have hne : (⟨m, hlt⟩ : Fin P.n) ≠ j₀ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hprev := ih (by omega)
      rw [← Nat.add_assoc, E.mem_next, hmove_ne ⟨m, hlt⟩ hne]
      exact hprev
  have hv_hi : ∀ d, j₀.val + 1 ≤ P.n - d → v ∈ E.H (M + (P.n - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hEq : M + (P.n - 0) = P.last r + 1 := by
        simp only [M, Nat.sub_zero]; exact P.bonds_add_cn hr
      rw [hEq, P.env_H_period hp base]
      exact hv0
    | succ d ih =>
      intro hd
      have hlt : P.n - (d + 1) < P.n := by omega
      have hne : (⟨P.n - (d + 1), hlt⟩ : Fin P.n) ≠ j₀ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hstep : M + (P.n - (d + 1)) + 1 = M + (P.n - d) := by omega
      have hnext := ih (by omega)
      rw [← hstep] at hnext
      have hm_in := (E.mem_next (M + (P.n - (d + 1))) v).mp hnext
      rwa [hmove_ne ⟨P.n - (d + 1), hlt⟩ hne] at hm_in
  have hv_all : ∀ m ≤ P.n, v ∈ E.H (M + m) := by
    intro m hm
    by_cases hmj : m ≤ j₀.val
    · exact hv_lo m hmj
    · have h1 := hv_hi (P.n - m) (by omega)
      rwa [Nat.sub_sub_self hm] at h1
  have hmain : ∀ m ≤ P.n, (if j₀.val < m then 1 - θ else 1) ≤ E.T M m v v := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [if_neg (Nat.not_lt_zero _), T_zero_self]
    | succ m ih =>
      intro hm
      have hm_lt : m < P.n := by omega
      have hT_eq : E.T M (m + 1) v v = E.K (M + m) v v * E.T M m v v := by
        rw [E.T_succ, Matrix.mul_apply, Finset.sum_eq_single v]
        · intro w _ hwv
          rw [P.switch_diag hp base hr m (by omega) hvM hwv, mul_zero]
        · intro hv; exact (hv (Finset.mem_univ v)).elim
      rw [hT_eq]
      have hvm : v ∈ E.H (M + m) ∩ E.I := ⟨hv_all m (by omega), hvM.2⟩
      have hvm1 : v ∈ E.H (M + m + 1) ∩ E.I :=
        ⟨by simpa [Nat.add_assoc] using hv_all (m + 1) hm, hvM.2⟩
      have hih := ih (by omega)
      by_cases hmj : m = j₀.val
      · have hj_eq : (⟨m, hm_lt⟩ : Fin P.n) = j₀ := Fin.ext hmj
        have hva : E.a (M + m) = v := (ha_eq_iff ⟨m, hm_lt⟩).mpr hj_eq
        have hinfo := P.switch_layer_info hp base hr hm_lt
        have hK_ge : 1 - θ ≤ E.K (M + m) v v := by
          rw [K_apply_of_mem E (M + m) hvm, if_pos hvm1]
          by_cases hMix : E.Mixed (M + m)
          · rw [if_pos hMix]
            have hbm : E.b (M + m) ∉ E.H (M + m) := by
              intro hb_mem
              exact hMix ⟨fun _ => hb_mem, fun _ => hva ▸ hvm.1⟩
            have hcoin : E.coin (M + m) = false := by
              by_contra hc
              have hct : E.coin (M + m) = true := by
                cases h' : E.coin (M + m)
                · exact (hc h').elim
                · rfl
              have hmv : E.move (M + m) v = E.b (M + m) := by
                rw [move_eq, hct, if_pos rfl, ← hva, envSwap_a]
              exact hbm (hmv ▸ (E.mem_next (M + m) v).mp hvm1.1)
            have hmv : E.move (M + m) v = v := by rw [move_eq, hcoin]; rfl
            rw [hmv, if_pos rfl]
            linarith
          · rw [if_neg hMix, if_pos rfl, hinfo.2.2.2]
            have hsw : envSwap E (M + m) v ≠ v := by
              rw [← hva, envSwap_a]
              exact (E.ne (M + m)).symm
            rw [if_neg hsw, add_zero]
        rw [if_pos (by omega)]
        rw [if_neg (by omega)] at hih
        have h1 : (1 - θ) * 1 ≤ E.K (M + m) v v * E.T M m v v :=
          mul_le_mul hK_ge hih zero_le_one (by linarith)
        linarith
      · have hj_ne : (⟨m, hm_lt⟩ : Fin P.n) ≠ j₀ := fun h => hmj (congr_arg Fin.val h)
        have hva : v ≠ E.a (M + m) := fun h => hj_ne ((ha_eq_iff ⟨m, hm_lt⟩).mp h.symm)
        have hK1 : E.K (M + m) v v = 1 := K_self_of_ne_ab E (M + m) hvm hvm1 hva (hvb_ne ⟨m, hm_lt⟩)
        rw [hK1, one_mul]
        by_cases hlt : j₀.val < m
        · rw [if_pos (by omega)]
          rw [if_pos hlt] at hih
          exact hih
        · rw [if_neg (by omega)]
          rw [if_neg hlt] at hih
          exact hih
  have hres := hmain P.n le_rfl
  rwa [if_pos j₀.isLt] at hres

private lemma step_ge_of_seam (hr : 1 ≤ r) (hc₀ : 0 < c₀) (hθ : 0 ≤ θ ∧ θ < 1)
    (i v : P.Hole r base) {s : TSlots (k + 1) L B}
    (hs : s ∈ (P.env r hp base).H (P.bonds r) ∩ (P.env r hp base).I)
    (hseam : (P.env r hp base).T (P.bonds r) P.c v.1 s ≠ 0) :
    (min c₀ 1) ^ m₀ * (P.env r hp base).T 0 (P.bonds r) s i.1 ≤ P.step r δ θ base i v := by
  set E := P.env r hp base
  have hi_mem : i.1 ∈ E.H 0 ∩ E.I := ⟨by rw [P.env_H_zero]; exact i.2.1, i.2.2⟩
  have hvM : v.1 ∈ E.H (P.bonds r + P.c) ∩ E.I := by
    by_contra h
    exact hseam (T_eq_zero_of_not_mem E (P.bonds r) P.c hs h)
  have hsw : 1 - θ ≤ E.T (P.bonds r + P.c) P.n v.1 v.1 :=
    P.switch_lower hp base hr hθ hvM v.2.1
  have hsm : (min c₀ 1) ^ m₀ ≤ E.T (P.bonds r) P.c v.1 s :=
    P.seam_lower hp base hr hc₀ hs hseam
  have hbd_nn : 0 ≤ E.T 0 (P.bonds r) s i.1 := T_nonneg_of_mem E 0 (P.bonds r) hi_mem
  have hsplit : E.T 0 (P.last r + 1) =
      E.T (P.bonds r + P.c) P.n * (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) := by
    rw [← P.bonds_add_cn hr, E.T_add, E.T_add, zero_add, zero_add]
  have hT_ge : E.T (P.bonds r + P.c) P.n v.1 v.1 *
      (E.T (P.bonds r) P.c v.1 s * E.T 0 (P.bonds r) s i.1) ≤ E.T 0 (P.last r + 1) v.1 i.1 := by
    rw [hsplit, Matrix.mul_apply]
    have h1 : E.T (P.bonds r + P.c) P.n v.1 v.1 *
        (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v.1 i.1 ≤
        ∑ v', E.T (P.bonds r + P.c) P.n v.1 v' *
          (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v' i.1 := by
      refine Finset.single_le_sum
        (f := fun v' => E.T (P.bonds r + P.c) P.n v.1 v' *
          (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v' i.1)
        (fun v' _ => ?_) (Finset.mem_univ v.1)
      have hbc_eq : (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v' i.1 =
          E.T 0 (P.bonds r + P.c) v' i.1 := by
        rw [E.T_add, zero_add]
      rw [hbc_eq]
      by_cases hv' : v' ∈ E.H (P.bonds r + P.c) ∩ E.I
      · exact mul_nonneg (T_nonneg_of_mem E (P.bonds r + P.c) P.n hv')
          (T_nonneg_of_mem E 0 (P.bonds r + P.c) hi_mem)
      · rw [T_eq_zero_of_not_mem E 0 (P.bonds r + P.c) hi_mem (by simpa using hv'), mul_zero]
    have h2 : E.T (P.bonds r) P.c v.1 s * E.T 0 (P.bonds r) s i.1 ≤
        (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v.1 i.1 := by
      rw [Matrix.mul_apply]
      refine Finset.single_le_sum
        (f := fun s' => E.T (P.bonds r) P.c v.1 s' * E.T 0 (P.bonds r) s' i.1)
        (fun s' _ => ?_) (Finset.mem_univ s)
      by_cases hs' : s' ∈ E.H (P.bonds r) ∩ E.I
      · exact mul_nonneg (T_nonneg_of_mem E (P.bonds r) P.c hs')
          (T_nonneg_of_mem E 0 (P.bonds r) hi_mem)
      · rw [T_eq_zero_of_not_mem E 0 (P.bonds r) hi_mem (by simpa using hs'), mul_zero]
    exact le_trans (mul_le_mul_of_nonneg_left h2 (T_nonneg_of_mem E (P.bonds r + P.c) P.n hvM)) h1
  have hθ_pos : 0 < 1 - θ := by linarith
  have hprod : (1 - θ) * ((min c₀ 1) ^ m₀ * E.T 0 (P.bonds r) s i.1) ≤
      E.T 0 (P.last r + 1) v.1 i.1 := by
    have hsm_mul : (min c₀ 1) ^ m₀ * E.T 0 (P.bonds r) s i.1 ≤
        E.T (P.bonds r) P.c v.1 s * E.T 0 (P.bonds r) s i.1 :=
      mul_le_mul_of_nonneg_right hsm hbd_nn
    have hsm_nn : 0 ≤ (min c₀ 1) ^ m₀ * E.T 0 (P.bonds r) s i.1 :=
      mul_nonneg (pow_nonneg (le_min hc₀.le zero_le_one) m₀) hbd_nn
    exact le_trans (mul_le_mul hsw hsm_mul hsm_nn (T_nonneg_of_mem E (P.bonds r + P.c) P.n hvM)) hT_ge
  rw [P.step_eq_T hp base i v]
  have hinv := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hθ_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul] at hinv

private lemma not_real_mem_H (l : ℕ) {v : TSlots (k + 1) L B}
    (hv : v ∉ realSlots (k + 1) L B) : v ∈ (P.env r hp base).H l :=
  mem_meshEnv_H_of_mem_P (P.ma r) (P.mb r) (fun _ => P.ne _) (P.rate r δ θ) hp
    (realSlots (k + 1) L B) 0 (Field.outer (realSlots (k + 1) L B)) base l hv

private lemma line_eq_of_not_real (l : ℕ) {w : TSlots (k + 1) L B}
    (hw0 : w ∈ (P.env r hp base).H 0) (hw : w ∉ realSlots (k + 1) L B) :
    (P.env r hp base).line w l = w := by
  set E := P.env r hp base
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Env.line, ih]
    split_ifs with hMix
    · let idx := (tick (0 : Fin (P.last r + 1)) l).val % P.Q
      have hidx : idx < P.Q := Nat.mod_lt _ P.Q_pos
      have ha : E.a l = P.a idx := rfl
      have hb : E.b l = P.b idx := rfl
      by_cases h1 : idx < P.q
      · have hreal := P.pattern.real idx h1
        have hwa : w ≠ E.a l := fun h => hw (h ▸ ha ▸ hreal.1)
        have hwb : w ≠ E.b l := fun h => hw (h ▸ hb ▸ hreal.2)
        exact move_of_ne E l hwa hwb
      · by_cases h2 : idx < P.q + P.c
        · have hsub : idx - P.q < P.c := by omega
          have heq : P.q + (idx - P.q) = idx := by omega
          have hseam := P.seam (idx - P.q) hsub
          rw [heq] at hseam
          have hwa : w ≠ E.a l := fun h => hw (h ▸ ha ▸ hseam.2.1)
          have hwb : w ≠ E.b l := fun h => hw (h ▸ hb ▸ hseam.2.2.1)
          exact move_of_ne E l hwa hwb
        · have hsub : idx - (P.q + P.c) < P.n := by unfold Q at hidx; omega
          have heq : P.q + P.c + (idx - (P.q + P.c)) = idx := by omega
          have hsw := P.switch ⟨idx - (P.q + P.c), hsub⟩
          dsimp at hsw
          rw [heq] at hsw
          have ha_real : E.a l ∈ realSlots (k + 1) L B :=
            ⟨(P.slot ⟨idx - (P.q + P.c), hsub⟩).2, by rw [ha, hsw.1]⟩
          have hwa : w ≠ E.a l := fun h => hw (h ▸ ha_real)
          by_cases hwb : w = E.b l
          · have hcoin : E.coin l = false := by
              by_contra hc
              have hct : E.coin l = true := by
                cases h' : E.coin l
                · exact (hc h').elim
                · rfl
              have hbm : E.b l ∈ E.H l := by
                have hmem := E.line_mem hw0 l
                rwa [ih, hwb] at hmem
              have ham : E.a l ∉ E.H l := by
                intro ha_mem
                exact hMix ⟨fun _ => hbm, fun _ => ha_mem⟩
              have hbm_next : E.b l ∈ E.H (l + 1) :=
                P.not_real_mem_H hp base (l + 1) (hwb ▸ hw)
              have hmove_b : E.move l (E.b l) = E.a l := by
                rw [move_eq, hct, if_pos rfl, envSwap_b]
              exact ham (hmove_b ▸ (E.mem_next l (E.b l)).mp hbm_next)
            rw [move_eq, hcoin]; rfl
          · exact move_of_ne E l hwa hwb
    · rfl

private lemma step_carry_lower (hr : 1 ≤ r) (hc₀ : 0 < c₀) (hθ : 0 ≤ θ ∧ θ < 1)
    (hs : P.Sane r δ θ base) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (w v : P.Hole r base) {A_b : ℝ} (hA : (P.env r hp base).lineRate w.1 (P.bonds r) ≤ A_b)
    (hcwv : P.Carry r hp base w.1 v.1) :
    (min c₀ 1) ^ m₀ * Real.exp (-(2 * A_b)) ≤ P.step r δ θ base w v := by
  set E := P.env r hp base
  have hw0 : w.1 ∈ E.H 0 := by rw [P.env_H_zero]; exact w.2.1
  have hwI : ∀ l ≤ P.bonds r, E.line w.1 l ∈ E.I :=
    fun l hl => P.track_mem_real_le hp base hr hs w hl
  have hp_half : ∀ l < P.bonds r, E.p l ≤ 1 / 2 :=
    fun l hl => P.env_p_le_half hp base hr hδ0 hδ1 hl
  have hs_mem : E.line w.1 (P.bonds r) ∈ E.H (P.bonds r) ∩ E.I :=
    ⟨E.line_mem hw0 (P.bonds r), hwI (P.bonds r) le_rfl⟩
  have hline : Real.exp (-(2 * A_b)) ≤ E.T 0 (P.bonds r) (E.line w.1 (P.bonds r)) w.1 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) (E.line_lower hw0 hwI hp_half)
  have hstep := P.step_ge_of_seam hp base hr hc₀ hθ w v hs_mem hcwv
  exact le_trans (mul_le_mul_of_nonneg_left hline (pow_nonneg (le_min hc₀.le zero_le_one) m₀)) hstep

private lemma step_contact_lower (hr : 1 ≤ r) (hc₀ : 0 < c₀) (hθ : 0 ≤ θ ∧ θ < 1)
    (hs : P.Sane r δ θ base) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i j : P.Hole r base) (hij : i ≠ j) {A_b : ℝ}
    (hAi : (P.env r hp base).lineRate i.1 (P.bonds r) ≤ A_b)
    (hAj : (P.env r hp base).lineRate j.1 (P.bonds r) ≤ A_b)
    (A : Finset (Fin (P.last r + 1))) (α : ℝ)
    (hA : ∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val)
    (hα0 : 0 < α) (hα : α ≤ ∑ t ∈ A, P.rate r δ θ t) :
    ∃ v : P.Hole r base, P.Carry r hp base j.1 v.1 ∧
      (min c₀ 1) ^ m₀ * Real.exp (-(4 * A_b)) * α ≤ P.step r δ θ base i v := by
  set E := P.env r hp base
  have hi0 : i.1 ∈ E.H 0 := by rw [P.env_H_zero]; exact i.2.1
  have hj0 : j.1 ∈ E.H 0 := by rw [P.env_H_zero]; exact j.2.1
  have hiI : ∀ l ≤ P.bonds r, E.line i.1 l ∈ E.I :=
    fun l hl => P.track_mem_real_le hp base hr hs i hl
  have hjI : ∀ l ≤ P.bonds r, E.line j.1 l ∈ E.I :=
    fun l hl => P.track_mem_real_le hp base hr hs j hl
  have hp_half : ∀ l < P.bonds r, E.p l ≤ 1 / 2 :=
    fun l hl => P.env_p_le_half hp base hr hδ0 hδ1 hl
  have hs'_mem : E.line j.1 (P.bonds r) ∈ E.H (P.bonds r) ∩ E.I :=
    ⟨E.line_mem hj0 (P.bonds r), hjI (P.bonds r) le_rfl⟩
  obtain ⟨v₀, hv₀⟩ := P.seam_exists_ne_zero hp base hr hs'_mem P.c le_rfl
  have hv₀_site := P.carry_site hp base hr j hv₀
  refine ⟨⟨v₀, hv₀_site.2⟩, hv₀, ?_⟩
  let J : Finset ℕ := A.image Fin.val
  have hJ : ∀ l ∈ J, l < P.bonds r ∧ E.Contact i.1 j.1 l := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨t, htA, rfl⟩
    exact ⟨(hA t htA).1, (hA t htA).2.2⟩
  have hsum_J : ∑ l ∈ J, E.p l = ∑ t ∈ A, P.rate r δ θ t := by
    rw [Finset.sum_image (by intro x _ y _ h; exact Fin.ext h)]
    exact Finset.sum_congr rfl fun t _ => P.env_p_fin hp base t
  have hcontact := E.contact_lower (fun h => hij (Subtype.ext h)) hi0 hj0
    (fun l hl => ⟨hiI l hl, hjI l hl⟩) hp_half J hJ
  have hexp : Real.exp (-(4 * A_b)) ≤
      Real.exp (-(2 * E.lineRate i.1 (P.bonds r) + 2 * E.lineRate j.1 (P.bonds r))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hT_ij : Real.exp (-(4 * A_b)) * α ≤ E.T 0 (P.bonds r) (E.line j.1 (P.bonds r)) i.1 :=
    le_trans (mul_le_mul hexp (by rw [hsum_J]; exact hα) hα0.le (Real.exp_pos _).le) hcontact
  have h1 := P.step_ge_of_seam hp base hr hc₀ hθ i ⟨v₀, hv₀_site.2⟩ hs'_mem hv₀
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hT_ij (pow_nonneg (le_min hc₀.le zero_le_one) m₀)) h1

variable (C B) in
/-- **Linked holes have similar values.** The constant depends on the length `T` of the period, but not
on the torus. -/
theorem links (m₀ : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) (T : ℝ) (hT : 0 < T) : ∃ κ : ℝ, 1 ≤ κ ∧
    ∀ (L : ℕ) [NeZero L] (w₀ : ℝ) (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ), 1 ≤ r → T ≤ r →
      ∀ (θ : ℝ), 0 ≤ θ ∧ θ < 1 → ∀ (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
        (base : Fin (P.last r + 1) → Bool), P.Sane r (T / r) θ base → ∀ (u : P.Hole r base → ℝ)
        (i j : P.Hole r base),
        (P.Carry r hp base i.1 j.1 → (u i - u j) ^ 2 ≤ κ * P.energyAt r (T / r) θ base u i) ∧
        ∀ (A : Finset (Fin (P.last r + 1))) (α : ℝ), i ≠ j → (∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val) →
          0 < α → α ≤ 1 → α ≤ ∑ t ∈ A, P.rate r (T / r) θ t →
          (u i - u j) ^ 2 ≤ κ / α *
            (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j) := by
  let g : ℕ := 2 * C.support.card * Fintype.card B
  let A_b : ℝ := (g : ℝ) * T
  let c₀' : ℝ := min c₀ 1
  let κ₁ : ℝ := c₀' ^ m₀ * Real.exp (-(2 * A_b))
  let κ₂ : ℝ := c₀' ^ m₀ * Real.exp (-(4 * A_b))
  let κ : ℝ := max 1 (2 / κ₂)
  have hc₀'_pos : 0 < c₀' := lt_min hc₀ zero_lt_one
  have hA_nn : 0 ≤ A_b := mul_nonneg (Nat.cast_nonneg _) hT.le
  have hκ₂_pos : 0 < κ₂ := mul_pos (pow_pos hc₀'_pos m₀) (Real.exp_pos _)
  have hκ₂_le_κ₁ : κ₂ ≤ κ₁ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hc₀'_pos.le m₀)
  have hκ_one : 1 ≤ κ := le_max_left 1 (2 / κ₂)
  have hκ_nn : 0 ≤ κ := zero_le_one.trans hκ_one
  have hκ_κ₂ : 2 ≤ κ * κ₂ := by
    have h := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 / κ₂)) hκ₂_pos.le
    rwa [div_mul_cancel₀ _ hκ₂_pos.ne'] at h
  have hκ_κ₁ : 1 ≤ κ * κ₁ := by
    have h := mul_le_mul_of_nonneg_left hκ₂_le_κ₁ hκ_nn
    linarith
  refine ⟨κ, hκ_one, ?_⟩
  intro L _ w₀ P r hr hTr θ hθ hp base hs u i j
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hδ0 : 0 ≤ T / r := div_nonneg hT.le hr_pos.le
  have hδ1 : T / r ≤ 1 := (div_le_one hr_pos).mpr hTr
  have hδr : T / r * r = T := div_mul_cancel₀ T hr_pos.ne'
  have hrate_le : ∀ w : P.Hole r base, (P.env r hp base).lineRate w.1 (P.bonds r) ≤ A_b := by
    intro w
    have h := P.lineRate_le hp base hr hs hδ0 w
    rwa [hδr] at h
  constructor
  · intro hcij
    have hstep := P.step_carry_lower hp base hr hc₀ hθ hs hδ0 hδ1 i j (hrate_le i) hcij
    have h1 : κ₁ * (u i - u j) ^ 2 ≤ P.energyAt r (T / r) θ base u i :=
      le_trans (mul_le_mul_of_nonneg_right hstep (sq_nonneg _))
        (P.energyAt_ge_term hp base hθ u i j)
    have h2 : κ * (κ₁ * (u i - u j) ^ 2) ≤ κ * P.energyAt r (T / r) θ base u i :=
      mul_le_mul_of_nonneg_left h1 hκ_nn
    have h0 : (u i - u j) ^ 2 ≤ κ * (κ₁ * (u i - u j) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hκ_κ₁ (sq_nonneg (u i - u j))
      rwa [one_mul, mul_assoc] at this
    exact le_trans h0 h2
  · intro A α hij hA hα0 hα1 hα
    obtain ⟨v, hv_carry, hstep_iv⟩ :=
      P.step_contact_lower hp base hr hc₀ hθ hs hδ0 hδ1 i j hij (hrate_le i) (hrate_le j)
        A α hA hα0 hα
    have hstep_jv := P.step_carry_lower hp base hr hc₀ hθ hs hδ0 hδ1 j v (hrate_le j) hv_carry
    have hκ2α : κ₂ * α ≤ κ₁ := le_trans (mul_le_of_le_one_right hκ₂_pos.le hα1) hκ₂_le_κ₁
    have he_j : κ₂ * α * (u j - u v) ^ 2 ≤ P.energyAt r (T / r) θ base u j :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans hκ2α hstep_jv) (sq_nonneg _))
        (P.energyAt_ge_term hp base hθ u j v)
    have he_i : κ₂ * α * (u i - u v) ^ 2 ≤ P.energyAt r (T / r) θ base u i :=
      le_trans (mul_le_mul_of_nonneg_right hstep_iv (sq_nonneg _))
        (P.energyAt_ge_term hp base hθ u i v)
    have hsum_e : κ₂ * α * ((u i - u v) ^ 2 + (u j - u v) ^ 2) ≤
        P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j := by
      rw [mul_add]; exact add_le_add he_i he_j
    have hmul_κ : (κ * κ₂) * ((u i - u v) ^ 2 + (u j - u v) ^ 2) ≤
        κ / α * (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j) := by
      rw [← div_mul_cancel_aux κ κ₂ α _ hα0.ne']
      exact mul_le_mul_of_nonneg_left hsum_e (div_nonneg hκ_nn hα0.le)
    have htwo : 2 * ((u i - u v) ^ 2 + (u j - u v) ^ 2) ≤
        (κ * κ₂) * ((u i - u v) ^ 2 + (u j - u v) ^ 2) :=
      mul_le_mul_of_nonneg_right hκ_κ₂ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact le_trans (sq_sub_le_two_mul_add (u i) (u j) (u v)) (le_trans htwo hmul_κ)

/-- **A set of holes that is closed under links is closed for the walk.** -/
theorem closed_of_links (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1) (S : Set (P.Hole r base))
    (hmeet : ∀ i ∈ S, ∀ j : P.Hole r base, (∃ l, P.Meet r hp base i.1 j.1 l) → j ∈ S)
    (hcarry : ∀ i ∈ S, ∀ j : P.Hole r base, P.Carry r hp base i.1 j.1 → j ∈ S)
    {i j : P.Hole r base} (hi : i ∈ S) (hj : P.step r δ θ base i j ≠ 0) : j ∈ S := by
  set E := P.env r hp base
  have hT_ne : E.T 0 (P.last r + 1) j.1 i.1 ≠ 0 := by
    rw [P.step_eq_T hp base i j] at hj
    exact right_ne_zero_of_mul hj
  have hsplit : E.T 0 (P.last r + 1) =
      E.T (P.bonds r + P.c) P.n * (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) := by
    rw [← P.bonds_add_cn hr, E.T_add, E.T_add, zero_add, zero_add]
  rw [hsplit, Matrix.mul_apply] at hT_ne
  have hk'_ex : ∃ v', E.T (P.bonds r + P.c) P.n j.1 v' *
      (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v' i.1 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hT_ne (Finset.sum_eq_zero fun v' _ => h v')
  obtain ⟨v', hv'⟩ := hk'_ex
  have hsw_ne : E.T (P.bonds r + P.c) P.n j.1 v' ≠ 0 := left_ne_zero_of_mul hv'
  have hbc_ne : (E.T (P.bonds r) P.c * E.T 0 (P.bonds r)) v' i.1 ≠ 0 := right_ne_zero_of_mul hv'
  rw [Matrix.mul_apply] at hbc_ne
  have hs_ex : ∃ s, E.T (P.bonds r) P.c v' s * E.T 0 (P.bonds r) s i.1 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hbc_ne (Finset.sum_eq_zero fun s _ => h s)
  obtain ⟨s, hs⟩ := hs_ex
  have hseam_ne : E.T (P.bonds r) P.c v' s ≠ 0 := left_ne_zero_of_mul hs
  have hbond_ne : E.T 0 (P.bonds r) s i.1 ≠ 0 := right_ne_zero_of_mul hs
  have hi_mem : i.1 ∈ E.H 0 ∩ E.I := ⟨by rw [P.env_H_zero]; exact i.2.1, i.2.2⟩
  have hs_mem : s ∈ E.H (P.bonds r) ∩ E.I := by
    by_contra h
    exact hbond_ne (T_eq_zero_of_not_mem E 0 (P.bonds r) hi_mem (by simpa using h))
  have hv'_mem : v' ∈ E.H (P.bonds r + P.c) ∩ E.I := by
    by_contra h
    exact hseam_ne (T_eq_zero_of_not_mem E (P.bonds r) P.c hs_mem h)
  have hv'_eq : j.1 = v' := by
    by_contra hne
    exact hsw_ne (P.switch_diag hp base hr P.n le_rfl hv'_mem hne)
  rw [← hv'_eq] at hseam_ne
  let S' : Set (TSlots (k + 1) L B) := {v | ∃ h : P.Hole r base, h ∈ S ∧ h.1 = v}
  have hS' : ∀ v ∈ S', v ∈ E.H 0 := by
    rintro v ⟨h, _, rfl⟩
    rw [P.env_H_zero]
    exact h.2.1
  have hc : ∀ u ∈ S', ∀ v ∈ E.H 0, u ≠ v → ∀ l < P.bonds r,
      E.Contact u v l → E.p l ≠ 0 → v ∈ S' := by
    rintro u ⟨hu_hole, hu_S, rfl⟩ v hv0 _ l hl hcon hp_ne
    have hl_mod : l % P.Q < P.q := by
      by_contra hge
      exact hp_ne (P.env_p_eq_zero_of_nonbond hp base hr hl hge)
    have hl_lt : l < P.last r + 1 := by have := P.bonds_add_cn hr; omega
    have hline_real : E.line v l ∈ realSlots (k + 1) L B := by
      have hreal := P.pattern.real (l % P.Q) hl_mod
      rw [← P.env_a_of_lt hp base hl_lt, ← P.env_b_of_lt hp base hl_lt] at hreal
      rcases hcon.1 with ⟨_, h⟩ | ⟨h, _⟩
      · rw [← h]; exact hreal.2
      · rw [← h]; exact hreal.1
    have hv_real : v ∈ realSlots (k + 1) L B := by
      by_contra hv_nr
      rw [P.line_eq_of_not_real hp base l hv0 hv_nr] at hline_real
      exact hv_nr hline_real
    have hv_holes : v ∈ P.holes r base := by rwa [P.env_H_zero] at hv0
    let hv_hole : P.Hole r base := ⟨v, hv_holes, hv_real⟩
    have hmeet_uv : P.Meet r hp base hu_hole.1 hv_hole.1 l := ⟨hl, hl_mod, hcon⟩
    exact ⟨hv_hole, hmeet hu_hole hu_S hv_hole ⟨l, hmeet_uv⟩, rfl⟩
  obtain ⟨u, ⟨i', hi'_S, rfl⟩, hs_eq⟩ := E.line_closed S' hS' hc ⟨i, hi, rfl⟩ hbond_ne
  have hcarry_i'j : P.Carry r hp base i'.1 j.1 := by
    show E.T (P.bonds r) P.c j.1 (E.line i'.1 (P.bonds r)) ≠ 0
    rwa [← hs_eq]
  exact hcarry i' hi'_S j hcarry_i'j

end HeisenbergDyson.Torus.TorusRound
