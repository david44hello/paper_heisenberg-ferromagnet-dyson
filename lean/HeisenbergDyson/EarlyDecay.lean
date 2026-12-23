-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.StrandFacts
public import HeisenbergDyson.Dual
public import HeisenbergDyson.NashDecay

@[expose] public section

/-!
# Mass from an early time spreads

A mass that starts near `x₀` is carried through `k` blocks of a good picture. It stays in the region,
and in every block at least `g` rounds are quiet and have the charge bound. So by Nash's inequality
the square norm decays like the time to the power `- d / 2`.
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson

variable {d : ℕ} {V : Type} [Fintype V]

/-- **`k` good blocks** of `n` rounds after the round `r₀`: a good window in each of them, and at least
`g` rounds that are quiet and have the charge bound on the holes at distance at most `S'` from `x₀`. -/
structure GoodRun (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (a₀ b₀ : ℕ → V) (w : ℕ → ℝ)
    (δ : ℝ) (rA Q n r₀ k A M : ℕ) (S S' R₁ Rlone D KC g : ℝ) (G : ℕ → Finset ℕ) : Prop where
  window : ∀ i < k, GoodWindow E site x₀ rA Q n (r₀ + i * n) A M S R₁ Rlone D
  good : ∀ i < k, ∀ r ∈ G i, i * n ≤ r ∧ r < (i + 1) * n ∧
    E.Quiet a₀ b₀ w Q δ ((r₀ + r) * Q) ∧
    ChargeBound site E.I {x | x ∈ E.H ((r₀ + r) * Q) ∧ ‖site x - x₀‖ ≤ S'}
      (Env.form a₀ b₀ w Q (E.H ((r₀ + r) * Q))) KC
  many : ∀ i < k, g ≤ (G i).card

/-! ### One window -/

/-- A walk that starts outside the holes of `I` is killed by the first layer. -/
private lemma col_zero (E : Env V) (j : ℕ) {y : V} (hy : y ∉ E.H j ∩ E.I) (m : ℕ) (x : V) :
    E.T j (m + 1) x y = 0 := by
  induction m generalizing x with
  | zero =>
    rw [E.T_succ, E.T_zero, Matrix.mul_one]
    exact E.K_support_right hy
  | succ m ih =>
    rw [E.T_succ, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [ih, mul_zero]

private lemma carried_nonneg (E : Env V) (j m : ℕ) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ (E.T j m *ᵥ f) x :=
  Finset.sum_nonneg fun y _ => mul_nonneg ((E.T_sub _ _).nonneg _ _) (hf y)

private lemma carried_sum_le (E : Env V) (j m : ℕ) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x, (E.T j m *ᵥ f) x ≤ ∑ x, f x := by
  rw [total_mulVec]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (hf y) ((E.T_sub _ _).col y)

private lemma far_mono (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x)
    {R R' : ℝ} (hR : R ≤ R') : (∑ x, if R' < ‖site x - x₀‖ then h x else 0) ≤
      ∑ x, if R < ‖site x - x₀‖ then h x else 0 := by
  apply Finset.sum_le_sum
  intro x _
  by_cases h1 : R' < ‖site x - x₀‖
  · rw [ite_eq_left h1, ite_eq_left (lt_of_le_of_lt hR h1)]
  · rw [ite_eq_right h1]
    split_ifs
    exacts [hh x, le_rfl]

section Window
variable {E : Env V} {site : V → Fin d → ℤ} {x₀ : Fin d → ℤ} {rA Q N n r A M : ℕ}
  {κ S R₁ Rlone D : ℝ}

/-- In a good window a walk that starts in the region goes at most `rA * M` far, up to the part
`leak`. -/
private lemma walk_col (hrA : 1 ≤ rA) (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hE : Tame E site rA Q N κ)
    (hN : r + 2 * n ≤ N) (hw : GoodWindow E site x₀ rA Q n r A M S R₁ Rlone D) {m : ℕ}
    (hm : m ≤ 2 * n * Q) {y : V} (hy : ‖site y - x₀‖ ≤ S) :
    (∑ x, if (rA : ℝ) * M < ‖site x - site y‖ then E.T (r * Q) m x y else 0) ≤
      leak d A M n κ := by
  by_cases hyH : y ∈ E.H (r * Q)
  · have hfew := hw.few (site y) hy
    have hfew' : Few E site (r * Q) m R₁ A (site y) := by
      refine ⟨hfew.1, fun o ho i hi hv => ?_⟩
      refine le_trans ?_ (hfew.2 o ho i (hi.trans hm) hv)
      unfold Env.marks
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm))
    have hI : ∀ x, ‖site x - site y‖ ≤ R₁ → x ∈ E.I := by
      intro x hx
      apply hw.inner x
      have h3 := norm_add_le (site x - site y) (site y - x₀)
      rw [sub_add_sub_cancel] at h3
      linarith
    have h := walk_near E site hrA hQ hκ hE (r₀ := r) (n' := 2 * n) (n := m) (A := A) (M := M)
      (u := site y) (j := 0) (y := y) hm hN hw.room hfew' hw.le hI (Nat.zero_le _) hyH
      (by rw [sub_self, norm_zero]; positivity)
    have hcol := (E.T_sub (r * Q) m).col y
    have hleak : leak d A M n κ =
        Real.exp (4 * d * A + 8 * (κ * ((2 * n : ℕ) + 1)) + A + 1 - M) := by
      unfold leak
      push_cast
      rfl
    rw [hleak]
    simp only [add_zero, Nat.sub_zero] at h
    linarith
  · refine le_trans (Finset.sum_nonpos fun x _ => ?_) (leak_nonneg d A M n κ)
    split_ifs with h
    · cases m with
      | zero =>
        have hxy : x ≠ y := by
          rintro rfl
          rw [sub_self, norm_zero] at h
          exact absurd h (not_lt.mpr (by positivity))
        rw [E.T_zero, Matrix.one_apply_ne hxy]
      | succ m => exact (col_zero E _ (fun h1 => hyH h1.1) m x).le
    · exact le_rfl

/-- In a good window the mass outside a ball grows at most by the part `leak`, if the radius grows by
`rA * M`. -/
private lemma step_far (hrA : 1 ≤ rA) (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hE : Tame E site rA Q N κ)
    (hN : r + 2 * n ≤ N) (hw : GoodWindow E site x₀ rA Q n r A M S R₁ Rlone D) {m : ℕ}
    (hm : m ≤ 2 * n * Q) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) {R : ℝ} (hR : R ≤ S) :
    (∑ x, if R + rA * M < ‖site x - x₀‖ then (E.T (r * Q) m *ᵥ h) x else 0) ≤
      (∑ x, if R < ‖site x - x₀‖ then h x else 0) + leak d A M n κ * ∑ x, h x := by
  calc (∑ x, if R + rA * M < ‖site x - x₀‖ then (E.T (r * Q) m *ᵥ h) x else 0)
      ≤ ∑ x, if R + rA * M < ‖site x - x₀‖ then |(E.T (r * Q) m *ᵥ h) x| else 0 := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        exacts [le_abs_self _, le_rfl]
    _ ≤ ∑ y, (∑ x, if R + rA * M < ‖site x - x₀‖ then E.T (r * Q) m x y else 0) * |h y| :=
        part_mulVec (E.T_sub _ _) (fun x => R + rA * M < ‖site x - x₀‖) h
    _ ≤ ∑ y, ((if R < ‖site y - x₀‖ then h y else 0) + leak d A M n κ * h y) := by
        apply Finset.sum_le_sum
        intro y _
        rw [abs_of_nonneg (hh y)]
        by_cases hy : R < ‖site y - x₀‖
        · rw [ite_eq_left hy]
          have h1 : (∑ x, if R + rA * M < ‖site x - x₀‖ then E.T (r * Q) m x y else 0) ≤ 1 := by
            refine le_trans (Finset.sum_le_sum fun x _ => ?_) ((E.T_sub (r * Q) m).col y)
            split_ifs
            exacts [le_rfl, (E.T_sub _ _).nonneg _ _]
          have h2 := mul_le_mul_of_nonneg_right h1 (hh y)
          have h3 := mul_nonneg (leak_nonneg d A M n κ) (hh y)
          linarith
        · have hy' := not_lt.mp hy
          rw [ite_eq_right hy, zero_add]
          apply mul_le_mul_of_nonneg_right _ (hh y)
          refine le_trans (Finset.sum_le_sum fun x _ => ?_)
            (walk_col hrA hQ hκ hE hN hw hm (y := y) (hy'.trans hR))
          by_cases hx : R + rA * M < ‖site x - x₀‖
          · have h3 := norm_add_le (site x - site y) (site y - x₀)
            rw [sub_add_sub_cancel] at h3
            rw [ite_eq_left hx, ite_eq_left (by linarith)]
          · rw [ite_eq_right hx]
            split_ifs
            exacts [(E.T_sub _ _).nonneg _ _, le_rfl]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

end Window

/-- **The mass outside the region** after `k` blocks: in each block a walk goes at most `rA * M` far,
up to the part `leak`. -/
theorem run_far (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) {rA Q N n r₀ k A M : ℕ}
    {κ S R₁ Rlone D : ℝ} (hrA : 1 ≤ rA) (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hE : Tame E site rA Q N κ)
    (hN : r₀ + (k + 1) * n ≤ N)
    (hw : ∀ i < k, GoodWindow E site x₀ rA Q n (r₀ + i * n) A M S R₁ Rlone D) {S₀ : ℝ} (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfS : ∀ x, f x ≠ 0 → ‖site x - x₀‖ ≤ S₀)
    (hS : S₀ + k * (rA * M) + rA * M ≤ S) {i : ℕ} (hi : i ≤ k * n) :
    (∑ x, if S < ‖site x - x₀‖ then (E.T (r₀ * Q) (i * Q) *ᵥ f) x else 0) ≤
      k * leak d A M n κ * ∑ x, f x := by
  have hL := leak_nonneg d A M n κ
  have hF : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun x _ => hf x
  have hrM : (0 : ℝ) ≤ rA * M := by positivity
  have hrad : ∀ q ≤ k, S₀ + q * (rA * M) ≤ S := by
    intro q hq
    have h1 : (q : ℝ) * (rA * M) ≤ k * (rA * M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hrM
    linarith
  -- one more window
  have hstep : ∀ q < k, ∀ s ≤ n, ∀ R ≤ S,
      (∑ x, if R + rA * M < ‖site x - x₀‖ then
        (E.T (r₀ * Q) ((q * n + s) * Q) *ᵥ f) x else 0) ≤
      (∑ x, if R < ‖site x - x₀‖ then (E.T (r₀ * Q) (q * n * Q) *ᵥ f) x else 0) +
        leak d A M n κ * ∑ x, f x := by
    intro q hq s hs R hR
    have h1 : E.T (r₀ * Q) ((q * n + s) * Q) *ᵥ f =
        E.T ((r₀ + q * n) * Q) (s * Q) *ᵥ (E.T (r₀ * Q) (q * n * Q) *ᵥ f) := by
      rw [Matrix.mulVec_mulVec, add_mul r₀, ← E.T_add, ← add_mul]
    have hqN : r₀ + q * n + 2 * n ≤ N := by
      have h2 : (q + 2) * n ≤ (k + 1) * n := Nat.mul_le_mul_right _ (by omega)
      have h3 : (q + 2) * n = q * n + 2 * n := by ring
      omega
    rw [h1]
    refine (step_far hrA hQ hκ hE hqN (hw q hq) (m := s * Q) (Nat.mul_le_mul_right _ (by omega))
      (carried_nonneg E _ _ hf) hR).trans ?_
    have h4 := mul_le_mul_of_nonneg_left (carried_sum_le E (r₀ * Q) (q * n * Q) hf) hL
    linarith
  -- the ends of the blocks
  have hblock : ∀ q ≤ k, (∑ x, if S₀ + q * (rA * M) < ‖site x - x₀‖ then
      (E.T (r₀ * Q) (q * n * Q) *ᵥ f) x else 0) ≤ q * leak d A M n κ * ∑ x, f x := by
    intro q
    induction q with
    | zero =>
      intro _
      refine le_of_eq ?_
      simp only [Nat.cast_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro x _
      rw [E.T_zero, Matrix.one_mulVec, add_zero]
      split_ifs with h
      · by_contra h1
        exact absurd (hfS x h1) (not_le.mpr h)
      · rfl
    | succ q ih =>
      intro hq
      have h1 := hstep q hq n le_rfl _ (hrad q (by omega))
      have h2 := ih (by omega)
      have h3 : S₀ + ((q + 1 : ℕ) : ℝ) * (rA * M) = S₀ + q * (rA * M) + rA * M := by
        push_cast
        ring
      rw [h3, Nat.succ_mul]
      push_cast
      linarith
  rcases hi.eq_or_lt with rfl | hlt
  · exact (far_mono site x₀ (carried_nonneg E _ _ hf) (hrad k le_rfl)).trans (hblock k le_rfl)
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hlt
    have hq : i / n < k := (Nat.div_lt_iff_lt_mul hn).mpr hlt
    have h1 := hstep (i / n) hq (i % n) (Nat.mod_lt _ hn).le _ (hrad _ hq.le)
    rw [Nat.div_add_mod'] at h1
    have h2 := hblock (i / n) hq.le
    have h3 := hrad (i / n + 1) hq
    have h4 := far_mono site x₀ (carried_nonneg E (r₀ * Q) (i * Q) hf)
      (show S₀ + ((i / n : ℕ) : ℝ) * (rA * M) + rA * M ≤ S by push_cast at h3 ⊢; linarith)
    have h5 : (((i / n : ℕ) : ℝ) + 1) * (leak d A M n κ * ∑ x, f x) ≤
        k * (leak d A M n κ * ∑ x, f x) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (mul_nonneg hL hF)
    linarith

/-! ### The decay for a mass of total at most one -/

omit [Fintype V] in
private lemma form_nonneg {a₀ b₀ : ℕ → V} {w : ℕ → ℝ} {Q : ℕ} (hw : ∀ i < Q, 0 ≤ w i) (H : Set V)
    (v : V → ℝ) : 0 ≤ Env.form a₀ b₀ w Q H v := by
  unfold Env.form
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  exacts [mul_nonneg (hw i (Finset.mem_range.mp hi)) (sq_nonneg _), le_rfl]

/-- The drop of one round: Nash's inequality against the energy estimate. -/
private lemma drop_of_nash {c δ ε θ x x' F p : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hp : 0 ≤ p)
    (hx : θ ≤ x) (hF : c * x ^ (1 + p) ≤ F) (hc : 0 < c) (hε : ε ≤ c / 2 * θ ^ p)
    (h : x' ≤ x - δ * F + ε * δ * x) : x' ≤ x - δ * c / 2 * x ^ (1 + p) := by
  have hx0 : 0 < x := lt_of_lt_of_le hθ hx
  have h1 : x ^ (1 + p) = x * x ^ p := by rw [Real.rpow_add hx0, Real.rpow_one]
  have h2 : ε ≤ c / 2 * x ^ p := hε.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ.le hx hp) (by positivity))
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hδ hx0).le
  have h4 := mul_le_mul_of_nonneg_left hF hδ.le
  rw [h1] at h4 ⊢
  nlinarith

/-- The good rounds of all blocks. -/
private lemma many_rounds {G : ℕ → Finset ℕ} {k n : ℕ} {g : ℝ} {J : Set ℕ}
    (hJ : ∀ r, r ∈ J ↔ ∃ i < k, r ∈ G i)
    (hG : ∀ i < k, ∀ r ∈ G i, i * n ≤ r ∧ r < (i + 1) * n) (hcard : ∀ i < k, g ≤ (G i).card) :
    k * g ≤ ((Finset.range (k * n)).filter (· ∈ J)).card := by
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint G := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro r hri hrj
    obtain ⟨h1, h2⟩ := hG i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) r hri
    obtain ⟨h3, h4⟩ := hG j (Finset.mem_range.mp (Finset.mem_coe.mp hj)) r hrj
    apply hij
    have h5 : i < j + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4) (Nat.zero_le n)
    have h6 : j < i + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2) (Nat.zero_le n)
    omega
  have hsub : (Finset.range k).biUnion G ⊆ (Finset.range (k * n)).filter (· ∈ J) := by
    intro r hr
    obtain ⟨i, hi, hri⟩ := Finset.mem_biUnion.mp hr
    have hik := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hJ r).mpr ⟨i, hik, hri⟩⟩
    exact lt_of_lt_of_le (hG i hik r hri).2 (Nat.mul_le_mul_right _ hik)
  have h1 : (k : ℝ) * g ≤ ∑ i ∈ Finset.range k, ((G i).card : ℝ) := by
    have h2 := Finset.sum_le_sum fun i hi => hcard i (Finset.mem_range.mp hi)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  refine h1.trans ?_
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_biUnion fun i hi j hj hij => hdisj hi hj hij] at h3
  exact_mod_cast h3

/-- **Decay for a mass of total at most one**, if Nash's inequality holds with the constant `c`. -/
private lemma decay_unit (hd : 3 ≤ d) {KC c : ℝ} (hc : 0 < c) {E : Env V} {site : V → Fin d → ℤ}
    (hnash : ∀ (free : Set V) (form : (V → ℝ) → ℝ), (∀ Y, 0 ≤ form Y) →
      ChargeBound site E.I free form KC → ∀ (v : V → ℝ) (τ : ℝ), (∀ i, 0 ≤ v i) → ∑ i, v i ≤ 1 →
        (∀ i, i ∉ E.I → v i = 0) → (∑ i, if i ∈ free then 0 else v i) ≤ τ → 2 * τ ≤ ∑ i, v i ^ 2 →
          c * (∑ i, v i ^ 2) ^ (1 + 2 / (d : ℝ)) ≤ form v)
    {x₀ : Fin d → ℤ} {a₀ b₀ : ℕ → V} {w : ℕ → ℝ} {δ ε κ S S' R₁ Rlone D g : ℝ}
    {rA Q N n r₀ k A M : ℕ} {G : ℕ → Finset ℕ} (hw : ∀ i < Q, 0 ≤ w i) (hrA : 1 ≤ rA) (hQ : 0 < Q)
    (hκ : κ ≤ 1 / 8) (hδ : 0 < δ) (hg : 0 < g) (hk : 1 ≤ k) (hSS : S ≤ S')
    (hE : Tame E site rA Q N κ) (hN : r₀ + (k + 1) * n ≤ N)
    (hrun : GoodRun E site x₀ a₀ b₀ w δ rA Q n r₀ k A M S S' R₁ Rlone D KC g G)
    (henergy : ∀ j, E.Quiet a₀ b₀ w Q δ j → ∀ v : V → ℝ, (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
      sqn (E.T j Q *ᵥ v) ≤ sqn v - δ * Env.form a₀ b₀ w Q (E.H j) v + ε * δ * sqn v)
    {S₀ θ : ℝ} {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (hf1 : ∑ x, f x ≤ 1)
    (hfS : ∀ x, f x ≠ 0 → ‖site x - x₀‖ ≤ S₀) (hfH : ∀ x, x ∉ E.H (r₀ * Q) ∩ E.I → f x = 0)
    (hS : S₀ + k * (rA * M) + rA * M ≤ S) (hleak : 2 * (k * leak d A M n κ) ≤ θ)
    (hε : ε ≤ c / 2 * θ ^ (2 / (d : ℝ))) (hθ : 0 < θ) :
    sqn (E.T (r₀ * Q) (k * n * Q) *ᵥ f) ≤
      θ + (c / d * (δ * (k * g))) ^ (-((d : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsucc (i : ℕ) : E.T (r₀ * Q) ((i + 1) * Q) *ᵥ f =
      E.T ((r₀ + i) * Q) Q *ᵥ (E.T (r₀ * Q) (i * Q) *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, add_mul r₀, ← E.T_add, Nat.succ_mul]
  have hsupp (i : ℕ) (x : V) (hx : x ∉ E.H ((r₀ + i) * Q) ∩ E.I) :
      (E.T (r₀ * Q) (i * Q) *ᵥ f) x = 0 := E.T_support _ _ hfH (by rwa [← add_mul])
  obtain ⟨J, hJ⟩ : ∃ J : Set ℕ, ∀ r, r ∈ J ↔ ∃ i < k, r ∈ G i :=
    ⟨{r | ∃ i < k, r ∈ G i}, fun _ => Iff.rfl⟩
  have hdrop : ∀ r ∈ J, θ ≤ sqn (E.T (r₀ * Q) (r * Q) *ᵥ f) →
      sqn (E.T (r₀ * Q) ((r + 1) * Q) *ᵥ f) ≤ sqn (E.T (r₀ * Q) (r * Q) *ᵥ f) -
        δ * c / 2 * sqn (E.T (r₀ * Q) (r * Q) *ᵥ f) ^ (1 + 2 / (d : ℝ)) := by
    intro r hrJ hθr
    obtain ⟨i, hi, hr⟩ := (hJ r).mp hrJ
    obtain ⟨_, h2, hquiet, hcharge⟩ := hrun.good i hi r hr
    obtain ⟨free, hfree⟩ : ∃ free : Set V,
        free = {x | x ∈ E.H ((r₀ + r) * Q) ∧ ‖site x - x₀‖ ≤ S'} := ⟨_, rfl⟩
    rw [← hfree] at hcharge
    have hrk : r ≤ k * n := h2.le.trans (Nat.mul_le_mul_right _ hi)
    have hfar := run_far E site x₀ hrA hQ hκ hE hN hrun.window f hf hfS hS hrk
    have hτ : (∑ x, if x ∈ free then 0 else (E.T (r₀ * Q) (r * Q) *ᵥ f) x) ≤
        k * leak d A M n κ := by
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hfar.trans (mul_le_of_le_one_right
        (mul_nonneg hk0.le (leak_nonneg d A M n κ)) hf1))
      have hx0 := carried_nonneg E (r₀ * Q) (r * Q) hf x
      by_cases hx : x ∈ free
      · rw [ite_eq_left hx]
        split_ifs
        exacts [hx0, le_rfl]
      · rw [ite_eq_right hx]
        by_cases hxH : x ∈ E.H ((r₀ + r) * Q)
        · have h3 : S < ‖site x - x₀‖ :=
            lt_of_le_of_lt hSS (not_le.mp fun h => hx (by rw [hfree]; exact ⟨hxH, h⟩))
          rw [ite_eq_left h3]
        · rw [hsupp r x fun h => hxH h.1]
          split_ifs <;> exact le_rfl
    have hF := hnash _ _ (form_nonneg hw _) hcharge _ _ (carried_nonneg E (r₀ * Q) (r * Q) hf)
      ((carried_sum_le E _ _ hf).trans hf1) (fun x hx => hsupp r x fun h => hx h.2) hτ
      (hleak.trans hθr)
    rw [hsucc]
    exact drop_of_nash hδ hθ (by positivity) hθr hF hc hε (henergy _ hquiet _ (hsupp r))
  have hcard := many_rounds hJ
    (fun i hi r hr => ⟨(hrun.good i hi r hr).1, (hrun.good i hi r hr).2.1⟩) hrun.many
  have hkg : 0 < (k : ℝ) * g := mul_pos hk0 hg
  have hseq := decay_sequence (show 1 ≤ d by omega) (show 0 < δ * c / 2 by positivity) hθ.le
    (fun i => sqn (E.T (r₀ * Q) (i * Q) *ᵥ f)) (fun i => sqn_nonneg _)
    (fun i => by simp only [hsucc]; exact sqn_mulVec_le (E.T_sub _ _) _)
    J hdrop (k * n) (by exact_mod_cast lt_of_lt_of_le hkg hcard)
  refine hseq.trans (max_le (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)) ?_)
  refine le_trans ?_ (le_add_of_nonneg_left hθ.le)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr (by positivity))
  have h5 := mul_le_mul_of_nonneg_left hcard (show 0 ≤ c / d * δ by positivity)
  calc c / d * (δ * (k * g)) = c / d * δ * (k * g) := by ring
    _ ≤ _ := h5
    _ = _ := by ring

/-- The square norm of a difference that is carried by a matrix. -/
private lemma sqn_split (B : Matrix V V ℝ) {f p q : V → ℝ} {m : ℝ}
    (h : ∀ x, f x = m * (p x - q x)) :
    sqn (B *ᵥ f) ≤ m ^ 2 * (2 * sqn (B *ᵥ p) + 2 * sqn (B *ᵥ q)) := by
  have h1 : B *ᵥ f = m • (B *ᵥ p - B *ᵥ q) := by
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
    congr 1
    funext x
    exact h x
  rw [h1]
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ((B *ᵥ p) x + (B *ᵥ q) x))]

/-- **Decay of the square norm.** -/
theorem early_decay (hd : 3 ≤ d) (ℓ : ℕ) {KC : ℝ} (hKC : 0 < KC) : ∃ L : ℝ, 0 < L ∧
    ∀ (V : Type) [Fintype V] (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (a₀ b₀ : ℕ → V)
      (w : ℕ → ℝ) (δ ε κ S S' R₁ Rlone D g : ℝ) (rA Q N n r₀ k A M : ℕ) (G : ℕ → Finset ℕ),
      (∀ u, (Finset.univ.filter fun i => site i = u).card ≤ ℓ) → (∀ i < Q, 0 ≤ w i) →
      1 ≤ rA → 0 < Q → κ ≤ 1 / 8 → 0 < δ → 0 ≤ ε → 0 < g → 1 ≤ k → S ≤ S' →
      Tame E site rA Q N κ → r₀ + (k + 1) * n ≤ N →
      GoodRun E site x₀ a₀ b₀ w δ rA Q n r₀ k A M S S' R₁ Rlone D KC g G →
      (∀ j, E.Quiet a₀ b₀ w Q δ j → ∀ v : V → ℝ, (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
        sqn (E.T j Q *ᵥ v) ≤ sqn v - δ * Env.form a₀ b₀ w Q (E.H j) v + ε * δ * sqn v) →
      ∀ (S₀ θ : ℝ) (f : V → ℝ), (∀ x, f x ≠ 0 → ‖site x - x₀‖ ≤ S₀) →
        (∀ x, x ∉ E.H (r₀ * Q) ∩ E.I → f x = 0) → S₀ + k * (rA * M) + rA * M ≤ S →
        2 * (k * leak d A M n κ) ≤ θ → L * ε ≤ θ ^ (2 / (d : ℝ)) → 0 < θ →
        sqn (E.T (r₀ * Q) (k * n * Q) *ᵥ f) ≤
          L * (∑ x, |f x|) ^ 2 * (θ + (δ * (k * g)) ^ (-((d : ℝ) / 2))) := by
  obtain ⟨c, hc, hnash⟩ := nash_of_charges hd ℓ hKC
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set C := (c / d) ^ (-((d : ℝ) / 2)) with hC
  have hC0 : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hmax : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨4 * max 1 C + 2 / c, by positivity, ?_⟩
  intro V _ E site x₀ a₀ b₀ w δ ε κ S S' R₁ Rlone D g rA Q N n r₀ k A M G hℓ hw hrA hQ hκ hδ hε0 hg
    hk hSS hE hN hrun henergy S₀ θ f hfS hfH hS hleak hLε hθ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε : ε ≤ c / 2 * θ ^ (2 / (d : ℝ)) := by
    have h1 : 2 / c * ε ≤ θ ^ (2 / (d : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hε0) hLε
    calc ε = c / 2 * (2 / c * ε) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  set P := (δ * (k * g)) ^ (-((d : ℝ) / 2)) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  set m := ∑ x, |f x| with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ => abs_nonneg _
  rcases hm0.eq_or_lt with hz | hmpos
  · -- no mass
    have hf0 : f = 0 := by
      funext x
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg _).mp
        (hm.symm.trans hz.symm) x (Finset.mem_univ x))
    rw [← hz, hf0, Matrix.mulVec_zero]
    simp [sqn]
  · -- the positive and the negative part, divided by the mass
    have hpart : ∀ s : V → ℝ, (∀ x, 0 ≤ s x) → (∀ x, s x ≤ |f x|) →
        sqn (E.T (r₀ * Q) (k * n * Q) *ᵥ fun x => s x / m) ≤ θ + C * P := by
      intro s hs hsf
      have hs0 : ∀ x, f x = 0 → s x / m = 0 := fun x hx => by
        have h1 := hsf x
        rw [hx, abs_zero] at h1
        rw [le_antisymm h1 (hs x), zero_div]
      have h1 := decay_unit hd hc (hnash V site E.I · · · hℓ) hw hrA hQ hκ hδ hg hk hSS hE hN hrun
        henergy (f := fun x => s x / m) (fun x => div_nonneg (hs x) hm0)
        (by rw [← Finset.sum_div, div_le_one hmpos]; exact Finset.sum_le_sum fun x _ => hsf x)
        (fun x hx => hfS x fun h => hx (hs0 x h)) (fun x hx => hs0 x (hfH x hx)) hS hleak hε hθ
      rwa [Real.mul_rpow (by positivity) (by positivity)] at h1
    have h1 := hpart (fun x => max (f x) 0) (fun x => le_max_right _ _)
      fun x => max_le (le_abs_self _) (abs_nonneg _)
    have h2 := hpart (fun x => max (-f x) 0) (fun x => le_max_right _ _)
      fun x => max_le (neg_le_abs _) (abs_nonneg _)
    have h3 : ∀ x, f x = m * (max (f x) 0 / m - max (-f x) 0 / m) := by
      intro x
      rw [← sub_div, mul_div_cancel₀ _ hmpos.ne']
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    refine (sqn_split _ h3).trans ?_
    have h4 : θ + C * P ≤ max 1 C * (θ + P) := by
      have h5 := mul_le_mul_of_nonneg_right hmax hθ.le
      have h6 := mul_le_mul_of_nonneg_right (le_max_right 1 C) hP0
      linarith
    have h7 : 0 ≤ 2 / c * (θ + P) := by positivity
    calc _ ≤ m ^ 2 * ((4 * max 1 C + 2 / c) * (θ + P)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
      _ = _ := by ring

end HeisenbergDyson
