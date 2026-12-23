-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# From averaged pairing bounds to the sharp loss: the part about sequences

`y i` is the averaged square norm of a propagated point mass at the cut `i`, `D i` the averaged
Dirichlet form of the same vector. A pairing bound at every radius `r` and the energy balance
`2 δ D i ≤ y i - y (i + 1) + rem` give the diffusive decay `y i ≤ C (θ + (δ n) ^ (- d / 2))`, with
`d = k + 1`. The second theorem combines this decay for all starting points with the energy balance
of the test function and gives the loss `m - C (θ + (δ n) ^ (- d / 2))`.
-/

noncomputable section
open scoped BigOperators

namespace HeisenbergDyson.Numerics

/-! ### Decay of a sequence with a superlinear loss -/

lemma neg_power_bernoulli {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : 1 + q * (1 - t) ≤ t ^ (-q) := by
  rw [Real.rpow_def_of_pos ht]
  have h1 := Real.add_one_le_exp (Real.log t * -q)
  have h2 := Real.log_le_sub_one_of_pos ht
  nlinarith

lemma power_decay {q κ δ lam : ℝ} (hq : 0 < q) (hlam : 0 < lam)
    (y : ℕ → ℝ) (m : ℕ) (hy : ∀ i < m, y (i + 1) ≤ y i - κ * δ * y i ^ (1 + q))
    (hlow : ∀ i < m, lam ≤ y i) (hpos : 0 < y m) :
    (m : ℝ) * (q * κ * δ) ≤ y m ^ (-q) := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul]; positivity
  | succ m ih =>
    have hm : 0 < y m := hlam.trans_le (hlow m (Nat.lt_succ_self m))
    have h1 := ih (fun i hi => hy i (by omega)) (fun i hi => hlow i (by omega)) hm
    have h2 := hy m (Nat.lt_succ_self m)
    have ht : 0 < y (m + 1) / y m := div_pos hpos hm
    have h3 := neg_power_bernoulli hq ht
    rw [Real.div_rpow hpos.le hm.le] at h3
    have hp : 0 < y m ^ (-q) := by positivity
    rw [le_div_iff₀ hp] at h3
    have h4 : κ * δ * y m ^ q ≤ 1 - y (m + 1) / y m := by
      rw [Real.rpow_add hm, Real.rpow_one] at h2
      have : y (m + 1) / y m ≤ 1 - κ * δ * y m ^ q := by
        rw [div_le_iff₀ hm]
        nlinarith
      linarith
    have h5 : y m ^ q * y m ^ (-q) = 1 := by
      rw [← Real.rpow_add hm]; simp
    have h6 : q * (κ * δ * y m ^ q) * y m ^ (-q) ≤ q * (1 - y (m + 1) / y m) * y m ^ (-q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hq.le) hp.le
    have h7 : q * (κ * δ * y m ^ q) * y m ^ (-q) = q * κ * δ := by
      calc _ = q * κ * δ * (y m ^ q * y m ^ (-q)) := by ring
        _ = _ := by rw [h5, mul_one]
    push_cast
    nlinarith

/-! ### Telescoping -/

lemma telescope {n : ℕ} {δ rem : ℝ} (u e : ℕ → ℝ)
    (h : ∀ j < n, 2 * δ * e j ≤ u j - u (j + 1) + rem) {i l : ℕ} (hil : i ≤ l) (hln : l ≤ n) :
    u l + ∑ j ∈ Finset.Ico i l, 2 * δ * e j ≤ u i + ((l : ℝ) - i) * rem := by
  induction l, hil using Nat.le_induction with
  | base => simp
  | succ l hil ih =>
    rw [Finset.sum_Ico_succ_top hil]
    have h1 := ih (by omega)
    have h2 := h l (by omega)
    push_cast
    linarith

/-! ### Diffusive decay -/

/-- The diffusive power of the time. -/
def tau (k : ℕ) (s : ℝ) : ℝ := s ^ (-((k + 1 : ℝ) / 2))

lemma tau_pos {k : ℕ} {s : ℝ} (hs : 0 < s) : 0 < tau k s := Real.rpow_pos_of_pos hs _

lemma tau_power {k : ℕ} {s : ℝ} (hs : 0 < s) : tau k s ^ (2 / (k + 1 : ℝ)) = s⁻¹ := by
  rw [tau, ← Real.rpow_mul hs.le, ← Real.rpow_neg_one]
  congr 1
  field_simp

/-- One radius for each size: the pairing bound gives the Nash inequality. -/
lemma nash_of_pairing {k R : ℕ} (hk : 2 ≤ k) {K c θ s y D : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hs : 0 < s) (hsR : 4 * s ≤ R) (hy1 : y ≤ 1) (hD : 0 ≤ D) (hθ : 2 * θ ≤ y)
    (hτ : tau k s ≤ y)
    (hpair : ∀ r : ℕ, 1 ≤ r → r ^ 2 ≤ R → ∃ p ≥ 0, y ≤ θ + p ∧
      p ^ 2 ≤ K * D * ((r : ℝ) ^ 2 * (c * y) + ((r : ℝ) ^ (k - 1))⁻¹)) :
    1 / (4 * (K + 1) * (4 * c + 1)) * y ^ (1 + 2 / (k + 1 : ℝ)) ≤ D := by
  have hy : 0 < y := (tau_pos hs).trans_le hτ
  have hd : (0 : ℝ) < k + 1 := by positivity
  set t := y ^ (-(1 / (k + 1 : ℝ))) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : 1 ≤ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1 (by
    have : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
    linarith)
  have ht2 : t ^ 2 = y ^ (-(2 / (k + 1 : ℝ))) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast
    ring
  have hts : t ^ 2 ≤ s := by
    rw [ht2, Real.rpow_neg hy.le]
    have h1 : tau k s ^ (2 / (k + 1 : ℝ)) ≤ y ^ (2 / (k + 1 : ℝ)) :=
      Real.rpow_le_rpow (tau_pos hs).le hτ (by positivity)
    rw [tau_power hs] at h1
    calc (y ^ (2 / (k + 1 : ℝ)))⁻¹ ≤ (s⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
      _ = s := inv_inv s
  have hr1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr ht0
  have hrt : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  have hrt2 : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
    have := (Nat.ceil_lt_add_one ht0.le).le
    linarith
  have hr2 : (⌈t⌉₊ : ℝ) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  obtain ⟨p, hp0, hp1, hp2⟩ := hpair ⌈t⌉₊ hr1 (by
    have : ((⌈t⌉₊ ^ 2 : ℕ) : ℝ) ≤ (R : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  have hpy : y / 2 ≤ p := by linarith
  -- both terms are at most a multiple of `t ^ 2 * y`
  have h3 : ((⌈t⌉₊ : ℝ) ^ (k - 1))⁻¹ ≤ t ^ 2 * y := by
    have h4 : t ^ (k - 1) * (t ^ 2 * y) = 1 := by
      rw [← mul_assoc, ← pow_add, show k - 1 + 2 = k + 1 by omega, ht, ← Real.rpow_natCast,
        ← Real.rpow_mul hy.le]
      have : -(1 / (k + 1 : ℝ)) * ((k + 1 : ℕ) : ℝ) = -1 := by push_cast; field_simp
      rw [this, Real.rpow_neg_one, inv_mul_cancel₀ hy.ne']
    have h5 : t ^ (k - 1) ≤ (⌈t⌉₊ : ℝ) ^ (k - 1) := pow_le_pow_left₀ ht0.le hrt _
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = t ^ (k - 1) * (t ^ 2 * y) := h4.symm
      _ ≤ (⌈t⌉₊ : ℝ) ^ (k - 1) * (t ^ 2 * y) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h6 : (⌈t⌉₊ : ℝ) ^ 2 * (c * y) + ((⌈t⌉₊ : ℝ) ^ (k - 1))⁻¹ ≤ (4 * c + 1) * (t ^ 2 * y) := by
    have := mul_le_mul_of_nonneg_right hr2 (mul_nonneg hc hy.le)
    nlinarith
  have h7 : (y / 2) ^ 2 ≤ (K + 1) * D * ((4 * c + 1) * (t ^ 2 * y)) := by
    calc (y / 2) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) hpy 2
      _ ≤ _ := hp2
      _ ≤ K * D * ((4 * c + 1) * (t ^ 2 * y)) :=
          mul_le_mul_of_nonneg_left h6 (mul_nonneg hK hD)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
  have h8 : t ^ 2 * y ^ (2 / (k + 1 : ℝ)) = 1 := by
    rw [ht2, ← Real.rpow_add hy]
    simp
  have h9 : y * y ^ (2 / (k + 1 : ℝ)) ≤ 4 * (K + 1) * (4 * c + 1) * D := by
    have hq : 0 < y ^ (2 / (k + 1 : ℝ)) := by positivity
    have e1 : (y * y) * y ^ (2 / (k + 1 : ℝ)) ≤
        (4 * (K + 1) * (4 * c + 1) * D) * y * (t ^ 2 * y ^ (2 / (k + 1 : ℝ))) := by
      have := mul_le_mul_of_nonneg_right h7 hq.le
      nlinarith
    rw [h8, mul_one] at e1
    have e2 : (y * y ^ (2 / (k + 1 : ℝ))) * y ≤ (4 * (K + 1) * (4 * c + 1) * D) * y := by
      nlinarith
    exact le_of_mul_le_mul_right e2 hy
  rw [Real.rpow_add hy, Real.rpow_one, one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith

/-- **Diffusive decay** of the averaged square norm. -/
theorem averaged_decay (k : ℕ) (hk : 2 ≤ k) (K c : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    ∃ C ≥ 0, ∀ (θ δ rem s : ℝ) (n R : ℕ) (y D : ℕ → ℝ), 0 ≤ θ → 0 < δ → 0 ≤ rem → 0 < n →
      s = δ * n → 4 * s ≤ R → n * rem ≤ tau k s →
      (∀ i, y i ≤ 1) → (∀ i, 0 ≤ D i) →
      (∀ i < n, 2 * δ * D i ≤ y i - y (i + 1) + rem) →
      (∀ i < n, ∀ r : ℕ, 1 ≤ r → r ^ 2 ≤ R → ∃ p ≥ 0, y i ≤ θ + p ∧
        p ^ 2 ≤ K * D i * ((r : ℝ) ^ 2 * (c * y i) + ((r : ℝ) ^ (k - 1))⁻¹)) →
      ∀ i ≤ n, n ≤ 3 * i → y i ≤ C * (θ + tau k s) := by
  set q : ℝ := 2 / (k + 1 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  set κ : ℝ := 1 / (4 * (K + 1) * (4 * c + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set C₀ : ℝ := 1 + 1 / κ with hC₀
  have hκinv : 0 < 1 / κ := by positivity
  have hC₀1 : 1 ≤ C₀ := by linarith
  set C₁ : ℝ := (q * κ / 3) ^ (-((k + 1 : ℝ) / 2)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨3 + C₀ + C₁, by positivity, ?_⟩
  intro θ δ rem s n R y D hθ hδ hrem hn hs hsR hnrem hy1 hD hloss hpair i hin hi3
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s := by rw [hs]; positivity
  have hτ := tau_pos (k := k) hs0
  set lam : ℝ := 2 * θ + C₀ * tau k s with hlam
  have hlam0 : 0 < lam := by positivity
  have hstep : ∀ j < n, lam ≤ y j → y (j + 1) ≤ y j - κ * δ * y j ^ (1 + q) := by
    intro j hj hle
    have hyj : 0 < y j := hlam0.trans_le hle
    have hτC : tau k s ≤ C₀ * tau k s := le_mul_of_one_le_left hτ.le hC₀1
    have h1 : κ * y j ^ (1 + q) ≤ D j :=
      nash_of_pairing hk hK hc hs0 hsR (hy1 j) (hD j) (by linarith [mul_pos (by linarith : 0 < C₀) hτ])
        (by linarith) (hpair j hj)
    have h2 := hloss j hj
    have h3 : rem ≤ δ * (κ * y j ^ (1 + q)) := by
      have e1 : rem ≤ δ * (tau k s * s⁻¹) := by
        have : rem ≤ tau k s / n := by rw [le_div_iff₀ hnR]; linarith
        refine this.trans (le_of_eq ?_)
        rw [hs]
        field_simp
      refine e1.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
      have e2 : (C₀ * tau k s) ^ (1 + q) ≤ y j ^ (1 + q) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have e3 : tau k s * s⁻¹ = tau k s ^ (1 + q) := by
        rw [Real.rpow_add hτ, Real.rpow_one, tau_power hs0]
      have e4 : C₀ ≤ C₀ ^ (1 + q) := by
        calc C₀ = C₀ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hC₀1 (by linarith)
      have e5 : 1 ≤ κ * C₀ := by
        rw [hC₀, mul_add, mul_one, mul_one_div, div_self hκ0.ne']
        linarith
      rw [e3]
      rw [Real.mul_rpow (by positivity) hτ.le] at e2
      have e6 : 0 ≤ tau k s ^ (1 + q) := by positivity
      calc tau k s ^ (1 + q) ≤ (κ * C₀ ^ (1 + q)) * tau k s ^ (1 + q) := by
            apply le_mul_of_one_le_left e6
            exact e5.trans (mul_le_mul_of_nonneg_left e4 hκ0.le)
        _ = κ * (C₀ ^ (1 + q) * tau k s ^ (1 + q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e2 hκ0.le
    have h4 := mul_le_mul_of_nonneg_left h1 hδ.le
    nlinarith
  have hbig : lam + tau k s ≤ (3 + C₀ + C₁) * (θ + tau k s) := by
    rw [hlam]
    have : 0 ≤ C₁ * (θ + tau k s) := by positivity
    have : 0 ≤ C₀ * θ := by positivity
    nlinarith
  by_cases hall : ∀ j < i, lam ≤ y j
  · by_cases hyi : y i ≤ 0
    · exact hyi.trans (by positivity)
    push Not at hyi
    have h1 := power_decay hq0 hlam0 y i (fun j hj => hstep j (hj.trans_le hin) (hall j hj))
      hall hyi
    have hiR : (n : ℝ) ≤ 3 * i := by exact_mod_cast hi3
    have h2 : q * κ / 3 * s ≤ y i ^ (-q) := by
      refine le_trans ?_ h1
      rw [hs]
      have : 0 ≤ q * κ * δ := by positivity
      nlinarith
    have h3 : y i ≤ C₁ * tau k s := by
      have e1 : (y i ^ (-q)) ^ (-((k + 1 : ℝ) / 2)) ≤ (q * κ / 3 * s) ^ (-((k + 1 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by
          have : (0 : ℝ) ≤ (k + 1 : ℝ) / 2 := by positivity
          linarith)
      rw [← Real.rpow_mul hyi.le, Real.mul_rpow (by positivity) hs0.le] at e1
      have e2 : -q * -((k + 1 : ℝ) / 2) = 1 := by rw [hq]; field_simp
      rw [e2, Real.rpow_one] at e1
      exact e1
    refine h3.trans ?_
    have e1 : 0 ≤ (3 + C₀) * (θ + tau k s) := by positivity
    have e2 : 0 ≤ C₁ * θ := by positivity
    nlinarith
  · push Not at hall
    obtain ⟨j, hj, hyj⟩ := hall
    have h1 := telescope y D hloss hj.le hin
    have h2 : 0 ≤ ∑ l ∈ Finset.Ico j i, 2 * δ * D l :=
      Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hD l)
    have h3 : ((i : ℝ) - j) * rem ≤ n * rem := by
      apply mul_le_mul_of_nonneg_right _ hrem
      have : (i : ℝ) ≤ n := by exact_mod_cast hin
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith

/-! ### The loss of the test function -/

lemma two_mul_le_of_sq_le {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : p ^ 2 ≤ a * b) :
    2 * p ≤ a + b := by
  by_contra hn
  push Not at hn
  have h1 : (a + b) ^ 2 < (2 * p) ^ 2 := pow_lt_pow_left₀ hn (by positivity) two_ne_zero
  nlinarith [sq_nonneg (a - b)]

/-- **The sharp loss.** `U, V, W` are the averaged square norms of the propagated test function
`f = 1_J + g`, of the propagated `1_J` and of the propagated `g`, `F, N, G` their Dirichlet forms,
`x j` the averaged pairing of the propagated point mass at `j` with the propagated `g`. -/
theorem loss_lower (k : ℕ) (hk : 2 ≤ k) (K c : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (m : ℕ) :
    ∃ C ≥ 0, ∀ (ι : Type) [Fintype ι] (θ δ rem s Q : ℝ) (n R : ℕ)
      (y D x : ι → ℕ → ℝ) (U V W F N G : ℕ → ℝ), Fintype.card ι ≤ m →
      0 ≤ θ → 0 < δ → 0 ≤ rem → 2 ≤ n → s = δ * n → 1 ≤ s → 4 * s ≤ R → n * rem ≤ tau k s →
      (∀ j i, y j i ≤ 1) → (∀ j i, 0 ≤ D j i) →
      (∀ j, ∀ i < n, 2 * δ * D j i ≤ y j i - y j (i + 1) + rem) →
      (∀ j, ∀ i < n, ∀ r : ℕ, 1 ≤ r → r ^ 2 ≤ R → ∃ p ≥ 0, y j i ≤ θ + p ∧
        p ^ 2 ≤ K * D j i * ((r : ℝ) ^ 2 * (c * y j i) + ((r : ℝ) ^ (k - 1))⁻¹)) →
      (∀ j, ∀ i < n, ∀ r : ℕ, 1 ≤ r → r ^ 2 ≤ R → ∃ p ≥ 0, x j i ≤ θ + p ∧
        p ^ 2 ≤ K * G i * ((r : ℝ) ^ 2 * (c * y j i) + ((r : ℝ) ^ (k - 1))⁻¹)) →
      (∀ i, 0 ≤ V i) → (∀ i, 0 ≤ G i) →
      (∀ i < n, 2 * δ * F i ≤ U i - U (i + 1) + rem) →
      (∀ i < n, 2 * δ * N i ≤ V i - V (i + 1) + rem) →
      (∀ i < n, 2 * δ * G i ≤ W i - W (i + 1) + rem) →
      (∀ i < n, G i ≤ 2 * F i + 2 * N i) →
      (∀ i < n, V i ≤ Fintype.card ι * ∑ j, y j i) →
      (∀ i < n, U i ≤ V i + 2 * ∑ j, x j i + W i) →
      (Fintype.card ι : ℝ) + W 0 ≤ Q →
      (Fintype.card ι : ℝ) - C * (θ + tau k s) ≤ Q - U n := by
  obtain ⟨C₁, hC₁, hdecay⟩ := averaged_decay k hk K c hK hc
  set C₂ : ℝ := c * C₁ + 2 ^ (k - 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨2 * m ^ 2 * C₁ + 2 * m + 2 * (m + 1) ^ 2 * K * C₂ + 2, by positivity, ?_⟩
  intro ι _ θ δ rem s Q n R y D x U V W F N G hcard hθ hδ hrem hn hs hs1 hsR hnrem hy1 hD hyloss
    hypair hxpair hV hG hF hN hW hGFN hVy hU hQ
  have hs0 : 0 < s := by linarith
  have hτ := tau_pos (k := k) hs0
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set mm : ℝ := (Fintype.card ι : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  have hmmm : mm ≤ m := Nat.cast_le.mpr hcard
  set Λ := θ + tau k s with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- a good cut in the second half
  let h := n / 2
  have hhn : h < n := by dsimp only [h]; omega
  have hh3 : n ≤ 3 * h := by dsimp only [h]; omega
  have hh2 : n ≤ 2 * (n - h) := by dsimp only [h]; omega
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Ico h n) G ⟨h, by simp [hhn]⟩
  obtain ⟨hhi, hin⟩ := Finset.mem_Ico.mp hi
  set S := ∑ j ∈ Finset.range n, G j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hG j
  have hGi : (n : ℝ) * G i ≤ 2 * S := by
    have h1 : ((n - h : ℕ) : ℝ) * G i ≤ ∑ j ∈ Finset.Ico h n, G j := by
      have := Finset.card_nsmul_le_sum (Finset.Ico h n) G (G i) hmin
      rwa [Nat.card_Ico, nsmul_eq_mul] at this
    have h2 : ∑ j ∈ Finset.Ico h n, G j ≤ S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      · intro j _ _
        exact hG j
    have h3 : (n : ℝ) ≤ 2 * ((n - h : ℕ) : ℝ) := by exact_mod_cast hh2
    have := mul_le_mul_of_nonneg_right h3 (hG i)
    linarith
  have hyi (j : ι) : y j i ≤ C₁ * Λ :=
    hdecay θ δ rem s n R (y j) (D j) hθ hδ hrem (by omega) hs hsR hnrem (hy1 j) (hD j)
      (hyloss j) (hypair j) i hin.le (by omega)
  -- the radius of the cross term
  set r := ⌊Real.sqrt s⌋₊ with hr
  have hsq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs1
  have hr1 : 1 ≤ r := Nat.one_le_floor_iff _ |>.mpr hsq1
  have hrs : (r : ℝ) ≤ Real.sqrt s := Nat.floor_le (Real.sqrt_nonneg s)
  have hr2s : (r : ℝ) ^ 2 ≤ s := by
    calc (r : ℝ) ^ 2 ≤ Real.sqrt s ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrs 2
      _ = s := Real.sq_sqrt hs0.le
  have hrR : r ^ 2 ≤ R := by
    have : ((r ^ 2 : ℕ) : ℝ) ≤ (R : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hrlow : Real.sqrt s ≤ 2 * r := by
    have h1 := (Nat.lt_floor_add_one (Real.sqrt s)).le
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  have hrinv : ((r : ℝ) ^ (k - 1))⁻¹ ≤ 2 ^ (k - 1) * (s * tau k s) := by
    have h1 : Real.sqrt s ^ (k - 1) * (s * tau k s) = 1 := by
      have h2 : Real.sqrt s ^ (k - 1) * s = Real.sqrt s ^ (k + 1) := by
        rw [show k + 1 = k - 1 + 2 by omega, pow_add, Real.sq_sqrt hs0.le]
      rw [← mul_assoc, h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, tau,
        ← Real.rpow_add hs0]
      have : 1 / 2 * ((k + 1 : ℕ) : ℝ) + -((k + 1 : ℝ) / 2) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    have h3 : Real.sqrt s ^ (k - 1) ≤ 2 ^ (k - 1) * (r : ℝ) ^ (k - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg s) hrlow _
    have hrp : 0 < (r : ℝ) ^ (k - 1) := by
      have : (0 : ℝ) < r := by exact_mod_cast hr1
      positivity
    rw [inv_le_iff_one_le_mul₀ hrp]
    calc (1 : ℝ) = Real.sqrt s ^ (k - 1) * (s * tau k s) := h1.symm
      _ ≤ 2 ^ (k - 1) * (r : ℝ) ^ (k - 1) * (s * tau k s) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have hx (j : ι) : 2 * x j i ≤ 2 * Λ + (δ * S / (m + 1) + 2 * (m + 1) * K * C₂ * Λ) := by
    obtain ⟨p, hp0, hxp, hp⟩ := hxpair j i hin r hr1 hrR
    have h1 : (r : ℝ) ^ 2 * (c * y j i) + ((r : ℝ) ^ (k - 1))⁻¹ ≤ s * (C₂ * Λ) := by
      have e1 : (r : ℝ) ^ 2 * (c * y j i) ≤ s * (c * (C₁ * Λ)) := by
        calc (r : ℝ) ^ 2 * (c * y j i) ≤ (r : ℝ) ^ 2 * (c * (C₁ * Λ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hyi j) hc) (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hr2s (by positivity)
      have e2 : 2 ^ (k - 1) * (s * tau k s) ≤ s * (2 ^ (k - 1) * Λ) := by
        have : tau k s ≤ Λ := by rw [hΛ]; linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 ^ (k - 1) * s)
        linarith
      calc _ ≤ s * (c * (C₁ * Λ)) + s * (2 ^ (k - 1) * Λ) :=
            add_le_add e1 (hrinv.trans e2)
        _ = _ := by rw [hC₂]; ring
    have h2 : p ^ 2 ≤ (δ * S / (m + 1)) * (2 * (m + 1) * K * C₂ * Λ) := by
      calc p ^ 2 ≤ K * G i * (s * (C₂ * Λ)) :=
            hp.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hK (hG i)))
        _ = K * C₂ * Λ * δ * (n * G i) := by rw [hs]; ring
        _ ≤ K * C₂ * Λ * δ * (2 * S) := mul_le_mul_of_nonneg_left hGi (by positivity)
        _ = _ := by field_simp
    have h3 := two_mul_le_of_sq_le hp0 (by positivity) (by positivity) h2
    have : θ ≤ Λ := by rw [hΛ]; linarith
    linarith
  have hsumx : 2 * ∑ j, x j i ≤ 2 * m * Λ + δ * S + 2 * (m + 1) ^ 2 * K * C₂ * Λ := by
    have h1 : 2 * ∑ j, x j i ≤
        mm * (2 * Λ + (δ * S / (m + 1) + 2 * (m + 1) * K * C₂ * Λ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ => hx j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : mm * (2 * Λ + (δ * S / (m + 1) + 2 * (m + 1) * K * C₂ * Λ)) ≤
        m * (2 * Λ) + (m + 1) * (δ * S / (m + 1) + 2 * (m + 1) * K * C₂ * Λ) := by
      rw [mul_add]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hmmm (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine h1.trans (h2.trans (le_of_eq ?_))
    field_simp
    ring
  have hVi : V i ≤ m ^ 2 * C₁ * Λ := by
    have h1 : ∑ j, y j i ≤ mm * (C₁ * Λ) := by
      refine (Finset.sum_le_sum fun j _ => hyi j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc V i ≤ mm * ∑ j, y j i := hVy i hin
      _ ≤ mm * (mm * (C₁ * Λ)) := mul_le_mul_of_nonneg_left h1 hmm0
      _ = mm ^ 2 * (C₁ * Λ) := by ring
      _ ≤ (m : ℝ) ^ 2 * (C₁ * Λ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmm0 hmmm 2) (by positivity)
      _ = _ := by ring
  -- the energy balances
  have hTW := telescope W G hW (Nat.zero_le i) hin.le
  have hTU := telescope U F hF hin.le le_rfl
  have hTV := telescope V N hN hin.le le_rfl
  have hsplit : S = ∑ j ∈ Finset.Ico 0 i, G j + ∑ j ∈ Finset.Ico i n, G j := by
    rw [hS, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive G (Nat.zero_le i) hin.le).symm
  have hlate : δ * ∑ j ∈ Finset.Ico i n, G j ≤
      ∑ j ∈ Finset.Ico i n, 2 * δ * F j + ∑ j ∈ Finset.Ico i n, 2 * δ * N j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have := mul_le_mul_of_nonneg_left (hGFN j (Finset.mem_Ico.mp hj).2) hδ.le
    linarith
  have hearly : δ * ∑ j ∈ Finset.Ico 0 i, G j ≤ ∑ j ∈ Finset.Ico 0 i, 2 * δ * G j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := mul_nonneg hδ.le (hG j)
    linarith
  have hVn := hV n
  have hUi := hU i hin
  have hiR : (i : ℝ) ≤ n := by exact_mod_cast hin.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hτΛ : tau k s ≤ Λ := by rw [hΛ]; linarith
  have hδS : δ * S = δ * ∑ j ∈ Finset.Ico 0 i, G j + δ * ∑ j ∈ Finset.Ico i n, G j := by
    rw [hsplit]; ring
  have hremtotal : ((i : ℝ) - (0 : ℕ)) * rem + ((n : ℝ) - i) * rem + ((n : ℝ) - i) * rem ≤
      2 * Λ := by
    have e1 : ((i : ℝ) - (0 : ℕ)) * rem + ((n : ℝ) - i) * rem + ((n : ℝ) - i) * rem =
        2 * (n * rem) - i * rem := by push_cast; ring
    rw [e1]
    have := mul_nonneg hi0 hrem
    linarith
  have hgoal : (2 * m ^ 2 * C₁ + 2 * m + 2 * (m + 1) ^ 2 * K * C₂ + 2) * Λ =
      2 * (m ^ 2 * C₁ * Λ) + (2 * m * Λ + 2 * (m + 1) ^ 2 * K * C₂ * Λ) + 2 * Λ := by ring
  rw [hgoal]
  linarith

end HeisenbergDyson.Numerics
