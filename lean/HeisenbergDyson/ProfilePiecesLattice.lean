-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ProfileSpace
public import HeisenbergDyson.Envelope

@[expose] public section

/-!
# Slopes along paths of bonds, and shifts of the envelopes

A function on the lattice whose differences along the bonds are small near a point has small
differences there. The weights `smoothW`, `smoothG`, `pointSlope`, `pointValue` change by a bounded
factor if the point moves by a multiple of their length scale.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet HeisenbergDyson.Heat

namespace HeisenbergDyson.Pieces

variable {d : ℕ}

/-! ### Paths of bonds -/

lemma natAbs_norm (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = ‖k‖ := by
  rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

lemma norm_le_range (C : FiniteRangeCoupling d) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    ‖v‖ ≤ (C.range : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  have h1 : (v j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (v i).natAbs) :=
    Finset.le_sup (f := fun i : Fin d => (v i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i : Fin d => (v i).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun u : Fin d → ℤ => Finset.univ.sup fun i => (u i).natAbs) hv
  rw [← natAbs_norm]
  exact_mod_cast h1.trans h2

/-- The difference `e` is a path of `N` bonds in the ball of radius `r` around its start. -/
def Reach (C : FiniteRangeCoupling d) (e : Fin d → ℤ) (N r : ℝ) : Prop :=
  ∀ (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) (G : ℝ), 0 ≤ G →
    (∀ w, ‖w - y‖ ≤ r → ∀ v ∈ C.support, |f (w + v) - f w| ≤ G) → |f (y + e) - f y| ≤ N * G

variable {C : FiniteRangeCoupling d}

lemma Reach.mono {e : Fin d → ℤ} {N N' r r' : ℝ} (h : Reach C e N r) (hN : N ≤ N') (hr : r ≤ r') :
    Reach C e N' r' := fun f y G hG hf =>
  (h f y G hG fun w hw => hf w (hw.trans hr)).trans (mul_le_mul_of_nonneg_right hN hG)

lemma Reach.add {e e' : Fin d → ℤ} {N N' r r' : ℝ} (h : Reach C e N r) (h' : Reach C e' N' r') :
    Reach C (e + e') (N + N') (max r (‖e‖ + r')) := by
  intro f y G hG hf
  have h1 := h f y G hG fun w hw => hf w (hw.trans (le_max_left _ _))
  have h2 := h' f (y + e) G hG fun w hw => hf w (by
    refine le_trans ?_ (le_max_right _ _)
    have h3 : w - y = e + (w - (y + e)) := by abel
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith))
  rw [add_assoc] at h2
  have h3 := abs_add_le (f (y + (e + e')) - f (y + e)) (f (y + e) - f y)
  rw [sub_add_sub_cancel] at h3
  linarith

lemma Reach.neg {e : Fin d → ℤ} {N r : ℝ} (h : Reach C e N r) : Reach C (-e) N (r + ‖e‖) := by
  intro f y G hG hf
  have h1 := h f (y + -e) G hG fun w hw => hf w (by
    have h3 : w - y = (w - (y + -e)) + -e := by abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith)
  rw [neg_add_cancel_right] at h1
  rw [abs_sub_comm]
  exact h1

lemma exists_reach (C : FiniteRangeCoupling d) (e : Fin d → ℤ) : ∃ N : ℝ, 0 ≤ N ∧ Reach C e N N := by
  have he : e ∈ AddSubgroup.closure (C.support : Set (Fin d → ℤ)) := by
    rw [C.hJ_gen]; trivial
  induction he using AddSubgroup.closure_induction with
  | mem v hv =>
    exact ⟨1, zero_le_one, fun f y G hG hf => by rw [one_mul]; exact hf y (by simp) v hv⟩
  | zero => exact ⟨0, le_rfl, fun f y G _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN, h⟩ := hx
    obtain ⟨N', hN', h'⟩ := hy
    have hx0 := norm_nonneg x
    refine ⟨N + N' + ‖x‖, by positivity, (h.add h').mono (by linarith) (max_le ?_ ?_)⟩ <;> linarith
  | neg x _ hx =>
    obtain ⟨N, hN, h⟩ := hx
    exact ⟨N + ‖x‖, by positivity, h.neg.mono (by linarith [norm_nonneg x]) le_rfl⟩

private lemma norm_le_sum (z : Fin d → ℤ) : ‖z‖ ≤ ((∑ j, (z j).natAbs : ℕ) : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  rw [← natAbs_norm]
  exact_mod_cast Finset.single_le_sum (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

private lemma sum_le_norm (z : Fin d → ℤ) : ((∑ j, (z j).natAbs : ℕ) : ℝ) ≤ d * ‖z‖ := by
  rw [Nat.cast_sum]
  calc ∑ j, ((z j).natAbs : ℝ) ≤ ∑ _j : Fin d, ‖z‖ :=
        Finset.sum_le_sum fun j _ => by rw [natAbs_norm]; exact norm_le_pi_norm z j
    _ = d * ‖z‖ := by simp

/-- One unit step towards the origin. -/
private lemma unit_step (z : Fin d → ℤ) (n : ℕ) (h : ∑ j, (z j).natAbs = n + 1) :
    ∃ j, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∑ i, ((z - Pi.single j s : Fin d → ℤ) i).natAbs = n := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hne
    push_neg at hne
    simp [hne] at h
  refine ⟨j, if 0 < z j then 1 else -1, by split_ifs <;> simp, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h ⊢
  have h1 : ∑ i ∈ Finset.univ.erase j, ((z - Pi.single j (if 0 < z j then 1 else -1) : Fin d → ℤ) i).natAbs =
      ∑ i ∈ Finset.univ.erase j, (z i).natAbs := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), sub_zero]
  have h2 : ((z - Pi.single j (if 0 < z j then 1 else -1) : Fin d → ℤ) j).natAbs + 1 = (z j).natAbs := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    split_ifs <;> omega
  omega

/-- **Every difference `z` is a path of at most `K ‖z‖` bonds**, near its start. -/
theorem path_bound (C : FiniteRangeCoupling d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Fin d → ℤ,
    Reach C z (K * ‖z‖) (K * ‖z‖) := by
  choose N hN hR using exists_reach C
  set M : ℝ := ∑ j : Fin d, (N (Pi.single j 1) + N (Pi.single j (-1))) with hM
  have hterm : ∀ j : Fin d, 0 ≤ N (Pi.single j 1) + N (Pi.single j (-1)) := fun j =>
    add_nonneg (hN _) (hN _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hterm j
  have hunit : ∀ (j : Fin d) (s : ℤ), (s = 1 ∨ s = -1) → Reach C (Pi.single j s) M M := by
    intro j s hs
    have h1 : N (Pi.single j 1) + N (Pi.single j (-1)) ≤ M :=
      Finset.single_le_sum (f := fun j : Fin d => N (Pi.single j 1) + N (Pi.single j (-1)))
        (fun j _ => hterm j) (Finset.mem_univ j)
    have h2 : N (Pi.single j s) ≤ M := by
      have := hN (Pi.single j 1)
      have := hN (Pi.single j (-1))
      rcases hs with rfl | rfl <;> linarith
    exact (hR _).mono h2 h2
  have main : ∀ n : ℕ, ∀ z : Fin d → ℤ, ∑ j, (z j).natAbs = n →
      Reach C z (M * n) ((M + 1) * n) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hz0 : z = 0 := by
        have h1 := norm_le_sum z
        rw [hz, Nat.cast_zero] at h1
        exact norm_le_zero_iff.mp h1
      subst hz0
      intro f y G _ _
      simp
    | succ n ih =>
      intro z hz
      obtain ⟨j, s, hs, hsum⟩ := unit_step z n hz
      have h1 := (ih _ hsum).add (hunit j s hs)
      rw [sub_add_cancel] at h1
      have h2 := norm_le_sum (z - Pi.single j s)
      rw [hsum] at h2
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      refine h1.mono (le_of_eq (by push_cast; ring)) (max_le ?_ ?_) <;> push_cast <;> nlinarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK : 0 ≤ (M + 1) * d := mul_nonneg (by linarith) hd0
  refine ⟨(M + 1) * d + 1, by linarith, fun z => (main _ z rfl).mono ?_ ?_⟩
  · have h1 := sum_le_norm z
    have h2 := norm_nonneg z
    have h3 := mul_le_mul_of_nonneg_left h1 hM0
    nlinarith [mul_nonneg hd0 h2]
  · have h1 := sum_le_norm z
    have h2 := norm_nonneg z
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M + 1)
    nlinarith

/-- The slope of a lattice function between two points near `u`. -/
lemma lip_of_steps {K : ℝ} (hK : ∀ z, Reach C z (K * ‖z‖) (K * ‖z‖)) (hK1 : 1 ≤ K) {ρ G : ℝ}
    (hG : 0 ≤ G) {f : (Fin d → ℤ) → ℝ} {u : Fin d → ℤ}
    (hf : ∀ w, ‖w - u‖ ≤ (2 * K + 1) * ρ → ∀ v ∈ C.support, |f (w + v) - f w| ≤ G)
    {y y' : Fin d → ℤ} (hy : ‖y - u‖ ≤ ρ) (hy' : ‖y' - u‖ ≤ ρ) :
    |f y - f y'| ≤ K * ‖y - y'‖ * G := by
  have h1 : ‖y - y'‖ ≤ 2 * ρ := by
    have h2 : y - y' = (y - u) - (y' - u) := by abel
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 := hK (y - y') f y' G hG fun w hw => hf w (by
    have h4 : w - u = (w - y') + (y' - u) := by abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    nlinarith)
  rwa [add_sub_cancel] at h3

/-! ### Shifts of the weights -/

lemma weight_shift {β M p : ℝ} (hβ : 1 ≤ β) (hM : 0 ≤ M) (hp : 0 ≤ p) (hpd : p ≤ d)
    {w u : Fin d → ℤ} (h : ‖w - u‖ ≤ M * Real.sqrt β) :
    (Real.sqrt β + ‖w‖) ^ (-p) ≤ (M + 1) ^ d * (Real.sqrt β + ‖u‖) ^ (-p) := by
  have hs : 1 ≤ Real.sqrt β := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  have hw := norm_nonneg w
  have hu := norm_nonneg u
  have h1 : ‖u‖ ≤ ‖w‖ + M * Real.sqrt β := by
    have h2 : u = w - (w - u) := by abel
    calc ‖u‖ = ‖w - (w - u)‖ := by rw [← h2]
      _ ≤ ‖w‖ + ‖w - u‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have h2 : Real.sqrt β + ‖u‖ ≤ (M + 1) * (Real.sqrt β + ‖w‖) := by nlinarith
  have hu0 : 0 < Real.sqrt β + ‖u‖ := by linarith
  have hw0 : 0 < Real.sqrt β + ‖w‖ := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have h3 := Real.rpow_le_rpow_of_nonpos hu0 h2 (neg_nonpos.mpr hp)
  rw [Real.mul_rpow hM1.le hw0.le] at h3
  have h4 : (M + 1) ^ p * (M + 1) ^ (-p) = 1 := by
    rw [← Real.rpow_add hM1, add_neg_cancel, Real.rpow_zero]
  have h5 : (M + 1) ^ p ≤ (M + 1) ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hpd
  have h6 : 0 ≤ (M + 1) ^ p := Real.rpow_nonneg hM1.le _
  calc (Real.sqrt β + ‖w‖) ^ (-p)
      = (M + 1) ^ p * ((M + 1) ^ (-p) * (Real.sqrt β + ‖w‖) ^ (-p)) := by
        rw [← mul_assoc, h4, one_mul]
    _ ≤ (M + 1) ^ p * (Real.sqrt β + ‖u‖) ^ (-p) := mul_le_mul_of_nonneg_left h3 h6
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hu0.le _)

lemma smoothW_shift (hd : 3 ≤ d) {β M : ℝ} (hβ : 1 ≤ β) (hM : 0 ≤ M) {w u : Fin d → ℤ}
    (h : ‖w - u‖ ≤ M * Real.sqrt β) : Sums.smoothW β w ≤ (M + 1) ^ d * Sums.smoothW β u := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := weight_shift (p := (d : ℝ) - 1) hβ hM (by linarith) (by linarith) h
  rw [neg_sub] at h1
  have h2 : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  unfold Sums.smoothW
  calc _ ≤ β⁻¹ * _ := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

lemma smoothG_shift (hd : 3 ≤ d) {β M : ℝ} (hβ : 1 ≤ β) (hM : 0 ≤ M) {w u : Fin d → ℤ}
    (h : ‖w - u‖ ≤ M * Real.sqrt β) : Sums.smoothG β w ≤ (M + 1) ^ d * Sums.smoothG β u := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := weight_shift (p := (d : ℝ) - 2) hβ hM (by linarith) (by linarith) h
  rw [neg_sub] at h1
  have h2 : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  unfold Sums.smoothG
  calc _ ≤ β⁻¹ * _ := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

lemma smoothW_pos {β : ℝ} (hβ : 1 ≤ β) (u : Fin d → ℤ) : 0 < Sums.smoothW β u := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  have hu := norm_nonneg u
  unfold Sums.smoothW
  exact mul_pos (inv_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)

lemma smoothG_pos {β : ℝ} (hβ : 1 ≤ β) (u : Fin d → ℤ) : 0 < Sums.smoothG β u := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  have hu := norm_nonneg u
  unfold Sums.smoothG
  exact mul_pos (inv_pos.mpr (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)

/-- Far out the smooth slope is still a power of `R`. -/
lemma le_smoothW (hd : 3 ≤ d) {β R : ℝ} (hβ : 1 ≤ β) {u : Fin d → ℤ}
    (h : Real.sqrt β + ‖u‖ ≤ 4 * R) :
    β⁻¹ * (R * R ^ (-(d : ℝ))) ≤ 4 ^ d * Sums.smoothW β u := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  have hu0 : 0 < Real.sqrt β + ‖u‖ := by linarith [norm_nonneg u]
  have hR : 0 < R := by linarith
  have h1 := Real.rpow_le_rpow_of_nonpos hu0 h (by linarith : 1 - (d : ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num) hR.le] at h1
  have h2 : R * R ^ (-(d : ℝ)) = R ^ (1 - (d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
  have h4 : (1 : ℝ) ≤ 4 ^ d * 4 ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    norm_num
  have h5 : 0 ≤ R ^ (1 - (d : ℝ)) := Real.rpow_nonneg hR.le _
  have h6 : R ^ (1 - (d : ℝ)) ≤ 4 ^ d * (Real.sqrt β + ‖u‖) ^ (1 - (d : ℝ)) := by
    calc R ^ (1 - (d : ℝ)) ≤ (4 ^ d * 4 ^ (1 - (d : ℝ))) * R ^ (1 - (d : ℝ)) :=
          le_mul_of_one_le_left h5 h4
      _ = 4 ^ d * (4 ^ (1 - (d : ℝ)) * R ^ (1 - (d : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [h2]
  unfold Sums.smoothW
  calc β⁻¹ * R ^ (1 - (d : ℝ)) ≤ β⁻¹ * (4 ^ d * (Real.sqrt β + ‖u‖) ^ (1 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr (by linarith))
    _ = _ := by ring

/-! ### The envelopes of the point part -/

lemma one_le_wide {ρ s : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ wide ρ s := hρ.trans (le_max_right _ _)

lemma pointSlope_pos {ρ s : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) (u : Fin d → ℤ) :
    0 < pointSlope d ρ s u := by
  have h1 := one_le_wide (s := s) hρ
  unfold pointSlope
  have h2 : (0 : ℝ) < 1 + s := by linarith
  have h3 : 0 < wide ρ s := by linarith
  positivity

lemma pointValue_pos {ρ s : ℝ} (hs : 0 ≤ s) (u : Fin d → ℤ) : 0 < pointValue d ρ s u := by
  unfold pointValue
  have h2 : (0 : ℝ) < 1 + s := by linarith
  positivity

lemma decay_nonneg (t : ℝ) (w : Fin d → ℤ) : 0 ≤ decay t w := Real.exp_nonneg _

/-- The decay in a block that starts at `s`, at a point near `u`. -/
lemma decay_shift {ρ s t M : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ s + ρ)
    (hM : 0 ≤ M) {w u : Fin d → ℤ} (h : ‖w - u‖ ≤ M * ρ) :
    decay t w ≤ Real.exp M * Real.exp (-(‖u‖ / (2 * wide ρ s))) := by
  have hb1 := one_le_wide (s := s) hρ
  have hbρ : ρ ≤ wide ρ s := le_max_right _ _
  have hbs : Real.sqrt (1 + s) ≤ wide ρ s := le_max_left _ _
  set b := wide ρ s
  have h1 : 1 + s ≤ b ^ 2 := by
    rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + s)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbs 2
  have h2 : Real.sqrt (1 + t) ≤ 2 * b := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have h3 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hu : ‖u‖ ≤ ‖w‖ + M * ρ := by
    have h4 : u = w - (w - u) := by abel
    calc ‖u‖ = ‖w - (w - u)‖ := by rw [← h4]
      _ ≤ ‖w‖ + ‖w - u‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  unfold decay
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h5 : ‖w‖ / (2 * b) ≤ ‖w‖ / Real.sqrt (1 + t) :=
    div_le_div_of_nonneg_left (norm_nonneg w) h3 h2
  have h6 : ‖u‖ / (2 * b) ≤ ‖w‖ / (2 * b) + M := by
    rw [div_add' _ _ _ (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hbρ hM]
  linarith

lemma rpow_slope {ρ s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ (-((d : ℝ) + 1) / 2) ≤ wide ρ s * (1 + s) ^ (-((d : ℝ) + 2) / 2) := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : (1 + s) ^ (-((d : ℝ) + 1) / 2) =
      Real.sqrt (1 + s) * (1 + s) ^ (-((d : ℝ) + 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1.le _)

/-- A quantity with the power `(d + 2) / 2` and one more length is below the slope. -/
lemma le_slope {ρ s t t' M a : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht0 : 0 ≤ t')
    (ht : t' ≤ s + ρ) (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ wide ρ s) {w u : Fin d → ℤ}
    (h : ‖w - u‖ ≤ M * ρ) :
    a * ((1 + t) ^ (-((d : ℝ) + 2) / 2) * decay t' w) ≤ Real.exp M * pointSlope d ρ s u := by
  have h1 := decay_shift hρ hs ht0 ht hM h
  have h2 : (1 + t) ^ (-((d : ℝ) + 2) / 2) ≤ (1 + s) ^ (-((d : ℝ) + 2) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have h3 : 0 ≤ (1 + s) ^ (-((d : ℝ) + 2) / 2) := Real.rpow_nonneg (by linarith) _
  have hw0 : 0 ≤ wide ρ s := by linarith [one_le_wide (s := s) hρ]
  calc a * ((1 + t) ^ (-((d : ℝ) + 2) / 2) * decay t' w)
      ≤ wide ρ s * ((1 + s) ^ (-((d : ℝ) + 2) / 2) *
          (Real.exp M * Real.exp (-(‖u‖ / (2 * wide ρ s))))) := by
        apply mul_le_mul hab _ (mul_nonneg (Real.rpow_nonneg (by linarith) _) (decay_nonneg _ _)) hw0
        exact mul_le_mul h2 h1 (decay_nonneg _ _) h3
    _ = _ := by unfold pointSlope; ring

/-- One difference of the kernel is below the slope. -/
lemma size_one_le {ρ s t t' M : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht0 : 0 ≤ t')
    (ht : t' ≤ s + ρ) (hM : 0 ≤ M) {w u : Fin d → ℤ} (h : ‖w - u‖ ≤ M * ρ) :
    (1 + t) ^ (-((d : ℝ) + 1) / 2) * decay t' w ≤ Real.exp M * pointSlope d ρ s u := by
  have h2 : (1 + t) ^ (-((d : ℝ) + 1) / 2) ≤ (1 + s) ^ (-((d : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  calc (1 + t) ^ (-((d : ℝ) + 1) / 2) * decay t' w
      ≤ (wide ρ s * (1 + s) ^ (-((d : ℝ) + 2) / 2)) * decay t' w :=
        mul_le_mul_of_nonneg_right (h2.trans (rpow_slope hs)) (decay_nonneg _ _)
    _ = wide ρ s * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * decay t' w) := by ring
    _ ≤ _ := le_slope hρ hs le_rfl ht0 ht hM (by linarith [one_le_wide (s := s) hρ]) le_rfl h

/-- The kernel itself is below the value. -/
lemma size_zero_le {ρ s t t' M p : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht0 : 0 ≤ t')
    (ht : t' ≤ s + ρ) (hM : 0 ≤ M) (hp : p ≤ -(d : ℝ) / 2) {w u : Fin d → ℤ}
    (h : ‖w - u‖ ≤ M * ρ) :
    (1 + t) ^ p * decay t' w ≤ Real.exp M * pointValue d ρ s u := by
  have h1 := decay_shift hρ hs ht0 ht hM h
  have h2 : (1 + t) ^ p ≤ (1 + s) ^ (-(d : ℝ) / 2) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hp).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith))
  calc (1 + t) ^ p * decay t' w
      ≤ (1 + s) ^ (-(d : ℝ) / 2) * (Real.exp M * Real.exp (-(‖u‖ / (2 * wide ρ s)))) :=
        mul_le_mul h2 h1 (decay_nonneg _ _) (Real.rpow_nonneg (by linarith) _)
    _ = _ := by unfold pointValue; ring

end HeisenbergDyson.Pieces
