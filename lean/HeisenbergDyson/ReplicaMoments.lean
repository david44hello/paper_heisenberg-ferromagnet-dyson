-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaRate
public import HeisenbergDyson.ReplicaLimit
public import HeisenbergDyson.Collar
public import HeisenbergDyson.ReplicaMomentsEven
public import HeisenbergDyson.ReplicaMomentsWeights
public import HeisenbergDyson.ReplicaMomentsSample

@[expose] public section

/-!
# The rates come from random functions without zeros
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet
open HeisenbergDyson.Entropy

namespace HeisenbergDyson

open HeisenbergDyson.LeeYang

variable {d : ℕ}

/-- The right side of the collar identity: an exchange term, minus the squares of the block sums, plus a
constant. -/
private def collarSum (C : FiniteRangeCoupling d) (b W m : ℕ) (D c κ : ℝ) (L : ℕ) [NeZero L] :
    Matrix ((TorusSite d L × Fin C.S_twice) → Bool) ((TorusSite d L × Fin C.S_twice) → Bool) ℂ :=
  (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
      ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
        slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) -
    (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) •
      (∑ y : TorusSite d L, slotSum (cubeCoef C.S_twice b y) 1 ^ 2) -
    ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (∑ y : TorusSite d L,
      (slotSum (cubeCoef C.S_twice W y) 0 ^ 2 + slotSum (cubeCoef C.S_twice W y) 2 ^ 2)) +
    ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1

/-- The generators of the collar identity in one list. -/
private lemma collar_joined (C : FiniteRangeCoupling d) (b : ℕ) :
    ∃ (D c : ℝ) (m : ℕ), 0 ≤ D ∧ 0 ≤ c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∃ (S : Finset (Fin d → ℤ)) (N : ℕ) (i : Fin N → Fin 3)
        (v : Fin N → (Fin d → ℤ) → Fin C.S_twice → ℝ) (κ : ℝ),
        (∀ μ, ∑ u ∈ S, ∑ k, v μ u k = 0) ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          ∑ y : TorusSite d L, ∑ μ, pulse (i μ, wrapCoef S (v μ) y) ^ 2 =
            collarSum C b W m D c κ L := by
  obtain ⟨D, c, m, hD, hc, W₀, h⟩ := collar C b
  refine ⟨D, c, m, hD, hc, W₀, fun W hW => ?_⟩
  obtain ⟨S, N, N', v, w, κ, hv, hw, hL⟩ := h W hW
  refine ⟨S, N + (N' + N'), Fin.append (fun _ => 1) (Fin.append (fun _ => 0) fun _ => 2),
    Fin.append v (Fin.append w w), κ, fun μ => ?_, ?_⟩
  · refine Fin.addCases (fun μ => ?_) (fun μ => ?_) μ
    · simpa only [Fin.append_left] using hv μ
    · refine Fin.addCases (fun ν => ?_) (fun ν => ?_) μ
      · simpa only [Fin.append_right, Fin.append_left] using hw ν
      · simpa only [Fin.append_right] using hw ν
  · filter_upwards [hL] with L hL _
    rw [collarSum, ← hL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_add_distrib]

/-- The bound of `replica_rate` for `j` copies and the generators `i`, `g`. -/
private def RateBound (C : FiniteRangeCoupling d) (β : ℝ) (b W : ℕ) (D : ℝ) (s : ℝ → ℝ)
    (S : Finset (Fin d → ℤ)) {N : ℕ} (i : Fin N → Fin 3) (g : Fin N → (Fin d → ℤ) → ℝ) (j : ℕ)
    (K ε t : ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin j → ℝ, (∀ a, |x a| ≤ K) →
    |logTr (copies j (-(β : ℂ) • torusHamiltonian C (evenSide n)) + (t : ℂ) •
        ((∑ a, placed (fun y => (y, a))
          (torusSum (evenSide n) (rateObs d C.S_twice b W D (x a)))) +
          crossSum C.S_twice (evenSide n) j S i g)) -
      j * logTr (-(β : ℂ) • torusHamiltonian C (evenSide n)) -
      t * evenVolume d n * ∑ a, s (x a)| ≤ ε * t * evenVolume d n

private lemma evenVolume_tendsto (hd : 1 ≤ d) : Tendsto (evenVolume d) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h1 : (n : ℝ) ≤ (evenSide n : ℝ) := by
    have : n ≤ evenSide n := by unfold evenSide; omega
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (evenSide n : ℝ) := by
    have : 1 ≤ evenSide n := by unfold evenSide; omega
    exact_mod_cast this
  exact h1.trans (le_self_pow₀ h2 (by omega))

private lemma evenSide_tendsto : Tendsto evenSide atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2 * (n + 1) by omega) tendsto_id

/-- One length `t` of the pulses for all numbers of copies up to `J`. -/
private lemma common_length {p : ℕ → ℝ → ℕ → Prop} (J : ℕ) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (h : ∀ j, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ᶠ n : ℕ in atTop, p j t n) :
    ∃ t : ℝ, 0 < t ∧ t ≤ t₁ ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ J, p j t n := by
  choose t₀ ht₀ h using h
  have hne : (Finset.range (J + 1)).Nonempty := ⟨0, by simp⟩
  set τ := (Finset.range (J + 1)).inf' hne t₀
  have hτ : 0 < τ := (Finset.lt_inf'_iff hne).mpr fun j _ => ht₀ j
  refine ⟨min t₁ τ, lt_min ht₁ hτ, min_le_left _ _, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (J + 1), p j (min t₁ τ) n := by
    rw [Filter.eventually_all_finset]
    exact fun j hj => h j _ (lt_min ht₁ hτ) ((min_le_right _ _).trans (Finset.inf'_le _ hj))
  filter_upwards [h1] with n hn j hj
  exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- **The random functions on one torus.** -/
private lemma torus_replicas (C : FiniteRangeCoupling d) {β : ℝ} {b W m n : ℕ} (hb : b ≤ W)
    (hW : W < evenSide n) {D c κ t : ℝ} (ht : 0 < t) {s : ℝ → ℝ} (S : Finset (Fin d → ℤ)) {N : ℕ}
    (i : Fin N → Fin 3) (v : Fin N → (Fin d → ℤ) → Fin C.S_twice → ℝ)
    (hcol : ∑ y : TorusSite d (evenSide n), ∑ μ, pulse (i μ, wrapCoef S (v μ) y) ^ 2 =
      collarSum C b W m D c κ (evenSide n))
    {w : TorusSite d (evenSide n) → TorusSite d (evenSide n) → NNReal} (hw0 : ∀ x, w x x = 0)
    (hw : ∑ x, ∑ y, ((w x y : ℝ) : ℂ) • spinDot C.S_twice x y =
      -(β : ℂ) • torusHamiltonian C (evenSide n) - ((t * c : ℝ) : ℂ) •
        ∑ x : TorusSite d (evenSide n), ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
          spinDot C.S_twice x (x + fun j => (u j : ZMod (evenSide n)))) {J : ℕ} {K ε : ℝ}
    (hr : ∀ j ≤ J, RateBound C β b W D s S i (fun μ u => (C.S_twice : ℝ)⁻¹ * ∑ k, v μ u k) j K ε t n) :
    ∃ R : ∀ j : ℕ, (Fin j → ℂ) → ℂ,
      (∀ j ≤ J, ∀ ζ : Fin j → ℂ, ‖R j ζ‖ ≤ (R j fun a => ((ζ a).re : ℂ)).re) ∧
      (∀ j ≤ J, ∀ x : Fin j → ℝ, (∀ a, |x a| ≤ K) →
        Real.exp (t * evenVolume d n * (∑ a, s (x a) - ε)) ≤ (R j fun a => (x a : ℂ)).re ∧
          (R j fun a => (x a : ℂ)).re ≤ Real.exp (t * evenVolume d n * (∑ a, s (x a) + ε))) ∧
      ∀ η : ℝ, 0 < η → ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Z : Ω → ℂ → ℂ),
        ReplicaSample J K η R Ω w Z := by
  let e := (Fintype.equivFin (TorusSite d (evenSide n) × Fin N)).symm
  set r : ℝ := t * (κ * (evenSide n : ℝ) ^ d) - groundWeight C.S_twice w with hrdef
  set P : ℝ := logTr (-(β : ℂ) • torusHamiltonian C (evenSide n)) with hP
  set q : ℝ := Real.exp (-r - P) with hq
  refine ⟨replicaTrace C.S_twice w t (fun ν => (i (e ν).2, wrapCoef S (v (e ν).2) (e ν).1)) q,
    fun j _ ζ => replicaTrace_norm w t _ (Real.exp_pos _).le j ζ, fun j hj x hx => ?_,
    fun η hη => exists_sample w ht _ (Real.exp_pos _) J K hη⟩
  have h1 := replicaExponent_torus C hb hW S i v hcol hw0 hw e j x
  rw [replicaTrace_real w t _ j x h1 hq]
  have h2 := abs_le.mp (hr j hj x hx)
  rw [← hP] at h2
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [h2.1])
  · exact Real.exp_le_exp.mpr (by linarith [h2.2])

/-- **The means of products have the rates** `s(x₁) + ⋯ + s(x_j)`. -/
private lemma replicaRates_of_bound (hd : 1 ≤ d) (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    {b W m N : ℕ} (hb : b ≤ W) {D c κ : ℝ} (hc : 0 ≤ c) {s : ℝ → ℝ} (S : Finset (Fin d → ℤ))
    (i : Fin N → Fin 3) (v : Fin N → (Fin d → ℤ) → Fin C.S_twice → ℝ)
    (hcol : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∑ y : TorusSite d L, ∑ μ, pulse (i μ, wrapCoef S (v μ) y) ^ 2 = collarSum C b W m D c κ L)
    (hrate : ∀ (j : ℕ) (K ε : ℝ), 0 < ε → ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ᶠ n : ℕ in atTop,
      RateBound C β b W D s S i (fun μ u => (C.S_twice : ℝ)⁻¹ * ∑ k, v μ u k) j K ε t n) :
    ReplicaRates s := by
  intro J K ε T₀ hε
  obtain ⟨t₁, ht₁, hweights⟩ := exists_weights C hβ hc m
  obtain ⟨t, ht, htt, hbound⟩ := common_length J ht₁ fun j => hrate j K ε hε
  have hvol := ((evenVolume_tendsto hd).const_mul_atTop ht).eventually_ge_atTop (max T₀ 1)
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := (hbound.and (hvol.and
    ((evenSide_tendsto.eventually_gt_atTop W).and ((evenSide_tendsto.eventually hcol).and
      (evenSide_tendsto.eventually (hweights t ht htt)))))).exists
  obtain ⟨w, hw0, hw⟩ := hn5
  obtain ⟨R, h1, h2, h3⟩ := torus_replicas C hb hn3 ht S i v hn4 hw0 hw hn1
  exact ⟨t * evenVolume d n, R, (le_max_left _ _).trans hn2,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn2), h1, h2, h3⟩

/-- **The moments of the random partition functions**, the input of the selection of a holomorphic rate. -/
theorem rate_moments {k : ℕ} (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ,
    β₀ ≤ β → RateMoments C β := by
  obtain ⟨β₀, hβ₀, h⟩ := replica_rate hk C
  refine ⟨β₀, hβ₀, fun β hβ b => ?_⟩
  obtain ⟨D, c, m, hD, hc, W₀, hcol⟩ := collar_joined C b
  refine ⟨D, hD, W₀, fun W hW hb s hs => ?_⟩
  obtain ⟨S, N, i, v, κ, hv, hL⟩ := hcol W hW
  refine moments_of_replicaRates (rate_even (by omega) hs) (rate_bounded hs)
    (replicaRates_of_bound (by omega) C (hβ₀.trans_le hβ) hb hc S i v hL fun j K ε hε => ?_)
  refine h β hβ b W D hb hD s hs S N i _ (fun μ => ?_) j K ε hε
  rw [← Finset.mul_sum, hv μ, mul_zero]

end HeisenbergDyson
