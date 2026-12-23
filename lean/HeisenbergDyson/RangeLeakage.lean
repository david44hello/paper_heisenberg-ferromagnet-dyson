-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.RangePairing
public import HeisenbergDyson.SharpLeakage

@[expose] public section

/-!
# The sharp loss of an exposed sweep for a coupling of finite range

The statement of the nearest-neighbor lattice, for a list of weighted pairs that contains all
nearest-neighbor pairs of all coset charts. A half period of `n` rounds at rate `δ` loses, on average
over the exposures, at least `|J| - L (ρ + ζ + (δ n) ^ (- d / 2))` of the square norm of every
admissible test function that is one on `J`. Here `ρ` bounds the averaged probability of a slice that
is irregular in some coset and `ζ` the averaged mass that leaves the balls of radius `R` around the
centres of the cosets; `d = k + 1 ≥ 3`. The constant `L` depends on the lower bound `w₀` of the
weights.
-/

noncomputable section
open scoped Classical BigOperators RealInnerProductSpace
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.RoutedFlow OAI.Heisenberg.SpatialFrame OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure OAI.Heisenberg.Flow
open HeisenbergFerromagnet (FiniteRangeCoupling)

namespace HeisenbergDyson.Range
open HeisenbergDyson.Numerics HeisenbergDyson.Pairing HeisenbergDyson.Sharp

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)

/-- With at least one label the factor `|B|` in front of the square norm only weakens the bound. -/
private lemma pairing_factor_le (B : Type) [Fintype B] [Nonempty B] {t S σ : ℝ} (hS : 0 ≤ S) :
    t ^ 2 * S + σ ≤ t ^ 2 * (Fintype.card B * S) + σ := by
  have h1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have h2 : S ≤ Fintype.card B * S := le_mul_of_one_le_left hS h1
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

/-- The pairing bound, averaged over a finite probability space. -/
theorem range_mean_pairing (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (Ω : Type) [Fintype Ω] (W : Ω → ℝ)
      (Λ F : Finset (ZSite k)) (H : Ω → Set (Slots (B := B) Λ)) (x : Fin ch.cosets → ZSite k)
      (μ : Ω → Slots (B := B) Λ → ℝ) (v : Ω → EuclideanSpace ℝ (Slots (B := B) Λ)) (R r : ℕ)
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q : ℕ) (w₀ ρ ζ : ℝ),
      (∀ ω, 0 ≤ W ω) → ∑ ω, W ω = 1 →
      0 < w₀ → CoversCosets ch Λ a₀ b₀ w q w₀ →
      F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
      (∀ ω j, j.1.val ∉ F → (v ω).ofLp j = 0) →
      (∀ ω j, 0 ≤ μ ω j) → (∀ ω, ∑ j, μ ω j ≤ 1) → (∀ ω j, μ ω j ≠ 0 → j ∈ H ω) →
      (∀ ω j, 0 ≤ (v ω).ofLp j ∧ (v ω).ofLp j ≤ 1) →
      R₀ ≤ R → 1 ≤ r → r ^ 2 ≤ R →
      (∑ ω, W ω * (if ¬ ∀ γ, Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω)) (x γ) R M
        (1 / (100 * (k + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ →
      (∑ ω, W ω * ∑ j, if ¬ NearCentre ch x R j.1.val then μ ω j else 0) ≤ ζ →
      ∃ p ≥ 0, ∑ ω, W ω * ∑ j, μ ω j * (v ω).ofLp j ≤ ρ + ζ + p ∧
        p ^ 2 ≤ K * (∑ ω, W ω * (w₀⁻¹ * Weighted.weightedEnergy (H ω) a₀ b₀ w q (v ω))) *
          ((r : ℝ) ^ 2 * (Fintype.card B * ∑ ω, W ω * ∑ j, μ ω j ^ 2) +
            ((r : ℝ) ^ (k - 1))⁻¹) := by
  obtain ⟨M, K, hK, R₀, hslot⟩ := range_pairing ch hk B
  refine ⟨M, K, hK, R₀, ?_⟩
  intro Ω _ W Λ F H x μ v R r a₀ b₀ w q w₀ ρ ζ hW hW1 hw₀ hcov hF hframe hvF hμ hmass hμH hv hR hr
    hrR hbad hesc
  set σ : ℝ := ((r : ℝ) ^ (k - 1))⁻¹ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  let Reg : Ω → Prop := fun ω => ∀ γ, Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹' H ω)) (x γ)
    R M (1 / (100 * (k + 1 : ℝ)))
  have hbad' : (∑ ω, W ω * (if ¬Reg ω then (1 : ℝ) else 0)) ≤ ρ := by convert hbad
  let E : Ω → ℝ := fun ω => w₀⁻¹ * Weighted.weightedEnergy (H ω) a₀ b₀ w q (v ω)
  let pr : Ω → ℝ := fun ω =>
    if Reg ω then ∑ j, (if NearCentre ch x R j.1.val then μ ω j else 0) * (v ω).ofLp j else 0
  have hpr0 (ω) : 0 ≤ pr ω := by
    dsimp only [pr]
    split_ifs
    · apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg _ (hv ω j).1
      split_ifs
      exacts [hμ ω j, le_rfl]
    · exact le_rfl
  have hen (ω) : 0 ≤ E ω := mul_nonneg (inv_nonneg.mpr hw₀.le)
    (Weighted.weightedEnergy_nonneg _ _ _ _ _ hcov.nonneg _)
  have hsq (ω) : 0 ≤ ∑ j, μ ω j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hprsq (ω) : pr ω ^ 2 ≤ K * E ω *
      ((r : ℝ) ^ 2 * (Fintype.card B * ∑ j, μ ω j ^ 2) + σ) := by
    by_cases hreg : Reg ω
    · dsimp only [pr]
      rw [if_pos hreg]
      exact (hslot Λ F (H ω) x (μ ω) (v ω) R r a₀ b₀ w q w₀ hw₀ hcov hF hframe (hvF ω) (hμ ω)
        (hmass ω) (hμH ω) (fun j => (hv ω j).1) hR hr hrR hreg).trans
        (mul_le_mul_of_nonneg_left (pairing_factor_le B (hsq ω)) (mul_nonneg hK (hen ω)))
    · dsimp only [pr]
      rw [if_neg hreg, zero_pow two_ne_zero]
      have := hen ω
      have := hsq ω
      positivity
  have hpoint (ω) : ∑ j, μ ω j * (v ω).ofLp j ≤
      (if ¬Reg ω then (1 : ℝ) else 0) + (∑ j, if ¬ NearCentre ch x R j.1.val then μ ω j else 0) +
        pr ω := by
    have hout : 0 ≤ ∑ j, if ¬ NearCentre ch x R j.1.val then μ ω j else 0 := by
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      exacts [le_rfl, hμ ω j]
    by_cases hreg : Reg ω
    · dsimp only [pr]
      rw [if_pos hreg, if_neg (not_not.mpr hreg), zero_add, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hd : NearCentre ch x R j.1.val
      · rw [if_pos hd, if_neg (not_not.mpr hd), zero_add]
      · rw [if_neg hd, if_pos hd, zero_mul, add_zero]
        exact mul_le_of_le_one_right (hμ ω j) (hv ω j).2
    · dsimp only [pr]
      rw [if_neg hreg, if_pos hreg, add_zero]
      have : ∑ j, μ ω j * (v ω).ofLp j ≤ ∑ j, μ ω j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hμ ω j) (hv ω j).2
      linarith [hmass ω]
  refine ⟨∑ ω, W ω * pr ω, Finset.sum_nonneg fun ω _ => mul_nonneg (hW ω) (hpr0 ω), ?_, ?_⟩
  · refine (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hW ω)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (add_le_add hbad' hesc) le_rfl
  · have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun ω => W ω * pr ω)
      (f := fun ω => W ω * (K * E ω))
      (g := fun ω => W ω * ((r : ℝ) ^ 2 * (Fintype.card B * ∑ j, μ ω j ^ 2) + σ))
      (fun ω _ => mul_nonneg (hW ω) (mul_nonneg hK (hen ω)))
      (fun ω _ => mul_nonneg (hW ω) (by have := hsq ω; positivity))
      (fun ω _ => by
        have := mul_le_mul_of_nonneg_left (hprsq ω) (sq_nonneg (W ω))
        calc _ = W ω ^ 2 * pr ω ^ 2 := by ring
          _ ≤ _ := this
          _ = _ := by ring)
    refine h1.trans (le_of_eq ?_)
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    · simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hW1, one_mul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring

/-- The weighted energy of a difference is at most twice the sum of the energies. -/
lemma weightedEnergy_sub_le {V : Type} [Fintype V] (H : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (q : ℕ)
    (hw : ∀ i < q, 0 ≤ w i) (u v g : EuclideanSpace ℝ V) (h : u = v + g) :
    Weighted.weightedEnergy H a b w q g ≤
      2 * Weighted.weightedEnergy H a b w q u + 2 * Weighted.weightedEnergy H a b w q v := by
  unfold Weighted.weightedEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs
  · subst h
    simp only [PiLp.add_apply]
    have h1 : (g.ofLp (a i) - g.ofLp (b i)) ^ 2 ≤
        2 * (v.ofLp (a i) + g.ofLp (a i) - (v.ofLp (b i) + g.ofLp (b i))) ^ 2 +
          2 * (v.ofLp (a i) - v.ofLp (b i)) ^ 2 := by
      nlinarith [sq_nonneg ((v.ofLp (a i) + g.ofLp (a i) - (v.ofLp (b i) + g.ofLp (b i))) +
        (v.ofLp (a i) - v.ofLp (b i)))]
    have h2 := mul_le_mul_of_nonneg_left h1 (hw i (Finset.mem_range.mp hi))
    linarith
  · simp

set_option maxHeartbeats 1600000 in
/-- **The sharp loss of an exposed sweep for a coupling of finite range.** -/
theorem range_prefix_leakage (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (m : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ L ≥ 0, ∃ R₀ : ℕ, ∀ (T : Type) [Fintype T]
      (Λ F : Finset (ZSite k)) (s : Equiv.Perm T)
      (a b : T → Slots (B := B) Λ) (p : T → ℝ)
      (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (pins : Set (T × Slots (B := B) Λ))
      (r : ℕ → T) (c : ℕ → ℕ) (J : Finset (Slots (B := B) Λ))
      (x : Slots (B := B) Λ → Fin ch.cosets → ZSite k)
      (f : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (q n R : ℕ)
      (δ ρ ζ rem : ℝ),
      J.card ≤ m → 2 ≤ n → 0 < δ → 0 ≤ rem → 0 ≤ ρ → 0 ≤ ζ → (∀ j, r (j + 1) = s (r j)) →
      CoversCosets ch Λ a₀ b₀ w q w₀ →
      F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
      1 ≤ δ * n → 4 * (δ * n) ≤ R → R₀ ≤ R → n * rem ≤ tau k (δ * n) →
      (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∧
        j.1.val ∈ F) →
      (∀ base j, j ∈ J → (f base).ofLp j = 1) →
      (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
      (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩
        {j | j.1.val ∈ F} → (f base).ofLp j = 0) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (if ¬ ∀ γ, Regular (blocked (part ch Λ γ) (lift ch Λ γ ⁻¹'
            holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i))))
          (x j.val γ) R M (1 / (100 * (k + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (∑ v, if ¬ NearCentre ch (x j.val) R v.1.val then
          prefixMatrix (fun l => exposedStep s a b base pins {v | v.1.val ∈ F} p (r l)) (c i) v
            j.val else 0)) ≤ ζ) →
      (∀ h : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ),
        (∀ base j, 0 ≤ (h base).ofLp j ∧ (h base).ofLp j ≤ 1) →
        (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩
          {j | j.1.val ∈ F} → (h base).ofLp j = 0) →
        ∀ i : Fin n, 2 * δ * (∑ base, Exposure.layerMass s a b pins p base *
          Weighted.weightedEnergy
            (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i)))
            a₀ b₀ w q (exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c i) (h base))) ≤
          (∑ base, Exposure.layerMass s a b pins p base *
            (‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c i) (h base)‖ ^ 2 -
              ‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c (i + 1)) (h base)‖ ^ 2)) +
            rem) →
      (J.card : ℝ) - L * (ρ + ζ + tau k (δ * n)) ≤
        ∑ base, Exposure.layerMass s a b pins p base *
          (‖f base‖ ^ 2 -
            ‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c n) (f base)‖ ^ 2) := by
  obtain ⟨M, K, hK, R₀, hpairing⟩ := range_mean_pairing ch hk B
  have hK' : 0 ≤ K * w₀⁻¹ := mul_nonneg hK (inv_nonneg.mpr hw₀.le)
  obtain ⟨L, hL, hnum⟩ := loss_lower k hk (K * w₀⁻¹) (Fintype.card B) hK' (Nat.cast_nonneg _) m
  refine ⟨M, L, hL, R₀, ?_⟩
  intro T _ Λ F s a b p hp pins r c J x f a₀ b₀ w q n R δ ρ ζ rem hJm hn hδ hrem hρ hζ hr hcov
    hF hframe hs1 hsR hR hnrem hJ hfJ hf hfs hbad hesc hloss
  let I : Set (Slots (B := B) Λ) := {v | v.1.val ∈ F}
  let H : (T → Bool) → ℕ → Set (Slots (B := B) Λ) :=
    fun base i => holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i))
  let A : (T → Bool) → ℕ → Matrix (Slots (B := B) Λ) (Slots (B := B) Λ) ℝ :=
    fun base i => prefixMatrix (fun l => exposedStep s a b base pins I p (r l)) (c i)
  let P := fun base i => euclideanMap (A base i)
  let W := Exposure.layerMass s a b pins p
  have hW : ∀ base, 0 ≤ W base := layerMass_nonneg s a b pins p hp
  have hW1 : ∑ base, W base = 1 := layerMass_sum s a b pins p hp
  let eta : EuclideanSpace ℝ (Slots (B := B) Λ) := indicatorVector J
  let g := fun base => f base - eta
  have hA (base : T → Bool) (i : ℕ) : MatrixContraction.DoublySubstochastic (A base i) :=
    prefix_substochastic _ _ (fun l _ => exposedStep_substochastic s a b base pins I p hp (r l))
  have hP (base : T → Bool) (i : ℕ) (v) :
      exposedSweep s a b base pins I p r (c i) v = P base i v := exposedSweep_prefix ..
  have hnorm (base : T → Bool) (i : ℕ) (v : EuclideanSpace ℝ (Slots (B := B) Λ)) :
      ‖P base i v‖ ≤ ‖v‖ := euclideanMap_contraction _ (hA base i) v
  have hf_eq (base) : f base = eta + g base := by simp [g]
  -- the four kinds of starting vectors are admissible
  have heta1 : ∀ j, 0 ≤ eta.ofLp j ∧ eta.ofLp j ≤ 1 := by
    intro j
    by_cases hj : j ∈ J <;> simp [eta, indicatorVector, hj]
  have heta0 : ∀ (base : T → Bool) (j),
      j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I → eta.ofLp j = 0 := by
    intro base j hj
    have hjJ : j ∉ J := fun h => hj (hJ base j h)
    simp [eta, indicatorVector, hjJ]
  have hg_coord (base j) : (g base).ofLp j = if j ∈ J then 0 else (f base).ofLp j := by
    by_cases hj : j ∈ J
    · simp [g, eta, indicatorVector, hj, hfJ base j hj]
    · simp [g, eta, indicatorVector, hj]
  have hg1 : ∀ base j, 0 ≤ (g base).ofLp j ∧ (g base).ofLp j ≤ 1 := by
    intro base j
    rw [hg_coord]
    split_ifs
    exacts [⟨le_rfl, zero_le_one⟩, hf base j]
  have hg0 : ∀ base j,
      j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I →
        (g base).ofLp j = 0 := by
    intro base j hj
    rw [hg_coord]
    split_ifs
    exacts [rfl, hfs base j hj]
  have hpt0 (l : J) : ∀ (base : T → Bool) (j),
      j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I →
        (pt l.val).ofLp j = 0 := by
    intro base j hj
    have hne : j ≠ l.val := fun h => hj (h ▸ hJ base l.val l.property)
    simp only [pt, Pi.single_eq_of_ne hne]
  -- the energy balance in the form of sequences
  have hbalance (h : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
      (h1 : ∀ base j, 0 ≤ (h base).ofLp j ∧ (h base).ofLp j ≤ 1)
      (h0 : ∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I →
        (h base).ofLp j = 0) (i : ℕ) (hi : i < n) :
      2 * δ * (∑ base, W base *
          Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (h base))) ≤
        ∑ base, W base * ‖P base i (h base)‖ ^ 2 -
          ∑ base, W base * ‖P base (i + 1) (h base)‖ ^ 2 + rem := by
    have h2 := hloss h h1 h0 ⟨i, hi⟩
    simp only [mul_sub, Finset.sum_sub_distrib] at h2
    simpa only [← hP] using h2
  have hbounds (h : EuclideanSpace ℝ (Slots (B := B) Λ))
      (h1 : ∀ j, 0 ≤ h.ofLp j ∧ h.ofLp j ≤ 1) (base i) :
      ∀ j, 0 ≤ (P base i h).ofLp j ∧ (P base i h).ofLp j ≤ 1 :=
    euclideanMap_bounds _ (hA base i) h h1
  have hsupp (h : EuclideanSpace ℝ (Slots (B := B) Λ)) (base : T → Bool)
      (h0 : ∀ j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I →
        h.ofLp j = 0) (i : ℕ) (j) (hj : j.1.val ∉ F) : (P base i h).ofLp j = 0 := by
    rw [← hP]
    exact exposedSweep_supported s a b base pins I p r (c i) (fun l _ => hr l) h h0 j
      (fun hh => hj hh.2)
  have hcolumn (l : J) (base : T → Bool) (i : ℕ) (j) (hj : A base i j l.val ≠ 0) :
      j ∈ H base i := by
    by_contra hn
    exact hj (exposedPrefix_column_support s a b base pins I p r (c i) (fun l _ => hr l) l.val
      (hJ base l.val l.property) j (fun hh => hn hh.1))
  have hcol_coord (l : J) (base : T → Bool) (i : ℕ) (j) :
      (P base i (pt l.val)).ofLp j = A base i j l.val := euclideanMap_single _ _ _
  have hen (h : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ)) (i : ℕ) :
      0 ≤ ∑ base, W base * Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (h base)) :=
    Finset.sum_nonneg fun base _ =>
      mul_nonneg (hW base) (Weighted.weightedEnergy_nonneg _ _ _ _ _ hcov.nonneg _)
  have hcolsq (l : J) (base : T → Bool) (i : ℕ) :
      ∑ j, A base i j l.val ^ 2 = ‖P base i (pt l.val)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [hcol_coord]
  -- the averaged pairing of a propagated point mass
  have hpair (l : J) (v : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ)) (i : ℕ) (hi : i < n)
      (hv1 : ∀ base j, 0 ≤ (v base).ofLp j ∧ (v base).ofLp j ≤ 1)
      (hv0 : ∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I →
        (v base).ofLp j = 0) (t : ℕ) (ht : 1 ≤ t) (htR : t ^ 2 ≤ R) :
      ∃ y ≥ 0, ∑ base, W base * ∑ j, A base i j l.val * (P base i (v base)).ofLp j ≤
          ρ + ζ + y ∧
        y ^ 2 ≤ K * w₀⁻¹ * (∑ base, W base *
            Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (v base))) *
          ((t : ℝ) ^ 2 * (Fintype.card B * ∑ base, W base * ‖P base i (pt l.val)‖ ^ 2) +
            ((t : ℝ) ^ (k - 1))⁻¹) := by
    have h := hpairing (T → Bool) W Λ F (fun base => H base i) (x l.val)
      (fun base j => A base i j l.val) (fun base => P base i (v base)) R t a₀ b₀ w q w₀ ρ ζ hW hW1
      hw₀ hcov hF hframe (fun base j hj => hsupp (v base) base (hv0 base) i j hj)
      (fun base j => (hA base i).nonneg j l.val) (fun base => (hA base i).col l.val)
      (fun base j hj => hcolumn l base i j hj) (fun base => hbounds (v base) (hv1 base) base i)
      hR ht htR (hbad ⟨i, hi⟩ l) (hesc ⟨i, hi⟩ l)
    have hfactor : K * (∑ base, W base * (w₀⁻¹ *
          Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (v base)))) =
        K * w₀⁻¹ * ∑ base, W base *
          Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (v base)) := by
      rw [mul_assoc, Finset.mul_sum (a := w₀⁻¹)]
      exact congrArg (K * ·) (Finset.sum_congr rfl fun base _ => mul_left_comm _ _ _)
    simpa only [hcolsq, hfactor] using h
  have hmain := hnum J (ρ + ζ) δ rem (δ * n) (∑ base, W base * ‖f base‖ ^ 2) n R
    (fun l i => ∑ base, W base * ‖P base i (pt l.val)‖ ^ 2)
    (fun l i => ∑ base, W base *
      Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (pt l.val)))
    (fun l i => ∑ base, W base * ∑ j, A base i j l.val * (P base i (g base)).ofLp j)
    (fun i => ∑ base, W base * ‖P base i (f base)‖ ^ 2)
    (fun i => ∑ base, W base * ‖P base i eta‖ ^ 2)
    (fun i => ∑ base, W base * ‖P base i (g base)‖ ^ 2)
    (fun i => ∑ base, W base * Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (f base)))
    (fun i => ∑ base, W base * Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i eta))
    (fun i => ∑ base, W base * Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (g base)))
    (by rw [Fintype.card_coe]; exact hJm) (add_nonneg hρ hζ) hδ hrem hn rfl hs1 hsR hnrem
    (by
      intro l i
      have h1 (base) : ‖P base i (pt l.val)‖ ^ 2 ≤ 1 := by
        rw [← hcolsq]
        calc ∑ j, A base i j l.val ^ 2 ≤ ∑ j, A base i j l.val := by
              apply Finset.sum_le_sum
              intro j _
              have e1 := (hA base i).nonneg j l.val
              have e2 := (hbounds (pt l.val) (pt_bounds l.val) base i j).2
              rw [hcol_coord] at e2
              nlinarith
          _ ≤ 1 := (hA base i).col l.val
      calc _ ≤ ∑ base, W base * 1 :=
            Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (h1 base) (hW base)
        _ = 1 := by simpa using hW1)
    (fun l i => hen (fun _ => pt l.val) i)
    (fun l i hi => hbalance (fun _ => pt l.val) (fun _ => pt_bounds l.val) (hpt0 l) i hi)
    (by
      intro l i hi t ht htR
      have h := hpair l (fun _ => pt l.val) i hi (fun _ => pt_bounds l.val) (hpt0 l) t ht htR
      have h1 (base) : ∑ j, A base i j l.val * (P base i (pt l.val)).ofLp j =
          ‖P base i (pt l.val)‖ ^ 2 := by
        rw [← hcolsq]
        exact Finset.sum_congr rfl fun j _ => by rw [hcol_coord]; ring
      simpa only [h1] using h)
    (fun l i hi t ht htR => hpair l g i hi hg1 hg0 t ht htR)
    (fun i => Finset.sum_nonneg fun base _ => mul_nonneg (hW base) (sq_nonneg _))
    (fun i => hen g i)
    (fun i hi => hbalance f hf hfs i hi)
    (fun i hi => hbalance (fun _ => eta) (fun _ => heta1) heta0 i hi)
    (fun i hi => hbalance g hg1 hg0 i hi)
    (by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro base _
      have h1 := weightedEnergy_sub_le (H base i) a₀ b₀ w q hcov.nonneg (P base i (f base))
        (P base i eta) (P base i (g base)) (by rw [← map_add, ← hf_eq])
      have h2 := mul_le_mul_of_nonneg_left h1 (hW base)
      linarith)
    (by
      intro i _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro base _
      have h1 := mul_le_mul_of_nonneg_left (indicator_norm_le (A base i) J) (hW base)
      refine h1.trans (le_of_eq ?_)
      rw [← Finset.mul_sum]
      ring)
    (by
      intro i _
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro base _
      have h1 : ‖P base i (f base)‖ ^ 2 = ‖P base i eta‖ ^ 2 +
          2 * ⟪P base i eta, P base i (g base)⟫ + ‖P base i (g base)‖ ^ 2 := by
        conv_lhs => rw [hf_eq, map_add]
        exact norm_add_sq_real _ _
      have h2 := indicatorVector_pairing (A base i) J (P base i (g base))
      rw [h1, show ⟪P base i eta, P base i (g base)⟫ = _ from h2, ← Finset.mul_sum]
      apply le_of_eq
      ring)
    (by
      rw [Fintype.card_coe]
      have h1 (base) : (J.card : ℝ) + ‖P base 0 (g base)‖ ^ 2 ≤ ‖f base‖ ^ 2 := by
        have e1 : ‖f base‖ ^ 2 = ‖eta‖ ^ 2 + 2 * ⟪eta, g base⟫ + ‖g base‖ ^ 2 := by
          conv_lhs => rw [hf_eq]
          exact norm_add_sq_real _ _
        have e2 : ⟪eta, g base⟫ = 0 := indicatorVector_orth J (f base) (hfJ base)
        have e3 : ‖eta‖ ^ 2 = (J.card : ℝ) := indicatorVector_sq J
        have e4 : ‖P base 0 (g base)‖ ^ 2 ≤ ‖g base‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm base 0 (g base)) 2
        rw [e1, e2, e3]
        linarith
      calc (J.card : ℝ) + ∑ base, W base * ‖P base 0 (g base)‖ ^ 2
          = ∑ base, W base * ((J.card : ℝ) + ‖P base 0 (g base)‖ ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib]
            rw [← Finset.sum_mul, hW1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (h1 base) (hW base))
  rw [Fintype.card_coe] at hmain
  refine hmain.trans (le_of_eq ?_)
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp only [← hP]
  rfl

end HeisenbergDyson.Range
