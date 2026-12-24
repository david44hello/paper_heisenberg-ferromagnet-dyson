-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Pairing
public import HeisenbergDyson.LeakageNumerics
public import OAI.MathematicalPhysics.Heisenberg.CutContractions

@[expose] public section

/-!
# The sharp loss of an exposed sweep

A half period of `n` rounds at rate `δ` loses, on average over the exposures, at least
`|J| - C (ρ + ζ + (δ n) ^ (- d / 2))` of the square norm of every admissible test function that is
one on `J`. Here `ρ` bounds the averaged probability of an irregular slice and `ζ` the averaged mass
that leaves the ball of radius `R`; `d = k + 1 ≥ 3`.
-/

noncomputable section
open scoped Classical BigOperators RealInnerProductSpace
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.RoutedFlow OAI.Heisenberg.SpatialFrame OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure OAI.Heisenberg.Flow

namespace HeisenbergDyson.Sharp
open HeisenbergDyson.Numerics HeisenbergDyson.Pairing

variable {k : ℕ}

/-- The pairing bound, averaged over a finite probability space. -/
theorem mean_pairing (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ)
      (Λ F : Finset (ZSite k)) (H : Ω → Set (Slots (B := B) Λ)) (x : ZSite k)
      (μ : Ω → Slots (B := B) Λ → ℝ) (v : Ω → EuclideanSpace ℝ (Slots (B := B) Λ)) (R r : ℕ)
      (a b : ℕ → Slots (B := B) Λ) (q : ℕ) (e : Fin q ≃ Edges Step Λ) (ρ ζ : ℝ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
      (∀ i : Fin q, a i = (e i).val.1) → (∀ i : Fin q, b i = (e i).val.2) →
      F ⊆ Λ → (∀ z ∈ F, ∀ w, Step z w → w ∈ Λ) →
      (∀ ω j, j.1.val ∉ F → (v ω).ofLp j = 0) →
      (∀ ω j, 0 ≤ μ ω j) → (∀ ω, ∑ j, μ ω j ≤ 1) → (∀ ω j, μ ω j ≠ 0 → j ∈ H ω) →
      (∀ ω j, 0 ≤ (v ω).ofLp j ∧ (v ω).ofLp j ≤ 1) →
      R₀ ≤ R → 1 ≤ r → r ^ 2 ≤ R →
      (∑ ω, w ω * (if ¬Regular (blocked Λ (H ω)) x R M (1 / (100 * (k + 1 : ℝ)))
        then (1 : ℝ) else 0)) ≤ ρ →
      (∑ ω, w ω * ∑ j, if (R : ℝ) < dist j.1.val x then μ ω j else 0) ≤ ζ →
      ∃ p ≥ 0, ∑ ω, w ω * ∑ j, μ ω j * (v ω).ofLp j ≤ ρ + ζ + p ∧
        p ^ 2 ≤ K * (∑ ω, w ω * MeshPair.quietEnergy (H ω) a b q (v ω)) *
          ((r : ℝ) ^ 2 * (Fintype.card B * ∑ ω, w ω * ∑ j, μ ω j ^ 2) +
            ((r : ℝ) ^ (k - 1))⁻¹) := by
  obtain ⟨M, K, hK, R₀, hslot⟩ := slot_pairing (k := k) hk
  refine ⟨M, K, hK, R₀, ?_⟩
  intro Ω _ w Λ F H x μ v R r a b q e ρ ζ hw hw1 ha hb hF hframe hvF hμ hmass hμH hv hR hr hrR
    hbad hesc
  set σ : ℝ := ((r : ℝ) ^ (k - 1))⁻¹ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  let Reg : Ω → Prop := fun ω => Regular (blocked Λ (H ω)) x R M (1 / (100 * (k + 1 : ℝ)))
  let pr : Ω → ℝ := fun ω =>
    if Reg ω then ∑ j, (if dist j.1.val x ≤ R then μ ω j else 0) * (v ω).ofLp j else 0
  have hpr0 (ω) : 0 ≤ pr ω := by
    dsimp only [pr]
    split_ifs
    · apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg _ (hv ω j).1
      split_ifs
      exacts [hμ ω j, le_rfl]
    · exact le_rfl
  have hen (ω) : 0 ≤ MeshPair.quietEnergy (H ω) a b q (v ω) := MeshPair.quietEnergy_nonneg _ _ _ _ _
  have hsq (ω) : 0 ≤ ∑ j, μ ω j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hprsq (ω) : pr ω ^ 2 ≤ K * MeshPair.quietEnergy (H ω) a b q (v ω) *
      ((r : ℝ) ^ 2 * (Fintype.card B * ∑ j, μ ω j ^ 2) + σ) := by
    by_cases hreg : Reg ω
    · dsimp only [pr]
      rw [if_pos hreg]
      exact hslot B Λ F (H ω) x (μ ω) (v ω) R r a b q e ha hb hF hframe (hvF ω) (hμ ω) (hmass ω)
        (hμH ω) (fun j => (hv ω j).1) hR hr hrR hreg
    · dsimp only [pr]
      rw [if_neg hreg, zero_pow two_ne_zero]
      have := hen ω
      have := hsq ω
      positivity
  have hpoint (ω) : ∑ j, μ ω j * (v ω).ofLp j ≤
      (if ¬Reg ω then (1 : ℝ) else 0) + (∑ j, if (R : ℝ) < dist j.1.val x then μ ω j else 0) +
        pr ω := by
    have hout : 0 ≤ ∑ j, if (R : ℝ) < dist j.1.val x then μ ω j else 0 := by
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      exacts [hμ ω j, le_rfl]
    by_cases hreg : Reg ω
    · dsimp only [pr]
      rw [if_pos hreg, if_neg (not_not.mpr hreg), zero_add, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hd : dist j.1.val x ≤ R
      · rw [if_pos hd, if_neg (not_lt.mpr hd), zero_add]
      · rw [if_neg hd, if_pos (not_le.mp hd), zero_mul, add_zero]
        exact mul_le_of_le_one_right (hμ ω j) (hv ω j).2
    · dsimp only [pr]
      rw [if_neg hreg, if_pos hreg, add_zero]
      have : ∑ j, μ ω j * (v ω).ofLp j ≤ ∑ j, μ ω j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hμ ω j) (hv ω j).2
      linarith [hmass ω]
  refine ⟨∑ ω, w ω * pr ω, Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hpr0 ω), ?_, ?_⟩
  · refine (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hw ω)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (add_le_add hbad hesc) le_rfl
  · have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun ω => w ω * pr ω)
      (f := fun ω => w ω * (K * MeshPair.quietEnergy (H ω) a b q (v ω)))
      (g := fun ω => w ω * ((r : ℝ) ^ 2 * (Fintype.card B * ∑ j, μ ω j ^ 2) + σ))
      (fun ω _ => mul_nonneg (hw ω) (mul_nonneg hK (hen ω)))
      (fun ω _ => mul_nonneg (hw ω) (by have := hsq ω; positivity))
      (fun ω _ => by
        have := mul_le_mul_of_nonneg_left (hprsq ω) (sq_nonneg (w ω))
        calc _ = w ω ^ 2 * pr ω ^ 2 := by ring
          _ ≤ _ := this
          _ = _ := by ring)
    refine h1.trans (le_of_eq ?_)
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    · simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hw1, one_mul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring

/-- The point mass at a slot. -/
def pt {V : Type} [Fintype V] [DecidableEq V] (j : V) : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single j (1 : ℝ))

lemma pt_bounds {V : Type} [Fintype V] [DecidableEq V] (j i : V) : 0 ≤ (pt j).ofLp i ∧ (pt j).ofLp i ≤ 1 := by
  by_cases h : i = j
  · subst h; simp [pt]
  · simp only [pt, Pi.single_eq_of_ne h]
    norm_num

lemma indicator_coord {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (J : Finset V) (v : V) :
    (euclideanMap A (indicatorVector J)).ofLp v = ∑ j : J, A v j.val := by
  rw [euclideanMap_apply]
  simp only [Matrix.mulVec, dotProduct, indicatorVector, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact (Finset.sum_coe_sort J (fun j => A v j)).symm

lemma indicator_norm_le {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (J : Finset V) :
    ‖euclideanMap A (indicatorVector J)‖ ^ 2 ≤
      Fintype.card J * ∑ j : J, ‖euclideanMap A (pt j.val)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [indicator_coord]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : J => A v j.val)).trans
    (le_of_eq ?_)
  rw [Finset.card_univ]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [pt, euclideanMap_single]

lemma quietEnergy_sub_le {V : Type} [Fintype V] (H : Set V) (a b : ℕ → V) (q : ℕ)
    (u v g : EuclideanSpace ℝ V) (h : u = v + g) :
    MeshPair.quietEnergy H a b q g ≤
      2 * MeshPair.quietEnergy H a b q u + 2 * MeshPair.quietEnergy H a b q v := by
  unfold MeshPair.quietEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · subst h
    simp only [PiLp.add_apply]
    nlinarith [sq_nonneg ((v.ofLp (a i) + g.ofLp (a i) - (v.ofLp (b i) + g.ofLp (b i))) +
      (v.ofLp (a i) - v.ofLp (b i)))]
  · simp

set_option maxHeartbeats 1600000 in
/-- **The sharp loss of an exposed sweep.** -/
theorem sharp_prefix_leakage (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] (m : ℕ) :
    ∃ M : ℕ, ∃ C ≥ 0, ∃ R₀ : ℕ, ∀ (T : Type) [Fintype T]
      (Λ F : Finset (ZSite k)) (s : Equiv.Perm T)
      (a b : T → Slots (B := B) Λ) (p : T → ℝ)
      (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (pins : Set (T × Slots (B := B) Λ))
      (r : ℕ → T) (c : ℕ → ℕ) (J : Finset (Slots (B := B) Λ))
      (f : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (q n R : ℕ) (e : Fin q ≃ Edges Step Λ)
      (δ ρ ζ rem : ℝ),
      J.card ≤ m → 2 ≤ n → 0 < δ → 0 ≤ rem → 0 ≤ ρ → 0 ≤ ζ → (∀ j, r (j + 1) = s (r j)) →
      (∀ i : Fin q, a₀ i = (e i).val.1) → (∀ i : Fin q, b₀ i = (e i).val.2) →
      F ⊆ Λ → (∀ z ∈ F, ∀ w, Step z w → w ∈ Λ) →
      1 ≤ δ * n → 4 * (δ * n) ≤ R → R₀ ≤ R → n * rem ≤ tau k (δ * n) →
      (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∧
        j.1.val ∈ F) →
      (∀ base j, j ∈ J → (f base).ofLp j = 1) →
      (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
      (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩
        {j | j.1.val ∈ F} → (f base).ofLp j = 0) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (if ¬Regular (blocked Λ (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i))))
          j.val.1.val R M (1 / (100 * (k + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (∑ v, if (R : ℝ) < dist v.1.val j.val.1.val then
          prefixMatrix (fun l => exposedStep s a b base pins {v | v.1.val ∈ F} p (r l)) (c i) v
            j.val else 0)) ≤ ζ) →
      (∀ h : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ),
        (∀ base j, 0 ≤ (h base).ofLp j ∧ (h base).ofLp j ≤ 1) →
        (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩
          {j | j.1.val ∈ F} → (h base).ofLp j = 0) →
        ∀ i : Fin n, 2 * δ * (∑ base, Exposure.layerMass s a b pins p base *
          MeshPair.quietEnergy (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i)))
            a₀ b₀ q (exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c i) (h base))) ≤
          (∑ base, Exposure.layerMass s a b pins p base *
            (‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c i) (h base)‖ ^ 2 -
              ‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c (i + 1)) (h base)‖ ^ 2)) +
            rem) →
      (J.card : ℝ) - C * (ρ + ζ + tau k (δ * n)) ≤
        ∑ base, Exposure.layerMass s a b pins p base *
          (‖f base‖ ^ 2 -
            ‖exposedSweep s a b base pins {v | v.1.val ∈ F} p r (c n) (f base)‖ ^ 2) := by
  obtain ⟨M, K, hK, R₀, hpairing⟩ := mean_pairing (k := k) hk B
  obtain ⟨C, hC, hnum⟩ := loss_lower k hk K (Fintype.card B) hK (Nat.cast_nonneg _) m
  refine ⟨M, C, hC, R₀, ?_⟩
  intro T _ Λ F s a b p hp pins r c J f a₀ b₀ q n R e δ ρ ζ rem hJm hn hδ hrem hρ hζ hr ha hb
    hF hframe hs1 hsR hR hnrem hJ hfJ hf hfs hbad hesc hloss
  let I : Set (Slots (B := B) Λ) := {v | v.1.val ∈ F}
  let H : (T → Bool) → ℕ → Set (Slots (B := B) Λ) :=
    fun base i => holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i))
  let A : (T → Bool) → ℕ → Matrix (Slots (B := B) Λ) (Slots (B := B) Λ) ℝ :=
    fun base i => prefixMatrix (fun l => exposedStep s a b base pins I p (r l)) (c i)
  let P := fun base i => euclideanMap (A base i)
  let w := Exposure.layerMass s a b pins p
  have hw : ∀ base, 0 ≤ w base := layerMass_nonneg s a b pins p hp
  have hw1 : ∑ base, w base = 1 := layerMass_sum s a b pins p hp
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
      2 * δ * (∑ base, w base * MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i (h base))) ≤
        ∑ base, w base * ‖P base i (h base)‖ ^ 2 -
          ∑ base, w base * ‖P base (i + 1) (h base)‖ ^ 2 + rem := by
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
      0 ≤ ∑ base, w base * MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i (h base)) :=
    Finset.sum_nonneg fun base _ => mul_nonneg (hw base) (MeshPair.quietEnergy_nonneg _ _ _ _ _)
  have hcolsq (l : J) (base : T → Bool) (i : ℕ) :
      ∑ j, A base i j l.val ^ 2 = ‖P base i (pt l.val)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [hcol_coord]
  -- the averaged pairing of a propagated point mass
  have hpair (l : J) (v : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ)) (i : ℕ) (hi : i < n)
      (hv1 : ∀ base j, 0 ≤ (v base).ofLp j ∧ (v base).ofLp j ≤ 1)
      (hv0 : ∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∩ I →
        (v base).ofLp j = 0) (t : ℕ) (ht : 1 ≤ t) (htR : t ^ 2 ≤ R) :
      ∃ x ≥ 0, ∑ base, w base * ∑ j, A base i j l.val * (P base i (v base)).ofLp j ≤
          ρ + ζ + x ∧
        x ^ 2 ≤ K * (∑ base, w base *
            MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i (v base))) *
          ((t : ℝ) ^ 2 * (Fintype.card B * ∑ base, w base * ‖P base i (pt l.val)‖ ^ 2) +
            ((t : ℝ) ^ (k - 1))⁻¹) := by
    have h := hpairing (T → Bool) w Λ F (fun base => H base i) l.val.1.val
      (fun base j => A base i j l.val) (fun base => P base i (v base)) R t a₀ b₀ q e ρ ζ hw hw1
      ha hb hF hframe (fun base j hj => hsupp (v base) base (hv0 base) i j hj)
      (fun base j => (hA base i).nonneg j l.val) (fun base => (hA base i).col l.val)
      (fun base j hj => hcolumn l base i j hj) (fun base => hbounds (v base) (hv1 base) base i)
      hR ht htR (hbad ⟨i, hi⟩ l) (hesc ⟨i, hi⟩ l)
    simpa only [hcolsq] using h
  have hmain := hnum J (ρ + ζ) δ rem (δ * n) (∑ base, w base * ‖f base‖ ^ 2) n R
    (fun l i => ∑ base, w base * ‖P base i (pt l.val)‖ ^ 2)
    (fun l i => ∑ base, w base * MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i (pt l.val)))
    (fun l i => ∑ base, w base * ∑ j, A base i j l.val * (P base i (g base)).ofLp j)
    (fun i => ∑ base, w base * ‖P base i (f base)‖ ^ 2)
    (fun i => ∑ base, w base * ‖P base i eta‖ ^ 2)
    (fun i => ∑ base, w base * ‖P base i (g base)‖ ^ 2)
    (fun i => ∑ base, w base * MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i (f base)))
    (fun i => ∑ base, w base * MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i eta))
    (fun i => ∑ base, w base * MeshPair.quietEnergy (H base i) a₀ b₀ q (P base i (g base)))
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
      calc _ ≤ ∑ base, w base * 1 :=
            Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (h1 base) (hw base)
        _ = 1 := by simpa using hw1)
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
    (fun i => Finset.sum_nonneg fun base _ => mul_nonneg (hw base) (sq_nonneg _))
    (fun i => hen g i)
    (fun i hi => hbalance f hf hfs i hi)
    (fun i hi => hbalance (fun _ => eta) (fun _ => heta1) heta0 i hi)
    (fun i hi => hbalance g hg1 hg0 i hi)
    (by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro base _
      have h1 := quietEnergy_sub_le (H base i) a₀ b₀ q (P base i (f base)) (P base i eta)
        (P base i (g base)) (by rw [← map_add, ← hf_eq])
      have h2 := mul_le_mul_of_nonneg_left h1 (hw base)
      linarith)
    (by
      intro i _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro base _
      have h1 := mul_le_mul_of_nonneg_left (indicator_norm_le (A base i) J) (hw base)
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
      calc (J.card : ℝ) + ∑ base, w base * ‖P base 0 (g base)‖ ^ 2
          = ∑ base, w base * ((J.card : ℝ) + ‖P base 0 (g base)‖ ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib]
            rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left (h1 base) (hw base))
  rw [Fintype.card_coe] at hmain
  refine hmain.trans (le_of_eq ?_)
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp only [← hP]
  rfl

end HeisenbergDyson.Sharp
