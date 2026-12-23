-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusPairing
public import HeisenbergDyson.TorusLocal
public import HeisenbergDyson.RangePins

@[expose] public section

/-!
# The loss of one half period on the torus
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular OAI.Heisenberg.RoutedFlow
  OAI.Heisenberg.Flow HeisenbergDyson.Range

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

/-- Cauchy-Schwarz for a finite probability weight: the mean is at most the root mean square. -/
private lemma weighted_mean_le_sqrt {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (hW1 : ∑ ω, W ω = 1) (x : Ω → ℝ) (hx : ∀ ω, 0 ≤ x ω) :
    ∑ ω, W ω * x ω ≤ Real.sqrt (∑ ω, W ω * x ω ^ 2) := by
  let μ : ℝ := ∑ ω, W ω * x ω
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun ω _ => mul_nonneg (hW ω) (hx ω)
  have hvar : 0 ≤ ∑ ω, W ω * (x ω - μ) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hW ω) (sq_nonneg _)
  have hexp : ∑ ω, W ω * (x ω - μ) ^ 2 = (∑ ω, W ω * x ω ^ 2) - μ ^ 2 := by
    have h1 : ∀ ω, W ω * (x ω - μ) ^ 2 = W ω * x ω ^ 2 - 2 * μ * (W ω * x ω) + μ ^ 2 * W ω := by
      intro ω; ring
    calc ∑ ω, W ω * (x ω - μ) ^ 2
        = ∑ ω, (W ω * x ω ^ 2 - 2 * μ * (W ω * x ω) + μ ^ 2 * W ω) :=
          Finset.sum_congr rfl fun ω _ => h1 ω
      _ = (∑ ω, W ω * x ω ^ 2) - 2 * μ * (∑ ω, W ω * x ω) + μ ^ 2 * (∑ ω, W ω) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ ω, W ω * x ω ^ 2) - μ ^ 2 := by
          rw [hW1]; change (∑ ω, W ω * x ω ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _; ring
  have hsq : μ ^ 2 ≤ ∑ ω, W ω * x ω ^ 2 := by linarith
  calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ).symm
    _ ≤ Real.sqrt (∑ ω, W ω * x ω ^ 2) := Real.sqrt_le_sqrt hsq

/-- The loss of an exposed sweep on the torus for a set of slots of slow growth. -/
private theorem torus_prefix (hk : 2 ≤ k) (ch : Charts C) (B : Type) [Fintype B] [Nonempty B]
    (A : ℝ) (hA : 0 ≤ A) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ R : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (T : Type) [Fintype T] (s : Equiv.Perm T)
      (a b : T → TSlots (k + 1) L B) (p : T → ℝ)
      (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (pins : Set (T × TSlots (k + 1) L B))
      (r : ℕ → T) (c : ℕ → ℕ) (J : Finset (TSlots (k + 1) L B))
      (f : (T → Bool) → EuclideanSpace ℝ (TSlots (k + 1) L B))
      (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ) (q n : ℕ)
      (δ ρ ζ rem : ℝ),
      0 < n → 0 < δ → 0 ≤ rem → (∀ j, r (j + 1) = s (r j)) →
      TorusPattern C a₀ b₀ w q w₀ →
      (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base pins (r 0) ∧
        j ∈ realSlots (k + 1) L B) →
      (∀ base j, j ∈ J → (f base).ofLp j = 1) →
      (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
      (∀ z u, 0 ≤ u → ((Finset.univ.filter fun j : J => dist (pos j.val.1) z ≤ u).card : ℝ) ≤
        A * (1 + u) ^ ((1 : ℝ) / 100)) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (if RegularAt ch (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i)))
          j.val.1 R M then (0 : ℝ) else 1)) ≤ ρ) →
      (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b pins p base *
        (∑ v, if NearAt ch j.val.1 R v.1 then 0 else
          prefixMatrix (fun l => exposedStep s a b base pins (realSlots (k + 1) L B) p (r l))
            (c i) v j.val)) ≤ ζ) →
      (∀ i : Fin n, 2 * δ * (∑ base, Exposure.layerMass s a b pins p base *
          Weighted.weightedEnergy
            (holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i)))
            a₀ b₀ w q (exposedSweep s a b base pins (realSlots (k + 1) L B) p r (c i) (f base))) ≤
          (∑ base, Exposure.layerMass s a b pins p base *
            (‖exposedSweep s a b base pins (realSlots (k + 1) L B) p r (c i) (f base)‖ ^ 2 -
              ‖exposedSweep s a b base pins (realSlots (k + 1) L B) p r (c (i + 1)) (f base)‖ ^ 2)) +
            rem) →
      (J.card : ℝ) - 2 * ((ρ + ζ) * J.card) -
          2 * (K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * J.card) / (δ * n) - n * rem ≤
        (∑ base, Exposure.layerMass s a b pins p base *
          (‖f base‖ ^ 2 -
            ‖exposedSweep s a b base pins (realSlots (k + 1) L B) p r (c n) (f base)‖ ^ 2)) +
          K * J.card * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) *
            Real.sqrt (∑ base, Exposure.layerMass s a b pins p base * ‖f base‖ ^ 2) := by
  obtain ⟨M, K₀, hK₀, hpair⟩ := torus_pair hk ch B A hA w₀ hw₀
  refine ⟨M, 2 * K₀, by positivity, ?_⟩
  intro R
  filter_upwards [hpair R] with L hpairL
  intro _ T _ s a b p hp pins r c J f a₀ b₀ w q n δ ρ ζ rem hn hδ hrem hr hpat hJ hfJ hf
    hg hbad hesc hloss
  let I : Set (TSlots (k + 1) L B) := realSlots (k + 1) L B
  let H : (T → Bool) → ℕ → Set (TSlots (k + 1) L B) :=
    fun base i => holeCut s (fun l => Equiv.swap (a l) (b l)) base pins (r (c i))
  let Ap : (T → Bool) → ℕ → Matrix (TSlots (k + 1) L B) (TSlots (k + 1) L B) ℝ :=
    fun base i => prefixMatrix (fun l => exposedStep s a b base pins I p (r l)) (c i)
  let P := fun base i => euclideanMap (Ap base i)
  let W := Exposure.layerMass s a b pins p
  have hW : ∀ base, 0 ≤ W base := layerMass_nonneg s a b pins p hp
  have hW1 : ∑ base, W base = 1 := layerMass_sum s a b pins p hp
  let eta : EuclideanSpace ℝ (TSlots (k + 1) L B) := indicatorVector J
  let g := fun base => f base - eta
  have hAp (base : T → Bool) (i : ℕ) : MatrixContraction.DoublySubstochastic (Ap base i) :=
    prefix_substochastic _ _ (fun l _ => exposedStep_substochastic s a b base pins I p hp (r l))
  have heq (base) : eta + g base = f base := by simp [g]
  have hP (base : T → Bool) (i : ℕ) :
      P base i (eta + g base) = exposedSweep s a b base pins I p r (c i) (f base) := by
    rw [heq]
    exact (exposedSweep_prefix ..).symm
  have hbounds (base : T → Bool) (i : ℕ) :
      ∀ j, 0 ≤ (P base i (eta + g base)).ofLp j ∧ (P base i (eta + g base)).ofLp j ≤ 1 := by
    rw [heq]
    exact euclideanMap_bounds _ (hAp base i) (f base) (hf base)
  have hcolumn (base : T → Bool) (i : ℕ) (j : TSlots (k + 1) L B) (l : J)
      (hj : Ap base i j l.val ≠ 0) : j ∈ H base i ∧ j ∈ I := by
    by_contra hh
    exact hj (exposedPrefix_column_support s a b base pins I p r (c i) (fun l _ => hr l) l.val
      (hJ base l.val l.property) j hh)
  have hex (base : T → Bool) (i : ℕ) :
      ∃ G : ℝ, G ^ 2 ≤ (K₀ * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * Fintype.card J) *
          Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (eta + g base)) ∧
        ∑ l : J, ∑ j, Ap base i j l.val * (P base i (eta + g base)).ofLp j ≤
          (∑ l : J, ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
            ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) +
          K₀ * Fintype.card J * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) *
            ‖P base i (eta + g base)‖ + G :=
    hpairL J (H base i) (fun l => l.val.1) (fun j l => Ap base i j l.val)
      (P base i (eta + g base)) a₀ b₀ w q hpat
      (fun j l => (hAp base i).nonneg j l.val) (fun l => (hAp base i).col l.val)
      (hcolumn base i) hg (hbounds base i)
  choose G hGsq hGsplit using hex
  let ℓ : ℝ := (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)
  have hℓ : 0 ≤ ℓ := Real.rpow_nonneg (Nat.cast_nonneg L) _
  let m : ℝ := Real.sqrt (∑ base, W base * ‖f base‖ ^ 2)
  let err : (T → Bool) → ℕ → ℝ := fun base i =>
    (∑ l : J, ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
      ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) +
    K₀ * (J.card : ℝ) * ℓ * ‖P base i (eta + g base)‖
  have hmain := FiniteLeakage.expected_ordered_leakage_moments W hW hW1 P n hn
    (fun base i _ v => euclideanMap_contraction _ (hAp base i) v) eta g
    (fun base => indicatorVector_orth J (f base) (hfJ base))
    (fun base i => Weighted.weightedEnergy (H base i) a₀ b₀ w q (P base i (eta + g base)))
    (fun base i => G base i)
    (fun base i => err base i)
    (2 * K₀ * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * J.card) δ
    ((ρ + ζ) * J.card + K₀ * J.card * ℓ * m) rem
    (by positivity) hδ hrem
    (fun base i => Weighted.weightedEnergy_nonneg _ _ _ _ _ hpat.nonneg _)
    (fun base i => by
      have h := hGsq base i
      rw [Fintype.card_coe] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_
        (Weighted.weightedEnergy_nonneg _ _ _ _ _ hpat.nonneg _))
      have h2 : K₀ ≤ 2 * K₀ := by linarith
      have hR : 0 ≤ (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hR) (Nat.cast_nonneg _))
    (fun base i => by
      have h1 := indicatorVector_pairing (Ap base i) J (P base i (eta + g base))
      refine h1.le.trans ?_
      have h2 := hGsplit base i
      rw [Fintype.card_coe] at h2
      exact h2)
    (fun i => by simpa only [hP] using hloss i)
    (fun i => by
      have hsplit : ∑ base, W base * err base i =
          (∑ base, W base * ∑ l : J,
            ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
              ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) +
          K₀ * (J.card : ℝ) * ℓ * ∑ base, W base * ‖P base i (eta + g base)‖ := by
        dsimp only [err]
        calc ∑ base, W base * ((∑ l : J,
              ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
                ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) +
              K₀ * (J.card : ℝ) * ℓ * ‖P base i (eta + g base)‖)
            = (∑ base, W base * ∑ l : J,
                ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
                  ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) +
              ∑ base, W base * (K₀ * (J.card : ℝ) * ℓ * ‖P base i (eta + g base)‖) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun base _ => mul_add _ _ _
          _ = _ := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun base _ => by ring
      have hfirst : (∑ base, W base * ∑ l : J,
          ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
            ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) ≤
          (ρ + ζ) * (J.card : ℝ) := by
        have h1 : (∑ base, W base * ∑ l : J,
            ((if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1) +
              ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val)) =
            ∑ l : J, ((∑ base, W base *
              (if RegularAt ch (H base i) l.val.1 R M then (0 : ℝ) else 1)) +
              ∑ base, W base *
                ∑ j, if NearAt ch l.val.1 R j.1 then 0 else Ap base i j l.val) := by
          refine (Finset.sum_congr rfl fun base _ => Finset.mul_sum _ _ _).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun base _ => mul_add _ _ _
        rw [h1]
        calc _ ≤ ∑ _l : J, (ρ + ζ) :=
              Finset.sum_le_sum fun l _ => add_le_add (hbad i l) (hesc i l)
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      have hnorm : ∑ base, W base * ‖P base i (eta + g base)‖ ≤ m := by
        calc ∑ base, W base * ‖P base i (eta + g base)‖
            ≤ ∑ base, W base * ‖f base‖ := by
              refine Finset.sum_le_sum fun base _ => mul_le_mul_of_nonneg_left ?_ (hW base)
              rw [heq base]
              exact euclideanMap_contraction (Ap base i) (hAp base i) (f base)
          _ ≤ m := weighted_mean_le_sqrt W hW hW1 (fun base => ‖f base‖) (fun base => norm_nonneg _)
      have hsecond : K₀ * (J.card : ℝ) * ℓ * ∑ base, W base * ‖P base i (eta + g base)‖ ≤
          K₀ * (J.card : ℝ) * ℓ * m :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg (mul_nonneg hK₀ (Nat.cast_nonneg _)) hℓ)
      rw [hsplit]
      exact add_le_add hfirst hsecond)
  have hn2 : ‖eta‖ ^ 2 = (J.card : ℝ) := indicatorVector_sq J
  rw [hn2] at hmain
  simp only [hP] at hmain
  simp only [heq] at hmain
  have hrearr :
      2 * ((ρ + ζ) * (J.card : ℝ) + K₀ * (J.card : ℝ) * ℓ * m) =
        2 * ((ρ + ζ) * (J.card : ℝ)) + (2 * K₀) * (J.card : ℝ) * ℓ * m := by ring
  rw [hrearr] at hmain
  dsimp only [W, I, ℓ, m] at hmain
  linarith

set_option maxHeartbeats 1600000 in
/-- **The loss of one half period on the torus**, for a set of slots of slow growth. The last error is
a small multiple of the norm of `f`. -/
theorem torus_leakage (hk : 2 ≤ k) (ch : Charts C) (B : Type) [Fintype B] [Nonempty B] (A : ℝ)
    (hA : 0 ≤ A) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ R : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (q : ℕ) [NeZero q]
      (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ) (_hpat : TorusPattern C a₀ b₀ w q w₀)
      (ε : ℝ), 0 < ε →
      ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → δ ≤ 2 →
      ∀ (T : Type) [Fintype T] (m Q : ℕ) [NeZero m]
        (s : Equiv.Perm T) (ι : Fin m ≃ T)
        (_hι : ∀ j, s (ι j) = ι (finRotate m j))
        (_hQ : 0 < Q) (_hqQ : q ≤ Q) (_hdiv : Q ∣ m)
        (a b : T → TSlots (k + 1) L B)
        (_hab : ∀ j : Fin m, j.val % Q < q →
          a (ι j) = a₀ (j.val % Q) ∧ b (ι j) = b₀ (j.val % Q))
        (_hsite : ∀ j : Fin m, q ≤ j.val % Q → (a (ι j)).1 = (b (ι j)).1)
        (p : T → ℝ) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
        (_hrate : ∀ j : Fin m, j.val % Q < q → p (ι j) = δ * w (j.val % Q) / 2)
        (P : Set (T × TSlots (k + 1) L B)) (t : Fin m)
        (J : Finset (TSlots (k + 1) L B))
        (f : (T → Bool) → EuclideanSpace ℝ (TSlots (k + 1) L B))
        (n r : ℕ) (ρ : ℝ),
        localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) A J →
        0 < n → Schedule.cut t Q n ≤ m →
        ch.scale * (1 + (C.range + 1) * r) ≤ R →
        (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∧
          j ∈ realSlots (k + 1) L B) →
        (∀ base j, j ∈ J → (f base).ofLp j = 1) →
        (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
        (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∩
          realSlots (k + 1) L B → (f base).ofLp j = 0) →
        (∀ (i : Fin n) (y : TorusSite (k + 1) L), (∑ base, Exposure.layerMass s a b P p base *
          (if RegularAt ch (holeCut s (fun l => Equiv.swap (a l) (b l)) base P
              (ι (Schedule.run t (Schedule.cut t Q i)))) y R M then (0 : ℝ) else 1)) ≤ ρ) →
        (J.card : ℝ) - 2 * ((ρ + ((n + 2 + r).choose r : ℝ) *
            (2 * (torusDegree C B : ℝ) * δ) ^ r) * J.card) -
            2 * (K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) * J.card) / ((δ / 2) * (n : ℝ)) -
            (n : ℝ) * (ε * δ * Fintype.card (TSlots (k + 1) L B) + δ ^ 2 * q ^ 2) ≤
        (∑ base, Exposure.layerMass s a b P p base *
          (‖f base‖ ^ 2 - ‖exposedSweep s a b base P (realSlots (k + 1) L B) p
            (fun l => ι (Schedule.run t l)) (Schedule.cut t Q n) (f base)‖ ^ 2)) +
          K * J.card * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) *
            Real.sqrt (∑ base, Exposure.layerMass s a b P p base * ‖f base‖ ^ 2) := by
  obtain ⟨M, K, hK, hflow⟩ := torus_prefix hk ch B A hA w₀ hw₀
  refine ⟨M, K, hK, ?_⟩
  intro R
  filter_upwards [hflow R] with L hflowL
  intro _ q _ a₀ b₀ w hpat ε hε
  filter_upwards [Weighted.weighted_round_energy a₀ b₀ q w hpat.ne
    (fun j hj => ⟨hpat.nonneg j hj, hpat.le_one j hj⟩) hε] with δ hδE
  intro hδ hδ2 T _ m Q _ s ι hι hQ hqQ hdiv a b hab hsite p hp hrate P t J f n r ρ hg hn hhor
    hRr hJ hfJ hf hs hbad
  let l : ℕ → T := fun i => ι (Schedule.run t i)
  let c : ℕ → ℕ := Schedule.cut t Q
  have hr : ∀ j, l (j + 1) = s (l j) := by intro j; simp only [l, Schedule.run_succ, ← hι]
  have hc (i : ℕ) : c i + q ≤ c (i + 1) := by
    dsimp only [c]
    rw [Schedule.cut_step]
    omega
  have hmod (i j : ℕ) (hj : j < q) : (Schedule.run t (c i + j)).val % Q = j := by
    rw [Schedule.cut_mod t hQ hdiv, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hqQ)]
  have ha : ∀ i j, j < q → a (l (c i + j)) = a₀ j := by
    intro i j hj
    have h := hab (Schedule.run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.1
  have hb : ∀ i j, j < q → b (l (c i + j)) = b₀ j := by
    intro i j hj
    have h := hab (Schedule.run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.2
  have hrate' : ∀ i j, j < q → p (l (c i + j)) = δ * w j / 2 := by
    intro i j hj
    have h := hrate (Schedule.run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h
  have hrate2 : ∀ j : Fin m, j.val % Q < q → 2 * p (ι j) ≤ δ := by
    intro j hj
    rw [hrate j hj]
    have := mul_le_mul_of_nonneg_left (hpat.le_one _ hj) hδ.le
    linarith
  have hg' : ∀ z u, 0 ≤ u →
      ((Finset.univ.filter fun j : J => dist (pos j.val.1) z ≤ u).card : ℝ) ≤
        A * (1 + u) ^ ((1 : ℝ) / 100) := by
    intro z u hu
    let loc : TSlots (k + 1) L B → Fin (k + 1) → AddCircle (L : ℝ) := fun v => pos v.1
    change ((Finset.univ.filter fun j : J => dist (loc j.val) z ≤ u).card : ℝ) ≤
      A * (1 + u) ^ ((1 : ℝ) / 100)
    apply growth_subtype <;> first | exact hg | exact hu | assumption
  have hrem : 0 ≤ ε * δ * Fintype.card (TSlots (k + 1) L B) + δ ^ 2 * q ^ 2 := by positivity
  apply hflowL T s a b p hp P l c J f a₀ b₀ w q n (δ / 2) ρ
    (((n + 2 + r).choose r : ℝ) * (2 * (torusDegree C B : ℝ) * δ) ^ r)
    (ε * δ * Fintype.card (TSlots (k + 1) L B) + δ ^ 2 * q ^ 2) hn (by positivity) hrem hr hpat
    (by simpa only [l, Schedule.run_zero] using hJ) hfJ hf hg' (fun i j => hbad i j.val.1)
  · intro i j
    have hcn : c i ≤ c n := by
      dsimp only [c, Schedule.cut]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _
    have hcu : c i ≤ (n + 1) * Q := by
      have hw := Schedule.warm_le (Q := Q) t
      dsimp only [c, Schedule.cut]
      nlinarith [i.isLt]
    exact torus_localization ch hpat s ι hι hQ hqQ hdiv a b hab hsite
      P (realSlots (k + 1) L B) p hp δ hδ.le hrate2 t (c i) (n + 1) R r (hcn.trans hhor) hcu hRr
      j.val (fun base => hJ base j.val j.property)
  · intro i
    have h := hδE hδ.le hδ2 T s a b l c hr hc ha hb p hp hrate' P (realSlots (k + 1) L B) f hf
      (by simpa only [l, Schedule.run_zero, swap_classical] using hs) i
    simpa only [swap_classical, exposedSweep_classical, show 2 * (δ / 2) = δ by ring, add_assoc]
      using h

end HeisenbergDyson.Torus
