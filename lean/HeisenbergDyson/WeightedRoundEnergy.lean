-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OAI.MathematicalPhysics.Heisenberg.RoundEnergy

@[expose] public section

/-!
# The energy of one round when every pair has its own rate

In one round the pairs `(a₀ j, b₀ j)`, `j < q`, are exchanged one after the other, the pair `j` with
probability `t * w j / 2`, where `0 ≤ w j ≤ 1`. To first order in `t` the square norm of a vector
drops by `t` times the weighted Dirichlet form `∑ j, w j * (v (a₀ j) - v (b₀ j)) ^ 2`, taken over
the pairs that lie in the hole cut. The error `ε * t * |V| + t ^ 2 * q ^ 2` is uniform over all
layers, histories and pins: the first term is the second order of the sweep, the second one the
probability that some pair of the round is really exchanged.
-/

noncomputable section
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson.Weighted

variable {V : Type}

/-- The Dirichlet form of the first `n` pairs, restricted to the pairs inside `H`, with the weight
`w i` on the pair `i`. -/
def weightedEnergy (H : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (n : ℕ) (v : EuclideanSpace ℝ V) : ℝ :=
  ∑ i ∈ Finset.range n, if a i ∈ H ∧ b i ∈ H then w i * (v.ofLp (a i) - v.ofLp (b i)) ^ 2 else 0

lemma weightedEnergy_congr (H : Set V) (a b c d : ℕ → V) (w : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i, i < n → a i = c i) (hb : ∀ i, i < n → b i = d i) (v : EuclideanSpace ℝ V) :
    weightedEnergy H a b w n v = weightedEnergy H c d w n v := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [ha i (Finset.mem_range.mp hi), hb i (Finset.mem_range.mp hi)]

lemma weightedEnergy_nonneg (H : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, i < n → 0 ≤ w i) (v : EuclideanSpace ℝ V) : 0 ≤ weightedEnergy H a b w n v := by
  apply Finset.sum_nonneg
  intro i hi
  have h := hw i (Finset.mem_range.mp hi)
  split_ifs
  · positivity
  · exact le_rfl

/-- With all weights equal to one the weighted energy is the energy of the quiet sweep. -/
lemma weightedEnergy_one (H : Set V) (a b : ℕ → V) (n : ℕ) (v : EuclideanSpace ℝ V) :
    weightedEnergy H a b (fun _ => 1) n v = MeshPair.quietEnergy H a b n v := by
  simp only [weightedEnergy, MeshPair.quietEnergy, one_mul]

lemma weightedEnergy_le_quiet (H : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, i < n → w i ≤ 1) (v : EuclideanSpace ℝ V) :
    weightedEnergy H a b w n v ≤ MeshPair.quietEnergy H a b n v := by
  apply Finset.sum_le_sum
  intro i hi
  split_ifs
  · exact mul_le_of_le_one_left (sq_nonneg _) (hw i (Finset.mem_range.mp hi))
  · exact le_rfl

variable [Fintype V]

/-! ### The sweep over the pairs of one round -/

/-- The sweep of a round in which no exchange is seen; the pair `i` has the rate `t * w i / 2`. -/
def weightedSweep (H D : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (t : ℝ) :
    ℕ → EuclideanSpace ℝ V → EuclideanSpace ℝ V
  | 0, v => v
  | n + 1, v => euclideanMap (residualMatrix D (a n ∉ H ∨ b n ∉ H) false (a n) (b n) (t * w n / 2))
      (weightedSweep H D a b w t n v)

lemma weightedSweep_congr (H D : Set V) (a b c d : ℕ → V) (w : ℕ → ℝ) (t : ℝ) (n : ℕ)
    (ha : ∀ i, i < n → a i = c i) (hb : ∀ i, i < n → b i = d i) (v : EuclideanSpace ℝ V) :
    weightedSweep H D a b w t n v = weightedSweep H D c d w t n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedSweep, weightedSweep, ha n (by omega), hb n (by omega),
      ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))]

lemma weightedSweep_supported (H D : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (t : ℝ) (n : ℕ)
    (v : EuclideanSpace ℝ V) (hv : ∀ i ∉ D, v.ofLp i = 0) :
    ∀ i ∉ D, (weightedSweep H D a b w t n v).ofLp i = 0 := by
  cases n with
  | zero => exact hv
  | succ n => exact residual_supported D _ _ _ _ _ _

/-- On vectors supported in `D` the sweep is the product of the steps `1 + t * w i * G i`, where
`G i` is the generator of the pair `i`. -/
lemma weightedSweep_eq (H D : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (n : ℕ)
    (hab : ∀ i, i < n → a i ≠ b i) (t : ℝ) (v : EuclideanSpace ℝ V)
    (hv : ∀ i ∉ D, v.ofLp i = 0) :
    weightedSweep H D a b w t n v = sweep (fun i => w i • maskedGenerator H D a b i) n t v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedSweep, residual_quiet H D (a n) (b n) (t * w n / 2) _
      (weightedSweep_supported H D a b w t n v hv)]
    have he : 2 * (t * w n / 2) = t * w n := by ring
    rw [he]
    by_cases hh : a n ∈ H ∧ b n ∈ H
    · rw [ite_eq_left hh, killedCoin_generator D (hab n (by omega)) (t * w n) _
        (weightedSweep_supported H D a b w t n v hv), ih (fun i hi => hab i (by omega))]
      simp only [sweep, maskedGenerator, ite_eq_left hh, mul_apply_eq_comp, smul_smul]
    · rw [ite_eq_right hh, ih (fun i hi => hab i (by omega))]
      have hz : t • (w n • maskedGenerator H D a b n) = 0 := by
        rw [maskedGenerator, ite_eq_right hh]
        ext x i
        simp only [_root_.smul_apply, _root_.zero_apply, smul_zero]
      rw [sweep, hz, add_zero, one_mul]

lemma weighted_dirichlet (H D : Set V) (a b : ℕ → V) (w : ℕ → ℝ) (n : ℕ)
    (v : EuclideanSpace ℝ V) (hv : ∀ i ∉ D, v.ofLp i = 0) :
    -⟪v, (∑ i ∈ Finset.range n, w i • maskedGenerator H D a b i) v⟫ =
      (1 / 2 : ℝ) * weightedEnergy H a b w n v := by
  simp only [_root_.sum_apply, inner_sum, ← Finset.sum_neg_distrib, weightedEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.smul_apply, inner_smul_right, ← mul_neg]
  unfold maskedGenerator
  split_ifs
  · rw [generator_energy, edge_inner]
    have he (j : V) : (if j ∈ D then v.ofLp j else 0) = v.ofLp j := by
      split_ifs with h
      · rfl
      · exact (hv j h).symm
    simp only [he]
    ring
  · simp

/-- The loss of square norm in a quiet round, to first order in `t`, uniformly in the sets. -/
theorem weightedSweep_energy (a b : ℕ → V) (w : ℕ → ℝ) (n : ℕ) (hab : ∀ i, i < n → a i ≠ b i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (H D : Set V) (v : EuclideanSpace ℝ V),
      (∀ i ∉ D, v.ofLp i = 0) →
      |‖weightedSweep H D a b w t n v‖ ^ 2 - ‖v‖ ^ 2 + t * weightedEnergy H a b w n v| ≤
        ε * |t| * ‖v‖ ^ 2 := by
  have hh : ∀ H D : Set V, ∀ᶠ t in 𝓝 (0:ℝ), ∀ (v : EuclideanSpace ℝ V),
      (∀ i ∉ D, v.ofLp i = 0) →
      |‖weightedSweep H D a b w t n v‖ ^ 2 - ‖v‖ ^ 2 + t * weightedEnergy H a b w n v| ≤
        ε * |t| * ‖v‖ ^ 2 := by
    intro H D
    have h := uniform_energy_error (sweep_zero (fun i => w i • maskedGenerator H D a b i) n)
      (sweep_derivative (fun i => w i • maskedGenerator H D a b i) n) hε
    filter_upwards [h] with t ht
    intro v hv
    rw [weightedSweep_eq H D a b w n hab t v hv]
    have he := weighted_dirichlet H D a b w n v hv
    convert ht v using 1
    congr 1
    linear_combination (-2 * t) * he
  exact Filter.eventually_all.mpr fun H => Filter.eventually_all.mpr (hh H)

/-! ### Exposed layers -/

/-- If no exchange of the round is seen, the exposed sweep is the weighted quiet sweep. -/
theorem exposedSweep_weighted {T : Type} (s : Equiv.Perm T) (a b : T → V) (base : T → Bool)
    (P : Set (T × V)) (I : Set V) (p : T → ℝ) (r : ℕ → T) (w : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (hr : ∀ i, i < n → r (i + 1) = s (r i)) (hb : ∀ i, i < n → base (r i) = false)
    (hab : ∀ i, i < n → a (r i) ≠ b (r i)) (hrate : ∀ i, i < n → p (r i) = t * w i / 2)
    (v : EuclideanSpace ℝ V) :
    exposedSweep s a b base P I p r n v =
      weightedSweep (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0))
        (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0) ∩ I)
        (a ∘ r) (b ∘ r) w t n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exposedSweep, exposedStep_quiet s a b base P I _ (r n) (hb n (by omega))
      (hab n (by omega)), holeCut_quiet_segment s _ base P r n
      (fun i hi => hr i (by omega)) (fun i hi => hb i (by omega)),
      ih (fun i hi => hr i (by omega)) (fun i hi => hb i (by omega))
        (fun i hi => hab i (by omega)) (fun i hi => hrate i (by omega)), hrate n (by omega)]
    rfl

/-- The probability that some exchange of the round is seen is at most `t * n` when every rate is at
most `t / 2`. -/
theorem nonquiet_error {T : Type} [Fintype T] (s : Equiv.Perm T) (a b : T → V)
    (P : Set (T × V)) (p : T → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (r : ℕ → T) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hrate : ∀ i, i < n → p (r i) ≤ t / 2) :
    (∑ base, layerMass s a b P p base *
      (if ∃ i, i < n ∧ base (r i) = true then t * n else 0)) ≤ t ^ 2 * n ^ 2 := by
  let F := (Finset.range n).image r
  have he (base : T → Bool) : (∃ i, i < n ∧ base (r i) = true) ↔ ∃ j ∈ F, base j = true := by
    simp only [F, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hb⟩; exact ⟨r i, ⟨i, hi, rfl⟩, hb⟩
    · rintro ⟨j, ⟨i, hi, rfl⟩, hb⟩; exact ⟨i, hi, hb⟩
  have hF : F.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hFr : ∑ j ∈ F, 2 * p j ≤ t * F.card := by
    calc
      _ ≤ ∑ _j ∈ F, t := Finset.sum_le_sum (by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        linarith [hrate i (Finset.mem_range.mp hi)])
      _ = _ := by simp [mul_comm]
  have hq := (layer_nonquiet_bound s a b P p hp F).trans hFr
  have hqn : (∑ base, if ∃ j ∈ F, base j = true then layerMass s a b P p base else 0) ≤ t * n :=
    hq.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hF) ht)
  have hh := mul_le_mul_of_nonneg_right hqn (show 0 ≤ t * (n:ℝ) by positivity)
  rw [Finset.sum_mul] at hh
  calc
    _ = ∑ base, (if ∃ j ∈ F, base j = true then layerMass s a b P p base else 0) * (t * n) := by
      apply Finset.sum_congr rfl
      intro base _
      simp only [he base]
      split_ifs <;> ring
    _ ≤ t * n * (t * n) := hh
    _ = _ := by ring

/-- The energy inequality for a round that starts at the layer `r 0`. -/
theorem weighted_fixed_sweep_energy (a₀ b₀ : ℕ → V) (q : ℕ) (w : ℕ → ℝ)
    (hab : ∀ i, i < q → a₀ i ≠ b₀ i) (hw : ∀ i, i < q → 0 ≤ w i ∧ w i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → t ≤ 2 →
      ∀ (T : Type) [Fintype T] (s : Equiv.Perm T) (a b : T → V) (r : ℕ → T),
      (∀ i, i < q → r (i + 1) = s (r i)) →
      (∀ i, i < q → a (r i) = a₀ i) → (∀ i, i < q → b (r i) = b₀ i) →
      ∀ (p : T → ℝ) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (_hrate : ∀ i, i < q → p (r i) = t * w i / 2)
        (P : Set (T × V)) (I : Set V) (v : (T → Bool) → EuclideanSpace ℝ V),
      (∀ base j, 0 ≤ (v base).ofLp j ∧ (v base).ofLp j ≤ 1) →
      (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0) ∩ I →
        (v base).ofLp j = 0) →
      (∑ base, layerMass s a b P p base *
        (t * weightedEnergy (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0))
          a₀ b₀ w q (v base))) ≤
        (∑ base, layerMass s a b P p base *
          (‖v base‖ ^ 2 - ‖exposedSweep s a b base P I p r q (v base)‖ ^ 2)) +
        ε * t * Fintype.card V + t ^ 2 * q ^ 2 := by
  filter_upwards [weightedSweep_energy a₀ b₀ w q hab hε] with t ht
  intro ht0 _ht2 T _ s a b r hr ha hb p hp hrate P I v hv hvI
  have hab' : ∀ i, i < q → a (r i) ≠ b (r i) := by
    intro i hi
    rw [ha i hi, hb i hi]
    exact hab i hi
  have hl (base : T → Bool) : t * weightedEnergy
      (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0)) a₀ b₀ w q (v base) ≤
      ‖v base‖ ^ 2 - ‖exposedSweep s a b base P I p r q (v base)‖ ^ 2 +
        ε * t * ‖v base‖ ^ 2 + (if ∃ i, i < q ∧ base (r i) = true then t * q else 0) := by
    have hc := exposedSweep_contraction s a b base P I p hp r q (v base)
    have hn : 0 ≤ ‖v base‖ ^ 2 - ‖exposedSweep s a b base P I p r q (v base)‖ ^ 2 := by
      nlinarith [norm_nonneg (v base), norm_nonneg (exposedSweep s a b base P I p r q (v base))]
    by_cases hnon : ∃ i, i < q ∧ base (r i) = true
    · rw [ite_eq_left hnon]
      have he := mul_le_mul_of_nonneg_left
        ((weightedEnergy_le_quiet (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0))
          a₀ b₀ w q (fun i hi => (hw i hi).2) (v base)).trans
          (quietEnergy_le_card _ a₀ b₀ q (v base) (hv base))) ht0
      have hz : 0 ≤ ε * t * ‖v base‖ ^ 2 := by positivity
      linarith
    · rw [ite_eq_right hnon]
      have hquiet : ∀ i, i < q → base (r i) = false := by
        intro i hi
        cases he : base (r i)
        · rfl
        · exact (hnon ⟨i, hi, he⟩).elim
      rw [exposedSweep_weighted s a b base P I p r w q t hr hquiet hab' hrate (v base),
        weightedSweep_congr _ _ (a ∘ r) (b ∘ r) a₀ b₀ w t q ha hb]
      have he := (abs_le.mp (ht (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0))
        (holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0) ∩ I) (v base) (hvI base))).2
      rw [abs_of_nonneg ht0] at he
      linarith
  have hs := layerMass_sum s a b P p hp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun base _ =>
    mul_le_mul_of_nonneg_left (hl base) (layerMass_nonneg s a b P p hp base))
  have he : (∑ base, layerMass s a b P p base * (ε * t * ‖v base‖ ^ 2)) ≤
      ε * t * Fintype.card V := by
    calc
      _ ≤ ∑ base, layerMass s a b P p base * (ε * t * Fintype.card V) :=
        Finset.sum_le_sum (fun base _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (bounded_euclidean_sq (v base) (hv base)) (by positivity))
            (layerMass_nonneg s a b P p hp base))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hn := nonquiet_error s a b P p hp r q ht0 (fun i hi => by
    rw [hrate i hi]
    have := mul_le_mul_of_nonneg_left (hw i hi).2 ht0
    linarith)
  simp only [mul_add, Finset.sum_add_distrib] at h
  linarith

/-- The energy inequality for the round `i` of a long sweep; the rounds start at the times `c i`,
and the pair `j` of each round has the rate `t * w j / 2`. -/
theorem weighted_round_energy (a₀ b₀ : ℕ → V) (q : ℕ) (w : ℕ → ℝ)
    (hab : ∀ j, j < q → a₀ j ≠ b₀ j) (hw : ∀ j, j < q → 0 ≤ w j ∧ w j ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → t ≤ 2 →
      ∀ (T : Type) [Fintype T] (s : Equiv.Perm T) (a b : T → V) (r : ℕ → T) (c : ℕ → ℕ),
      (∀ j, r (j+1) = s (r j)) → (∀ i, c i + q ≤ c (i+1)) →
      (∀ i j, j < q → a (r (c i + j)) = a₀ j) → (∀ i j, j < q → b (r (c i + j)) = b₀ j) →
      ∀ (p : T → ℝ) (_hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
        (_hrate : ∀ i j, j < q → p (r (c i + j)) = t * w j / 2)
        (P : Set (T × V)) (I : Set V) (f : (T → Bool) → EuclideanSpace ℝ V),
      (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
      (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (r 0) ∩ I → (f base).ofLp j = 0) →
      ∀ i, t * (∑ base, layerMass s a b P p base *
        weightedEnergy (holeCut s (fun j => Equiv.swap (a j) (b j)) base P (r (c i))) a₀ b₀ w q
          (exposedSweep s a b base P I p r (c i) (f base))) ≤
        (∑ base, layerMass s a b P p base *
          (‖exposedSweep s a b base P I p r (c i) (f base)‖ ^ 2 -
            ‖exposedSweep s a b base P I p r (c (i+1)) (f base)‖ ^ 2)) +
        ε * t * Fintype.card V + t ^ 2 * q ^ 2 := by
  filter_upwards [weighted_fixed_sweep_energy a₀ b₀ q w hab hw hε] with t ht
  intro ht0 ht2 T _ s a b r c hr hc ha hb p hp hrate P I f hf hs i
  let v : (T → Bool) → EuclideanSpace ℝ V :=
    fun base => exposedSweep s a b base P I p r (c i) (f base)
  have hv (base : T → Bool) : ∀ j, 0 ≤ (v base).ofLp j ∧ (v base).ofLp j ≤ 1 :=
    exposedSweep_bounds s a b base P I p hp r (c i) (f base) (hf base)
  have hvI (base : T → Bool) : ∀ j,
      j ∉ holeCut s (fun j => Equiv.swap (a j) (b j)) base P (r (c i)) ∩ I → (v base).ofLp j = 0 :=
    exposedSweep_supported s a b base P I p r (c i) (fun j _ => hr j) (f base) (hs base)
  have hseg : ∀ j, j < q → r (c i + (j + 1)) = s (r (c i + j)) := by
    intro j _
    simpa only [Nat.add_assoc] using hr (c i + j)
  have h := ht ht0 ht2 T s a b (fun j => r (c i + j)) hseg (ha i) (hb i)
    p hp (hrate i) P I v hv (by simpa only [Nat.add_zero] using hvI)
  simp only [Nat.add_zero] at h
  have hcolon (base : T → Bool) :
      ‖exposedSweep s a b base P I p r (c (i + 1)) (f base)‖ ^ 2 ≤
        ‖exposedSweep s a b base P I p (fun j => r (c i + j)) q (v base)‖ ^ 2 := by
    change _ ≤ ‖exposedSweep s a b base P I p (fun j => r (c i + j)) q
      (exposedSweep s a b base P I p r (c i) (f base))‖ ^ 2
    rw [← exposedSweep_add]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (exposedSweep_norm_antitone s a b base P I p hp r (hc i) (f base)) 2
  have hrew : t * (∑ base, layerMass s a b P p base * weightedEnergy
      (holeCut s (fun j => Equiv.swap (a j) (b j)) base P (r (c i))) a₀ b₀ w q (v base)) =
      ∑ base, layerMass s a b P p base * (t * weightedEnergy
      (holeCut s (fun j => Equiv.swap (a j) (b j)) base P (r (c i))) a₀ b₀ w q (v base)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro base _
    ring
  refine hrew.le.trans (h.trans ?_)
  apply add_le_add _ (le_refl _)
  apply add_le_add _ (le_refl _)
  apply Finset.sum_le_sum
  intro base _
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hcolon base) _)
    (layerMass_nonneg s a b P p hp base)

end HeisenbergDyson.Weighted

end
