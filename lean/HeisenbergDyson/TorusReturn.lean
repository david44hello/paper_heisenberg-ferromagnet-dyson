-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusLeakage
public import HeisenbergDyson.KilledReturn

@[expose] public section

/-!
# The expected number of returns on the torus
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular HeisenbergDyson.Range

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

open HeisenbergDyson.Range (half_period_tail)
open HeisenbergDyson.Range (half_pow_le_inv)

attribute [local irreducible] Pin.pinDensity LayeredExchange.layerWeight LayeredExchange.coinWiring
  Exposure.layerMass Exposure.layerHistory Cycle.MissingSet Return.HasHit Exposure.exposedSweep

/-- The reversed list of pairs has the same properties. -/
private lemma torusPattern_reverse {L : ℕ} {B : Type} [Fintype B]
    {a₀ b₀ : ℕ → TSlots (k + 1) L B} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ}
    (h : TorusPattern C a₀ b₀ w q w₀) :
    TorusPattern C (fun j => a₀ (q - 1 - j)) (fun j => b₀ (q - 1 - j)) (fun j => w (q - 1 - j))
      q w₀ := by
  refine ⟨fun j hj => h.nonneg _ (by omega), fun j hj => h.le_one _ (by omega),
    fun j hj => h.ne _ (by omega), fun j hj => h.real _ (by omega),
    fun j hj => h.bond _ (by omega), fun x u hu b b' => ?_, fun v => ?_⟩
  · obtain ⟨i, hi, hw, hab⟩ := h.cover x u hu b b'
    have he : q - 1 - (q - 1 - i) = i := by omega
    exact ⟨q - 1 - i, by omega, by simpa only [he] using hw, by simpa only [he] using hab⟩
  · refine (Finset.card_le_card_of_injOn (fun j => q - 1 - j) ?_ ?_).trans (h.degree v)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have h1 := Finset.mem_range.mp hj'.1
      have h2 : q - 1 - j < q := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hj'.2⟩
    · intro i hi j hj hij
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp only at hij
      omega

/-- A set of slow growth on the torus has few elements. -/
private lemma card_of_growth {L : ℕ} [NeZero L] {B : Type} {A : ℝ}
    {J : Finset (TSlots (k + 1) L B)} (hJ : J.Nonempty)
    (hg : localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) A J) :
    (J.card : ℝ) ≤ A * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) := by
  obtain ⟨v, _⟩ := hJ
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h := hg (pos v.1) L hL.le
  rwa [Finset.filter_true_of_mem] at h
  intro u _
  refine (dist_pi_le_iff hL.le).mpr fun j => ?_
  rw [dist_eq_norm]
  refine (AddCircle.norm_le_half_period (L : ℝ) hL.ne').trans ?_
  rw [abs_of_pos hL]
  linarith

/-- The error of the cut-off is small on large tori. -/
private lemma large_side (hk : 2 ≤ k) {K A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    ∀ᶠ L : ℕ in atTop, ∀ θ c : ℝ, (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ → 0 ≤ c →
      c ≤ A * (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) →
      (K * c * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)) ^ 2 / (2 * (p / 8) * θ) ≤ p / 8 * c := by
  have hlim : Tendsto (fun L : ℕ => 8 * K ^ 2 * A / p * (L : ℝ) ^ (-(47 / 100 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 47 / 100)).comp
      tendsto_natCast_atTop_atTop).const_mul (8 * K ^ 2 * A / p)
    simpa using h
  filter_upwards [hlim.eventually_le_const (by positivity : (0 : ℝ) < p / 8),
    eventually_ge_atTop 1] with L hL hL1
  intro θ c hθ hc hcA
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have h0 : (0 : ℝ) < L := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hθ
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hcL : c ≤ 2 * A * (L : ℝ) ^ ((1 : ℝ) / 100) := by
    have h2 : (1 + (L : ℝ)) ^ ((1 : ℝ) / 100) ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 100) := by
      calc _ ≤ (2 * (L : ℝ)) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ ((1 : ℝ) / 100) :=
            Real.mul_rpow (by norm_num) h0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    calc _ ≤ _ := hcA
      _ ≤ A * (2 * (L : ℝ) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left h2 hA
      _ = _ := by ring
  have hinv : ((L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)) ^ 2 ≤
      (L : ℝ) ^ (-(48 / 100 : ℝ)) * θ := by
    calc ((L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)) ^ 2
        = (L : ℝ) ^ (-((k : ℝ) + 1) + 1 / 50) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
      _ ≤ (L : ℝ) ^ (-(48 / 100 : ℝ) + -(5 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (L : ℝ) ^ (-(48 / 100 : ℝ)) * (L : ℝ) ^ (-(5 / 2 : ℝ)) := Real.rpow_add h0 _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hθ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc (K * c * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)) ^ 2
      = K ^ 2 * c * (c * ((L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)) ^ 2) := by ring
    _ ≤ K ^ 2 * c * ((2 * A * (L : ℝ) ^ ((1 : ℝ) / 100)) *
          ((L : ℝ) ^ (-(48 / 100 : ℝ)) * θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hcL hinv (by positivity) (by positivity)
    _ = (8 * K ^ 2 * A / p * (L : ℝ) ^ (-(47 / 100 : ℝ))) * (c * (p / 4) * θ) := by
        have h3 : (L : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (-(48 / 100 : ℝ)) =
            (L : ℝ) ^ (-(47 / 100 : ℝ)) := by
          rw [← Real.rpow_add h0]; norm_num
        rw [← h3]
        field_simp
        ring
    _ ≤ p / 8 * (c * (p / 4) * θ) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The expected number of returns on the torus.** The mean number of returns to a set `J` of slow
growth at one time is at most `p / 2 * |J|`, if the errors of the scale `s` and of the radius `R` are
smaller than `p / 8` and the torus is large. The walk is killed once in a period with the probability
`θ ≥ L ^ (-5 / 2)`. -/
theorem torus_return (hk : 2 ≤ k) (ch : Charts C) (B : Type) [Fintype B] [Nonempty B] (A : ℝ)
    (hA : 0 ≤ A) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (p s : ℝ) (R : ℕ) (ρ : ℝ), 0 < p → p ≤ 1 → 0 < s →
      D₀ ≤ R → D₀ * s ≤ R →
      2 * (ρ + 1 / (1 + (R : ℝ))) + 8 * K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / s < p / 8 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ), TorusPattern C a₀ b₀ w q w₀ →
        ∀ θ : ℝ, (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ → θ ≤ 1 →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → TSlots (k + 1) L B) (rates : Fin (N + 1) → ℝ),
          TorusScheme q a₀ b₀ w s δ θ N Q a b rates →
          ∀ P : Set (Fin (N + 1) × TSlots (k + 1) L B),
          (∀ z, z.2 ∉ realSlots (k + 1) L B → z ∈ P) →
          ∀ (t : Fin (N + 1)) (T : Finset P) (J : Finset (TSlots (k + 1) L B)),
          T.image Subtype.val = Serial.targetsAt N t J → J.Nonempty →
          localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) A J →
          (∀ j ∈ J, j ∈ realSlots (k + 1) L B) → (∀ j ∈ J, (t, j) ∈ P) →
          (∀ u y, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            (if RegularAt ch (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
              c P u) y R M then (0 : ℝ) else 1)) ≤ ρ) →
          (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            returnCount (layerHistory (finRotate (N + 1))
              (fun i => Equiv.swap (a i) (b i)) c) P T) ≤ p / 2 * J.card := by
  obtain ⟨M, K, hK, hflow⟩ := torus_leakage hk ch B A hA w₀ hw₀
  let D : ℕ := ch.scale * (C.range + 2)
  let G : ℝ := torusDegree C B
  have hD : 1 ≤ D := Nat.mul_pos ch.one_le_scale (by omega)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hD1 : 0 ≤ 16 * D * Real.exp 1 * (G * 4 ^ D) := by positivity
  refine ⟨M, K, hK, D + 16 * D * Real.exp 1 * (G * 4 ^ D), by positivity, ?_⟩
  intro p s R ρ hp hp1 hs hR₀ hKR herr
  have hDR : D ≤ R := by
    have h1 : (D : ℝ) ≤ R := by linarith
    exact_mod_cast h1
  have hKR' : 16 * D * Real.exp 1 * (G * 4 ^ D) * s ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs.le) hKR
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  let r : ℕ := R / D
  have hrR : ch.scale * (1 + (C.range + 1) * r) ≤ R := by
    have h1 : D * r ≤ R := Nat.mul_div_le R D
    have h2 : 0 < r := Nat.div_pos hDR hD
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  filter_upwards [hflow R, large_side (K := K) hk hA hp] with L hL hbig
  intro _ q _ a₀ b₀ w hpat θ hθ hθ1
  have hp' : 0 < p / 2 := by linarith
  let ε : ℝ := p / 2 / (16 * s * ((Fintype.card (TSlots (k + 1) L B) : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h1 : (0 : ℝ) < s / 2 := by positivity
  have h2 : (0 : ℝ) < s / (r + 2) := by positivity
  have h3 : (0 : ℝ) < p / 2 / (16 * s * ((q : ℝ) ^ 2 + 1)) := by positivity
  filter_upwards [hL q a₀ b₀ w hpat ε hε, hL q _ _ _ (torusPattern_reverse hpat) ε hε,
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 2)), eventually_le_nhds h1,
    eventually_le_nhds h2, eventually_le_nhds h3] with δ hforward hback hδ2 hδs hδr hsmall
  intro hδ N Q a b rates hS P hP t T J hTJ hJpos hg hJF hJP hbad
  obtain ⟨hQ, hqQ, hdiv, hab, hsite, hrates, hrate, hsw, hroom⟩ := hS
  let : NeZero Q := ⟨hQ.ne'⟩
  let n := ⌊s / δ⌋₊
  have hn : 0 < n := (Bootstrap.mesh_floor s δ hs hδ hδs).1
  have hnd : s / 2 ≤ δ * (n : ℝ) := (Bootstrap.mesh_floor s δ hs hδ hδs).2.1
  have hdn : (n : ℝ) * δ ≤ s := by
    simpa only [mul_comm] using (Bootstrap.mesh_floor s δ hs hδ hδs).2.2
  have htail : ((n + 2 + r).choose r : ℝ) * (2 * (torusDegree C B : ℝ) * δ) ^ r ≤
      1 / (1 + (R : ℝ)) :=
    (half_period_tail hG hD hDR hs hδ hδr hKR').trans (half_pow_le_inv R)
  have hremainder : (n : ℝ) * (ε * δ * Fintype.card (TSlots (k + 1) L B) + δ ^ 2 * q ^ 2) ≤
      p / 2 / 4 * J.card :=
    Bootstrap.mesh_remainder (p / 2) s δ ε hp' hs hδ _ q n J.card (Finset.card_pos.mpr hJpos) hdn
      rfl hsmall
  have harith := Bootstrap.leakage_arithmetic (p / 2) s δ K ρ
    (((n + 2 + r).choose r : ℝ) * (2 * (torusDegree C B : ℝ) * δ) ^ r) n R J.card hp' hs hδ hK htail
    hnd (by linarith) ((n : ℝ) * (ε * δ * Fintype.card (TSlots (k + 1) L B) + δ ^ 2 * q ^ 2))
    hremainder
  have hc (u : Fin (N + 1)) : Schedule.cut u Q n ≤ (n + 1) * Q := by
    have hh := Schedule.warm_le (Q := Q) u
    dsimp only [Schedule.cut]
    nlinarith
  have hroom' : Schedule.cut t Q n + Schedule.cut (reverseIndex q t) Q n ≤ N + 1 := by
    have hct := hc t
    have hcr := hc (reverseIndex q t)
    dsimp only [n] at hct hcr ⊢
    nlinarith
  have hinv : reverseIndex q (reverseIndex q t) = t := sub_sub_cancel (q : Fin (N + 1)) t
  have hhole : ∀ c, ∀ j ∈ J,
      j ∈ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t :=
    fun c j hj h => Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) h (hJP j hj)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hθ
  have hκ : 0 ≤ K * J.card * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100) := by positivity
  have hlast := hbig θ J.card hθ (Nat.cast_nonneg _) (card_of_growth hJpos hg)
  have hret := killed_return N q a b rates hrates P (realSlots (k + 1) L B) hP t T J
    (by convert hTJ) hJF (Schedule.cut t Q n) (Schedule.cut (reverseIndex q t) Q n) hroom'
    ((1 - p / 2 / 2) * J.card) ((1 - p / 2 / 2) * J.card)
    (K * J.card * (L : ℝ) ^ (-((k + 1 : ℝ) / 2) + 1 / 100)) θ (p / 8) hκ hθ0 hθ1 (by positivity)
    (by linarith) hsw ?_ ?_
  · have hJ0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    refine hret.trans ?_
    have h5 : (J.card : ℝ) - (1 - p / 8) * (((1 - p / 2 / 2) * J.card + (1 - p / 2 / 2) * J.card) / 2) ≤
        3 * p / 8 * J.card := by nlinarith [mul_nonneg (mul_nonneg hp.le hp.le) hJ0]
    linarith
  · intro f hf hfJ hfs
    refine harith.trans ?_
    have hh := hforward hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)) (Equiv.refl _)
      (fun _ => rfl) hQ hqQ hdiv a b hab hsite rates hrates hrate P t J f n r ρ hg hn (by omega)
      hrR (fun c j hj => ⟨hhole c j hj, hJF j hj⟩) hfJ hf hfs (fun i x => by convert hbad _ x)
    convert hh using 1
    congr!
  · intro f hf hfJ hfs
    refine harith.trans ?_
    have hh := hback hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)).symm (reverseIndex q)
      (reverseIndex_next) hQ hqQ hdiv
      (a ∘ (finRotate (N + 1)).symm) (b ∘ (finRotate (N + 1)).symm) ?_ ?_
      (rates ∘ (finRotate (N + 1)).symm) (fun j => hrates _) ?_ P (reverseIndex q t) J f n r ρ
      hg hn (by omega) hrR ?_ hfJ hf ?_ ?_
    · convert hh using 1
      congr!
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have hj' : q - 1 - j.val % Q < q := by omega
      have ht := hab ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; exact hj')
      simpa only [Function.comp_apply, hh] using ht
    · intro j hj
      exact hsite _ (reverse_phase_completion hdiv (NeZero.pos q) hqQ j hj)
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have ht := hrate ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; omega)
      simpa only [Function.comp_apply, hh] using ht
    · intro c j hj
      rw [hinv]
      exact ⟨fun h => Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) h (hJP j hj), hJF j hj⟩
    · simp only [hinv, Function.comp_apply]
      exact hfs
    · intro i x
      have he := regularity_reverse (finRotate (N + 1)) a b P rates
        (fun H : Set (TSlots (k + 1) L B) => ¬ RegularAt ch H x R M)
        (reverseIndex q (Schedule.run (reverseIndex q t) (Schedule.cut (reverseIndex q t) Q i.val)))
      have hx := hbad (reverseIndex q (Schedule.run (reverseIndex q t)
        (Schedule.cut (reverseIndex q t) Q i.val))) x
      have hflip : ∀ (S : Prop) [Decidable S], (if S then (0 : ℝ) else 1) = if ¬ S then 1 else 0 := by
        intro S _
        by_cases h : S <;> simp [h]
      simp only [hflip] at hx ⊢
      have hz := he.le.trans (show _ ≤ ρ from by convert hx)
      convert hz <;> rfl

end HeisenbergDyson.Torus
