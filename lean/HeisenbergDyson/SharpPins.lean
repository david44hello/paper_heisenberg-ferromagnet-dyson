-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SharpReturns
public import OAI.MathematicalPhysics.Heisenberg.MeshPin

@[expose] public section

/-!
# Snapshot sparsity at the diffusive rate, on the time mesh

For all large scales `r` and every set `J` of at most `2 (d + 1)` slots at one time, the probability
that no cycle through `J` meets the pins is at most `(C r ^ (- (d + 1) / 2)) ^ |J|`, uniformly in the
volume, in the pins and in the fine mesh. The dimension is `d + 1 ≥ 3`. First the coarse bound is
proved at every large scale, then it feeds the regularity of the slices.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open Filter Topology
attribute [-instance] instDecidableEqFin

namespace HeisenbergDyson.Sharp
@[reducible] local instance pinsDecEq (α : Type*) : DecidableEq α := Classical.decEq α
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.SpatialFrame
  OAI.Heisenberg.MeshPair OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.SparseWitness OAI.Heisenberg.Cycle OAI.Heisenberg.Pin OAI.Heisenberg.Bootstrap
open HeisenbergDyson.Numerics

attribute [local irreducible] Pin.pinDensity LayeredExchange.layerWeight
  LayeredExchange.coinWiring Exposure.layerMass Exposure.layerHistory Cycle.MissingSet
  Return.HasHit Exposure.exposedSweep cutAdmissible localGrowth

/-! ### Parameters at every large scale -/

lemma coarse_parameters (d : ℕ) (hd : 3 ≤ d) (B F G p₀ : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hp₀ : 0 < p₀) :
    ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r → ∃ R : ℕ, 0 < (r : ℝ) ^ (-(10 / 11 : ℝ)) ∧
      (r : ℝ) ^ (-(10 / 11 : ℝ)) ≤ p₀ ∧ 1 ≤ R ∧ 8 * B * Real.exp 1 * r ≤ R ∧
      2 * (G * ((1 + (R : ℝ)) ^ d * ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * d) + 1 / (1 + (R : ℝ))) +
        1 / (1 + (R : ℝ))) + 8 * F * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / r <
        (r : ℝ) ^ (-(10 / 11 : ℝ)) / 4 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (8 * B * Real.exp 1) 1)
  have hK1 : 1 ≤ K := by
    have hh : (1 : ℝ) < K := (le_max_right _ _).trans_lt hK
    exact_mod_cast hh.le
  have hKb : 8 * B * Real.exp 1 ≤ K := (le_max_left _ _).trans hK.le
  let A := 2 * G * ((K : ℝ) + 1) ^ d
  let C := 2 * (G + 1)
  let D := 8 * F * ((K : ℝ) + 1) ^ ((1 : ℝ) / 100)
  let e : ℝ := (10 / 11 : ℝ) - (9 / 11) * (d : ℝ)
  have he : e < 0 := by
    have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [e]
    linarith
  have ht : Tendsto (fun n : ℕ => A * (n : ℝ) ^ e + C * (n : ℝ) ^ (-(1 / 11 : ℝ)) +
      D * (n : ℝ) ^ (-(89 / 1100 : ℝ))) atTop (𝓝 0) := by
    simpa using (((nat_rpow_tendsto_zero e he).const_mul A).add
      ((nat_rpow_tendsto_zero (-(1 / 11 : ℝ)) (by norm_num)).const_mul C)).add
      ((nat_rpow_tendsto_zero (-(89 / 1100 : ℝ)) (by norm_num)).const_mul D)
  have hp := nat_rpow_tendsto_zero (-(10 / 11 : ℝ)) (by norm_num)
  have ev := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    (hp.eventually (gt_mem_nhds hp₀))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp ev
  refine ⟨max r₀ 1, le_max_right _ _, ?_⟩
  intro r hr
  obtain ⟨hrerror, hrp⟩ := hr₀ r ((le_max_left _ _).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrpos : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hrR
  let p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ))
  let R : ℕ := K * r
  have hp : 0 < p := Real.rpow_pos_of_pos hrpos _
  have hRr : r ≤ R := by dsimp [R]; nlinarith
  have hRup : 1 + (R : ℝ) ≤ ((K : ℝ) + 1) * r := by dsimp [R]; push_cast; nlinarith
  have hrpow : (r : ℝ) ^ d * p ^ (2 * d) = (r : ℝ) ^ (-(9 / 11 : ℝ) * (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast p]
    dsimp only [p]
    rw [← Real.rpow_mul hrpos.le, ← Real.rpow_add hrpos]
    congr 1
    push_cast
    ring
  have hreg : (1 + (R : ℝ)) ^ d * p ^ (2 * d) ≤
      ((K : ℝ) + 1) ^ d * (r : ℝ) ^ (-(9 / 11 : ℝ) * (d : ℝ)) := by
    calc
      _ ≤ (((K : ℝ) + 1) * r) ^ d * p ^ (2 * d) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hRup d) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc, hrpow]
  have hR : (r : ℝ) ≤ R := by exact_mod_cast hRr
  have htail : 1 / (1 + (R : ℝ)) ≤ (r : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le hrpos (by linarith)
  have hflow : (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / (r : ℝ) ≤
      ((K : ℝ) + 1) ^ ((1 : ℝ) / 100) * (r : ℝ) ^ (-(99 / 100 : ℝ)) := by
    calc
      _ ≤ (((K : ℝ) + 1) * r) ^ ((1 : ℝ) / 100) / (r : ℝ) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hRup (by norm_num)) hrpos.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hrpos.le, mul_div_assoc, ← Real.rpow_sub_one hrpos.ne']
        congr 2
        norm_num
  refine ⟨R, hp, hrp.le, hr1.trans hRr, ?_, ?_⟩
  · dsimp [R]
    push_cast
    nlinarith
  · have hmain : 2 * (G * ((1 + (R : ℝ)) ^ d * p ^ (2 * d) + 1 / (1 + (R : ℝ))) +
        1 / (1 + (R : ℝ))) + 8 * F * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / (r : ℝ) ≤
        A * (r : ℝ) ^ (-(9 / 11 : ℝ) * (d : ℝ)) + C * (r : ℝ) ^ (-1 : ℝ) +
          D * (r : ℝ) ^ (-(99 / 100 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hreg hG
      have h2 := mul_le_mul_of_nonneg_left htail hG
      have h3 := mul_le_mul_of_nonneg_left hflow (by positivity : 0 ≤ 8 * F)
      dsimp only [A, C, D]
      rw [← mul_div_assoc] at h3
      nlinarith
    apply hmain.trans_lt
    have he' : (-(9 / 11 : ℝ) * (d : ℝ)) - (-(10 / 11 : ℝ)) = e := by dsimp [e]; ring
    rw [exponent_split (r : ℝ) (-(9 / 11 : ℝ) * (d : ℝ)) (-(10 / 11 : ℝ)) hrpos,
      exponent_split (r : ℝ) (-1 : ℝ) (-(10 / 11 : ℝ)) hrpos,
      exponent_split (r : ℝ) (-(99 / 100 : ℝ)) (-(10 / 11 : ℝ)) hrpos, he']
    have h1 : (-1 : ℝ) - (-(10 / 11 : ℝ)) = -(1 / 11 : ℝ) := by norm_num
    have h2 : (-(99 / 100 : ℝ)) - (-(10 / 11 : ℝ)) = -(89 / 1100 : ℝ) := by norm_num
    rw [h1, h2]
    change _ < p / 4
    calc
      _ = p * (A * (r : ℝ) ^ e + C * (r : ℝ) ^ (-(1 / 11 : ℝ)) +
          D * (r : ℝ) ^ (-(89 / 1100 : ℝ))) := by dsimp [p]; ring
      _ < p * (1 / 4) := mul_lt_mul_of_pos_left hrerror hp
      _ = _ := by ring

/-! ### The coarse bound at every large scale -/

/-- The scheme of rounds: the first `q` layers of every block of `Q` layers exchange the pairs
`(a₀ j, b₀ j)` at the rate `δ / 2`, the other layers exchange slots of one site. -/
structure Scheme {d : ℕ} {B : Type} [Fintype B] (Λ F : Finset (Geometry.Site (d + 1))) (q : ℕ)
    (a₀ b₀ : ℕ → Slots (B := B) Λ) (s δ : ℝ) (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ)
    (rates : Fin (N + 1) → ℝ) : Prop where
  pos : 0 < Q
  le : q ≤ Q
  dvd : Q ∣ N + 1
  pairs : ∀ j : Fin (N + 1), j.val % Q < q → a j = a₀ (j.val % Q) ∧ b j = b₀ (j.val % Q)
  onsite : ∀ j : Fin (N + 1), q ≤ j.val % Q → (a j).1.val = (b j).1.val
  unit : ∀ j, 0 ≤ rates j ∧ rates j ≤ 1
  rate : ∀ j : Fin (N + 1), j.val % Q < q → rates j = δ / 2
  sub : F ⊆ Λ
  frame : ∀ z ∈ F, ∀ w, Step z w → w ∈ Λ
  room : 2 * (⌊s / δ⌋₊ + 1) * Q ≤ N + 1

theorem coarse_mesh_pin (d : ℕ) (hd : 2 ≤ d) (B : Type) [Fintype B] [Nonempty B]
    (L : ℝ) (hL : (2 * (d + 1) : ℕ) ≤ L) :
    ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ (Λ F : Finset (Geometry.Site (d + 1))) (q : ℕ) [NeZero q]
        (edge : Fin q ≃ Edges (B := B) Step Λ) (a₀ b₀ : ℕ → Slots (B := B) Λ)
        (_ha₀ : ∀ j : Fin q, a₀ j = (edge j).val.1)
        (_hb₀ : ∀ j : Fin q, b₀ j = (edge j).val.2),
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme Λ F q a₀ b₀ r δ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ E) →
          ∀ U : Finset (Fin (N + 1) × Slots (B := B) Λ),
          cutAdmissible (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L U →
          Disjoint E (U : Set (Fin (N + 1) × Slots (B := B) Λ)) →
          (∑ c, if ∀ j ∈ U, ¬Return.HasHit
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b c) E j then
            pinDensity (LayeredExchange.layerWeight rates)
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b) E c else 0) ≤
            ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ U.card := by
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) hL
  obtain ⟨M, C, hC, hret⟩ := periodic_return_estimate d hd L hL0
  obtain ⟨p₀, hp₀, G, hG, hreg⟩ := regularity_of_pin_induction d M L hL
  obtain ⟨r₁, hr₁, hpar⟩ := coarse_parameters (d + 1) (by omega)
    (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) C G p₀ hC hG hp₀
  refine ⟨r₁, hr₁, ?_⟩
  intro r hr Λ F q _ edge a₀ b₀ ha₀ hb₀
  obtain ⟨R, hp, hpp, hR1, hclock, herr⟩ := hpar r hr
  set p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ)) with hpdef
  have hs : (0 : ℝ) < r := by exact_mod_cast hr₁.trans hr
  let ρ : ℝ := G * ((1 + (R : ℝ)) ^ (d + 1) * p ^ (2 * (d + 1)) + 1 / (1 + (R : ℝ)))
  filter_upwards [hret p r R ρ hp hs hR1 herr B Λ F q edge a₀ b₀ ha₀ hb₀ hclock] with δ hδret
  intro hδ N Q a b rates hsch
  obtain ⟨hQ, hqQ, hdiv, hab, hsite, hrates, hrate, hF, hframe, hroom⟩ := hsch
  let E₀ : Set (Fin (N + 1) × Slots (B := B) Λ) := {z | z.2.1.val ∉ F}
  let μ := LayeredExchange.layerWeight rates
  let π := LayeredExchange.coinWiring (finRotate (N + 1)) a b
  have hμ : ∀ c, 0 ≤ μ c := LayeredExchange.layerWeight_nonneg rates hrates
  have hpos : 0 < ∑ c, μ c := by
    have hsum : (∑ c, μ c) = 1 := by
      with_reducible convert LayeredExchange.layerWeight_sum rates using 1
      congr! 20
    rw [hsum]
    norm_num
  have hstable : Stable (lawSymbol μ π) := by
    with_reducible convert LayeredExchange.coinWiring_stable (finRotate (N + 1)) a b rates hrates
      using 1
    congr! 20
  have hh := finite_pin_induction μ π hμ hpos hstable E₀
    (cutAdmissible (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L) p hp.le ?_
  · intro E hE U hU hdis
    have hEE : E₀ ⊆ E := by intro z hz; exact hE z hz
    with_reducible convert hh E hEE U hU hdis using 1
    congr! 20
  · intro E hE U hUne hU hdis hIH
    unfold cutAdmissible at hU
    obtain ⟨t, J, rfl, hg⟩ := hU
    have hinj : Function.Injective (fun j : Slots (B := B) Λ => (t, j)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hJpos : J.Nonempty := by simpa only [Finset.image_nonempty] using hUne
    let U := J.image (fun j => (t, j))
    let P := E ∪ (U : Set (Fin (N + 1) × Slots (B := B) Λ))
    have hdis' : Disjoint E (U : Set (Fin (N + 1) × Slots (B := B) Λ)) := by
      with_reducible convert hdis using 1
      congr! 20
    have hJP : ∀ j ∈ J, (t, j) ∈ P := by
      intro j hj
      exact Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hJF : ∀ j ∈ J, j.1.val ∈ F := by
      intro j hj
      by_contra hn
      have he : (t, j) ∈ E := hE hn
      exact Set.disjoint_left.mp hdis' he (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hP : ∀ z, z.2.1.val ∉ F → z ∈ P := fun z hz => Or.inl (hE hz)
    have hTJ : (testPins E U).image Subtype.val = Serial.targetsAt N t J := by
      with_reducible convert image_testPins E U using 1
      · congr! 20
      · unfold Serial.targetsAt U
        congr! 20
    have hb : ∀ u x, (∑ c, layerMass (finRotate (N + 1)) a b P rates c *
      (if ¬Regular (blocked Λ (holeCut (finRotate (N + 1))
          (fun i => Equiv.swap (a i) (b i)) c P u))
        x R M (1 / (100 * (d + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ := by
      intro u x
      have hr := hreg B Λ (N + 1) (finRotate (N + 1)) a b P rates hrates p hp.le hpp ?_ u x R
      · with_reducible convert hr using 1
      · intro V hV hv
        have hv' : Disjoint (E ∪ ((J.image (fun j => (t, j))) :
            Set (Fin (N + 1) × Slots (B := B) Λ)))
            (V : Set (Fin (N + 1) × Slots (B := B) Λ)) := by
          with_reducible convert hv using 1
        with_reducible convert hIH V hV (by with_reducible convert hv' using 1; congr! 20) using 1
        congr! 20
    have hcount := hδret hδ N Q hQ hqQ hdiv a b hab hsite rates hrates hrate P hP t (testPins E U) J
      (by with_reducible convert hTJ using 1) hJpos hJF hJP hF hframe
      (by with_reducible convert growth_subtype _ _ _ J hg using 1) hroom
      (by with_reducible convert hb using 1)
    rw [returnFraction_layer]
    have hfinal : 2 * ((∑ c, layerMass (finRotate (N + 1)) a b P rates c *
      returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
        (testPins E U)) / U.card) ≤ p := by
      have hcard : U.card = J.card := Finset.card_image_of_injective _ hinj
      rw [hcard]
      have hcardpos : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJpos
      have hdivcount := (div_le_iff₀ hcardpos).mpr hcount
      nlinarith
    with_reducible convert hfinal using 1
    congr! 20

/-! ### Regularity with a high power of the radius -/

theorem sharp_regularity (d M : ℕ) (L : ℝ) (hL : (2 * (d + 1) : ℕ) ≤ L) :
    ∃ p₀ > 0, ∃ C ≥ 0, ∀ (B : Type) [Fintype B] [Nonempty B]
      (Λ : Finset (Geometry.Site (d + 1))) (m : ℕ) (s : Equiv.Perm (Fin m))
      (a b : Fin m → Slots (B := B) Λ) (P : Set (Fin m × Slots (B := B) Λ))
      (rates : Fin m → ℝ) (_hrates : ∀ i, 0 ≤ rates i ∧ rates i ≤ 1) (p : ℝ),
      0 ≤ p → p ≤ p₀ →
      (∀ U : Finset (Fin m × Slots (B := B) Λ),
        cutAdmissible (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L U →
        Disjoint P (U : Set (Fin m × Slots (B := B) Λ)) →
        (∑ c, if ∀ j ∈ U, ¬Return.HasHit (LayeredExchange.coinWiring s a b c) P j then
          Pin.pinDensity (LayeredExchange.layerWeight rates)
            (LayeredExchange.coinWiring s a b) P c else 0) ≤ p ^ U.card) →
      ∀ t x R, (∑ c, layerMass s a b P rates c *
        (if ¬Regular (blocked Λ (holeCut s (fun i => Equiv.swap (a i) (b i)) c P t)) x R M
          (1 / (100 * (d + 1 : ℝ))) then (1 : ℝ) else 0)) ≤
          C * ((1 + (R : ℝ)) ^ (d + 1) * p ^ (2 * (d + 1)) +
            (1 + (R : ℝ)) ^ (-(d + 1 : ℝ))) := by
  obtain ⟨b, hb, hba⟩ := exists_witness_scale
  obtain ⟨p₀, hp₀, C, hC, hr⟩ := uniform_layer_regularity d M b hb ((1 : ℝ) / 100) L
    (1 / (100 * (d + 1 : ℝ))) (d + 1) (by norm_num) hL hba (by positivity) (by positivity)
  refine ⟨p₀, hp₀, C, hC, ?_⟩
  intro B _ _ Λ m s a b P rates hrates p hp hpp hIH t x R
  have hcut := cut_moment_of_induction (fun v : Slots (B := B) Λ => v.1.val) ((1 : ℝ) / 100) L
    s a b P rates p (by
      intro U hU hdis
      have h1 := hIH U
      have h2 := h1 hU
      have h3 := h2 hdis
      with_reducible convert h3 using 1; congr! 20) t
  have hh := hr (Fin m) (Slots (B := B) Λ) (fun v => v.1.val) s a b P rates hrates t p hp hpp
    hcut x R
  simp only [layerBlocked_frame, mul_ite, mul_one, mul_zero] at hh ⊢
  with_reducible convert hh using 1; congr! 20

/-! ### The errors are of the diffusive order -/

lemma half_pow_le_tau (d : ℕ) : ∃ C ≥ 0, ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    (1 / 2 : ℝ) ^ R ≤ C * tau d r := by
  obtain ⟨C, hC, h⟩ := Stretched.exists_polynomial_envelope (Real.log 2) 1 ((d + 1 : ℝ) / 2)
    (Real.log_pos (by norm_num)) one_pos
  refine ⟨C, hC.le, fun r R hr hrR => ?_⟩
  have h1 := h r (by exact_mod_cast hr)
  rw [Real.rpow_one] at h1
  have h2 : Real.exp (-Real.log 2 * r) = (1 / 2 : ℝ) ^ r := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h2] at h1
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hrR).trans h1

lemma irregular_le_tau (d K r : ℕ) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    (1 + ((K * r : ℕ) : ℝ)) ^ (d + 1) * ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (d + 1)) +
      (1 + ((K * r : ℕ) : ℝ)) ^ (-(d + 1 : ℝ)) ≤ (((K : ℝ) + 1) ^ (d + 1) + 1) * tau d r := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hup : 1 + ((K * r : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * r := by push_cast; nlinarith
  have hlow : (r : ℝ) ≤ 1 + ((K * r : ℕ) : ℝ) := by push_cast; nlinarith
  have h1 : (r : ℝ) ^ (d + 1) * ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (d + 1)) ≤ tau d r := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((r : ℝ) ^ (-(10 / 11 : ℝ))),
      ← Real.rpow_mul hrpos.le, ← Real.rpow_add hrpos, tau]
    apply Real.rpow_le_rpow_of_exponent_le hrR
    push_cast
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h2 : (1 + ((K * r : ℕ) : ℝ)) ^ (d + 1) *
      ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (d + 1)) ≤ ((K : ℝ) + 1) ^ (d + 1) * tau d r := by
    calc _ ≤ (((K : ℝ) + 1) * r) ^ (d + 1) * ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (d + 1)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hup _) (by positivity)
      _ = ((K : ℝ) + 1) ^ (d + 1) *
          ((r : ℝ) ^ (d + 1) * ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (d + 1))) := by
          rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (1 + ((K * r : ℕ) : ℝ)) ^ (-(d + 1 : ℝ)) ≤ tau d r := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc _ ≤ (r : ℝ) ^ (-(d + 1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hrpos hlow (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hrR (by linarith)
  linarith

/-! ### The snapshot bound -/

set_option maxHeartbeats 1600000 in
/-- **Diffusive snapshot sparsity** on the time mesh, in dimension `d + 1 ≥ 3`: the bound at the rate
`r ^ (- (d + 1) / 2)` for at most `2 (d + 1)` slots at one time, uniformly in the finite volume, in
the pins `E` that contain the boundary and in the mesh. -/
theorem sharp_mesh_pin_bound (d : ℕ) (hd : 2 ≤ d) (B : Type) [Fintype B] [Nonempty B] :
    ∃ C ≥ 0, ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ (Λ F : Finset (Geometry.Site (d + 1))) (q : ℕ) [NeZero q]
        (edge : Fin q ≃ Edges (B := B) Step Λ) (a₀ b₀ : ℕ → Slots (B := B) Λ)
        (_ha₀ : ∀ j : Fin q, a₀ j = (edge j).val.1)
        (_hb₀ : ∀ j : Fin q, b₀ j = (edge j).val.2),
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme Λ F q a₀ b₀ r δ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ E) →
          ∀ (t : Fin (N + 1)) (J : Finset (Slots (B := B) Λ)), J.Nonempty →
          J.card ≤ 2 * (d + 1) → (∀ j ∈ J, (t, j) ∉ E) →
          (∑ c, if ∀ j ∈ J, ¬Return.HasHit
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b c) E (t, j) then
            pinDensity (LayeredExchange.layerWeight rates)
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b) E c else 0) ≤
            (C * (r : ℝ) ^ (-((d + 1 : ℝ) / 2))) ^ J.card := by
  obtain ⟨M, C, hC, R₀, hret⟩ := periodic_return_sharp d hd B (2 * (d + 1))
  obtain ⟨p₀, hp₀, G, hG, hreg⟩ := sharp_regularity d M (2 * (d + 1) : ℕ) le_rfl
  obtain ⟨r₂, hr₂, hcoarse⟩ := coarse_mesh_pin d hd B (2 * (d + 1) : ℕ) le_rfl
  obtain ⟨H, hH, hhalf⟩ := half_pow_le_tau d
  obtain ⟨r₃, hr₃⟩ := eventually_atTop.mp
    ((nat_rpow_tendsto_zero (-(10 / 11 : ℝ)) (by norm_num)).eventually (ge_mem_nhds hp₀))
  obtain ⟨K, hK⟩ := exists_nat_ge
    (max (8 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * Real.exp 1) 2)
  have hK2 : (2 : ℝ) ≤ K := (le_max_right _ _).trans hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hKb : 8 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * Real.exp 1 ≤ (K : ℝ) :=
    (le_max_left _ _).trans hK
  let C' : ℝ := 2 * (C * (G * (((K : ℝ) + 1) ^ (d + 1) + 1) + H + 1))
  refine ⟨C', by positivity, max (max r₂ r₃) (max R₀ 4), by omega, ?_⟩
  intro r hr Λ F q _ edge a₀ b₀ ha₀ hb₀
  have hrr₂ : r₂ ≤ r := by omega
  have hrr₃ : r₃ ≤ r := by omega
  have hrR₀ : R₀ ≤ r := by omega
  have hr4 : 4 ≤ r := by omega
  have hr4R : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hrpos : (0 : ℝ) < r := by linarith
  have hτ : 0 < tau d r := tau_pos hrpos
  let R : ℕ := K * r
  have hRr : r ≤ R := by dsimp only [R]; nlinarith
  have hRcast : (R : ℝ) = K * r := by dsimp only [R]; push_cast; ring
  set p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ)) with hpdef
  have hp : 0 < p := Real.rpow_pos_of_pos hrpos _
  have hpp : p ≤ p₀ := hr₃ r hrr₃
  let ρ : ℝ := G * ((1 + (R : ℝ)) ^ (d + 1) * p ^ (2 * (d + 1)) + (1 + (R : ℝ)) ^ (-(d + 1 : ℝ)))
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ ≤ G * (((K : ℝ) + 1) ^ (d + 1) + 1) * tau d r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (irregular_le_tau d K r (by omega) hK1) hG
  filter_upwards [hret r R ρ hr4R (by rw [hRcast]; nlinarith) (hrR₀.trans hRr) hρ0
      (by rw [hRcast]; exact mul_le_mul_of_nonneg_right hKb hrpos.le)
      Λ F q edge a₀ b₀ ha₀ hb₀,
    hcoarse r hrr₂ Λ F q edge a₀ b₀ ha₀ hb₀] with δ hδret hδcoarse
  intro hδ N Q a b rates hsch E hE t J hJpos hJcard hJE
  have hpins := hδcoarse hδ N Q a b rates hsch
  obtain ⟨hQ, hqQ, hdiv, hab, hsite, hrates, hrate, hF, hframe, hroom⟩ := hsch
  let μ := LayeredExchange.layerWeight rates
  let π := LayeredExchange.coinWiring (finRotate (N + 1)) a b
  have hμ : ∀ c, 0 ≤ μ c := LayeredExchange.layerWeight_nonneg rates hrates
  have hpos : 0 < ∑ c, μ c := by
    have hsum : (∑ c, μ c) = 1 := by
      with_reducible convert LayeredExchange.layerWeight_sum rates using 1
      congr! 20
    rw [hsum]
    norm_num
  have hstable : Stable (lawSymbol μ π) := by
    with_reducible convert LayeredExchange.coinWiring_stable (finRotate (N + 1)) a b rates hrates
      using 1
    congr! 20
  have hinj : Function.Injective (fun j : Slots (B := B) Λ => (t, j)) :=
    fun _ _ h => (Prod.mk.inj h).2
  let U := J.image (fun j => (t, j))
  let P := E ∪ (U : Set (Fin (N + 1) × Slots (B := B) Λ))
  have hUne : U.Nonempty := hJpos.image _
  have hcard : U.card = J.card := Finset.card_image_of_injective _ hinj
  have hdis : Disjoint E (U : Set (Fin (N + 1) × Slots (B := B) Λ)) := by
    apply Set.disjoint_left.mpr
    intro z hz hzU
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzU)
    exact hJE j hj hz
  have hJP : ∀ j ∈ J, (t, j) ∈ P := fun j hj => Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hJF : ∀ j ∈ J, j.1.val ∈ F := by
    intro j hj
    by_contra hn
    exact hJE j hj (hE _ hn)
  have hP : ∀ z, z.2.1.val ∉ F → z ∈ P := fun z hz => Or.inl (hE z hz)
  have hTJ : (testPins E U).image Subtype.val = Serial.targetsAt N t J := by
    with_reducible convert image_testPins E U using 1
    · congr! 20
    · unfold Serial.targetsAt U
      congr! 20
  have hb : ∀ u x, (∑ c, layerMass (finRotate (N + 1)) a b P rates c *
      (if ¬Regular (blocked Λ (holeCut (finRotate (N + 1))
          (fun i => Equiv.swap (a i) (b i)) c P u))
        x R M (1 / (100 * (d + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ := by
    intro u x
    have hr := hreg B Λ (N + 1) (finRotate (N + 1)) a b P rates hrates p hp.le hpp ?_ u x R
    · with_reducible convert hr using 1
    · intro V hV hv
      with_reducible convert hpins P hP V hV hv using 1
  have hcount := hδret hδ N Q hQ hqQ hdiv a b hab hsite rates hrates hrate P hP t (testPins E U) J
    (by with_reducible convert hTJ using 1) hJcard hJF hJP hF hframe hroom
    (by with_reducible convert hb using 1)
  have htest := finite_simultaneous_pin_test μ π hμ hpos hstable E U hUne hdis
  have hlayer := returnFraction_layer (finRotate (N + 1)) a b rates E U
  have hJ1 : (1 : ℝ) ≤ J.card := by exact_mod_cast Finset.card_pos.mpr hJpos
  have hbig : C * (ρ + (1 / 2) ^ R + tau d r) ≤ C' / 2 * tau d r := by
    have e1 := hhalf r R (by omega) hRr
    have e2 : C' / 2 * tau d r = C * (G * (((K : ℝ) + 1) ^ (d + 1) + 1) * tau d r +
        H * tau d r + tau d r) := by dsimp only [C']; ring
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith
  have hfrac : returnFraction μ π E U ≤ C' / 2 * tau d r := by
    have h0 : 0 ≤ C' / 2 * tau d r := by positivity
    have h1 : returnFraction μ π E U =
        (∑ c, layerMass (finRotate (N + 1)) a b P rates c *
          returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
            (testPins E U)) / J.card := by
      rw [← hcard]
      with_reducible convert hlayer using 1
      congr! 20
    rw [h1, div_le_iff₀ (by linarith)]
    calc _ ≤ C * (ρ + (1 / 2) ^ R + tau d r) := by with_reducible convert hcount using 1
      _ ≤ C' / 2 * tau d r := hbig
      _ ≤ _ := le_mul_of_one_le_right h0 hJ1
  have hfrac0 : 0 ≤ returnFraction μ π E U := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact pinDensity_nonneg μ π hμ hpos _ _
    · exact le_rfl
  have hfinal : (2 * returnFraction μ π E U) ^ U.card ≤ (C' * tau d r) ^ J.card := by
    rw [hcard]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine le_trans (le_of_eq ?_) (htest.trans hfinal)
  apply Finset.sum_congr rfl
  intro c _
  simp only [U, Finset.forall_mem_image]
  rfl

end HeisenbergDyson.Sharp
