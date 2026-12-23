-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusReturn
public import HeisenbergDyson.TorusSlices

@[expose] public section

/-!
# Sparse pins on a large torus

At one time, the slots of a sparse set all lie on strands that miss the pins with probability at most
`β ^ (- 10 / 11)` for each slot, uniformly in the side of the torus, for every probability
`θ ≥ L ^ (- 5 / 2)` of the switches to the stationary partners and all further pins.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular HeisenbergDyson.Range

open HeisenbergDyson.Range (holeCut_moment)

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

attribute [local irreducible] Pin.pinDensity LayeredExchange.layerWeight
  LayeredExchange.coinWiring Exposure.layerMass Exposure.layerHistory Cycle.MissingSet
  Return.HasHit Exposure.exposedSweep

section Pins
attribute [-instance] instDecidableEqFin
@[reducible] local instance pinsDecEq (α : Type*) : DecidableEq α := Classical.decEq α
open OAI.Heisenberg.Cycle OAI.Heisenberg.Pin OAI.Heisenberg.Bootstrap
open HeisenbergDyson.Numerics

private lemma growthOf_nonneg (ch : Charts C) : 0 ≤ growthOf ch := by
  unfold growthOf
  positivity

private lemma torus_parameters (hk : 2 ≤ k) {D₀ K G p₀ : ℝ} (hD₀ : 0 ≤ D₀) (hK : 0 ≤ K)
    (hG : 0 ≤ G) (hp₀ : 0 < p₀) :
    ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r → ∃ R : ℕ,
      0 < (r : ℝ) ^ (-(10 / 11 : ℝ)) ∧ (r : ℝ) ^ (-(10 / 11 : ℝ)) ≤ 1 ∧
      (r : ℝ) ^ (-(10 / 11 : ℝ)) ≤ p₀ ∧ (0 : ℝ) < r ∧ D₀ ≤ R ∧ D₀ * r ≤ R ∧
      2 * (G * ((1 + (R : ℝ)) ^ (k + 1) * ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ (2 * (k + 1)) +
        (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) + 1 / (1 + (R : ℝ))) +
        8 * K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / r < (r : ℝ) ^ (-(10 / 11 : ℝ)) / 8 := by
  obtain ⟨r₁, hr₁, hpar⟩ := Sharp.coarse_parameters (k + 1) (by omega) D₀ (2 * K) (2 * G + 1) p₀
    (by positivity) (by positivity) hp₀
  refine ⟨r₁, hr₁, fun r hr => ?_⟩
  obtain ⟨R, hp, hpp, _hR1, hclock, herr⟩ := hpar r hr
  refine ⟨R, ?_⟩
  set p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ))
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr₁.trans hr
  have hs : (0 : ℝ) < r := by linarith
  have hp1 : p ≤ 1 := by
    calc p = (r : ℝ) ^ (-(10 / 11 : ℝ)) := rfl
      _ ≤ (r : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hDR : D₀ * r ≤ R := by
    refine le_trans ?_ hclock
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : D₀ * 1 ≤ D₀ * (8 * Real.exp 1) := mul_le_mul_of_nonneg_left (by linarith) hD₀
    have h3 := mul_le_mul_of_nonneg_right h2 hs.le
    linarith
  have hDR1 : D₀ ≤ R := (le_mul_of_one_le_right hD₀ hr1).trans hDR
  have hpow : (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))) ≤ 1 / (1 + (R : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le
    · linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hX : 0 ≤ (1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) := by positivity
  have hρ : G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
      (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) ≤
      G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) + 1 / (1 + (R : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hG
  have herr' : 2 * (G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
        (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ)))) + 1 / (1 + (R : ℝ))) +
        8 * K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / r < p / 8 := by
    have h2 : 2 * (2 * (G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) + 1 / (1 + (R : ℝ))) +
        1 / (1 + (R : ℝ))) + 8 * K * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / r) +
        2 * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1))) =
        2 * ((2 * G + 1) * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) + 1 / (1 + (R : ℝ))) +
          1 / (1 + (R : ℝ))) + 8 * (2 * K) * (1 + (R : ℝ)) ^ ((1 : ℝ) / 100) / r := by ring
    linarith
  exact ⟨hp, hp1, hpp, hs, hDR1, hDR, herr'⟩

attribute [local irreducible] cutAdmissible localGrowth

/-- The pin bound at one set of pins gives the moment bound of all slices. -/
private lemma torus_moment_of_pins (ch : Charts C) {B : Type} [Fintype B] {L : ℕ} [NeZero L]
    {N : ℕ} (a b : Fin (N + 1) → TSlots (k + 1) L B)
    (P : Set (Fin (N + 1) × TSlots (k + 1) L B))
    (rates : Fin (N + 1) → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ U : Finset (Fin (N + 1) × TSlots (k + 1) L B),
      cutAdmissible (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) U →
      Disjoint P (U : Set (Fin (N + 1) × TSlots (k + 1) L B)) →
      (∑ c, if ∀ j ∈ U, ¬ Return.HasHit
          (LayeredExchange.coinWiring (finRotate (N + 1)) a b c) P j then
        Pin.pinDensity (LayeredExchange.layerWeight rates)
          (LayeredExchange.coinWiring (finRotate (N + 1)) a b) P c else 0) ≤ p ^ U.card)
    (t : Fin (N + 1)) (U : Finset (TSlots (k + 1) L B))
    (hU : localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) U) :
    (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
      (if ∀ j ∈ U, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t
        then (1 : ℝ) else 0)) ≤ p ^ U.card := by
  have h1 := cut_moment_of_induction (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100)
    (growthOf ch) (finRotate (N + 1)) a b P rates p (fun V hV hd => by
      (with_reducible convert h V hV hd using 1) <;> congr! 20) t U hU
  have h2 := holeCut_moment (finRotate (N + 1)) a b P rates hp t U (fun hUP => by
    (with_reducible convert h1 hUP using 1) <;> congr! 20)
  (with_reducible convert h2 using 1) <;> congr! 20

set_option maxHeartbeats 1600000 in
/-- **The coarse pin bound at every large scale on the torus**, for sets of slots of slow growth at
one time. -/
private theorem torus_coarse_pin (hk : 2 ≤ k) (ch : Charts C) (B : Type) [Fintype B] [Nonempty B]
    (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ), TorusPattern C a₀ b₀ w q w₀ →
        ∀ θ : ℝ, (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ → θ ≤ 1 →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → TSlots (k + 1) L B) (rates : Fin (N + 1) → ℝ),
          TorusScheme q a₀ b₀ w r δ θ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × TSlots (k + 1) L B),
          (∀ z, z.2 ∉ realSlots (k + 1) L B → z ∈ E) →
          ∀ U : Finset (Fin (N + 1) × TSlots (k + 1) L B),
          cutAdmissible (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) U →
          Disjoint E (U : Set (Fin (N + 1) × TSlots (k + 1) L B)) →
          (∑ c, if ∀ j ∈ U, ¬ Return.HasHit
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b c) E j then
            Pin.pinDensity (LayeredExchange.layerWeight rates)
              (LayeredExchange.coinWiring (finRotate (N + 1)) a b) E c else 0) ≤
            ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ U.card := by
  obtain ⟨M, K, hK, D₀, hD₀, hret⟩ := torus_return hk ch B (growthOf ch)
    (growthOf_nonneg ch) w₀ hw₀
  obtain ⟨p₀, hp₀, G, hG, hreg⟩ := torus_slices ch B M
  obtain ⟨r₁, hr₁, hpar⟩ := torus_parameters hk hD₀ hK hG hp₀
  refine ⟨r₁, hr₁, ?_⟩
  intro r hr
  obtain ⟨R, hp, hp1, hpp, hs, hDR1, hDR, herr⟩ := hpar r hr
  set p : ℝ := (r : ℝ) ^ (-(10 / 11 : ℝ))
  let ρ : ℝ := G * ((1 + (R : ℝ)) ^ (k + 1) * p ^ (2 * (k + 1)) +
    (1 + (R : ℝ)) ^ (-(4 * (k + 1 : ℝ))))
  filter_upwards [hret p r R ρ hp hp1 hs hDR1 hDR herr] with L hLret
  intro _ q _ a₀ b₀ w hpat θ hθ1 hθ2
  filter_upwards [hLret q a₀ b₀ w hpat θ hθ1 hθ2] with δ hδret
  intro hδ N Q a b rates hsch
  have hret' := hδret hδ N Q a b rates hsch
  have hrates := hsch.unit
  let E₀ : Set (Fin (N + 1) × TSlots (k + 1) L B) := {z | z.2 ∉ realSlots (k + 1) L B}
  let μ := LayeredExchange.layerWeight rates
  let π := LayeredExchange.coinWiring (finRotate (N + 1)) a b
  have hμ : ∀ c, 0 ≤ μ c := LayeredExchange.layerWeight_nonneg rates hrates
  have hpos : 0 < ∑ c, μ c := by
    have hsum : (∑ c, μ c) = 1 := by
      (with_reducible convert LayeredExchange.layerWeight_sum rates using 1) <;> congr! 20
    rw [hsum]
    norm_num
  have hstable : Stable (lawSymbol μ π) := by
    have hst := LayeredExchange.coinWiring_stable (finRotate (N + 1)) a b rates hrates
    (with_reducible convert hst using 1) <;> congr! 20
  have hh := Pin.finite_pin_induction μ π hμ hpos hstable E₀
    (cutAdmissible (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch)) p hp.le
    ?_
  · intro E hE U hU hdis
    have hEE : E₀ ⊆ E := fun z hz => hE z hz
    (with_reducible convert hh E hEE U hU hdis using 1) <;> congr! 20
  · intro E hE U hUne hU hdis hIH
    unfold cutAdmissible at hU
    obtain ⟨t, J, rfl, hg⟩ := hU
    have hinj : Function.Injective (fun j : TSlots (k + 1) L B => (t, j)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hJpos : J.Nonempty := by simpa only [Finset.image_nonempty] using hUne
    let U := J.image (fun j => (t, j))
    let P := E ∪ (U : Set (Fin (N + 1) × TSlots (k + 1) L B))
    have hdis' : Disjoint E (U : Set (Fin (N + 1) × TSlots (k + 1) L B)) := by
      (with_reducible convert hdis using 1) <;> congr! 20
    have hJP : ∀ j ∈ J, (t, j) ∈ P := fun j hj =>
      Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hJreal : ∀ j ∈ J, j ∈ realSlots (k + 1) L B := by
      intro j hj
      by_contra hn
      have he : (t, j) ∈ E := hE hn
      exact Set.disjoint_left.mp hdis' he (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hP : ∀ z, z.2 ∉ realSlots (k + 1) L B → z ∈ P := fun z hz => Or.inl (hE hz)
    have hTJ : (testPins E U).image Subtype.val = Serial.targetsAt N t J := by
      calc (testPins E U).image Subtype.val
          = U := by (with_reducible convert image_testPins E U using 1) <;> congr! 20
        _ = Serial.targetsAt N t J := by dsimp only [U]; unfold Serial.targetsAt; congr! 20
    have hmom := torus_moment_of_pins ch a b P rates hp.le fun V hV hv => by
      have hv' : Disjoint (E ∪ ((J.image (fun j => (t, j))) :
          Set (Fin (N + 1) × TSlots (k + 1) L B)))
          (V : Set (Fin (N + 1) × TSlots (k + 1) L B)) := by
        (with_reducible convert hv using 1) <;> congr! 20
      have hres := hIH V hV (by (with_reducible convert hv' using 1) <;> congr! 20)
      (with_reducible convert hres using 1) <;> congr! 20
    have hsum_le : (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c) ≤ 1 := by
      have h1 := (layerMass_sum (finRotate (N + 1)) a b P rates hrates).le
      (with_reducible convert h1 using 1) <;> congr! 20
    have hb : ∀ u y, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
        (if RegularAt ch (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
          c P u) y R M then (0 : ℝ) else 1)) ≤ ρ := fun u y =>
      hreg L (Fin (N + 1) → Bool) (Exposure.layerMass (finRotate (N + 1)) a b P rates)
        (fun c => holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P u) p
        (layerMass_nonneg (finRotate (N + 1)) a b P rates hrates) hsum_le
        hp.le hpp (fun V _ hV => by
          (with_reducible convert hmom u V hV using 1) <;> congr! 20) y R
    have hcount := hret' P hP t (testPins E U) J
      (by (with_reducible convert hTJ using 1) <;> congr! 20) hJpos hg hJreal hJP
      (fun u y => by (with_reducible convert hb u y using 1) <;> congr! 20)
    have hcount' : (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
        returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
          (testPins E U)) ≤ p / 2 * J.card := by
      (with_reducible convert hcount using 1) <;> congr! 20
    rw [returnFraction_layer]
    have hfinal : 2 * ((∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
        returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P
          (testPins E U)) / U.card) ≤ p := by
      have hcard : U.card = J.card := Finset.card_image_of_injective _ hinj
      rw [hcard]
      have hcardpos : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJpos
      have hdivcount := (div_le_iff₀ hcardpos).mpr hcount'
      linarith
    (with_reducible convert hfinal using 1) <;> congr! 20

end Pins

/-- **Sparse pins on a large torus**, the bound (9.2) on the mesh. -/
theorem torus_pins (hk : 2 ≤ k) (ch : Charts C) (B : Type) [Fintype B] [Nonempty B] (w₀ : ℝ)
    (hw₀ : 0 < w₀) :
    ∃ r₁ : ℕ, 1 ≤ r₁ ∧ ∀ r : ℕ, r₁ ≤ r →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ), TorusPattern C a₀ b₀ w q w₀ →
        ∀ θ : ℝ, (L : ℝ) ^ (-(5 / 2 : ℝ)) ≤ θ → θ ≤ 1 →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → TSlots (k + 1) L B) (rates : Fin (N + 1) → ℝ),
          TorusScheme q a₀ b₀ w r δ θ N Q a b rates →
          ∀ E : Set (Fin (N + 1) × TSlots (k + 1) L B),
          (∀ z, z.2 ∉ realSlots (k + 1) L B → z ∈ E) →
          ∀ (t : Fin (N + 1)) (J : Finset (TSlots (k + 1) L B)),
          (∀ j ∈ J, j ∈ realSlots (k + 1) L B) →
          localGrowth (fun v : TSlots (k + 1) L B => pos v.1) ((1 : ℝ) / 100) (growthOf ch) J →
          (∑ c, Exposure.layerMass (finRotate (N + 1)) a b E rates c *
            (if ∀ j ∈ J, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c E t
              then (1 : ℝ) else 0)) ≤ ((r : ℝ) ^ (-(10 / 11 : ℝ))) ^ J.card := by
  obtain ⟨r₁, hr₁, hpin⟩ := torus_coarse_pin hk ch B w₀ hw₀
  refine ⟨r₁, hr₁, fun r hr => ?_⟩
  filter_upwards [hpin r hr] with L hL
  intro _ q _ a₀ b₀ w hpat θ hθ1 hθ2
  filter_upwards [hL q a₀ b₀ w hpat θ hθ1 hθ2] with δ hδ
  intro hδ0 N Q a b rates hsch E hE t J _ hJ
  have h := torus_moment_of_pins ch a b E rates (Real.rpow_nonneg (Nat.cast_nonneg r) _)
    (hδ hδ0 N Q a b rates hsch E hE) t J hJ
  (with_reducible convert h using 1) <;> congr! 20

end HeisenbergDyson.Torus
