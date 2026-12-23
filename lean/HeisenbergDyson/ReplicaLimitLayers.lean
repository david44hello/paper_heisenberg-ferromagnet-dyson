-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaLimitSpin
public import HeisenbergDyson.ReplicaLimitTaylor

@[expose] public section

/-!
# The mean over the signs of the pulses

The layers of the copies with the same signs are one layer on the slots of all copies, driven by the sums
of the generators over the copies. The signs of different layers and pulses are independent, so the mean
of the trace is the trace of a power. One factor of it is `1 + s 𝒢 + O(s²)`, `s` the inverse number of
layers, and the squares of the sums of the generators appear in `𝒢`.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open Filter Topology OAI.Heisenberg HeisenbergDyson.LeeYang

namespace HeisenbergDyson.Replica

variable {X J W : Type} [Fintype X] [Fintype J] [Fintype W] {ℓ : ℕ}

/-! ### One layer -/

/-- The exchange of the slots. -/
def bonds (ℓ : ℕ) (c : X → X → ℝ≥0) : Slots X ℓ := (slotExchange ℓ c).map Complex.ofReal

/-- The sign of a pulse. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

lemma pulse_smul {V : Type} [Fintype V] (b : Fin 3) (r : ℝ) (v : V → ℝ) :
    pulse (b, fun i => r * v i) = (r : ℂ) • pulse (b, v) := by
  simp only [pulse, slotSum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

/-- One layer without the symmetrizer: the exchange for the time `s`, the pulses `r` with their signs,
the field `z`. -/
def layer (Q : Slots X ℓ) {n : ℕ} (P : Fin n → Slots X ℓ) (N : Slots X ℓ) (s r : ℝ)
    (τ : Fin n → Bool) (z : ℂ) : Slots X ℓ :=
  NormedSpace.exp ((s : ℂ) • Q) *
    (List.ofFn fun μ => NormedSpace.exp (((sign (τ μ) * r : ℝ) : ℂ) • P μ)).prod *
      NormedSpace.exp (z • N)

lemma pulseLayer_eq (c : X → X → ℝ≥0) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (s r a : ℝ)
    (τ : Fin n → Bool) (ζ : ℂ) :
    pulseLayer ℓ (exchangeList ℓ c) s a
        (List.ofFn fun μ => ((G μ).1, fun i => sign (τ μ) * r * (G μ).2 i)) ζ =
      (Surface.colorSymmetrizer X ℓ).map Complex.ofReal *
        layer (bonds ℓ c) (fun μ => pulse (G μ)) (slotSum (fun _ => 1) 1) s r τ (a * ζ) := by
  have h1 : (NormedSpace.exp (s • ExchangeMatrix.clockGenerator (clocks (exchangeList ℓ c)))).map
      Complex.ofReal = NormedSpace.exp ((s : ℂ) • bonds ℓ c) := by
    rw [exchangeList_generator, ← exp_ofReal_map]
    congr 1
    ext σ τ
    simp [bonds]
  rw [pulseLayer, map_mul_complex, h1, layer, List.map_ofFn]
  simp only [Function.comp_def, pulse_smul, Matrix.mul_assoc]

/-! ### The layers of all copies -/

/-- The exchange of the slots of all copies. -/
def allBonds (e : X × J ≃ W) (c : X → X → ℝ≥0) : Slots W ℓ :=
  ∑ a, place (slotCopies ℓ e) a (bonds ℓ c)

/-- The sum of a generator over the copies. -/
def allPulse (e : X × J ≃ W) (g : Fin 3 × (X × Fin ℓ → ℝ)) : Slots W ℓ :=
  pulse (g.1, fun i : W × Fin ℓ => g.2 ((e.symm i.1).1, i.2))

/-- The field with the value `ζ a` in the copy `a`. -/
def allField (ℓ : ℕ) (e : X × J ≃ W) (ζ : J → ℂ) : Slots W ℓ :=
  ∑ a, place (slotCopies ℓ e) a (ζ a • slotSum (fun _ => 1) 1)

lemma spread_exp_smul (e : X × J ≃ W) (z : ℂ) (A : J → Slots X ℓ) :
    spread (slotCopies ℓ e) (fun a => NormedSpace.exp (z • A a)) =
      NormedSpace.exp (z • ∑ a, place (slotCopies ℓ e) a (A a)) := by
  rw [← exp_sum_place, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← placeHom_apply, ← placeHom_apply, map_smul]

/-- **The layers of the copies** with the same signs are one layer on all slots. -/
lemma spread_layer (e : X × J ≃ W) (c : X → X → ℝ≥0) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ))
    (s r : ℝ) (z : ℂ) (τ : Fin n → Bool) (ζ : J → ℂ) :
    spread (slotCopies ℓ e) (fun a => layer (bonds ℓ c) (fun μ => pulse (G μ))
        (slotSum (fun _ => 1) 1) s r τ (z * ζ a)) =
      layer (allBonds e c) (fun μ => allPulse e (G μ)) (allField ℓ e ζ) s r τ z := by
  simp only [layer]
  rw [← spread_mul, ← spread_mul, ← spread_ofFn, spread_exp_smul]
  simp only [spread_exp_smul, sum_place_pulse, mul_smul]
  rfl

/-- **The product of the traces of the copies** is one trace over the spins of all copies. -/
theorem prod_trace_layers (e : X × J ≃ W) (c : X → X → ℝ≥0) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (s r a : ℝ) {k : ℕ} (hk : 0 < k)
    (σ : Fin k → Fin n → Bool) (ζ : J → ℂ) :
    ∏ b, (List.ofFn fun u => pulseLayer ℓ (exchangeList ℓ c) s a
        (List.ofFn fun μ => ((G μ).1, fun i => sign (σ u μ) * r * (G μ).2 i)) (ζ b)).prod.trace =
      (List.ofFn fun u => squeeze W ℓ (layer (allBonds e c) (fun μ => allPulse e (G μ))
        (allField ℓ e ζ) s r (σ u) a)).prod.trace := by
  simp only [pulseLayer_eq, trace_layers hk]
  rw [← spread_trace e, ← spread_ofFn]
  simp only [← squeeze_spread, spread_layer]

/-! ### The mean over the signs -/

/-- The mean of a layer over its signs. -/
def meanLayer (Q : Slots X ℓ) {n : ℕ} (P : Fin n → Slots X ℓ) (N : Slots X ℓ) (s r : ℝ) (z : ℂ) :
    Slots X ℓ :=
  NormedSpace.exp ((s : ℂ) • Q) * (List.ofFn fun μ => (2⁻¹ : ℂ) •
    (NormedSpace.exp ((r : ℂ) • P μ) + NormedSpace.exp (-((r : ℂ) • P μ)))).prod *
      NormedSpace.exp (z • N)

lemma mean_layer (Q : Slots X ℓ) {n : ℕ} (P : Fin n → Slots X ℓ) (N : Slots X ℓ) (s r : ℝ) (z : ℂ) :
    ((Fintype.card (Fin n → Bool) : ℂ))⁻¹ • ∑ τ, layer Q P N s r τ z = meanLayer Q P N s r z := by
  simp only [layer]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc, ← mul_smul_comm,
    mean_ofFn_prod fun μ b => NormedSpace.exp (((sign b * r : ℝ) : ℂ) • P μ), meanLayer]
  congr 4
  funext μ
  simp [sign]

/-- **The mean over all signs** is the trace of a power. -/
theorem mean_trace (Q : Slots X ℓ) {n : ℕ} (P : Fin n → Slots X ℓ) (N : Slots X ℓ) (s r : ℝ) (z : ℂ)
    (k : ℕ) :
    ((Fintype.card (Fin k → Fin n → Bool) : ℂ))⁻¹ * ∑ σ : Fin k → Fin n → Bool,
        (List.ofFn fun u => squeeze X ℓ (layer Q P N s r (σ u) z)).prod.trace =
      (squeeze X ℓ (meanLayer Q P N s r z) ^ k).trace := by
  rw [← Matrix.trace_sum, ← smul_eq_mul, ← Matrix.trace_smul,
    mean_ofFn_prod fun (_ : Fin k) τ => squeeze X ℓ (layer Q P N s r τ z), ofFn_prod_const,
    ← mean_layer, map_smul, map_sum]

/-! ### The limit -/

section Limit

open scoped Matrix.Norms.Operator

/-- The mean layer is close to one to first order, uniformly for bounded fields. -/
lemma linearizes_meanLayer {ι : Type*} (Q : Slots X ℓ) {n : ℕ} (P : Fin n → Slots X ℓ)
    (N : ι → Slots X ℓ) {t : ℝ} (ht : 0 ≤ t) {K : ℝ} (hN : ∀ i, ‖N i‖ ≤ K) :
    Linearizes (fun s i => meanLayer Q P (N i) s (√(2 * t * s)) ((t * s : ℝ) : ℂ)) fun i =>
      Q + ∑ μ, (t : ℂ) • P μ ^ 2 + (t : ℂ) • N i := by
  have h1 : Linearizes (fun s (_ : ι) => NormedSpace.exp ((s : ℂ) • Q)) fun _ => Q :=
    linearizes_exp fun _ => le_rfl
  have h2 := linearizes_prod (ι := ι) fun μ => linearizes_cosh (ι := ι) (P μ) ht
  have h3 : Linearizes (fun s i => NormedSpace.exp ((s : ℂ) • (t : ℂ) • N i)) fun i =>
      (t : ℂ) • N i := by
    refine linearizes_exp (K := t * K) fun i => ?_
    rw [norm_real_smul ht]
    exact mul_le_mul_of_nonneg_left (hN i) ht
  have h4 : (fun (s : ℝ) (i : ι) => meanLayer Q P (N i) s (√(2 * t * s))
      ((t * s : ℝ) : ℂ)) = fun (s : ℝ) (i : ι) =>
      NormedSpace.exp ((s : ℂ) • Q) *
        (List.ofFn fun μ => cosh (((√(2 * t * s) : ℝ) : ℂ) • P μ)).prod *
          NormedSpace.exp ((s : ℂ) • (t : ℂ) • N i) := by
    funext s i
    have h5 : ((t * s : ℝ) : ℂ) • N i = (s : ℂ) • (t : ℂ) • N i := by
      rw [smul_smul, Complex.ofReal_mul, mul_comm]
    rw [meanLayer, h5]
    rfl
  rw [h4]
  exact (h1.mul h2).mul h3

/-- The field of the copies is bounded for bounded values. -/
lemma norm_allField_le (ℓ : ℕ) (e : X × J ≃ W) (K : ℝ) :
    ∃ C, ∀ ζ : J → ℂ, (∀ a, ‖ζ a‖ ≤ K) → ‖allField ℓ e ζ‖ ≤ C := by
  refine ⟨∑ a, K * ‖place (slotCopies ℓ e) a (slotSum (fun _ => 1) 1)‖, fun ζ hζ => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← placeHom_apply, map_smul, norm_smul, placeHom_apply]
  exact mul_le_mul_of_nonneg_right (hζ a) (norm_nonneg _)

/-- The traces of the powers converge, uniformly for bounded fields. -/
theorem trace_pow_limit {ι : Type*} (Q : Slots X ℓ) {n : ℕ} (P : Fin n → Slots X ℓ)
    (N : ι → Slots X ℓ) {t : ℝ} (ht : 0 ≤ t) {K : ℝ} (hN : ∀ i, ‖N i‖ ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ i,
      ‖(squeeze X ℓ (meanLayer Q P (N i) (1 / k) (√(2 * t * (1 / k))) ((t * (1 / k) : ℝ) : ℂ)) ^
          k).trace -
        (NormedSpace.exp (squeeze X ℓ (Q + ∑ μ, (t : ℂ) • P μ ^ 2 + (t : ℂ) • N i))).trace‖ ≤ ε := by
  exact ((linearizes_meanLayer Q P N ht hN).map (squeeze X ℓ) squeeze_one).eventually_functional
    (Matrix.traceLinearMap _ ℂ ℂ) hε

end Limit

/-! ### The exponent -/

/-- The exponent on the copies: the exchange, the squares of the sums of the generators over the copies,
and a field in each copy. -/
def exponent (e : X × J ≃ W) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ))
    (ζ : J → ℂ) : Observable W ℓ :=
  (spinExchange ℓ (copiesWeight e c)).map Complex.ofReal +
    (t : ℂ) • squeeze W ℓ (∑ μ, allPulse e (G μ) ^ 2) + spinField ℓ 1 fun p => t * ζ (e.symm p).2

lemma squeeze_allField (e : X × J ≃ W) (t : ℝ) (ζ : J → ℂ) :
    squeeze W ℓ ((t : ℂ) • allField ℓ e ζ) = spinField ℓ 1 fun p => t * ζ (e.symm p).2 := by
  rw [← squeeze_slotField, allField, sum_place_slotSum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Complex.ofReal_one, mul_one]

lemma squeeze_exponent (e : X × J ≃ W) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (ζ : J → ℂ) :
    squeeze W ℓ (allBonds e c + ∑ μ, (t : ℂ) • allPulse e (G μ) ^ 2 + (t : ℂ) • allField ℓ e ζ) =
      exponent e c t G ζ := by
  rw [map_add, map_add, squeeze_allField, ← Finset.smul_sum, map_smul, exponent, allBonds]
  simp only [bonds]
  rw [squeeze_exchange_copies]

open scoped Matrix.Norms.Operator in
/-- **The mean over the signs of the product of the traces**, uniformly for bounded fields. -/
theorem layers_limit (e : X × J ≃ W) (c : X → X → ℝ≥0) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ ζ : J → ℂ, (∀ a, ‖ζ a‖ ≤ K) →
      ‖((Fintype.card (Fin k → Fin n → Bool) : ℂ))⁻¹ *
          (∑ σ : Fin k → Fin n → Bool, ∏ b, (List.ofFn fun u : Fin k =>
            pulseLayer ℓ (exchangeList ℓ c) (1 / k) (t / k) (List.ofFn fun μ => ((G μ).1, fun i =>
              (if σ u μ then 1 else -1) * √(2 * t / k) * (G μ).2 i)) (ζ b)).prod.trace) -
        (NormedSpace.exp (exponent e c t G ζ)).trace‖ ≤ ε := by
  obtain ⟨C, hC⟩ := norm_allField_le ℓ e K
  have h1 := trace_pow_limit (ι := {ζ : J → ℂ // ∀ a, ‖ζ a‖ ≤ K}) (allBonds (ℓ := ℓ) e c)
    (fun μ => allPulse e (G μ)) (fun ζ => allField ℓ e ζ.1) ht (fun ζ => hC ζ.1 ζ.2) hε
  filter_upwards [h1, eventually_gt_atTop 0] with k hk hk0 ζ hζ
  have h2 := hk ⟨ζ, hζ⟩
  rw [squeeze_exponent, ← mean_trace] at h2
  have h3 : (t / k : ℝ) = t * (1 / k) := by ring
  have h4 : (2 * t / k : ℝ) = 2 * t * (1 / k) := by ring
  rw [h3, h4]
  refine le_of_eq_of_le ?_ h2
  congr 3
  exact Finset.sum_congr rfl fun σ _ => prod_trace_layers e c G _ _ _ hk0 σ ζ

end HeisenbergDyson.Replica
