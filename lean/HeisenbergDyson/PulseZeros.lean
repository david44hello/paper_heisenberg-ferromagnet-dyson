-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinZeros
public import HeisenbergDyson.PulseZerosTrace
public import HeisenbergDyson.PulseZerosEntire

@[expose] public section

/-!
# Traces of layers with real pulses have no zeros

Between symmetrized exchange layers the slots are multiplied by real matrices of determinant one, and a
field in the second direction acts in every layer. The trace has no zero for fields with positive real
part.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg

namespace HeisenbergDyson.LeeYang

variable {V : Type} [Fintype V]

/-- The spin matrices of one slot; `true` is the level `1 / 2` of the third component. -/
def slotSpin : Fin 3 → Matrix Bool Bool ℂ :=
  ![fun s t => if s = t then 0 else 1 / 2,
    fun s t => if s = t then 0 else if s then -(Complex.I / 2) else Complex.I / 2,
    fun s t => if s = t then (if s then 1 / 2 else -(1 / 2)) else 0]

/-- The matrix `A` at the slot `i`. -/
def atSlot (i : V) (A : Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  fun σ τ => if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0

/-- `∑_i v_i s_i^a`. -/
def slotSum (v : V → ℝ) (a : Fin 3) : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i, (v i : ℂ) • atSlot i (slotSpin a)

/-- **A real generator**: `∑ v_i s_i^1`, `i ∑ v_i s_i^2` or `∑ v_i s_i^3`. -/
def pulse (g : Fin 3 × (V → ℝ)) : Matrix (V → Bool) (V → Bool) ℂ :=
  (if g.1 = 1 then Complex.I else 1) • slotSum g.2 g.1

/-- One layer: a symmetrized exchange semigroup, the pulses of a list, and the field `ζ` in the second
direction. -/
def pulseLayer {X : Type} [Fintype X] (ℓ : ℕ) (L : List (Exchange (X × Fin ℓ))) (t a : ℝ)
    (Γ : List (Fin 3 × (X × Fin ℓ → ℝ))) (ζ : ℂ) :
    Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ :=
  (Surface.colorSymmetrizer X ℓ *
      NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))).map Complex.ofReal *
    (Γ.map fun g => NormedSpace.exp (pulse g)).prod *
      NormedSpace.exp (((a : ℂ) * ζ) • slotSum (fun _ => 1) 1)

/-! ### Pulses and fields as products of one-slot matrices -/

lemma atSlot_eq_onsite (i : V) (A : Matrix Bool Bool ℂ) :
    atSlot i A = TensorMatrix.onsite i A := by
  ext σ τ
  rw [TensorMatrix.local_entry, atSlot]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    rw [h j (Finset.ne_of_mem_erase hj), Matrix.one_apply_eq]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have h0 : (1 : Matrix Bool Bool ℂ) (σ j) (τ j) = 0 := Matrix.one_apply_ne hne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0, mul_zero]

lemma smul_atSlot (c : ℂ) (i : V) (A : Matrix Bool Bool ℂ) :
    c • atSlot i A = atSlot i (c • A) := by
  ext σ τ
  simp only [atSlot, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The real matrices `s¹`, `i s²`, `s³`. -/
private def realSpin : Fin 3 → Matrix Bool Bool ℝ :=
  ![fun s t => if s = t then 0 else 1 / 2,
    fun s t => if s = t then 0 else if s then 1 / 2 else -(1 / 2),
    fun s t => if s = t then (if s then 1 / 2 else -(1 / 2)) else 0]

private lemma realSpin_map (b : Fin 3) :
    (if b = 1 then Complex.I else 1) • slotSpin b = (realSpin b).map Complex.ofReal := by
  have h := Complex.I_mul_I
  have h1 : Complex.I * (Complex.I / 2) = -(1 / 2) := by linear_combination h / 2
  ext s t
  change (if b = 1 then Complex.I else 1) * slotSpin b s t = (realSpin b s t : ℂ)
  fin_cases b <;> cases s <;> cases t <;> simp [slotSpin, realSpin, h1]

private lemma pulse_eq (g : Fin 3 × (V → ℝ)) :
    pulse g = ∑ i, TensorMatrix.onsite i ((g.2 i • realSpin g.1).map Complex.ofReal) := by
  rw [pulse, slotSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← atSlot_eq_onsite, smul_smul, smul_atSlot, mul_comm, ← smul_smul, realSpin_map]
  congr 1
  ext s t
  simp

private lemma preserves_pulse (g : Fin 3 × (V → ℝ)) : Preserves (NormedSpace.exp (pulse g)) := by
  rw [pulse_eq, exp_sum_onsite]
  exact preserves_tensor fun i p hp => cone_exp_real _ hp

private lemma preserves_pulses (Γ : List (Fin 3 × (V → ℝ))) :
    Preserves (Γ.map fun g => NormedSpace.exp (pulse g)).prod := by
  induction Γ with
  | nil => exact preserves_one
  | cons g Γ ih =>
    rw [List.map_cons, List.prod_cons]
    exact (preserves_pulse g).mul ih

private lemma exp_field_eq (θ : ℂ) :
    NormedSpace.exp (θ • slotSum (fun _ : V => 1) 1) =
      TensorMatrix.tensor fun _ : V => NormedSpace.exp (θ • rot) := by
  rw [← exp_sum_onsite, slotSum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_one, one_smul, smul_atSlot, atSlot_eq_onsite]
  rfl

/-! ### The layers -/

private lemma preserves_prod {k : ℕ} (F : Fin k → Matrix (V → Bool) (V → Bool) ℂ)
    (hF : ∀ u, Preserves (F u)) : Preserves (List.ofFn F).prod := by
  induction k with
  | zero => rw [List.ofFn_zero]; exact preserves_one
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact (hF 0).mul (ih _ fun u => hF u.succ)

section Layers
variable [d : DecidableEq V]

/-- A layer without its field, with a matrix `S` in place of the symmetrizer. -/
private def bareLayer (S : Matrix (V → Bool) (V → Bool) ℝ) (L : List (Exchange V)) (t : ℝ)
    (Γ : List (Fin 3 × (V → ℝ))) : Matrix (V → Bool) (V → Bool) ℂ :=
  (S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))).map Complex.ofReal *
    (Γ.map fun g => NormedSpace.exp (pulse g)).prod

private def fullLayer (S : Matrix (V → Bool) (V → Bool) ℝ) (L : List (Exchange V)) (t a : ℝ)
    (Γ : List (Fin 3 × (V → ℝ))) (ζ : ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  bareLayer S L t Γ * NormedSpace.exp (((a : ℂ) * ζ) • slotSum (fun _ => 1) 1)

private lemma preserves_bareLayer {S : Matrix (V → Bool) (V → Bool) ℝ}
    (hS : Preserves (S.map Complex.ofReal)) (L : List (Exchange V)) {t : ℝ} (ht : 0 ≤ t)
    (Γ : List (Fin 3 × (V → ℝ))) : Preserves (bareLayer S L t Γ) := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [bareLayer, ofReal_mul_map]
  exact (hS.mul (preserves_exchange L ht)).mul (preserves_pulses Γ)

private lemma trace_layers_ne_zero {S : Matrix (V → Bool) (V → Bool) ℝ}
    (hS : Preserves (S.map Complex.ofReal)) (L : List (Exchange V)) {t a : ℝ} (ht : 0 ≤ t)
    (ha : 0 < a) {k : ℕ} (hk : 0 < k) (Γ : Fin k → List (Fin 3 × (V → ℝ))) {ζ : ℂ}
    (hζ : 0 < ζ.re) : (List.ofFn fun u => fullLayer S L t a (Γ u) ζ).prod.trace ≠ 0 := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hre : 0 < ((a : ℂ) * ζ).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos ha hζ
  have hlayer (Δ : List (Fin 3 × (V → ℝ))) : fullLayer S L t a Δ ζ = bareLayer S L t Δ *
      TensorMatrix.tensor fun _ => NormedSpace.exp (((a : ℂ) * ζ) • rot) := by
    rw [← exp_field_eq, fullLayer]
  have hfield : Preserves
      (TensorMatrix.tensor fun _ : V => NormedSpace.exp (((a : ℂ) * ζ) • rot)) :=
    preserves_tensor fun _ p hp => cone_exp_rot hre.le hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [hlayer]
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    ← Matrix.mul_assoc]
  exact trace_field_ne_zero (Preserves.mul
    (preserves_prod _ fun u => (preserves_bareLayer hS L ht _).mul hfield)
    (preserves_bareLayer hS L ht _)) hre

end Layers

/-- **No zeros for fields with positive real part.** -/
theorem pulse_trace_ne_zero {X : Type} [Fintype X] (ℓ : ℕ) (L : List (Exchange (X × Fin ℓ)))
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) {k : ℕ} (hk : 0 < k)
    (Γ : Fin k → List (Fin 3 × (X × Fin ℓ → ℝ))) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (List.ofFn fun u : Fin k => pulseLayer ℓ L t a (Γ u) ζ).prod.trace ≠ 0 :=
  trace_layers_ne_zero (V := X × Fin ℓ) (preserves_colorSymmetrizer ℓ) L ht ha hk Γ hζ

/-! ### Complex conjugation -/

private lemma conj_atSlot_real (i : V) (A : Matrix Bool Bool ℝ) (σ τ : V → Bool) :
    (starRingEnd ℂ) (atSlot i (A.map Complex.ofReal) σ τ) = atSlot i (A.map Complex.ofReal) σ τ := by
  unfold atSlot
  split_ifs
  · exact Complex.conj_ofReal _
  · exact map_zero _

private lemma conj_pulse (g : Fin 3 × (V → ℝ)) (σ τ : V → Bool) :
    (starRingEnd ℂ) (pulse g σ τ) = pulse g σ τ := by
  simp only [pulse_eq, ← atSlot_eq_onsite, Matrix.sum_apply, map_sum, conj_atSlot_real]

private lemma conj_atSlot_field (i : V) (σ τ : V → Bool) :
    (starRingEnd ℂ) (atSlot i (slotSpin 1) σ τ) = -atSlot i (slotSpin 1) σ τ := by
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have h (s t : Bool) : (starRingEnd ℂ) (slotSpin 1 s t) = -slotSpin 1 s t := by
    cases s <;> cases t <;> simp [slotSpin, h2, neg_div]
  unfold atSlot
  split_ifs
  · exact h _ _
  · simp

private lemma conj_field (a : ℝ) (ζ : ℂ) (σ τ : V → Bool) :
    (starRingEnd ℂ) ((((a : ℂ) * ζ) • slotSum (fun _ : V => 1) 1) σ τ) =
      (((a : ℂ) * -star ζ) • slotSum (fun _ : V => 1) 1) σ τ := by
  simp only [slotSum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sum,
    Complex.conj_ofReal, conj_atSlot_field, Finset.mul_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma conjEntries_fullLayer [DecidableEq V] (S : Matrix (V → Bool) (V → Bool) ℝ)
    (L : List (Exchange V)) (t a : ℝ) (Γ : List (Fin 3 × (V → ℝ))) (ζ : ℂ) :
    conjEntries (fullLayer S L t a Γ ζ) = fullLayer S L t a Γ (-star ζ) := by
  have h1 (g : Fin 3 × (V → ℝ)) : conjEntries (pulse g) = pulse g := by
    ext σ τ; exact conj_pulse g σ τ
  have h2 : conjEntries (((a : ℂ) * ζ) • slotSum (fun _ : V => 1) 1) =
      ((a : ℂ) * -star ζ) • slotSum (fun _ : V => 1) 1 := by
    ext σ τ; exact conj_field a ζ σ τ
  have h3 : conjEntries (Γ.map fun g => NormedSpace.exp (pulse g)).prod =
      (Γ.map fun g => NormedSpace.exp (pulse g)).prod := by
    rw [map_list_prod, List.map_map]
    congr 2
    funext g
    rw [Function.comp, conjEntries_exp, h1]
  rw [fullLayer, bareLayer, map_mul, map_mul, conjEntries_ofReal, h3, conjEntries_exp, h2, fullLayer,
    bareLayer]

private lemma trace_layers_entire [DecidableEq V] (S : Matrix (V → Bool) (V → Bool) ℝ)
    (L : List (Exchange V)) (t a : ℝ) {k : ℕ} (Γ : Fin k → List (Fin 3 × (V → ℝ))) :
    Differentiable ℂ (fun ζ => (List.ofFn fun u => fullLayer S L t a (Γ u) ζ).prod.trace) ∧
      ∀ ζ : ℂ, star (List.ofFn fun u => fullLayer S L t a (Γ u) ζ).prod.trace =
        (List.ofFn fun u => fullLayer S L t a (Γ u) (-star ζ)).prod.trace :=
  ⟨differentiable_trace_prod (a : ℂ) (fun u => bareLayer S L t (Γ u)) (slotSum (fun _ => 1) 1),
    fun ζ => star_trace_prod fun u => conjEntries_fullLayer S L t a (Γ u) ζ⟩

/-- The trace as a function of the field: entire, and complex conjugation reflects the field. -/
theorem pulse_trace_entire {X : Type} [Fintype X] (ℓ : ℕ) (L : List (Exchange (X × Fin ℓ)))
    (t a : ℝ) {k : ℕ} (Γ : Fin k → List (Fin 3 × (X × Fin ℓ → ℝ))) :
    Differentiable ℂ (fun ζ => (List.ofFn fun u : Fin k => pulseLayer ℓ L t a (Γ u) ζ).prod.trace) ∧
      ∀ ζ : ℂ, star (List.ofFn fun u : Fin k => pulseLayer ℓ L t a (Γ u) ζ).prod.trace =
        (List.ofFn fun u : Fin k => pulseLayer ℓ L t a (Γ u) (-star ζ)).prod.trace :=
  trace_layers_entire (V := X × Fin ℓ) (Surface.colorSymmetrizer X ℓ) L t a Γ

end HeisenbergDyson.LeeYang
