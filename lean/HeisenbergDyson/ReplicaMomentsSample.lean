-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.ReplicaMomentsTrace
import HeisenbergDyson.ReplicaMomentsChoice
import HeisenbergDyson.ReplicaMomentsExponent

/-!
# The random partition functions

The traces over many layers with random signs, multiplied by a positive number, are random functions
without zeros on the right half-plane, and the means of their products are close to traces of
exponentials on the copies.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open Filter Topology OAI.Heisenberg HeisenbergDyson.LeeYang HeisenbergDyson.Entropy

namespace HeisenbergDyson

open private exp_isHermitian_posSemidef_and_trace_pos from HeisenbergDyson.SpinRotation
open private logTr_eq from HeisenbergDyson.VarEntropy

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- The limit of the means of products of `j` values, `q ^ j` times a trace on the copies. -/
def replicaTrace (ℓ : ℕ) (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ))
    (q : ℝ) (j : ℕ) (ζ : Fin j → ℂ) : ℂ :=
  (q : ℂ) ^ j * (NormedSpace.exp (replicaExponent ℓ j c t G ζ)).trace

/-- The trace is largest at real fields. -/
lemma replicaTrace_norm (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ))
    {q : ℝ} (hq : 0 ≤ q) (j : ℕ) (ζ : Fin j → ℂ) :
    ‖replicaTrace ℓ c t G q j ζ‖ ≤ (replicaTrace ℓ c t G q j fun a => ((ζ a).re : ℂ)).re := by
  have h := trace_exp_imaginary (replicaExponent_hermitian j c t G fun a => (ζ a).re)
    (spinField_hermitian (ℓ := ℓ) 1 fun p : X × Fin j => t * (ζ p.2).im)
  rw [← replicaExponent_split] at h
  rw [replicaTrace, replicaTrace, ← Complex.ofReal_pow, Complex.re_ofReal_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq j)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hq j)

/-- **The value at a real field**, when the exponent is known up to a constant. -/
lemma replicaTrace_real (c : X → X → ℝ≥0) (t : ℝ) {n : ℕ} (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ))
    {q : ℝ} (j : ℕ) (x : Fin j → ℝ) [I : Fintype (X × Fin j → Fin (ℓ + 1))]
    [E : DecidableEq (X × Fin j → Fin (ℓ + 1))]
    {F : Observable (X × Fin j) ℓ} {r P : ℝ}
    (hF : (replicaExponent ℓ j c t G fun a => (x a : ℂ)) = F + ((j * r : ℝ) : ℂ) • 1)
    (hq : q = Real.exp (-r - P)) :
    (replicaTrace ℓ c t G q j fun a => (x a : ℂ)).re = Real.exp (logTr F - j * P) := by
  have key : (replicaTrace ℓ c t G q j fun a => (x a : ℂ)) =
      (q : ℂ) ^ j * (NormedSpace.exp (replicaExponent ℓ j c t G fun a => (x a : ℂ))).trace := by
    rw [replicaTrace]
    congr!
  have h1 := (exp_isHermitian_posSemidef_and_trace_pos (replicaExponent_hermitian j c t G x)).2
  rw [hF, trace_exp_add_const, Complex.re_ofReal_mul] at h1
  have h2 : 0 < (NormedSpace.exp F).trace.re := pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have h3 : q ^ j = Real.exp (j * (-r - P)) := by rw [hq, Real.exp_nat_mul]
  rw [key, hF, trace_exp_add_const, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, sub_eq_add_neg, Real.exp_add, logTr_eq, Real.exp_log h2, h3, ← mul_assoc,
    ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- **The random functions.** -/
theorem exists_sample (c : X → X → ℝ≥0) {t : ℝ} (ht : 0 < t) {n : ℕ}
    (G : Fin n → Fin 3 × (X × Fin ℓ → ℝ)) {q : ℝ} (hq : 0 < q) (J : ℕ) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Z : Ω → ℂ → ℂ),
      ReplicaSample J K η (replicaTrace ℓ c t G q) Ω w Z := by
  have h1 : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.range (J + 1), ∀ ζ : Fin j → ℂ, (∀ a, ‖ζ a‖ ≤ K) →
      ‖((Fintype.card (Fin k → Fin n → Bool) : ℂ))⁻¹ *
          (∑ σ : Fin k → Fin n → Bool, ∏ a, pulseTrace ℓ c t G k σ (ζ a)) -
        (NormedSpace.exp (replicaExponent ℓ j c t G ζ)).trace‖ ≤ η / q ^ j := by
    rw [Filter.eventually_all_finset]
    exact fun j _ => replica_limit ℓ c ht.le G j K (div_pos hη (pow_pos hq j))
  obtain ⟨k, hk, hk0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  have hcard : (Fintype.card (Fin k → Fin n → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have ha : 0 < t / k := div_pos ht (by exact_mod_cast hk0)
  refine ⟨Fin k → Fin n → Bool, inferInstance, fun _ => (Fintype.card (Fin k → Fin n → Bool) : ℝ)⁻¹,
    fun σ ζ => (q : ℂ) * pulseTrace ℓ c t G k σ ζ, ?_⟩
  constructor
  · exact fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  · exact fun σ => (pulse_trace_entire ℓ (exchangeList ℓ c) (1 / k) (t / k) _).1.const_mul _
  · exact fun σ ζ hζ => mul_ne_zero (by exact_mod_cast hq.ne')
      (pulse_trace_ne_zero ℓ (exchangeList ℓ c) (by positivity) ha hk0 _ hζ)
  · intro σ ζ
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    exact congrArg _ ((pulse_trace_entire ℓ (exchangeList ℓ c) (1 / k) (t / k) _).2 ζ)
  · intro j hj ζ hζ
    have h2 := hk j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) ζ hζ
    have h3 : ∑ σ : Fin k → Fin n → Bool, (((Fintype.card (Fin k → Fin n → Bool) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∏ a, ((q : ℂ) * pulseTrace ℓ c t G k σ (ζ a)) =
        (q : ℂ) ^ j * ((Fintype.card (Fin k → Fin n → Bool) : ℂ)⁻¹ *
          ∑ σ : Fin k → Fin n → Bool, ∏ a, pulseTrace ℓ c t G k σ (ζ a)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    rw [h3, replicaTrace, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
    calc q ^ j * _ ≤ q ^ j * (η / q ^ j) := mul_le_mul_of_nonneg_left h2 (pow_pos hq j).le
      _ = η := mul_div_cancel₀ η (pow_pos hq j).ne'

end HeisenbergDyson
