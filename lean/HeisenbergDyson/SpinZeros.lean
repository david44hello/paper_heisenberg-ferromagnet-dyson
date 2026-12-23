-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Symmetrizer
public import OAI.MathematicalPhysics.Heisenberg.PhysicalSpectral

@[expose] public section

/-!
# Zero-freeness of the spin-S partition polynomial in the open unit disc

For arbitrary nonnegative exchange weights on a finite set of sites, the trace of
`exp (∑ c x y • (S_x · S_y - S ^ 2))` against `z ^ (number of deviations)` has no zero for `‖z‖ < 1`.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open Filter Topology
open OAI.Heisenberg OAI.Heisenberg.ExchangeMatrix
attribute [-instance] instDecidableEqFin instDecidableEqProd

namespace HeisenbergDyson.LeeYang

variable {V : Type} [Fintype V]

local notation "M" => SlotColor.matrix

/-! ### Products of lazy exchanges and their limit -/

/-- An exchange of two slots with a rate. -/
abbrev Exchange (V : Type) := ℝ≥0 × (V × V)

def clocks (L : List (Exchange V)) : List (Clock (V → Bool)) :=
  L.map fun e => (e.1, SlotColor.permute (Equiv.swap e.2.1 e.2.2))

lemma keeps_linearMesh (L : List (Exchange V)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → Keeps (linearMesh (clocks L) t) := by
  induction L with
  | nil => exact Eventually.of_forall fun _ _ => keeps_one
  | cons e L ih =>
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), (e.1 : ℝ) * t ≤ 1 := by
      have hc : ContinuousAt (fun t : ℝ => (e.1 : ℝ) * t) 0 := continuousAt_const.mul continuousAt_id
      exact hc.eventually (eventually_le_nhds (by simp))
    filter_upwards [ih, hh] with t ht hrate h0
    have hstep : Keeps (linearStep (e.1 : ℝ) (SlotColor.permute (Equiv.swap e.2.1 e.2.2)) t) :=
      keeps_lazy e.2.1 e.2.2 (mul_nonneg e.1.property h0) hrate
    exact hstep.mul (ht h0)

/-- The row of the fully polarized coloring is trivial. -/
def RowTop (B : Matrix (V → Bool) (V → Bool) ℝ) : Prop :=
  ∀ τ, B (fun _ => true) τ = if τ = (fun _ => true) then 1 else 0

lemma RowTop.mul {B C : Matrix (V → Bool) (V → Bool) ℝ} (hB : RowTop B) (hC : RowTop C) :
    RowTop (B * C) := by
  intro τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ => true)]
  · rw [hB, if_pos rfl, one_mul, hC]
  · intro ρ _ hρ
    rw [hB, if_neg hρ, zero_mul]
  · simp

lemma rowTop_one : RowTop (1 : Matrix (V → Bool) (V → Bool) ℝ) := by
  intro τ; simp [Matrix.one_apply, eq_comm]

lemma rowTop_matrix (π : Equiv.Perm V) : RowTop (M π) := by
  intro τ
  have h : SlotColor.permute π τ = (fun _ => true) ↔ τ = fun _ => true := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (π i)
    · rintro rfl; rfl
  simp only [SlotColor.matrix, h]

lemma RowTop.pow {B : Matrix (V → Bool) (V → Bool) ℝ} (hB : RowTop B) (n : ℕ) :
    RowTop (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact rowTop_one
  | succ n ih => rw [pow_succ]; exact ih.mul hB

lemma rowTop_average {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Matrix (V → Bool) (V → Bool) ℝ) (hf : ∀ i, RowTop (f i)) :
    RowTop ((Fintype.card ι : ℝ)⁻¹ • ∑ i, f i) := by
  intro τ
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.smul_apply, Matrix.sum_apply, hf _ τ, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma rowTop_linearMesh (L : List (Exchange V)) (t : ℝ) : RowTop (linearMesh (clocks L) t) := by
  induction L with
  | nil => exact rowTop_one
  | cons e L ih =>
    have hstep : RowTop (linearStep (e.1 : ℝ) (SlotColor.permute (Equiv.swap e.2.1 e.2.2)) t) := by
      intro τ
      have h1 := rowTop_one (V := V) τ
      have h2 := rowTop_matrix (Equiv.swap e.2.1 e.2.2) τ
      rw [Surface.color_matrix_permutation] at h2
      simp only [linearStep, Matrix.add_apply, Matrix.smul_apply, h1, h2, smul_eq_mul]
      split_ifs <;> ring
    exact hstep.mul ih

/-- A limit of matrices with a symbol free of zeros has a trace free of zeros. -/
theorem fugacityTrace_limit {A : ℕ → Matrix (V → Bool) (V → Bool) ℝ}
    {B : Matrix (V → Bool) (V → Bool) ℝ} (h : ∀ σ, Tendsto (fun n => A n σ σ) atTop (𝓝 (B σ σ)))
    (hA : ∀ᶠ n in atTop, DiscStable (A n)) (hB : B (fun _ => true) (fun _ => true) ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) : fugacityTrace B z ≠ 0 := by
  let p : Polynomial ℂ := ∑ σ : V → Bool, Polynomial.C (B σ σ : ℂ) * Polynomial.X ^ down σ
  have hp (w : ℂ) : p.eval w = fugacityTrace B w := by
    simp [p, fugacityTrace, Polynomial.eval_finset_sum]
  have h0 : p.eval 0 = (B (fun _ => true) (fun _ => true) : ℂ) := by
    rw [hp, fugacityTrace, Finset.sum_eq_single (fun _ => true)]
    · simp [down]
    · intro σ _ hσ
      have : down σ ≠ 0 := by
        unfold down
        rw [Finset.card_ne_zero]
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
        apply hσ
        funext i
        simpa using hc (Finset.mem_univ i)
      simp [this]
    · simp
  have hpne : p ≠ 0 := by
    intro hh
    rw [hh, Polynomial.eval_zero] at h0
    exact hB (by exact_mod_cast h0.symm)
  rw [← hp]
  refine Pin.polynomial_nonvanishing_limit (φ := atTop) (F := fun (n : ℕ) w => fugacityTrace (A n) w) hpne
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)) ?_ ?_ ?_ z (by simpa using hz)
  · refine Eventually.of_forall fun n => ?_
    unfold fugacityTrace
    fun_prop
  · filter_upwards [hA] with n hn w hw
    exact hn.fugacityTrace_ne_zero (by simpa using hw)
  · have : (fun w => p.eval w) = fun w => ∑ σ : V → Bool, (B σ σ : ℂ) * w ^ down σ := by
      funext w; rw [hp]; rfl
    rw [this]
    unfold fugacityTrace
    apply Pin.locallyUniform_finset_sum
    intro σ _
    apply TendstoLocallyUniformlyOn.mul₀
    · exact ((Complex.continuous_ofReal.tendsto (B σ σ)).comp (h σ)).tendstoUniformlyOn_const
        _ |>.tendstoLocallyUniformlyOn
    · exact Pin.locallyUniform_const atTop _ _
    · exact continuousOn_const
    · fun_prop

theorem semigroup_trace_ne_zero {S : Matrix (V → Bool) (V → Bool) ℝ} (hK : Keeps S)
    (hS : RowTop S) (L : List (Exchange V)) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    fugacityTrace (S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))) z ≠ 0 := by
  have hlim := linear_mesh_converges (clocks L) t ht
  have hlim' : Tendsto (fun n : ℕ => S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1)) atTop
      (𝓝 (S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L)))) :=
    hlim.const_mul _
  have hent (σ τ : V → Bool) : Tendsto
      (fun n : ℕ => (S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1)) σ τ) atTop
      (𝓝 ((S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))) σ τ)) :=
    ((Heat.entry σ τ).continuous.tendsto _).comp hlim'
  refine fugacityTrace_limit (A := fun n : ℕ => S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1))
    (fun σ => hent σ σ) ?_ ?_ hz
  · have h0 : Tendsto (fun n : ℕ => t / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    filter_upwards [h0.eventually (keeps_linearMesh L)] with n hn
    have h1 := hK.mul ((hn (by positivity)).pow (n + 1))
    have h2 := h1 1 discStable_one
    rwa [Matrix.mul_one] at h2
  · have h1 : ∀ n : ℕ, (S * (linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1))
        (fun _ => true) (fun _ => true) = 1 := by
      intro n
      rw [hS.mul ((rowTop_linearMesh L _).pow (n + 1)), if_pos rfl]
    have h2 : (S * NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L)))
        (fun _ => true) (fun _ => true) = 1 :=
      tendsto_nhds_unique (hent (fun _ => true) (fun _ => true))
        (tendsto_const_nhds.congr fun n => (h1 n).symm)
    rw [h2]
    exact one_ne_zero

lemma rowTop_colorSymmetrizer {X : Type} [Fintype X] (ℓ : ℕ) :
    RowTop (Surface.colorSymmetrizer X ℓ) := by
  have h := rowTop_average (fun κ : X → Equiv.Perm (Fin ℓ) => M (SlotTensor.fiberPerm κ))
    fun κ => rowTop_matrix _
  unfold Surface.colorSymmetrizer
  convert h using 1
  congr! 20

/-- The trace of a symmetrized weighted exchange semigroup has no zero in the open unit disc. -/
theorem exchange_trace_ne_zero {X : Type} [Fintype X] (ℓ : ℕ) (L : List (Exchange (X × Fin ℓ)))
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    fugacityTrace (Surface.colorSymmetrizer X ℓ *
      NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))) z ≠ 0 :=
  semigroup_trace_ne_zero (keeps_colorSymmetrizer ℓ) (rowTop_colorSymmetrizer ℓ) L ht hz

/-! ### The spin side -/

open SlotTensor TensorMatrix SpinSlots

variable {X : Type} [Fintype X]

/-- `∑ c x y • (S_x · S_y - S ^ 2)` over the pairs of different sites, for spin `S = ℓ / 2`. -/
def spinExchange (ℓ : ℕ) (c : X → X → ℝ≥0) : Matrix (X → SpinSlots.Level ℓ) (X → SpinSlots.Level ℓ) ℝ :=
  ∑ e : X × X, if e.1 = e.2 then 0 else (c e.1 e.2 : ℝ) • (spinBond ℓ e.1 e.2 - ((ℓ : ℝ) ^ 2 / 4) • 1)

def slotExchange (ℓ : ℕ) (c : X → X → ℝ≥0) :
    Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℝ :=
  ∑ e : X × X, if e.1 = e.2 then 0 else (c e.1 e.2 : ℝ) • (slotBond ℓ e.1 e.2 - ((ℓ : ℝ) ^ 2 / 4) • 1)

lemma slotExchange_intertwines (ℓ : ℕ) (c : X → X → ℝ≥0) :
    Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotExchange ℓ c) *
        tensor (fun _ : X => basis ℓ) =
      tensor (fun _ : X => basis ℓ) * spinExchange ℓ c := by
  let r := Matrix.reindexAlgEquiv ℝ ℝ (configEquiv (X := X) ℓ)
  have hr (A : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℝ) :
      r A = Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) A := rfl
  rw [← hr, slotExchange, spinExchange, map_sum, Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with h
  · simp
  · simp only [map_smul, map_sub, map_one, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
    rw [hr, bond_intertwines ℓ h]

/-- The list of all slot exchanges with their rates. -/
def exchangeList (ℓ : ℕ) (c : X → X → ℝ≥0) : List (Exchange (X × Fin ℓ)) :=
  (Finset.univ : Finset ((X × Fin ℓ) × (X × Fin ℓ))).toList.map fun e =>
    (if e.1.1 = e.2.1 then 0 else c e.1.1 e.2.1 / 2, e)

lemma clockGenerator_map {ι : Type*} (L : List ι) (f : ι → Clock (V → Bool)) :
    ExchangeMatrix.clockGenerator (L.map f) =
      (L.map fun i => ((f i).1 : ℝ) • (permutationMatrix (f i).2 - 1)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ExchangeMatrix.clockGenerator, ih]

lemma exchangeList_generator (ℓ : ℕ) (c : X → X → ℝ≥0) :
    ExchangeMatrix.clockGenerator (clocks (exchangeList ℓ c)) = slotExchange ℓ c := by
  rw [clocks, exchangeList, List.map_map, clockGenerator_map, Finset.sum_map_toList]
  let e : ((X × X) × (Fin ℓ × Fin ℓ)) ≃ ((X × Fin ℓ) × (X × Fin ℓ)) := Equiv.prodProdProdComm _ _ _ _
  rw [← e.sum_comp, Fintype.sum_prod_type, slotExchange]
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ _
  by_cases h : x = y
  · simp [e, h]
  · have := sum_clock_pair ℓ x y
    simp only [e, Equiv.prodProdProdComm_apply, Function.comp, h, if_false]
    rw [← this, Fintype.sum_prod_type, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [smul_smul, ← Surface.color_matrix_permutation]
    push_cast
    congr 1
    · ring
    · congr!

theorem weighted_trace_spectral (ℓ : ℕ) (c : X → X → ℝ≥0) (f : ℝ → ℝ) :
    Matrix.trace (Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c) *
      Matrix.diagonal (fun σ : (X × Fin ℓ) → Bool => f (SlotColor.magnetization σ))) =
    Matrix.trace (NormedSpace.exp (spinExchange ℓ c) *
      Matrix.diagonal (fun k : X → SpinSlots.Level ℓ => f (physicalMagnetization ℓ k))) := by
  have hDE : Matrix.reindex (configEquiv ℓ) (configEquiv ℓ)
      (Matrix.diagonal (fun c : (X × Fin ℓ) → Bool => f (SlotColor.magnetization c))) *
        tensor (fun _ : X => basis ℓ) =
      tensor (fun _ : X => basis ℓ) *
        Matrix.diagonal (fun k : X → SpinSlots.Level ℓ => f (physicalMagnetization ℓ k)) := by
    rw [reindex_spectral]
    exact diagonal_function_intertwines _ _ _ (total_diagonal_intertwines (X := X) ℓ) f
  exact trace_reindex_exp_compression (configEquiv ℓ) _ _ _ _ _
    (tensor (fun _ : X => basis ℓ)) (basis_orthonormal ℓ)
    (Surface.colorSymmetrizer_reindex X ℓ) (slotExchange_intertwines ℓ c) hDE

/-- The number of deviations from the fully polarized state, `|X| S - M³`. -/
def deviations (ℓ : ℕ) (k : X → SpinSlots.Level ℓ) : ℕ := ∑ x, (ℓ - (k x).val)

lemma sum_by_level {ι : Type*} [Fintype ι] (a : ι → ℝ) (n : ι → ℕ) (N : ℕ) (hn : ∀ i, n i ≤ N)
    (z : ℂ) : ∑ i, (a i : ℂ) * z ^ n i =
      ∑ m ∈ Finset.range (N + 1), z ^ m * ((∑ i, a i * (if n i = m then 1 else 0) : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (n i)]
  · simp [mul_comm]
  · intro m _ hm
    simp [Ne.symm hm]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn i))) h

lemma magnetization_eq (ℓ : ℕ) (σ : (X × Fin ℓ) → Bool) :
    SlotColor.magnetization σ = (Fintype.card X * ℓ : ℝ) / 2 - down σ := by
  have h1 : ∀ i, (if σ i then (1 : ℝ) / 2 else -1 / 2) = 1 / 2 - if σ i = false then 1 else 0 := by
    intro i; cases σ i <;> norm_num
  unfold SlotColor.magnetization down
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
  push_cast
  ring

lemma physicalMagnetization_eq (ℓ : ℕ) (k : X → SpinSlots.Level ℓ) :
    physicalMagnetization ℓ k = (Fintype.card X * ℓ : ℝ) / 2 - deviations ℓ k := by
  have h1 : ∀ x, ((k x : ℕ) : ℝ) - (ℓ : ℝ) / 2 = (ℓ : ℝ) / 2 - ((ℓ - (k x).val : ℕ) : ℝ) := by
    intro x
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (k x).isLt)]
    ring
  unfold physicalMagnetization deviations
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- The slot trace and the spin trace against `z ^ (number of deviations)` agree. -/
theorem fugacityTrace_eq_spin (ℓ : ℕ) (c : X → X → ℝ≥0) (z : ℂ) :
    fugacityTrace (Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c)) z =
      ∑ k : X → SpinSlots.Level ℓ, ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * z ^ deviations ℓ k := by
  have hd (σ : (X × Fin ℓ) → Bool) : down σ ≤ Fintype.card X * ℓ := by
    refine (Finset.card_le_univ _).trans ?_
    simp
  have hk (k : X → SpinSlots.Level ℓ) : deviations ℓ k ≤ Fintype.card X * ℓ := by
    refine (Finset.sum_le_sum fun x _ => Nat.sub_le ℓ _).trans ?_
    simp
  unfold fugacityTrace
  rw [sum_by_level (fun σ => (Surface.colorSymmetrizer X ℓ * NormedSpace.exp (slotExchange ℓ c)) σ σ)
      down (Fintype.card X * ℓ) hd z,
    sum_by_level (fun k => (NormedSpace.exp (spinExchange ℓ c)) k k) (deviations ℓ)
      (Fintype.card X * ℓ) hk z]
  apply Finset.sum_congr rfl
  intro m _
  congr 2
  have h := weighted_trace_spectral ℓ c
    (fun r => if r = (Fintype.card X * ℓ : ℝ) / 2 - m then 1 else 0)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, magnetization_eq,
    physicalMagnetization_eq, sub_right_inj, Nat.cast_inj] at h
  exact h

/-- **Zero-freeness (8.2).** For every finite set of sites, every spin `S = ℓ / 2` and all
nonnegative exchange weights, the partition polynomial has no zero in the open unit disc. -/
theorem spin_partition_ne_zero (ℓ : ℕ) (c : X → X → ℝ≥0) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑ k : X → SpinSlots.Level ℓ, ((NormedSpace.exp (spinExchange ℓ c)) k k : ℂ) * z ^ deviations ℓ k ≠ 0 := by
  rw [← fugacityTrace_eq_spin]
  have h := exchange_trace_ne_zero ℓ (exchangeList ℓ c) zero_le_one hz
  rwa [one_smul, exchangeList_generator] at h

end HeisenbergDyson.LeeYang
