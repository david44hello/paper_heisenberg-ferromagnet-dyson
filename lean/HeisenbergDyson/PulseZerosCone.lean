-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinZeros

@[expose] public section

/-!
# Vectors on colorings without zeros on a cone of product vectors

A vector `f` on `V → Bool` is paired with the product vectors `∏ p i (σ i)`, every factor in the cone
`|p₊ - i p₋| < |p₊ + i p₋|`. In the coordinates `p₊ ± i p₋` this cone is the open unit disc. The
exchange semigroup, the site symmetrizer and products of one-slot matrices that map the cone into
itself keep the property that no pairing vanishes.
-/

noncomputable section
open scoped Classical BigOperators Matrix Matrix.Norms.Operator NNReal
open Filter Topology
open OAI.Heisenberg OAI.Heisenberg.ExchangeMatrix
attribute [-instance] instDecidableEqFin instDecidableEqProd

namespace HeisenbergDyson.LeeYang

variable {V : Type} [Fintype V]

local notation "M" => SlotColor.matrix

/-! ### The cone and the pairing -/

/-- The product vector with the factors `p i`. -/
def pv (p : V → Bool → ℂ) : (V → Bool) → ℂ := fun σ => ∏ i, p i (σ i)

/-- The cone `|p₊ - i p₋| < |p₊ + i p₋|`. -/
def Cone (p : Bool → ℂ) : Prop :=
  ‖p true - Complex.I * p false‖ < ‖p true + Complex.I * p false‖

/-- No pairing with a product vector of the cone vanishes. -/
def ConeStable (f : (V → Bool) → ℂ) : Prop :=
  ∀ p : V → Bool → ℂ, (∀ i, Cone (p i)) → pv p ⬝ᵥ f ≠ 0

/-- The matrix `B` keeps the property `ConeStable`. -/
def Preserves (B : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∀ f, ConeStable f → ConeStable (B *ᵥ f)

/-- The vector with `p₊ + i p₋ = a` and `p₊ - i p₋ = b`. -/
def point (a b : ℂ) : Bool → ℂ := fun s => if s then (a + b) / 2 else Complex.I * (b - a) / 2

lemma point_plus (a b : ℂ) : point a b true + Complex.I * point a b false = a := by
  simp only [point, if_true, Bool.false_eq_true, if_false]
  linear_combination ((b - a) / 2) * Complex.I_mul_I

lemma point_minus (a b : ℂ) : point a b true - Complex.I * point a b false = b := by
  simp only [point, if_true, Bool.false_eq_true, if_false]
  linear_combination (-(b - a) / 2) * Complex.I_mul_I

lemma cone_point {a b : ℂ} : Cone (point a b) ↔ ‖b‖ < ‖a‖ := by
  rw [Cone, point_plus, point_minus]

lemma point_coordinates (p : Bool → ℂ) :
    point (p true + Complex.I * p false) (p true - Complex.I * p false) = p := by
  funext s
  cases s
  · simp only [point, Bool.false_eq_true, if_false]
    linear_combination (-p false) * Complex.I_mul_I
  · simp only [point, if_true]
    ring

lemma Cone.plus_ne_zero {p : Bool → ℂ} (h : Cone p) : p true + Complex.I * p false ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt h)

lemma point_smul (c a b : ℂ) : point (c * a) (c * b) = fun s => c * point a b s := by
  funext s
  cases s <;> simp only [point, if_true, Bool.false_eq_true, if_false] <;> ring

lemma Preserves.mul {B C : Matrix (V → Bool) (V → Bool) ℂ} (hB : Preserves B) (hC : Preserves C) :
    Preserves (B * C) := by
  intro f hf
  rw [← Matrix.mulVec_mulVec]
  exact hB _ (hC _ hf)

lemma preserves_one : Preserves (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  intro f hf; rwa [Matrix.one_mulVec]

lemma Preserves.pow {B : Matrix (V → Bool) (V → Bool) ℂ} (hB : Preserves B) (n : ℕ) :
    Preserves (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact preserves_one
  | succ n ih => rw [pow_succ]; exact ih.mul hB

/-! ### Real matrices as complex ones -/

lemma ofReal_mul_map {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

lemma ofReal_one_map {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma ofReal_pow_map {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = A.map Complex.ofReal ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ofReal_one_map]
  | succ k ih => rw [pow_succ, pow_succ, ofReal_mul_map, ih]

/-! ### Exchanges -/

lemma pv_permute (π : Equiv.Perm V) (p : V → Bool → ℂ) (f : (V → Bool) → ℂ) :
    pv p ⬝ᵥ ((M π).map Complex.ofReal *ᵥ f) = pv (p ∘ π) ⬝ᵥ f := by
  have h1 (τ : V → Bool) : ((M π).map Complex.ofReal *ᵥ f) (SlotColor.permute π τ) = f τ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single τ]
    · simp [SlotColor.matrix]
    · intro b _ hb
      simp [SlotColor.matrix, hb]
    · simp
  have h2 (τ : V → Bool) : pv p (SlotColor.permute π τ) = pv (p ∘ π) τ := by
    unfold pv
    rw [← Equiv.prod_comp π]
    simp
  unfold dotProduct
  rw [← Equiv.sum_comp (SlotColor.permute π)]
  simp only [h1, h2]

lemma pv_update_two (p : V → Bool → ℂ) {i j : V} (hij : i ≠ j) (P Q : Bool → ℂ) (σ : V → Bool) :
    pv (Function.update (Function.update p i P) j Q) σ =
      P (σ i) * Q (σ j) * ∏ k ∈ (Finset.univ.erase j).erase i, p k (σ k) := by
  unfold pv
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase (Finset.univ.erase j) _
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  rw [Function.update_self, Function.update_of_ne hij, Function.update_self]
  have : ∏ k ∈ (Finset.univ.erase j).erase i,
      Function.update (Function.update p i P) j Q k (σ k) =
      ∏ k ∈ (Finset.univ.erase j).erase i, p k (σ k) := by
    apply Finset.prod_congr rfl
    intro k hk
    have h1 := Finset.ne_of_mem_erase hk
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  rw [this]
  ring

lemma pairing_smul_two (p : V → Bool → ℂ) (f : (V → Bool) → ℂ) {i j : V} (hij : i ≠ j) (a b : ℂ)
    (P Q : Bool → ℂ) :
    pv (Function.update (Function.update p i fun s => a * P s) j fun s => b * Q s) ⬝ᵥ f =
      a * b * (pv (Function.update (Function.update p i P) j Q) ⬝ᵥ f) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [pv_update_two p hij, pv_update_two p hij]
  ring

lemma affine2_pairing (p : V → Bool → ℂ) (f : (V → Bool) → ℂ) {i j : V} (hij : i ≠ j) :
    Affine2 (fun x y =>
      pv (Function.update (Function.update p i (point 1 x)) j (point 1 y)) ⬝ᵥ f) := by
  unfold dotProduct
  apply Affine2.sum
  intro σ
  have hp (x : ℂ) (s : Bool) : point 1 x s = point 1 0 s + point 0 1 s * x := by
    cases s <;> simp only [point, if_true, Bool.false_eq_true, if_false] <;> ring
  set K := (∏ k ∈ (Finset.univ.erase j).erase i, p k (σ k)) * f σ with hK
  refine ⟨point 1 0 (σ i) * point 1 0 (σ j) * K, point 0 1 (σ i) * point 1 0 (σ j) * K,
    point 1 0 (σ i) * point 0 1 (σ j) * K, point 0 1 (σ i) * point 0 1 (σ j) * K, fun x y => ?_⟩
  beta_reduce
  rw [pv_update_two p hij, hp x, hp y, hK]
  ring

lemma update_self_two (p : V → Bool → ℂ) (i j : V) :
    Function.update (Function.update p i (p i)) j (p j) = p := by simp

lemma update_swap_two (p : V → Bool → ℂ) {i j : V} (hij : i ≠ j) :
    Function.update (Function.update p i (p j)) j (p i) = p ∘ Equiv.swap i j := by
  funext k
  by_cases hi : k = i
  · subst hi; simp [hij]
  by_cases hj : k = j
  · subst hj; simp
  simp [Function.update_of_ne hi, Function.update_of_ne hj, Equiv.swap_apply_of_ne_of_ne hi hj]

lemma lazy_pairing (p : V → Bool → ℂ) (f : (V → Bool) → ℂ) (i j : V) (r : ℝ) :
    pv p ⬝ᵥ (((1 - r) • 1 + r • M (Equiv.swap i j)).map Complex.ofReal *ᵥ f) =
      (1 - (r : ℂ)) * (pv p ⬝ᵥ f) + r * (pv (p ∘ Equiv.swap i j) ⬝ᵥ f) := by
  have h : ((1 - r) • 1 + r • M (Equiv.swap i j)).map Complex.ofReal =
      (1 - (r : ℂ)) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        (r : ℂ) • (M (Equiv.swap i j)).map Complex.ofReal := by
    ext σ τ
    by_cases hs : σ = τ <;> simp [Matrix.one_apply, hs]
  rw [h, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, pv_permute, smul_eq_mul, smul_eq_mul]

lemma cone_update_two {p : V → Bool → ℂ} (hp : ∀ i, Cone (p i)) (i j : V) {P Q : Bool → ℂ}
    (hP : Cone P) (hQ : Cone Q) (k : V) : Cone (Function.update (Function.update p i P) j Q k) := by
  by_cases hj : k = j
  · subst hj; simpa using hQ
  rw [Function.update_of_ne hj]
  by_cases hi : k = i
  · subst hi; simpa using hP
  rw [Function.update_of_ne hi]
  exact hp k

/-- A lazy transposition keeps the property. -/
theorem preserves_lazy (i j : V) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Preserves (((1 - r) • 1 + r • M (Equiv.swap i j)).map Complex.ofReal) := by
  intro f hf p hp
  rw [lazy_pairing]
  by_cases hij : i = j
  · subst hij
    have : p ∘ (Equiv.swap i i) = p := by ext; simp
    rw [this, ← add_mul, sub_add_cancel, one_mul]
    exact hf p hp
  obtain ⟨a, b, c, d, h⟩ := affine2_pairing p f hij
  have hne : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b * x + c * y + d * (x * y) ≠ 0 := by
    intro x y hx hy
    rw [← h]
    exact hf _ (cone_update_two hp i j (cone_point.mpr (by simpa using hx))
      (cone_point.mpr (by simpa using hy)))
  have hx (k : V) : ∃ α x : ℂ, α ≠ 0 ∧ ‖x‖ < 1 ∧ p k = fun s => α * point 1 x s := by
    have hα := (hp k).plus_ne_zero
    refine ⟨_, (p k true - Complex.I * p k false) / (p k true + Complex.I * p k false), hα, ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr hα)]
      exact hp k
    · rw [← point_smul, mul_one, mul_div_cancel₀ _ hα, point_coordinates]
  obtain ⟨α, x, hα, hx1, hpi⟩ := hx i
  obtain ⟨β, y, hβ, hy1, hpj⟩ := hx j
  have e1 : pv p ⬝ᵥ f = α * β * (a + b * x + c * y + d * (x * y)) := by
    conv_lhs => rw [← update_self_two p i j, hpi, hpj]
    rw [pairing_smul_two p f hij, ← h]
  have e2 : pv (p ∘ Equiv.swap i j) ⬝ᵥ f = β * α * (a + b * y + c * x + d * (y * x)) := by
    rw [← update_swap_two p hij, hpi, hpj, pairing_smul_two p f hij, ← h]
  have hmain := disc_symmetrization hne h0 h1 hx1 hy1
  rw [e1, e2]
  intro hz
  apply mul_ne_zero (mul_ne_zero hα hβ) hmain
  linear_combination hz

/-! ### The site symmetrizer -/

theorem preserves_slotAverage : ∀ {n : ℕ} (f : Fin n ↪ V),
    Preserves ((slotAverage f).map Complex.ofReal)
  | 0, f => by rw [slotAverage_zero, ofReal_one_map]; exact preserves_one
  | 1, f => by rw [slotAverage_one, ofReal_one_map]; exact preserves_one
  | n + 2, f => by
    rw [slotAverage_recursion, ofReal_mul_map, ofReal_mul_map]
    have ih := preserves_slotAverage (tailSlots f)
    refine (ih.mul (preserves_lazy _ _ (by positivity) ?_)).mul ih
    rw [div_le_one (by positivity)]
    linarith

theorem preserves_partSymmetrizer {X : Type} [Fintype X] (ℓ : ℕ) (s : Finset X) :
    Preserves ((partSymmetrizer ℓ s).map Complex.ofReal) := by
  induction s using Finset.induction_on with
  | empty => rw [partSymmetrizer_empty, ofReal_one_map]; exact preserves_one
  | insert x s hx ih =>
    rw [partSymmetrizer_insert ℓ s x hx, ofReal_mul_map]
    exact Preserves.mul (preserves_slotAverage (siteSlots ℓ x)) ih

theorem preserves_colorSymmetrizer {X : Type} [Fintype X] (ℓ : ℕ) :
    Preserves ((Surface.colorSymmetrizer X ℓ).map Complex.ofReal) := by
  have h : Surface.colorSymmetrizer X ℓ = partSymmetrizer ℓ Finset.univ := by
    unfold Surface.colorSymmetrizer partSymmetrizer
    simp only [Finset.mem_univ, if_true]
    congr!
  rw [h]
  exact preserves_partSymmetrizer ℓ _

/-! ### The exchange semigroup -/

lemma preserves_linearMesh (L : List (Exchange V)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → Preserves ((linearMesh (clocks L) t).map Complex.ofReal) := by
  induction L with
  | nil =>
    refine Eventually.of_forall fun _ _ => ?_
    have : linearMesh (clocks ([] : List (Exchange V))) = fun _ => 1 := rfl
    rw [this, ofReal_one_map]
    exact preserves_one
  | cons e L ih =>
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), (e.1 : ℝ) * t ≤ 1 := by
      have hc : ContinuousAt (fun t : ℝ => (e.1 : ℝ) * t) 0 := continuousAt_const.mul continuousAt_id
      exact hc.eventually (eventually_le_nhds (by simp))
    filter_upwards [ih, hh] with t ht hrate h0
    have hstep := preserves_lazy e.2.1 e.2.2 (mul_nonneg e.1.property h0) hrate
    have h := hstep.mul (ht h0)
    rw [← ofReal_mul_map] at h
    exact h

/-- Pairings with product vectors whose factors are multiples of one vector are not changed. -/
def FixesEqual (B : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∀ (a : V → ℂ) (e : Bool → ℂ) (f : (V → Bool) → ℂ),
    pv (fun i s => a i * e s) ⬝ᵥ (B *ᵥ f) = pv (fun i s => a i * e s) ⬝ᵥ f

lemma fixesEqual_one : FixesEqual (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  intro a e f; rw [Matrix.one_mulVec]

lemma FixesEqual.mul {B C : Matrix (V → Bool) (V → Bool) ℂ} (hB : FixesEqual B)
    (hC : FixesEqual C) : FixesEqual (B * C) := by
  intro a e f
  rw [← Matrix.mulVec_mulVec, hB, hC]

lemma FixesEqual.pow {B : Matrix (V → Bool) (V → Bool) ℂ} (hB : FixesEqual B) (n : ℕ) :
    FixesEqual (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fixesEqual_one
  | succ n ih => rw [pow_succ]; exact ih.mul hB

lemma fixesEqual_lazy (i j : V) (r : ℝ) :
    FixesEqual (((1 - r) • 1 + r • M (Equiv.swap i j)).map Complex.ofReal) := by
  intro a e f
  have h : pv ((fun i s => a i * e s) ∘ Equiv.swap i j) = pv (fun i s => a i * e s) := by
    funext σ
    simp only [pv, Function.comp, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp (Equiv.swap i j) a]
  rw [lazy_pairing, h]
  ring

lemma fixesEqual_linearMesh (L : List (Exchange V)) (t : ℝ) :
    FixesEqual ((linearMesh (clocks L) t).map Complex.ofReal) := by
  induction L with
  | nil =>
    have : linearMesh (clocks ([] : List (Exchange V))) t = 1 := rfl
    rw [this, ofReal_one_map]
    exact fixesEqual_one
  | cons e L ih =>
    have h := (fixesEqual_lazy e.2.1 e.2.2 ((e.1 : ℝ) * t)).mul ih
    rw [← ofReal_mul_map] at h
    exact h

/-- **Limits.** A limit of vectors without zeros on the cone has no zeros on the cone, if no pairing
with a product of multiples of the vector `(1, -i)` vanishes. -/
theorem coneStable_limit {g : ℕ → (V → Bool) → ℂ} {f : (V → Bool) → ℂ}
    (hlim : ∀ σ, Tendsto (fun n => g n σ) atTop (𝓝 (f σ))) (hg : ∀ᶠ n in atTop, ConeStable (g n))
    (h0 : ∀ a : V → ℂ, (∀ i, a i ≠ 0) → pv (fun i s => a i * point 1 0 s) ⬝ᵥ f ≠ 0) :
    ConeStable f := by
  intro p hp
  set a : V → ℂ := fun i => p i true + Complex.I * p i false with ha
  set b : V → ℂ := fun i => p i true - Complex.I * p i false with hb
  let path : ℂ → V → Bool → ℂ := fun s i => point (a i) (s * b i)
  let q : Polynomial ℂ := ∑ σ : V → Bool, (∏ i, (Polynomial.C (a i * point 1 0 (σ i)) +
    Polynomial.C (b i * point 0 1 (σ i)) * Polynomial.X)) * Polynomial.C (f σ)
  have hfac (s : ℂ) (i : V) (t : Bool) :
      a i * point 1 0 t + b i * point 0 1 t * s = path s i t := by
    cases t <;> simp only [path, point, if_true, Bool.false_eq_true, if_false] <;> ring
  have hq (s : ℂ) : q.eval s = pv (path s) ⬝ᵥ f := by
    simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hfac, dotProduct, pv]
  have hpath0 : path 0 = fun i s => a i * point 1 0 s := by
    funext i s
    rw [← hfac]
    ring
  have hpath1 : path 1 = p := by
    funext i
    simp only [path, one_mul, ha, hb]
    exact point_coordinates (p i)
  have hqne : q ≠ 0 := by
    intro hh
    have h1 := hq 0
    rw [hh, Polynomial.eval_zero, hpath0] at h1
    exact h0 a (fun i => (hp i).plus_ne_zero) h1.symm
  let U : Set ℂ := {s | ∀ i, ‖s * b i‖ < ‖a i‖}
  have hU : IsOpen U := by
    have : U = ⋂ i, {s : ℂ | ‖s * b i‖ < ‖a i‖} := by ext s; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt (by fun_prop) continuous_const
  have h1U : (1 : ℂ) ∈ U := fun i => by rw [one_mul]; exact hp i
  have hpathd (σ : V → Bool) : Differentiable ℂ fun s => pv (path s) σ := by
    have : (fun s => pv (path s) σ) =
        fun s => ∏ i, (a i * point 1 0 (σ i) + b i * point 0 1 (σ i) * s) := by
      funext s; simp only [pv, hfac]
    rw [this]
    fun_prop
  have hmain := Pin.polynomial_nonvanishing_limit (φ := atTop)
    (F := fun (n : ℕ) s => pv (path s) ⬝ᵥ g n) hqne hU ?_ ?_ ?_ 1 h1U
  · rwa [hq, hpath1] at hmain
  · refine Eventually.of_forall fun n => ?_
    have : Differentiable ℂ fun s => pv (path s) ⬝ᵥ g n := by
      unfold dotProduct
      exact Differentiable.fun_sum fun σ _ => (hpathd σ).mul_const _
    exact this.differentiableOn
  · filter_upwards [hg] with n hn s hs
    exact hn _ fun i => cone_point.mpr (hs i)
  · have : (fun s => q.eval s) = fun s => ∑ σ : V → Bool, pv (path s) σ * f σ := by
      funext s; rw [hq]; rfl
    rw [this]
    unfold dotProduct
    apply Pin.locallyUniform_finset_sum
    intro σ _
    apply TendstoLocallyUniformlyOn.mul₀
    · exact Pin.locallyUniform_const atTop _ _
    · exact (hlim σ).tendstoUniformlyOn_const _ |>.tendstoLocallyUniformlyOn
    · exact (hpathd σ).continuous.continuousOn
    · exact continuousOn_const

lemma cone_multiple {a : ℂ} (ha : a ≠ 0) : Cone (fun s => a * point 1 0 s) := by
  rw [← point_smul, mul_one, mul_zero]
  exact cone_point.mpr (by simpa using ha)

/-- The exchange semigroup keeps the property. -/
theorem preserves_exchange (L : List (Exchange V)) {t : ℝ} (ht : 0 ≤ t) :
    Preserves ((NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))).map
      Complex.ofReal) := by
  intro f hf
  have hlim := linear_mesh_converges (clocks L) t ht
  have hent (σ : V → Bool) : Tendsto (fun n : ℕ =>
      (((linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1)).map Complex.ofReal *ᵥ f) σ) atTop
      (𝓝 (((NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))).map
        Complex.ofReal *ᵥ f) σ)) := by
    unfold Matrix.mulVec dotProduct
    refine tendsto_finset_sum _ fun τ _ => Tendsto.mul_const _ ?_
    exact (Complex.continuous_ofReal.tendsto _).comp
      (((Heat.entry σ τ).continuous.tendsto _).comp hlim)
  have hfix (n : ℕ) : FixesEqual
      (((linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1)).map Complex.ofReal) := by
    rw [ofReal_pow_map]
    exact (fixesEqual_linearMesh L _).pow _
  refine coneStable_limit hent ?_ ?_
  · have h0 : Tendsto (fun n : ℕ => t / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    filter_upwards [h0.eventually (preserves_linearMesh L)] with n hn
    rw [ofReal_pow_map]
    exact ((hn (by positivity)).pow (n + 1)) f hf
  · intro a ha
    have h1 : Tendsto (fun n : ℕ => pv (fun i s => a i * point 1 0 s) ⬝ᵥ
        (((linearMesh (clocks L) (t / (n + 1 : ℝ))) ^ (n + 1)).map Complex.ofReal *ᵥ f)) atTop
        (𝓝 (pv (fun i s => a i * point 1 0 s) ⬝ᵥ
          ((NormedSpace.exp (t • ExchangeMatrix.clockGenerator (clocks L))).map
            Complex.ofReal *ᵥ f))) := by
      unfold dotProduct
      exact tendsto_finset_sum _ fun σ _ => (hent σ).const_mul _
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ((hfix n) a _ f).symm)
    rw [h2]
    exact hf _ fun i => cone_multiple (ha i)

end HeisenbergDyson.LeeYang
