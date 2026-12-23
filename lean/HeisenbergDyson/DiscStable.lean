-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OAI.MathematicalPhysics.Heisenberg.SlotColorTrace
public import OAI.MathematicalPhysics.Heisenberg.StableSections
public import OAI.MathematicalPhysics.Heisenberg.PolynomialLimits

@[expose] public section

/-!
# Matrices on colorings whose symbol has no zero in the open unit polydisc

The symbol of a real matrix `A` on `V → Bool` is a polynomial of degree at most one in each of the
variables `u i`, `w i`. A lazy transposition keeps the property that the symbol has no zero in the
open polydisc, and the trace of `A` against `z ^ (number of down spins)` then has no zero for
`‖z‖ < 1`.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg

namespace HeisenbergDyson.LeeYang

/-! ### Functions of degree at most one in each of two variables -/

def Affine2 (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ a b c d : ℂ, ∀ x y, f x y = a + b * x + c * y + d * (x * y)

lemma Affine2.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ → ℂ) (hf : ∀ i, Affine2 (f i)) :
    Affine2 (fun x y => ∑ i ∈ s, f i x y) := by
  choose a b c d h using hf
  refine ⟨∑ i ∈ s, a i, ∑ i ∈ s, b i, ∑ i ∈ s, c i, ∑ i ∈ s, d i, fun x y => ?_⟩
  simp only [h, Finset.sum_add_distrib, Finset.sum_mul]

lemma Affine2.const_mul {f : ℂ → ℂ → ℂ} (hf : Affine2 f) (r : ℂ) :
    Affine2 (fun x y => r * f x y) := by
  obtain ⟨a, b, c, d, h⟩ := hf
  exact ⟨r * a, r * b, r * c, r * d, fun x y => by simp only [h]; ring⟩

lemma affine2_factors (p q : Bool) (r : ℂ) :
    Affine2 (fun x y => (if p then 1 else x) * (if q then 1 else y) * r) := by
  cases p <;> cases q
  · exact ⟨0, 0, 0, r, fun x y => by simp; ring⟩
  · exact ⟨0, r, 0, 0, fun x y => by simp; ring⟩
  · exact ⟨0, 0, r, 0, fun x y => by simp; ring⟩
  · exact ⟨r, 0, 0, 0, fun x y => by simp⟩

/-- Asano contraction. -/
lemma asano {a b c d z : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b * x + c * y + d * (x * y) ≠ 0) (hz : ‖z‖ < 1) :
    a + d * z ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  have hd : d ≠ 0 := by
    rintro rfl
    exact ha (by simpa using h0)
  obtain ⟨δ, hδ⟩ := IsSquare.exists_sq _ (IsAlgClosed.isSquare ((b + c) ^ 2 - 4 * a * d))
  set x₁ := (-(b + c) + δ) / (2 * d) with h1
  set x₂ := (-(b + c) - δ) / (2 * d) with h2
  have hprod : x₁ * x₂ = -z := by
    have hz' : z = -a / d := by
      field_simp
      linear_combination h0
    rw [h1, h2, hz']
    field_simp
    linear_combination hδ
  have hroot : ∀ x, x = x₁ ∨ x = x₂ → a + b * x + c * x + d * (x * x) = 0 := by
    rintro x (rfl | rfl)
    · rw [h1]
      field_simp
      linear_combination -hδ
    · rw [h2]
      field_simp
      linear_combination -hδ
  have hn : ‖x₁‖ * ‖x₂‖ < 1 := by rw [← norm_mul, hprod, norm_neg]; exact hz
  rcases lt_or_ge ‖x₁‖ 1 with hx | hx
  · exact h x₁ x₁ hx hx (hroot _ (Or.inl rfl))
  · have : ‖x₂‖ < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    exact h x₂ x₂ this this (hroot _ (Or.inr rfl))

/-! ### The lazy exchange of two variables, on the disc -/

lemma cayley_norm {v : ℂ} (hv : 0 < v.im) : ‖(Complex.I - v) / (Complex.I + v)‖ < 1 := by
  have hne : Complex.I + v ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

lemma cayley_im {s : ℂ} (hs : ‖s‖ < 1) : 0 < (Complex.I * (1 - s) / (1 + s)).im := by
  have hne : 1 + s ≠ 0 := by
    intro h
    have : s = -1 := by linear_combination h
    rw [this] at hs
    simp at hs
  have hsq : s.re * s.re + s.im * s.im < 1 := by
    have := (sq_lt_one_iff₀ (norm_nonneg s)).mpr hs
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
  have hpos : 0 < Complex.normSq (1 + s) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im]
  rw [← sub_div]
  apply div_pos _ hpos
  nlinarith

lemma disc_symmetrization {a b c d : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b * x + c * y + d * (x * y) ≠ 0)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    a + ((1 - (p : ℂ)) * b + p * c) * x + ((1 - (p : ℂ)) * c + p * b) * y + d * (x * y) ≠ 0 := by
  have hI (v : ℂ) (hv : 0 < v.im) : Complex.I + v ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hsec : Pin.StableSection (-(a + b + c + d)) (Complex.I * (a - b + c - d))
      (Complex.I * (a + b - c - d)) (a - b - c + d) := by
    intro v w hv hw hzero
    apply h _ _ (cayley_norm hv) (cayley_norm hw)
    have hv' := hI v hv
    have hw' := hI w hw
    have hII := Complex.I_mul_I
    field_simp
    unfold Pin.biaffine at hzero
    linear_combination hzero + (a + b + c + d) * hII
  have hsym := Pin.partial_symmetrization hsec h0 h1 _ _ (cayley_im hx) (cayley_im hy)
  have hx' : 1 + x ≠ 0 := by
    intro hh
    have : x = -1 := by linear_combination hh
    rw [this] at hx
    simp at hx
  have hy' : 1 + y ≠ 0 := by
    intro hh
    have : y = -1 := by linear_combination hh
    rw [this] at hy
    simp at hy
  intro hzero
  apply hsym
  unfold Pin.biaffine
  have hII := Complex.I_sq
  field_simp
  simp only [hII]
  linear_combination (-4 : ℂ) * hzero

/-! ### The symbol -/

variable {V : Type*} [Fintype V]

def mono (u : V → ℂ) (σ : V → Bool) : ℂ := ∏ i, if σ i then 1 else u i

def symbol (A : Matrix (V → Bool) (V → Bool) ℝ) (u w : V → ℂ) : ℂ :=
  ∑ σ, ∑ τ, (A σ τ : ℂ) * (mono u σ * mono w τ)

/-- The symbol has no zero in the open unit polydisc. -/
def DiscStable (A : Matrix (V → Bool) (V → Bool) ℝ) : Prop :=
  ∀ u w : V → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖w i‖ < 1) → symbol A u w ≠ 0

lemma mono_update (u : V → ℂ) (i : V) (x : ℂ) (σ : V → Bool) :
    mono (Function.update u i x) σ =
      (if σ i then 1 else x) * ∏ j ∈ Finset.univ.erase i, if σ j then 1 else u j := by
  unfold mono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma mono_update_two (u : V → ℂ) {i j : V} (hij : i ≠ j) (x y : ℂ) (σ : V → Bool) :
    mono (Function.update (Function.update u i x) j y) σ =
      (if σ i then 1 else x) * (if σ j then 1 else y) *
        ∏ k ∈ (Finset.univ.erase j).erase i, if σ k then 1 else u k := by
  rw [mono_update, ← Finset.mul_prod_erase (Finset.univ.erase j) _
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  rw [Function.update_self]
  have : ∏ k ∈ (Finset.univ.erase j).erase i, (if σ k then 1 else Function.update u i x k) =
      ∏ k ∈ (Finset.univ.erase j).erase i, if σ k then 1 else u k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this]
  ring

lemma affine2_symbol_mixed (A : Matrix (V → Bool) (V → Bool) ℝ) (u w : V → ℂ) (i : V) :
    Affine2 (fun x y => symbol A (Function.update u i x) (Function.update w i y)) := by
  unfold symbol
  apply Affine2.sum
  intro σ
  apply Affine2.sum
  intro τ
  apply Affine2.const_mul
  convert affine2_factors (σ i) (τ i) ((∏ j ∈ Finset.univ.erase i, if σ j then 1 else u j) *
    ∏ j ∈ Finset.univ.erase i, if τ j then 1 else w j) using 3 with x y
  rw [mono_update, mono_update]
  ring

lemma affine2_symbol_left (A : Matrix (V → Bool) (V → Bool) ℝ) (u w : V → ℂ) {i j : V}
    (hij : i ≠ j) :
    Affine2 (fun x y => symbol A (Function.update (Function.update u i x) j y) w) := by
  unfold symbol
  apply Affine2.sum
  intro σ
  apply Affine2.sum
  intro τ
  apply Affine2.const_mul
  convert affine2_factors (σ i) (σ j)
    ((∏ k ∈ (Finset.univ.erase j).erase i, if σ k then 1 else u k) * mono w τ) using 3 with x y
  rw [mono_update_two u hij]
  ring

lemma mono_permute (π : Equiv.Perm V) (u : V → ℂ) (σ : V → Bool) :
    mono u (SlotColor.permute π σ) = mono (u ∘ π) σ := by
  unfold mono
  rw [← Equiv.prod_comp π]
  simp

lemma symbol_permute (π : Equiv.Perm V) (A : Matrix (V → Bool) (V → Bool) ℝ) (u w : V → ℂ) :
    symbol (SlotColor.matrix π * A) u w = symbol A (u ∘ π) w := by
  have hentry (σ τ : V → Bool) :
      (SlotColor.matrix π * A) (SlotColor.permute π σ) τ = A σ τ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single σ]
    · simp [SlotColor.matrix]
    · intro b _ hb
      simp [SlotColor.matrix, hb]
    · simp
  unfold symbol
  rw [← Equiv.sum_comp (SlotColor.permute π)]
  simp only [hentry, mono_permute]

lemma symbol_add (A B : Matrix (V → Bool) (V → Bool) ℝ) (u w : V → ℂ) :
    symbol (A + B) u w = symbol A u w + symbol B u w := by
  simp only [symbol, Matrix.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

lemma symbol_smul (r : ℝ) (A : Matrix (V → Bool) (V → Bool) ℝ) (u w : V → ℂ) :
    symbol (r • A) u w = r * symbol A u w := by
  simp only [symbol, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

lemma discStable_one : DiscStable (1 : Matrix (V → Bool) (V → Bool) ℝ) := by
  intro u w hu hw
  have h1 : symbol (1 : Matrix (V → Bool) (V → Bool) ℝ) u w = ∏ i, (1 + u i * w i) := by
    unfold symbol
    simp only [Matrix.one_apply]
    have : ∀ σ : V → Bool, ∑ τ, (((if σ = τ then (1 : ℝ) else 0) : ℝ) : ℂ) * (mono u σ * mono w τ)
        = ∏ i, (if σ i then 1 else u i * w i) := by
      intro σ
      rw [Finset.sum_eq_single σ]
      · simp only [if_true, Complex.ofReal_one, one_mul, mono, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        split_ifs <;> simp
      · intro τ _ hτ
        simp [Ne.symm hτ]
      · simp
    simp only [this]
    have h2 := Fintype.prod_sum (fun (i : V) (b : Bool) => if b then (1 : ℂ) else u i * w i)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h2
    rw [h2]
  rw [h1]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ h0
  have : ‖u i * w i‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hu i) (hw i).le
  rw [show u i * w i = -1 by linear_combination h0] at this
  simp at this

/-- A lazy transposition keeps the symbol free of zeros. -/
theorem DiscStable.lazy {A : Matrix (V → Bool) (V → Bool) ℝ} (hA : DiscStable A) (i j : V)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    DiscStable (((1 - p) • 1 + p • SlotColor.matrix (Equiv.swap i j)) * A) := by
  intro u w hu hw
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, symbol_add, symbol_smul,
    symbol_smul, symbol_permute]
  by_cases hij : i = j
  · subst hij
    have : u ∘ (Equiv.swap i i) = u := by ext; simp
    rw [this, ← add_mul]
    push_cast
    simpa using hA u w hu hw
  obtain ⟨a, b, c, d, h⟩ := affine2_symbol_left A u w hij
  have hself : Function.update (Function.update u i (u i)) j (u j) = u := by simp
  have hswap : Function.update (Function.update u i (u j)) j (u i) = u ∘ Equiv.swap i j := by
    funext k
    by_cases hi : k = i
    · subst hi; simp [hij]
    by_cases hj : k = j
    · subst hj; simp
    simp [Function.update_of_ne hi, Function.update_of_ne hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hne : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b * x + c * y + d * (x * y) ≠ 0 := by
    intro x y hx hy
    rw [← h]
    apply hA _ _ _ hw
    intro k
    by_cases hj : k = j
    · subst hj; simpa using hy
    by_cases hi : k = i
    · subst hi; simpa [Function.update_of_ne hij] using hx
    simpa [Function.update_of_ne hj, Function.update_of_ne hi] using hu k
  have hmain := disc_symmetrization hne h0 h1 (hu i) (hu j)
  have e1 := h (u i) (u j)
  have e2 := h (u j) (u i)
  simp only [hself, hswap] at e1 e2
  rw [e1, e2]
  push_cast
  intro hz
  apply hmain
  linear_combination hz

/-! ### From the symbol to the trace -/

/-- The number of down spins. -/
def down (σ : V → Bool) : ℕ := (Finset.univ.filter fun i => σ i = false).card

/-- The trace of `A` against `z ^ (number of down spins)`. -/
def fugacityTrace (A : Matrix (V → Bool) (V → Bool) ℝ) (z : ℂ) : ℂ :=
  ∑ σ, (A σ σ : ℂ) * z ^ down σ

def sg (b : Bool) : ℂ := if b then 1 else -1

lemma sum_signs (s : ℂ) (σ τ : V → Bool) :
    ∑ ε : V → Bool, mono (fun i => sg (ε i) * s) σ * mono (fun i => sg (ε i) * s) τ =
      if σ = τ then 2 ^ Fintype.card V * (s ^ 2) ^ down σ else 0 := by
  have h1 : ∀ ε : V → Bool, mono (fun i => sg (ε i) * s) σ * mono (fun i => sg (ε i) * s) τ =
      ∏ i, ((if σ i then 1 else sg (ε i) * s) * (if τ i then 1 else sg (ε i) * s)) := by
    intro ε
    rw [mono, mono, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (i : V) (b : Bool) =>
    (if σ i then 1 else sg b * s) * (if τ i then 1 else sg b * s))]
  split_ifs with h
  · subst h
    have : ∀ i, ∑ b : Bool, (if σ i then 1 else sg b * s) * (if σ i then 1 else sg b * s) =
        2 * (if σ i = false then s ^ 2 else 1) := by
      intro i
      cases σ i <;> simp [sg] <;> ring
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_ite]
    simp [down]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hσ : σ i <;> cases hτ : τ i <;> simp_all [sg]

lemma sum_signs_symbol (A : Matrix (V → Bool) (V → Bool) ℝ) (s : ℂ) :
    ∑ ε : V → Bool, symbol A (fun i => sg (ε i) * s) (fun i => sg (ε i) * s) =
      2 ^ Fintype.card V * fugacityTrace A (s ^ 2) := by
  unfold symbol fugacityTrace
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_signs]
  rw [Finset.sum_eq_single σ]
  · simp; ring
  · intro τ _ hτ
    simp [Ne.symm hτ]
  · simp

def mix (U : Finset V) (ε : V → Bool) (s : ℂ) (u : V → ℂ) : V → ℂ :=
  fun i => if i ∈ U then sg (ε i) * s else u i

lemma sum_flip (i : V) (h : Bool → (V → Bool) → ℂ)
    (hh : ∀ b ε c, h b (Function.update ε i c) = h b ε) :
    ∑ ε : V → Bool, h (ε i) ε = (1 / 2) * (∑ ε, h true ε + ∑ ε, h false ε) := by
  let flip : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun ε => Function.update ε i (!ε i)
      invFun := fun ε => Function.update ε i (!ε i)
      left_inv := fun ε => by simp
      right_inv := fun ε => by simp }
  have h1 : ∑ ε : V → Bool, h (ε i) ε = ∑ ε : V → Bool, h (!ε i) ε := by
    rw [← flip.sum_comp]
    apply Finset.sum_congr rfl
    intro ε _
    simp [flip, hh]
  have h2 : ∑ ε : V → Bool, h (ε i) ε + ∑ ε : V → Bool, h (!ε i) ε =
      ∑ ε, h true ε + ∑ ε, h false ε := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ε _
    cases ε i <;> simp [add_comm]
  rw [← h1] at h2
  linear_combination (1 / 2 : ℂ) * h2

lemma mix_insert (U : Finset V) (i : V) (ε : V → Bool) (s : ℂ) (u : V → ℂ) :
    mix (insert i U) ε s u = Function.update (mix U ε s u) i (sg (ε i) * s) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [mix]
  · simp [mix, hk]

lemma update_mix (U : Finset V) (i : V) (hi : i ∉ U) (ε : V → Bool) (s x : ℂ) (u : V → ℂ) :
    Function.update (mix U ε s u) i x = mix U ε s (Function.update u i x) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [mix, hi]
  · simp [mix, hk]

lemma mix_update (U : Finset V) (i : V) (hi : i ∉ U) (ε : V → Bool) (c : Bool) (s : ℂ)
    (u : V → ℂ) : mix U (Function.update ε i c) s u = mix U ε s u := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [mix, hi]
  · simp [mix, hk]

lemma mixed_ne_zero {A : Matrix (V → Bool) (V → Bool) ℝ} (hA : DiscStable A) {s : ℂ}
    (hs : ‖s‖ < 1) (U : Finset V) :
    ∀ u w : V → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖w i‖ < 1) →
      ∑ ε : V → Bool, symbol A (mix U ε s u) (mix U ε s w) ≠ 0 := by
  induction U using Finset.induction_on with
  | empty =>
    intro u w hu hw
    have : ∀ ε : V → Bool, ∀ v : V → ℂ, mix ∅ ε s v = v := by
      intro ε v; funext k; simp [mix]
    simp only [this, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by simp) (hA u w hu hw)
  | insert i U hi ih =>
    intro u w hu hw
    have hupd (v : V → ℂ) (hv : ∀ i, ‖v i‖ < 1) (x : ℂ) (hx : ‖x‖ < 1) :
        ∀ k, ‖Function.update v i x k‖ < 1 := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa using hx
      · simpa [Function.update_of_ne hk] using hv k
    obtain ⟨a, b, c, d, h⟩ : Affine2 (fun x y => ∑ ε : V → Bool,
        symbol A (mix U ε s (Function.update u i x)) (mix U ε s (Function.update w i y))) := by
      apply Affine2.sum
      intro ε
      simp only [← update_mix U i hi]
      exact affine2_symbol_mixed A _ _ i
    have hne : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b * x + c * y + d * (x * y) ≠ 0 := by
      intro x y hx hy
      rw [← h]
      exact ih _ _ (hupd u hu x hx) (hupd w hw y hy)
    have hsum := sum_flip i (fun b ε =>
      symbol A (mix U ε s (Function.update u i (sg b * s)))
        (mix U ε s (Function.update w i (sg b * s))))
      (by intro b ε c; simp only [mix_update U i hi])
    simp only [mix_insert, update_mix U i hi]
    rw [hsum]
    have e1 := h (sg true * s) (sg true * s)
    have e2 := h (sg false * s) (sg false * s)
    simp only at e1 e2
    rw [e1, e2]
    have hs2 : ‖s ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero
    have := asano hne hs2
    intro hz
    apply this
    simp only [sg, if_true, Bool.false_eq_true, if_false] at hz
    linear_combination hz

/-- If the symbol has no zero in the polydisc, the trace has no zero in the disc. -/
theorem DiscStable.fugacityTrace_ne_zero {A : Matrix (V → Bool) (V → Bool) ℝ}
    (hA : DiscStable A) {z : ℂ} (hz : ‖z‖ < 1) : fugacityTrace A z ≠ 0 := by
  obtain ⟨s, hs⟩ := IsSquare.exists_sq z (IsAlgClosed.isSquare z)
  have hs1 : ‖s‖ < 1 := by
    by_contra hc
    push Not at hc
    rw [hs, norm_pow] at hz
    exact absurd hz (not_lt.mpr (one_le_pow₀ hc))
  have h := mixed_ne_zero hA hs1 Finset.univ 0 0 (by simp) (by simp)
  have hm : ∀ ε : V → Bool, mix Finset.univ ε s 0 = fun i => sg (ε i) * s := by
    intro ε; funext k; simp [mix]
  simp only [hm, sum_signs_symbol, ← hs] at h
  exact right_ne_zero_of_mul h

end HeisenbergDyson.LeeYang
