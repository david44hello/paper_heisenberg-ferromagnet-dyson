-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.SlotTrace
import HeisenbergDyson.FieldZerosVariance
import HeisenbergDyson.SiteEnergy
import HeisenbergDyson.TorusLimit
import HeisenbergDyson.TorusMesh

/-!
# Fields on the torus without zeros

The Gibbs trace of the torus with a complex field at every site has no zero if all fields have positive
real part. The same holds for a small constant field and a transverse field with a parameter in a strip.
So the mean square of a longitudinal sum of mean zero is at most the volume divided by the field.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Main

open private torusWeight_self torusHamiltonian_eq complex_exp_intertwines
  from HeisenbergDyson.TorusLimit

private lemma torusWeight_self_aux {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} {L : ℕ}
    (hL : C.range < L) (x : TorusSite d L) :
    torusWeight C β L x x = 0 :=
  torusWeight_self C hL x

private lemma torusHamiltonian_eq_aux {d : ℕ} (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    (L : ℕ) [NeZero L] :
    -(β : ℂ) • torusHamiltonian C L = ∑ x : TorusSite d L, ∑ y : TorusSite d L,
      ((torusWeight C β L x y : ℝ) : ℂ) • spinDot C.S_twice x y :=
  torusHamiltonian_eq C hβ L

private lemma exp_diagonal_aux {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  have h := complex_exp_intertwines (Matrix.diagonal d) d (1 : Matrix I I ℂ)
    (by rw [Matrix.mul_one, Matrix.one_mul])
  simpa only [Matrix.mul_one, Matrix.one_mul] using h

end HeisenbergDyson.Main

namespace HeisenbergDyson.LeeYang

open private atSlot_eq_onsite smul_atSlot from HeisenbergDyson.PulseZeros

private lemma atSlot_eq_onsite_aux {V : Type} [Fintype V] (i : V) (A : Matrix Bool Bool ℂ) :
    atSlot i A = OAI.Heisenberg.TensorMatrix.onsite i A :=
  atSlot_eq_onsite i A

private lemma smul_atSlot_aux {V : Type} [Fintype V] (c : ℂ) (i : V) (A : Matrix Bool Bool ℂ) :
    c • atSlot i A = atSlot i (c • A) :=
  smul_atSlot c i A

private lemma preserves_mul_aux {V : Type} [Fintype V] {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : Preserves A) (hB : Preserves B) : Preserves (A * B) :=
  fun f hf => by simpa [Matrix.mulVec_mulVec] using hA _ (hB f hf)

private lemma tensor_mul_aux {V : Type} [Fintype V] (A B : V → Matrix Bool Bool ℂ) :
    OAI.Heisenberg.TensorMatrix.tensor A * OAI.Heisenberg.TensorMatrix.tensor B =
      OAI.Heisenberg.TensorMatrix.tensor fun i => A i * B i :=
  OAI.Heisenberg.TensorMatrix.tensor_mul A B

private lemma exp_sum_atSlot_aux {V : Type} [Fintype V] (A : V → Matrix Bool Bool ℂ) :
    NormedSpace.exp (∑ i : V, atSlot i (A i)) =
      OAI.Heisenberg.TensorMatrix.tensor fun i => NormedSpace.exp (A i) := by
  have h1 : (∑ i : V, atSlot i (A i)) = ∑ i : V, OAI.Heisenberg.TensorMatrix.onsite i (A i) :=
    Finset.sum_congr rfl fun i _ => atSlot_eq_onsite_aux i (A i)
  rw [h1, exp_sum_onsite]

private lemma atSlot_add_aux {V : Type} [Fintype V] (i : V) (A B : Matrix Bool Bool ℂ) :
    atSlot i (A + B) = atSlot i A + atSlot i B := by
  rw [atSlot_eq_onsite_aux, atSlot_eq_onsite_aux, atSlot_eq_onsite_aux]
  exact map_add (onsiteHom i) A B

private lemma atSlot_mul_aux {V : Type} [Fintype V] (i : V) (A B : Matrix Bool Bool ℂ) :
    atSlot i (A * B) = atSlot i A * atSlot i B := by
  rw [atSlot_eq_onsite_aux, atSlot_eq_onsite_aux, atSlot_eq_onsite_aux]
  exact map_mul (onsiteHom i) A B

end HeisenbergDyson.LeeYang

namespace HeisenbergDyson

open private exp_conj_unitary matrix_commute_exp_left matrix_commute_exp_right
  hasDerivAt_matrix_exp_smul_right hasDerivAt_matrix_exp_smul_left
  exp_mul_exp_neg exp_neg_mul_exp trace_conjTranspose_mul_self_pos
  totalSpin_isHermitian exp_isHermitian_posSemidef_and_trace_pos from HeisenbergDyson.SpinRotation

private lemma totalSpin_isHermitian_aux {X : Type} [Fintype X] (ℓ : ℕ) (a : Fin 3) :
    (totalSpin (X := X) ℓ a).IsHermitian :=
  totalSpin_isHermitian a

private lemma trace_conjTranspose_mul_self_pos_aux {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {E F : Matrix I I ℂ} (hEF : E * F = 1) :
    0 < (Eᴴ * E).trace.re :=
  trace_conjTranspose_mul_self_pos hEF

section ExpAux
open scoped Matrix.Norms.Operator

private lemma exp_conj_unitary_aux {I : Type} [Fintype I] [DecidableEq I]
    {U A : Matrix I I ℂ} (hUU : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1) :
    U * NormedSpace.exp A * Uᴴ = NormedSpace.exp (U * A * Uᴴ) :=
  exp_conj_unitary hUU hU'U

private lemma matrix_commute_exp_left_aux {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : Commute A B) : Commute (NormedSpace.exp A) B :=
  matrix_commute_exp_left h

private lemma exp_mul_exp_neg_aux {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 :=
  exp_mul_exp_neg A

open scoped ComplexOrder in
private lemma exp_isHermitian_posSemidef_and_trace_pos_aux {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosSemidef ∧ 0 < (NormedSpace.exp A).trace.re :=
  exp_isHermitian_posSemidef_and_trace_pos hA

private lemma exp_add_of_commute_aux {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  Matrix.exp_add_of_commute A B h

end ExpAux

end HeisenbergDyson

namespace HeisenbergDyson.Torus

variable {k : ℕ}

/-! ### Helper lemmas for field traces, cone geometry, and translation invariance -/

private lemma conj_spinField {X : Type} [Fintype X] {ℓ : ℕ} {U : Observable X ℓ}
    {a b : Fin 3} (hU : ∀ x : X, U * atSite x (spinMatrix ℓ a) * Uᴴ = atSite x (spinMatrix ℓ b))
    (v : X → ℂ) :
    U * spinField ℓ a v * Uᴴ = spinField ℓ b v := by
  simp only [spinField, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hU x]

private lemma map_ofReal_mul {I : Type} [Fintype I] (A B : Matrix I I ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma atSlot_mul_ne {V : Type} [Fintype V] {i j : V} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) (σ τ : V → Bool) :
    (LeeYang.atSlot i A * LeeYang.atSlot j B) σ τ =
      if ∀ u, u ≠ i → u ≠ j → σ u = τ u then A (σ i) (τ i) * B (σ j) (τ j) else 0 := by
  simp only [Matrix.mul_apply, LeeYang.atSlot]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update σ i (τ i))]
    · have h1 : ∀ u, u ≠ i → σ u = Function.update σ i (τ i) u :=
        fun u hu => (Function.update_of_ne hu (τ i) σ).symm
      have h2 : ∀ u, u ≠ j → Function.update σ i (τ i) u = τ u := by
        intro u hu
        by_cases hui : u = i
        · subst hui; exact Function.update_self u (τ u) σ
        · rw [Function.update_of_ne hui]; exact h u hui hu
      rw [if_pos h1, if_pos h2, Function.update_self, Function.update_of_ne hij.symm]
    · intro ρ _ hρ
      split_ifs with h1 h2
      · exfalso; apply hρ; funext u
        by_cases hui : u = i
        · subst hui; rw [Function.update_self]; exact h2 u hij
        · rw [Function.update_of_ne hui]; exact (h1 u hui).symm
      · simp
      · simp
      · simp
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun ρ _ => ?_
    split_ifs with h1 h2
    · exfalso; apply h; intro u hui huj
      exact (h1 u hui).trans (h2 u huj)
    · simp
    · simp
    · simp

private lemma commute_atSlot_ne {V : Type} [Fintype V] {i j : V} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    Commute (LeeYang.atSlot i A) (LeeYang.atSlot j B) := by
  show LeeYang.atSlot i A * LeeYang.atSlot j B = LeeYang.atSlot j B * LeeYang.atSlot i A
  ext σ τ
  rw [atSlot_mul_ne hij, atSlot_mul_ne hij.symm]
  have hiff : (∀ u, u ≠ i → u ≠ j → σ u = τ u) ↔ (∀ u, u ≠ j → u ≠ i → σ u = τ u) :=
    ⟨fun h u hj hi => h u hi hj, fun h u hi hj => h u hj hi⟩
  simp only [hiff]
  split_ifs
  · ring
  · rfl

private lemma commute_sum_sum {I : Type} [Fintype I] {ι : Type*} (s : Finset ι)
    (f g : ι → Matrix I I ℂ) (h : ∀ i ∈ s, ∀ j ∈ s, Commute (f i) (g j)) :
    Commute (∑ i ∈ s, f i) (∑ j ∈ s, g j) := by
  show (∑ i ∈ s, f i) * (∑ j ∈ s, g j) = (∑ j ∈ s, g j) * (∑ i ∈ s, f i)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => (h i hi j hj).eq

private lemma slotSpin_one_eq_rot : LeeYang.slotSpin 1 = LeeYang.rot := by
  ext s t
  simp [LeeYang.slotSpin, LeeYang.rot]

private lemma slotSpin_two_eq_diag :
    LeeYang.slotSpin 2 = Matrix.diagonal (fun s : Bool => if s then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) := by
  ext s t
  cases s <;> cases t <;> simp [LeeYang.slotSpin, Matrix.diagonal]

private def realSpin2 : Matrix Bool Bool ℝ :=
  Matrix.diagonal fun s : Bool => if s then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private lemma slotSpin_two_eq_ofReal :
    LeeYang.slotSpin 2 = realSpin2.map Complex.ofReal := by
  ext s t
  cases s <;> cases t <;> simp [LeeYang.slotSpin, realSpin2, Matrix.diagonal]

private lemma exp_slotField_eq_tensor {X : Type} [Fintype X] (ℓ : ℕ) (a : Fin 3) (v : X → ℂ) :
    NormedSpace.exp (slotField ℓ a v) =
      OAI.Heisenberg.TensorMatrix.tensor fun i : X × Fin ℓ =>
        NormedSpace.exp (v i.1 • LeeYang.slotSpin a) := by
  have h1 : slotField ℓ a v =
      ∑ i : X × Fin ℓ, LeeYang.atSlot i (v i.1 • LeeYang.slotSpin a) :=
    Finset.sum_congr rfl fun i _ => LeeYang.smul_atSlot_aux (v i.1) i (LeeYang.slotSpin a)
  rw [h1]
  convert LeeYang.exp_sum_atSlot_aux fun i : X × Fin ℓ => v i.1 • LeeYang.slotSpin a

private lemma vecMul_exp_rot_coords (θ : ℂ) (p : Bool → ℂ) :
    let q := p ᵥ* NormedSpace.exp (θ • LeeYang.rot)
    q true + Complex.I * q false = (p true + Complex.I * p false) * Complex.exp (θ / 2) ∧
    q true - Complex.I * q false = (p true - Complex.I * p false) * Complex.exp (-(θ / 2)) := by
  dsimp only
  rw [LeeYang.exp_rot]
  constructor <;>
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_bool, Matrix.mul_apply, Matrix.diagonal,
      LeeYang.eigenColumns, LeeYang.eigenRows, LeeYang.eigen, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true]
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma abs_sin_le_abs_aux (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := by
    intro y hy
    have h1 : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_id.sub Real.continuous_sin).continuousOn
      · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        linarith [Real.cos_le_one t]
    have h2 : MonotoneOn (fun t : ℝ => t + Real.sin t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_id.add Real.continuous_sin).continuousOn
      · exact (differentiable_id.add Real.differentiable_sin).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun u : ℝ => u + Real.sin u) (1 + Real.cos t) t :=
          (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        linarith [Real.neg_one_le_cos t]
    have hle : Real.sin y ≤ y := by
      have := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
      simp only [Real.sin_zero, sub_zero] at this
      linarith
    have hge : -y ≤ Real.sin y := by
      have := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
      simp only [Real.sin_zero, add_zero] at this
      linarith
    exact abs_le.2 ⟨hge, hle⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_nonpos hx]
    have := hnonneg (-x) (neg_nonneg.2 hx)
    simpa [Real.sin_neg, abs_neg] using this

private lemma cone_strip_step {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {r : ℝ} (hr : |r| ≤ 1)
    {ζ : ℂ} (hζ : |ζ.im| < 1 / 4) {p : Bool → ℂ} (hp : LeeYang.Cone p) :
    LeeYang.Cone (p ᵥ* (NormedSpace.exp ((b / 2 : ℂ) • LeeYang.rot) *
      NormedSpace.exp (((b : ℂ) * ζ * (r : ℂ)) • LeeYang.slotSpin 2))) := by
  let φ : ℝ := b * ζ.im * r / 2
  have hsplit : ((b : ℂ) * ζ * (r : ℂ)) • LeeYang.slotSpin 2 =
      (Complex.I * ((2 * φ : ℝ) : ℂ)) • LeeYang.slotSpin 2 +
        (((b * ζ.re * r : ℝ) : ℂ) • LeeYang.slotSpin 2) := by
    rw [← add_smul]
    congr 1
    simp only [φ]
    push_cast
    calc (b : ℂ) * ζ * (r : ℂ)
        = (b : ℂ) * ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I) * (r : ℂ) := by rw [Complex.re_add_im]
      _ = Complex.I * (2 * ((b : ℂ) * (ζ.im : ℂ) * (r : ℂ) / 2)) +
            (b : ℂ) * (ζ.re : ℂ) * (r : ℂ) := by ring
  have hcomm : Commute ((Complex.I * ((2 * φ : ℝ) : ℂ)) • LeeYang.slotSpin 2)
      (((b * ζ.re * r : ℝ) : ℂ) • LeeYang.slotSpin 2) := by
    show _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  rw [hsplit, exp_add_of_commute_aux hcomm, ← Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
  have hreal_eq : (((b * ζ.re * r : ℝ) : ℂ) • LeeYang.slotSpin 2) =
      ((b * ζ.re * r : ℝ) • realSpin2).map Complex.ofReal := by
    rw [slotSpin_two_eq_ofReal]
    ext s t
    simp [Matrix.smul_apply, Matrix.map_apply]
  rw [hreal_eq]
  refine LeeYang.cone_exp_real ((b * ζ.re * r : ℝ) • realSpin2) ?_
  rw [← Matrix.vecMul_vecMul]
  let p₁ : Bool → ℂ := p ᵥ* NormedSpace.exp ((b / 2 : ℂ) • LeeYang.rot)
  have hp₁ := vecMul_exp_rot_coords (b / 2 : ℂ) p
  let a₁ : ℂ := p₁ true + Complex.I * p₁ false
  let c₁ : ℂ := p₁ true - Complex.I * p₁ false
  have hexp_diag : NormedSpace.exp ((Complex.I * ((2 * φ : ℝ) : ℂ)) • LeeYang.slotSpin 2) =
      Matrix.diagonal (fun s : Bool =>
        if s then Complex.exp (Complex.I * (φ : ℂ)) else Complex.exp (-(Complex.I * (φ : ℂ)))) := by
    have hm : (Complex.I * ((2 * φ : ℝ) : ℂ)) • LeeYang.slotSpin 2 =
        Matrix.diagonal (fun s : Bool =>
          if s then Complex.I * (φ : ℂ) else -(Complex.I * (φ : ℂ))) := by
      rw [slotSpin_two_eq_diag]
      ext s t
      cases s <;> cases t <;> simp [Matrix.smul_apply, Matrix.diagonal_apply] <;> ring
    rw [hm, Main.exp_diagonal_aux]
    congr 1; funext s; cases s <;> rfl
  let p₂ : Bool → ℂ := p₁ ᵥ* NormedSpace.exp ((Complex.I * ((2 * φ : ℝ) : ℂ)) • LeeYang.slotSpin 2)
  change ‖p₂ true - Complex.I * p₂ false‖ < ‖p₂ true + Complex.I * p₂ false‖
  have hp₂_t : p₂ true = p₁ true * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) := by
    simp only [p₂, hexp_diag, Matrix.vecMul, dotProduct, Fintype.sum_bool, Matrix.diagonal_apply,
      ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, mul_zero, add_zero]
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hp₂_f : p₂ false = p₁ false * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I) := by
    simp only [p₂, hexp_diag, Matrix.vecMul, dotProduct, Fintype.sum_bool, Matrix.diagonal_apply,
      ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_add]
    have hneg : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  let a₂ : ℂ := p₂ true + Complex.I * p₂ false
  let c₂ : ℂ := p₂ true - Complex.I * p₂ false
  have ha₂ : a₂ = a₁ * (Real.cos φ : ℂ) + Complex.I * c₁ * (Real.sin φ : ℂ) := by
    simp only [a₂, a₁, c₁, hp₂_t, hp₂_f]
    ring_nf
  have hc₂ : c₂ = c₁ * (Real.cos φ : ℂ) + Complex.I * a₁ * (Real.sin φ : ℂ) := by
    simp only [c₂, a₁, c₁, hp₂_t, hp₂_f]
    ring_nf
  have hφ : |φ| ≤ b / 8 := by
    have h1 : |φ| = b * |ζ.im| * |r| / 2 := by
      simp only [φ]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1]
    have h2 : |ζ.im| * |r| ≤ (1 / 4 : ℝ) * 1 :=
      mul_le_mul (le_of_lt hζ) hr (abs_nonneg _) (by norm_num)
    nlinarith
  have hsin : |Real.sin φ| ≤ b / 8 := (abs_sin_le_abs_aux φ).trans hφ
  have hcos_nn : 0 ≤ Real.cos φ := by
    apply Real.cos_nonneg_of_mem_Icc
    have hab := abs_le.1 hφ
    constructor <;> linarith [Real.pi_gt_three]
  have hcos_lb : 7 / 8 ≤ Real.cos φ := by
    have hsq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have hsin8 : |Real.sin φ| ≤ 1 / 8 := by linarith
    have hsin_sq : Real.sin φ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin φ)]
    nlinarith
  have ha₁_pos : 0 < ‖a₁‖ := by
    have ha_pos : 0 < ‖p true + Complex.I * p false‖ := lt_of_le_of_lt (norm_nonneg _) hp
    have hre_b : ((b / 2 : ℂ) / 2).re = b / 4 := by
      rw [show (b / 2 : ℂ) / 2 = ((b / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    change 0 < ‖p₁ true + Complex.I * p₁ false‖
    rw [hp₁.1, norm_mul, Complex.norm_exp, hre_b]
    exact mul_pos ha_pos (Real.exp_pos _)
  have hc₁_lt : ‖c₁‖ < Real.exp (-b / 2) * ‖a₁‖ := by
    have hre_pos : ((b / 2 : ℂ) / 2).re = b / 4 := by
      rw [show (b / 2 : ℂ) / 2 = ((b / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hre_neg : (-((b / 2 : ℂ) / 2)).re = -(b / 4) := by
      rw [Complex.neg_re, hre_pos]
    change ‖p₁ true - Complex.I * p₁ false‖ < Real.exp (-b / 2) * ‖p₁ true + Complex.I * p₁ false‖
    rw [hp₁.1, hp₁.2, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre_pos, hre_neg]
    have hexp_eq : Real.exp (-b / 2) * (‖p true + Complex.I * p false‖ * Real.exp (b / 4)) =
        ‖p true + Complex.I * p false‖ * Real.exp (-(b / 4)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [hexp_eq]
    exact mul_lt_mul_of_pos_right hp (Real.exp_pos _)
  have hr_le1 : Real.exp (-b / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1r : b / 3 ≤ 1 - Real.exp (-b / 2) := by
    have hexp_ge : b / 2 + 1 ≤ Real.exp (b / 2) := Real.add_one_le_exp (b / 2)
    have hexp_pos : 0 < Real.exp (b / 2) := Real.exp_pos _
    have hinv : Real.exp (-b / 2) = (Real.exp (b / 2))⁻¹ := by
      rw [show -b / 2 = -(b / 2) by ring, Real.exp_neg]
    have hprod : Real.exp (-b / 2) * Real.exp (b / 2) = 1 := by
      rw [hinv, inv_mul_cancel₀ hexp_pos.ne']
    have hr_nn : 0 ≤ Real.exp (-b / 2) := (Real.exp_pos _).le
    have hle : Real.exp (-b / 2) * (b / 2 + 1) ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left hexp_ge hr_nn]
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 hb1)]
  have ha₂_lb : ‖a₁‖ * Real.cos φ - ‖c₁‖ * |Real.sin φ| ≤ ‖a₂‖ := by
    have htri : ‖a₁ * (Real.cos φ : ℂ)‖ ≤ ‖a₂‖ + ‖Complex.I * c₁ * (Real.sin φ : ℂ)‖ := by
      calc ‖a₁ * (Real.cos φ : ℂ)‖ = ‖a₂ + -(Complex.I * c₁ * (Real.sin φ : ℂ))‖ := by
            congr 1; rw [ha₂]; ring
        _ ≤ ‖a₂‖ + ‖-(Complex.I * c₁ * (Real.sin φ : ℂ))‖ := norm_add_le _ _
        _ = ‖a₂‖ + ‖Complex.I * c₁ * (Real.sin φ : ℂ)‖ := by rw [norm_neg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hc₂_ub : ‖c₂‖ ≤ ‖c₁‖ * Real.cos φ + ‖a₁‖ * |Real.sin φ| := by
    calc ‖c₂‖ = ‖c₁ * (Real.cos φ : ℂ) + Complex.I * a₁ * (Real.sin φ : ℂ)‖ := by rw [hc₂]
      _ ≤ ‖c₁ * (Real.cos φ : ℂ)‖ + ‖Complex.I * a₁ * (Real.sin φ : ℂ)‖ := norm_add_le _ _
      _ = ‖c₁‖ * Real.cos φ + ‖a₁‖ * |Real.sin φ| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn,
          norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hkey : (1 + Real.exp (-b / 2)) * |Real.sin φ| < (1 - Real.exp (-b / 2)) * Real.cos φ := by
    have hL : (1 + Real.exp (-b / 2)) * |Real.sin φ| ≤ b / 4 := by
      nlinarith [abs_nonneg (Real.sin φ)]
    have hR : 7 * b / 24 ≤ (1 - Real.exp (-b / 2)) * Real.cos φ := by
      nlinarith
    linarith
  have hmain : (‖a₁‖ + ‖c₁‖) * |Real.sin φ| < (‖a₁‖ - ‖c₁‖) * Real.cos φ := by
    have hL : (‖a₁‖ + ‖c₁‖) * |Real.sin φ| ≤ (1 + Real.exp (-b / 2)) * |Real.sin φ| * ‖a₁‖ := by
      nlinarith [abs_nonneg (Real.sin φ)]
    have hR : (1 - Real.exp (-b / 2)) * Real.cos φ * ‖a₁‖ < (‖a₁‖ - ‖c₁‖) * Real.cos φ := by
      nlinarith
    have hM : (1 + Real.exp (-b / 2)) * |Real.sin φ| * ‖a₁‖ <
        (1 - Real.exp (-b / 2)) * Real.cos φ * ‖a₁‖ :=
      mul_lt_mul_of_pos_right hkey ha₁_pos
    linarith
  change ‖c₂‖ < ‖a₂‖
  linarith

private def shiftConfig {L : ℕ} (ℓ : ℕ) (a : TorusSite (k + 1) L) :
    (TorusSite (k + 1) L → Fin (ℓ + 1)) ≃ (TorusSite (k + 1) L → Fin (ℓ + 1)) where
  toFun σ := fun z => σ (z + a)
  invFun σ := fun z => σ (z - a)
  left_inv σ := by funext z; simp
  right_inv σ := by funext z; simp

private def shiftMat {L : ℕ} (ℓ : ℕ) (a : TorusSite (k + 1) L) :
    Observable (TorusSite (k + 1) L) ℓ :=
  Matrix.of fun σ ρ => if ρ = shiftConfig ℓ a σ then 1 else 0

private lemma shiftMat_mul_conjTranspose {L : ℕ} [NeZero L] (ℓ : ℕ) (a : TorusSite (k + 1) L) :
    shiftMat ℓ a * (shiftMat ℓ a)ᴴ = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (shiftConfig ℓ a σ)]
  · by_cases h : σ = τ
    · subst h; simp
    · have hne : shiftConfig ℓ a σ ≠ shiftConfig ℓ a τ :=
        fun hc => h ((shiftConfig ℓ a).injective hc)
      simp [h, hne]
  · intro ρ _ hρ; simp [hρ]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma conjTranspose_mul_shiftMat {L : ℕ} [NeZero L] (ℓ : ℕ) (a : TorusSite (k + 1) L) :
    (shiftMat ℓ a)ᴴ * shiftMat ℓ a = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((shiftConfig ℓ a).symm σ)]
  · simp only [Equiv.apply_symm_apply, ite_true, star_one, one_mul]
    by_cases h : σ = τ
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro ρ _ hρ
    have hne : σ ≠ shiftConfig ℓ a ρ := by
      intro hc; apply hρ; rw [hc, Equiv.symm_apply_apply]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shiftMat_conj_apply {L : ℕ} [NeZero L] (ℓ : ℕ) (a : TorusSite (k + 1) L)
    (A : Observable (TorusSite (k + 1) L) ℓ) (σ τ : TorusSite (k + 1) L → Fin (ℓ + 1)) :
    (shiftMat ℓ a * A * (shiftMat ℓ a)ᴴ) σ τ = A (shiftConfig ℓ a σ) (shiftConfig ℓ a τ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (shiftConfig ℓ a τ)]
  · simp only [ite_true, star_one, mul_one]
    rw [Finset.sum_eq_single (shiftConfig ℓ a σ)]
    · simp
    · intro ρ _ hρ; simp [hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro μ _ hμ; simp [hμ]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shiftMat_conj_atSite {L : ℕ} [NeZero L] (ℓ : ℕ) (a x : TorusSite (k + 1) L)
    (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    shiftMat ℓ a * atSite x A * (shiftMat ℓ a)ᴴ = atSite (x + a) A := by
  ext σ τ
  rw [shiftMat_conj_apply]
  simp only [atSite, shiftConfig, Equiv.coe_fn_mk]
  have hiff : (∀ y, y ≠ x → σ (y + a) = τ (y + a)) ↔ (∀ z, z ≠ x + a → σ z = τ z) := by
    constructor
    · intro h z hz
      have := h (z - a) (fun hc => hz (by rw [← hc, sub_add_cancel]))
      simpa using this
    · intro h y hy
      exact h (y + a) (fun hc => hy (add_right_cancel hc))
  simp [hiff]

private lemma shiftMat_conj_totalSpin {L : ℕ} [NeZero L] (ℓ : ℕ) (a : TorusSite (k + 1) L)
    (c : Fin 3) :
    shiftMat ℓ a * totalSpin ℓ c * (shiftMat ℓ a)ᴴ = totalSpin ℓ c := by
  simp only [totalSpin, Finset.mul_sum, Finset.sum_mul]
  trans ∑ x : TorusSite (k + 1) L, atSite (x + a) (spinMatrix ℓ c)
  · refine Finset.sum_congr rfl fun x _ => shiftMat_conj_atSite ℓ a x _
  · exact Equiv.sum_comp (Equiv.addRight a) fun x => atSite x (spinMatrix ℓ c)

variable (C : FiniteRangeCoupling (k + 1))

open private placed_spinDot from HeisenbergDyson.SiteEnergy in
private lemma spinDot_shift {X : Type} [Fintype X] [AddCommGroup X] (ℓ : ℕ) (a x y : X)
    (σ τ : X → Fin (ℓ + 1)) : spinDot ℓ x y (fun z => σ (z + a)) (fun z => τ (z + a)) =
      spinDot ℓ (x + a) (y + a) σ τ := by
  have h := congrFun (congrFun (placed_spinDot (ℓ := ℓ) (ι := fun z : X => z + a)
    (add_left_injective a) x y) σ) τ
  rw [placed, if_pos fun z hz => (hz ⟨z - a, sub_add_cancel z a⟩).elim] at h
  exact h

private lemma shiftMat_conj_torusHamiltonian {L : ℕ} [NeZero L] (a : TorusSite (k + 1) L) :
    shiftMat C.S_twice a * torusHamiltonian C L * (shiftMat C.S_twice a)ᴴ =
      torusHamiltonian C L := by
  have hdot (x y : TorusSite (k + 1) L) :
      shiftMat C.S_twice a * spinDot C.S_twice x y * (shiftMat C.S_twice a)ᴴ =
        spinDot C.S_twice (x + a) (y + a) := by
    ext σ τ
    rw [shiftMat_conj_apply]
    exact spinDot_shift C.S_twice a x y σ τ
  simp only [torusHamiltonian, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  trans ∑ x : TorusSite (k + 1) L, ∑ v ∈ C.support,
      (C.J v : ℂ) • spinDot C.S_twice (x + a) ((x + a) + fun j => (v j : ZMod L))
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hdot, add_right_comm]
  · exact Equiv.sum_comp (Equiv.addRight a) fun x =>
      ∑ v ∈ C.support, (C.J v : ℂ) • spinDot C.S_twice x (x + fun j => (v j : ZMod L))

/-! ### Main theorems -/

private lemma exp_split {V : Type} [Fintype V] (u w : V → ℂ) (M : Matrix Bool Bool ℂ) :
    NormedSpace.exp (∑ i, LeeYang.atSlot i ((u i + w i) • M)) =
      (OAI.Heisenberg.TensorMatrix.tensor fun i => NormedSpace.exp (u i • M)) *
        OAI.Heisenberg.TensorMatrix.tensor fun i => NormedSpace.exp (w i • M) := by
  rw [LeeYang.exp_sum_atSlot_aux, LeeYang.tensor_mul_aux]
  congr 1
  funext i
  rw [add_smul]
  refine exp_add_of_commute_aux ?_
  change u i • M * (w i • M) = w i • M * (u i • M)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm]

private lemma exp_split' {V : Type} [Fintype V] [inst : DecidableEq V] (u w : V → ℂ)
    (M : Matrix Bool Bool ℂ) : NormedSpace.exp (∑ i, LeeYang.atSlot i ((u i + w i) • M)) =
      (OAI.Heisenberg.TensorMatrix.tensor fun i => NormedSpace.exp (u i • M)) *
        OAI.Heisenberg.TensorMatrix.tensor fun i => NormedSpace.exp (w i • M) := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact exp_split u w M

/-! ### The slots as one index set -/

section Slots
variable {V : Type} [Fintype V]
open LeeYang

private lemma preserves_real_mul {A B : Matrix (V → Bool) (V → Bool) ℝ}
    (hA : Preserves (A.map Complex.ofReal)) (hB : Preserves (B.map Complex.ofReal)) :
    Preserves ((A * B).map Complex.ofReal) := by
  rw [map_ofReal_mul]
  exact preserves_mul_aux hA hB

private lemma trace_one_field {S : Matrix (V → Bool) (V → Bool) ℂ} (hS : Preserves S) {u : V → ℂ}
    {m : ℝ} (hm : 0 < m) (hu : ∀ i, m ≤ (u i).re) :
    (S * NormedSpace.exp (∑ i, atSlot i (u i • rot))).trace ≠ 0 := by
  have h1 := exp_split (fun i => u i - ((m / 2 : ℝ) : ℂ)) (fun _ => ((m / 2 : ℝ) : ℂ)) rot
  simp only [sub_add_cancel] at h1
  rw [h1, ← Matrix.mul_assoc]
  refine trace_field_ne_zero (preserves_mul_aux hS (preserves_tensor fun i p hp =>
    cone_exp_rot ?_ hp)) ?_
  · rw [Complex.sub_re, Complex.ofReal_re]
    linarith [hu i]
  · rw [Complex.ofReal_re]
    linarith

private lemma trace_three_fields {S : Matrix (V → Bool) (V → Bool) ℂ} (hS : Preserves S) {θ : ℂ}
    (hθ : 0 < θ.re) (w : V → ℂ) (hw : ∀ i p, Cone p →
      Cone (p ᵥ* (NormedSpace.exp (θ • rot) * NormedSpace.exp (w i • slotSpin 2)))) :
    (S * (NormedSpace.exp (∑ i, atSlot i (θ • rot)) *
      (NormedSpace.exp (∑ i, atSlot i (w i • slotSpin 2)) *
        NormedSpace.exp (∑ i, atSlot i (θ • rot))))).trace ≠ 0 := by
  rw [exp_sum_atSlot_aux, exp_sum_atSlot_aux,
    ← Matrix.mul_assoc (OAI.Heisenberg.TensorMatrix.tensor fun _ : V => NormedSpace.exp (θ • rot)),
    tensor_mul_aux, ← Matrix.mul_assoc S]
  exact trace_field_ne_zero (preserves_mul_aux hS (preserves_tensor fun i p hp => hw i p hp)) hθ

private lemma preserves_real_mul' [inst : DecidableEq V] {A B : Matrix (V → Bool) (V → Bool) ℝ}
    (hA : Preserves (A.map Complex.ofReal)) (hB : Preserves (B.map Complex.ofReal)) :
    Preserves ((A * B).map Complex.ofReal) := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact preserves_real_mul hA hB

private lemma trace_one_field' [inst : DecidableEq V] {S : Matrix (V → Bool) (V → Bool) ℂ}
    (hS : Preserves S) {u : V → ℂ} {m : ℝ} (hm : 0 < m) (hu : ∀ i, m ≤ (u i).re) :
    (S * NormedSpace.exp (∑ i, atSlot i (u i • rot))).trace ≠ 0 := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact trace_one_field hS hm hu

private lemma trace_three_fields' [inst : DecidableEq V] {S : Matrix (V → Bool) (V → Bool) ℂ}
    (hS : Preserves S) {θ : ℂ} (hθ : 0 < θ.re) (w : V → ℂ) (hw : ∀ i p, Cone p →
      Cone (p ᵥ* (NormedSpace.exp (θ • rot) * NormedSpace.exp (w i • slotSpin 2)))) :
    (S * (NormedSpace.exp (∑ i, atSlot i (θ • rot)) *
      (NormedSpace.exp (∑ i, atSlot i (w i • slotSpin 2)) *
        NormedSpace.exp (∑ i, atSlot i (θ • rot))))).trace ≠ 0 := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact trace_three_fields hS hθ w hw

private lemma preserves_exchange' [inst : DecidableEq V] (L : List (LeeYang.Exchange V)) :
    Preserves ((NormedSpace.exp (OAI.Heisenberg.ExchangeMatrix.clockGenerator (clocks L))).map
      Complex.ofReal) := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  have h1 := preserves_exchange L (zero_le_one (α := ℝ))
  rwa [one_smul] at h1

end Slots

private lemma slotField_eq {X : Type} [Fintype X] (ℓ : ℕ) (a : Fin 3) (v : X → ℂ) :
    slotField ℓ a v = ∑ i : X × Fin ℓ, LeeYang.atSlot i (v i.1 • LeeYang.slotSpin a) :=
  Finset.sum_congr rfl fun i _ => LeeYang.smul_atSlot_aux (v i.1) i (LeeYang.slotSpin a)

private lemma preserves_slots {X : Type} [Fintype X] (ℓ : ℕ) (c : X → X → ℝ≥0) :
    LeeYang.Preserves ((OAI.Heisenberg.Surface.colorSymmetrizer X ℓ *
      NormedSpace.exp (OAI.Heisenberg.ExchangeMatrix.clockGenerator
        (LeeYang.clocks (LeeYang.exchangeList ℓ c)))).map Complex.ofReal) := by
  exact preserves_real_mul' (LeeYang.preserves_colorSymmetrizer ℓ)
    (preserves_exchange' (LeeYang.exchangeList ℓ c))

private lemma site_fields_core {X : Type} [Fintype X] [Nonempty X] (ℓ : ℕ) (H : Observable X ℓ)
    (hcomm : ∀ a, Commute H (totalSpin ℓ a)) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0)
    (hK : H = ∑ x : X, ∑ y : X, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) (v : X → ℂ)
    (hv : ∀ x, 0 < (v x).re) :
    (NormedSpace.exp H * NormedSpace.exp (spinField ℓ 2 v)).trace ≠ 0 := by
  obtain ⟨U, hUU, hU'U, hU_spin, hU_comm⟩ := exists_axes X ℓ
  have hE_comm : Commute (NormedSpace.exp H) U := matrix_commute_exp_left_aux (hU_comm H hcomm)
  have hU_field : U * spinField ℓ 2 v * Uᴴ = spinField ℓ 1 v :=
    conj_spinField (fun x => hU_spin x 1) v
  have htrace_rot :
      (NormedSpace.exp (H) *
        NormedSpace.exp (spinField ℓ 2 v)).trace =
      (NormedSpace.exp (H) *
        NormedSpace.exp (spinField ℓ 1 v)).trace := by
    calc (NormedSpace.exp (H) *
            NormedSpace.exp (spinField ℓ 2 v)).trace
        = ((Uᴴ * U) * (NormedSpace.exp (H) *
            NormedSpace.exp (spinField ℓ 2 v))).trace := by rw [hU'U, Matrix.one_mul]
      _ = (U * (NormedSpace.exp (H) *
            NormedSpace.exp (spinField ℓ 2 v)) * Uᴴ).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
      _ = (NormedSpace.exp (H) *
            (U * NormedSpace.exp (spinField ℓ 2 v) * Uᴴ)).trace := by
          congr 1
          calc U * (NormedSpace.exp (H) *
                  NormedSpace.exp (spinField ℓ 2 v)) * Uᴴ
              = (U * NormedSpace.exp (H)) *
                  NormedSpace.exp (spinField ℓ 2 v) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = (NormedSpace.exp (H) * U) *
                  NormedSpace.exp (spinField ℓ 2 v) * Uᴴ := by rw [hE_comm.eq]
            _ = NormedSpace.exp (H) *
                  (U * NormedSpace.exp (spinField ℓ 2 v) * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp (H) *
            NormedSpace.exp (spinField ℓ 1 v)).trace := by
          rw [exp_conj_unitary_aux hUU hU'U, hU_field]
  rw [htrace_rot]
  have hst := slot_trace ℓ c hc H hK Nat.one_pos
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => [(1, v)])
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, List.map_cons,
    List.map_nil, mul_one, Complex.ofReal_one, one_smul, Fin.sum_univ_one] at hst
  rw [hst]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : X => (v x).re)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun x _ => hv x
  have hm_le : ∀ x : X, m ≤ (v x).re := fun x =>
    Finset.inf'_le (fun x : X => (v x).re) (Finset.mem_univ x)
  rw [slotField_eq]
  simp only [slotSpin_one_eq_rot]
  exact trace_one_field' (preserves_slots ℓ c) hm_pos fun i => hm_le i.1

private lemma site_fields_core' {X : Type} [Fintype X] [Nonempty X] [inst : DecidableEq X] (ℓ : ℕ) (H : Observable X ℓ)
    (hcomm : ∀ a, Commute H (totalSpin ℓ a)) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0)
    (hK : H = ∑ x : X, ∑ y : X, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) (v : X → ℂ)
    (hv : ∀ x, 0 < (v x).re) :
    (NormedSpace.exp H * NormedSpace.exp (spinField ℓ 2 v)).trace ≠ 0 := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact site_fields_core ℓ H hcomm c hc hK v hv

/-- **Different fields at the sites.** -/
theorem site_fields_ne_zero : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (β : ℝ), 0 < β →
    ∀ v : TorusSite (k + 1) L → ℂ, (∀ x, 0 < (v x).re) →
      (NormedSpace.exp (-(β : ℂ) • torusHamiltonian C L) *
        NormedSpace.exp (spinField C.S_twice 2 v)).trace ≠ 0 := by
  refine Filter.eventually_atTop.2 ⟨C.range + 1, fun L hL => ?_⟩
  intro _ β hβ v hv
  have hLr : C.range < L := by omega
  haveI : Nonempty (TorusSite (k + 1) L) := ⟨fun _ => 0⟩
  exact site_fields_core' C.S_twice (-(β : ℂ) • torusHamiltonian C L)
    (fun a => ((torus_invariant C L).2 a).smul_left _) (Main.torusWeight C β L)
    (Main.torusWeight_self_aux C hLr) (Main.torusHamiltonian_eq_aux C hβ L) v hv

private lemma strip_core {X : Type} [Fintype X] (ℓ : ℕ) (H : Observable X ℓ)
    (hcomm : ∀ a, Commute H (totalSpin ℓ a)) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0)
    (hK : H = ∑ x : X, ∑ y : X, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (ζ : ℂ) (hζ : |ζ.im| < 1 / 4) :
      (NormedSpace.exp H * NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2) *
        NormedSpace.exp ((b * ζ) • ∑ x : X, (f x : ℂ) • atSite x (spinMatrix ℓ 0)) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2)).trace ≠ 0 := by
  let v₁ : X → ℂ := fun _ => (b / 2 : ℂ)
  let v₂ : X → ℂ := fun x => (b : ℂ) * ζ * (f x : ℂ)
  have htot : (b / 2 : ℂ) • totalSpin ℓ 2 = spinField ℓ 2 v₁ := by
    simp only [totalSpin, spinField, v₁, Finset.smul_sum]
  have hwt : (b * ζ) • (∑ x : X, (f x : ℂ) • atSite x (spinMatrix ℓ 0)) = spinField ℓ 0 v₂ := by
    simp only [spinField, v₂, Finset.smul_sum, smul_smul]
  rw [htot, hwt]
  obtain ⟨U, hUU, hU'U, hU_spin, hU_comm⟩ := exists_axes X ℓ
  have hE_comm : Commute (NormedSpace.exp H) U := matrix_commute_exp_left_aux (hU_comm H hcomm)
  have hU_f1 : U * spinField ℓ 2 v₁ * Uᴴ = spinField ℓ 1 v₁ :=
    conj_spinField (fun x => hU_spin x 1) v₁
  have hU_f2 : U * spinField ℓ 0 v₂ * Uᴴ = spinField ℓ 2 v₂ :=
    conj_spinField (fun x => hU_spin x 2) v₂
  let E := NormedSpace.exp (H)
  have htrace_rot :
      (E * NormedSpace.exp (spinField ℓ 2 v₁) * NormedSpace.exp (spinField ℓ 0 v₂) *
        NormedSpace.exp (spinField ℓ 2 v₁)).trace =
      (E * (NormedSpace.exp (spinField ℓ 1 v₁) *
        (NormedSpace.exp (spinField ℓ 2 v₂) * NormedSpace.exp (spinField ℓ 1 v₁)))).trace := by
    calc (E * NormedSpace.exp (spinField ℓ 2 v₁) * NormedSpace.exp (spinField ℓ 0 v₂) *
            NormedSpace.exp (spinField ℓ 2 v₁)).trace
        = ((Uᴴ * U) * (E * NormedSpace.exp (spinField ℓ 2 v₁) * NormedSpace.exp (spinField ℓ 0 v₂) *
            NormedSpace.exp (spinField ℓ 2 v₁))).trace := by rw [hU'U, Matrix.one_mul]
      _ = (U * (E * NormedSpace.exp (spinField ℓ 2 v₁) * NormedSpace.exp (spinField ℓ 0 v₂) *
            NormedSpace.exp (spinField ℓ 2 v₁)) * Uᴴ).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
      _ = (E * ((U * NormedSpace.exp (spinField ℓ 2 v₁) * Uᴴ) *
            ((U * NormedSpace.exp (spinField ℓ 0 v₂) * Uᴴ) *
              (U * NormedSpace.exp (spinField ℓ 2 v₁) * Uᴴ)))).trace := by
          congr 1
          calc U * (E * NormedSpace.exp (spinField ℓ 2 v₁) * NormedSpace.exp (spinField ℓ 0 v₂) *
                  NormedSpace.exp (spinField ℓ 2 v₁)) * Uᴴ
              = (U * E) * NormedSpace.exp (spinField ℓ 2 v₁) * 1 *
                  NormedSpace.exp (spinField ℓ 0 v₂) * 1 *
                  NormedSpace.exp (spinField ℓ 2 v₁) * Uᴴ := by
                simp only [Matrix.mul_assoc, Matrix.mul_one]
            _ = (E * U) * NormedSpace.exp (spinField ℓ 2 v₁) * (Uᴴ * U) *
                  NormedSpace.exp (spinField ℓ 0 v₂) * (Uᴴ * U) *
                  NormedSpace.exp (spinField ℓ 2 v₁) * Uᴴ := by
                rw [hE_comm.eq, hU'U]
            _ = E * ((U * NormedSpace.exp (spinField ℓ 2 v₁) * Uᴴ) *
                  ((U * NormedSpace.exp (spinField ℓ 0 v₂) * Uᴴ) *
                    (U * NormedSpace.exp (spinField ℓ 2 v₁) * Uᴴ))) := by
                simp only [Matrix.mul_assoc]
      _ = (E * (NormedSpace.exp (spinField ℓ 1 v₁) *
            (NormedSpace.exp (spinField ℓ 2 v₂) * NormedSpace.exp (spinField ℓ 1 v₁)))).trace := by
          rw [exp_conj_unitary_aux hUU hU'U, exp_conj_unitary_aux hUU hU'U, hU_f1, hU_f2]
  change (E * NormedSpace.exp (spinField ℓ 2 v₁) * NormedSpace.exp (spinField ℓ 0 v₂) *
    NormedSpace.exp (spinField ℓ 2 v₁)).trace ≠ 0
  rw [htrace_rot]
  have hst := slot_trace ℓ c hc H hK Nat.one_pos
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => [(1, v₁), (2, v₂), (1, v₁)])
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, List.map_cons,
    List.map_nil, mul_one, Complex.ofReal_one, one_smul, Fin.sum_univ_one] at hst
  rw [hst]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  have hb2_pos : 0 < ((b / 2 : ℂ)).re := by
    rw [show (b / 2 : ℂ) = ((b / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    linarith
  rw [slotField_eq, slotField_eq]
  simp only [slotSpin_one_eq_rot, v₁, v₂]
  exact trace_three_fields' (preserves_slots ℓ c) hb2_pos
    (fun i : X × Fin ℓ => (b : ℂ) * ζ * (f i.1 : ℂ)) fun i p hp => cone_strip_step hb hb1 (hf i.1) hζ hp

private lemma strip_core' {X : Type} [Fintype X] [inst : DecidableEq X] (ℓ : ℕ) (H : Observable X ℓ)
    (hcomm : ∀ a, Commute H (totalSpin ℓ a)) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0)
    (hK : H = ∑ x : X, ∑ y : X, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (ζ : ℂ) (hζ : |ζ.im| < 1 / 4) :
      (NormedSpace.exp H * NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2) *
        NormedSpace.exp ((b * ζ) • ∑ x : X, (f x : ℂ) • atSite x (spinMatrix ℓ 0)) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin ℓ 2)).trace ≠ 0 := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact strip_core ℓ H hcomm c hc hK hb hb1 f hf ζ hζ

/-- **A transverse field with a parameter in a strip.** The width of the strip does not depend on the
field `b`. -/
theorem strip_ne_zero : ∃ a₀ > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (β b : ℝ), 0 < β → 0 < b → b ≤ 1 →
    ∀ f : TorusSite (k + 1) L → ℝ, (∀ x, |f x| ≤ 1) → ∀ ζ : ℂ, |ζ.im| < a₀ →
      (NormedSpace.exp (-(β : ℂ) • torusHamiltonian C L) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin C.S_twice 2) *
        NormedSpace.exp ((b * ζ) • weightedSpin C.S_twice L 0 f) *
        NormedSpace.exp ((b / 2 : ℂ) • totalSpin C.S_twice 2)).trace ≠ 0 := by
  refine ⟨1 / 4, by norm_num, Filter.eventually_atTop.2 ⟨C.range + 1, fun L hL => ?_⟩⟩
  intro _ β b hβ hb hb1 f hf ζ hζ
  have hLr : C.range < L := by omega
  exact strip_core' C.S_twice (-(β : ℂ) • torusHamiltonian C L)
    (fun a => ((torus_invariant C L).2 a).smul_left _) (Main.torusWeight C β L)
    (Main.torusWeight_self_aux C hLr) (Main.torusHamiltonian_eq_aux C hβ L) hb hb1 f hf ζ hζ

/-- The mean of the third spin component is the same at every site of the torus. -/
private lemma site_mean_eq {L : ℕ} [NeZero L] (β h : ℝ) (x y : TorusSite (k + 1) L) :
    gibbsExpectation (torusHamiltonian C L) β h (atSite x (spinMatrix C.S_twice 2)) =
      gibbsExpectation (torusHamiltonian C L) β h (atSite y (spinMatrix C.S_twice 2)) := by
  have h1 := Variance.gibbs_conj' (shiftMat_mul_conjTranspose C.S_twice (y - x))
    (conjTranspose_mul_shiftMat C.S_twice (y - x)) (shiftMat_conj_torusHamiltonian C (y - x))
    (shiftMat_conj_totalSpin C.S_twice (y - x) 2) β h (atSite x (spinMatrix C.S_twice 2))
  rw [shiftMat_conj_atSite, add_sub_cancel] at h1
  exact h1.symm

/-- **The longitudinal variance**, (9.11). The function `g` has mean zero and lives on `A`. -/
theorem longitudinal_variance : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (β h : ℝ), 0 < β →
    0 < h → ∀ (g : TorusSite (k + 1) L → ℝ) (A : Finset (TorusSite (k + 1) L)), (∀ x, |g x| ≤ 1) →
      (∀ x, x ∉ A → g x = 0) → ∑ x, g x = 0 →
      gibbsExpectation (torusHamiltonian C L) β h
        (weightedSpin C.S_twice L 2 g * weightedSpin C.S_twice L 2 g) ≤ K * A.card / (β * h) := by
  refine ⟨32 * (C.S_twice : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) C.S_twice], ?_⟩
  filter_upwards [site_fields_ne_zero C] with L hsite
  intro _ β h hβ hh g A hg hgA hg0
  haveI : Nonempty (TorusSite (k + 1) L) := ⟨fun _ => 0⟩
  exact Variance.longitudinal_core' (torus_invariant C L).1 ((torus_invariant C L).2 2) hβ hh
    (hsite β hβ) (site_mean_eq C β h) hg hgA hg0

end HeisenbergDyson.Torus
