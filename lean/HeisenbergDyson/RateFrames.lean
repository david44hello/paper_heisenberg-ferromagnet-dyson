-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.FirstOrder
import HeisenbergDyson.FaceAverage
import HeisenbergDyson.SpinFrame
import OAI.MathematicalPhysics.Heisenberg.SpinCubeAverage

/-!
# The rate function in rotated axes, and averages in states with the largest mean spin

The rate function does not change when the three spin components are replaced by an orthonormal frame,
because the torus traces do not change.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Entropy

namespace HeisenbergDyson.RateFrames

variable {d ℓ : ℕ}

open private placed_sum placed_atSite placed_mul from HeisenbergDyson.SiteEnergy
open private atSite_smul atSite_sum exp_conj_unitary from HeisenbergDyson.SpinRotation
open private card_corner clm_add clm_smul from HeisenbergDyson.ErgodicAverage

/-! ### A mixture of the spin components as a quasi-local observable -/

/-- The mixture of the spin components at the site `x` with the coefficients `r`. -/
def mixAt (d ℓ : ℕ) (r : Fin 3 → ℝ) (x : Fin d → ℤ) : QuasiLocal d ℓ :=
  (r 0 : ℂ) • spinX d ℓ x + (r 1 : ℂ) • spinY d ℓ x + (r 2 : ℂ) • spinZ d ℓ x

set_option synthInstance.maxHeartbeats 400000 in
lemma translation_mixAt (r : Fin 3 → ℝ) (x y : Fin d → ℤ) :
    translation d ℓ y (mixAt d ℓ r x) = mixAt d ℓ r (y + x) := by
  simp only [mixAt, map_add, map_smul, translation_spinX, translation_spinY, translation_spinZ]

lemma loc_mixSpin {Λ : Finset (Fin d → ℤ)} (x : Λ) (r : Fin 3 → ℝ) :
    loc Λ (atSite x (mixSpin ℓ r)) = mixAt d ℓ r x.val := by
  rw [mixSpin, atSite_sum, map_sum, Fin.sum_univ_three, atSite_smul, atSite_smul, atSite_smul,
    map_smul, map_smul, map_smul, (loc_spin x).1, (loc_spin x).2.1, (loc_spin x).2.2, mixAt]

lemma mixSpin_hermitian (r : Fin 3 → ℝ) : (mixSpin ℓ r).IsHermitian := by
  unfold mixSpin Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun c _ =>
    (FirstOrder.coe_smul_hermitian (r c) (FirstOrder.spinMatrix_isHermitian ℓ c)).eq

lemma star_mixAt (r : Fin 3 → ℝ) (x : Fin d → ℤ) : star (mixAt d ℓ r x) = mixAt d ℓ r x := by
  have h := loc_mixSpin (ℓ := ℓ) (⟨x, Finset.mem_singleton_self x⟩ : ({x} : Finset (Fin d → ℤ))) r
  change _ = mixAt d ℓ r x at h
  rw [← h, ← map_star]
  congr 1
  exact (FirstOrder.atSite_isHermitian _ (mixSpin_hermitian r)).eq

lemma mean_mixAt (ω : State d ℓ) (r : Fin 3 → ℝ) :
    ω.functional (mixAt d ℓ r 0) = ((∑ c, r c * stateSpin ω c : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, mixAt, clm_add, clm_add, clm_smul, clm_smul, clm_smul, Fin.sum_univ_three]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    simp [stateSpin]
  · rw [Complex.ofReal_im]
    exact state_selfAdjoint_im ω (star_mixAt r 0)

/-! ### Sums over cubes -/

/-- The sum of the one-site matrix `M` over the cube `{0, ..., n}^d`, on a larger cube. -/
def frameSum (d ℓ n W : ℕ) (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) : Observable (corner d W) ℓ :=
  ∑ x : corner d W, if x.1 ∈ corner d n then atSite x M else 0

lemma corner_mono {n W : ℕ} (h : n ≤ W) : corner d n ⊆ corner d W := by
  intro x hx
  simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  exact fun j => ⟨(hx j).1, (hx j).2.trans (Nat.cast_le.mpr h)⟩

lemma loc_frameSum {n W : ℕ} (h : n ≤ W) (r : Fin 3 → ℝ) :
    loc (corner d W) (frameSum d ℓ n W (mixSpin ℓ r)) =
      ((((n : ℝ) + 1) ^ d : ℝ) : ℂ) • boxAverage n (mixAt d ℓ r 0) := by
  have h1 : loc (corner d W) (frameSum d ℓ n W (mixSpin ℓ r)) = ∑ y ∈ corner d n, mixAt d ℓ r y := by
    unfold frameSum
    rw [map_sum]
    have hterm : ∀ x : corner d W, loc (corner d W) (if x.1 ∈ corner d n then
        atSite x (mixSpin ℓ r) else 0) = if x.1 ∈ corner d n then mixAt d ℓ r x.1 else 0 := by
      intro x
      split_ifs
      · exact loc_mixSpin x r
      · exact map_zero _
    simp_rw [hterm]
    rw [Finset.sum_coe_sort (corner d W) (fun y => if y ∈ corner d n then mixAt d ℓ r y else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr (corner_mono h)]
  have h2 : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have h3 : ((((n : ℝ) + 1) ^ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have h4 : ((((n : ℝ) + 1) ^ d)⁻¹ : ℂ) = ((((n : ℝ) + 1) ^ d : ℝ) : ℂ)⁻¹ := by push_cast; rfl
  rw [h1, boxAverage, h4, smul_smul, mul_inv_cancel₀ h3, one_smul]
  exact Finset.sum_congr rfl fun y _ => by rw [translation_mixAt, add_zero]

/-- The mean square of the average over a cube. -/
def meanSq (ω : State d ℓ) (r : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  (ω.functional (boxAverage n (mixAt d ℓ r 0) * boxAverage n (mixAt d ℓ r 0))).re

lemma energy_frameSum_sq {n W : ℕ} (h : n ≤ W) (r : Fin 3 → ℝ) (ω : State d ℓ) :
    energy (frameSum d ℓ n W (mixSpin ℓ r) ^ 2) ω = (((n : ℝ) + 1) ^ d) ^ 2 * meanSq ω r n := by
  rw [energy, map_pow, loc_frameSum h, sq, smul_mul_smul_comm, clm_smul, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, meanSq, sq]

lemma energy_frameSum_zero (W : ℕ) (r : Fin 3 → ℝ) (ω : State d ℓ) :
    energy (frameSum d ℓ 0 W (mixSpin ℓ r)) ω = ∑ c, r c * stateSpin ω c := by
  have h0 : corner d 0 = {0} := by
    ext x
    simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_zero, Finset.mem_singleton]
    exact ⟨fun hx => funext fun j => le_antisymm (hx j).2 (hx j).1, by rintro rfl j; simp⟩
  have h1 : boxAverage 0 (mixAt d ℓ r 0) = mixAt d ℓ r 0 := by
    rw [boxAverage, h0, Finset.sum_singleton, translation_mixAt, add_zero]
    simp
  rw [energy, loc_frameSum (Nat.zero_le W), h1, clm_smul, mean_mixAt]
  simp

lemma meanSq_tendsto {ω : State d ℓ} {r : Fin 3 → ℝ}
    (h : Tendsto (fun n => ω.functional (boxAverage n (mixAt d ℓ r 0) * boxAverage n (mixAt d ℓ r 0)))
      atTop (𝓝 (ω.functional (mixAt d ℓ r 0) ^ 2))) :
    Tendsto (meanSq ω r) atTop (𝓝 ((∑ c, r c * stateSpin ω c) ^ 2)) := by
  have h1 := (Complex.continuous_re.tendsto _).comp h
  rw [mean_mixAt, ← Complex.ofReal_pow, Complex.ofReal_re] at h1
  exact h1

/-! ### The observable of the rate function in a frame -/

/-- The observable of the rate function with the spin components replaced by the frame `R`. -/
def frameObs (d ℓ b W : ℕ) (D x : ℝ) (M : Fin 3 → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    Observable (corner d W) ℓ :=
  ((-((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℝ) : ℂ) • frameSum d ℓ b W (M 1) ^ 2 -
    ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (frameSum d ℓ W W (M 0) ^ 2 + frameSum d ℓ W W (M 2) ^ 2) +
      (x : ℂ) • frameSum d ℓ 0 W (M 1)

lemma rateObs_eq_frameObs (b W : ℕ) (D x : ℝ) :
    rateObs d ℓ b W D x = frameObs d ℓ b W D x (spinMatrix ℓ) := rfl

lemma energy_sub' {Δ : Finset (Fin d → ℤ)} (A B : Observable Δ ℓ) (ω : State d ℓ) :
    energy (A - B) ω = energy A ω - energy B ω := by
  have h := FirstOrder.energy_add (A - B) B ω
  rw [sub_add_cancel] at h
  linarith

open private energy_smul_real from HeisenbergDyson.FirstOrder in
lemma energy_frameObs {b W : ℕ} (hbW : b ≤ W) (D x : ℝ) (R : Fin 3 → Fin 3 → ℝ) (ω : State d ℓ) :
    energy (frameObs d ℓ b W D x fun a => mixSpin ℓ (R a)) ω =
      -meanSq ω (R 1) b - D * (meanSq ω (R 0) W + meanSq ω (R 2) W) + x * ∑ c, R 1 c * stateSpin ω c := by
  have hb : (((b : ℝ) + 1) ^ d) ^ 2 ≠ 0 := by positivity
  have hW : (((W : ℝ) + 1) ^ d) ^ 2 ≠ 0 := by positivity
  unfold frameObs
  rw [FirstOrder.energy_add, energy_sub', energy_smul_real, energy_smul_real, FirstOrder.energy_add,
    energy_smul_real, energy_frameSum_sq hbW, energy_frameSum_sq le_rfl, energy_frameSum_sq le_rfl,
    energy_frameSum_zero]
  field_simp

/-! ### The traces do not see the frame -/

section Trace
variable {X : Type} [Fintype X]

lemma placed_sub' {Y : Type} [Fintype Y] (f : Y → X) (A B : Observable Y ℓ) :
    placed f (A - B) = placed f A - placed f B := by
  ext σ τ
  simp only [placed, Matrix.sub_apply]
  split_ifs <;> simp

lemma placed_mul' {Y : Type} [Fintype Y] [inst : DecidableEq Y] {f : Y → X}
    (hf : Function.Injective f) (A B : Observable Y ℓ) :
    placed f (A * B) = placed f A * placed f B := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact placed_mul hf A B

lemma placed_frameSum {n W : ℕ} {f : corner d W → X} (hf : Function.Injective f)
    (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) : placed f (frameSum d ℓ n W M) =
      ∑ y : corner d W, if y.1 ∈ corner d n then atSite (f y) M else 0 := by
  unfold frameSum
  rw [placed_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact placed_atSite hf y M
  · ext σ τ
    simp [placed]

/-- Conjugation with a unitary matrix. -/
def conjHom {U : Observable X ℓ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) :
    Observable X ℓ →ₐ[ℂ] Observable X ℓ :=
  AlgHom.ofLinearMap
    { toFun := fun A => U * A * Uᴴ
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by
        rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (by change U * 1 * Uᴴ = 1; rw [mul_one, h1])
    (fun A B => by
      change U * (A * B) * Uᴴ = U * A * Uᴴ * (U * B * Uᴴ)
      calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [h2, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc])

lemma conjHom_apply {U : Observable X ℓ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (A : Observable X ℓ) :
    conjHom h1 h2 A = U * A * Uᴴ := rfl

lemma conj_frameSum {U : Observable X ℓ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
    {M M' : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ} (hM : ∀ x : X, U * atSite x M * Uᴴ = atSite x M')
    {n W : ℕ} {f : corner d W → X} (hf : Function.Injective f) :
    conjHom h1 h2 (placed f (frameSum d ℓ n W M)) = placed f (frameSum d ℓ n W M') := by
  rw [placed_frameSum hf, placed_frameSum hf, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact hM (f y)
  · exact map_zero _

lemma conj_frameObs {U : Observable X ℓ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
    {M M' : Fin 3 → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ}
    (hM : ∀ (x : X) a, U * atSite x (M a) * Uᴴ = atSite x (M' a)) {b W : ℕ} (D x : ℝ)
    {f : corner d W → X} (hf : Function.Injective f) :
    conjHom h1 h2 (placed f (frameObs d ℓ b W D x M)) = placed f (frameObs d ℓ b W D x M') := by
  unfold frameObs
  simp only [FirstOrder.placed_add', placed_sub', FirstOrder.placed_smul', sq, placed_mul' hf, map_add,
    map_sub, map_smul, map_mul, conj_frameSum h1 h2 (fun y => hM y _) hf]

lemma logTr_conj {ι : Type} [Fintype ι] [DecidableEq ι] {U A : Matrix ι ι ℂ} (h1 : U * Uᴴ = 1)
    (h2 : Uᴴ * U = 1) : logTr (U * A * Uᴴ) = logTr A := by
  rw [logTr_eq, logTr_eq, ← exp_conj_unitary h1 h2, Matrix.trace_mul_comm, ← mul_assoc, h2, one_mul]

/-- The logarithm of the trace is the same for the spin components and for a frame. -/
lemma logTr_frame {ι : Type} [Fintype ι] {H : Observable X ℓ} (hH : ∀ a, Commute H (totalSpin ℓ a))
    {R : Fin 3 → Fin 3 → ℝ} (hR : ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ x a, U * atSite x (spinMatrix ℓ a) * Uᴴ = atSite x (mixSpin ℓ (R a))) ∧
      ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U)
    {b W : ℕ} (D x : ℝ) {f : ι → corner d W → X} (hf : ∀ i, Function.Injective (f i)) (t : ℂ) :
    logTr (H + t • ∑ i, placed (f i) (frameObs d ℓ b W D x fun a => mixSpin ℓ (R a))) =
      logTr (H + t • ∑ i, placed (f i) (rateObs d ℓ b W D x)) := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hR
  rw [← logTr_conj (A := H + t • ∑ i, placed (f i) (rateObs d ℓ b W D x)) h1 h2]
  congr 1
  rw [← conjHom_apply h1 h2, map_add, map_smul, map_sum]
  congr 1
  · rw [conjHom_apply, ← (h4 H hH).eq, mul_assoc, h1, mul_one]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rateObs_eq_frameObs]
    exact (conj_frameObs h1 h2 h3 D x (hf i)).symm

lemma logTr_frame' {ι : Type} [Fintype ι] [inst : DecidableEq X] {H : Observable X ℓ}
    (hH : ∀ a, Commute H (totalSpin ℓ a)) {R : Fin 3 → Fin 3 → ℝ}
    (hR : ∀ (Y : Type) [Fintype Y], ∃ U : Observable Y ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ x a, U * atSite x (spinMatrix ℓ a) * Uᴴ = atSite x (mixSpin ℓ (R a))) ∧
      ∀ G : Observable Y ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U)
    {b W : ℕ} (D x : ℝ) {f : ι → corner d W → X} (hf : ∀ i, Function.Injective (f i)) (t : ℂ) :
    logTr (H + t • ∑ i, placed (f i) (frameObs d ℓ b W D x fun a => mixSpin ℓ (R a))) =
      logTr (H + t • ∑ i, placed (f i) (rateObs d ℓ b W D x)) := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact logTr_frame hH (hR X) D x hf t

end Trace

/-! ### The rate in a frame -/

lemma frameSum_hermitian (n W : ℕ) (r : Fin 3 → ℝ) : (frameSum d ℓ n W (mixSpin ℓ r)).IsHermitian := by
  unfold frameSum Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact (FirstOrder.atSite_isHermitian x (mixSpin_hermitian r)).eq
  · exact Matrix.conjTranspose_zero

lemma sq_hermitian {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A ^ 2).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [sq, Matrix.conjTranspose_mul, hA.eq]

lemma frameObs_hermitian (b W : ℕ) (D x : ℝ) (R : Fin 3 → Fin 3 → ℝ) :
    (frameObs d ℓ b W D x fun a => mixSpin ℓ (R a)).IsHermitian := by
  unfold frameObs
  exact ((FirstOrder.coe_smul_hermitian _ (sq_hermitian (frameSum_hermitian b W (R 1)))).sub
    (FirstOrder.coe_smul_hermitian _ ((sq_hermitian (frameSum_hermitian W W (R 0))).add
      (sq_hermitian (frameSum_hermitian W W (R 2)))))).add
    (FirstOrder.coe_smul_hermitian _ (frameSum_hermitian 0 W (R 1)))

lemma torus_frame (C : FiniteRangeCoupling d) (β : ℝ) {R : Fin 3 → Fin 3 → ℝ}
    (hR : ∀ (Y : Type) [Fintype Y], ∃ U : Observable Y C.S_twice, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ x a, U * atSite x (spinMatrix C.S_twice a) * Uᴴ = atSite x (mixSpin C.S_twice (R a))) ∧
      ∀ G : Observable Y C.S_twice, (∀ a, Commute G (totalSpin C.S_twice a)) → Commute G U)
    {b W n : ℕ} (D x : ℝ) {c : ℤ} (hc : corner d W ⊆ boxAt d c (evenSide n)) (t : ℂ) :
    logTr (FirstOrder.exponentAt C β n + t • torusSum (evenSide n)
        (frameObs d C.S_twice b W D x fun a => mixSpin C.S_twice (R a))) =
      logTr (FirstOrder.exponentAt C β n + t • torusSum (evenSide n) (rateObs d C.S_twice b W D x)) := by
  have hH : ∀ a, Commute (FirstOrder.exponentAt C β n) (totalSpin C.S_twice a) := fun a =>
    ((torus_invariant C (evenSide n)).2 a).smul_left _
  exact logTr_frame' (X := TorusSite d (evenSide n)) (ι := TorusSite d (evenSide n))
    (H := FirstOrder.exponentAt C β n) hH hR (b := b) (W := W) D x
    (f := fun y => onTorus (evenSide n) y) (fun y => FirstOrder.onTorus_inj hc y) t

open private widen_isHermitian energy_widen isEquilibrium_widen from HeisenbergDyson.FirstOrder in
/-- **The rate bounds the rotated observable** in every equilibrium state. -/
theorem frame_le_rate (C : FiniteRangeCoupling d) {β : ℝ} {b W : ℕ} {D : ℝ} {s : ℝ → ℝ}
    (hs : IsRate C β b W D s) {R : Fin 3 → Fin 3 → ℝ}
    (hR : ∀ (Y : Type) [Fintype Y], ∃ U : Observable Y C.S_twice, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ x a, U * atSite x (spinMatrix C.S_twice a) * Uᴴ = atSite x (mixSpin C.S_twice (R a))) ∧
      ∀ G : Observable Y C.S_twice, (∀ a, Commute G (totalSpin C.S_twice a)) → Commute G U)
    (x : ℝ) {ω : State d C.S_twice} (hω : IsEquilibrium (siteEnergy C β) ω) :
    energy (frameObs d C.S_twice b W D x fun a => mixSpin C.S_twice (R a)) ω ≤ s x := by
  have hd : 1 ≤ d := by have := C.hd; omega
  let Δ : Finset (Fin d → ℤ) := star0 C ∪ corner d W
  have h1 : star0 C ⊆ Δ := Finset.subset_union_left
  have h2 : corner d W ⊆ Δ := Finset.subset_union_right
  let e := widen h1 (siteEnergy C β)
  let a := widen h2 (rateObs d C.S_twice b W D x)
  let a' := widen h2 (frameObs d C.S_twice b W D x fun a => mixSpin C.S_twice (R a))
  have he : e.IsHermitian := widen_isHermitian h1 (siteEnergy_hermitian C β)
  have ha : a.IsHermitian := widen_isHermitian h2 (FirstOrder.rateObs_isHermitian _ _ _ _ _)
  have ha' : a'.IsHermitian := widen_isHermitian h2 (frameObs_hermitian _ _ _ _ _)
  choose P hP using fun t : ℝ => variational_principle hd
    (he.add (FirstOrder.coe_smul_hermitian t ha))
  obtain ⟨c, hc⟩ := FirstOrder.eventually_subset Δ
  have hsame : ∀ t : ℝ, Tendsto (fun n => torusLog n (e + (t : ℂ) • a')) atTop (𝓝 (P t)) := by
    intro t
    refine (hP t).1.congr' ?_
    filter_upwards [hc, FirstOrder.exponentAt_eq C β] with n hcn hEn
    have h3 : ∀ A : Observable (corner d W) C.S_twice,
        torusSum (evenSide n) (e + (t : ℂ) • widen h2 A) =
          FirstOrder.exponentAt C β n + (t : ℂ) • torusSum (evenSide n) A := fun A => by
      rw [FirstOrder.torusSum_add, FirstOrder.torusSum_smul, FirstOrder.torusSum_widen hcn,
        FirstOrder.torusSum_widen hcn, hEn]
    unfold torusLog
    rw [h3, h3, torus_frame C β hR D x (h2.trans hcn)]
  obtain ⟨ω₁, hω₁, -, hlim₁⟩ := tangent_formula hd he ha (P := P) fun t _ => (hP t).1
  obtain ⟨ω₂, -, hmax₂, hlim₂⟩ := tangent_formula hd he ha' (P := P) fun t _ => hsame t
  have h4 : energy a' ω₂ = energy a ω₁ := tendsto_nhds_unique hlim₂ hlim₁
  calc _ = energy a' ω := (energy_widen h2 _ ω).symm
    _ ≤ energy a' ω₂ := hmax₂ ω ((isEquilibrium_widen h1 _ ω).2 hω)
    _ = energy (rateObs d C.S_twice b W D x) ω₁ := by rw [h4, energy_widen]
    _ ≤ s x := (hs x).2 ω₁ ((isEquilibrium_widen h1 _ ω₁).1 hω₁)

/-- **The rate does not depend on the axes.** -/
theorem rate_lower_frame (C : FiniteRangeCoupling d) {β : ℝ} {ω : State d C.S_twice}
    (hω : IsEquilibrium (siteEnergy C β) ω) (he : IsErgodic ω) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ D : ℝ, 0 ≤ D → ∀ᶠ W : ℕ in atTop, ∀ s : ℝ → ℝ, IsRate C β b W D s →
      x * ‖stateSpin ω‖ - ‖stateSpin ω‖ ^ 2 - ε ≤ s x := by
  have hd : 1 ≤ d := by have := C.hd; omega
  set m := ‖stateSpin ω‖ with hm
  obtain ⟨R, hR1, hR2⟩ := exists_frame C.S_twice (fun c => stateSpin ω c) (norm_nonneg (stateSpin ω)) (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three])
  have hlim : ∀ a, Tendsto (meanSq ω (R a)) atTop (𝓝 ((if a = 1 then m else 0) ^ 2)) := fun a => by
    have h := meanSq_tendsto (ergodic_average hd he (star_mixAt (R a) 0))
    rwa [hR1 a] at h
  have h1 : Tendsto (meanSq ω (R 1)) atTop (𝓝 (m ^ 2)) := by simpa using hlim 1
  have h0 : Tendsto (meanSq ω (R 0)) atTop (𝓝 0) := by simpa using hlim 0
  have h2 : Tendsto (meanSq ω (R 2)) atTop (𝓝 0) := by simpa using hlim 2
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (h1.eventually (Iio_mem_nhds (by linarith : m ^ 2 < m ^ 2 + ε / 2)))
  refine ⟨b₀, fun b hb D _ => ?_⟩
  have hsum : Tendsto (fun W => D * (meanSq ω (R 0) W + meanSq ω (R 2) W)) atTop (𝓝 0) := by
    simpa using (h0.add h2).const_mul D
  filter_upwards [eventually_ge_atTop b, hsum.eventually (Iio_mem_nhds (half_pos hε))] with W hbW hW s hs
  have hle := frame_le_rate C hs hR2 x hω
  rw [energy_frameObs hbW, hR1 1, if_pos rfl] at hle
  have h3 : meanSq ω (R 1) b < m ^ 2 + ε / 2 := hb₀ b hb
  have h4 : D * (meanSq ω (R 0) W + meanSq ω (R 2) W) < ε / 2 := hW
  linarith

/-! ### States with the largest mean spin -/

lemma mixSpin_single (a : Fin 3) : mixSpin ℓ (Pi.single a 1) = spinMatrix ℓ a := by
  unfold mixSpin
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [Pi.single_eq_of_ne hc]
  · exact fun h => (h (Finset.mem_univ a)).elim

/-- **Averages in a state with the largest mean spin** have no fluctuations. -/
theorem average_of_max (C : FiniteRangeCoupling d) {β m : ℝ}
    (hmax : ∀ ω : State d C.S_twice, IsEquilibrium (siteEnergy C β) ω → ‖stateSpin ω‖ ≤ m)
    {ω : State d C.S_twice} (hω : IsEquilibrium (siteEnergy C β) ω)
    (hm : stateSpin ω = EuclideanSpace.single 1 m) (a : Fin 3) :
    Tendsto (fun n : ℕ => energy (coreSum C.S_twice n n a ^ 2) ω / (((n : ℝ) + 1) ^ d) ^ 2) atTop
      (𝓝 (stateSpin ω a ^ 2)) := by
  have hd : 1 ≤ d := by have := C.hd; omega
  have hspin : ∀ η : State d C.S_twice, ∀ c, stateSpin η c =
      (η.functional (mixAt d C.S_twice (Pi.single c 1) 0)).re := fun η c => by
    rw [mean_mixAt, Complex.ofReal_re, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      simp [Pi.single_eq_of_ne hc']
    · exact fun h => (h (Finset.mem_univ c)).elim
  have hsame : SameMean ω (mixAt d C.S_twice (Pi.single a 1) 0) := by
    intro ω₁ ω₂ hi₁ hi₂ s h0 h1 hs
    obtain ⟨hq₁, hq₂⟩ := (equilibrium_face hd hi₁ hi₂ h0 h1 hs).1 hω
    have hsum : ∀ c, stateSpin ω c = s * stateSpin ω₁ c + (1 - s) * stateSpin ω₂ c := fun c => by
      rw [hspin ω, hspin ω₁, hspin ω₂, mix_apply hs, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    have hb : ∀ η : State d C.S_twice, IsEquilibrium (siteEnergy C β) η → stateSpin η 1 ≤ m :=
      fun η hη => (le_abs_self _).trans ((EuclideanSpace.norm_eq (stateSpin η) ▸
        Real.abs_le_sqrt (by
          rw [Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (stateSpin η 0), sq_nonneg (stateSpin η 2)])).trans (hmax η hη))
    have h2 := hsum 1
    have h2' : stateSpin ω 1 = m := by rw [hm]; simp [EuclideanSpace.single]
    rw [h2'] at h2
    have h3 : stateSpin ω₁ 1 = m := by
      refine le_antisymm (hb ω₁ hq₁) ?_
      nlinarith [hb ω₂ hq₂, hb ω₁ hq₁]
    have h4 : stateSpin ω₁ 0 ^ 2 + stateSpin ω₁ 2 ^ 2 ≤ 0 := by
      have h5 := hmax ω₁ hq₁
      have h6 : ‖stateSpin ω₁‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h3] at h6
      linarith
    have h5 : stateSpin ω₁ a = stateSpin ω a := by
      rw [hm]
      have k0 : stateSpin ω₁ 0 = 0 := by nlinarith [sq_nonneg (stateSpin ω₁ 0), sq_nonneg (stateSpin ω₁ 2)]
      have k2 : stateSpin ω₁ 2 = 0 := by nlinarith [sq_nonneg (stateSpin ω₁ 0), sq_nonneg (stateSpin ω₁ 2)]
      fin_cases a
      · simpa [EuclideanSpace.single] using k0
      · simpa [EuclideanSpace.single] using h3
      · simpa [EuclideanSpace.single] using k2
    refine Complex.ext ?_ ?_
    · rw [← hspin, ← hspin, h5]
    · rw [state_selfAdjoint_im ω₁ (star_mixAt _ 0), state_selfAdjoint_im ω (star_mixAt _ 0)]
  have h := meanSq_tendsto (face_average hd hω.1 (star_mixAt (Pi.single a 1) 0) hsame)
  have h1 : ∑ c, (Pi.single a 1 : Fin 3 → ℝ) c * stateSpin ω c = stateSpin ω a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · exact fun h => (h (Finset.mem_univ a)).elim
  rw [h1] at h
  refine h.congr fun n => ?_
  have h2 : coreSum (d := d) C.S_twice n n a = frameSum d C.S_twice n n
      (mixSpin C.S_twice (Pi.single a 1)) := by rw [mixSpin_single]; rfl
  rw [h2, energy_frameSum_sq le_rfl, mul_div_cancel_left₀]
  positivity

end HeisenbergDyson.RateFrames
