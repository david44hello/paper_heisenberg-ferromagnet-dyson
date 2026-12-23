-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.RateFrames
import HeisenbergDyson.TorusLimit

/-!
# The torus pressure with a field in any direction

The logarithm of `Tr exp (-β H + t u · M)` per site tends to `β p(β, t / β)` for every unit vector `u`.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Entropy

namespace HeisenbergDyson.RateFrames

variable {d : ℕ}

open private placed_sum placed_atSite from HeisenbergDyson.SiteEnergy

/-- The component `u · S` of the spin at the origin. -/
def spinFieldObs (C : FiniteRangeCoupling d) (u : EuclideanSpace ℝ (Fin 3)) :
    Observable (star0 C) C.S_twice :=
  ∑ a : Fin 3, (u a : ℂ) • atSite (⟨0, Finset.mem_insert_self _ _⟩ : star0 C) (spinMatrix C.S_twice a)

lemma torusSum_spinFieldObs (C : FiniteRangeCoupling d) (u : EuclideanSpace ℝ (Fin 3)) {L : ℕ}
    [NeZero L] {c : ℤ} (hc : star0 C ⊆ boxAt d c L) :
    torusSum L (spinFieldObs C u) = spinAlong (TorusSite d L) C.S_twice u := by
  have h1 : ∀ x : TorusSite d L, placed (onTorus L x) (spinFieldObs C u) =
      ∑ a : Fin 3, (u a : ℂ) • atSite x (spinMatrix C.S_twice a) := fun x => by
    unfold spinFieldObs
    rw [placed_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [FirstOrder.placed_smul', placed_atSite (FirstOrder.onTorus_inj hc x)]
    congr 2
    funext i
    simp [onTorus]
  unfold torusSum spinAlong totalSpin
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (Finset.smul_sum).symm

lemma logTr_turn {X : Type} [Fintype X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : ∀ a, Commute H (totalSpin ℓ a)) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (t : ℂ) :
    logTr (H + t • spinAlong X ℓ u) = logTr (H + t • totalSpin ℓ 2) := by
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_rotation (X := X) (ℓ := ℓ) u
  rw [← logTr_conj (A := H + t • spinAlong X ℓ u) h1 h2]
  congr 1
  rw [← conjHom_apply h1 h2, map_add, map_smul, conjHom_apply, conjHom_apply, h3, hu,
    Complex.ofReal_one, one_smul, ← (h4 H hH).eq, mul_assoc, h1, mul_one]

lemma logTr_turn' {X : Type} [Fintype X] [inst : DecidableEq X] {ℓ : ℕ} {H : Observable X ℓ}
    (hH : ∀ a, Commute H (totalSpin ℓ a)) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (t : ℂ) :
    logTr (H + t • spinAlong X ℓ u) = logTr (H + t • totalSpin ℓ 2) := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact logTr_turn hH hu t

lemma logTr_partition {X : Type} [Fintype X] {ℓ : ℕ} (H : Observable X ℓ) {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) : logTr (-(β : ℂ) • H + (t : ℂ) • totalSpin ℓ 2) =
      Real.log (partitionFunction H β ((t / β : ℝ) : ℂ)).re := by
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have h1 : -(β : ℂ) • (H - ((t / β : ℝ) : ℂ) • totalSpin ℓ 2) =
      -(β : ℂ) • H + (t : ℂ) • totalSpin ℓ 2 := by
    have h2 : -(β : ℂ) * ((t / β : ℝ) : ℂ) = -(t : ℂ) := by
      push_cast
      field_simp
    rw [smul_sub, smul_smul, h2, neg_smul (t : ℂ), sub_neg_eq_add]
  rw [partitionFunction, h1, logTr_eq]

lemma logTr_partition' {X : Type} [Fintype X] [inst : DecidableEq X] {ℓ : ℕ} (H : Observable X ℓ)
    {β : ℝ} (hβ : β ≠ 0) (t : ℝ) : logTr (-(β : ℂ) • H + (t : ℂ) • totalSpin ℓ 2) =
      Real.log (partitionFunction H β ((t / β : ℝ) : ℂ)).re := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact logTr_partition H hβ t

/-- The logarithm of the trace with a field in the third direction. -/
lemma logTr_third (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β) (t : ℝ) {n : ℕ}
    (hn : C.range < evenSide n) :
    logTr (FirstOrder.exponentAt C β n + (t : ℂ) • totalSpin C.S_twice 2) =
      -β * C.e₀ * evenVolume d n + t * (evenVolume d n * C.spin) +
        Real.log (LeeYang.realPoly C.S_twice (Main.torusWeight C β (evenSide n)) (Real.exp (-t))) := by
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have h1 : logTr (FirstOrder.exponentAt C β n + (t : ℂ) • totalSpin C.S_twice 2) =
      Real.log (torusPartition C n β ((t / β : ℝ) : ℂ)).re :=
    logTr_partition' (torusHamiltonian C (evenSide n)) hβ.ne' t
  have h2 := Main.torusPartition_eq C hβ n hn ((t / β : ℝ) : ℂ)
  have h3 : Complex.exp (-(β : ℂ) * ((t / β : ℝ) : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
  have h4 : Complex.exp (-(β : ℂ) * C.e₀ * evenVolume d n + β * ((t / β : ℝ) : ℂ) *
      (evenVolume d n * C.spin)) =
        ((Real.exp (-β * C.e₀ * evenVolume d n + t * (evenVolume d n * C.spin)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
  rw [h3, h4, LeeYang.partitionPoly_ofReal, ← Complex.ofReal_mul] at h2
  have hp : 0 < LeeYang.realPoly C.S_twice (Main.torusWeight C β (evenSide n)) (Real.exp (-t)) :=
    one_pos.trans_le (LeeYang.one_le_realPoly _ _ (Real.exp_pos _).le)
  rw [h1, h2, Complex.ofReal_re, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]

/-- **The torus pressure with a field in the direction `u`.** -/
theorem torusLog_spinField (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => torusLog n (siteEnergy C β + (t : ℂ) • spinFieldObs C u)) atTop
      (𝓝 (β * pressure C β (t / β))) := by
  have hz1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 := (Main.torus_siteLog_tendsto C hβ (Real.exp_pos (-t)) hz1).const_add
    (-β * C.e₀ + t * C.spin)
  have h2 : -β * C.e₀ + t * C.spin + Main.siteLog C β (Real.exp (-t)) = β * pressure C β (t / β) := by
    rw [Main.pressure_eq C hβ (div_nonneg ht hβ.le)]
    have h3 : Main.fugacity β (t / β) = Real.exp (-t) := by
      rw [Main.fugacity]
      congr 1
      field_simp
    rw [h3]
    field_simp
  rw [h2] at h1
  obtain ⟨c, hc⟩ := FirstOrder.eventually_subset (star0 C)
  refine h1.congr' ?_
  filter_upwards [hc, FirstOrder.exponentAt_eq C β, eventually_ge_atTop C.range] with n hcn hEn hn
  have hrange : C.range < evenSide n := by simp only [evenSide]; omega
  have hV := (FirstOrder.evenVolume_pos' d n).ne'
  have h4 : logTr (torusSum (evenSide n) (siteEnergy C β + (t : ℂ) • spinFieldObs C u)) =
      logTr (FirstOrder.exponentAt C β n + (t : ℂ) • totalSpin C.S_twice 2) := by
    rw [FirstOrder.torusSum_add, FirstOrder.torusSum_smul, torusSum_spinFieldObs C u hcn, ← hEn]
    exact logTr_turn' (fun a => ((torus_invariant C (evenSide n)).2 a).smul_left _) hu t
  rw [torusLog, h4, logTr_third C hβ t hrange]
  field_simp

end HeisenbergDyson.RateFrames
