-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.KilledReturn
public import HeisenbergDyson.TwoPoint

@[expose] public section

/-!
# The transverse two-point function on a mesh with switches

A block of switches kills the hole walk with a positive probability in every period, for all pins that
contain the times outside `I`. So the determinants of the period matrices do not vanish.
-/

noncomputable section
open scoped Classical BigOperators
open OAI OAI.Heisenberg OAI.Heisenberg.Serial OAI.Heisenberg.Schedule OAI.Heisenberg.MeshPair
  OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Field

variable {V : Type} [Fintype V] {N : ℕ}

/-- **The determinant over one period does not vanish.** -/
theorem det_ne_zero_of_switches (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (P : Set (Fin (N + 1) × V)) (I : Set V)
    (hP : ∀ z, z.2 ∉ I → z ∈ P) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hsw : Torus.Switches I N a b p θ) (t : Fin (N + 1)) (c : Fin (N + 1) → Bool) :
    (1 - prefixMatrix (fun l => exposedStep (finRotate (N + 1)) a b c P I p (run t l))
      (N + 1)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  set U := prefixMatrix (fun l => exposedStep (finRotate (N + 1)) a b c P I p (run t l)) (N + 1)
    with hU
  have hfix (j : V) : ∑ k, U j k * v k = v j := by
    have := congrFun hv0 j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have hturn : finRotate (N + 1) (run t N) = t := by
    rw [← run_succ, run]
    simp
  have hrow (j : V)
      (hj : j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t ∩ I) (k : V) :
      U j k = 0 := by
    have hk (D : Set V) (σ : Equiv.Perm V) (w : V) : killedBetween D
        (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t ∩ I) σ j w = 0 :=
      ite_eq_right fun h' => hj h'.2.1
    rw [hU, prefixMatrix, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    have : exposedStep (finRotate (N + 1)) a b c P I p (run t N) j w = 0 := by
      simp only [exposedStep, hturn, residualBetween]
      split_ifs
      · exact hk _ _ _
      · exact hk _ _ _
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hk, hk]
        simp
    rw [this, zero_mul]
  have hen := Torus.switch_energy N a b p hp P I hP θ ⟨hθ.le, hθ1⟩ hsw t c v fun j hj => by
    rw [← hfix j]
    exact Finset.sum_eq_zero fun k _ => by rw [hrow j hj k, zero_mul]
  rw [← prefix_product (fun l => exposedStep (finRotate (N + 1)) a b c P I p (run t l)), ← hU] at hen
  have h0 : Hitting.energy U v = 0 := by
    unfold Hitting.energy
    exact Finset.sum_eq_zero fun j _ => by rw [hfix j, sub_self, mul_zero]
  have hsq : ∑ j, v j ^ 2 ≤ 0 := by
    have h1 : θ / 2 * ∑ j, v j ^ 2 ≤ 0 := h0 ▸ hen
    by_contra! hpos
    linarith [mul_pos (half_pos hθ) hpos]
  apply hv
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (v k)).mp
    (le_antisymm hsq (Finset.sum_nonneg fun k _ => sq_nonneg (v k))) j (Finset.mem_univ j)
  simpa using this

/-- **The transverse two-point function** on a mesh with a block of switches. -/
theorem flip_green_switches (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hsw : Torus.Switches I N a b p θ) (t₀ : Fin (N + 1)) {i j : V} (hi : i ∈ I) (hj : j ∈ I)
    (hij : i ≠ j) :
    ∑ c, Bernoulli.weight p c * flipSum (picture a b c) t₀ (outer I) i j =
      layerPartition (finRotate (N + 1)) a b (outer I) p *
        ∑ base, layerMass (finRotate (N + 1)) a b (outer I) p base *
          (green a b p I t₀ base i j + green a b p I t₀ base j i) := by
  refine flip_green_pins a b p hp I t₀ (fun base => ?_) hi hj hij
  have h := det_ne_zero_of_switches a b p hp (pins I t₀ i {j}) I (fun z hz => Or.inl hz) hθ hθ1 hsw
    t₀ base
  have hrun (l : ℕ) : (finRotate (N + 1) ^ l) t₀ = run t₀ l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, run_succ]
  simpa only [periodMatrix, hrun] using h

end HeisenbergDyson.Field
