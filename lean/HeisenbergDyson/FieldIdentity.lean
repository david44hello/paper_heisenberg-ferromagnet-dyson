-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import OAI.MathematicalPhysics.Heisenberg.CutContractions
import OAI.MathematicalPhysics.Heisenberg.PinnedColors
import HeisenbergFerromagnet.Loop.ExactFieldIdentity

/-!
# The exact field identity on the time mesh

Colorings of a picture that are `true` on the pins are weighted by `z` to the number of `false`
slots at one time. The probability that a slot is `false` is `r / (1 + r)`, where `r` is the mean of
the damped first return probabilities of the fresh hole walk, over a mixture of pinned pictures.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair

namespace HeisenbergDyson.Field

variable {V : Type} [Fintype V] {N : ℕ}

/-- The sum of `z ^ (number of false slots at the time t₀)` over the colorings that are constant
along the strands of `π`, `true` on the pins `D`, and have the property `Q`. -/
def colorSum (π : Equiv.Perm (Fin (N + 1) × V)) (t₀ : Fin (N + 1)) (D : Set (Fin (N + 1) × V))
    (z : ℝ) (Q : (Fin (N + 1) × V → Bool) → Prop) : ℝ :=
  ∑ σ : Fin (N + 1) × V → Bool,
    if (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ D, σ x = true) ∧ Q σ then
      z ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card else 0

/-- The picture of the coins `c`. -/
def picture (a b : Fin (N + 1) → V) (c : Fin (N + 1) → Bool) : Equiv.Perm (Fin (N + 1) × V) :=
  layerHistory (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) c

/-- The probability that the slot `i` is `false` at the time `t₀`, with pins at all times outside
`I`. -/
def downProbability (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (z : ℝ) (i : V) : ℝ :=
  (∑ c, Bernoulli.weight p c * colorSum (picture a b c) t₀ {x | x.2 ∉ I} z fun σ => σ (t₀, i) = false) /
    ∑ c, Bernoulli.weight p c * colorSum (picture a b c) t₀ {x | x.2 ∉ I} z fun _ => True

/-- The pins of the mixture: all times outside `I`, and the slots of `F` and `i` at the time `t₀`. -/
def pins (I : Set V) (t₀ : Fin (N + 1)) (i : V) (F : Finset V) : Set (Fin (N + 1) × V) :=
  {x | x.2 ∉ I ∨ x.1 = t₀ ∧ (x.2 = i ∨ x.2 ∈ F)}

/-- The transition matrix of the fresh hole walk over one full period from the time `t₀`, killed
outside `I` only. -/
def periodMatrix (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (i : V) (F : Finset V) (base : Fin (N + 1) → Bool) : Matrix V V ℝ :=
  prefixMatrix (fun l => exposedStep (finRotate (N + 1)) a b base (pins I t₀ i F) I p
    ((finRotate (N + 1) ^ l) t₀)) (N + 1)

/-- The first return probability to `i` of the walk with the matrix `U` and the survival factor `z`
in each step, for `0 ≤ z < 1`: the Green function at `i` is `1 / (1 - q)`. -/
def returnValue (U : Matrix V V ℝ) (z : ℝ) (i : V) : ℝ := 1 - ((1 - z • U)⁻¹ i i)⁻¹

/-- The weight of the set `F` of additional pins: independent pins with the probability `1 - z`,
tilted by the partition sum of the pinned pictures. -/
def pinWeight (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V) (t₀ : Fin (N + 1))
    (z : ℝ) (i : V) (F : Finset V) : ℝ :=
  (if i ∈ F then 0 else (1 - z) ^ F.card * z ^ (Fintype.card V - 1 - F.card)) *
    layerPartition (finRotate (N + 1)) a b (pins I t₀ i F) p

/-! ### The Green function of the period matrix -/

section Green

variable {U : Matrix V V ℝ} {z : ℝ}

private lemma resolvent_apply (U : Matrix V V ℝ) (z : ℝ) (x : V → ℝ) (k : V) :
    (1 - z • U).mulVec x k = x k - z * ∑ j, U k j * x j := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rfl

/-- The maximum principle: `0 ≤ (1 - z U) x` implies `0 ≤ x`. -/
private lemma nonneg_of_resolvent (hU : MatrixContraction.DoublySubstochastic U) (hz : 0 ≤ z)
    (hz1 : z < 1) {x : V → ℝ} (hx : ∀ k, 0 ≤ (1 - z • U).mulVec x k) (k : V) : 0 ≤ x k := by
  have := Nonempty.intro k
  obtain ⟨m, hm⟩ := Finite.exists_min x
  refine le_trans ?_ (hm k)
  by_contra! hneg
  have h := hx m
  rw [resolvent_apply] at h
  have h1 : x m ≤ ∑ j, U m j * x j := by
    calc x m ≤ (∑ j, U m j) * x m := by nlinarith [hU.row m]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (hU.nonneg m j)
  nlinarith [mul_le_mul_of_nonneg_left h1 hz, mul_pos (sub_pos.mpr hz1) (neg_pos.mpr hneg)]

private lemma resolvent_det_ne_zero (hU : MatrixContraction.DoublySubstochastic U) (hz : 0 ≤ z)
    (hz1 : z < 1) : (1 - z • U).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  funext k
  have h1 := nonneg_of_resolvent hU hz hz1 (x := v) (fun k => by rw [hv0]; exact le_rfl) k
  have h2 := nonneg_of_resolvent hU hz hz1 (x := -v)
    (fun k => by rw [Matrix.mulVec_neg, hv0]; simp) k
  exact le_antisymm (by simpa using h2) h1

private lemma green_nonneg (hU : MatrixContraction.DoublySubstochastic U) (hz : 0 ≤ z)
    (hz1 : z < 1) (k j : V) : 0 ≤ (1 - z • U)⁻¹ k j := by
  have hu := (resolvent_det_ne_zero hU hz hz1).isUnit
  refine nonneg_of_resolvent hU hz hz1 (x := fun k => (1 - z • U)⁻¹ k j) (fun k => ?_) k
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - z • U) hu) k) j
  change 0 ≤ ((1 - z • U) * (1 - z • U)⁻¹) k j
  rw [h, Matrix.one_apply]
  split_ifs <;> norm_num

private lemma one_le_green (hU : MatrixContraction.DoublySubstochastic U) (hz : 0 ≤ z)
    (hz1 : z < 1) (i : V) : 1 ≤ (1 - z • U)⁻¹ i i := by
  have hu := (resolvent_det_ne_zero hU hz hz1).isUnit
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - z • U) hu) i) i
  have h' : (1 - z • U).mulVec (fun k => (1 - z • U)⁻¹ k i) i = 1 := by
    rw [Matrix.one_apply_eq] at h
    exact h
  rw [resolvent_apply] at h'
  have h2 : 0 ≤ ∑ j, U i j * (1 - z • U)⁻¹ j i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hU.nonneg i j) (green_nonneg hU hz hz1 j i)
  nlinarith [mul_nonneg hz h2]

/-- Cramer's rule: `z` times the difference of the determinants with the rows `e_i` and
`e_i - U_i` at `i` is the first return probability times the first determinant. -/
private lemma returnValue_det (hU : MatrixContraction.DoublySubstochastic U) (hz : 0 ≤ z)
    (hz1 : z < 1) (i : V) :
    z * (((1 - z • U).updateRow i (Pi.single i 1)).det -
        ((1 - z • U).updateRow i (Pi.single i 1 - U i)).det) =
      returnValue U z i * ((1 - z • U).updateRow i (Pi.single i 1)).det := by
  have hd := resolvent_det_ne_zero hU hz hz1
  have hg := one_le_green hU hz hz1 i
  have hG : (1 - z • U)⁻¹ i i =
      (1 - z • U).det⁻¹ * ((1 - z • U).updateRow i (Pi.single i 1)).det := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have hrow (ζ : ℝ) : ((1 - z • U).updateRow i (Pi.single i 1 - ζ • U i)).det =
      ((1 - z • U).updateRow i (Pi.single i 1)).det - ζ * ((1 - z • U).updateRow i (U i)).det := by
    rw [sub_eq_add_neg (Pi.single i 1 : V → ℝ), ← neg_smul, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul]
    ring
  have h1 := hrow 1
  have hzz := hrow z
  have hself : (1 - z • U).updateRow i (Pi.single i 1 - z • U i) = 1 - z • U := by
    have : (Pi.single i 1 - z • U i : V → ℝ) = (1 - z • U) i := by
      funext j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.updateRow_eq_self]
  rw [hself] at hzz
  rw [one_smul] at h1
  have hC : ((1 - z • U).updateRow i (Pi.single i 1)).det ≠ 0 := by
    intro h0
    rw [hG, h0, mul_zero] at hg
    linarith
  rw [returnValue, hG, h1]
  field_simp
  linarith

end Green

/-! ### Determinants of killed permutations and of cyclic kernels -/

section Determinants

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The backward map of `π`, stopped on `K`. -/
private def stopped (π : Equiv.Perm X) (K : Set X) (x : X) : Option X :=
  if x ∈ K then none else some (π⁻¹ x)

omit [Fintype X] [DecidableEq X] in
private lemma cycle_of_walk_none (π : Equiv.Perm X) (K : Set X) (n : ℕ) (x : X)
    (h : walk (stopped π K) n x = none) : ∃ j ∈ K, π.SameCycle x j := by
  induction n generalizing x with
  | zero => simp [walk] at h
  | succ n ih =>
    by_cases hx : x ∈ K
    · exact ⟨x, hx, Equiv.Perm.SameCycle.refl _ _⟩
    · obtain ⟨j, hj, hc⟩ := ih (π⁻¹ x) (by simpa [walk, stopped, hx] using h)
      exact ⟨j, hj, Equiv.Perm.sameCycle_symm_apply_left.mp hc⟩

omit [Fintype X] [DecidableEq X] in
private lemma escapes_of_pow (π : Equiv.Perm X) (K : Set X) (n : ℕ) (x : X)
    (h : (π⁻¹ ^ n) x ∈ K) : Escapes (stopped π K) x := by
  induction n generalizing x with
  | zero => exact escapes_of_none (by simpa [stopped] using h)
  | succ n ih =>
    by_cases hx : x ∈ K
    · exact escapes_of_none (by simp [stopped, hx])
    · refine (escapes_iff_of_some (j := π⁻¹ x) (by simp [stopped, hx])).mpr (ih _ ?_)
      simpa only [pow_succ, Equiv.Perm.mul_apply] using h

/-- `det (1 - Q Π) = 1` if every cycle of the permutation meets the killed set, otherwise `0`. -/
private lemma det_killed_perm (π : Equiv.Perm X) (K : Set X) :
    (1 - Matrix.diagonal (fun x => if x ∈ K then (0 : ℝ) else 1) *
        LayeredExchange.forwardHom (R := ℝ) π).det =
      if ∀ x, ∃ j ∈ K, π.SameCycle x j then 1 else 0 := by
  have hm : Matrix.diagonal (fun x => if x ∈ K then (0 : ℝ) else 1) *
      LayeredExchange.forwardHom (R := ℝ) π = partialMatrix ℝ (stopped π K) := by
    ext x y
    rw [Matrix.diagonal_mul]
    change _ * (π.permMatrix ℝ) y x = _
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_some_iff, partialMatrix, stopped]
    by_cases hx : x ∈ K
    · simp [hx]
    · have h : π y = x ↔ π⁻¹ x = y := by rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
      simp only [hx, ite_false, one_mul, Option.some.injEq, h]
  rw [hm, det_one_sub_partialMatrix]
  congr 1
  refine propext (forall_congr' fun x => ⟨fun ⟨n, hn⟩ => cycle_of_walk_none π K n x hn, ?_⟩)
  rintro ⟨j, hj, hc⟩
  obtain ⟨n, hn⟩ := (Equiv.Perm.sameCycle_inv.mpr hc).exists_nat_pow_eq
  exact escapes_of_pow π K n x (hn ▸ hj)

variable {T W : Type*} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

/-- The kernel of the walk that goes from the time `t` to the time `s t` with the matrix `K t`, with
the row factor `ρ` on arrival at the time `t₀`. -/
private def turnKernel (s : Equiv.Perm T) (t₀ : T) (K : T → Matrix W W ℝ) (ρ : W → ℝ) :
    Matrix (T × W) (T × W) ℝ :=
  fun x y => if x.1 = s y.1 then (if x.1 = t₀ then ρ x.2 else 1) * K y.1 x.2 y.2 else 0

/-- The determinant of the cyclic kernel is, up to a factor that does not depend on `ρ`, the
determinant of the product over one full turn. -/
private lemma det_turnKernel (s : Equiv.Perm T) (t₀ : T) (n : ℕ) (d : T → ℕ) (h0 : d t₀ = 0)
    (hs : ∀ t, s t ≠ t₀ → d (s t) = d t + 1) (hl : ∀ t, s t = t₀ → d t = n)
    (hr : ∀ t, (s ^ d t) t₀ = t) (K : T → Matrix W W ℝ) (ρ : W → ℝ) :
    (1 - turnKernel s t₀ K ρ).det = (1 - turnKernel s t₀ K 0).det *
      (1 - Matrix.diagonal ρ * prefixMatrix (fun l => K ((s ^ l) t₀)) (n + 1)).det := by
  let G : Matrix (T × W) W ℝ := fun x w => prefixMatrix (fun l => K ((s ^ l) t₀)) (d x.1) x.2 w
  let B : Matrix W (T × W) ℝ := fun v y => if s y.1 = t₀ then ρ v * K y.1 v y.2 else 0
  let J : Matrix (T × W) W ℝ := fun x w => if x.1 = t₀ ∧ x.2 = w then 1 else 0
  have hG : (1 - turnKernel s t₀ K 0) * G = J := by
    ext ⟨u, v⟩ w
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hu : u = t₀
    · subst hu
      simp [turnKernel, G, J, h0, prefixMatrix, Matrix.one_apply]
    · obtain ⟨t, rfl⟩ := s.surjective u
      rw [Finset.sum_eq_single t (fun t' _ ht' => by simp [turnKernel, Ne.symm ht']) (by simp)]
      simp only [turnKernel, hu, G, J, hs t hu, prefixMatrix, Matrix.mul_apply, hr]
      simp
  have hGB : (1 - turnKernel s t₀ K 0) * (1 - G * B) = 1 - turnKernel s t₀ K ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG]
    ext ⟨u, v⟩ ⟨t, w⟩
    have hJB : (J * B) (u, v) (t, w) = if u = t₀ then B v (t, w) else 0 := by
      rw [Matrix.mul_apply]
      by_cases hu : u = t₀ <;> simp [J, hu]
    rw [Matrix.sub_apply, hJB]
    simp only [Matrix.sub_apply, turnKernel, B, Pi.zero_apply]
    by_cases hu : u = t₀
    · subst hu
      by_cases ht : u = s t
      · simp [ht]
      · simp [ht, Ne.symm ht]
    · simp [hu]
  have hBG : B * G = Matrix.diagonal ρ * prefixMatrix (fun l => K ((s ^ l) t₀)) (n + 1) := by
    obtain ⟨t, ht⟩ := s.surjective t₀
    ext v w
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_mul,
      Finset.sum_eq_single t (fun t' _ ht' => ?_) (by simp)]
    · simp only [B, G, ht, prefixMatrix, Matrix.mul_apply, Finset.mul_sum, hl t ht]
      have : (s ^ n) t₀ = t := by rw [← hl t ht]; exact hr t
      simp [this, mul_assoc]
    · have : s t' ≠ t₀ := fun h => ht' (s.injective (h.trans ht.symm))
      simp [B, this]
  rw [← hGB, Matrix.det_mul, Matrix.det_one_sub_mul_comm G B, hBG]

/-- The mean of `det (1 - Q A)` over independent killed rows, with the weight `β` for a killed and
`α` for a surviving row. -/
private lemma mean_det_rows (A : Matrix W W ℝ) (α β : W → ℝ) :
    ∑ F : Finset W, ((∏ v ∈ F, β v) * ∏ v ∈ Fᶜ, α v) *
        (1 - Matrix.diagonal (fun v => if v ∈ F then (0 : ℝ) else 1) * A).det =
      (Matrix.of fun v => β v • (Pi.single v 1 : W → ℝ) + α v • (Pi.single v 1 - A v)).det := by
  symm
  change (Matrix.detRowAlternating (R := ℝ)).toMultilinearMap
    ((fun v => β v • (Pi.single v 1 : W → ℝ)) + fun v => α v • (Pi.single v 1 - A v)) = _
  rw [MultilinearMap.map_add_univ]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h : F.piecewise (fun v => β v • (Pi.single v 1 : W → ℝ))
      (fun v => α v • (Pi.single v 1 - A v)) =
      fun v => (if v ∈ F then β v else α v) •
        (1 - Matrix.diagonal (fun v => if v ∈ F then (0 : ℝ) else 1) * A) v := by
    funext v w
    by_cases hv : v ∈ F <;>
      simp [hv, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h]
  refine (MultilinearMap.map_smul_univ _ _ _).trans ?_
  rw [smul_eq_mul]
  congr 1
  rw [Finset.prod_ite]
  congr 2 <;> ext v <;> simp

end Determinants

/-! ### The mean over the free coins and over the additional pins -/

section Means

private lemma finRotate_pow (t : Fin (N + 1)) (l : ℕ) :
    (finRotate (N + 1) ^ l) t = Schedule.run t l := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Schedule.run_succ]

/-- The determinant of the cyclic kernel on the mesh, read from the time `t₀`. -/
private lemma det_turnKernel_finRotate (t₀ : Fin (N + 1)) (K : Fin (N + 1) → Matrix V V ℝ)
    (ρ : V → ℝ) :
    (1 - turnKernel (finRotate (N + 1)) t₀ K ρ).det =
      (1 - turnKernel (finRotate (N + 1)) t₀ K 0).det *
        (1 - Matrix.diagonal ρ *
          prefixMatrix (fun l => K ((finRotate (N + 1) ^ l) t₀)) (N + 1)).det := by
  have hrot (t : Fin (N + 1)) : finRotate (N + 1) t = t + 1 := finRotate_apply t
  refine det_turnKernel _ t₀ N (fun t => (t - t₀).val) (by simp) (fun t ht => ?_) (fun t ht => ?_)
    (fun t => ?_) K ρ
  · have hne : t - t₀ ≠ Fin.last N := by
      intro h
      apply ht
      rw [hrot, ← sub_eq_zero, add_sub_right_comm, h, Fin.last_add_one]
    rw [hrot, add_sub_right_comm, Fin.val_add_one, ite_eq_right hne]
  · have h : t - t₀ = Fin.last N := by
      rw [hrot] at ht
      have h2 : t - t₀ + 1 = Fin.last N + 1 := by
        rw [Fin.last_add_one, ← add_sub_right_comm, ht, sub_self]
      exact add_right_cancel h2
    simp [h]
  · rw [finRotate_pow, Schedule.run, Fin.cast_val_eq_self, add_sub_cancel]

/-- The pins at all times outside `I`, and the slots of `J` at the time `t₀`. -/
private def pinSet (I : Set V) (t₀ : Fin (N + 1)) (J : Set V) : Set (Fin (N + 1) × V) :=
  {x | x.2 ∉ I ∨ x.1 = t₀ ∧ x.2 ∈ J}

/-- The set `A` together with the pins. -/
private def killSet (I : Set V) (t₀ : Fin (N + 1)) (A : Set (Fin (N + 1) × V)) (J : Set V) :
    Set (Fin (N + 1) × V) := A ∪ pinSet I t₀ J

/-- The exposed set: the strands that miss the pins `P`. -/
private def exposed (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) : Set (Fin (N + 1) × V) :=
  Cycle.MissingSet (picture a b base) P

/-- The layers that the exposed set reveals. -/
private def revealed (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) : Fin (N + 1) → Prop :=
  layerRevealed (fun t => Equiv.swap (a t) (b t)) (exposed a b P base)

/-- The matrices of the single layers, killed outside `I`. -/
private def stepAt (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) : Fin (N + 1) → Matrix V V ℝ :=
  exposedStep (finRotate (N + 1)) a b base P I p

/-- The indicator that every strand of the picture `c` meets `A` or the pins. -/
private def hits (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1))
    (A : Set (Fin (N + 1) × V)) (J : Set V) (c : Fin (N + 1) → Bool) : ℝ :=
  if ∀ x, ∃ j ∈ killSet I t₀ A J, (picture a b c).SameCycle x j then 1 else 0

/-- The mean permutation matrix, killed on both sides outside `D`. -/
private lemma killed_sandwich {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω] (μ : Ω → ℝ)
    (σ : Ω → Equiv.Perm X) (D : Set X) :
    Matrix.diagonal (fun x => if x ∈ D then (1 : ℝ) else 0) *
        (∑ c, μ c • LayeredExchange.forwardHom (R := ℝ) (σ c)) *
        Matrix.diagonal (fun x => if x ∈ D then (1 : ℝ) else 0) = killedMean μ σ D := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sum_apply]
  have h (c : Ω) : (μ c • LayeredExchange.forwardHom (R := ℝ) (σ c)) x y =
      μ c * if x = σ c y then (1 : ℝ) else 0 := by
    change μ c * ((σ c).permMatrix ℝ) y x = _
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  simp only [h, killedMean]
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [hx, hy]

/-- Killing on arrival only and killing on both sides give the same determinant. -/
private lemma det_killed_mean {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω] (μ : Ω → ℝ)
    (σ : Ω → Equiv.Perm X) (D : Set X) (r : X → ℝ) :
    (1 - Matrix.diagonal (fun x => (if x ∈ D then (1 : ℝ) else 0) * r x) *
        ∑ c, μ c • LayeredExchange.forwardHom (R := ℝ) (σ c)).det =
      (1 - Matrix.diagonal r * killedMean μ σ D).det := by
  rw [← killed_sandwich]
  generalize (∑ c, μ c • LayeredExchange.forwardHom (R := ℝ) (σ c)) = M
  rw [← Matrix.diagonal_mul_diagonal]
  set Q := Matrix.diagonal (fun x => if x ∈ D then (1 : ℝ) else 0) with hQd
  have hQ : Q * Q = Q := by
    rw [hQd, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have hRQ : Q * Matrix.diagonal r = Matrix.diagonal r * Q := by
    simp only [hQd, Matrix.diagonal_mul_diagonal, mul_comm]
  calc _ = (1 - Q * (Q * (Matrix.diagonal r * M))).det := by
        rw [← Matrix.mul_assoc Q Q, hQ, Matrix.mul_assoc]
    _ = (1 - Q * (Matrix.diagonal r * M) * Q).det := Matrix.det_one_sub_mul_comm _ _
    _ = _ := by
        rw [← Matrix.mul_assoc Q (Matrix.diagonal r), hRQ]
        simp only [Matrix.mul_assoc]

/-- The slots off the exposed set inside `I`. -/
private def openSlots (a b : Fin (N + 1) → V) (I : Set V) (P : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) : Set (Fin (N + 1) × V) :=
  {x | x.2 ∈ holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base P x.1 ∩ I}

/-- The mean of the residual picture, killed outside the open slots, is the cyclic kernel. -/
private lemma turnKernel_eq (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) (ρ : V → ℝ) :
    Matrix.diagonal (fun x : Fin (N + 1) × V => if x.1 = t₀ then ρ x.2 else 1) *
        killedMean (Bernoulli.weight p)
          (fun c => picture a b (residualCoins (revealed a b P base) base c))
          (openSlots a b I P base) =
      turnKernel (finRotate (N + 1)) t₀ (stepAt a b p I P base) ρ := by
  have hc := killed_residual_cyclic N a b p (revealed a b P base) base
    (fun t => holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base P t ∩ I)
  have hc' : killedMean (Bernoulli.weight p)
      (fun c => picture a b (residualCoins (revealed a b P base) base c))
      (openSlots a b I P base) = Serial.cyclicKernel N (stepAt a b p I P base) := hc
  rw [hc']
  ext x y
  rw [Matrix.diagonal_mul]
  simp only [Serial.cyclicKernel, turnKernel]
  split_ifs <;> simp

omit [Fintype V] in
private lemma killed_indicator (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1))
    (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) (J : Set V) :
    (fun x => if x ∈ killSet I t₀ (exposed a b P base) J then (0 : ℝ) else 1) =
      fun x => (if x ∈ openSlots a b I P base then (1 : ℝ) else 0) *
        if x.1 = t₀ then (if x.2 ∈ J then (0 : ℝ) else 1) else 1 := by
  funext x
  have hx : x ∈ killSet I t₀ (exposed a b P base) J ↔
      x ∉ openSlots a b I P base ∨ x.1 = t₀ ∧ x.2 ∈ J := by
    change x ∈ exposed a b P base ∨ x.2 ∉ I ∨ x.1 = t₀ ∧ x.2 ∈ J ↔
      ¬ (x ∉ exposed a b P base ∧ x.2 ∈ I) ∨ x.1 = t₀ ∧ x.2 ∈ J
    tauto
  by_cases h1 : x ∈ openSlots a b I P base <;> by_cases h2 : x.1 = t₀ <;>
    by_cases h3 : x.2 ∈ J <;> simp [hx, h1, h2, h3]

private lemma hits_eq_det (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1))
    (A : Set (Fin (N + 1) × V)) (J : Set V) (c : Fin (N + 1) → Bool) :
    hits a b I t₀ A J c =
      (1 - Matrix.diagonal (fun x => if x ∈ killSet I t₀ A J then (0 : ℝ) else 1) *
        LayeredExchange.forwardHom (R := ℝ) (picture a b c)).det := by
  rw [det_killed_perm, hits]

/-- The determinant law of the residual picture. -/
private lemma residual_law (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool)
    (D : Matrix (Fin (N + 1) × V) (Fin (N + 1) × V) ℝ) :
    ∑ c, Bernoulli.weight p c * (1 - D * LayeredExchange.forwardHom (R := ℝ)
        (picture a b (residualCoins (revealed a b P base) base c))).det =
      (1 - D * ∑ c, Bernoulli.weight p c • LayeredExchange.forwardHom (R := ℝ)
        (picture a b (residualCoins (revealed a b P base) base c))).det :=
  residual_determinantLaw (finRotate (N + 1)) a b P base p D

/-- The probability over the free coins that every remaining strand meets the pins is a determinant
over one period. -/
private lemma mean_hits (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) (J : Set V) :
    ∑ c, Bernoulli.weight p c * hits a b I t₀ (exposed a b P base) J
        (residualCoins (revealed a b P base) base c) =
      (1 - turnKernel (finRotate (N + 1)) t₀ (stepAt a b p I P base) 0).det *
        (1 - Matrix.diagonal (fun v => if v ∈ J then (0 : ℝ) else 1) *
          prefixMatrix (fun l => stepAt a b p I P base ((finRotate (N + 1) ^ l) t₀)) (N + 1)).det := by
  rw [← det_turnKernel_finRotate, ← turnKernel_eq, ← det_killed_mean, ← killed_indicator]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (residual_law a b p P base _)
  rw [hits_eq_det]

/-- The weight of a set of additional pins under the product law without `i`. -/
private def bern (z : ℝ) (i : V) (F : Finset V) : ℝ :=
  if i ∈ F then 0 else (1 - z) ^ F.card * z ^ (Fintype.card V - 1 - F.card)

/-- The weights of the pins outside `A` as a product over the slots. -/
private lemma bern_prod (z : ℝ) (i : V) (A : Set V) (F : Finset V) :
    (∏ v ∈ F, if v = i ∨ v ∈ A then (0 : ℝ) else 1 - z) * (∏ v ∈ Fᶜ, if v = i then (1 : ℝ) else z) =
      bern z i F * if ∀ v ∈ F, v ∉ A then 1 else 0 := by
  by_cases hiF : i ∈ F
  · rw [Finset.prod_eq_zero hiF (by simp)]
    simp [bern, hiF]
  by_cases hA : ∀ v ∈ F, v ∉ A
  · have h1 : (∏ v ∈ F, if v = i ∨ v ∈ A then (0 : ℝ) else 1 - z) = (1 - z) ^ F.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ite_eq_right ?_
      rintro (h | h)
      · exact hiF (h ▸ hv)
      · exact hA v hv h
    have h2 : (∏ v ∈ Fᶜ, if v = i then (1 : ℝ) else z) = z ^ (Fintype.card V - 1 - F.card) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_compl.mpr hiF), ite_eq_left rfl, one_mul,
        Finset.prod_congr rfl (fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_compl.mpr hiF), Finset.card_compl]
      congr 1
      omega
    rw [h1, h2, ite_eq_left hA, bern, ite_eq_right hiF, mul_one]
  · rw [ite_eq_right hA, mul_zero]
    push Not at hA
    obtain ⟨v, hv, hvA⟩ := hA
    rw [Finset.prod_eq_zero hv (by simp [hvA]), zero_mul]

/-- The mean of the determinant over the additional pins: all rows but `i` get the factor `z`. -/
private lemma mean_pins (U : Matrix V V ℝ) (z : ℝ) {i : V} {A : Set V} (hi : i ∉ A)
    (hA : ∀ v ∈ A, U v = 0) (ζ : ℝ) :
    ∑ F : Finset V, (bern z i F * if ∀ v ∈ F, v ∉ A then 1 else 0) *
        (1 - Matrix.diagonal (fun v => if v ∈ F then (0 : ℝ) else 1) *
          U.updateRow i (ζ • U i)).det =
      (∏ v, if v ∈ A then z else 1) *
        ((1 - z • U).updateRow i (Pi.single i 1 - ζ • U i)).det := by
  simp_rw [← bern_prod z i A]
  rw [mean_det_rows, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext v w
  rw [Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hv : v = i
  · subst hv
    simp [hi]
  · by_cases hvA : v ∈ A
    · simp [hv, hvA, hA v hvA, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp only [hv, hvA, or_self, ite_false, one_mul, Matrix.updateRow_apply, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Pi.single_apply, eq_comm (a := w)]
      ring

end Means

/-! ### Classes of pairs of pins and coins with the same exposure -/

section Classes

open Cycle

/-- An invariant set is a union of cycles. -/
private lemma mem_iff_of_sameCycle {X : Type*} [Fintype X] {π : Equiv.Perm X} {A : Set X}
    (hA : ∀ x, π x ∈ A ↔ x ∈ A) {x y : X} (h : π.SameCycle x y) : x ∈ A ↔ y ∈ A := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have hn (n : ℕ) : (π ^ n) x ∈ A ↔ x ∈ A := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hA, ih]
  exact (hn n).symm

private lemma mem_missing {X : Type*} {π : Equiv.Perm X} {P : Set X} {x : X} :
    x ∈ MissingSet π P ↔ ∀ j ∈ P, ¬ π.SameCycle x j :=
  forall₂_congr fun j _ => not_congr (classOf_eq_iff π x j)

/-- An invariant set is the missing set of `P` when it is disjoint from `P` and every other cycle
meets `P`. -/
private lemma missing_eq_iff {X : Type*} [Fintype X] {π : Equiv.Perm X} {A : Set X}
    (hA : ∀ x, π x ∈ A ↔ x ∈ A) (P : Set X) :
    A = MissingSet π P ↔ (∀ x ∈ P, x ∉ A) ∧ ∀ x, ∃ j ∈ A ∪ P, π.SameCycle x j := by
  constructor
  · intro h
    refine ⟨fun x hx hxA => ?_, fun x => ?_⟩
    · rw [h] at hxA
      exact mem_missing.mp hxA x hx (Equiv.Perm.SameCycle.refl _ _)
    · by_cases hx : x ∈ A
      · exact ⟨x, Or.inl hx, Equiv.Perm.SameCycle.refl _ _⟩
      · rw [h, mem_missing] at hx
        push Not at hx
        obtain ⟨j, hj, hc⟩ := hx
        exact ⟨j, Or.inr hj, hc⟩
  · rintro ⟨hd, hh⟩
    ext x
    rw [mem_missing]
    constructor
    · intro hx j hj hc
      exact hd j hj ((mem_iff_of_sameCycle hA hc).mp hx)
    · intro hx
      obtain ⟨j, hj | hj, hc⟩ := hh x
      · exact (mem_iff_of_sameCycle hA hc).mpr hj
      · exact absurd hc (hx j hj)

/-- The number of missing cycles is a function of the missing set. -/
private lemma missingCount_compl {X : Type*} [Fintype X] (π : Equiv.Perm X) (P : Set X) :
    missingCount π P = missingCount π (MissingSet π P)ᶜ := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  induction c using Quotient.inductionOn with | _ x =>
  change x ∈ MissingSet π P ↔ x ∈ MissingSet π (MissingSet π P)ᶜ
  rw [mem_missing (P := (MissingSet π P)ᶜ)]
  constructor
  · intro hx j hj hc
    exact hj ((mem_iff_of_sameCycle (missing_apply π P) hc).mp hx)
  · intro hx
    by_contra h
    exact hx x h (Equiv.Perm.SameCycle.refl _ _)

private lemma missingCount_congr {X : Type*} [Fintype X] {π τ : Equiv.Perm X} {P Q : Set X}
    (h : MissingSet π P = MissingSet τ Q) (hv : ∀ x ∈ MissingSet π P, π x = τ x) :
    missingCount π P = missingCount τ Q := by
  rw [missingCount_compl π P, missingCount_compl τ Q, ← h]
  have hself (σ : Equiv.Perm X) (A : Set X) (hA : ∀ x, σ x ∈ A ↔ x ∈ A) : MissingSet σ Aᶜ = A :=
    ((missing_eq_iff hA Aᶜ).mpr ⟨fun x hx => hx, fun x =>
      ⟨x, by rw [Set.union_compl_self]; trivial, Equiv.Perm.SameCycle.refl _ _⟩⟩).symm
  have h1 := hself π _ (missing_apply π P)
  have h2 := hself τ (MissingSet π P) (by rw [h]; exact missing_apply τ Q)
  exact missing_weight_rigid π τ _ (h1.trans h2.symm) (by rw [h1]; exact hv)

/-- Two pairs of additional pins and coins are in the same class when they have the same exposed
set and the same strands on it. -/
private def sameClass (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1)) (i : V)
    (x y : Finset V × (Fin (N + 1) → Bool)) : Prop :=
  exposed a b (pins I t₀ i x.1) x.2 = exposed a b (pins I t₀ i y.1) y.2 ∧
    ∀ w ∈ exposed a b (pins I t₀ i x.1) x.2, picture a b x.2 w = picture a b y.2 w

omit [Fintype V] in
private lemma sameClass_equivalence (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1))
    (i : V) : Equivalence (sameClass a b I t₀ i) := by
  refine ⟨fun x => ⟨rfl, fun _ _ => rfl⟩, fun h => ⟨h.1.symm, fun w hw => ?_⟩,
    fun h k => ⟨h.1.trans k.1, fun w hw => ?_⟩⟩
  · exact (h.2 w (h.1 ▸ hw)).symm
  · exact (h.2 w hw).trans (k.2 w (h.1 ▸ hw))

/-- The coins agree with `base` on the revealed layers. -/
private def agrees (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (base c : Fin (N + 1) → Bool) : Prop :=
  ∀ t, revealed a b P base t → c t = base t

omit [Fintype V] in
private lemma agrees_iff (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (base c : Fin (N + 1) → Bool) :
    agrees a b P base c ↔ ∀ w ∈ exposed a b P base, picture a b base w = picture a b c w :=
  (layer_matches_iff (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) _ base c).symm

omit [Fintype V] in
/-- The exposed set is invariant under every picture of the class. -/
private lemma invariant_of_agrees {a b : Fin (N + 1) → V} {P : Set (Fin (N + 1) × V)}
    {base c : Fin (N + 1) → Bool} (h : agrees a b P base c) (x : Fin (N + 1) × V) :
    picture a b c x ∈ exposed a b P base ↔ x ∈ exposed a b P base :=
  invariant_of_agree _ _ _ (missing_apply _ _) ((agrees_iff a b P base c).mp h) x

omit [Fintype V] in
private lemma pin_not_exposed (a b : Fin (N + 1) → V) (P : Set (Fin (N + 1) × V))
    (base : Fin (N + 1) → Bool) {x : Fin (N + 1) × V} (hx : x ∈ P) : x ∉ exposed a b P base :=
  fun h => mem_missing.mp h x hx (Equiv.Perm.SameCycle.refl _ _)

/-- The class of `(F₀, base)`: the coins agree on the revealed layers, the pins avoid the exposed
set, and every other strand meets the pins. -/
private lemma sameClass_iff (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1)) (i : V)
    (F₀ F : Finset V) (base c : Fin (N + 1) → Bool) :
    sameClass a b I t₀ i (F₀, base) (F, c) ↔
      agrees a b (pins I t₀ i F₀) base c ∧
        (∀ v ∈ F, v ∉ {v | (t₀, v) ∈ exposed a b (pins I t₀ i F₀) base}) ∧
        ∀ x, ∃ j ∈ killSet I t₀ (exposed a b (pins I t₀ i F₀) base) {v | v = i ∨ v ∈ F},
          (picture a b c).SameCycle x j := by
  rw [sameClass, and_comm, ← agrees_iff]
  refine and_congr_right fun h => ?_
  refine (missing_eq_iff (invariant_of_agrees h) (pins I t₀ i F)).trans (and_congr ?_ Iff.rfl)
  constructor
  · intro hd v hv
    exact hd (t₀, v) (Or.inr ⟨rfl, Or.inr hv⟩)
  · rintro hd ⟨t, v⟩ (hx | ⟨ht, hx | hx⟩)
    · exact pin_not_exposed a b _ base (Or.inl hx)
    · exact pin_not_exposed a b _ base (Or.inr ⟨ht, Or.inl hx⟩)
    · obtain rfl : t = t₀ := ht
      exact hd v hx

/-- If every remaining strand meets the pins with `i`, then the strand of `i` misses the pins without
`i` exactly when not every remaining strand meets them. -/
private lemma hits_split {a b : Fin (N + 1) → V} {I : Set V} {t₀ : Fin (N + 1)} {i : V}
    {A : Set (Fin (N + 1) × V)} {c : Fin (N + 1) → Bool}
    (hA : ∀ x, picture a b c x ∈ A ↔ x ∈ A) (hi : (t₀, i) ∉ A) (F : Finset V) :
    (hits a b I t₀ A {v | v = i ∨ v ∈ F} c *
        if Return.HasHit (picture a b c) (pinSet I t₀ (F : Set V)) (t₀, i) then (0 : ℝ) else 1) =
      hits a b I t₀ A {v | v = i ∨ v ∈ F} c - hits a b I t₀ A (F : Set V) c := by
  unfold hits
  by_cases hE : ∀ x, ∃ j ∈ killSet I t₀ A (F : Set V), (picture a b c).SameCycle x j
  · have hP : ∀ x, ∃ j ∈ killSet I t₀ A {v | v = i ∨ v ∈ F}, (picture a b c).SameCycle x j := by
      intro x
      obtain ⟨j, hj, hc⟩ := hE x
      refine ⟨j, ?_, hc⟩
      rcases hj with hj | hj | ⟨ht, hj⟩
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr ⟨ht, Or.inr hj⟩)
    have hh : Return.HasHit (picture a b c) (pinSet I t₀ (F : Set V)) (t₀, i) := by
      rw [Return.hasHit_iff_cycle]
      obtain ⟨j, hj | hj, hc⟩ := hE (t₀, i)
      · exact absurd ((mem_iff_of_sameCycle hA hc).mpr hj) hi
      · exact ⟨j, hj, hc⟩
    rw [ite_eq_left hE, ite_eq_left hP, ite_eq_left hh]
    ring
  · rw [ite_eq_right hE, sub_zero]
    by_cases hP : ∀ x, ∃ j ∈ killSet I t₀ A {v | v = i ∨ v ∈ F}, (picture a b c).SameCycle x j
    · rw [ite_eq_left hP, one_mul, ite_eq_right]
      intro hh
      rw [Return.hasHit_iff_cycle] at hh
      obtain ⟨k, hk, hkc⟩ := hh
      apply hE
      intro x
      obtain ⟨j, hj, hc⟩ := hP x
      rcases hj with hj | hj | ⟨ht, hj | hj⟩
      · exact ⟨j, Or.inl hj, hc⟩
      · exact ⟨j, Or.inr (Or.inl hj), hc⟩
      · obtain rfl : j = (t₀, i) := Prod.ext ht hj
        exact ⟨k, Or.inr hk, hc.trans hkc⟩
      · exact ⟨j, Or.inr (Or.inr ⟨ht, hj⟩), hc⟩
    · rw [ite_eq_right hP, zero_mul]

omit [Fintype V] in
/-- Conditioning on the coins of the revealed layers is, up to a constant, a resampling of the
other coins. -/
private lemma sum_agrees (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (P : Set (Fin (N + 1) × V)) (base : Fin (N + 1) → Bool) :
    ∃ m : ℝ, ∀ φ : (Fin (N + 1) → Bool) → ℝ,
      ∑ c, Bernoulli.weight p c * (if agrees a b P base c then φ c else 0) =
        m * ∑ c, Bernoulli.weight p c * φ (residualCoins (revealed a b P base) base c) := by
  let w : Fin (N + 1) → Bool → ℝ := fun t z => if z then p t else 1 - p t
  have hw : ∀ t, ∑ z, w t z = 1 := fun t => by simp [w]
  refine ⟨productWeight (fun t : {t // revealed a b P base t} => w t) (fun t => base t),
    fun φ => ?_⟩
  have h1 := cylinder_disintegration w (revealed a b P base) (fun t => base t) φ
  have h2 := residual_integral w hw (revealed a b P base) base φ
  refine Eq.trans ?_ (h1.trans ?_)
  swap
  · congr 1
    refine Eq.trans ?_ h2.symm
    congr!
  refine Finset.sum_congr (by ext; simp) fun c _ => ?_
  have : agrees a b P base c ↔ ∀ t : {t // revealed a b P base t}, c t = base t :=
    ⟨fun h t => h t t.2, fun h t ht => h ⟨t, ht⟩⟩
  by_cases h : agrees a b P base c
  · rw [ite_eq_left h, ite_eq_left (this.mp h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mpr h')), mul_zero]

end Classes

/-! ### Colorings and additional pins -/

section Colors

/-- The number of colorings that are constant along the strands, `true` on `E`, and equal to `β` at
the slot `x₀`. -/
private def colorCount {X : Type*} [Fintype X] (π : Equiv.Perm X) (E : Set X) (x₀ : X) (β : Bool) :
    ℝ :=
  ∑ σ : X → Bool, if (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ E, σ x = true) ∧ σ x₀ = β then 1 else 0

private lemma sum_pinnedColor {X : Type*} [Fintype X] (π : Equiv.Perm X) (E : Set X)
    (f : (X → Bool) → ℝ) :
    ∑ σ : Surface.PinnedColor π E, f σ.val =
      ∑ σ : X → Bool, if (∀ i, σ (π i) = σ i) ∧ ∀ i ∈ E, σ i = true then f σ else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun σ => by simp) f).symm

private lemma colorCount_eq {X : Type*} [Fintype X] (π : Equiv.Perm X) (E : Set X) (x₀ : X)
    (β : Bool) :
    colorCount π E x₀ β = ∑ σ : Surface.PinnedColor π E, if σ.val x₀ = β then (1 : ℝ) else 0 := by
  rw [sum_pinnedColor π E (fun σ => if σ x₀ = β then (1 : ℝ) else 0), colorCount]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : (∀ i, σ (π i) = σ i) ∧ ∀ i ∈ E, σ i = true
  · by_cases h2 : σ x₀ = β
    · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 h.2.2), ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), ite_eq_right h1]

private lemma colorCount_true {X : Type*} [Fintype X] (π : Equiv.Perm X) (E P : Set X) (x₀ : X)
    (hP : ∀ x, x ∈ P ↔ x = x₀ ∨ x ∈ E) :
    colorCount π E x₀ true = 2 ^ Cycle.missingCount π P := by
  have h := Surface.card_pinnedColor π P
  have h' : (2 : ℝ) ^ Cycle.missingCount π P = ∑ _σ : Surface.PinnedColor π P, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, h]
    simp
  rw [h', sum_pinnedColor π P (fun _ => 1), colorCount]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : ((∀ x, σ (π x) = σ x) ∧ (∀ x ∈ E, σ x = true) ∧ σ x₀ = true) ↔
      (∀ x, σ (π x) = σ x) ∧ ∀ x ∈ P, σ x = true := by
    refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h => ⟨fun x hx => ?_, ?_⟩⟩
    · rcases (hP x).mp hx with rfl | hx
      · exact h.2
      · exact h.1 x hx
    · exact h x ((hP x).mpr (Or.inr hx))
    · exact h x₀ ((hP x₀).mpr (Or.inl rfl))
  by_cases hh : (∀ x, σ (π x) = σ x) ∧ ∀ x ∈ P, σ x = true
  · rw [ite_eq_left hh, ite_eq_left (this.mpr hh)]
  · rw [ite_eq_right hh, ite_eq_right (fun h => hh (this.mp h))]

/-- Colorings with the value `false` at `x₀` exist only when the strand of `x₀` misses `E`, and then
they are as many as those with the value `true`. -/
private lemma colorCount_false {X : Type*} [Fintype X] (π : Equiv.Perm X) (E : Set X) (x₀ : X) :
    colorCount π E x₀ false =
      colorCount π E x₀ true * if Return.HasHit π E x₀ then 0 else 1 := by
  have h1 := Surface.sum_pinned_spin π E x₀
  have h2 : ∑ _σ : Surface.PinnedColor π E, (1 : ℝ) = 2 ^ Cycle.missingCount π E := by
    rw [Finset.sum_const, Finset.card_univ, Surface.card_pinnedColor]
    simp
  have h3 : colorCount π E x₀ true - colorCount π E x₀ false =
      2 * ∑ σ : Surface.PinnedColor π E, Surface.halfSpin (σ.val x₀) := by
    rw [colorCount_eq, colorCount_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ.val x₀ <;> norm_num [Surface.halfSpin]
  have h4 : colorCount π E x₀ true + colorCount π E x₀ false = 2 ^ Cycle.missingCount π E := by
    rw [← h2, colorCount_eq, colorCount_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ.val x₀ <;> norm_num
  rw [h1] at h3
  split_ifs at h3 ⊢ <;> linarith

/-- The probability that independent pins avoid a set of slots. -/
private lemma bern_avoid (z : ℝ) {i : V} (S : Finset V) (hi : i ∉ S) :
    ∑ F : Finset V, bern z i F * (if ∀ v ∈ F, v ∉ S then 1 else 0) = z ^ S.card := by
  have h := bern_prod z i (S : Set V)
  have h1 (F : Finset V) : bern z i F * (if ∀ v ∈ F, v ∉ S then (1 : ℝ) else 0) =
      (∏ v ∈ F, if v = i ∨ v ∈ (S : Set V) then (0 : ℝ) else 1 - z) *
        ∏ v ∈ Finset.univ \ F, if v = i then (1 : ℝ) else z := by
    rw [← Finset.compl_eq_univ_sdiff]
    refine Eq.trans ?_ ((h F).symm.trans ?_)
    · simp only [Finset.mem_coe]
    · congr!
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  have h2 (v : V) : ((if v = i ∨ v ∈ (S : Set V) then (0 : ℝ) else 1 - z) +
      if v = i then (1 : ℝ) else z) = if v ∈ S then z else 1 := by
    by_cases hv : v = i
    · subst hv
      simp [hi]
    · by_cases hS : v ∈ S <;> simp [hv, hS]
  rw [Finset.prod_congr rfl fun v _ => h2 v, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- The factor `z` to the number of `false` slots is the mean over independent pins that avoid the
`false` slots. -/
private lemma colorSum_eq (π : Equiv.Perm (Fin (N + 1) × V)) (I : Set V) (t₀ : Fin (N + 1))
    (z : ℝ) (i : V) (β : Bool) :
    colorSum π t₀ {x | x.2 ∉ I} z (fun σ => σ (t₀, i) = β) =
      ∑ F : Finset V, bern z i F *
        ((if β then 1 else z) * colorCount π (pinSet I t₀ (F : Set V)) (t₀, i) β) := by
  have hz (σ : Fin (N + 1) × V → Bool) (hσ : σ (t₀, i) = β) :
      z ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card =
        (if β then 1 else z) *
          ∑ F : Finset V, bern z i F * (if ∀ v ∈ F, σ (t₀, v) = true then 1 else 0) := by
    set S := Finset.univ.filter fun v => σ (t₀, v) = false with hS
    have hsum : ∑ F : Finset V, bern z i F * (if ∀ v ∈ F, σ (t₀, v) = true then (1 : ℝ) else 0) =
        z ^ (S.erase i).card := by
      rw [← bern_avoid z (S.erase i) (Finset.notMem_erase i S)]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hF : i ∈ F
      · simp [bern, hF]
      · congr 1
        have : (∀ v ∈ F, σ (t₀, v) = true) ↔ ∀ v ∈ F, v ∉ S.erase i := by
          refine forall₂_congr fun v hv => ?_
          have : v ≠ i := fun h => hF (h ▸ hv)
          simp [hS, this]
        simp only [this]
    rw [hsum]
    cases β
    · have hiS : i ∈ S := by simp [hS, hσ]
      rw [← Finset.card_erase_add_one hiS, pow_succ]
      simp [mul_comm]
    · have hiS : i ∉ S := by simp [hS, hσ]
      simp [Finset.erase_eq_of_notMem hiS]
  rw [colorSum]
  have hterm (σ : Fin (N + 1) × V → Bool) :
      (if (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ {x : Fin (N + 1) × V | x.2 ∉ I}, σ x = true) ∧
          σ (t₀, i) = β then
        z ^ (Finset.univ.filter fun v => σ (t₀, v) = false).card else 0) =
      ∑ F : Finset V, bern z i F * ((if β then 1 else z) *
        if (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ pinSet I t₀ (F : Set V), σ x = true) ∧
          σ (t₀, i) = β then 1 else 0) := by
    by_cases h : (∀ x, σ (π x) = σ x) ∧ (∀ x ∈ {x : Fin (N + 1) × V | x.2 ∉ I}, σ x = true) ∧
        σ (t₀, i) = β
    · rw [ite_eq_left h, hz σ h.2.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      have : ((∀ x, σ (π x) = σ x) ∧ (∀ x ∈ pinSet I t₀ (F : Set V), σ x = true) ∧
          σ (t₀, i) = β) ↔ ∀ v ∈ F, σ (t₀, v) = true := by
        constructor
        · intro hh v hv
          exact hh.2.1 (t₀, v) (Or.inr ⟨rfl, hv⟩)
        · refine fun hh => ⟨h.1, ?_, h.2.2⟩
          rintro ⟨t, v⟩ (hx | ⟨ht, hx⟩)
          · exact h.2.1 _ hx
          · obtain rfl : t = t₀ := ht
            exact hh v hx
      simp only [this]
      ring
    · rw [ite_eq_right h, eq_comm]
      refine Finset.sum_eq_zero fun F _ => ?_
      have hn : ¬ ((∀ x, σ (π x) = σ x) ∧ (∀ x ∈ pinSet I t₀ (F : Set V), σ x = true) ∧
          σ (t₀, i) = β) := fun hh => h ⟨hh.1, fun x hx => hh.2.1 x (Or.inl hx), hh.2.2⟩
      rw [ite_eq_right hn, mul_zero, mul_zero]
  refine (Finset.sum_congr rfl fun σ _ => Eq.trans (by congr!) (hterm σ)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [colorCount, Finset.mul_sum, Finset.mul_sum]
  congr!

end Colors

/-! ### The sum over one class -/

section Assembly

/-- The weight of a pair of additional pins and coins. -/
private def pairWeight (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (z : ℝ) (i : V) (x : Finset V × (Fin (N + 1) → Bool)) : ℝ :=
  bern z i x.1 *
    (Bernoulli.weight p x.2 * layerWeight (finRotate (N + 1)) a b (pins I t₀ i x.1) x.2)

/-- `z` times the indicator that the strand of `i` misses the pins without `i`. -/
private def missWeight (a b : Fin (N + 1) → V) (I : Set V) (t₀ : Fin (N + 1)) (z : ℝ) (i : V)
    (x : Finset V × (Fin (N + 1) → Bool)) : ℝ :=
  z * if Return.HasHit (picture a b x.2) (pinSet I t₀ (x.1 : Set V)) (t₀, i) then 0 else 1

private lemma bern_nonneg {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : V) (F : Finset V) :
    0 ≤ bern z i F := by
  unfold bern
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hz1) _) (pow_nonneg hz _)

private lemma pairWeight_nonneg (a b : Fin (N + 1) → V) {p : Fin (N + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (i : V) (x : Finset V × (Fin (N + 1) → Bool)) : 0 ≤ pairWeight a b p I t₀ z i x :=
  mul_nonneg (bern_nonneg hz hz1 i x.1)
    (mul_nonneg (Bernoulli.weight_nonneg p hp x.2) (layerWeight_nonneg _ _ _ _ _))

/-- The summand of a class: the common factor of the exposed strands, the pins off the exposed set,
and the coins that agree with `base`. -/
private lemma class_summand (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (z : ℝ) (i : V) (F₀ : Finset V) (base : Fin (N + 1) → Bool)
    (G : Finset V × (Fin (N + 1) → Bool) → ℝ) (h : Finset V → (Fin (N + 1) → Bool) → ℝ)
    (hG : ∀ F c, agrees a b (pins I t₀ i F₀) base c →
      hits a b I t₀ (exposed a b (pins I t₀ i F₀) base) {v | v = i ∨ v ∈ F} c * G (F, c) = h F c)
    (F : Finset V) (c : Fin (N + 1) → Bool) :
    (if sameClass a b I t₀ i (F₀, base) (F, c) then pairWeight a b p I t₀ z i (F, c) * G (F, c)
        else 0) =
      layerWeight (finRotate (N + 1)) a b (pins I t₀ i F₀) base *
        ((bern z i F *
            if ∀ v ∈ F, v ∉ {v | (t₀, v) ∈ exposed a b (pins I t₀ i F₀) base} then 1 else 0) *
          (Bernoulli.weight p c * if agrees a b (pins I t₀ i F₀) base c then h F c else 0)) := by
  have hiff := sameClass_iff a b I t₀ i F₀ F base c
  by_cases h1 : agrees a b (pins I t₀ i F₀) base c
  swap
  · rw [ite_eq_right (fun hs => h1 (hiff.mp hs).1), ite_eq_right h1, mul_zero, mul_zero, mul_zero]
  by_cases h2 : ∀ v ∈ F, v ∉ {v | (t₀, v) ∈ exposed a b (pins I t₀ i F₀) base}
  swap
  · rw [ite_eq_right (fun hs => h2 (hiff.mp hs).2.1), ite_eq_right h2, mul_zero, zero_mul, mul_zero]
  rw [ite_eq_left h1, ite_eq_left h2, ← hG F c h1]
  by_cases h3 : ∀ x, ∃ j ∈ killSet I t₀ (exposed a b (pins I t₀ i F₀) base) {v | v = i ∨ v ∈ F},
      (picture a b c).SameCycle x j
  · have hs := hiff.mpr ⟨h1, h2, h3⟩
    have hw : layerWeight (finRotate (N + 1)) a b (pins I t₀ i F₀) base =
        layerWeight (finRotate (N + 1)) a b (pins I t₀ i F) c :=
      congrArg (fun n : ℕ => (2 : ℝ) ^ n) (missingCount_congr hs.1 hs.2)
    rw [ite_eq_left hs, hits, ite_eq_left h3, hw, pairWeight]
    ring
  · rw [ite_eq_right (fun hs => h3 (hiff.mp hs).2.2), hits, ite_eq_right h3]
    ring

/-- The sum over a class, with the free coins resampled. -/
private lemma class_sum (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (z : ℝ) (i : V) (F₀ : Finset V) (base : Fin (N + 1) → Bool) :
    ∃ m : ℝ, ∀ (G : Finset V × (Fin (N + 1) → Bool) → ℝ)
      (h : Finset V → (Fin (N + 1) → Bool) → ℝ),
      (∀ F c, agrees a b (pins I t₀ i F₀) base c →
        hits a b I t₀ (exposed a b (pins I t₀ i F₀) base) {v | v = i ∨ v ∈ F} c * G (F, c) =
          h F c) →
      (∑ y, if sameClass a b I t₀ i (F₀, base) y then pairWeight a b p I t₀ z i y * G y else 0) =
        m * ∑ F, (bern z i F *
            if ∀ v ∈ F, v ∉ {v | (t₀, v) ∈ exposed a b (pins I t₀ i F₀) base} then 1 else 0) *
          ∑ c, Bernoulli.weight p c *
            h F (residualCoins (revealed a b (pins I t₀ i F₀) base) base c) := by
  obtain ⟨m, hm⟩ := sum_agrees a b p (pins I t₀ i F₀) base
  refine ⟨layerWeight (finRotate (N + 1)) a b (pins I t₀ i F₀) base * m, fun G h hG => ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_congr rfl fun c _ => class_summand a b p I t₀ z i F₀ base G h hG F c,
    ← Finset.mul_sum, ← Finset.mul_sum, hm]
  ring

private lemma killed_row (U : Matrix V V ℝ) (i : V) (F : Finset V) (J : Set V)
    (hJ : ∀ v, v ∈ J ↔ v = i ∨ v ∈ F) :
    Matrix.diagonal (fun v => if v ∈ J then (0 : ℝ) else 1) * U =
      Matrix.diagonal (fun v => if v ∈ F then (0 : ℝ) else 1) * U.updateRow i ((0 : ℝ) • U i) := by
  ext v w
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases hv : v = i
  · simp [hJ, hv]
  · by_cases hF : v ∈ F <;> simp [hJ, hv, hF]

private lemma period_substochastic (a b : Fin (N + 1) → V) {p : Fin (N + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) (i : V) (F : Finset V)
    (base : Fin (N + 1) → Bool) :
    MatrixContraction.DoublySubstochastic (periodMatrix a b p I t₀ i F base) :=
  prefix_substochastic _ _ fun _ _ => exposedStep_substochastic _ _ _ _ _ _ _ hp _

/-- The rows of the period matrix at the exposed slots vanish. -/
private lemma period_row (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (I : Set V)
    (t₀ : Fin (N + 1)) (i : V) (F : Finset V) (base : Fin (N + 1) → Bool) (v : V)
    (hv : (t₀, v) ∈ exposed a b (pins I t₀ i F) base) : periodMatrix a b p I t₀ i F base v = 0 := by
  have hturn : finRotate (N + 1) ((finRotate (N + 1) ^ N) t₀) = t₀ := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', finRotate_pow, Schedule.run]
    simp
  have hK (w : V) : exposedStep (finRotate (N + 1)) a b base (pins I t₀ i F) I p
      ((finRotate (N + 1) ^ N) t₀) v w = 0 := by
    have hE : v ∉ holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base
        (pins I t₀ i F) t₀ ∩ I := fun h => h.1 hv
    have hk (D : Set V) (σ : Equiv.Perm V) : killedBetween D
        (holeCut (finRotate (N + 1)) (fun t => Equiv.swap (a t) (b t)) base (pins I t₀ i F) t₀ ∩ I)
        σ v w = 0 := ite_eq_right fun h => hE h.2.1
    simp only [exposedStep, hturn, residualBetween]
    split_ifs <;> simp [hk, Matrix.add_apply, Matrix.smul_apply]
  funext w
  rw [periodMatrix, prefixMatrix, Matrix.mul_apply]
  simp [hK]

/-- In every class the weight of the pairs whose strand of `i` misses the other pins is the first
return probability times the weight of the class. -/
private lemma class_identity (a b : Fin (N + 1) → V) {p : Fin (N + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (i : V) (F₀ : Finset V) (base : Fin (N + 1) → Bool) :
    (∑ y, if sameClass a b I t₀ i (F₀, base) y then
        pairWeight a b p I t₀ z i y * missWeight a b I t₀ z i y else 0) =
      returnValue (periodMatrix a b p I t₀ i F₀ base) z i *
        ∑ y, if sameClass a b I t₀ i (F₀, base) y then pairWeight a b p I t₀ z i y else 0 := by
  set A := exposed a b (pins I t₀ i F₀) base with hA
  set U := periodMatrix a b p I t₀ i F₀ base with hU
  have hiA : (t₀, i) ∉ A := pin_not_exposed a b _ base (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hUA : ∀ v ∈ {v | (t₀, v) ∈ A}, U v = 0 := fun v hv => period_row a b p I t₀ i F₀ base v hv
  obtain ⟨m, hm⟩ := class_sum a b p I t₀ z i F₀ base
  have h1 := hm (fun _ => 1) (fun F c => hits a b I t₀ A {v | v = i ∨ v ∈ F} c)
    (fun F c _ => mul_one _)
  have h2 := hm (missWeight a b I t₀ z i)
    (fun F c => z * (hits a b I t₀ A {v | v = i ∨ v ∈ F} c - hits a b I t₀ A (F : Set V) c))
    (fun F c hc => by
      rw [← hits_split (invariant_of_agrees hc) hiA F, missWeight]
      ring)
  simp only [mul_one] at h1
  rw [h1, h2]
  let lam := (1 - turnKernel (finRotate (N + 1)) t₀ (stepAt a b p I (pins I t₀ i F₀) base) 0).det
  have hJ (J : Set V) : ∑ c, Bernoulli.weight p c * hits a b I t₀ A J
      (residualCoins (revealed a b (pins I t₀ i F₀) base) base c) =
      lam * (1 - Matrix.diagonal (fun v => if v ∈ J then (0 : ℝ) else 1) * U).det :=
    mean_hits a b p I t₀ (pins I t₀ i F₀) base J
  have hz0 := mean_pins U z hiA hUA 0
  have hz1' := mean_pins U z hiA hUA 1
  rw [zero_smul, sub_zero] at hz0
  rw [one_smul, Matrix.updateRow_eq_self] at hz1'
  have hdet := returnValue_det (period_substochastic a b hp I t₀ i F₀ base) hz hz1 i
  rw [← hU] at hdet
  have e1 : ∑ F, (bern z i F * if ∀ v ∈ F, v ∉ {v | (t₀, v) ∈ A} then 1 else 0) *
      ∑ c, Bernoulli.weight p c * hits a b I t₀ A {v | v = i ∨ v ∈ F}
        (residualCoins (revealed a b (pins I t₀ i F₀) base) base c) =
      lam * ((∏ v, if v ∈ {v | (t₀, v) ∈ A} then z else 1) *
        ((1 - z • U).updateRow i (Pi.single i 1)).det) := by
    rw [← hz0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hJ, killed_row U i F {v | v = i ∨ v ∈ F} (fun v => Iff.rfl), zero_smul]
    ring
  have e2 : ∑ F, (bern z i F * if ∀ v ∈ F, v ∉ {v | (t₀, v) ∈ A} then 1 else 0) *
      ∑ c, Bernoulli.weight p c * hits a b I t₀ A (F : Set V)
        (residualCoins (revealed a b (pins I t₀ i F₀) base) base c) =
      lam * ((∏ v, if v ∈ {v | (t₀, v) ∈ A} then z else 1) *
        ((1 - z • U).updateRow i (Pi.single i 1 - U i)).det) := by
    rw [← hz1', Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hJ]
    simp only [Finset.mem_coe]
    ring
  have e3 : ∑ F, (bern z i F * if ∀ v ∈ F, v ∉ {v | (t₀, v) ∈ A} then 1 else 0) *
      ∑ c, Bernoulli.weight p c * (z * (hits a b I t₀ A {v | v = i ∨ v ∈ F}
          (residualCoins (revealed a b (pins I t₀ i F₀) base) base c) -
        hits a b I t₀ A (F : Set V)
          (residualCoins (revealed a b (pins I t₀ i F₀) base) base c))) =
      z * (lam * ((∏ v, if v ∈ {v | (t₀, v) ∈ A} then z else 1) *
        ((1 - z • U).updateRow i (Pi.single i 1)).det) -
      lam * ((∏ v, if v ∈ {v | (t₀, v) ∈ A} then z else 1) *
        ((1 - z • U).updateRow i (Pi.single i 1 - U i)).det)) := by
    rw [← e1, ← e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    have hlin (f g : (Fin (N + 1) → Bool) → ℝ) :
        ∑ c, Bernoulli.weight p c * (z * (f c - g c)) =
          z * (∑ c, Bernoulli.weight p c * f c - ∑ c, Bernoulli.weight p c * g c) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hlin]
    ring
  rw [e1, e3]
  linear_combination (m * lam * ∏ v, if v ∈ {v | (t₀, v) ∈ A} then z else 1) * hdet

/-- The mean of the first return probability over the exposure is the weight of the pairs whose
strand of `i` misses the other pins. -/
private lemma mean_returnValue (a b : Fin (N + 1) → V) {p : Fin (N + 1) → ℝ}
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (i : V) :
    ∑ x : Finset V × (Fin (N + 1) → Bool), pairWeight a b p I t₀ z i x *
        returnValue (periodMatrix a b p I t₀ i x.1 x.2) z i =
      ∑ x, pairWeight a b p I t₀ z i x * missWeight a b I t₀ z i x := by
  have hμ := pairWeight_nonneg a b hp I t₀ hz hz1.le i
  have hE := sameClass_equivalence a b I t₀ i
  rw [← Conditioning.tower _ hμ _ hE (missWeight a b I t₀ z i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : pairWeight a b p I t₀ z i x = 0
  · rw [hx, zero_mul, zero_mul]
  · have hm : Conditioning.mass (pairWeight a b p I t₀ z i) (sameClass a b I t₀ i) x ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (hμ x) (Ne.symm hx))
        (Conditioning.weight_le_mass _ hμ _ hE.refl x))
    have h := class_identity a b hp I t₀ hz hz1 i x.1 x.2
    rw [Conditioning.conditional, h]
    exact congrArg _ (mul_div_cancel_right₀ _ hm).symm

end Assembly

/-- **The field identity.** -/
theorem field_identity (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1)) {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    {i : V} (hi : i ∈ I) :
    let r := (∑ F : Finset V, pinWeight a b p I t₀ z i F *
        ∑ base, layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base *
          returnValue (periodMatrix a b p I t₀ i F base) z i) /
      ∑ F : Finset V, pinWeight a b p I t₀ z i F
    0 ≤ r ∧ downProbability a b p I t₀ z i = r / (1 + r) := by
  have hW (F : Finset V) : 0 < layerPartition (finRotate (N + 1)) a b (pins I t₀ i F) p :=
    lt_of_lt_of_le one_pos (layerPartition_one_le _ _ _ _ _ hp)
  have hpin (F : Finset V) : pinWeight a b p I t₀ z i F =
      bern z i F * layerPartition (finRotate (N + 1)) a b (pins I t₀ i F) p := rfl
  have hpins (F : Finset V) (x : Fin (N + 1) × V) :
      x ∈ pins I t₀ i F ↔ x = (t₀, i) ∨ x ∈ pinSet I t₀ (F : Set V) := by
    simp only [pins, pinSet, Set.mem_ofPred_eq, Prod.ext_iff, Finset.mem_coe]
    tauto
  have hup : ∑ c, Bernoulli.weight p c *
      colorSum (picture a b c) t₀ {x | x.2 ∉ I} z (fun σ => σ (t₀, i) = true) =
      ∑ F : Finset V, pinWeight a b p I t₀ z i F := by
    simp_rw [colorSum_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hpin, layerPartition, Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun c _ => ?_
    rw [colorCount_true _ _ _ _ (hpins F), layerWeight, picture]
    simp only [ite_true]
    ring
  have hdown : ∑ c, Bernoulli.weight p c *
      colorSum (picture a b c) t₀ {x | x.2 ∉ I} z (fun σ => σ (t₀, i) = false) =
      ∑ x : Finset V × (Fin (N + 1) → Bool),
        pairWeight a b p I t₀ z i x * missWeight a b I t₀ z i x := by
    simp_rw [colorSum_eq, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun c _ => ?_
    rw [colorCount_false, colorCount_true _ _ _ _ (hpins F), pairWeight, missWeight, layerWeight,
      picture]
    simp only [Bool.false_eq_true, ite_false]
    ring
  have hsplit (c : Fin (N + 1) → Bool) :
      colorSum (picture a b c) t₀ {x | x.2 ∉ I} z (fun _ => True) =
        colorSum (picture a b c) t₀ {x | x.2 ∉ I} z (fun σ => σ (t₀, i) = false) +
          colorSum (picture a b c) t₀ {x | x.2 ∉ I} z (fun σ => σ (t₀, i) = true) := by
    rw [colorSum, colorSum, colorSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases h : σ (t₀, i) <;> simp
  have hnum : ∑ F : Finset V, pinWeight a b p I t₀ z i F *
      ∑ base, layerMass (finRotate (N + 1)) a b (pins I t₀ i F) p base *
        returnValue (periodMatrix a b p I t₀ i F base) z i =
      ∑ x : Finset V × (Fin (N + 1) → Bool),
        pairWeight a b p I t₀ z i x * missWeight a b I t₀ z i x := by
    rw [← mean_returnValue a b hp I t₀ hz.le hz1 i, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpin, pairWeight, layerMass]
    have := (hW F).ne'
    field_simp
  have hpos : 0 < ∑ F : Finset V, pinWeight a b p I t₀ z i F := by
    refine Finset.sum_pos' (fun F _ => ?_) ⟨∅, Finset.mem_univ _, ?_⟩
    · rw [hpin]
      exact mul_nonneg (bern_nonneg hz.le hz1.le i F) (hW F).le
    · rw [hpin]
      refine mul_pos ?_ (hW ∅)
      simp only [bern, Finset.notMem_empty, ite_false, Finset.card_empty, pow_zero, one_mul]
      exact pow_pos hz _
  have hdown0 : 0 ≤ ∑ x : Finset V × (Fin (N + 1) → Bool),
      pairWeight a b p I t₀ z i x * missWeight a b I t₀ z i x := by
    refine Finset.sum_nonneg fun x _ =>
      mul_nonneg (pairWeight_nonneg a b hp I t₀ hz.le hz1.le i x) (mul_nonneg hz.le ?_)
    split_ifs <;> norm_num
  intro r
  have hr : r = (∑ x : Finset V × (Fin (N + 1) → Bool),
      pairWeight a b p I t₀ z i x * missWeight a b I t₀ z i x) /
        ∑ F : Finset V, pinWeight a b p I t₀ z i F := congrArg (· / _) hnum
  refine ⟨hr ▸ div_nonneg hdown0 hpos.le, ?_⟩
  rw [downProbability]
  simp_rw [hsplit, mul_add]
  rw [Finset.sum_add_distrib, hdown, hup, hr]
  generalize (∑ x : Finset V × (Fin (N + 1) → Bool),
    pairWeight a b p I t₀ z i x * missWeight a b I t₀ z i x) = d at hdown0 ⊢
  generalize (∑ F : Finset V, pinWeight a b p I t₀ z i F) = u at hpos ⊢
  have h1 : d + u ≠ 0 := by positivity
  have h2 : 1 + d / u ≠ 0 := by positivity
  field_simp
  ring

/-- The first return probability as the hitting function of `i`, for a matrix that is
substochastic in rows and columns and vanishes outside `I`. -/
theorem returnValue_hitting (U : Matrix V V ℝ) (hU : MatrixContraction.DoublySubstochastic U)
    (I : Set V) (hUI : ∀ x y, x ∉ I ∨ y ∉ I → U x y = 0) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) {i : V}
    (hi : i ∈ I) :
    0 ≤ returnValue U z i ∧ returnValue U z i ≤ z ∧
      ∃ f : V → ℝ, f i = 1 ∧ (∀ x, x ∉ I → f x = 0) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (1 - z • U.transpose).mulVec f = fun x => if x = i then 1 - returnValue U z i else 0 := by
  have hd := resolvent_det_ne_zero hU hz hz1
  have hg := one_le_green hU hz hz1 i
  have hgp : 0 < (1 - z • U)⁻¹ i i := lt_of_lt_of_le one_pos hg
  set G := (1 - z • U)⁻¹ with hG
  let f : V → ℝ := fun x => G i x / G i i
  have hf0 (x : V) : 0 ≤ f x := div_nonneg (green_nonneg hU hz hz1 i x) hgp.le
  have hfi : f i = 1 := div_self hgp.ne'
  have hq : 1 - returnValue U z i = (G i i)⁻¹ := by rw [returnValue]; ring
  have heq : (1 - z • U.transpose).mulVec f = fun x => if x = i then 1 - returnValue U z i else 0 := by
    have hT : (1 - z • U.transpose) = (1 - z • U).transpose := by simp
    funext x
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul (1 - z • U) hd.isUnit) i) x
    rw [Matrix.mul_apply] at h
    rw [hT, Matrix.mulVec, dotProduct, hq]
    simp only [f, Matrix.transpose_apply, mul_div_assoc', ← Finset.sum_div]
    simp_rw [mul_comm ((1 - z • U) _ x)]
    rw [h, Matrix.one_apply]
    by_cases hx : x = i
    · simp [hx]
    · simp [hx, Ne.symm hx]
  have hstep (x : V) (hx : x ≠ i) : f x = z * ∑ y, U y x * f y := by
    have h := congrFun heq x
    rw [resolvent_apply] at h
    simp only [Matrix.transpose_apply, hx, ite_false] at h
    linarith
  have hf1 (x : V) : f x ≤ 1 := by
    have := Nonempty.intro i
    obtain ⟨m, hm⟩ := Finite.exists_max f
    refine (hm x).trans ?_
    by_cases hmi : m = i
    · rw [hmi, hfi]
    · have h1 : ∑ y, U y m * f y ≤ f m := by
        calc _ ≤ ∑ y, U y m * f m :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hm y) (hU.nonneg y m)
          _ = (∑ y, U y m) * f m := by rw [Finset.sum_mul]
          _ ≤ f m := by nlinarith [hU.col m, hf0 m]
      nlinarith [hstep m hmi, mul_le_mul_of_nonneg_left h1 hz, hf0 m]
  refine ⟨?_, ?_, f, hfi, fun x hx => ?_, fun x => ⟨hf0 x, hf1 x⟩, heq⟩
  · rw [returnValue, sub_nonneg]
    exact inv_le_one_of_one_le₀ hg
  · have h := congrFun heq i
    rw [resolvent_apply, hfi, ite_eq_left rfl] at h
    simp only [Matrix.transpose_apply] at h
    have h1 : ∑ y, U y i * f y ≤ 1 :=
      (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hU.nonneg y i) (hf1 y)).trans
        (hU.col i)
    nlinarith [mul_le_mul_of_nonneg_left h1 hz]
  · rw [hstep x (fun h => hx (h ▸ hi))]
    simp [hUI _ x (Or.inr hx)]

end HeisenbergDyson.Field
