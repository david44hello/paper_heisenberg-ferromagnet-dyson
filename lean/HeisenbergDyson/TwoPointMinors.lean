-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.FieldIdentity

/-!
# Off-diagonal minors: the mean over the coins and the reduction to one period

The minors of `1 - Q A` are differences of determinants `det (1 - D A)`. So the determinant law of the
random permutation matrix and the reduction of the cyclic kernel to one period hold for them too.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair

namespace HeisenbergDyson.Field

open private turnKernel det_turnKernel_finRotate finRotate_pow from HeisenbergDyson.FieldIdentity

section Minors

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The left factor whose determinant contains the minor at `(i, j)`. -/
private def mixed (q : X → ℝ) (i j : X) : Matrix X X ℝ :=
  Matrix.diagonal (Function.update q j 0) - Matrix.single j i (q i)

/-- A minor of `1 - Q A` as a difference of determinants. -/
private lemma adjugate_eq_det_sub (q : X → ℝ) (A : Matrix X X ℝ) {i j : X} (hij : i ≠ j) :
    (1 - Matrix.diagonal q * A).adjugate i j =
      (1 - mixed q i j * A).det - (1 - Matrix.diagonal (Function.update q j 0) * A).det := by
  set B := 1 - Matrix.diagonal q * A with hB
  have h1 : B.updateRow j (Pi.single j 1) = 1 - Matrix.diagonal (Function.update q j 0) * A := by
    ext x y
    by_cases hx : x = j
    · subst hx
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [hB, hx]
  have h2 : (1 - mixed q i j * A).updateRow j ((1 - mixed q i j * A) j + (1 - mixed q i j * A) i) =
      B.updateRow j (Pi.single j 1 + Pi.single i 1) := by
    ext x y
    by_cases hx : x = j
    · subst hx
      simp [mixed, Matrix.sub_mul, Matrix.one_apply, Pi.single_apply, eq_comm, hij, Ne.symm hij]
    · simp [hB, mixed, Matrix.sub_mul, hx, Ne.symm hx]
  have h3 := Matrix.det_updateRow_add_self (1 - mixed q i j * A) hij.symm
  rw [h2, Matrix.det_updateRow_add, h1] at h3
  rw [Matrix.adjugate_apply, ← h3]
  ring

/-- The determinant law passes to the minors. -/
lemma adjugate_law {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (A : Ω → Matrix X X ℝ)
    (h : ∀ D : Matrix X X ℝ, ∑ c, μ c * (1 - D * A c).det = (1 - D * ∑ c, μ c • A c).det)
    (q : X → ℝ) {i j : X} (hij : i ≠ j) :
    ∑ c, μ c * (1 - Matrix.diagonal q * A c).adjugate i j =
      (1 - Matrix.diagonal q * ∑ c, μ c • A c).adjugate i j := by
  rw [adjugate_eq_det_sub q _ hij, ← h, ← h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [adjugate_eq_det_sub q _ hij, mul_sub]

/-- Killing on arrival only and killing on both sides give the same minors at surviving points. -/
lemma adjugate_sandwich (S : Set X) (A : Matrix X X ℝ) {i j : X} (hij : i ≠ j) (hi : i ∈ S)
    (hj : j ∈ S) :
    (1 - Matrix.diagonal (fun x => if x ∈ S then (1 : ℝ) else 0) * A).adjugate i j =
      (1 - Matrix.diagonal (fun x => if x ∈ S then (1 : ℝ) else 0) *
        (A * Matrix.diagonal (fun x => if x ∈ S then (1 : ℝ) else 0))).adjugate i j := by
  set q : X → ℝ := fun x => if x ∈ S then (1 : ℝ) else 0 with hq
  have key (D : Matrix X X ℝ) (hD : D * Matrix.diagonal q = D) (hD' : Matrix.diagonal q * D = D) :
      (1 - D * (A * Matrix.diagonal q)).det = (1 - D * A).det := by
    rw [← Matrix.mul_assoc, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc, hD']
  have hd : Matrix.diagonal (Function.update q j 0) * Matrix.diagonal q =
      Matrix.diagonal (Function.update q j 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : x = j
    · simp [hx]
    · by_cases hxS : x ∈ S <;> simp [hx, hq, hxS]
  have hd' : Matrix.diagonal q * Matrix.diagonal (Function.update q j 0) =
      Matrix.diagonal (Function.update q j 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : x = j
    · simp [hx]
    · by_cases hxS : x ∈ S <;> simp [hx, hq, hxS]
  have hi1 : q i = 1 := ite_eq_left hi
  have hj1 : q j = 1 := ite_eq_left hj
  have hs : Matrix.single j i (q i) * Matrix.diagonal q = Matrix.single j i (q i) := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.single_apply]
    split_ifs with h
    · rw [← h.2, hi1, mul_one]
    · rw [zero_mul]
  have hs' : Matrix.diagonal q * Matrix.single j i (q i) = Matrix.single j i (q i) := by
    ext x y
    rw [Matrix.diagonal_mul, Matrix.single_apply]
    split_ifs with h
    · rw [← h.1, hj1, one_mul]
    · rw [mul_zero]
  rw [adjugate_eq_det_sub q _ hij, adjugate_eq_det_sub q _ hij, key _ hd hd',
    key _ (by rw [mixed, Matrix.sub_mul, hd, hs]) (by rw [mixed, Matrix.mul_sub, hd', hs'])]

end Minors

section Turn

variable {V : Type} [Fintype V] {N : ℕ}

/-- The matrix `R` at the time `t₀` and the identity at all other times. -/
private def atTime (t₀ : Fin (N + 1)) (R : Matrix V V ℝ) :
    Matrix (Fin (N + 1) × V) (Fin (N + 1) × V) ℝ :=
  fun x y => if x.1 = t₀ then (if y.1 = t₀ then R x.2 y.2 else 0) else if x = y then 1 else 0

/-- A left factor at the time `t₀` moves into the last step before `t₀`. -/
private lemma atTime_mul (t₀ : Fin (N + 1)) (R : Matrix V V ℝ) (K : Fin (N + 1) → Matrix V V ℝ) :
    atTime t₀ R * turnKernel (finRotate (N + 1)) t₀ K (fun _ => 1) =
      turnKernel (finRotate (N + 1)) t₀
        (fun t => if finRotate (N + 1) t = t₀ then R * K t else K t) (fun _ => 1) := by
  ext ⟨u, v⟩ ⟨t, w⟩
  rw [Matrix.mul_apply]
  by_cases hu : u = t₀
  · subst hu
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun u' _ hu' => by simp [atTime, hu'])
      (by simp)]
    by_cases ht : u = finRotate (N + 1) t
    · have ht' : finRotate (N + 1) t = u := ht.symm
      simp only [atTime, turnKernel, ite_true, ht', one_mul, Matrix.mul_apply]
    · simp only [atTime, turnKernel, ite_true, ht, ite_false, mul_zero, Finset.sum_const_zero]
  · rw [Finset.sum_eq_single (u, v) (fun y _ hy => by simp [atTime, hu, Ne.symm hy]) (by simp)]
    simp only [atTime, turnKernel, hu, ite_false, ite_true, one_mul]
    by_cases ht : u = finRotate (N + 1) t
    · have ht' : finRotate (N + 1) t ≠ t₀ := fun h => hu (ht.trans h)
      simp only [ht, ite_true, ht', ite_false]
    · simp only [ht, ite_false]

private lemma prefix_atTime (t₀ : Fin (N + 1)) (R : Matrix V V ℝ)
    (K : Fin (N + 1) → Matrix V V ℝ) :
    prefixMatrix (fun l => (fun t => if finRotate (N + 1) t = t₀ then R * K t else K t)
        ((finRotate (N + 1) ^ l) t₀)) (N + 1) =
      R * prefixMatrix (fun l => K ((finRotate (N + 1) ^ l) t₀)) (N + 1) := by
  have hs (l : ℕ) : finRotate (N + 1) ((finRotate (N + 1) ^ l) t₀) = Schedule.run t₀ (l + 1) := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', finRotate_pow]
  have hlow : ∀ n ≤ N, prefixMatrix (fun l => (fun t => if finRotate (N + 1) t = t₀ then R * K t
      else K t) ((finRotate (N + 1) ^ l) t₀)) n =
      prefixMatrix (fun l => K ((finRotate (N + 1) ^ l) t₀)) n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hne : Schedule.run t₀ (n + 1) ≠ t₀ := by
        intro h
        have := Schedule.run_inj t₀ (le_refl (N + 1)) (Set.mem_Iio.mpr (by omega : n + 1 < N + 1))
          (Set.mem_Iio.mpr (Nat.succ_pos N)) (h.trans (Schedule.run_zero t₀).symm)
        omega
      simp only [prefixMatrix]
      rw [ih (by omega), hs, ite_eq_right hne]
  have hturn : Schedule.run t₀ (N + 1) = t₀ := by simp [Schedule.run]
  rw [prefixMatrix, prefixMatrix, hlow N le_rfl, ← Matrix.mul_assoc]
  congr 1
  beta_reduce
  rw [hs, ite_eq_left hturn]

/-- The determinant of the cyclic kernel with a left factor at the time `t₀`. -/
private lemma det_atTime (t₀ : Fin (N + 1)) (R : Matrix V V ℝ) (K : Fin (N + 1) → Matrix V V ℝ) :
    (1 - atTime t₀ R * turnKernel (finRotate (N + 1)) t₀ K (fun _ => 1)).det =
      (1 - turnKernel (finRotate (N + 1)) t₀ K 0).det *
        (1 - R * prefixMatrix (fun l => K ((finRotate (N + 1) ^ l) t₀)) (N + 1)).det := by
  have h0 : turnKernel (finRotate (N + 1)) t₀
      (fun t => if finRotate (N + 1) t = t₀ then R * K t else K t) 0 =
      turnKernel (finRotate (N + 1)) t₀ K 0 := by
    ext ⟨u, v⟩ ⟨t, w⟩
    simp only [turnKernel, Pi.zero_apply]
    by_cases hu : u = t₀
    · simp [hu]
    · by_cases ht : u = finRotate (N + 1) t
      · have ht' : finRotate (N + 1) t ≠ t₀ := fun h => hu (ht.trans h)
        simp only [ht, ht', ite_false]
      · simp only [ht, ite_false]
  rw [atTime_mul, det_turnKernel_finRotate, h0, prefix_atTime, Matrix.diagonal_one, Matrix.one_mul]

/-- **The minors of the cyclic kernel** at the time `t₀` are the minors over one period, up to the
factor of the determinants. -/
lemma adjugate_turnKernel (t₀ : Fin (N + 1)) (K : Fin (N + 1) → Matrix V V ℝ) {i j : V}
    (hij : i ≠ j) :
    (1 - turnKernel (finRotate (N + 1)) t₀ K (fun _ => 1)).adjugate (t₀, i) (t₀, j) =
      (1 - turnKernel (finRotate (N + 1)) t₀ K 0).det *
        (1 - prefixMatrix (fun l => K ((finRotate (N + 1) ^ l) t₀)) (N + 1)).adjugate i j := by
  have hij' : ((t₀, i) : Fin (N + 1) × V) ≠ (t₀, j) := fun h => hij (congrArg Prod.snd h)
  have h1 : Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) ((t₀, j) : Fin (N + 1) × V) 0) =
      atTime t₀ (Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) j 0)) := by
    ext ⟨u, v⟩ ⟨t, w⟩
    simp only [atTime, Matrix.diagonal_apply, Function.update_apply, Prod.mk.injEq]
    by_cases hu : u = t₀
    · subst hu
      by_cases ht : t = u
      · subst ht
        simp
      · simp [ht, Ne.symm ht]
    · simp [hu]
  have h2 : mixed (fun _ => (1 : ℝ)) ((t₀, i) : Fin (N + 1) × V) (t₀, j) =
      atTime t₀ (mixed (fun _ => (1 : ℝ)) i j) := by
    rw [mixed, h1]
    ext ⟨u, v⟩ ⟨t, w⟩
    simp only [atTime, mixed, Matrix.sub_apply, Matrix.single_apply, Prod.mk.injEq]
    by_cases hu : u = t₀
    · subst hu
      by_cases ht : t = u
      · subst ht
        simp
      · simp [ht, Ne.symm ht]
    · simp [hu, Ne.symm hu]
  have e1 := adjugate_eq_det_sub (fun _ => (1 : ℝ))
    (turnKernel (finRotate (N + 1)) t₀ K (fun _ => 1)) hij'
  have e2 := adjugate_eq_det_sub (fun _ => (1 : ℝ))
    (prefixMatrix (fun l => K ((finRotate (N + 1) ^ l) t₀)) (N + 1)) hij
  rw [Matrix.diagonal_one, Matrix.one_mul] at e1 e2
  rw [e1, e2, h2, h1, det_atTime, det_atTime]
  ring

end Turn

end HeisenbergDyson.Field
