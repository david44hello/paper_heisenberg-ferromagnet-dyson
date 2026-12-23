-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PulseZeros
public import HeisenbergDyson.PartitionBridge
public import HeisenbergDyson.SpinRotation

@[expose] public section

/-!
# Traces of spin operators as traces over colorings of slots

A site of spin `ℓ / 2` is the symmetric part of `ℓ` slots of spin `1 / 2`. The trace of a product of
exchange semigroups and exponentials of fields over the spins is the trace of the same product over the
colorings of the slots, with the symmetrizer in every layer.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open OAI.Heisenberg HeisenbergDyson.LeeYang

open HeisenbergDyson (atSite_mul atSite_commute totalSpin_isHermitian matrix_commute_exp_left matrix_commute_exp_right hasDerivAt_matrix_exp_smul_right hasDerivAt_matrix_exp_smul_left exp_neg_mul_exp exp_unitary_conjTranspose exp_unitary_mul_conjTranspose exp_unitary_conjTranspose_mul exp_conj_rot exp_conj_rot_other)

namespace HeisenbergDyson

variable {X : Type} [Fintype X]

/-- `∑_x v_x S_x^a` on the spins. -/
def spinField (ℓ : ℕ) (a : Fin 3) (v : X → ℂ) : Observable X ℓ :=
  ∑ x, v x • atSite x (spinMatrix ℓ a)

/-- `∑_i v_i s_i^a` on the slots, the coefficient of a slot is that of its site. -/
def slotField (ℓ : ℕ) (a : Fin 3) (v : X → ℂ) :
    Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ :=
  ∑ i : X × Fin ℓ, v i.1 • atSlot i (slotSpin a)

/-! ### Helper lemmas for matrix exponentials, reindexing, and traces -/

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_transpose {m n : Type*} (A : Matrix m n ℝ) :
    (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
  ext i j
  rfl

private lemma map_ofReal_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℝ).map Complex.ofReal = (1 : Matrix m m ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma map_ofReal_reindex {m n : Type*} (e : m ≃ n) (A : Matrix m m ℝ) :
    (Matrix.reindex e e A).map Complex.ofReal = Matrix.reindex e e (A.map Complex.ofReal) := by
  ext i j
  rfl

private lemma trace_reindex {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (A : Matrix m m R) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => A i i)

private lemma list_ofFn_smul_prod {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ {k : ℕ} (α : Fin k → ℂ) (F : Fin k → Matrix I I ℂ),
      (List.ofFn fun u => α u • F u).prod = (∏ u, α u) • (List.ofFn F).prod
  | 0, _, _ => by simp
  | k + 1, α, F => by
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [list_ofFn_smul_prod (fun u => α u.succ) (fun u => F u.succ)]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma reindex_ofFn_prod {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    ∀ {k : ℕ} (F : Fin k → Matrix m m ℂ),
      Matrix.reindex e e (List.ofFn F).prod =
        (List.ofFn fun u => Matrix.reindex e e (F u)).prod
  | 0, _ => by
    simp only [List.ofFn_zero, List.prod_nil]
    exact (Matrix.reindexAlgEquiv ℂ ℂ e).map_one
  | k + 1, F => by
    simp only [List.ofFn_succ, List.prod_cons]
    change (Matrix.reindexAlgEquiv ℂ ℂ e) (F 0 * (List.ofFn fun u => F u.succ).prod) = _
    rw [map_mul]
    exact congrArg (Matrix.reindex e e (F 0) * ·) (reindex_ofFn_prod e fun u => F u.succ)

private lemma layers_mul_W {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (W : Matrix p q ℂ) (hW : Wᵀ * W = 1) :
    ∀ {k : ℕ} (A : Fin k → Matrix p p ℂ) (B : Fin k → Matrix q q ℂ),
      (∀ u, A u * W = W * B u) →
      (List.ofFn fun u => W * Wᵀ * A u).prod * W = W * (List.ofFn B).prod
  | 0, _, _, _ => by simp
  | k + 1, A, B, hAB => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [Matrix.mul_assoc,
      layers_mul_W W hW (fun u => A u.succ) (fun u => B u.succ) (fun u => hAB u.succ)]
    calc W * Wᵀ * A 0 * (W * (List.ofFn fun u => B u.succ).prod)
        = W * Wᵀ * (A 0 * W) * (List.ofFn fun u => B u.succ).prod := by
          simp only [Matrix.mul_assoc]
      _ = W * Wᵀ * (W * B 0) * (List.ofFn fun u => B u.succ).prod := by rw [hAB 0]
      _ = W * (Wᵀ * W) * (B 0 * (List.ofFn fun u => B u.succ).prod) := by
          simp only [Matrix.mul_assoc]
      _ = W * (B 0 * (List.ofFn fun u => B u.succ).prod) := by rw [hW, Matrix.mul_one]

private lemma trace_intertwined_layers {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (W : Matrix p q ℂ) (hW : Wᵀ * W = 1) :
    ∀ {k : ℕ}, 0 < k → (A : Fin k → Matrix p p ℂ) → (B : Fin k → Matrix q q ℂ) →
      (∀ u, A u * W = W * B u) →
      (List.ofFn fun u => W * Wᵀ * A u).prod.trace = (List.ofFn B).prod.trace
  | 0, hk, _, _, _ => absurd hk (Nat.not_lt_zero 0)
  | m + 1, _, A, B, hAB => by
    simp only [List.ofFn_succ, List.prod_cons]
    have htail := layers_mul_W W hW (fun u => A u.succ) (fun u => B u.succ) (fun u => hAB u.succ)
    calc (W * Wᵀ * A 0 * (List.ofFn fun u => W * Wᵀ * A u.succ).prod).trace
        = (W * (Wᵀ * A 0 * (List.ofFn fun u => W * Wᵀ * A u.succ).prod)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Wᵀ * A 0 * (List.ofFn fun u => W * Wᵀ * A u.succ).prod) * W).trace :=
          Matrix.trace_mul_comm W _
      _ = (Wᵀ * A 0 * ((List.ofFn fun u => W * Wᵀ * A u.succ).prod * W)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Wᵀ * A 0 * (W * (List.ofFn fun u => B u.succ).prod)).trace := by rw [htail]
      _ = (Wᵀ * (A 0 * W) * (List.ofFn fun u => B u.succ).prod).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Wᵀ * (W * B 0) * (List.ofFn fun u => B u.succ).prod).trace := by rw [hAB 0]
      _ = ((Wᵀ * W) * (B 0 * (List.ofFn fun u => B u.succ).prod)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (B 0 * (List.ofFn fun u => B u.succ).prod).trace := by rw [hW, Matrix.one_mul]

section ExpTools
open scoped Matrix.Norms.Operator

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (f' : ι → ℂ)
    (t : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma hasDerivAt_matrix_exp_entry_right {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (i j : m) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) i j) ((NormedSpace.exp (t • A) * A) i j) t := by
  let L : Matrix m m ℂ →L[ℝ] ℂ :=
    ({ toFun := fun M => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix m m ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_exp_smul_right A t)

private lemma hasDerivAt_matrix_exp_entry_left {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (i j : m) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) i j) ((A * NormedSpace.exp (t • A)) i j) t := by
  let L : Matrix m m ℂ →L[ℝ] ℂ :=
    ({ toFun := fun M => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix m m ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_exp_smul_left A t)

private lemma triple_mul_apply {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m m ℂ) (W : Matrix m n ℂ) (N : Matrix n n ℂ) (i : m) (j : n) :
    (M * W * N) i j = ∑ q : n, ∑ p : m, M i p * W p q * N q j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

private lemma exp_intertwines {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {W : Matrix m n ℂ} (h : A * W = W * B) :
    NormedSpace.exp A * W = W * NormedSpace.exp B := by
  have hconst : NormedSpace.exp A * W * NormedSpace.exp (-B) = W := by
    ext i j
    let g : ℝ → ℂ := fun u => (NormedSpace.exp (u • A) * W * NormedSpace.exp (u • (-B))) i j
    have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hg_eq : g = fun u => ∑ q : n, ∑ p : m,
          NormedSpace.exp (u • A) i p * W p q * NormedSpace.exp (u • (-B)) q j := by
        funext u
        exact triple_mul_apply _ _ _ i j
      rw [hg_eq]
      have hd : HasDerivAt
          (fun u => ∑ q : n, ∑ p : m,
            NormedSpace.exp (u • A) i p * W p q * NormedSpace.exp (u • (-B)) q j)
          (∑ q : n, ∑ p : m,
            ((NormedSpace.exp (t • A) * A) i p * W p q * NormedSpace.exp (t • (-B)) q j +
              NormedSpace.exp (t • A) i p * W p q * ((-B) * NormedSpace.exp (t • (-B))) q j)) t := by
        refine hasDerivAt_finset_sum Finset.univ _ _ t fun q _ =>
          hasDerivAt_finset_sum Finset.univ _ _ t fun p _ => ?_
        exact ((hasDerivAt_matrix_exp_entry_right A i p t).mul_const (W p q)).mul
          (hasDerivAt_matrix_exp_entry_left (-B) q j t)
      have hzero :
          (∑ q : n, ∑ p : m,
            ((NormedSpace.exp (t • A) * A) i p * W p q * NormedSpace.exp (t • (-B)) q j +
              NormedSpace.exp (t • A) i p * W p q * ((-B) * NormedSpace.exp (t • (-B))) q j)) = 0 := by
        have hmat : NormedSpace.exp (t • A) * A * W * NormedSpace.exp (t • (-B)) +
            NormedSpace.exp (t • A) * W * ((-B) * NormedSpace.exp (t • (-B))) = 0 := by
          have h1 : NormedSpace.exp (t • A) * A * W * NormedSpace.exp (t • (-B)) =
              NormedSpace.exp (t • A) * W * B * NormedSpace.exp (t • (-B)) := by
            calc NormedSpace.exp (t • A) * A * W * NormedSpace.exp (t • (-B))
                = NormedSpace.exp (t • A) * (A * W) * NormedSpace.exp (t • (-B)) := by
                  simp only [Matrix.mul_assoc]
              _ = NormedSpace.exp (t • A) * (W * B) * NormedSpace.exp (t • (-B)) := by rw [h]
              _ = NormedSpace.exp (t • A) * W * B * NormedSpace.exp (t • (-B)) := by
                  simp only [Matrix.mul_assoc]
          rw [h1]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
        have hij := congr_fun (congr_fun hmat i) j
        rw [Matrix.add_apply, Matrix.zero_apply, triple_mul_apply, triple_mul_apply,
          ← Finset.sum_add_distrib] at hij
        simpa only [← Finset.sum_add_distrib] using hij
      rwa [hzero] at hd
    have h10 : g 1 = g 0 :=
      is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
    simpa [g, NormedSpace.exp_zero] using h10
  calc NormedSpace.exp A * W
      = NormedSpace.exp A * W * (NormedSpace.exp (-B) * NormedSpace.exp B) := by
        rw [exp_neg_mul_exp, Matrix.mul_one]
    _ = (NormedSpace.exp A * W * NormedSpace.exp (-B)) * NormedSpace.exp B := by
        simp only [Matrix.mul_assoc]
    _ = W * NormedSpace.exp B := by rw [hconst]

private lemma reindex_exp_complex {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℂ) :
    Matrix.reindex e e (NormedSpace.exp A) = NormedSpace.exp (Matrix.reindex e e A) := by
  let P : Matrix n m ℂ := Matrix.of fun i j => if e.symm i = j then 1 else 0
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [ite_true, one_mul]
      by_cases h : i = j
      · subst h; simp
      · have h' : e.symm j ≠ e.symm i := fun h1 => h (e.symm.injective h1).symm
        simp [h, h']
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPconj : ∀ M : Matrix m m ℂ, P * M * Pᵀ = Matrix.reindex e e M := by
    intro M
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hAP : Matrix.reindex e e A * P = P * A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [P, Matrix.of_apply]
    calc ∑ k : n, A (e.symm i) (e.symm k) * (if e.symm k = j then 1 else 0)
        = A (e.symm i) j := by
          rw [Finset.sum_eq_single (e j)]
          · simp
          · intro k _ hk
            have h' : e.symm k ≠ j := fun h1 => hk (by rw [← h1, Equiv.apply_symm_apply])
            simp [h']
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ k : m, (if e.symm i = k then 1 else 0) * A k j := by
          rw [Finset.sum_eq_single (e.symm i)]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
  have hexp := exp_intertwines hAP
  calc Matrix.reindex e e (NormedSpace.exp A)
      = P * NormedSpace.exp A * Pᵀ := (hPconj (NormedSpace.exp A)).symm
    _ = NormedSpace.exp (Matrix.reindex e e A) * P * Pᵀ := by rw [← hexp]
    _ = NormedSpace.exp (Matrix.reindex e e A) * (P * Pᵀ) := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (Matrix.reindex e e A) := by rw [hPPt, Matrix.mul_one]

private lemma exp_add_real_smul_one {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (r : ℝ) :
    NormedSpace.exp (A + (r : ℂ) • 1) = Complex.exp (r : ℂ) • NormedSpace.exp A := by
  let B : Matrix m m ℂ := A + (r : ℂ) • 1
  have hconst : NormedSpace.exp B * NormedSpace.exp (-A) =
      Complex.exp (r : ℂ) • 1 := by
    ext i j
    let f : ℝ → ℂ := fun u =>
      (NormedSpace.exp (u • B) * NormedSpace.exp (u • (-A))) i j
    let g : ℝ → ℂ := fun u => f u * Complex.exp (-((u : ℂ) * (r : ℂ)))
    have hf : ∀ t : ℝ, HasDerivAt f ((r : ℂ) * f t) t := by
      intro t
      have hf_eq : f = fun u : ℝ => ∑ p : m,
          NormedSpace.exp (u • B) i p * NormedSpace.exp (u • (-A)) p j := by
        funext u; simp only [f, Matrix.mul_apply]
      rw [hf_eq]
      have hd : HasDerivAt
          (fun u : ℝ => ∑ p : m,
            NormedSpace.exp (u • B) i p * NormedSpace.exp (u • (-A)) p j)
          (∑ p : m,
            ((NormedSpace.exp (t • B) * B) i p * NormedSpace.exp (t • (-A)) p j +
              NormedSpace.exp (t • B) i p * ((-A) * NormedSpace.exp (t • (-A))) p j)) t := by
        refine hasDerivAt_finset_sum Finset.univ _ _ t fun p _ => ?_
        exact (hasDerivAt_matrix_exp_entry_right B i p t).mul
          (hasDerivAt_matrix_exp_entry_left (-A) p j t)
      have hval :
          (∑ p : m,
            ((NormedSpace.exp (t • B) * B) i p * NormedSpace.exp (t • (-A)) p j +
              NormedSpace.exp (t • B) i p * ((-A) * NormedSpace.exp (t • (-A))) p j)) =
            (r : ℂ) * f t := by
        have hmat :
            (NormedSpace.exp (t • B) * B) * NormedSpace.exp (t • (-A)) +
              NormedSpace.exp (t • B) * ((-A) * NormedSpace.exp (t • (-A))) =
            (r : ℂ) • (NormedSpace.exp (t • B) * NormedSpace.exp (t • (-A))) := by
          simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          abel
        have hij := congr_fun (congr_fun hmat i) j
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        change ((NormedSpace.exp (t • B) * B) * NormedSpace.exp (t • (-A))) i j +
            (NormedSpace.exp (t • B) * ((-A) * NormedSpace.exp (t • (-A)))) i j =
          (r : ℂ) * f t at hij
        rw [← hij, Finset.sum_add_distrib]
        rfl
      rwa [hval] at hd
    have he : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-((u : ℂ) * (r : ℂ))))
        (Complex.exp (-((t : ℂ) * (r : ℂ))) * -(r : ℂ)) t := by
      intro t
      have hr : HasDerivAt (fun u : ℝ => Real.exp (-(u * r)))
          (Real.exp (-(t * r)) * (-r)) t := by
        have h0 : HasDerivAt (fun u : ℝ => u * (-r)) (-r) t := by
          simpa using (hasDerivAt_id t).mul_const (-r)
        have hfun : (fun u : ℝ => -(u * r)) = (fun u : ℝ => u * (-r)) := by
          funext u; ring
        have h1 : HasDerivAt (fun u : ℝ => -(u * r)) (-r) t := by
          rwa [hfun]
        exact h1.exp
      have hc : HasDerivAt (fun u : ℝ => (Real.exp (-(u * r)) : ℂ))
          ((Real.exp (-(t * r)) * (-r) : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
      simpa [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg] using hc
    have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have h1 := (hf t).mul (he t)
      have h0 : (r : ℂ) * f t * Complex.exp (-((t : ℂ) * (r : ℂ))) +
          f t * (Complex.exp (-((t : ℂ) * (r : ℂ))) * -(r : ℂ)) = 0 := by ring
      rwa [h0] at h1
    have h10 : g 1 = g 0 :=
      is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
    have h10' : (NormedSpace.exp B * NormedSpace.exp (-A)) i j *
        Complex.exp (-(r : ℂ)) = (1 : Matrix m m ℂ) i j := by
      simpa [g, f, NormedSpace.exp_zero] using h10
    calc (NormedSpace.exp B * NormedSpace.exp (-A)) i j
        = ((NormedSpace.exp B * NormedSpace.exp (-A)) i j *
            Complex.exp (-(r : ℂ))) * Complex.exp (r : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (1 : Matrix m m ℂ) i j * Complex.exp (r : ℂ) := by rw [h10']
      _ = (Complex.exp (r : ℂ) • (1 : Matrix m m ℂ)) i j := by
          simp [Matrix.smul_apply, mul_comm]
  calc NormedSpace.exp B
      = NormedSpace.exp B * (NormedSpace.exp (-A) * NormedSpace.exp A) := by
        rw [exp_neg_mul_exp, Matrix.mul_one]
    _ = (NormedSpace.exp B * NormedSpace.exp (-A)) * NormedSpace.exp A := by
        simp only [Matrix.mul_assoc]
    _ = Complex.exp (r : ℂ) • NormedSpace.exp A := by
        rw [hconst, Matrix.smul_mul, Matrix.one_mul]

private lemma totalSpin_comm_atSite (ℓ : ℕ) (x : X) (a b : Fin 3) :
    (totalSpin ℓ a : Observable X ℓ) * atSite x (spinMatrix ℓ b) -
      atSite x (spinMatrix ℓ b) * totalSpin ℓ a =
      atSite x (spinMatrix ℓ a * spinMatrix ℓ b - spinMatrix ℓ b * spinMatrix ℓ a) := by
  rw [totalSpin, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single x]
  · rw [atSite_mul, atSite_mul, ← atSite_sub]
  · intro y _ hy
    rw [(atSite_commute hy (spinMatrix ℓ a) (spinMatrix ℓ b)).eq, sub_self]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

private lemma totalSpin_commute_atSite_self (ℓ : ℕ) (x : X) (a : Fin 3) :
    Commute (totalSpin ℓ a : Observable X ℓ) (atSite x (spinMatrix ℓ a)) := by
  rw [commute_iff_eq, ← sub_eq_zero, totalSpin_comm_atSite, sub_self]
  ext σ τ
  simp [atSite]

private lemma exists_axes_aux (X : Type) [Fintype X] (ℓ : ℕ) :
    ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ (x : X) (a : Fin 3),
        U * atSite x (spinMatrix ℓ (a + 1)) * Uᴴ = atSite x (spinMatrix ℓ a)) ∧
      ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U := by
  let θ : ℝ := Real.pi / 2
  let U₀ : Observable X ℓ := NormedSpace.exp (θ • (Complex.I • totalSpin ℓ 0))
  let U₁ : Observable X ℓ := NormedSpace.exp (θ • (Complex.I • totalSpin ℓ 1))
  let U : Observable X ℓ := U₁ * U₀
  have hU₀_mul : U₀ * U₀ᴴ = 1 :=
    exp_unitary_mul_conjTranspose (totalSpin_isHermitian (X := X) (ℓ := ℓ) 0) θ
  have hU₀_mul' : U₀ᴴ * U₀ = 1 :=
    exp_unitary_conjTranspose_mul (totalSpin_isHermitian (X := X) (ℓ := ℓ) 0) θ
  have hU₁_mul : U₁ * U₁ᴴ = 1 :=
    exp_unitary_mul_conjTranspose (totalSpin_isHermitian (X := X) (ℓ := ℓ) 1) θ
  have hU₁_mul' : U₁ᴴ * U₁ = 1 :=
    exp_unitary_conjTranspose_mul (totalSpin_isHermitian (X := X) (ℓ := ℓ) 1) θ
  have hU₀_conj : U₀ᴴ = NormedSpace.exp (θ • (-(Complex.I • totalSpin ℓ 0))) :=
    exp_unitary_conjTranspose (totalSpin_isHermitian (X := X) (ℓ := ℓ) 0) θ
  have hU₁_conj : U₁ᴴ = NormedSpace.exp (θ • (-(Complex.I • totalSpin ℓ 1))) :=
    exp_unitary_conjTranspose (totalSpin_isHermitian (X := X) (ℓ := ℓ) 1) θ
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · calc U * Uᴴ = U₁ * (U₀ * U₀ᴴ) * U₁ᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₀_mul, Matrix.mul_one, hU₁_mul]
  · calc Uᴴ * U = U₀ᴴ * (U₁ᴴ * U₁) * U₀ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₁_mul', Matrix.mul_one, hU₀_mul']
  · intro x a
    have h01 : (totalSpin ℓ 0 : Observable X ℓ) * atSite x (spinMatrix ℓ 1) -
        atSite x (spinMatrix ℓ 1) * totalSpin ℓ 0 = Complex.I • atSite x (spinMatrix ℓ 2) := by
      rw [totalSpin_comm_atSite, spin_commutator_12, atSite_smul]
    have h02 : (totalSpin ℓ 0 : Observable X ℓ) * atSite x (spinMatrix ℓ 2) -
        atSite x (spinMatrix ℓ 2) * totalSpin ℓ 0 = -(Complex.I • atSite x (spinMatrix ℓ 1)) := by
      rw [totalSpin_comm_atSite, ← neg_sub (spinMatrix ℓ 2 * spinMatrix ℓ 0),
        spin_commutator_31, ← neg_one_smul ℂ, atSite_smul, atSite_smul, neg_one_smul]
    have h12 : (totalSpin ℓ 1 : Observable X ℓ) * atSite x (spinMatrix ℓ 2) -
        atSite x (spinMatrix ℓ 2) * totalSpin ℓ 1 = Complex.I • atSite x (spinMatrix ℓ 0) := by
      rw [totalSpin_comm_atSite, spin_commutator_23, atSite_smul]
    have h10 : (totalSpin ℓ 1 : Observable X ℓ) * atSite x (spinMatrix ℓ 0) -
        atSite x (spinMatrix ℓ 0) * totalSpin ℓ 1 = -(Complex.I • atSite x (spinMatrix ℓ 2)) := by
      rw [totalSpin_comm_atSite, ← neg_sub (spinMatrix ℓ 0 * spinMatrix ℓ 1),
        spin_commutator_12, ← neg_one_smul ℂ, atSite_smul, atSite_smul, neg_one_smul]
    have hU_conj (M : Observable X ℓ) : U * M * Uᴴ = U₁ * (U₀ * M * U₀ᴴ) * U₁ᴴ := by
      simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    fin_cases a
    · change U * atSite x (spinMatrix ℓ 1) * Uᴴ = atSite x (spinMatrix ℓ 0)
      rw [hU_conj]
      have step1 : U₀ * atSite x (spinMatrix ℓ 1) * U₀ᴴ = -(atSite x (spinMatrix ℓ 2)) := by
        rw [hU₀_conj]
        simpa [θ, Real.cos_pi_div_two, Real.sin_pi_div_two] using exp_conj_rot h01 h02 θ
      rw [step1, Matrix.mul_neg, Matrix.neg_mul, hU₁_conj]
      simpa [θ, Real.cos_pi_div_two, Real.sin_pi_div_two] using
        congrArg Neg.neg (exp_conj_rot h12 h10 θ)
    · change U * atSite x (spinMatrix ℓ 2) * Uᴴ = atSite x (spinMatrix ℓ 1)
      rw [hU_conj]
      have step1 : U₀ * atSite x (spinMatrix ℓ 2) * U₀ᴴ = atSite x (spinMatrix ℓ 1) := by
        rw [hU₀_conj]
        simpa [θ, Real.cos_pi_div_two, Real.sin_pi_div_two] using exp_conj_rot_other h01 h02 θ
      rw [step1]
      have hcomm : Commute U₁ (atSite x (spinMatrix ℓ 1)) := by
        apply matrix_commute_exp_left
        rw [commute_iff_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          (totalSpin_commute_atSite_self ℓ x 1).eq]
      rw [hcomm.eq, Matrix.mul_assoc, hU₁_mul, Matrix.mul_one]
    · change U * atSite x (spinMatrix ℓ 0) * Uᴴ = atSite x (spinMatrix ℓ 2)
      rw [hU_conj]
      have step1 : U₀ * atSite x (spinMatrix ℓ 0) * U₀ᴴ = atSite x (spinMatrix ℓ 0) := by
        have hcomm : Commute U₀ (atSite x (spinMatrix ℓ 0)) := by
          apply matrix_commute_exp_left
          rw [commute_iff_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            (totalSpin_commute_atSite_self ℓ x 0).eq]
        rw [hcomm.eq, Matrix.mul_assoc, hU₀_mul, Matrix.mul_one]
      rw [step1, hU₁_conj]
      simpa [θ, Real.cos_pi_div_two, Real.sin_pi_div_two] using exp_conj_rot_other h12 h10 θ
  · intro G hG
    have hG0 : Commute G U₀ := by
      apply matrix_commute_exp_right
      rw [commute_iff_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        (hG 0).eq]
    have hG1 : Commute G U₁ := by
      apply matrix_commute_exp_right
      rw [commute_iff_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        (hG 1).eq]
    exact hG1.mul_right hG0

end ExpTools

/-! ### Slot-to-spin embedding and field intertwining -/

private lemma tensor_apply {α β : Type} (M : X → Matrix α β ℝ) (a : X → α) (b : X → β) :
    TensorMatrix.tensor M a b = ∏ x, M x (a x) (b x) := rfl

private lemma basis_tensor_isometry (ℓ : ℕ) :
    (TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ))ᵀ *
      TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ) = 1 := by
  ext k m
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, tensor_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (x : X) (a : SpinSlots.Config ℓ) =>
      SpinSlots.basis ℓ a (k x) * SpinSlots.basis ℓ a (m x))]
  have h1 (x : X) :
      ∑ a : SpinSlots.Config ℓ, SpinSlots.basis ℓ a (k x) * SpinSlots.basis ℓ a (m x) =
        if k x = m x then (1 : ℝ) else 0 := by
    have ho := congr_fun (congr_fun (SpinSlots.basis_orthonormal ℓ) (k x)) (m x)
    by_cases h : k x = m x
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, h] using ho
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, h] using ho
  simp_rw [h1]
  by_cases hkm : k = m
  · subst hkm; simp
  · rw [if_neg hkm]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hkm
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

private lemma onsite_apply_gen {α : Type} [DecidableEq α] (x : X) (A : Matrix α α ℝ)
    (σ τ : X → α) :
    TensorMatrix.onsite x A σ τ = if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0 := by
  rw [TensorMatrix.local_entry]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    rw [h j (Finset.ne_of_mem_erase hj), Matrix.one_apply_eq]
  · push_neg at h
    rcases h with ⟨j, hj, hne⟩
    have hzero : (∏ y ∈ Finset.univ.erase x, (1 : Matrix α α ℝ) (σ y) (τ y)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact Matrix.one_apply_ne hne
    rw [hzero, mul_zero]

private lemma onsite_intertwines (ℓ : ℕ) (x : X)
    (A : Matrix (SpinSlots.Config ℓ) (SpinSlots.Config ℓ) ℝ)
    (B : Matrix (SpinSlots.Level ℓ) (SpinSlots.Level ℓ) ℝ)
    (hAB : A * SpinSlots.basis ℓ = SpinSlots.basis ℓ * B) :
    TensorMatrix.onsite x A * TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ) =
      TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ) * TensorMatrix.onsite x B :=
  TensorMatrix.local_intertwines x (SpinSlots.basis ℓ) A B hAB

private lemma lowering_intertwines (ℓ : ℕ) :
    (SpinSlots.raising ℓ)ᵀ * SpinSlots.basis ℓ =
      SpinSlots.basis ℓ * (SpinSlots.physicalPlus ℓ)ᵀ := by
  ext A k
  have hLHS : ((SpinSlots.raising ℓ)ᵀ * SpinSlots.basis ℓ) A k =
      if A.card + 1 = k.val then ((ℓ - A.card : ℕ) : ℝ) * (Real.sqrt (ℓ.choose k.val))⁻¹ else 0 := by
    rw [Matrix.mul_apply]
    have hrewrite : (∑ B : SpinSlots.Config ℓ,
        (SpinSlots.raising ℓ)ᵀ A B * SpinSlots.basis ℓ B k) =
        ∑ B : SpinSlots.Config ℓ, ∑ j : Fin ℓ,
          if j ∈ B ∧ A = B.erase j then SpinSlots.basis ℓ B k else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      rw [Matrix.transpose_apply, SpinSlots.raising, Finset.sum_mul]
      have hf : Finset.univ.filter (fun j : Fin ℓ => j ∈ B) = B := by ext j; simp
      have hR : (∑ j : Fin ℓ, if j ∈ B ∧ A = B.erase j then SpinSlots.basis ℓ B k else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j ∈ B),
            (if A = B.erase j then (1 : ℝ) else 0) * SpinSlots.basis ℓ B k := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ B <;> by_cases hA : A = B.erase j <;> simp [hj, hA]
      rw [hR, hf]
    rw [hrewrite, Finset.sum_comm]
    have hinner (j : Fin ℓ) :
        (∑ B : SpinSlots.Config ℓ, if j ∈ B ∧ A = B.erase j then SpinSlots.basis ℓ B k else 0) =
        if j ∉ A then (if A.card + 1 = k.val then (Real.sqrt (ℓ.choose k.val))⁻¹ else 0) else 0 := by
      by_cases hj : j ∈ A
      · rw [if_neg (not_not.mpr hj)]
        apply Finset.sum_eq_zero
        intro B _
        have hfalse : ¬ (j ∈ B ∧ A = B.erase j) := by
          rintro ⟨_, hA⟩
          rw [hA] at hj
          simp at hj
        exact if_neg hfalse
      · rw [if_pos hj]
        rw [Finset.sum_eq_single (insert j A)]
        · have hmem : j ∈ insert j A := Finset.mem_insert_self j A
          have herase : A = (insert j A).erase j := (Finset.erase_insert hj).symm
          have hcard : (insert j A).card = A.card + 1 := by simp [hj]
          rw [if_pos ⟨hmem, herase⟩, SpinSlots.basis, hcard]
        · intro B _ hB
          have hfalse : ¬ (j ∈ B ∧ A = B.erase j) := by
            rintro ⟨hjB, hA⟩
            apply hB
            rw [hA, Finset.insert_erase hjB]
          exact if_neg hfalse
        · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_compl : (Finset.univ.filter fun j : Fin ℓ => j ∉ A).card = ℓ - A.card := by
      have hdisj : Disjoint A (Finset.univ.filter fun j : Fin ℓ => j ∉ A) :=
        Finset.disjoint_left.mpr fun j hj h => (Finset.mem_filter.mp h).2 hj
      have hunion : A ∪ (Finset.univ.filter fun j : Fin ℓ => j ∉ A) = Finset.univ := by
        ext j; simp [em]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hcard_compl]
    split_ifs <;> simp
  have hRHS : (SpinSlots.basis ℓ * (SpinSlots.physicalPlus ℓ)ᵀ) A k =
      if A.card + 1 = k.val then
        (Real.sqrt (ℓ.choose A.card))⁻¹ * Real.sqrt (((ℓ - A.card : ℕ) : ℝ) * (A.card + 1))
      else 0 := by
    rw [Matrix.mul_apply]
    let m₀ : SpinSlots.Level ℓ := ⟨A.card, Nat.lt_succ_of_le (SpinSlots.config_card_le ℓ A)⟩
    rw [Finset.sum_eq_single m₀]
    · simp only [SpinSlots.basis, Matrix.transpose_apply, SpinSlots.physicalPlus, m₀, ite_true]
      by_cases hk : A.card + 1 = k.val
      · simp [hk]
      · have hk' : k.val ≠ A.card + 1 := Ne.symm hk
        simp [hk, hk']
    · intro m _ hm
      have hne : A.card ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp [SpinSlots.basis, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS, hRHS]
  split_ifs with hk
  · have hlt : A.card < ℓ := by have := k.isLt; omega
    let k' : Fin ℓ := ⟨A.card, hlt⟩
    have hA : 0 < (ℓ.choose A.card : ℝ) := by simpa [k'] using SpinSlots.multiplicity_pos ℓ k'.castSucc
    have hB : 0 < (ℓ.choose (A.card + 1) : ℝ) := by simpa [k'] using SpinSlots.multiplicity_pos ℓ k'.succ
    have ha : 0 < Real.sqrt (ℓ.choose A.card) := by
      simpa [k'] using SpinSlots.sqrt_multiplicity_pos ℓ k'.castSucc
    have hb : 0 < Real.sqrt (ℓ.choose (A.card + 1)) := by
      simpa [k'] using SpinSlots.sqrt_multiplicity_pos ℓ k'.succ
    rw [← hk]
    have he : (ℓ.choose (A.card + 1) : ℝ) * (A.card + 1) =
        (ℓ.choose A.card : ℝ) * ((ℓ - A.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq ℓ A.card
    have hc : 0 ≤ (((ℓ - A.card : ℕ) : ℝ) * (A.card + 1)) := by positivity
    have he' : ((ℓ - A.card : ℕ) : ℝ) * Real.sqrt (ℓ.choose A.card) =
        Real.sqrt (((ℓ - A.card : ℕ) : ℝ) * (A.card + 1)) * Real.sqrt (ℓ.choose (A.card + 1)) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hc, Real.sq_sqrt hB.le]
      calc ((ℓ - A.card : ℕ) : ℝ) ^ 2 * (ℓ.choose A.card : ℝ)
          = ((ℓ - A.card : ℕ) : ℝ) * ((ℓ.choose A.card : ℝ) * ((ℓ - A.card : ℕ) : ℝ)) := by ring
        _ = ((ℓ - A.card : ℕ) : ℝ) * ((ℓ.choose (A.card + 1) : ℝ) * (A.card + 1)) := by rw [← he]
        _ = ((ℓ - A.card : ℕ) : ℝ) * (A.card + 1) * (ℓ.choose (A.card + 1) : ℝ) := by ring
    have hdiv := (div_eq_div_iff (ne_of_gt hb) (ne_of_gt ha)).mpr he'
    rw [div_eq_mul_inv, div_eq_mul_inv] at hdiv
    rw [hdiv, mul_comm]
  · rfl

private lemma decide_eq_true_iff' {p : Prop} (inst : Decidable p) :
    @decide p inst = true ↔ p := by
  cases inst with
  | isFalse h =>
    refine ⟨fun hf => ?_, fun hp => absurd hp h⟩
    change false = true at hf
    cases hf
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩

private lemma ite_bool_eq_true_iff' {p : Prop} (inst : Decidable p) :
    @ite Bool p inst true false = true ↔ p := by
  cases inst with
  | isFalse h =>
    refine ⟨fun hf => ?_, fun hp => absurd hp h⟩
    change false = true at hf
    cases hf
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩

private lemma configEquiv_symm_apply (ℓ : ℕ) (a : X → SpinSlots.Config ℓ) (x : X) (b : Fin ℓ) :
    (SlotTensor.configEquiv ℓ).symm a (x, b) = true ↔ b ∈ a x := by
  first
  | exact decide_eq_true_iff' _
  | exact ite_bool_eq_true_iff' _
  | (have h := congr_fun ((SlotTensor.configEquiv ℓ).apply_symm_apply a) x
     rw [← h]; simp [SlotTensor.configEquiv])

private def slotRaise : Matrix Bool Bool ℂ :=
  fun s t => if s = true ∧ t = false then 1 else 0

private lemma slotSpin_zero_eq :
    slotSpin 0 = (1 / 2 : ℂ) • (slotRaise + slotRaiseᵀ) := by
  ext s t
  cases s <;> cases t <;> simp [slotSpin, slotRaise] <;> ring

private lemma slotSpin_one_eq :
    slotSpin 1 = (1 / (2 * Complex.I) : ℂ) • (slotRaise - slotRaiseᵀ) := by
  ext s t
  cases s <;> cases t <;> simp [slotSpin, slotRaise, one_div, mul_inv_rev, Complex.inv_I] <;> ring

private lemma slotSpin_two_apply (s t : Bool) :
    slotSpin 2 s t = if s = t then (if s then 1 / 2 else -(1 / 2)) else 0 := by
  simp [slotSpin]

private lemma atSlot_add {V : Type} [Fintype V] (i : V) (A B : Matrix Bool Bool ℂ) :
    atSlot i (A + B) = atSlot i A + atSlot i B := by
  ext σ τ
  simp only [atSlot, Matrix.add_apply]
  split_ifs <;> simp

private lemma atSlot_sub {V : Type} [Fintype V] (i : V) (A B : Matrix Bool Bool ℂ) :
    atSlot i (A - B) = atSlot i A - atSlot i B := by
  ext σ τ
  simp only [atSlot, Matrix.sub_apply]
  split_ifs <;> simp

private lemma atSlot_smul {V : Type} [Fintype V] (i : V) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    atSlot i (c • A) = c • atSlot i A := by
  ext σ τ
  simp only [atSlot, Matrix.smul_apply]
  split_ifs <;> simp

private lemma atSlot_transpose {V : Type} [Fintype V] (i : V) (A : Matrix Bool Bool ℂ) :
    (atSlot i A)ᵀ = atSlot i Aᵀ := by
  ext σ τ
  simp only [Matrix.transpose_apply, atSlot]
  by_cases h : ∀ j, j ≠ i → τ j = σ j
  · have h' : ∀ j, j ≠ i → σ j = τ j := fun j hj => (h j hj).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ j, j ≠ i → σ j = τ j := fun h1 => h fun j hj => (h1 j hj).symm
    rw [if_neg h, if_neg h']

private lemma reindex_sum_slotRaise (ℓ : ℕ) (x : X) :
    Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ)
        (∑ b : Fin ℓ, atSlot (x, b) slotRaise) =
      (TensorMatrix.onsite x (SpinSlots.raising ℓ)).map Complex.ofReal := by
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.map_apply,
    onsite_apply_gen]
  set c := (SlotTensor.configEquiv ℓ).symm σ
  set d := (SlotTensor.configEquiv ℓ).symm τ
  have hc : ∀ y b, c (y, b) = true ↔ b ∈ σ y := fun y b => configEquiv_symm_apply ℓ σ y b
  have hd : ∀ y b, d (y, b) = true ↔ b ∈ τ y := fun y b => configEquiv_symm_apply ℓ τ y b
  have hterm (b : Fin ℓ) :
      atSlot (x, b) slotRaise c d =
        if (∀ y, y ≠ x → σ y = τ y) ∧ b ∈ σ x ∧ τ x = (σ x).erase b then 1 else 0 := by
    simp only [atSlot, slotRaise]
    have hiff :
        ((∀ j : X × Fin ℓ, j ≠ (x, b) → c j = d j) ∧ c (x, b) = true ∧ d (x, b) = false) ↔
        ((∀ y, y ≠ x → σ y = τ y) ∧ b ∈ σ x ∧ τ x = (σ x).erase b) := by
      constructor
      · rintro ⟨hall, hcb, hdb⟩
        refine ⟨?_, (hc x b).mp hcb, ?_⟩
        · intro y hy
          ext j
          rw [← hc y j, ← hd y j]
          have hne : (y, j) ≠ (x, b) := fun h => hy (congrArg Prod.fst h)
          rw [hall (y, j) hne]
        · ext j
          by_cases hj : j = b
          · subst hj
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
            rw [← hd x j, hdb]
            simp
          · simp only [Finset.mem_erase, ne_eq, hj, not_false_eq_true, true_and]
            rw [← hd x j, ← hc x j]
            have hne : (x, j) ≠ (x, b) := fun h => hj (congrArg Prod.snd h)
            rw [hall (x, j) hne]
      · rintro ⟨hoff, hbσ, hτx⟩
        refine ⟨?_, (hc x b).mpr hbσ, ?_⟩
        · rintro ⟨y, j⟩ hne
          have hmem : c (y, j) = true ↔ d (y, j) = true := by
            rw [hc y j, hd y j]
            by_cases hy : y = x
            · subst hy
              have hj : j ≠ b := fun h => hne (by rw [h])
              rw [hτx, Finset.mem_erase]
              simp [hj]
            · rw [hoff y hy]
          cases hc1 : c (y, j) <;> cases hd1 : d (y, j) <;> simp_all
        · cases h : d (x, b) with
          | false => rfl
          | true =>
            have hmem : b ∈ τ x := (hd x b).mp h
            rw [hτx, Finset.mem_erase] at hmem
            exact (hmem.1 rfl).elim
    by_cases h1 : ∀ j : X × Fin ℓ, j ≠ (x, b) → c j = d j
    · by_cases h2 : c (x, b) = true ∧ d (x, b) = false
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1)]
  simp_rw [hterm]
  by_cases hoff : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos hoff, SpinSlots.raising, Complex.ofReal_sum]
    have hL : (∑ b : Fin ℓ, if (∀ y, y ≠ x → σ y = τ y) ∧ b ∈ σ x ∧ τ x = (σ x).erase b
          then (1 : ℂ) else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin ℓ => b ∈ σ x),
          if τ x = (σ x).erase b then (1 : ℂ) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ σ x
      · by_cases he : τ x = (σ x).erase b
        · rw [if_pos ⟨hoff, hb, he⟩, if_pos hb, if_pos he]
        · rw [if_neg (fun h => he h.2.2), if_pos hb, if_neg he]
      · rw [if_neg (fun h => hb h.2.1), if_neg hb]
    have hf : Finset.univ.filter (fun b : Fin ℓ => b ∈ σ x) = σ x := by ext b; simp
    rw [hL, hf]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  · rw [if_neg hoff, Complex.ofReal_zero]
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun h => hoff h.1)

private lemma reindex_sum_slotLower (ℓ : ℕ) (x : X) :
    Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ)
        (∑ b : Fin ℓ, atSlot (x, b) slotRaiseᵀ) =
      (TensorMatrix.onsite x (SpinSlots.raising ℓ)ᵀ).map Complex.ofReal := by
  have h := congrArg Matrix.transpose (reindex_sum_slotRaise ℓ x)
  have hL : (Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ)
      (∑ b : Fin ℓ, atSlot (x, b) slotRaise))ᵀ =
      Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ)
        (∑ b : Fin ℓ, atSlot (x, b) slotRaiseᵀ) := by
    ext σ τ
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [← atSlot_transpose, Matrix.transpose_apply]
  have hR : ((TensorMatrix.onsite x (SpinSlots.raising ℓ)).map Complex.ofReal)ᵀ =
      (TensorMatrix.onsite x (SpinSlots.raising ℓ)ᵀ).map Complex.ofReal := by
    ext σ τ
    simp only [Matrix.transpose_apply, Matrix.map_apply, onsite_apply_gen]
    by_cases h1 : ∀ y, y ≠ x → τ y = σ y
    · have h2 : ∀ y, y ≠ x → σ y = τ y := fun y hy => (h1 y hy).symm
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ ∀ y, y ≠ x → σ y = τ y := fun h3 => h1 fun y hy => (h3 y hy).symm
      rw [if_neg h1, if_neg h2]
  rw [← hL, ← hR, h]

private def myDiagZ (ℓ : ℕ) : Matrix (SpinSlots.Config ℓ) (SpinSlots.Config ℓ) ℝ :=
  Matrix.diagonal fun A => (A.card : ℝ) - (ℓ : ℝ) / 2

private def mySpin3 (ℓ : ℕ) : Matrix (SpinSlots.Level ℓ) (SpinSlots.Level ℓ) ℝ :=
  Matrix.diagonal fun k => (k.val : ℝ) - (ℓ : ℝ) / 2

private lemma spin3_eq_mySpin3 (ℓ : ℕ) : spin3 ℓ = (mySpin3 ℓ).map Complex.ofReal := by
  ext m k
  simp only [spin3, mySpin3, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma myDiagZ_intertwines (ℓ : ℕ) :
    myDiagZ ℓ * SpinSlots.basis ℓ = SpinSlots.basis ℓ * mySpin3 ℓ := by
  ext A k
  simp only [myDiagZ, mySpin3, Matrix.diagonal_mul, Matrix.mul_diagonal, SpinSlots.basis]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

private lemma reindex_sum_slotSpin2 (ℓ : ℕ) (x : X) :
    Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ)
        (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 2)) =
      (TensorMatrix.onsite x (myDiagZ ℓ)).map Complex.ofReal := by
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.map_apply,
    onsite_apply_gen]
  by_cases hστ : σ = τ
  · subst hστ
    set c : (X × Fin ℓ) → Bool := (SlotTensor.configEquiv ℓ).symm σ
    have hdiag : ∀ y, y ≠ x → σ y = σ y := fun _ _ => rfl
    rw [if_pos hdiag, myDiagZ, Matrix.diagonal_apply_eq]
    have hterm (b : Fin ℓ) :
        atSlot (x, b) (slotSpin 2) c c =
          (if b ∈ σ x then (1 : ℂ) else 0) - (1 / 2 : ℂ) := by
      have hcb : c (x, b) = true ↔ b ∈ σ x := configEquiv_symm_apply ℓ σ x b
      rw [atSlot, if_pos (fun _ _ => rfl), slotSpin_two_apply, if_pos rfl]
      by_cases h : c (x, b) = true
      · have hb : b ∈ σ x := hcb.mp h
        rw [if_pos h, if_pos hb]
        ring
      · have hb : b ∉ σ x := fun hm => h (hcb.mpr hm)
        rw [if_neg h, if_neg hb]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hcard : (∑ b : Fin ℓ, if b ∈ σ x then (1 : ℂ) else 0) = ((σ x).card : ℂ) := by
      rw [← Finset.sum_filter]
      trans ∑ _b ∈ σ x, (1 : ℂ)
      · congr 1
        ext b
        simp
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    push_cast
    ring
  · set c := (SlotTensor.configEquiv ℓ).symm σ
    set d := (SlotTensor.configEquiv ℓ).symm τ
    have hcd : c ≠ d := fun h => hστ ((SlotTensor.configEquiv ℓ).symm.injective h)
    have hL : (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 2) c d) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [atSlot]
      split_ifs with h1
      · rw [slotSpin_two_apply]
        have hne : c (x, b) ≠ d (x, b) := by
          intro h2
          apply hcd
          funext j
          by_cases hj : j = (x, b)
          · subst hj; exact h2
          · exact h1 j hj
        rw [if_neg hne]
      · rfl
    rw [hL]
    symm
    by_cases hoff : ∀ y, y ≠ x → σ y = τ y
    · rw [if_pos hoff]
      have hne : σ x ≠ τ x := by
        intro hx
        apply hστ
        funext y
        by_cases hy : y = x
        · subst hy; exact hx
        · exact hoff y hy
      rw [myDiagZ, Matrix.diagonal_apply_ne _ hne, Complex.ofReal_zero]
    · rw [if_neg hoff, Complex.ofReal_zero]

private lemma slotField_intertwines (ℓ : ℕ) (a : Fin 3) (v : X → ℂ) :
    Matrix.reindex (SlotTensor.configEquiv ℓ) (SlotTensor.configEquiv ℓ) (slotField ℓ a v) *
        (TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ)).map Complex.ofReal =
      (TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ)).map Complex.ofReal *
        spinField ℓ a v := by
  let e := SlotTensor.configEquiv (X := X) ℓ
  let ρ := Matrix.reindexAlgEquiv ℂ ℂ e
  let W : Matrix (X → SpinSlots.Config ℓ) (X → SpinSlots.Level ℓ) ℂ :=
    (TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ)).map Complex.ofReal
  have hslot_eq : slotField ℓ a v =
      ∑ x : X, v x • ∑ b : Fin ℓ, atSlot (x, b) (slotSpin a) := by
    rw [slotField, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.smul_sum]
  change ρ (slotField ℓ a v) * W = W * spinField ℓ a v
  rw [hslot_eq, spinField, map_sum, Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have hraise : ρ (∑ b : Fin ℓ, atSlot (x, b) slotRaise) * W =
      W * atSite x (spinRaise ℓ) := by
    change Matrix.reindex e e (∑ b : Fin ℓ, atSlot (x, b) slotRaise) * W = _
    rw [reindex_sum_slotRaise, spinRaise_eq, atSite_map]
    dsimp only [W]
    rw [← map_ofReal_mul, ← map_ofReal_mul]
    exact congrArg (Matrix.map · Complex.ofReal)
      (onsite_intertwines ℓ x (SpinSlots.raising ℓ) (SpinSlots.physicalPlus ℓ)
        (SpinSlots.raising_intertwines ℓ))
  have hlower : ρ (∑ b : Fin ℓ, atSlot (x, b) slotRaiseᵀ) * W =
      W * atSite x (spinRaise ℓ)ᴴ := by
    change Matrix.reindex e e (∑ b : Fin ℓ, atSlot (x, b) slotRaiseᵀ) * W = _
    rw [reindex_sum_slotLower, spinRaise_star, atSite_map]
    dsimp only [W]
    rw [← map_ofReal_mul, ← map_ofReal_mul]
    exact congrArg (Matrix.map · Complex.ofReal)
      (onsite_intertwines ℓ x (SpinSlots.raising ℓ)ᵀ (SpinSlots.physicalPlus ℓ)ᵀ
        (lowering_intertwines ℓ))
  have hdiag : ρ (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 2)) * W =
      W * atSite x (spin3 ℓ) := by
    change Matrix.reindex e e (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 2)) * W = _
    rw [reindex_sum_slotSpin2, spin3_eq_mySpin3, atSite_map]
    dsimp only [W]
    rw [← map_ofReal_mul, ← map_ofReal_mul]
    exact congrArg (Matrix.map · Complex.ofReal)
      (onsite_intertwines ℓ x (myDiagZ ℓ) (mySpin3 ℓ) (myDiagZ_intertwines ℓ))
  fin_cases a
  · change ρ (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 0)) * W = W * atSite x (spinMatrix ℓ 0)
    have hsum0 : (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 0)) =
        (1 / 2 : ℂ) • ((∑ b : Fin ℓ, atSlot (x, b) slotRaise) +
          (∑ b : Fin ℓ, atSlot (x, b) slotRaiseᵀ)) := by
      rw [slotSpin_zero_eq, ← Finset.sum_add_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [atSlot_smul, atSlot_add]
    have hspin0 : atSite x (spinMatrix ℓ 0) =
        (1 / 2 : ℂ) • (atSite x (spinRaise ℓ) + atSite x (spinRaise ℓ)ᴴ) := by
      change atSite x ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)) = _
      rw [atSite_smul, atSite_add]
    rw [hsum0, hspin0, map_smul, map_add, Matrix.smul_mul, Matrix.add_mul,
      hraise, hlower, Matrix.mul_smul, Matrix.mul_add]
  · change ρ (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 1)) * W = W * atSite x (spinMatrix ℓ 1)
    have hsum1 : (∑ b : Fin ℓ, atSlot (x, b) (slotSpin 1)) =
        (1 / (2 * Complex.I) : ℂ) • ((∑ b : Fin ℓ, atSlot (x, b) slotRaise) -
          (∑ b : Fin ℓ, atSlot (x, b) slotRaiseᵀ)) := by
      rw [slotSpin_one_eq, ← Finset.sum_sub_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [atSlot_smul, atSlot_sub]
    have hspin1 : atSite x (spinMatrix ℓ 1) =
        (1 / (2 * Complex.I) : ℂ) • (atSite x (spinRaise ℓ) - atSite x (spinRaise ℓ)ᴴ) := by
      change atSite x ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) = _
      rw [atSite_smul, atSite_sub]
    rw [hsum1, hspin1, map_smul, map_sub, Matrix.smul_mul, Matrix.sub_mul,
      hraise, hlower, Matrix.mul_smul, Matrix.mul_sub]
  · exact hdiag

/-- **The trace over the spins is a trace over the slots.** `K` is minus the Hamiltonian times the
inverse temperature, with the weights `c`; layer `u` has the length `t u`. -/
theorem slot_trace (ℓ : ℕ) (c : X → X → ℝ≥0) (hc : ∀ x, c x x = 0) (K : Observable X ℓ)
    (hK : K = ∑ x, ∑ y, ((c x y : ℝ) : ℂ) • spinDot ℓ x y) {k : ℕ} (hk : 0 < k) (t : Fin k → ℝ)
    (Γ : Fin k → List (Fin 3 × (X → ℂ))) :
    (List.ofFn fun u => NormedSpace.exp ((t u : ℂ) • K) *
      ((Γ u).map fun g => NormedSpace.exp (spinField ℓ g.1 g.2)).prod).prod.trace =
    Complex.exp (((∑ u, t u) * groundWeight ℓ c : ℝ) : ℂ) *
      (List.ofFn fun u => (Surface.colorSymmetrizer X ℓ *
        NormedSpace.exp (t u • ExchangeMatrix.clockGenerator (clocks (exchangeList ℓ c)))).map
          Complex.ofReal *
        ((Γ u).map fun g => NormedSpace.exp (slotField ℓ g.1 g.2)).prod).prod.trace := by
  have hK' : K = (spinExchange ℓ c).map Complex.ofReal + (groundWeight ℓ c : ℂ) • 1 :=
    hK.trans (sum_spinDot ℓ c hc)
  have hKu (u : Fin k) :
      NormedSpace.exp ((t u : ℂ) • K) =
        Complex.exp (((t u * groundWeight ℓ c : ℝ) : ℂ)) •
          (NormedSpace.exp (t u • spinExchange ℓ c)).map Complex.ofReal := by
    have h1 : (t u : ℂ) • K =
        (t u • spinExchange ℓ c).map Complex.ofReal +
          ((t u * groundWeight ℓ c : ℝ) : ℂ) • 1 := by
      rw [hK', smul_add, smul_smul, ← Complex.ofReal_mul]
      congr 1
      ext i j
      simp [Matrix.smul_apply, Matrix.map_apply]
    rw [h1, exp_add_real_smul_one, exp_ofReal_map]
  let α : Fin k → ℂ := fun u => Complex.exp (((t u * groundWeight ℓ c : ℝ) : ℂ))
  let B : Fin k → Observable X ℓ := fun u =>
    (NormedSpace.exp (t u • spinExchange ℓ c)).map Complex.ofReal *
      ((Γ u).map fun g => NormedSpace.exp (spinField ℓ g.1 g.2)).prod
  have hLHS_fn : (fun u => NormedSpace.exp ((t u : ℂ) • K) *
        ((Γ u).map fun g => NormedSpace.exp (spinField ℓ g.1 g.2)).prod) =
      fun u => α u • B u := by
    funext u
    rw [hKu u, Matrix.smul_mul]
  rw [hLHS_fn, list_ofFn_smul_prod, Matrix.trace_smul, smul_eq_mul]
  have hprod : ∏ u : Fin k, α u =
      Complex.exp (((∑ u, t u) * groundWeight ℓ c : ℝ) : ℂ) := by
    simp only [α, ← Complex.exp_sum]
    congr 1
    rw [Finset.sum_mul, Complex.ofReal_sum]
  rw [hprod]
  congr 1
  let e := SlotTensor.configEquiv (X := X) ℓ
  let ρ := Matrix.reindexAlgEquiv ℂ ℂ e
  let W : Matrix (X → SpinSlots.Config ℓ) (X → SpinSlots.Level ℓ) ℂ :=
    (TensorMatrix.tensor (fun _ : X => SpinSlots.basis ℓ)).map Complex.ofReal
  let S : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ :=
    (Surface.colorSymmetrizer X ℓ).map Complex.ofReal
  let Q : Fin k → Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ := fun u =>
    (NormedSpace.exp (t u • slotExchange ℓ c)).map Complex.ofReal *
      ((Γ u).map fun g => NormedSpace.exp (slotField ℓ g.1 g.2)).prod
  let A : Fin k → Matrix (X → SpinSlots.Config ℓ) (X → SpinSlots.Config ℓ) ℂ := fun u => ρ (Q u)
  have hW : Wᵀ * W = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, basis_tensor_isometry, map_ofReal_one]
  have hS : Matrix.reindex e e S = W * Wᵀ := by
    rw [← map_ofReal_reindex, Surface.colorSymmetrizer_reindex, map_ofReal_mul,
      map_ofReal_transpose]
  have hExch (u : Fin k) :
      ρ ((NormedSpace.exp (t u • slotExchange ℓ c)).map Complex.ofReal) * W =
        W * (NormedSpace.exp (t u • spinExchange ℓ c)).map Complex.ofReal := by
    have hgen : Matrix.reindex e e ((t u • slotExchange ℓ c).map Complex.ofReal) * W =
        W * (t u • spinExchange ℓ c).map Complex.ofReal := by
      rw [← map_ofReal_reindex, ← map_ofReal_mul, ← map_ofReal_mul]
      congr 1
      have hsmul : Matrix.reindex e e (t u • slotExchange ℓ c) =
          t u • Matrix.reindex e e (slotExchange ℓ c) := by
        ext i j; rfl
      rw [hsmul, Matrix.smul_mul, Matrix.mul_smul, slotExchange_intertwines]
    have hexp := exp_intertwines hgen
    rw [← reindex_exp_complex e, exp_ofReal_map, exp_ofReal_map] at hexp
    exact hexp
  have hList (L : List (Fin 3 × (X → ℂ))) :
      ρ ((L.map fun g => NormedSpace.exp (slotField ℓ g.1 g.2)).prod) * W =
        W * (L.map fun g => NormedSpace.exp (spinField ℓ g.1 g.2)).prod := by
    induction L with
    | nil => simp
    | cons g L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      have hg : ρ (NormedSpace.exp (slotField ℓ g.1 g.2)) * W =
          W * NormedSpace.exp (spinField ℓ g.1 g.2) := by
        have h1 := exp_intertwines (slotField_intertwines ℓ g.1 g.2)
        rw [← reindex_exp_complex e] at h1
        exact h1
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
  have hAB (u : Fin k) : A u * W = W * B u := by
    simp only [A, Q, B, map_mul]
    rw [Matrix.mul_assoc, hList (Γ u), ← Matrix.mul_assoc, hExch u, Matrix.mul_assoc]
  have hRHS_eq : (List.ofFn fun u => (Surface.colorSymmetrizer X ℓ *
        NormedSpace.exp (t u • ExchangeMatrix.clockGenerator (clocks (exchangeList ℓ c)))).map
          Complex.ofReal *
        ((Γ u).map fun g => NormedSpace.exp (slotField ℓ g.1 g.2)).prod) =
      List.ofFn fun u => S * Q u := by
    congr 1
    funext u
    rw [exchangeList_generator, map_ofReal_mul, Matrix.mul_assoc]
  rw [hRHS_eq, ← trace_reindex e, reindex_ofFn_prod e]
  have hρ_layers : (List.ofFn fun u => Matrix.reindex e e (S * Q u)) =
      List.ofFn fun u => W * Wᵀ * A u := by
    congr 1
    funext u
    change ρ (S * Q u) = W * Wᵀ * ρ (Q u)
    rw [map_mul]
    exact congrArg (· * ρ (Q u)) hS
  rw [hρ_layers]
  exact (trace_intertwined_layers W hW hk A B hAB).symm

/-- **A cyclic change of the axes**: a unitary product matrix that turns the axis `a + 1` into the axis
`a` at every site. -/
theorem exists_axes (X : Type) [Fintype X] (ℓ : ℕ) : ∃ U : Observable X ℓ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    (∀ (x : X) (a : Fin 3), U * atSite x (spinMatrix ℓ (a + 1)) * Uᴴ = atSite x (spinMatrix ℓ a)) ∧
      ∀ G : Observable X ℓ, (∀ a, Commute G (totalSpin ℓ a)) → Commute G U :=
  exists_axes_aux X ℓ

end HeisenbergDyson
