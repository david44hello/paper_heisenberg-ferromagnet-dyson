-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaLimitTensor
public import HeisenbergDyson.SlotTrace

@[expose] public section

/-!
# The slots of several copies, compressed to the spins

The symmetrizer of the slots is `U Uᵀ` for the matrix `U` of the symmetric vectors, so a trace over the
colorings with the symmetrizer in every layer is a trace over the spins of the compressed layers. The
compression of a product over the copies is the product of the compressions, the compression of the slot
exchange is the spin exchange, and the compression of a field is a field.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots OAI.Heisenberg.SlotTensor
open HeisenbergDyson.LeeYang

namespace HeisenbergDyson.Replica

open HeisenbergDyson.LeeYang (atSlot_eq_onsite)

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- Matrices over the colorings of the slots. -/
abbrev Slots (X : Type) (ℓ : ℕ) := Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ

lemma map_mul_complex {m n o : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-! ### The compression -/

/-- The symmetric vectors of the slots of all sites. -/
def sym (X : Type) [Fintype X] (ℓ : ℕ) : Matrix (X → Config ℓ) (X → Fin (ℓ + 1)) ℂ :=
  (tensor fun _ : X => SpinSlots.basis ℓ).map Complex.ofReal

lemma sym_orthonormal : (sym X ℓ)ᵀ * sym X ℓ = 1 := by
  rw [sym, ← Matrix.transpose_map, ← map_mul_complex, SlotTensor.basis_orthonormal]
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

/-- The matrices over the colorings, written over the sets of up slots. -/
def toConfig (X : Type) [Fintype X] (ℓ : ℕ) :
    Slots X ℓ ≃ₐ[ℂ] Matrix (X → Config ℓ) (X → Config ℓ) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (configEquiv ℓ)

lemma toConfig_apply (A : Slots X ℓ) :
    toConfig X ℓ A = Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) A := rfl

/-- The compression to the symmetric vectors. -/
def squeeze (X : Type) [Fintype X] (ℓ : ℕ) : Slots X ℓ →ₗ[ℂ] Observable X ℓ where
  toFun A := (sym X ℓ)ᵀ * toConfig X ℓ A * sym X ℓ
  map_add' A B := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma squeeze_apply (A : Slots X ℓ) :
    squeeze X ℓ A = (sym X ℓ)ᵀ * toConfig X ℓ A * sym X ℓ := rfl

lemma squeeze_one : squeeze X ℓ 1 = 1 := by
  rw [squeeze_apply, map_one, Matrix.mul_one, sym_orthonormal]

/-- A matrix that keeps the symmetric vectors. -/
lemma squeeze_of_intertwines {A : Slots X ℓ} {B : Observable X ℓ}
    (h : toConfig X ℓ A * sym X ℓ = sym X ℓ * B) : squeeze X ℓ A = B := by
  rw [squeeze_apply, Matrix.mul_assoc, h, ← Matrix.mul_assoc, sym_orthonormal, Matrix.one_mul]

/-! ### Traces with the symmetrizer in every layer -/

lemma toConfig_symmetrizer :
    toConfig X ℓ ((Surface.colorSymmetrizer X ℓ).map Complex.ofReal) = sym X ℓ * (sym X ℓ)ᵀ := by
  have h := congrArg (fun A : Matrix (X → Config ℓ) (X → Config ℓ) ℝ => A.map Complex.ofReal)
    (Surface.colorSymmetrizer_reindex X ℓ)
  simp only [map_mul_complex] at h
  rw [sym, ← Matrix.transpose_map]
  exact h

lemma ofFn_sandwich {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (V : Matrix n m ℂ) {k : ℕ} (A : Fin k → Matrix m m ℂ) :
    (List.ofFn fun u => U * V * A u).prod * U = U * (List.ofFn fun u => V * A u * U).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [Matrix.mul_assoc, ih fun u => A u.succ]
    simp only [Matrix.mul_assoc]

lemma trace_ofFn_sandwich {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (V : Matrix n m ℂ) {k : ℕ} (hk : 0 < k) (A : Fin k → Matrix m m ℂ) :
    (List.ofFn fun u => U * V * A u).prod.trace = (List.ofFn fun u => V * A u * U).prod.trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [List.ofFn_succ, List.prod_cons]
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc,
    ofFn_sandwich U V fun u => A u.succ, ← Matrix.mul_assoc]

lemma toConfig_trace (B : Slots X ℓ) : (toConfig X ℓ B).trace = B.trace := by
  simp only [Matrix.trace, Matrix.diag, toConfig_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (configEquiv ℓ).symm.sum_comp fun σ => B σ σ

lemma toConfig_ofFn {k : ℕ} (A : Fin k → Slots X ℓ) :
    toConfig X ℓ (List.ofFn A).prod = (List.ofFn fun u => toConfig X ℓ (A u)).prod := by
  induction k with
  | zero => simp only [List.ofFn_zero, List.prod_nil, map_one]
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, _root_.map_mul,
      ih]

lemma toConfig_layer (A : Slots X ℓ) :
    toConfig X ℓ ((Surface.colorSymmetrizer X ℓ).map Complex.ofReal * A) =
      sym X ℓ * (sym X ℓ)ᵀ * toConfig X ℓ A := by
  rw [← toConfig_symmetrizer]
  exact map_mul (toConfig X ℓ) _ _

/-- **The trace over the slots is a trace over the spins** of the compressed layers. -/
theorem trace_layers {k : ℕ} (hk : 0 < k) (A : Fin k → Slots X ℓ) :
    (List.ofFn fun u => (Surface.colorSymmetrizer X ℓ).map Complex.ofReal * A u).prod.trace =
      (List.ofFn fun u => squeeze X ℓ (A u)).prod.trace := by
  rw [← toConfig_trace, toConfig_ofFn]
  simp only [toConfig_layer]
  exact trace_ofFn_sandwich _ _ hk _

/-! ### Copies -/

section Copies

variable {J W : Type} [Fintype J] [Fintype W]

/-- The slots of all copies; the sites of the copies are the elements of `W`. -/
def slotCopies (ℓ : ℕ) (e : X × J ≃ W) : (X × Fin ℓ) × J ≃ W × Fin ℓ where
  toFun p := (e (p.1.1, p.2), p.1.2)
  invFun q := (((e.symm q.1).1, q.2), (e.symm q.1).2)
  left_inv p := by simp
  right_inv q := by simp

lemma sym_copies (e : X × J ≃ W) : sym W ℓ =
    (tensor fun _ : J => sym X ℓ).submatrix (curry e _) (curry e _) := by
  have h (Z : Type) [Fintype Z] :
      sym Z ℓ = tensor fun _ : Z => (SpinSlots.basis ℓ).map Complex.ofReal := by
    ext A k
    simp only [sym, tensor, Matrix.map_apply, Complex.ofReal_prod]
  rw [h, tensor_curry e]
  simp only [h]

lemma toConfig_spread (e : X × J ≃ W) (M : J → Slots X ℓ) :
    toConfig W ℓ (spread (slotCopies ℓ e) M) = spread e fun a => toConfig X ℓ (M a) := rfl

/-- **The compression of a product over the copies.** -/
theorem squeeze_spread (e : X × J ≃ W) (M : J → Slots X ℓ) :
    squeeze W ℓ (spread (slotCopies ℓ e) M) = spread e fun a => squeeze X ℓ (M a) := by
  rw [squeeze_apply, toConfig_spread, sym_copies e, spread, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, tensor_transpose, tensor_mul, tensor_mul]
  rfl

lemma squeeze_place (e : X × J ≃ W) (a : J) (A : Slots X ℓ) :
    squeeze W ℓ (place (slotCopies ℓ e) a A) = place e a (squeeze X ℓ A) := by
  rw [place_eq, squeeze_spread, place_eq]
  congr 1
  funext b
  by_cases h : b = a
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h, squeeze_one]

/-! ### The exchange -/

lemma squeeze_exchange (c : X → X → ℝ≥0) :
    squeeze X ℓ ((slotExchange ℓ c).map Complex.ofReal) = (spinExchange ℓ c).map Complex.ofReal := by
  refine squeeze_of_intertwines ?_
  have h := congrArg (fun A : Matrix (X → Config ℓ) (X → Fin (ℓ + 1)) ℝ => A.map Complex.ofReal)
    (slotExchange_intertwines ℓ c)
  simp only [map_mul_complex] at h
  exact h

lemma place_map {J V W α : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype α] [DecidableEq α] (e : V × J ≃ W) (a : J)
    (A : Matrix (V → α) (V → α) ℝ) :
    (place e a A).map Complex.ofReal = place e a (A.map Complex.ofReal) := by
  ext σ τ
  simp only [place, Matrix.map_apply, Matrix.submatrix_apply, local_entry, Complex.ofReal_mul,
    Complex.ofReal_prod, Matrix.one_apply]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> simp

lemma place_bond (e : X × J ≃ W) (a : J) (x y : X) :
    place e a (spinBond ℓ x y) = spinBond ℓ (e (x, a)) (e (y, a)) := by
  have h (A B : Matrix (X → Fin (ℓ + 1)) (X → Fin (ℓ + 1)) ℝ) :
      place e a (A * B) = place e a A * place e a B := map_mul (placeHom e a) A B
  simp only [spinBond, ← placeHom_apply, map_add, map_smul]
  simp only [placeHom_apply, h, place_onsite]

/-- The weights of independent copies. -/
def copiesWeight (e : X × J ≃ W) (c : X → X → ℝ≥0) (p q : W) : ℝ≥0 :=
  if (e.symm p).2 = (e.symm q).2 then c (e.symm p).1 (e.symm q).1 else 0

lemma place_exchange (e : X × J ≃ W) (a : J) (c : X → X → ℝ≥0) :
    place e a (spinExchange ℓ c) = ∑ x, ∑ y, if x = y then 0 else
      (c x y : ℝ) • (spinBond ℓ (e (x, a)) (e (y, a)) - ((ℓ : ℝ) ^ 2 / 4) • 1) := by
  rw [← placeHom_apply, spinExchange, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · exact map_zero _
  · rw [map_smul, map_sub, map_smul, map_one, placeHom_apply, place_bond]

lemma sum_place_exchange (e : X × J ≃ W) (c : X → X → ℝ≥0) :
    ∑ a : J, place e a (spinExchange ℓ c) = spinExchange ℓ (copiesWeight e c) := by
  rw [Finset.sum_congr rfl fun a _ => place_exchange e a c, Finset.sum_comm, spinExchange,
    Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [copiesWeight, Equiv.symm_apply_apply, e.injective.eq_iff, Prod.mk.injEq, and_true,
      if_true]
  · intro b _ hb
    simp only [copiesWeight, Equiv.symm_apply_apply, Ne.symm hb, if_false, NNReal.coe_zero, zero_smul,
      ite_self]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- **The compression of the exchange on the copies.** -/
theorem squeeze_exchange_copies (e : X × J ≃ W) (c : X → X → ℝ≥0) :
    squeeze W ℓ (∑ a, place (slotCopies ℓ e) a ((slotExchange ℓ c).map Complex.ofReal)) =
      (spinExchange ℓ (copiesWeight e c)).map Complex.ofReal := by
  rw [← sum_place_exchange, map_sum]
  simp only [squeeze_place]
  simp only [squeeze_exchange, ← place_map]
  exact (map_sum (Complex.ofRealHom.mapMatrix :
    Matrix (W → Fin (ℓ + 1)) (W → Fin (ℓ + 1)) ℝ →+* _) _ _).symm

/-! ### Slot sums on the copies -/

lemma atSlot_onsite {V : Type} [Fintype V] [d : DecidableEq V] (i : V) (A : Matrix Bool Bool ℂ) :
    atSlot i A = onsite i A := by
  rw [atSlot_eq_onsite]
  congr!

lemma place_atSlot (e : X × J ≃ W) (a : J) (i : X × Fin ℓ) (M : Matrix Bool Bool ℂ) :
    place (slotCopies ℓ e) a (atSlot i M) = atSlot (slotCopies ℓ e (i, a)) M := by
  rw [atSlot_onsite, atSlot_onsite, place_onsite]

/-- A sum over the slots of all copies, with a factor for each copy. -/
lemma sum_place_slotSum (e : X × J ≃ W) (z : J → ℂ) (v : X × Fin ℓ → ℝ) (b : Fin 3) :
    ∑ a, place (slotCopies ℓ e) a (z a • slotSum v b) =
      ∑ i : W × Fin ℓ, (z (e.symm i.1).2 * v ((e.symm i.1).1, i.2)) • atSlot i (slotSpin b) := by
  have h (a : J) : place (slotCopies ℓ e) a (z a • slotSum v b) =
      ∑ i, (z a * v i) • atSlot (slotCopies ℓ e (i, a)) (slotSpin b) := by
    rw [← placeHom_apply, map_smul, slotSum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, placeHom_apply, place_atSlot, smul_smul]
  rw [Finset.sum_congr rfl fun a _ => h a, ← (slotCopies ℓ e).sum_comp, Fintype.sum_prod_type_right]
  simp only [slotCopies, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- **The sum of a generator over the copies** is a generator. -/
theorem sum_place_pulse (e : X × J ≃ W) (g : Fin 3 × (X × Fin ℓ → ℝ)) :
    ∑ a : J, place (slotCopies ℓ e) a (pulse g) =
      pulse (g.1, fun i : W × Fin ℓ => g.2 ((e.symm i.1).1, i.2)) := by
  have h := sum_place_slotSum e (fun _ => if g.1 = 1 then Complex.I else 1) g.2 g.1
  refine h.trans ?_
  simp only [pulse, slotSum, Finset.smul_sum, smul_smul]

end Copies

/-! ### One site -/

/-- The matrix `M` at the slot `i` of one site. -/
private def slotMat (i : Fin ℓ) (M : Matrix Bool Bool ℂ) : Matrix (Config ℓ) (Config ℓ) ℂ :=
  fun A B => if ∀ j, j ≠ i → (j ∈ A ↔ j ∈ B) then M (decide (i ∈ A)) (decide (i ∈ B)) else 0

private lemma slotMat_add (i : Fin ℓ) (M N : Matrix Bool Bool ℂ) :
    slotMat i (M + N) = slotMat i M + slotMat i N := by
  ext A B
  simp only [slotMat, Matrix.add_apply]
  split_ifs <;> simp

private lemma slotMat_smul (i : Fin ℓ) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    slotMat i (c • M) = c • slotMat i M := by
  ext A B
  simp only [slotMat, Matrix.smul_apply]
  split_ifs <;> simp

private lemma slotMat_transpose (i : Fin ℓ) (M : Matrix Bool Bool ℂ) :
    slotMat i Mᵀ = (slotMat i M)ᵀ := by
  ext A B
  have h : (∀ j, j ≠ i → (j ∈ A ↔ j ∈ B)) ↔ ∀ j, j ≠ i → (j ∈ B ↔ j ∈ A) :=
    forall₂_congr fun _ _ => Iff.comm
  simp only [slotMat, Matrix.transpose_apply, h]

/-- The raising matrix of one slot. -/
private def up : Matrix Bool Bool ℂ := fun s t => if s = true ∧ t = false then 1 else 0

private lemma slotSpin_one : slotSpin 1 = (1 / (2 * Complex.I) : ℂ) • (up + (-1 : ℂ) • upᵀ) := by
  ext s t
  cases s <;> cases t <;> simp [slotSpin, up] <;> ring

private lemma sum_up (ℓ : ℕ) : ∑ i : Fin ℓ, slotMat i up = (raising ℓ).map Complex.ofReal := by
  ext A B
  rw [Matrix.sum_apply, Matrix.map_apply, raising, Complex.ofReal_sum, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun i => i ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬i ∈ A) fun i hi => ?_, add_zero]
  · refine Finset.sum_congr (by ext i; simp) fun i hi => ?_
    have h : (∀ j, j ≠ i → (j ∈ A ↔ j ∈ B)) ∧ i ∉ B ↔ B = A.erase i := by
      constructor
      · rintro ⟨h1, h2⟩
        ext j
        by_cases hj : j = i
        · subst hj
          simp [h2]
        · simp [hj, h1 j hj]
      · rintro rfl
        exact ⟨fun j hj => by simp [hj], by simp⟩
    rw [← if_congr h rfl rfl]
    rw [slotMat]
    by_cases h1 : ∀ j, j ≠ i → (j ∈ A ↔ j ∈ B)
    · rw [if_pos h1]
      by_cases h2 : i ∈ B
      · rw [if_neg fun h => h.2 h2]
        simp [up, h2]
      · rw [if_pos ⟨h1, h2⟩]
        simp [up, hi, h2]
    · rw [if_neg h1, if_neg fun h => h1 h.1, Complex.ofReal_zero]
  · have h1 : i ∉ A := (Finset.mem_filter.mp hi).2
    simp [slotMat, up, h1]

/-- The second component of the total spin of the slots of one site. -/
private lemma sum_slotMat (ℓ : ℕ) : (∑ i : Fin ℓ, slotMat i (slotSpin 1)) *
    (SpinSlots.basis ℓ).map Complex.ofReal =
      (SpinSlots.basis ℓ).map Complex.ofReal * spinMatrix ℓ 1 := by
  have h1 : (raising ℓ).map Complex.ofReal * (SpinSlots.basis ℓ).map Complex.ofReal =
      (SpinSlots.basis ℓ).map Complex.ofReal * spinRaise ℓ := by
    rw [← map_mul_complex, SpinSlots.raising_intertwines, map_mul_complex, spinRaise_eq]
  have h2 : ((raising ℓ).map Complex.ofReal)ᵀ * (SpinSlots.basis ℓ).map Complex.ofReal =
      (SpinSlots.basis ℓ).map Complex.ofReal * (spinRaise ℓ)ᴴ := by
    rw [← Matrix.transpose_map, ← map_mul_complex, SpinSlots.lowering_intertwines, map_mul_complex,
      spinRaise_star]
  have h3 : spinMatrix ℓ 1 = (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ) := rfl
  rw [h3]
  simp only [slotSpin_one, slotMat_smul, slotMat_add, slotMat_transpose]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Matrix.transpose_sum, sum_up,
    Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, h1, h2, Matrix.mul_smul, Matrix.mul_sub,
    neg_one_smul, sub_eq_add_neg]

/-! ### The field -/

private lemma onsite_entry {α : Type*} [DecidableEq α] (x : X) (M : Matrix α α ℂ) (a b : X → α) :
    onsite x M a b = if ∀ y, y ≠ x → a y = b y then M (a x) (b x) else 0 := by
  rw [local_entry]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro y hy
    rw [h y (Finset.ne_of_mem_erase hy), Matrix.one_apply_eq]
  · push Not at h
    obtain ⟨y, hyx, hy⟩ := h
    have h0 : ∏ y ∈ Finset.univ.erase x, (1 : Matrix α α ℂ) (a y) (b y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩) (Matrix.one_apply_ne hy)
    rw [h0, mul_zero]

private lemma onsite_atSite (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    onsite x A = atSite x A := by
  ext σ τ
  rw [onsite_entry, atSite]

private lemma reindex_atSlot (p : X × Fin ℓ) (M : Matrix Bool Bool ℂ) :
    Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (atSlot p M) = onsite p.1 (slotMat p.2 M) := by
  ext A B
  have h0 (q : X × Fin ℓ) (A : X → Config ℓ) : (configEquiv ℓ).symm A q = decide (q.2 ∈ A q.1) := rfl
  rw [onsite_entry, Matrix.reindex_apply, Matrix.submatrix_apply, atSlot]
  simp only [h0]
  have h : (∀ q : X × Fin ℓ, q ≠ p → decide (q.2 ∈ A q.1) = decide (q.2 ∈ B q.1)) ↔
      (∀ y, y ≠ p.1 → A y = B y) ∧ ∀ j, j ≠ p.2 → (j ∈ A p.1 ↔ j ∈ B p.1) := by
    simp only [decide_eq_decide]
    constructor
    · refine fun h => ⟨fun y hy => ?_, fun j hj => h (p.1, j) fun h1 => hj (congrArg Prod.snd h1)⟩
      ext j
      exact h (y, j) fun h1 => hy (congrArg Prod.fst h1)
    · rintro ⟨h1, h2⟩ ⟨y, j⟩ hq
      by_cases hy : y = p.1
      · subst hy
        exact h2 j fun hj => hq (Prod.ext rfl hj)
      · rw [h1 y hy]
  simp only [h, ite_and, slotMat]

/-- **The compression of a field in the second direction.** -/
theorem squeeze_slotField (v : X → ℂ) :
    squeeze X ℓ (∑ i : X × Fin ℓ, v i.1 • atSlot i (slotSpin 1)) = spinField ℓ 1 v := by
  refine squeeze_of_intertwines ?_
  have h1 : toConfig X ℓ (∑ i : X × Fin ℓ, v i.1 • atSlot i (slotSpin 1)) =
      ∑ x, v x • onsite x (∑ i : Fin ℓ, slotMat i (slotSpin 1)) := by
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_smul, toConfig_apply, reindex_atSlot]
    rw [← Finset.smul_sum]
    congr 1
    ext A B
    simp only [Matrix.sum_apply, onsite_entry]
    split_ifs <;> simp
  have h2 : sym X ℓ = tensor fun _ : X => (SpinSlots.basis ℓ).map Complex.ofReal := by
    ext A k
    simp only [sym, tensor, Matrix.map_apply, Complex.ofReal_prod]
  rw [h1, h2, Matrix.sum_mul, spinField, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, local_intertwines x _ _ _ (sum_slotMat ℓ), onsite_atSite]

end HeisenbergDyson.Replica
