-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaLimit

@[expose] public section

/-!
# Products of slot sums, compressed to the spins

The compression of a product of two slot matrices at different sites is the product of the spin
matrices, divided by the squared number of slots. At one site it is a matrix at that site which does not
depend on the other sites. A sum over all slots of the sites can be taken out of the compression.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open OAI.Heisenberg OAI.Heisenberg.TensorMatrix OAI.Heisenberg.SpinSlots OAI.Heisenberg.SlotTensor
open HeisenbergDyson.LeeYang

namespace HeisenbergDyson

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-! ### One site -/

/-- The symmetric vectors of the slots of one site. -/
def levels (ℓ : ℕ) : Matrix (Config ℓ) (Fin (ℓ + 1)) ℂ := (SpinSlots.basis ℓ).map Complex.ofReal

/-- The matrix `M` at the slot `i` of one site. -/
def slotMat (i : Fin ℓ) (M : Matrix Bool Bool ℂ) : Matrix (Config ℓ) (Config ℓ) ℂ :=
  fun A B => if ∀ j, j ≠ i → (j ∈ A ↔ j ∈ B) then M (decide (i ∈ A)) (decide (i ∈ B)) else 0

private lemma map_mul' {m n o : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma levels_orthonormal (ℓ : ℕ) : (levels ℓ)ᵀ * levels ℓ = 1 := by
  have h := congrArg (fun A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ => A.map Complex.ofReal)
    (SpinSlots.basis_orthonormal ℓ)
  simp only [map_mul'] at h
  rw [levels, ← Matrix.transpose_map, h]
  ext k m
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma slotMat_add (i : Fin ℓ) (M N : Matrix Bool Bool ℂ) :
    slotMat i (M + N) = slotMat i M + slotMat i N := by
  ext A B
  simp only [slotMat, Matrix.add_apply]
  split_ifs <;> simp

lemma slotMat_smul (i : Fin ℓ) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    slotMat i (c • M) = c • slotMat i M := by
  ext A B
  simp only [slotMat, Matrix.smul_apply]
  split_ifs <;> simp

lemma slotMat_transpose (i : Fin ℓ) (M : Matrix Bool Bool ℂ) : slotMat i Mᵀ = (slotMat i M)ᵀ := by
  ext A B
  have h : (∀ j, j ≠ i → (j ∈ A ↔ j ∈ B)) ↔ ∀ j, j ≠ i → (j ∈ B ↔ j ∈ A) :=
    forall₂_congr fun _ _ => Iff.comm
  simp only [slotMat, Matrix.transpose_apply, h]

/-- The raising matrix of one slot. -/
private def up : Matrix Bool Bool ℂ := fun s t => if s = true ∧ t = false then 1 else 0

private lemma slotSpin_zero : slotSpin 0 = (1 / 2 : ℂ) • (up + upᵀ) := by
  ext s t
  cases s <;> cases t <;> simp [slotSpin, up]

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

private lemma sum_third (ℓ : ℕ) :
    ∑ i : Fin ℓ, slotMat i (slotSpin 2) = (diagonalZ ℓ).map Complex.ofReal := by
  ext A B
  rw [Matrix.sum_apply, Matrix.map_apply, diagonalZ, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    have h1 (i : Fin ℓ) : slotMat i (slotSpin 2) A A = (if i ∈ A then 1 else 0) - 1 / 2 := by
      by_cases hi : i ∈ A <;> simp [slotMat, slotSpin, hi]
      norm_num
    simp only [h1, Finset.sum_sub_distrib]
    simp
    ring
  · refine (Finset.sum_eq_zero fun i _ => ?_).trans (by simp)
    rw [slotMat]
    split_ifs with h1
    · have h2 : ¬(i ∈ A ↔ i ∈ B) := fun h2 => h <| by
        ext j
        by_cases hj : j = i
        · rw [hj, h2]
        · exact h1 j hj
      by_cases h3 : i ∈ A <;> by_cases h4 : i ∈ B <;> simp_all [slotSpin]
    · rfl

/-- **The total spin of the slots of a site is the spin of the site.** -/
lemma sum_slotMat (ℓ : ℕ) (a : Fin 3) :
    (∑ i : Fin ℓ, slotMat i (slotSpin a)) * levels ℓ = levels ℓ * spinMatrix ℓ a := by
  have h1 : (raising ℓ).map Complex.ofReal * levels ℓ = levels ℓ * spinRaise ℓ := by
    rw [levels, ← map_mul', SpinSlots.raising_intertwines, map_mul', spinRaise_eq]
  have h2 : ((raising ℓ).map Complex.ofReal)ᵀ * levels ℓ = levels ℓ * (spinRaise ℓ)ᴴ := by
    rw [levels, ← Matrix.transpose_map, ← map_mul', SpinSlots.lowering_intertwines, map_mul',
      spinRaise_star]
  have h3 : (diagonalZ ℓ).map Complex.ofReal * levels ℓ = levels ℓ * spin3 ℓ := by
    rw [levels, ← map_mul', SpinSlots.diagonal_intertwines, map_mul', spin3_eq]
  fin_cases a
  · change (∑ i : Fin ℓ, slotMat i (slotSpin 0)) * levels ℓ =
      levels ℓ * ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))
    simp only [slotSpin_zero, slotMat_smul, slotMat_add, slotMat_transpose]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.transpose_sum, sum_up, Matrix.smul_mul,
      Matrix.add_mul, h1, h2, Matrix.mul_smul, Matrix.mul_add]
  · change (∑ i : Fin ℓ, slotMat i (slotSpin 1)) * levels ℓ =
      levels ℓ * ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))
    simp only [slotSpin_one, slotMat_smul, slotMat_add, slotMat_transpose]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Matrix.transpose_sum, sum_up,
      Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, h1, h2, Matrix.mul_smul, Matrix.mul_sub,
      neg_one_smul, sub_eq_add_neg]
  · change (∑ i : Fin ℓ, slotMat i (slotSpin 2)) * levels ℓ = levels ℓ * spin3 ℓ
    rw [sum_third, h3]

private lemma levels_perm (σ : Equiv.Perm (Fin ℓ)) (A : Config ℓ) (k : Fin (ℓ + 1)) :
    levels ℓ (A.map σ.toEmbedding) k = levels ℓ A k := by
  simp only [levels, Matrix.map_apply, SpinSlots.basis, Finset.card_map]

private lemma slotMat_perm (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) (M : Matrix Bool Bool ℂ)
    (A B : Config ℓ) :
    slotMat (σ i) M (A.map σ.toEmbedding) (B.map σ.toEmbedding) = slotMat i M A B := by
  have h1 (j : Fin ℓ) (A : Config ℓ) : σ j ∈ A.map σ.toEmbedding ↔ j ∈ A := by
    simp [Finset.mem_map_equiv]
  have h2 : (∀ j, j ≠ σ i → (j ∈ A.map σ.toEmbedding ↔ j ∈ B.map σ.toEmbedding)) ↔
      ∀ j, j ≠ i → (j ∈ A ↔ j ∈ B) := by
    rw [← σ.forall_congr_right]
    simp only [h1, σ.injective.ne_iff]
  simp only [slotMat, h1, h2]

private lemma slot_same (i j : Fin ℓ) (M : Matrix Bool Bool ℂ) :
    (levels ℓ)ᵀ * slotMat i M * levels ℓ = (levels ℓ)ᵀ * slotMat j M * levels ℓ := by
  set σ : Equiv.Perm (Fin ℓ) := Equiv.swap i j
  have hσ : σ i = j := Equiv.swap_apply_left i j
  let e : Config ℓ ≃ Config ℓ := Equiv.finsetCongr σ
  have he (A : Config ℓ) : e A = A.map σ.toEmbedding := rfl
  ext k m
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [he, levels_perm]
  congr 1
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [he, levels_perm, ← hσ, slotMat_perm]

/-- **The compression of one slot.** -/
lemma slot_compress (i : Fin ℓ) (a : Fin 3) :
    (levels ℓ)ᵀ * slotMat i (slotSpin a) * levels ℓ = (ℓ : ℂ)⁻¹ • spinMatrix ℓ a := by
  have h1 : ∑ j : Fin ℓ, (levels ℓ)ᵀ * slotMat j (slotSpin a) * levels ℓ = spinMatrix ℓ a := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.mul_assoc, sum_slotMat, ← Matrix.mul_assoc,
      levels_orthonormal, Matrix.one_mul]
  rw [Finset.sum_congr rfl fun j _ => slot_same j i (slotSpin a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at h1
  have hℓ : (ℓ : ℂ) ≠ 0 := by
    have := i.pos
    exact_mod_cast this.ne'
  rw [← h1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hℓ, one_smul]

/-! ### All sites -/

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

/-- The symmetric vectors of the slots of all sites. -/
private def allLevels (X : Type) [Fintype X] (ℓ : ℕ) : Matrix (X → Config ℓ) (X → Fin (ℓ + 1)) ℂ :=
  tensor fun _ : X => levels ℓ

private lemma compress_eq (A : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) :
    compress ℓ A = (allLevels X ℓ)ᵀ * Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) A *
      allLevels X ℓ := by
  have h : (tensor fun _ : X => SpinSlots.basis ℓ).map Complex.ofReal = allLevels X ℓ := by
    ext a b
    simp only [allLevels, tensor, levels, Matrix.map_apply, Complex.ofReal_prod]
  rw [compress, h]

private lemma allLevels_orthonormal : (allLevels X ℓ)ᵀ * allLevels X ℓ = 1 :=
  tensor_orthonormal _ (levels_orthonormal ℓ)

lemma compress_add (A B : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) :
    compress ℓ (A + B) = compress ℓ A + compress ℓ B := by
  rw [compress_eq, compress_eq, compress_eq, ← Matrix.add_mul, ← Matrix.mul_add]
  rfl

lemma compress_smul (c : ℂ) (A : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) :
    compress ℓ (c • A) = c • compress ℓ A := by
  rw [compress_eq, compress_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rfl

/-- The compression as a linear map. -/
def compressMap (X : Type) [Fintype X] (ℓ : ℕ) :
    Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ →ₗ[ℂ] Observable X ℓ where
  toFun := compress ℓ
  map_add' := compress_add
  map_smul' := compress_smul

lemma compress_sum {ι : Type*} (s : Finset ι)
    (A : ι → Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) :
    compress ℓ (∑ i ∈ s, A i) = ∑ i ∈ s, compress ℓ (A i) :=
  map_sum (compressMap X ℓ) A s

lemma compress_sub (A B : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) :
    compress ℓ (A - B) = compress ℓ A - compress ℓ B :=
  map_sub (compressMap X ℓ) A B

lemma compress_one : compress ℓ (1 : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) = 1 := by
  have h : Matrix.reindex (configEquiv (X := X) ℓ) (configEquiv ℓ)
      (1 : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) = 1 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  rw [compress_eq, h, Matrix.mul_one, allLevels_orthonormal]

lemma compress_hermitian {A : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ}
    (hA : A.IsHermitian) : (compress ℓ A).IsHermitian := by
  have h : (allLevels X ℓ)ᵀ = (allLevels X ℓ)ᴴ := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, allLevels, tensor, levels,
      Matrix.map_apply, star_prod, Complex.star_def, Complex.conj_ofReal]
  rw [compress_eq, h]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ (hA.submatrix _)

private lemma reindex_mul (A B : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) :
    Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (A * B) =
      Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) A *
        Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) B := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B _ _ _).symm

private lemma sandwich_same (x : X) (M : Matrix (Config ℓ) (Config ℓ) ℂ) :
    (allLevels X ℓ)ᵀ * onsite x M * allLevels X ℓ = atSite x ((levels ℓ)ᵀ * M * levels ℓ) := by
  rw [← onsite_atSite, allLevels, tensor_transpose, onsite, onsite, tensor_mul, tensor_mul]
  congr 1
  funext y
  by_cases h : y = x
  · subst h
    simp
  · simp [h, levels_orthonormal]

private lemma sandwich_ne {x y : X} (hxy : x ≠ y) (M N : Matrix (Config ℓ) (Config ℓ) ℂ) :
    (allLevels X ℓ)ᵀ * (onsite x M * onsite y N) * allLevels X ℓ =
      atSite x ((levels ℓ)ᵀ * M * levels ℓ) * atSite y ((levels ℓ)ᵀ * N * levels ℓ) := by
  rw [← onsite_atSite, ← onsite_atSite, allLevels, tensor_transpose, onsite, onsite, onsite, onsite,
    tensor_mul, tensor_mul, tensor_mul, tensor_mul]
  congr 1
  funext z
  by_cases hx : z = x
  · subst hx
    simp [hxy]
  · by_cases hy : z = y
    · subst hy
      simp [hx]
    · simp [hx, hy, levels_orthonormal]

/-- The compression of two slot matrices at one site. -/
def pairMat (ℓ : ℕ) (i j : Fin ℓ) (a b : Fin 3) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ :=
  (levels ℓ)ᵀ * (slotMat i (slotSpin a) * slotMat j (slotSpin b)) * levels ℓ

/-- **Two slots at one site.** -/
lemma compress_pair_same (x : X) (i j : Fin ℓ) (a b : Fin 3) :
    compress ℓ (atSlot (x, i) (slotSpin a) * atSlot (x, j) (slotSpin b)) =
      atSite x (pairMat ℓ i j a b) := by
  rw [compress_eq, reindex_mul, reindex_atSlot, reindex_atSlot, local_mul, sandwich_same, pairMat]

/-- **Two slots at different sites.** -/
lemma compress_pair_ne {x y : X} (hxy : x ≠ y) (i j : Fin ℓ) (a b : Fin 3) :
    compress ℓ (atSlot (x, i) (slotSpin a) * atSlot (y, j) (slotSpin b)) =
      atSite x ((ℓ : ℂ)⁻¹ • spinMatrix ℓ a) * atSite y ((ℓ : ℂ)⁻¹ • spinMatrix ℓ b) := by
  rw [compress_eq, reindex_mul, reindex_atSlot, reindex_atSlot, sandwich_ne hxy, slot_compress,
    slot_compress]

/-- Two slots at one site, for any choice of the instance on the colorings. -/
lemma compress_pair_same' [F : Fintype ((X × Fin ℓ) → Bool)] (x : X) (i j : Fin ℓ) (a b : Fin 3) :
    compress ℓ (atSlot (x, i) (slotSpin a) * atSlot (x, j) (slotSpin b)) =
      atSite x (pairMat ℓ i j a b) := by
  rw [← compress_pair_same]
  congr!

/-- Two slots at different sites, for any choice of the instances on the configurations. -/
lemma compress_pair_ne' [F : Fintype ((X × Fin ℓ) → Bool)] [F' : Fintype (X → Fin (ℓ + 1))]
    {x y : X} (hxy : x ≠ y) (i j : Fin ℓ) (a b : Fin 3) :
    compress ℓ (atSlot (x, i) (slotSpin a) * atSlot (y, j) (slotSpin b)) =
      atSite x ((ℓ : ℂ)⁻¹ • spinMatrix ℓ a) * atSite y ((ℓ : ℂ)⁻¹ • spinMatrix ℓ b) := by
  have h := compress_pair_ne hxy i j a b
  convert h using 1
  · congr!
  · congr!

/-- A sum over all slots of the sites acts on the symmetric vectors as a sum of spins. -/
private lemma reindex_slotSum (w : X → ℝ) (b : Fin 3) :
    Matrix.reindex (configEquiv ℓ) (configEquiv ℓ)
        (slotSum (fun i : X × Fin ℓ => w i.1) b) * allLevels X ℓ =
      allLevels X ℓ * spinField ℓ b fun x => (w x : ℂ) := by
  have h1 : Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (slotSum (fun i : X × Fin ℓ => w i.1) b) =
      ∑ x, (w x : ℂ) • onsite x (∑ i : Fin ℓ, slotMat i (slotSpin b)) := by
    have h2 : Matrix.reindex (configEquiv ℓ) (configEquiv ℓ)
        (slotSum (fun i : X × Fin ℓ => w i.1) b) = ∑ p : X × Fin ℓ, (w p.1 : ℂ) •
          Matrix.reindex (configEquiv ℓ) (configEquiv ℓ) (atSlot p (slotSpin b)) := by
      ext A B
      simp only [slotSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply]
    rw [h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [reindex_atSlot]
    rw [← Finset.smul_sum]
    congr 1
    ext A B
    simp only [Matrix.sum_apply, onsite_entry]
    split_ifs <;> simp
  rw [h1, Matrix.sum_mul, spinField, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, allLevels, local_intertwines x _ _ _ (sum_slotMat ℓ b),
    onsite_atSite]

/-- **A sum over all slots of the sites** can be taken out of the compression. -/
lemma compress_mul_slotSum (A : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) (w : X → ℝ)
    (b : Fin 3) : compress ℓ (A * slotSum (fun i : X × Fin ℓ => w i.1) b) =
      compress ℓ A * spinField ℓ b fun x => (w x : ℂ) := by
  rw [compress_eq, reindex_mul, Matrix.mul_assoc, Matrix.mul_assoc, reindex_slotSum, compress_eq,
    Matrix.mul_assoc, Matrix.mul_assoc]

lemma compress_slotSum (w : X → ℝ) (b : Fin 3) :
    compress ℓ (slotSum (fun i : X × Fin ℓ => w i.1) b) = spinField ℓ b fun x => (w x : ℂ) := by
  have h := compress_mul_slotSum (ℓ := ℓ) 1 w b
  rwa [Matrix.one_mul, compress_one, Matrix.one_mul] at h

/-- The compression of a product of two sums over all slots of the sites. -/
lemma compress_slotSum_mul (v w : X → ℝ) (a b : Fin 3) :
    compress ℓ (slotSum (fun i : X × Fin ℓ => v i.1) a * slotSum (fun i : X × Fin ℓ => w i.1) b) =
      (spinField ℓ a fun x => (v x : ℂ)) * spinField ℓ b fun x => (w x : ℂ) := by
  rw [compress_mul_slotSum, compress_slotSum]

end HeisenbergDyson
