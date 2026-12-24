-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPressureLayers
public import OAI.MathematicalPhysics.Heisenberg.SymmetrizedSurface

@[expose] public section

/-!
# The seam over the interior

The layers of the seam give a uniform permutation of the slots of each site. Restricted to the sites of
the interior the permutation is again uniform, so the seam becomes the symmetrizer of the interior.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.MeshPair

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance meshSeamDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.Compress

/-! ### A uniform function, restricted -/

lemma sum_restrict {X Y G : Type} [Fintype X] [Fintype Y] [Group G] [Fintype G] {e : X → Y}
    (he : Function.Injective e) (g : (X → G) → ℝ) :
    (Fintype.card (X → G) : ℝ) * ∑ κ : Y → G, g (κ ∘ e) =
      (Fintype.card (Y → G) : ℝ) * ∑ κ : X → G, g κ := by
  have h1 (h : X → G) : ∑ κ : Y → G, g (κ ∘ e) = ∑ κ : Y → G, g (κ ∘ e * h) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Function.extend e h 1)) fun κ : Y → G => g (κ ∘ e)]
    refine Finset.sum_congr rfl fun κ _ => congrArg g ?_
    funext x
    simp only [Function.comp_apply, Equiv.coe_mulRight, Pi.mul_apply, he.extend_apply]
  have h2 (κ : Y → G) : ∑ h : X → G, g (κ ∘ e * h) = ∑ h : X → G, g h :=
    Equiv.sum_comp (Equiv.mulLeft (κ ∘ e)) g
  calc (Fintype.card (X → G) : ℝ) * ∑ κ : Y → G, g (κ ∘ e)
      = ∑ _h : X → G, ∑ κ : Y → G, g (κ ∘ e) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ h : X → G, ∑ κ : Y → G, g (κ ∘ e * h) := Finset.sum_congr rfl fun h _ => h1 h
    _ = ∑ κ : Y → G, ∑ h : X → G, g (κ ∘ e * h) := Finset.sum_comm
    _ = ∑ _κ : Y → G, ∑ h : X → G, g h := Finset.sum_congr rfl fun κ _ => h2 κ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Permutations that keep every site -/

variable {d ℓ : ℕ} {Λ D : Finset (Fin d → ℤ)}

lemma fiberPerm_injective {X : Type} :
    Function.Injective (SlotTensor.fiberPerm : (X → Equiv.Perm (Fin ℓ)) → Equiv.Perm (X × Fin ℓ)) := by
  intro κ κ' h
  funext x
  ext i
  have h1 := congrArg Prod.snd (Equiv.congr_fun h (x, i))
  exact congrArg Fin.val h1

lemma exists_fiberPerm {X : Type} (π : Equiv.Perm (X × Fin ℓ)) (hπ : ∀ x, (π x).1 = x.1) :
    ∃ κ : X → Equiv.Perm (Fin ℓ), SlotTensor.fiberPerm κ = π := by
  have hinj (x : X) : Function.Injective fun i : Fin ℓ => (π (x, i)).2 := by
    intro i j h
    have h1 : π (x, i) = π (x, j) := Prod.ext ((hπ (x, i)).trans (hπ (x, j)).symm) h
    exact (Prod.mk.inj (π.injective h1)).2
  refine ⟨fun x => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj x)), ?_⟩
  ext1 ⟨x, i⟩
  exact Prod.ext (hπ (x, i)).symm rfl

lemma onsite_sum (f : Equiv.Perm (SpatialFrame.Slots (B := Fin ℓ) Λ) → ℝ) :
    ∑ π ∈ onsitePerms (Fin ℓ) Λ, f π = ∑ κ : Λ → Equiv.Perm (Fin ℓ), f (SlotTensor.fiberPerm κ) := by
  symm
  refine Finset.sum_nbij SlotTensor.fiberPerm ?_ fiberPerm_injective.injOn ?_ fun _ _ => rfl
  · intro κ _
    exact Finset.mem_filter.mpr ⟨by simp only [Finset.mem_univ], fun _ => rfl⟩
  · intro π hπ
    obtain ⟨κ, hκ⟩ := exists_fiberPerm π (Finset.mem_filter.mp hπ).2
    exact ⟨κ, by simp only [Finset.coe_univ, Set.mem_univ], hκ⟩

lemma onsite_card : ((onsitePerms (Fin ℓ) Λ).card : ℝ) = Fintype.card (Λ → Equiv.Perm (Fin ℓ)) := by
  have h := onsite_sum (ℓ := ℓ) (Λ := Λ) fun _ => 1
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using h

/-- The sites of the interior as sites of the volume. -/
def inclSite (hD : D ⊆ Λ) (x : D) : Λ := ⟨x.val, hD x.2⟩

lemma inclSite_injective (hD : D ⊆ Λ) : Function.Injective (inclSite hD) := by
  intro x y h
  have h1 : x.val = y.val := congrArg (fun u : Λ => u.val) h
  exact Subtype.ext h1

lemma permute_fiber (hD : D ⊆ Λ) (κ : Λ → Equiv.Perm (Fin ℓ))
    (s : SpatialFrame.Slots (B := Fin ℓ) D → Bool) :
    SlotColor.permute (SlotTensor.fiberPerm κ) (ext (incl (Fin ℓ) hD) s) =
      ext (incl (Fin ℓ) hD) (SlotColor.permute (SlotTensor.fiberPerm (κ ∘ inclSite hD)) s) := by
  funext y
  rw [SlotColor.permute_apply]
  by_cases hy : y ∈ Set.range (incl (Fin ℓ) hD)
  · obtain ⟨w, rfl⟩ := hy
    rw [ext_apply (incl_injective _ hD), SlotColor.permute_apply]
    exact ext_apply (incl_injective _ hD) s ((SlotTensor.fiberPerm (κ ∘ inclSite hD)).symm w)
  · rw [ext_outside _ hy, ext_outside]
    rw [mem_range_incl] at hy ⊢
    exact hy

lemma matrix_fiber (hD : D ⊆ Λ) (κ : Λ → Equiv.Perm (Fin ℓ))
    (s' s : SpatialFrame.Slots (B := Fin ℓ) D → Bool) :
    SlotColor.matrix (SlotTensor.fiberPerm κ) (ext (incl (Fin ℓ) hD) s') (ext (incl (Fin ℓ) hD) s) =
      SlotColor.matrix (SlotTensor.fiberPerm (κ ∘ inclSite hD)) s' s := by
  simp only [SlotColor.matrix, permute_fiber hD, (ext_injective (incl_injective _ hD)).eq_iff]

/-! ### The product of the seam -/

lemma matrix_prodSwaps {V : Type} [Fintype V] (u v : ℕ → V) (coin : ℕ → Bool) (n : ℕ) :
    SlotColor.matrix (prodSwaps u v coin n) =
      prefixMatrix (fun j => SlotColor.matrix (if coin j then Equiv.swap (u j) (v j) else 1)) n := by
  induction n with
  | zero => exact SlotColor.matrix_one
  | succ n ih =>
    rw [prodSwaps, SlotColor.matrix_mul, ih, prefixMatrix]

lemma matrix_prodSwaps_fin {V : Type} [Fintype V] (u v : ℕ → V) {n : ℕ} (coin : Fin n → Bool) :
    SlotColor.matrix (prodSwaps u v (extendCoins coin) n) =
      Serial.product n fun j => SlotColor.matrix (if coin j then Equiv.swap (u j) (v j) else 1) := by
  rw [matrix_prodSwaps, Serial.prefix_product]
  congr 1
  funext j
  rw [extendCoins, dif_pos j.isLt]

lemma coin_sum {V : Type} [Fintype V] (u v : V) (p : ℝ) : Surface.colorCoin u v p =
    ∑ c : Bool, (if c then p else 1 - p) • SlotColor.matrix (if c then Equiv.swap u v else 1) := by
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, SlotColor.matrix_one, Surface.colorCoin]
  rw [add_comm]

variable {C : FiniteRangeCoupling d} {m₀ : ℕ}

lemma seam_product {B : Type} [Fintype B] {a b : ℕ → SpatialFrame.Slots (B := B) Λ} {w σ : ℕ → ℝ}
    {Q : ℕ} (h : Round C a b w σ Q m₀) (x y : SpatialFrame.Slots (B := B) Λ → Bool) :
    prefixMatrix (fun i => Surface.colorCoin (a i) (b i) (σ i)) Q x y =
      ((onsitePerms B Λ).card : ℝ)⁻¹ * ∑ π ∈ onsitePerms B Λ, SlotColor.matrix π x y := by
  rw [Serial.prefix_product]
  simp only [coin_sum]
  rw [← Serial.mean_product (B := Bool) Q (fun j c => if c then σ j else 1 - σ j)
    (fun j c => SlotColor.matrix (if c then Equiv.swap (a j) (b j) else 1))]
  rw [← h.seam fun π => SlotColor.matrix π x y, Matrix.sum_apply]
  refine Finset.sum_congr (by congr!) fun c _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, matrix_prodSwaps_fin]

/-- The seam of the volume, compressed to the interior, is the symmetrizer of the interior. -/
theorem seam_compress (hD : D ⊆ Λ) {a b : ℕ → SpatialFrame.Slots (B := Fin ℓ) Λ} {w σ : ℕ → ℝ}
    {Q : ℕ} (h : Round C a b w σ Q m₀) :
    compress (incl (Fin ℓ) hD) (prefixMatrix (fun i => Surface.colorCoin (a i) (b i) (σ i)) Q) =
      Surface.colorSymmetrizer D ℓ := by
  funext s' s
  rw [compress, Matrix.submatrix_apply, seam_product h, onsite_card, onsite_sum]
  simp only [matrix_fiber hD]
  have h1 := sum_restrict (inclSite_injective hD)
    fun κ : D → Equiv.Perm (Fin ℓ) => SlotColor.matrix (SlotTensor.fiberPerm κ) s' s
  have h2 : (Fintype.card (D → Equiv.Perm (Fin ℓ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3 : (Fintype.card (Λ → Equiv.Perm (Fin ℓ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h4 : Surface.colorSymmetrizer D ℓ s' s = (Fintype.card (D → Equiv.Perm (Fin ℓ)) : ℝ)⁻¹ *
      ∑ κ : D → Equiv.Perm (Fin ℓ), SlotColor.matrix (SlotTensor.fiberPerm κ) s' s := by
    rw [Surface.colorSymmetrizer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr!
  rw [h4, inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h3 h2, mul_comm]
  refine (Eq.trans ?_ h1).trans ?_
  · congr!
  · rw [mul_comm]
    congr!

/-- The inner layers of the seam multiply to the symmetrizer of the interior. -/
theorem seam_inner (hD : D ⊆ Λ) (w₀ : SpatialFrame.Slots (B := Fin ℓ) D)
    {a b : ℕ → SpatialFrame.Slots (B := Fin ℓ) Λ} {w σ : ℕ → ℝ} {q c : ℕ}
    (h : Round C a b w σ (q + c) m₀) (hσ : ∀ i < q, σ i = 0)
    (hs : ∀ i, q ≤ i → i < q + c → (a i).1 = (b i).1) :
    prefixMatrix (fun i => innerCoin (incl (Fin ℓ) hD) w₀ (a (q + i)) (b (q + i)) (σ (q + i))) c =
      Surface.colorSymmetrizer D ℓ := by
  have hι := incl_injective (Fin ℓ) hD
  have hlayer (i : ℕ) (hi : i < q + c) :
      KeepsPins (incl (Fin ℓ) hD) (Surface.colorCoin (a i) (b i) (σ i)) ∧
        compress (incl (Fin ℓ) hD) (Surface.colorCoin (a i) (b i) (σ i)) =
          innerCoin (incl (Fin ℓ) hD) w₀ (a i) (b i) (σ i) := by
    by_cases hq : i < q
    · rw [hσ i hq, coin_zero, innerCoin_zero]
      refine ⟨keepsPins_one _, ?_⟩
      funext s' s
      simp only [compress, Matrix.submatrix_apply, Matrix.one_apply, (ext_injective hι).eq_iff]
    · have h1 : a i ∈ Set.range (incl (Fin ℓ) hD) ↔ b i ∈ Set.range (incl (Fin ℓ) hD) := by
        rw [mem_range_incl, mem_range_incl, hs i (not_lt.mp hq) hi]
      exact ⟨keepsPins_coin hι h1 _, compress_coin hι w₀ h1 _⟩
  rw [← seam_compress hD h, (prefix_keeps hι _ _ fun i hi => (hlayer i hi).1).2, Serial.prefix_add]
  have h1 : prefixMatrix (fun j => compress (incl (Fin ℓ) hD)
      (Surface.colorCoin (a j) (b j) (σ j))) q = 1 := by
    rw [Serial.prefix_congr _ (fun _ => 1) q fun j hj => by
      rw [(hlayer j (by omega)).2, hσ j hj, innerCoin_zero]]
    clear h hσ hs hlayer
    induction q with
    | zero => rfl
    | succ q ih => rw [prefixMatrix, ih, Matrix.one_mul]
  rw [h1, Matrix.mul_one]
  exact Serial.prefix_congr _ _ _ fun j hj => (hlayer (q + j) (by omega)).2.symm

end HeisenbergDyson.Compress
