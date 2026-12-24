-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPressureTrace
public import HeisenbergDyson.Mesh

@[expose] public section

/-!
# The layers of the mesh, compressed to the colorings of the interior

A layer inside the interior stays the same exchange, a layer outside becomes the identity, and a layer
that crosses the boundary lies entrywise between `1 - p` times the identity and the identity. Entries of
products of nonnegative matrices are monotone, so the pinned color sum lies between the trace of the
inner layers and this trace times the probability that no crossing layer acts.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open OAI.Heisenberg OAI.Heisenberg.MeshPair

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance meshLayersDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.Compress

variable {V W : Type} [Fintype V] [Fintype W]

/-! ### Products of nonnegative matrices -/

lemma product_mono {X : Type} [Fintype X] [DecidableEq X] (n : ℕ) (A B : Fin n → Matrix X X ℝ)
    (h0 : ∀ j x y, 0 ≤ A j x y) (h1 : ∀ j x y, A j x y ≤ B j x y) (x y : X) :
    0 ≤ Serial.product n A x y ∧ Serial.product n A x y ≤ Serial.product n B x y := by
  induction n generalizing y with
  | zero =>
    simp only [Serial.product, le_refl, and_true, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    have hh := ih (fun i => A i.succ) (fun i => B i.succ) (fun j => h0 j.succ) fun j => h1 j.succ
    simp only [Serial.product, Matrix.mul_apply]
    exact ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hh k).1 (h0 0 k y),
      Finset.sum_le_sum fun k _ => mul_le_mul (hh k).2 (h1 0 k y) (h0 0 k y)
        ((hh k).1.trans (hh k).2)⟩

lemma product_smul {X : Type} [Fintype X] [DecidableEq X] (n : ℕ) (κ : Fin n → ℝ) (A : Fin n → Matrix X X ℝ) :
    Serial.product n (fun j => κ j • A j) = (∏ j, κ j) • Serial.product n A := by
  induction n with
  | zero => simp [Serial.product]
  | succ n ih =>
    simp only [Serial.product]
    rw [ih (fun j => κ j.succ), Fin.prod_univ_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm]

/-! ### One layer -/

lemma coin_apply (u v : V) (p : ℝ) (x y : V → Bool) :
    Surface.colorCoin u v p x y =
      (1 - p) * (if x = y then 1 else 0) + p * SlotColor.matrix (Equiv.swap u v) x y := by
  simp only [Surface.colorCoin, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

lemma coin_zero (u v : V) : Surface.colorCoin u v 0 = 1 := by
  simp only [Surface.colorCoin, sub_zero, one_smul, zero_smul, add_zero]

lemma coin_self (u : V) (p : ℝ) : Surface.colorCoin u u p = 1 := by
  rw [Surface.colorCoin, Equiv.swap_self]
  change (1 - p) • (1 : Matrix (V → Bool) (V → Bool) ℝ) + p • SlotColor.matrix (1 : Equiv.Perm V) = 1
  rw [SlotColor.matrix_one, ← add_smul, sub_add_cancel, one_smul]

omit [Fintype V] [Fintype W] in
lemma permute_inner {ι : W → V} (hι : Function.Injective ι) (u v : W) (s : W → Bool) :
    SlotColor.permute (Equiv.swap (ι u) (ι v)) (ext ι s) =
      ext ι (SlotColor.permute (Equiv.swap u v) s) := by
  funext y
  rw [SlotColor.permute_apply, Equiv.symm_swap]
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨w, rfl⟩ := hy
    rw [hι.swap_apply, ext_apply hι, ext_apply hι, SlotColor.permute_apply, Equiv.symm_swap]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hy ⟨u, h.symm⟩) (fun h => hy ⟨v, h.symm⟩),
      ext_outside s hy, ext_outside _ hy]

omit [Fintype V] [Fintype W] in
lemma permute_same {u v : V} {x : V → Bool} (h : x u = x v) :
    SlotColor.permute (Equiv.swap u v) x = x := by
  funext y
  rw [SlotColor.permute_apply, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

omit [Fintype V] [Fintype W] in
/-- A crossing layer that maps a pinned coloring to a pinned coloring does not change it. -/
lemma permute_crossing {ι : W → V} {u v : V} (hv : v ∉ Set.range ι)
    {s s' : W → Bool} (h : SlotColor.permute (Equiv.swap u v) (ext ι s) = ext ι s') :
    ext ι s = ext ι s' := by
  have h1 := congrFun h v
  rw [SlotColor.permute_apply, Equiv.symm_swap, Equiv.swap_apply_right, ext_outside s' hv] at h1
  rw [← h, permute_same]
  rw [h1, ext_outside s hv]

/-- The slots of a layer inside the range of `ι`; other layers get twice the slot `w₀`. -/
def innerPair (ι : W → V) (w₀ : W) (u v : V) : W × W :=
  if h : u ∈ Set.range ι ∧ v ∈ Set.range ι then (h.1.choose, h.2.choose) else (w₀, w₀)

lemma innerPair_inner {ι : W → V} (hι : Function.Injective ι) (w₀ u v : W) :
    innerPair ι w₀ (ι u) (ι v) = (u, v) := by
  have h : ι u ∈ Set.range ι ∧ ι v ∈ Set.range ι := ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  rw [innerPair, dif_pos h]
  exact Prod.ext (hι h.1.choose_spec) (hι h.2.choose_spec)

lemma innerPair_other {ι : W → V} (w₀ : W) {u v : V}
    (h : ¬ (u ∈ Set.range ι ∧ v ∈ Set.range ι)) : innerPair ι w₀ u v = (w₀, w₀) := dif_neg h

/-- The layer of the interior that belongs to a layer of the volume. -/
def innerCoin (ι : W → V) (w₀ : W) (u v : V) (p : ℝ) : Matrix (W → Bool) (W → Bool) ℝ :=
  Surface.colorCoin (innerPair ι w₀ u v).1 (innerPair ι w₀ u v).2 p

lemma innerCoin_other {ι : W → V} (w₀ : W) {u v : V}
    (h : ¬ (u ∈ Set.range ι ∧ v ∈ Set.range ι)) (p : ℝ) : innerCoin ι w₀ u v p = 1 := by
  rw [innerCoin, innerPair_other w₀ h, coin_self]

lemma innerCoin_zero (ι : W → V) (w₀ : W) (u v : V) : innerCoin ι w₀ u v 0 = 1 := coin_zero _ _

/-- A layer that does not cross the boundary becomes the layer of the interior. -/
lemma compress_coin {ι : W → V} (hι : Function.Injective ι) (w₀ : W) {u v : V}
    (h : u ∈ Set.range ι ↔ v ∈ Set.range ι) (p : ℝ) :
    compress ι (Surface.colorCoin u v p) = innerCoin ι w₀ u v p := by
  by_cases hu : u ∈ Set.range ι
  · obtain ⟨v, rfl⟩ := h.mp hu
    obtain ⟨u, rfl⟩ := hu
    funext s' s
    rw [innerCoin, innerPair_inner hι, compress, Matrix.submatrix_apply, coin_apply, coin_apply]
    simp only [SlotColor.matrix, permute_inner hι, (ext_injective hι).eq_iff]
  · rw [innerCoin_other w₀ fun hh => hu hh.1]
    funext s' s
    have h1 : ext ι s u = ext ι s v := by
      rw [ext_outside s hu, ext_outside s fun hv => hu (h.mpr hv)]
    rw [compress, Matrix.submatrix_apply, coin_apply, Matrix.one_apply]
    simp only [SlotColor.matrix, permute_same h1, (ext_injective hι).eq_iff, eq_comm (a := s)]
    ring

/-- A crossing layer lies between `1 - p` times the identity and the identity. -/
lemma compress_crossing {ι : W → V} (hι : Function.Injective ι) {u v : V}
    (h : ¬ (u ∈ Set.range ι ↔ v ∈ Set.range ι)) {p : ℝ} (hp : 0 ≤ p) (s' s : W → Bool) :
    (1 - p) * (1 : Matrix (W → Bool) (W → Bool) ℝ) s' s ≤ compress ι (Surface.colorCoin u v p) s' s ∧
      compress ι (Surface.colorCoin u v p) s' s ≤ (1 : Matrix (W → Bool) (W → Bool) ℝ) s' s := by
  have hkey : SlotColor.permute (Equiv.swap u v) (ext ι s) = ext ι s' → s' = s := by
    intro hh
    by_cases hv : v ∈ Set.range ι
    · have hu : u ∉ Set.range ι := fun hu => h (iff_of_true hu hv)
      rw [Equiv.swap_comm] at hh
      exact (ext_injective hι (permute_crossing hu hh)).symm
    · exact (ext_injective hι (permute_crossing hv hh)).symm
  rw [compress, Matrix.submatrix_apply, coin_apply, Matrix.one_apply]
  simp only [SlotColor.matrix, (ext_injective hι).eq_iff]
  by_cases he : s' = s
  · rw [if_pos he]
    split_ifs <;> constructor <;> linarith
  · rw [if_neg he, if_neg fun hh => he (hkey hh)]
    constructor <;> linarith

lemma coin_nonneg (u v : W) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (x y : W → Bool) :
    0 ≤ Surface.colorCoin u v p x y := by
  rw [coin_apply, SlotColor.matrix]
  have h1 : (0 : ℝ) ≤ if x = y then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if SlotColor.permute (Equiv.swap u v) y = x then 1 else 0 := by
    split_ifs <;> norm_num
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) h1) (mul_nonneg hp.1 h2)

/-- The factor of a layer: the probability that it does not act, if it crosses the boundary. -/
def factor (ι : W → V) (u v : V) (p : ℝ) : ℝ :=
  if u ∈ Set.range ι ↔ v ∈ Set.range ι then 1 else 1 - p

lemma factor_nonneg (ι : W → V) (u v : V) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) : 0 ≤ factor ι u v p := by
  unfold factor
  split_ifs
  · exact zero_le_one
  · linarith [hp.2]

lemma layer_sandwich {ι : W → V} (hι : Function.Injective ι) (w₀ : W) (u v : V) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (s' s : W → Bool) :
    (factor ι u v p • innerCoin ι w₀ u v p) s' s ≤ compress ι (Surface.colorCoin u v p) s' s ∧
      compress ι (Surface.colorCoin u v p) s' s ≤ innerCoin ι w₀ u v p s' s := by
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases h : u ∈ Set.range ι ↔ v ∈ Set.range ι
  · rw [factor, if_pos h, one_mul, compress_coin hι w₀ h]
    exact ⟨le_rfl, le_rfl⟩
  · rw [factor, if_neg h, innerCoin_other w₀ fun hh => h (iff_of_true hh.1 hh.2)]
    exact compress_crossing hι h hp.1 s' s

variable {N : ℕ}

/-- The sum over the colorings of the interior, with the inner layers only. -/
def innerSum (ι : W → V) (w₀ : W) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ s : W → Bool, Serial.product (N + 1) (fun j => innerCoin ι w₀ (a j) (b j) (p j)) s s *
    z ^ (Finset.univ.filter fun w => s w = false).card

/-- **The sandwich.** The pinned color sum is at most the sum of the inner layers, and at least this
sum times the probability that no crossing layer acts. -/
theorem pinnedSum_sandwich {ι : W → V} (hι : Function.Injective ι) (w₀ : W) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    (∏ j, factor ι (a j) (b j) (p j)) * innerSum ι w₀ a b p z ≤
        Field.pinnedSum a b p (Set.range ι) 0 z ∧
      Field.pinnedSum a b p (Set.range ι) 0 z ≤ innerSum ι w₀ a b p z := by
  have h0 (j : Fin (N + 1)) (x y : W → Bool) :
      0 ≤ (factor ι (a j) (b j) (p j) • innerCoin ι w₀ (a j) (b j) (p j)) x y :=
    mul_nonneg (factor_nonneg ι _ _ (hp j)) (coin_nonneg _ _ (hp j) x y)
  have h1 (j : Fin (N + 1)) := layer_sandwich hι w₀ (a j) (b j) (hp j)
  have hlo := product_mono (N + 1) _ _ h0 fun j x y => (h1 j x y).1
  have hhi := product_mono (N + 1) _ _ (fun j x y => (h0 j x y).trans (h1 j x y).1)
    fun j x y => (h1 j x y).2
  rw [pinnedSum_compress hι, innerSum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun s _ => ?_
    have h := (hlo s s).2
    rw [product_smul, Matrix.smul_apply, smul_eq_mul] at h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg hz _)
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hhi s s).2 (pow_nonneg hz _)

lemma prod_factor (ι : W → V) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) :
    ∏ j, factor ι (a j) (b j) (p j) =
      ∏ j ∈ Finset.univ.filter (fun j => ¬ (a j ∈ Set.range ι ↔ b j ∈ Set.range ι)), (1 - p j) := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [factor, ite_not]

/-! ### Products of layers that do not cross the boundary -/

/-- The matrix maps pinned colorings to pinned colorings. -/
def KeepsPins (ι : W → V) (K : Matrix (V → Bool) (V → Bool) ℝ) : Prop :=
  ∀ s, ∀ x ∉ Set.range (ext ι), K x (ext ι s) = 0

lemma compress_mul {ι : W → V} (hι : Function.Injective ι) (A : Matrix (V → Bool) (V → Bool) ℝ)
    {B : Matrix (V → Bool) (V → Bool) ℝ} (hB : KeepsPins ι B) :
    compress ι (A * B) = compress ι A * compress ι B := by
  funext s' s
  simp only [compress, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective (ext ι) (ext_injective hι)
    (fun y => A (ext ι s') (ext ι y) * B (ext ι y) (ext ι s))
    (fun x => A (ext ι s') x * B x (ext ι s))
    (fun x hx => by rw [hB s x hx, mul_zero]) fun _ => rfl).symm

lemma KeepsPins.mul {ι : W → V} {A B : Matrix (V → Bool) (V → Bool) ℝ} (hA : KeepsPins ι A)
    (hB : KeepsPins ι B) : KeepsPins ι (A * B) := by
  intro s x hx
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ Set.range (ext ι)
  · obtain ⟨u, rfl⟩ := hy
    rw [hA u x hx, zero_mul]
  · rw [hB s y hy, mul_zero]

lemma keepsPins_one (ι : W → V) : KeepsPins ι (1 : Matrix (V → Bool) (V → Bool) ℝ) := by
  intro s x hx
  exact Matrix.one_apply_ne fun h => hx ⟨s, h.symm⟩

lemma keepsPins_coin {ι : W → V} (hι : Function.Injective ι) {u v : V}
    (h : u ∈ Set.range ι ↔ v ∈ Set.range ι) (p : ℝ) : KeepsPins ι (Surface.colorCoin u v p) := by
  intro s x hx
  have h1 : SlotColor.permute (Equiv.swap u v) (ext ι s) ∈ Set.range (ext ι) := by
    by_cases hu : u ∈ Set.range ι
    · obtain ⟨v, rfl⟩ := h.mp hu
      obtain ⟨u, rfl⟩ := hu
      exact ⟨_, (permute_inner hι u v s).symm⟩
    · rw [permute_same]
      · exact ⟨s, rfl⟩
      · rw [ext_outside s hu, ext_outside s fun hv => hu (h.mpr hv)]
  have h2 : ¬ x = ext ι s := fun hh => hx ⟨s, hh.symm⟩
  have h3 : ¬ SlotColor.permute (Equiv.swap u v) (ext ι s) = x := fun hh => hx (hh ▸ h1)
  rw [coin_apply, SlotColor.matrix, if_neg h2, if_neg h3, mul_zero, mul_zero, add_zero]

lemma prefix_keeps {ι : W → V} (hι : Function.Injective ι) (K : ℕ → Matrix (V → Bool) (V → Bool) ℝ)
    (n : ℕ) (hK : ∀ j < n, KeepsPins ι (K j)) :
    KeepsPins ι (prefixMatrix K n) ∧
      compress ι (prefixMatrix K n) = prefixMatrix (fun j => compress ι (K j)) n := by
  induction n with
  | zero =>
    refine ⟨keepsPins_one ι, ?_⟩
    funext s' s
    simp only [prefixMatrix, compress, Matrix.submatrix_apply, Matrix.one_apply,
      (ext_injective hι).eq_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hK j (Nat.lt_succ_of_lt hj)
    refine ⟨(hK n (Nat.lt_succ_self n)).mul h1, ?_⟩
    rw [prefixMatrix, prefixMatrix, compress_mul hι _ h1, h2]

/-! ### The slots of the interior -/

/-- The slots over the interior as slots of the volume. -/
def incl {d : ℕ} (B : Type) {Λ D : Finset (Fin d → ℤ)} (hD : D ⊆ Λ)
    (w : SpatialFrame.Slots (B := B) D) : SpatialFrame.Slots (B := B) Λ :=
  (⟨w.1.val, hD w.1.2⟩, w.2)

lemma incl_injective {d : ℕ} (B : Type) {Λ D : Finset (Fin d → ℤ)} (hD : D ⊆ Λ) :
    Function.Injective (incl B hD) := by
  rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ h
  simp only [incl, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

lemma mem_range_incl {d : ℕ} (B : Type) {Λ D : Finset (Fin d → ℤ)} (hD : D ⊆ Λ)
    (x : SpatialFrame.Slots (B := B) Λ) : x ∈ Set.range (incl B hD) ↔ x.1.val ∈ D := by
  constructor
  · rintro ⟨w, rfl⟩
    exact w.1.2
  · exact fun h => ⟨(⟨x.1.val, h⟩, x.2), rfl⟩

lemma range_incl {d : ℕ} (B : Type) {Λ D : Finset (Fin d → ℤ)} (hD : D ⊆ Λ) :
    Set.range (incl B hD) = Pattern.inside B Λ D := Set.ext (mem_range_incl B hD)

end HeisenbergDyson.Compress
