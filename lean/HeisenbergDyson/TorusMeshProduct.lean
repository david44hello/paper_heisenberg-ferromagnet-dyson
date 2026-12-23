-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.MeshPressure
import HeisenbergDyson.TorusMeshSpin
import HeisenbergDyson.TorusMeshMoments

/-!
# The product of the layers of a mesh with stationary partners

Compressed to the colorings that are `true` on the partners, a switch is a diagonal matrix. So the
product of all layers is the field times the symmetrizer times a power of the product of the bonds. In
the limit of many rounds the power becomes the exchange semigroup.
-/

noncomputable section
open scoped Classical BigOperators Topology Fin.NatCast NNReal
open Filter OAI.Heisenberg OAI.Heisenberg.MeshPair HeisenbergDyson.LeeYang HeisenbergDyson.Compress
open HeisenbergDyson.TorusTrace HeisenbergDyson.TorusSpin

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance torusProductDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.TorusProduct

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- The slots among all slots and partners. -/
def slotIn (w : X × Fin ℓ) : X × (Fin ℓ ⊕ Fin ℓ) := (w.1, Sum.inl w.2)

omit [Fintype X] in
lemma slotIn_injective : Function.Injective (slotIn : X × Fin ℓ → X × (Fin ℓ ⊕ Fin ℓ)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [slotIn, Prod.mk.injEq, Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

omit [Fintype X] in
lemma partner_notMem (x : X) (i : Fin ℓ) :
    ((x, Sum.inr i) : X × (Fin ℓ ⊕ Fin ℓ)) ∉ Set.range (slotIn : X × Fin ℓ → _) := by
  rintro ⟨w, h⟩
  exact Sum.inl_ne_inr (congrArg Prod.snd h)

/-! ### Single layers -/

section Layers
variable {V W : Type} [Fintype V] [Fintype W]

lemma compress_one {ι : W → V} (hι : Function.Injective ι) :
    compress ι (1 : Matrix (V → Bool) (V → Bool) ℝ) = 1 := by
  funext s' s
  simp only [compress, Matrix.submatrix_apply, Matrix.one_apply, (ext_injective hι).eq_iff]

lemma compress_inner {ι : W → V} (hι : Function.Injective ι) (u v : W) (p : ℝ) :
    compress ι (Surface.colorCoin (ι u) (ι v) p) = Surface.colorCoin u v p := by
  rw [compress_coin hι u (iff_of_true ⟨u, rfl⟩ ⟨v, rfl⟩), innerCoin, innerPair_inner hι]

/-- A switch gives the factor `1 - p` to the color `false`. -/
lemma compress_switch {ι : W → V} (hι : Function.Injective ι) (u : W) {v : V}
    (hv : v ∉ Set.range ι) (p : ℝ) :
    compress ι (Surface.colorCoin (ι u) v p) =
      Matrix.diagonal fun s => if s u then 1 else 1 - p := by
  funext s' s
  rw [compress, Matrix.submatrix_apply, coin_apply, SlotColor.matrix, Matrix.diagonal_apply]
  simp only [(ext_injective hι).eq_iff]
  by_cases h : s' = s
  · subst h
    rw [if_pos rfl, if_pos rfl]
    by_cases hu : s' u = true
    · rw [if_pos hu, permute_same (by rw [ext_apply hι, ext_outside _ hv, hu]), if_pos rfl]
      ring
    · rw [if_neg hu, if_neg]
      · ring
      · intro h1
        have h2 := congrFun h1 (ι u)
        rw [SlotColor.permute_apply, Equiv.symm_swap, Equiv.swap_apply_left, ext_outside _ hv,
          ext_apply hι] at h2
        exact hu h2.symm
  · rw [if_neg h, if_neg h, if_neg]
    · ring
    · exact fun h1 => h (ext_injective hι (permute_crossing hv h1)).symm

lemma prefix_diagonal {n : ℕ} (d : ℕ → (W → Bool) → ℝ) :
    prefixMatrix (fun i => Matrix.diagonal (d i)) n =
      Matrix.diagonal fun s => ∏ i ∈ Finset.range n, d i s := by
  induction n with
  | zero => simp only [prefixMatrix, Finset.range_zero, Finset.prod_empty, Matrix.diagonal_one]
  | succ n ih =>
    rw [prefixMatrix, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    rw [Finset.prod_range_succ, mul_comm]

/-- The product of the layers over `k + 1` rounds, when the layers from `q` on act in the last round
only. -/
lemma rounds (K A M : ℕ → Matrix (W → Bool) (W → Bool) ℝ) (q m k : ℕ)
    (hA : ∀ t < (k + 1) * (q + m), t % (q + m) < q → K t = A (t % (q + m)))
    (hM : ∀ t < (k + 1) * (q + m), q ≤ t % (q + m) → t / (q + m) = k →
      K t = M (t % (q + m) - q))
    (h1 : ∀ t < (k + 1) * (q + m), q ≤ t % (q + m) → t / (q + m) ≠ k → K t = 1) :
    prefixMatrix K ((k + 1) * (q + m)) = prefixMatrix M m * prefixMatrix A q ^ (k + 1) := by
  refine Eq.trans (Serial.prefix_congr _ _ _ fun t ht => ?_) (Serial.completed_sweeps A M q m k)
  dsimp only
  by_cases h : t < k * (q + m)
  · have h2 : t / (q + m) ≠ k := (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h)).ne
    rw [if_pos h]
    by_cases h3 : t % (q + m) < q
    · rw [if_pos h3, hA t ht h3]
    · rw [if_neg h3, h1 t ht (not_lt.mp h3) h2]
  · have h2 : t / (q + m) = k := Nat.div_eq_of_lt_le (not_lt.mp h) ht
    have h3 : t - k * (q + m) = t % (q + m) := by
      have h4 := Nat.div_add_mod t (q + m)
      rw [h2, mul_comm] at h4
      omega
    rw [if_neg h, h3]
    by_cases h4 : t % (q + m) < q
    · rw [if_pos h4, hA t ht h4]
    · rw [if_neg h4, hM t ht (not_lt.mp h4) h2]

end Layers

/-! ### One mesh -/

/-- One round: `q` bonds, `c` layers of the seam and one switch for every slot. -/
structure Layout (q c n : ℕ) (a b : ℕ → X × (Fin ℓ ⊕ Fin ℓ)) (a₁ b₁ a₂ b₂ : ℕ → X × Fin ℓ)
    (σ : ℕ → ℝ) (slot : Fin n ≃ X × Fin ℓ) : Prop where
  bond : ∀ i < q, a i = slotIn (a₁ i) ∧ b i = slotIn (b₁ i)
  seam : ∀ i < c, a (q + i) = slotIn (a₂ i) ∧ b (q + i) = slotIn (b₂ i)
  switch : ∀ i : Fin n, a (q + c + i) = slotIn (slot i) ∧
    b (q + c + i) = ((slot i).1, Sum.inr (slot i).2)
  product : prefixMatrix (fun i => Surface.colorCoin (a₂ i) (b₂ i) (σ i)) c =
    Surface.colorSymmetrizer X ℓ

/-- The rate of the layer `t` of a mesh with `r` rounds. -/
def rateAt (q c n r : ℕ) (w σ : ℕ → ℝ) (δ θ : ℝ) (t : ℕ) : ℝ :=
  if t % (q + c + n) < q then δ * w (t % (q + c + n)) / 2
  else if t / (q + c + n) = r - 1 then
    if t % (q + c + n) < q + c then σ (t % (q + c + n) - q) else θ
  else 0

variable {q c n : ℕ} {a b : ℕ → X × (Fin ℓ ⊕ Fin ℓ)} {a₁ b₁ a₂ b₂ : ℕ → X × Fin ℓ} {σ : ℕ → ℝ}
  {slot : Fin n ≃ X × Fin ℓ}

lemma switch_product (slot : Fin n ≃ X × Fin ℓ) (z : ℝ) (d : ℕ → (X × Fin ℓ → Bool) → ℝ)
    (hd : ∀ (i : Fin n) s, d i s = if s (slot i) then 1 else z) :
    prefixMatrix (fun i => Matrix.diagonal (d i)) n = slotField ℓ z := by
  rw [prefix_diagonal, slotField]
  congr 1
  funext s
  rw [← Fin.prod_univ_eq_prod_range (fun i => d i s) n]
  simp only [hd]
  rw [Equiv.prod_comp slot fun w => if s w then (1 : ℝ) else z, Finset.prod_ite, Finset.prod_const_one,
    one_mul, Finset.prod_const]
  congr! 3
  simp only [Bool.not_eq_true]

/-- **The product of the layers.** -/
theorem mesh_product (h : Layout q c n a b a₁ b₁ a₂ b₂ σ slot) (w : ℕ → ℝ) (δ θ : ℝ) {N k : ℕ}
    (hN : N + 1 = (k + 1) * (q + c + n)) :
    meshMatrix slotIn (fun t : Fin (N + 1) => a (t.val % (q + c + n)))
        (fun t => b (t.val % (q + c + n))) (fun t => rateAt q c n (k + 1) w σ δ θ t.val) =
      slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ *
        prefixMatrix (fun j => Surface.colorCoin (a₁ j) (b₁ j) (δ * w j / 2)) q ^ (k + 1) := by
  let d : ℕ → (X × Fin ℓ → Bool) → ℝ := fun i s =>
    if hi : i < n then (if s (slot ⟨i, hi⟩) then 1 else 1 - θ) else 1
  let M : ℕ → Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ := fun i =>
    if i < c then Surface.colorCoin (a₂ i) (b₂ i) (σ i) else Matrix.diagonal (d (i - c))
  have hι := slotIn_injective (X := X) (ℓ := ℓ)
  have hM : prefixMatrix M (c + n) = slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ := by
    rw [Serial.prefix_add, ← h.product]
    congr 1
    · refine Eq.trans (Serial.prefix_congr _ (fun i => Matrix.diagonal (d i)) n fun i _ => ?_)
        (switch_product slot (1 - θ) d fun i s => ?_)
      · simp only [M, if_neg (Nat.not_lt.mpr (Nat.le_add_right c i)), Nat.add_sub_cancel_left]
      · simp only [d, dif_pos i.isLt]
    · exact Serial.prefix_congr _ _ _ fun i hi => if_pos hi
  have h1 := rounds (fun t => compress slotIn (Surface.colorCoin (a (t % (q + c + n)))
      (b (t % (q + c + n))) (rateAt q c n (k + 1) w σ δ θ t)))
    (fun j => Surface.colorCoin (a₁ j) (b₁ j) (δ * w j / 2)) M q (c + n) k ?_ ?_ ?_
  · rw [← add_assoc, hM] at h1
    rw [← h1, ← hN, Serial.prefix_product]
    rfl
  all_goals rw [← add_assoc]; intro t ht hq
  · obtain ⟨ha, hb⟩ := h.bond _ hq
    rw [ha, hb, compress_inner hι, rateAt, if_pos hq]
  · intro hk
    have hQ : t % (q + c + n) < q + c + n := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
      simp [h0] at ht)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hq
    rw [rateAt, if_neg (Nat.not_lt.mpr hq), Nat.add_sub_cancel, if_pos hk, hi]
    rw [hi] at hQ
    by_cases hc : i < c
    · obtain ⟨ha, hb⟩ := h.seam i hc
      rw [ha, hb, compress_inner hι, if_pos (by omega), Nat.add_sub_cancel_left]
      simp only [M, if_pos hc]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (not_lt.mp hc)
      have hjn : j < n := by omega
      obtain ⟨ha, hb⟩ := h.switch ⟨j, hjn⟩
      have h3 : q + i = q + c + j := by omega
      dsimp only at ha hb
      rw [if_neg (by omega), Nat.add_sub_cancel_left, h3, ha, hb,
        compress_switch hι _ (partner_notMem _ _)]
      have hc' : ¬ c + j < c := by omega
      simp only [M, hj, if_neg hc', Nat.add_sub_cancel_left, d, dif_pos hjn]
  · intro hk
    rw [rateAt, if_neg (Nat.not_lt.mpr hq), Nat.add_sub_cancel, if_neg hk, coin_zero, compress_one hι]

/-! ### Many rounds -/

open private weighted_color_clock_limit trace_limit from HeisenbergDyson.MeshPressure

/-- The product of the compressed layers of the mesh with `r` rounds. -/
def roundMatrix (q c n : ℕ) (a b : ℕ → X × (Fin ℓ ⊕ Fin ℓ)) (w σ : ℕ → ℝ) (δ θ : ℝ) (r : ℕ) :
    Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ :=
  meshMatrix slotIn (fun t : Fin (r * (q + c + n) - 1 + 1) => a (t.val % (q + c + n)))
    (fun t => b (t.val % (q + c + n))) (fun t => rateAt q c n r w σ δ θ t.val)

/-- **The limit of many rounds.** The bonds have the weights `Ws * w j` and the generator `E`. -/
theorem trace_tendsto (h : Layout q c n a b a₁ b₁ a₂ b₂ σ slot) (w : ℕ → ℝ) (θ : ℝ)
    (hQ : 0 < q + c + n) {E : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ} {β Ws : ℝ} (hβ : 0 ≤ β)
    (hw : ∀ j < q, 0 ≤ Ws * w j / 2)
    (hE : β • ∑ j ∈ Finset.range q, (Ws * w j / 2) •
      (SlotColor.matrix (Equiv.swap (a₁ j) (b₁ j)) - 1) = E)
    (M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ) :
    Tendsto (fun r : ℕ => (roundMatrix q c n a b w σ (Ws * β / r) θ r * M).trace) atTop
      (𝓝 (slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ * NormedSpace.exp E * M).trace) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := weighted_color_clock_limit a₁ b₁ (fun j => (Ws * w j / 2).toNNReal) q hβ
  have h2 : β • ∑ j ∈ Finset.range q, (((Ws * w j / 2).toNNReal : ℝ≥0) : ℝ) •
      (SlotColor.matrix (Equiv.swap (a₁ j) (b₁ j)) - 1) = E := by
    rw [← hE]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Real.coe_toNNReal _ (hw j (Finset.mem_range.mp hj))]
  rw [h2] at h1
  refine (trace_limit (slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ) _ M h1).congr fun k => ?_
  have hpos : 0 < (k + 1) * (q + c + n) := Nat.mul_pos (Nat.succ_pos k) hQ
  rw [roundMatrix, mesh_product h w _ θ (Nat.sub_add_cancel hpos)]
  refine congrArg (fun A => (slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ * A ^ (k + 1) *
    M).trace) (Serial.prefix_congr _ _ _ fun j hj => ?_)
  rw [Real.coe_toNNReal _ (hw j hj)]
  refine congrArg (Surface.colorCoin (a₁ j) (b₁ j)) ?_
  push_cast
  ring

/-- The normalized traces converge, because the trace of every mesh is at least one. -/
theorem ratio_tendsto (h : Layout q c n a b a₁ b₁ a₂ b₂ σ slot) (w : ℕ → ℝ) (θ : ℝ)
    (hQ : 0 < q + c + n) {E : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ} {β Ws : ℝ} (hβ : 0 ≤ β)
    (hw : ∀ j < q, 0 ≤ Ws * w j / 2)
    (hE : β • ∑ j ∈ Finset.range q, (Ws * w j / 2) •
      (SlotColor.matrix (Equiv.swap (a₁ j) (b₁ j)) - 1) = E)
    (hrate : ∀ᶠ r : ℕ in atTop, ∀ t : Fin (r * (q + c + n) - 1 + 1),
      0 ≤ rateAt q c n r w σ (Ws * β / r) θ t.val ∧ rateAt q c n r w σ (Ws * β / r) θ t.val ≤ 1)
    (M : Matrix (X × Fin ℓ → Bool) (X × Fin ℓ → Bool) ℝ) :
    Tendsto (fun r : ℕ => (roundMatrix q c n a b w σ (Ws * β / r) θ r * M).trace /
        (roundMatrix q c n a b w σ (Ws * β / r) θ r).trace) atTop
      (𝓝 ((slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ * NormedSpace.exp E * M).trace /
        (slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ * NormedSpace.exp E).trace)) := by
  have h1 := trace_tendsto h w θ hQ hβ hw hE M
  have h2 := trace_tendsto h w θ hQ hβ hw hE 1
  simp only [Matrix.mul_one] at h2
  have h3 : (1 : ℝ) ≤ (slotField ℓ (1 - θ) * Surface.colorSymmetrizer X ℓ * NormedSpace.exp E).trace := by
    refine ge_of_tendsto h2 (hrate.mono fun r hr => ?_)
    rw [roundMatrix, trace_mesh slotIn_injective]
    exact Exposure.layerPartition_one_le _ _ _ _ _ hr
  exact h1.div h2 (lt_of_lt_of_le one_pos h3).ne'

end HeisenbergDyson.TorusProduct
