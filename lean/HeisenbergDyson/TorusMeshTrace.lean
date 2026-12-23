-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TwoPointSwitches
public import HeisenbergDyson.MeshPressureTrace
public import HeisenbergDyson.MeshPressureLayers

@[expose] public section

/-!
# Traces with an insertion at the time zero

The colorings that are `true` at the partners and change by a map `g` when they pass the time `0` are
counted by the diagonal of the product of the compressed layers times the matrix of `g`. With `g = 1`
this is the sum over the colorings of a picture, with a change at two slots it is `flipSum`.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open OAI.Heisenberg OAI.Heisenberg.MeshPair

attribute [-instance] instDecidableEqFin instDecidableEqProd
@[reducible] local instance torusTraceDecEq (α : Type*) : DecidableEq α := Classical.decEq α

namespace HeisenbergDyson.TorusTrace
open HeisenbergDyson.Compress

variable {V W : Type} [Fintype V] [Fintype W] {N : ℕ}

/-! ### Colorings that change at the time zero -/

/-- The coloring `σ` changes by `g` at the time `0`, and is constant along the strands elsewhere. -/
def Turns (ι : W → V) (g : (W → Bool) → (W → Bool)) (τ : Fin (N + 1) → Equiv.Perm V)
    (σ : Fin (N + 1) × V → Bool) : Prop :=
  ∀ x, σ (LayeredExchange.wiring (finRotate (N + 1)) τ x) =
    if x.1 = 0 then ext ι (g fun w => σ (0, ι w)) x.2 else σ x

omit [Fintype V] [Fintype W] in
/-- After the time `0` the coloring follows the walk. -/
lemma walk_of_turns {ι : W → V} {g : (W → Bool) → (W → Bool)} (τ : Fin (N + 1) → Equiv.Perm V)
    {σ : Fin (N + 1) × V → Bool} (hσ : Turns ι g τ σ) (j : ℕ) (hj : j ≤ N) :
    walk (fun j => τ (j : Fin (N + 1))) (ext ι (g fun w => σ (0, ι w))) (j + 1) =
      fun v => σ (((j + 1 : ℕ) : Fin (N + 1)), v) := by
  induction j with
  | zero =>
    funext v
    have h := hσ (0, (τ 0).symm v)
    rw [LayeredExchange.wiring_apply, Equiv.apply_symm_apply, finRotate_apply, if_pos rfl] at h
    rw [walk, walk, SlotColor.permute_apply, Nat.cast_zero, zero_add, Nat.cast_one, ← h, zero_add]
  | succ j ih =>
    rw [walk, ih (by omega)]
    funext v
    have h := hσ (((j + 1 : ℕ) : Fin (N + 1)), (τ ((j + 1 : ℕ) : Fin (N + 1))).symm v)
    have h0 : ((j + 1 : ℕ) : Fin (N + 1)) ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
      omega
    rw [LayeredExchange.wiring_apply, Equiv.apply_symm_apply, finRotate_apply, if_neg h0] at h
    rw [SlotColor.permute_apply, ← h, Nat.cast_succ (j + 1)]

/-- The coloring that starts with `s` at the time `0`, continues with `g s` and follows the walk. -/
def follow (ι : W → V) (g : (W → Bool) → (W → Bool)) (τ : Fin (N + 1) → Equiv.Perm V)
    (s : W → Bool) (x : Fin (N + 1) × V) : Bool :=
  if x.1 = 0 then ext ι s x.2 else
    walk (fun j => τ (j : Fin (N + 1))) (ext ι (g s)) x.1.val x.2

omit [Fintype V] [Fintype W] in
lemma follow_zero {ι : W → V} (hι : Function.Injective ι) (g : (W → Bool) → (W → Bool))
    (τ : Fin (N + 1) → Equiv.Perm V) (s : W → Bool) :
    (fun w => follow ι g τ s (0, ι w)) = s := by
  funext w
  rw [follow, if_pos rfl]
  exact ext_apply hι s w

omit [Fintype V] [Fintype W] in
lemma follow_turns {ι : W → V} (hι : Function.Injective ι) (g : (W → Bool) → (W → Bool))
    (τ : Fin (N + 1) → Equiv.Perm V) (s : W → Bool)
    (hs : walk (fun j => τ (j : Fin (N + 1))) (ext ι (g s)) (N + 1) = ext ι s) :
    Turns ι g τ (follow ι g τ s) := by
  rintro ⟨t, v⟩
  rw [follow_zero hι, LayeredExchange.wiring_apply, finRotate_apply]
  have h1 : follow ι g τ s (t + 1, τ t v) =
      walk (fun j => τ (j : Fin (N + 1))) (ext ι (g s)) (t.val + 1) (τ t v) := by
    rw [follow]
    by_cases h : t = Fin.last N
    · rw [h, Fin.last_add_one, if_pos rfl, Fin.val_last, hs]
    · have h2 : (t + 1).val = t.val + 1 := by rw [Fin.val_add_one, if_neg h]
      rw [if_neg, h2]
      intro h3
      have := congrArg Fin.val h3
      rw [h2, Fin.val_zero] at this
      omega
  rw [h1, walk, SlotColor.permute_apply, Fin.cast_val_eq_self, Equiv.symm_apply_apply]
  dsimp only
  by_cases h : t = 0
  · rw [if_pos h, h, Fin.val_zero, walk]
  · rw [if_neg h, follow, if_neg h]

/-- **One picture with an insertion.** The colorings that change by `g` at the time `0` are counted
by the entries `(s, g s)` of the product of the compressed layers. -/
theorem sum_turns {ι : W → V} (hι : Function.Injective ι) (τ : Fin (N + 1) → Equiv.Perm V)
    (g : (W → Bool) → (W → Bool)) (F : (W → Bool) → ℝ) :
    ∑ σ : Fin (N + 1) × V → Bool,
        (if Turns ι g τ σ ∧ ∀ x : Fin (N + 1) × V, x.2 ∉ Set.range ι → σ x = true then
          F (fun w => σ (0, ι w)) else 0) =
      ∑ s : W → Bool, prefixMatrix (fun j => compress ι (SlotColor.matrix (τ (j : Fin (N + 1)))))
        (N + 1) s (g s) * F s := by
  simp only [prefix_compress hι (fun j => τ (j : Fin (N + 1))), ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hrange (σ : Fin (N + 1) × V → Bool) (hpin : ∀ x : Fin (N + 1) × V, x.2 ∉ Set.range ι → σ x = true)
      (t : Fin (N + 1)) : (fun v => σ (t, v)) ∈ Set.range (ext ι) :=
    (mem_range_ext hι _).mpr fun v hv => hpin (t, v) hv
  refine Finset.sum_bij' (fun σ _ => fun w => σ (0, ι w)) (fun s _ => follow ι g τ s) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j hj => ?_⟩
    · rw [walk_of_turns τ h1 N le_rfl, show ((N + 1 : ℕ) : Fin (N + 1)) = 0 from Fin.natCast_self _,
        ext_restrict (σ := fun v => σ (0, v)) hι fun v hv => h2 (0, v) hv]
    · rcases j with _ | j
      · exact ⟨_, rfl⟩
      · rw [walk_of_turns τ h1 j (by omega)]
        exact hrange σ h2 _
  · intro s hs
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, follow_turns hι g τ s h1, fun x hx => ?_⟩
    rw [follow]
    split_ifs
    · exact ext_outside s hx
    · exact (mem_range_ext hι _).mp (h2 x.1.val x.1.isLt) x.2 hx
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    funext ⟨t, v⟩
    rw [follow]
    by_cases h : t = 0
    · rw [if_pos h, ext_restrict (σ := fun v => σ (0, v)) hι fun v hv => h2 (0, v) hv, h]
    · rw [if_neg h]
      dsimp only
      have ht : t.val = (t.val - 1) + 1 := by
        have : t.val ≠ 0 := fun h' => h (Fin.ext h')
        omega
      rw [ht, walk_of_turns τ h1 (t.val - 1) (by omega), ← ht, Fin.cast_val_eq_self]
  · intro s _
    exact follow_zero hι g τ s
  · exact fun _ _ => rfl

/-! ### The mean over the coins -/

/-- The product of the compressed layers of the mesh. -/
def meshMatrix (ι : W → V) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) :
    Matrix (W → Bool) (W → Bool) ℝ :=
  Serial.product (N + 1) fun j => compress ι (Surface.colorCoin (a j) (b j) (p j))

/-- The layers of a picture. -/
def layers (a b : Fin (N + 1) → V) (c : Fin (N + 1) → Bool) (t : Fin (N + 1)) : Equiv.Perm V :=
  if c t then Equiv.swap (a t) (b t) else 1

omit [Fintype V] in
lemma picture_eq (a b : Fin (N + 1) → V) (c : Fin (N + 1) → Bool) :
    Field.picture a b c = LayeredExchange.wiring (finRotate (N + 1)) (layers a b c) := by
  unfold Field.picture Exposure.layerHistory layers
  congr!

lemma mean_entry (ι : W → V) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ) (s s' : W → Bool) :
    ∑ c, Bernoulli.weight p c * prefixMatrix (fun j => compress ι
        (SlotColor.matrix (layers a b c (j : Fin (N + 1))))) (N + 1) s s' =
      meshMatrix ι a b p s s' := by
  have hcoin (j : Fin (N + 1)) : compress ι (Surface.colorCoin (a j) (b j) (p j)) =
      ∑ c : Bool, (if c then p j else 1 - p j) •
        compress ι (SlotColor.matrix (if c then Equiv.swap (a j) (b j) else 1)) := by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, SlotColor.matrix_one, Surface.colorCoin]
    rw [add_comm]
    rfl
  simp only [meshMatrix, hcoin]
  rw [← Serial.mean_product (B := Bool) (N + 1) (fun j c => if c then p j else 1 - p j)
    (fun j c => compress ι (SlotColor.matrix (if c then Equiv.swap (a j) (b j) else 1))),
    Matrix.sum_apply]
  refine Finset.sum_congr (by congr!) fun c _ => ?_
  rw [Serial.prefix_product, Matrix.smul_apply, smul_eq_mul]
  simp only [Fin.cast_val_eq_self, layers]
  unfold Bernoulli.weight
  congr!

/-- **The mesh with an insertion.** -/
theorem mean_turns {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) (g : (W → Bool) → (W → Bool)) (F : (W → Bool) → ℝ) :
    ∑ c, Bernoulli.weight p c * ∑ σ : Fin (N + 1) × V → Bool,
        (if Turns ι g (layers a b c) σ ∧ ∀ x : Fin (N + 1) × V, x.2 ∉ Set.range ι → σ x = true then
          F (fun w => σ (0, ι w)) else 0) =
      ∑ s : W → Bool, meshMatrix ι a b p s (g s) * F s := by
  simp only [sum_turns hι, Finset.mul_sum, ← mean_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-! ### Constant colorings and two changes -/

omit [Fintype V] [Fintype W] in
lemma turns_id {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (c : Fin (N + 1) → Bool) {σ : Fin (N + 1) × V → Bool}
    (hpin : ∀ x : Fin (N + 1) × V, x.2 ∉ Set.range ι → σ x = true) :
    Turns ι id (layers a b c) σ ↔ ∀ x, σ (Field.picture a b c x) = σ x := by
  rw [picture_eq]
  refine forall_congr' fun x => ?_
  obtain ⟨t, v⟩ := x
  by_cases h : t = 0
  · subst h
    rw [if_pos rfl, id, ext_restrict (σ := fun v => σ (0, v)) hι fun v hv => hpin (0, v) hv]
  · rw [if_neg h]

/-- The coloring `s` with the color of the slot `w` changed. -/
def flipAt (w : W) (s : W → Bool) : W → Bool := Function.update s w (!s w)

omit [Fintype V] [Fintype W] in
lemma turns_flip {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (c : Fin (N + 1) → Bool) {w w' : W} (hw : w ≠ w') {σ : Fin (N + 1) × V → Bool}
    (hpin : ∀ x : Fin (N + 1) × V, x.2 ∉ Set.range ι → σ x = true) :
    Turns ι (fun s => flipAt w (flipAt w' s)) (layers a b c) σ ↔
      ∀ x, σ (Field.picture a b c x) =
        if x = (0, ι w) ∨ x = (0, ι w') then !σ x else σ x := by
  rw [picture_eq]
  refine forall_congr' fun x => ?_
  obtain ⟨t, v⟩ := x
  by_cases h : t = 0
  · subst h
    rw [if_pos rfl]
    refine Eq.congr rfl ?_
    by_cases hv : v ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := hv
      rw [ext_apply hι]
      by_cases h1 : y = w
      · subst h1
        simp [flipAt, hw]
      · by_cases h2 : y = w'
        · subst h2
          simp [flipAt, h1]
        · simp [flipAt, h1, h2, hι.eq_iff]
    · rw [ext_outside _ hv, if_neg, hpin _ hv]
      rintro (h | h) <;> exact hv ⟨_, (congrArg Prod.snd h).symm⟩
  · rw [if_neg h, if_neg]
    rintro (h' | h') <;> exact h (congrArg Prod.fst h')

/-- **Functions of the coloring at the time zero.** -/
theorem mean_closed {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) (F : (W → Bool) → ℝ) :
    ∑ c, Bernoulli.weight p c * ∑ σ : Fin (N + 1) × V → Bool,
        (if (∀ x, σ (Field.picture a b c x) = σ x) ∧ ∀ x ∈ Field.outer (N := N) (Set.range ι),
          σ x = true then F (fun w => σ (0, ι w)) else 0) =
      (meshMatrix ι a b p * Matrix.diagonal F).trace := by
  have h := mean_turns hι a b p id F
  simp only [id] at h
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  refine if_congr ?_ rfl rfl
  rw [and_comm, and_comm (a := Turns _ _ _ _)]
  exact and_congr_right fun h => (turns_id hι a b c h).symm

/-- The matrix that changes the color of the slot `w`. -/
def flipMatrix (w : W) : Matrix (W → Bool) (W → Bool) ℝ := fun s s' => if s = flipAt w s' then 1 else 0

/-- The matrix of a map of the colorings. -/
def mapMatrix (g : (W → Bool) → (W → Bool)) : Matrix (W → Bool) (W → Bool) ℝ :=
  fun s s' => if s = g s' then 1 else 0

lemma trace_mapMatrix (M : Matrix (W → Bool) (W → Bool) ℝ) (g : (W → Bool) → (W → Bool)) :
    (M * mapMatrix g).trace = ∑ s, M s (g s) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (g s)]
  · rw [mapMatrix, if_pos rfl, mul_one]
  · intro y _ hy
    rw [mapMatrix, if_neg hy, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma flipMatrix_mul (w w' : W) : flipMatrix w * flipMatrix w' =
    mapMatrix fun s => flipAt w (flipAt w' s) := by
  funext s s'
  rw [mapMatrix]
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipAt w' s')]
  · simp only [flipMatrix, if_true, mul_one]
  · intro y _ hy
    simp only [flipMatrix, if_neg hy, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype W] in
lemma flipAt_flipAt (w : W) (s : W → Bool) : flipAt w (flipAt w s) = s := by
  simp [flipAt]

lemma flipMatrix_sq (w : W) : flipMatrix w * flipMatrix w = 1 := by
  rw [flipMatrix_mul]
  funext s s'
  rw [mapMatrix, flipAt_flipAt, Matrix.one_apply]

/-- **Two changes at the time zero.** -/
theorem mean_flip {ι : W → V} (hι : Function.Injective ι) (a b : Fin (N + 1) → V)
    (p : Fin (N + 1) → ℝ) {w w' : W} (hw : w ≠ w') :
    ∑ c, Bernoulli.weight p c *
        Field.flipSum (Field.picture a b c) 0 (Field.outer (Set.range ι)) (ι w) (ι w') =
      (meshMatrix ι a b p * (flipMatrix w * flipMatrix w')).trace := by
  have h := mean_turns hι a b p (fun s => flipAt w (flipAt w' s)) fun _ => 1
  simp only [mul_one] at h
  rw [flipMatrix_mul, trace_mapMatrix, ← h]
  refine Finset.sum_congr (by congr!) fun c _ => congrArg _ ?_
  unfold Field.flipSum
  refine Finset.sum_congr (by congr!) fun σ _ => ?_
  have h3 : ((∀ x, σ (Field.picture a b c x) =
      if x = (0, ι w) ∨ x = (0, ι w') then !σ x else σ x) ∧
        ∀ x ∈ Field.outer (N := N) (Set.range ι), σ x = true) ↔
      Turns ι (fun s => flipAt w (flipAt w' s)) (layers a b c) σ ∧
        ∀ x : Fin (N + 1) × V, x.2 ∉ Set.range ι → σ x = true := by
    rw [and_comm, and_comm (a := Turns _ _ _ _)]
    exact and_congr_right fun h => (turns_flip hι a b c hw h).symm
  exact if_congr (by rw [← h3]; congr!) rfl rfl

end HeisenbergDyson.TorusTrace
