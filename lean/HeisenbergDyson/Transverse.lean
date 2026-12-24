-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.PictureMean
public import HeisenbergDyson.FieldZeros

@[expose] public section

/-!
# The transverse estimate at a vanishing field
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure
open HeisenbergDyson.Holes (box)

namespace HeisenbergDyson.Torus

variable {k : ℕ}

namespace TorusRound


private lemma mass_nonneg_aux {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hunit : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) :
    0 ≤ P.mass r δ θ base :=
  mass_nonneg_torusThin P r hunit base

end TorusRound

/-! ### Helper lemmas for coupling weight, layer mass, and resolvent positivity -/

private lemma wSite_pos (C : FiniteRangeCoupling (k + 1)) : 0 < C.wSite := by
  have hne : C.support.Nonempty := by
    by_contra h
    have hemp : (C.support : Set (Fin (k + 1) → ℤ)) = ∅ := by
      ext v
      simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
      exact fun hv => h ⟨v, hv⟩
    have htop : (⊥ : AddSubgroup (Fin (k + 1) → ℤ)) = ⊤ := by
      rw [← AddSubgroup.closure_empty, ← hemp, C.hJ_gen]
    have hmem : (fun _ : Fin (k + 1) => (1 : ℤ)) ∈ (⊥ : AddSubgroup (Fin (k + 1) → ℤ)) := by
      rw [htop]
      exact AddSubgroup.mem_top _
    rw [AddSubgroup.mem_bot] at hmem
    have h10 : (1 : ℤ) = 0 := congrFun hmem 0
    omega
  obtain ⟨v, hv⟩ := hne
  exact lt_of_lt_of_le ((C.hJ_support v).mp hv)
    (Finset.single_le_sum (fun u _ => C.hJ_nonneg u) hv)

private lemma mass_eq_layerMass {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) (δ θ : ℝ)
    (base : Fin (P.last r + 1) → Bool) :
    P.mass r δ θ base =
      layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
        (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ) base :=
  rfl

private lemma sum_fintype_eq {α : Type*} (i₁ i₂ : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = @Finset.sum α ℝ _ (@Finset.univ α i₂) f := by
  cases Subsingleton.elim i₁ i₂
  rfl

private lemma mass_sum_le_one {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L] {B : Type}
    [Fintype B] [Nonempty B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {δ θ : ℝ} (hunit : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) :
    ∑ base, P.mass r δ θ base ≤ 1 := by
  have h := layerMass_sum (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
    (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ) hunit
  simp only [mass_eq_layerMass]
  exact le_of_eq ((sum_fintype_eq _ _ _).trans h)

private lemma resolvent_det_classical {H : Type} [Fintype H] {K : Matrix H H ℝ} {q : ℝ}
    (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - (1 - q) • K).det ≠ 0 :=
  Blocks.resolvent_det hK hq hq1

private lemma resolvent_det_any {H : Type} [Fintype H] [d : DecidableEq H]
    {K : Matrix H H ℝ} {q : ℝ}
    (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - (1 - q) • K).det ≠ 0 := by
  have h := resolvent_det_classical hK hq hq1
  have hd : d = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst hd
  exact h

private lemma resolvent_entry_nonneg_classical {H : Type} [Fintype H] {K : Matrix H H ℝ} {q : ℝ}
    (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) (i j : H) :
    0 ≤ (1 - (1 - q) • K)⁻¹ i j := by
  set D : Matrix H H ℝ := 1 - (1 - q) • K
  have hdet : D.det ≠ 0 := Blocks.resolvent_det hK hq hq1
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hdet)
  let x : H → ℝ := fun a => D⁻¹ a j
  have hDx : ∀ a, x a - (1 - q) * ∑ b, K a b * x b = if a = j then 1 else 0 := by
    intro a
    have hmul := congrFun (congrFun hDD a) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [← hmul]
    have h1 : x a = ∑ b, (1 : Matrix H H ℝ) a b * x b := by
      simp [Matrix.one_apply]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [D, x, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hnonneg : 0 ≤ x a₀ - (1 - q) * ∑ b, K a₀ b * x b := by
    rw [hDx a₀]
    split_ifs <;> norm_num
  have hsum : x a₀ ≤ ∑ b, K a₀ b * x b := by
    calc x a₀ = (∑ b, K a₀ b) * x a₀ := by rw [hK.row a₀, one_mul]
      _ = ∑ b, K a₀ b * x a₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ b, K a₀ b * x b :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (ha₀ b (Finset.mem_univ b)) (hK.nonneg a₀ b)
  have h1q : (1 - q) * x a₀ ≤ (1 - q) * ∑ b, K a₀ b * x b :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq1)
  have hq_mul : 0 ≤ q * x a₀ := by linarith
  have hxa₀ : 0 ≤ x a₀ := by nlinarith
  exact le_trans hxa₀ (ha₀ i (Finset.mem_univ i))

private lemma resolvent_entry_nonneg {H : Type} [Fintype H] [d : DecidableEq H]
    {K : Matrix H H ℝ} {q : ℝ}
    (hK : Blocks.IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) (i j : H) :
    0 ≤ (1 - (1 - q) • K)⁻¹ i j := by
  have h := resolvent_entry_nonneg_classical hK hq hq1 i j
  have hd : d = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst hd
  exact h

private lemma resolvent_diag_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {δ θ : ℝ} (hr : 1 ≤ r) (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (i : P.Hole r base) :
    0 ≤ (1 - (1 - θ) • P.step r δ θ base)⁻¹ i i :=
  resolvent_entry_nonneg (P.step_stochastic base hr ⟨hθ.1.le, hθ.2⟩ hp) hθ.1 hθ.2.le i i

/-! ### Elementary algebraic and indexing helpers -/

private lemma weighted_sq_sum_le {ι : Type*} [Fintype ι] {w X : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * X i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * X i ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, w i * w j * (X i - X j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  have hcalc : ∑ i, ∑ j, w i * w j * (X i - X j) ^ 2 =
      2 * ((∑ i, w i) * (∑ i, w i * X i ^ 2) - (∑ i, w i * X i) ^ 2) := by
    have hexp : ∀ i j, w i * w j * (X i - X j) ^ 2 =
        (w i * X i ^ 2) * w j + w i * (w j * X j ^ 2) - 2 * ((w i * X i) * (w j * X j)) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private def holeEquiv {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    (base : Fin (P.last r + 1) → Bool) :
    {v : TorusSite (k + 1) L × B // (v.1, Sum.inl v.2) ∈ P.holes r base} ≃ P.Hole r base where
  toFun v := ⟨(v.1.1, Sum.inl v.1.2), v.2, ⟨v.1.2, rfl⟩⟩
  invFun i := ⟨(i.1.1, Classical.choose i.2.2), by
    have h := Classical.choose_spec i.2.2
    have heq : (i.1.1, Sum.inl (Classical.choose i.2.2)) = i.1 := Prod.ext rfl h.symm
    rw [heq]
    exact i.2.1⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    exact Prod.ext rfl (Sum.inl.inj (Classical.choose_spec
      (⟨v.1.2, rfl⟩ : (v.1.1, Sum.inl v.1.2) ∈ realSlots (k + 1) L B)).symm)
  right_inv i := by
    apply Subtype.ext
    exact Prod.ext rfl (Classical.choose_spec i.2.2).symm

private lemma sum_realSlots_eq_sum_hole {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    (base : Fin (P.last r + 1) → Bool) (g : TorusSite (k + 1) L → ℝ) :
    (∑ v : TorusSite (k + 1) L × B,
      if (v.1, Sum.inl v.2) ∈ P.holes r base then g v.1 else 0) =
      ∑ i : P.Hole r base, g i.1.1 := by
  have h1 : (∑ v : TorusSite (k + 1) L × B,
      if (v.1, Sum.inl v.2) ∈ P.holes r base then g v.1 else 0) =
      ∑ v : {v : TorusSite (k + 1) L × B // (v.1, Sum.inl v.2) ∈ P.holes r base}, g v.1.1 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [h1]
  exact Fintype.sum_equiv (holeEquiv P r base) _ _ (fun _ => rfl)

private lemma swap_dec_eq {α : Type*} (d₁ d₂ : DecidableEq α) (x y : α) :
    @Equiv.swap α d₁ x y = @Equiv.swap α d₂ x y := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma holes_eq_holeCut_any {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    (base : Fin (P.last r + 1) → Bool) (d : DecidableEq (TSlots (k + 1) L B)) :
    P.holes r base =
      holeCut (finRotate (P.last r + 1)) (fun t => @Equiv.swap _ d (P.ma r t) (P.mb r t)) base
        (Field.outer (realSlots (k + 1) L B)) 0 := by
  unfold TorusRound.holes
  refine congrArg (fun f => holeCut (finRotate (P.last r + 1)) f base
    (Field.outer (realSlots (k + 1) L B)) 0) ?_
  funext t
  exact swap_dec_eq _ d _ _

private lemma sum_holeCut_eq_sum_hole {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {d : DecidableEq (TSlots (k + 1) L B)}
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    (base : Fin (P.last r + 1) → Bool) (g : TorusSite (k + 1) L → ℝ) :
    (∑ v : TorusSite (k + 1) L × B,
      if (v.1, Sum.inl v.2) ∈ holeCut (finRotate (P.last r + 1))
        (fun t => @Equiv.swap _ d (P.ma r t) (P.mb r t)) base
        (Field.outer (realSlots (k + 1) L B)) 0 then g v.1 else 0) =
      ∑ i : P.Hole r base, g i.1.1 := by
  have hS := holes_eq_holeCut_any P r base d
  rw [← sum_realSlots_eq_sum_hole P r base g]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : (v.1, Sum.inl v.2) ∈ P.holes r base
  · rw [if_pos (hS ▸ hv), if_pos hv]
  · rw [if_neg (hS ▸ hv), if_neg hv]

/-! ### Green function on holes and the transverse pairing bound -/

private lemma block_inv_eq {V H : Type} [Fintype V] [Fintype H] [DecidableEq H]
    (f : H → V) (hf : Function.Injective f)
    (M : Matrix V V ℝ) (K : Matrix H H ℝ)
    (hdetM : (1 - M).det ≠ 0)
    (hdetK : (1 - K).det ≠ 0)
    (hM_in : ∀ i j : H, M (f j) (f i) = K i j)
    (hM_out : ∀ v v' : V, (v ∉ Set.range f ∨ v' ∉ Set.range f) → M v' v = 0) :
    (∀ i j : H, (1 - M)⁻¹ (f j) (f i) = (1 - K)⁻¹ i j) ∧
      (∀ v v' : V, v ≠ v' → (v ∉ Set.range f ∨ v' ∉ Set.range f) → (1 - M)⁻¹ v' v = 0) := by
  set G : Matrix V V ℝ := (1 - M)⁻¹
  set Bmat : Matrix H H ℝ := 1 - K
  have hMG : (1 - M) * G = 1 := Matrix.mul_nonsing_inv (1 - M) (isUnit_iff_ne_zero.mpr hdetM)
  have hGM : G * (1 - M) = 1 := Matrix.nonsing_inv_mul (1 - M) (isUnit_iff_ne_zero.mpr hdetM)
  let A' : Matrix H H ℝ := fun i j => G (f j) (f i)
  have hA'B : A' * Bmat = 1 := by
    ext i j
    have hmul := congrFun (congrFun hMG (f j)) (f i)
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ x : V, (1 - M) (f j) x * G x (f i)) =
        ∑ w : H, (1 - M) (f j) (f w) * G (f w) (f i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · exact Finset.sum_image (fun a _ b _ h => hf h)
      · intro x _ hx
        have hnot : x ∉ Set.range f := by
          rintro ⟨w, rfl⟩
          exact hx (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
        have hne : f j ≠ x := fun h => hnot ⟨j, h⟩
        have hMx : M (f j) x = 0 := hM_out x (f j) (Or.inl hnot)
        simp [Matrix.sub_apply, Matrix.one_apply, hne, hMx]
    rw [hsum] at hmul
    have hterm : ∀ w : H, A' i w * Bmat w j = (1 - M) (f j) (f w) * G (f w) (f i) := by
      intro w
      have hMw : M (f j) (f w) = K w j := hM_in w j
      have h1 : (1 : Matrix H H ℝ) w j = (1 : Matrix V V ℝ) (f j) (f w) := by
        simp only [Matrix.one_apply]
        by_cases hwj : w = j
        · subst hwj; simp
        · have hwj' : f j ≠ f w := fun h => hwj (hf h.symm)
          simp [hwj, hwj']
      simp only [A', Bmat, Matrix.sub_apply, hMw, h1]
      ring
    simp_rw [hterm]
    rw [hmul]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : f j ≠ f i := fun h => hij (hf h.symm)
      simp [hij, hij']
  have hA'eq : A' = Bmat⁻¹ := by
    have hBB : Bmat * Bmat⁻¹ = 1 := Matrix.mul_nonsing_inv Bmat (isUnit_iff_ne_zero.mpr hdetK)
    calc A' = A' * 1 := (Matrix.mul_one A').symm
      _ = A' * (Bmat * Bmat⁻¹) := by rw [hBB]
      _ = (A' * Bmat) * Bmat⁻¹ := (Matrix.mul_assoc A' Bmat Bmat⁻¹).symm
      _ = 1 * Bmat⁻¹ := by rw [hA'B]
      _ = Bmat⁻¹ := Matrix.one_mul Bmat⁻¹
  refine ⟨fun i j => congrFun (congrFun hA'eq i) j, fun v v' hne hnot => ?_⟩
  rcases hnot with hv | hv'
  · have hmul := congrFun (congrFun hGM v') v
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg hne.symm] at hmul
    have hcol : ∀ u : V, (1 - M) u v = if u = v then 1 else 0 := by
      intro u
      have hMu : M u v = 0 := hM_out v u (Or.inl hv)
      simp [Matrix.sub_apply, Matrix.one_apply, hMu]
    simp_rw [hcol] at hmul
    simpa using hmul
  · have hmul := congrFun (congrFun hMG v') v
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg hne.symm] at hmul
    have hrow : ∀ u : V, (1 - M) v' u = if v' = u then 1 else 0 := by
      intro u
      have hMu : M v' u = 0 := hM_out u v' (Or.inr hv')
      simp [Matrix.sub_apply, Matrix.one_apply, hMu]
    simp_rw [hrow] at hmul
    simpa using hmul

private lemma green_on_holes {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L] {B : Type}
    [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) {δ θ : ℝ}
    (hr : 1 ≤ r) (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (hsw : Switches (realSlots (k + 1) L B) (P.last r) (P.ma r) (P.mb r) (P.rate r δ θ) θ)
    (base : Fin (P.last r + 1) → Bool) :
    let G := Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base
    let A := (1 - (1 - θ) • P.step r δ θ base)⁻¹
    (∀ i j : P.Hole r base, G j.1 i.1 = A i j) ∧
      (∀ v v' : TSlots (k + 1) L B, v ≠ v' →
        (¬ (v ∈ P.holes r base ∧ v ∈ realSlots (k + 1) L B) ∨
         ¬ (v' ∈ P.holes r base ∧ v' ∈ realSlots (k + 1) L B)) →
        G v' v = 0) := by
  have hres := block_inv_eq (Subtype.val : P.Hole r base → TSlots (k + 1) L B) Subtype.val_injective
    (Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base)
    ((1 - θ) • P.step r δ θ base)
    (Field.det_ne_zero_of_switches (P.ma r) (P.mb r) (P.rate r δ θ) hp
      (Field.outer (realSlots (k + 1) L B)) (realSlots (k + 1) L B)
      (fun _ hz => hz) hθ.1 hθ.2.le hsw 0 base)
    (resolvent_det_any (P.step_stochastic base hr ⟨hθ.1.le, hθ.2⟩ hp) hθ.1 hθ.2.le)
    (fun i j => by
      rw [P.turn_eq base hr ⟨hθ.1.le, hθ.2⟩ hp i.1 j.1, dif_pos ⟨i.2, j.2⟩]
      simp only [Matrix.smul_apply, smul_eq_mul])
    (fun v v' hnot => by
      rw [P.turn_eq base hr ⟨hθ.1.le, hθ.2⟩ hp v v']
      refine dif_neg ?_
      rintro ⟨hv, hv'⟩
      rcases hnot with h1 | h2
      · exact h1 ⟨⟨v, hv⟩, rfl⟩
      · exact h2 ⟨⟨v', hv'⟩, rfl⟩)
  refine ⟨hres.1, fun v v' hne hnot => hres.2 v v' hne ?_⟩
  rcases hnot with hv | hv'
  · exact Or.inl fun ⟨i, hi⟩ => hv (hi ▸ i.2)
  · exact Or.inr fun ⟨i, hi⟩ => hv' (hi ▸ i.2)

private lemma pairing_bound_of_base {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {δ θ : ℝ} (hr : 1 ≤ r) (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (hsw : Switches (realSlots (k + 1) L B) (P.last r) (P.ma r) (P.mb r) (P.rate r δ θ) θ)
    (base : Fin (P.last r + 1) → Bool) (f : TorusSite (k + 1) L → ℝ) :
    θ * (∑ v : TorusSite (k + 1) L × B, ∑ v' : TorusSite (k + 1) L × B,
      if v = v' then 0 else f v.1 * f v'.1 *
        Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base
          (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) ≤
      |∑ i : P.Hole r base, f i.1.1 * P.resolved r δ θ base f i| := by
  set G := Field.green (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base
  set A := (1 - (1 - θ) • P.step r δ θ base)⁻¹
  have hgreen := green_on_holes P r hr hθ hp hsw base
  set S : Finset (TorusSite (k + 1) L × B) :=
    Finset.univ.filter fun v => (v.1, Sum.inl v.2) ∈ P.holes r base
  have hrestrict : (∑ v : TorusSite (k + 1) L × B, ∑ v' : TorusSite (k + 1) L × B,
      if v = v' then 0 else f v.1 * f v'.1 * G (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) =
      ∑ i : P.Hole r base, ∑ j : P.Hole r base,
        if i = j then 0 else f i.1.1 * f j.1.1 * A j i := by
    have houter : (∑ v : TorusSite (k + 1) L × B, ∑ v' : TorusSite (k + 1) L × B,
        if v = v' then 0 else f v.1 * f v'.1 * G (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) =
        ∑ v ∈ S, ∑ v' ∈ S,
          if v = v' then 0 else f v.1 * f v'.1 * G (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro v' _ hv'
        have hnot : (v'.1, Sum.inl v'.2) ∉ P.holes r base := by
          simpa [S, Finset.mem_filter] using hv'
        by_cases hvv' : v = v'
        · simp [hvv']
        · have hne : ((v'.1, Sum.inl v'.2) : TSlots (k + 1) L B) ≠ (v.1, Sum.inl v.2) := by
            intro h
            apply hvv'
            exact Prod.ext (congrArg Prod.fst h).symm (Sum.inl.inj (congrArg Prod.snd h)).symm
          have hG0 : G (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2) = 0 :=
            hgreen.2 (v'.1, Sum.inl v'.2) (v.1, Sum.inl v.2) hne (Or.inl fun h => hnot h.1)
          simp [hvv', hG0]
      · intro v _ hv
        have hnot : (v.1, Sum.inl v.2) ∉ P.holes r base := by
          simpa [S, Finset.mem_filter] using hv
        refine Finset.sum_eq_zero fun v' _ => ?_
        by_cases hvv' : v = v'
        · simp [hvv']
        · have hne : ((v'.1, Sum.inl v'.2) : TSlots (k + 1) L B) ≠ (v.1, Sum.inl v.2) := by
            intro h
            apply hvv'
            exact Prod.ext (congrArg Prod.fst h).symm (Sum.inl.inj (congrArg Prod.snd h)).symm
          have hG0 : G (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2) = 0 :=
            hgreen.2 (v'.1, Sum.inl v'.2) (v.1, Sum.inl v.2) hne (Or.inr fun h => hnot h.1)
          simp [hvv', hG0]
    rw [houter]
    let e := holeEquiv P r base
    refine Finset.sum_bij (fun v hv => e ⟨v, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h => congrArg Subtype.val (e.injective h))
      (fun i _ => ⟨(e.symm i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm i).2⟩, by
        simp⟩)
      (fun v hv => ?_)
    refine Finset.sum_bij (fun v' hv' => e ⟨v', (Finset.mem_filter.mp hv').2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h => congrArg Subtype.val (e.injective h))
      (fun j _ => ⟨(e.symm j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm j).2⟩, by
        simp⟩)
      (fun v' hv' => ?_)
    have hiff : v = v' ↔ e ⟨v, (Finset.mem_filter.mp hv).2⟩ = e ⟨v', (Finset.mem_filter.mp hv').2⟩ := by
      constructor
      · intro h; subst h; rfl
      · intro h; exact congrArg Subtype.val (e.injective h)
    have hGeq : G (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2) =
        A (e ⟨v', (Finset.mem_filter.mp hv').2⟩) (e ⟨v, (Finset.mem_filter.mp hv).2⟩) :=
      hgreen.1 (e ⟨v', (Finset.mem_filter.mp hv').2⟩) (e ⟨v, (Finset.mem_filter.mp hv).2⟩)
    by_cases hvv' : v = v'
    · rw [if_pos hvv', if_pos (hiff.mp hvv')]
    · rw [if_neg hvv', if_neg (mt hiff.mpr hvv'), hGeq]
      rfl
  rw [hrestrict, Finset.sum_comm]
  have hdiag_split : (∑ j : P.Hole r base, ∑ i : P.Hole r base,
      if i = j then 0 else f i.1.1 * f j.1.1 * A j i) +
      ∑ j : P.Hole r base, f j.1.1 ^ 2 * A j j =
      ∑ j : P.Hole r base, ∑ i : P.Hole r base, f j.1.1 * (A j i * f i.1.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsingle : f j.1.1 ^ 2 * A j j =
        ∑ i : P.Hole r base, if i = j then f j.1.1 ^ 2 * A j j else 0 := by simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  have hdiag_nonneg : 0 ≤ ∑ j : P.Hole r base, f j.1.1 ^ 2 * A j j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (resolvent_diag_nonneg P r hr hθ hp base j)
  have hle_full : (∑ j : P.Hole r base, ∑ i : P.Hole r base,
      if i = j then 0 else f i.1.1 * f j.1.1 * A j i) ≤
      ∑ j : P.Hole r base, ∑ i : P.Hole r base, f j.1.1 * (A j i * f i.1.1) := by
    linarith
  have hresolved_eq : θ * (∑ j : P.Hole r base, ∑ i : P.Hole r base, f j.1.1 * (A j i * f i.1.1)) =
      ∑ j : P.Hole r base, f j.1.1 * P.resolved r δ θ base f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TorusRound.resolved, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc θ * (∑ j : P.Hole r base, ∑ i : P.Hole r base,
        if i = j then 0 else f i.1.1 * f j.1.1 * A j i)
      ≤ θ * (∑ j : P.Hole r base, ∑ i : P.Hole r base, f j.1.1 * (A j i * f i.1.1)) :=
        mul_le_mul_of_nonneg_left hle_full hθ.1.le
    _ = ∑ j : P.Hole r base, f j.1.1 * P.resolved r δ θ base f j := hresolved_eq
    _ ≤ |∑ j : P.Hole r base, f j.1.1 * P.resolved r δ θ base f j| := le_abs_self _

private lemma offdiag_term_bound_aux {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {δ θ : ℝ} (hr : 1 ≤ r) (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (hsw : Switches (realSlots (k + 1) L B) (P.last r) (P.ma r) (P.mb r) (P.rate r δ θ) θ)
    (f : TorusSite (k + 1) L → ℝ) :
    θ * ((∑ v : TorusSite (k + 1) L × B,
      ∑ v' : TorusSite (k + 1) L × B,
      if v = v' then 0 else f v.1 * f v'.1 *
        ∑ base, layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
          (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ) base *
          Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
            (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) / 2) ≤
      (1 / 2) * ∑ base, P.mass r δ θ base *
        |∑ i : P.Hole r base, f i.1.1 * P.resolved r δ θ base f i| := by
  have hmass_nonneg : ∀ base, 0 ≤ P.mass r δ θ base :=
    fun base => P.mass_nonneg_aux r hp base
  have hswap : (∑ v : TorusSite (k + 1) L × B,
      ∑ v' : TorusSite (k + 1) L × B,
      if v = v' then 0 else f v.1 * f v'.1 *
        ∑ base, layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
          (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ) base *
          Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
            (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) =
      ∑ base, P.mass r δ θ base *
        ∑ v : TorusSite (k + 1) L × B,
        ∑ v' : TorusSite (k + 1) L × B,
        if v = v' then 0 else f v.1 * f v'.1 *
          Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
            (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2) := by
    have h1 : ∀ v v' : TorusSite (k + 1) L × B,
        (if v = v' then 0 else f v.1 * f v'.1 *
          ∑ base, layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
            (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ) base *
            Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
              (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) =
        ∑ base, if v = v' then 0 else f v.1 * f v'.1 *
          (P.mass r δ θ base *
            Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
              (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) := by
      intro v v'
      by_cases hvv' : v = v'
      · simp [hvv']
      · simp only [if_neg hvv', mass_eq_layerMass, Finset.mul_sum]
    simp_rw [h1]
    conv_lhs =>
      arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun base _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    split_ifs <;> ring
  rw [hswap]
  have hmul : θ * ((∑ base, P.mass r δ θ base *
      ∑ v : TorusSite (k + 1) L × B,
      ∑ v' : TorusSite (k + 1) L × B,
      if v = v' then 0 else f v.1 * f v'.1 *
        Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
          (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) / 2) =
      (1 / 2) * ∑ base, P.mass r δ θ base *
        (θ * ∑ v : TorusSite (k + 1) L × B,
        ∑ v' : TorusSite (k + 1) L × B,
        if v = v' then 0 else f v.1 * f v'.1 *
          Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
            (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) := by
    have h1 : θ * ((∑ base, P.mass r δ θ base *
        ∑ v : TorusSite (k + 1) L × B,
        ∑ v' : TorusSite (k + 1) L × B,
        if v = v' then 0 else f v.1 * f v'.1 *
          Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
            (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) / 2) =
        (1 / 2) * (θ * ∑ base, P.mass r δ θ base *
          ∑ v : TorusSite (k + 1) L × B,
          ∑ v' : TorusSite (k + 1) L × B,
          if v = v' then 0 else f v.1 * f v'.1 *
            Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
              (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2)) := by
      ring
    rw [h1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun base _ => by ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun base _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (pairing_bound_of_base P r hr hθ hp hsw base f) (hmass_nonneg base)

private lemma offdiag_term_bound {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {dec : ∀ v v' : TorusSite (k + 1) L × B, Decidable (v = v')}
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {δ θ : ℝ} (hr : 1 ≤ r) (hθ : 0 < θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (hsw : Switches (realSlots (k + 1) L B) (P.last r) (P.ma r) (P.mb r) (P.rate r δ θ) θ)
    (f : TorusSite (k + 1) L → ℝ) :
    θ * ((∑ v : TorusSite (k + 1) L × B,
      ∑ v' : TorusSite (k + 1) L × B,
      @ite _ (v = v') (dec v v') 0 (f v.1 * f v'.1 *
        ∑ base, layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
          (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ) base *
          Field.green (P.ma r) (P.mb r) (P.rate r δ θ)
            (realSlots (k + 1) L B) 0 base (v.1, Sum.inl v.2) (v'.1, Sum.inl v'.2))) / 2) ≤
      (1 / 2) * ∑ base, P.mass r δ θ base *
        |∑ i : P.Hole r base, f i.1.1 * P.resolved r δ θ base f i| := by
  refine le_trans (le_of_eq ?_) (offdiag_term_bound_aux P r hr hθ hp hsw f)
  refine congrArg (fun x => θ * (x / 2)) ?_
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
  by_cases h : v = v'
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-! ### Cell fluctuation bound via longitudinal variance and Cauchy-Schwarz -/

private lemma cell_abs_bound (hk : 2 ≤ k) {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (r : ℕ)
    (cells : Cells (k + 1) L R) (f : TorusSite (k + 1) L → ℝ) (c : Fin cells.card)
    {δ K₂ : ℝ} (hK₂ : 1 ≤ K₂) (hR2 : 2 ≤ R)
    (hunit : ∀ t, 0 ≤ P.rate r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) t ∧
      P.rate r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) t ≤ 1)
    (hsq_bound : ∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        ((∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0) / 2) ^ 2 ≤
        K₂ * ((cells.sites c).card : ℝ) / ((R : ℝ) ^ (-(5 / 2 : ℝ))) + 1) :
    ∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| ≤
      2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1) * (R : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((cells.sites c).card : ℝ) := by
  haveI : Nonempty (Fin C.S_twice) := ⟨⟨0, C.hS_pos⟩⟩
  set θ : ℝ := (R : ℝ) ^ (-(5 / 2 : ℝ))
  set A := cells.sites c
  set S : (Fin (P.last r + 1) → Bool) → ℝ :=
    fun base => ∑ i : P.Hole r base, if i.1.1 ∈ A then f i.1.1 else 0
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hR_pos _
  have hθ_lt1 : θ < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < (R : ℝ))
      (by norm_num : -(5 / 2 : ℝ) < 0)
  have hmass_nonneg : ∀ base, 0 ≤ P.mass r δ θ base :=
    fun base => P.mass_nonneg_aux r hunit base
  have hmass_sum : ∑ base, P.mass r δ θ base ≤ 1 := mass_sum_le_one P r hunit
  have hA_ge : ((R : ℝ) / 2) ^ (k + 1) ≤ (A.card : ℝ) := cells.card_ge c
  have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) / 2 := by linarith
    exact le_trans (one_le_pow₀ h1) hA_ge
  have hone_le : (1 : ℝ) ≤ (A.card : ℝ) / θ := (one_le_div hθ_pos).mpr (by linarith)
  have hsq_mean : ∑ base, P.mass r δ θ base * S base ^ 2 ≤ 4 * (K₂ + 1) * (A.card : ℝ) / θ := by
    have h4 : ∑ base, P.mass r δ θ base * S base ^ 2 =
        4 * ∑ base, P.mass r δ θ base * (S base / 2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun base _ => by ring
    rw [h4]
    have hK2' : K₂ * (A.card : ℝ) / θ + 1 ≤ (K₂ + 1) * (A.card : ℝ) / θ := by
      have : (K₂ + 1) * (A.card : ℝ) / θ = K₂ * (A.card : ℝ) / θ + (A.card : ℝ) / θ := by ring
      linarith
    have h4mul : 4 * ((K₂ + 1) * (A.card : ℝ) / θ) = 4 * (K₂ + 1) * (A.card : ℝ) / θ := by ring
    have hsq' : ∑ base, P.mass r δ θ base * (S base / 2) ^ 2 ≤ K₂ * (A.card : ℝ) / θ + 1 :=
      hsq_bound
    linarith
  have hcs := weighted_sq_sum_le hmass_nonneg (X := fun base => |S base|)
  simp_rw [sq_abs] at hcs
  have hmean_sq : (∑ base, P.mass r δ θ base * |S base|) ^ 2 ≤
      4 * (K₂ + 1) * (A.card : ℝ) / θ := by
    calc (∑ base, P.mass r δ θ base * |S base|) ^ 2
        ≤ (∑ base, P.mass r δ θ base) * ∑ base, P.mass r δ θ base * S base ^ 2 := hcs
      _ ≤ 1 * (4 * (K₂ + 1) * (A.card : ℝ) / θ) :=
          mul_le_mul hmass_sum hsq_mean
            (Finset.sum_nonneg fun base _ => mul_nonneg (hmass_nonneg base) (sq_nonneg _))
            zero_le_one
      _ = 4 * (K₂ + 1) * (A.card : ℝ) / θ := one_mul _
  set Y : ℝ := 2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1) * (R : ℝ) ^ (-(1 / 4 : ℝ)) * (A.card : ℝ)
  have hY_nonneg : 0 ≤ Y := by positivity
  have hY_sq : 4 * (K₂ + 1) * (A.card : ℝ) / θ ≤ Y ^ 2 := by
    have hR_half : (0 : ℝ) < (R : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
    have hθ_inv : θ⁻¹ = (R : ℝ) ^ (5 / 2 : ℝ) := by
      simp only [θ, Real.rpow_neg hR_pos.le, inv_inv]
    have hR_pow : (R : ℝ) ^ (5 / 2 : ℝ) ≤
        (2 : ℝ) ^ (k + 1) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) := by
      apply le_of_mul_le_mul_right _ hR_half
      have hlhs : (R : ℝ) ^ (5 / 2 : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ) = (R : ℝ) ^ 3 := by
        rw [← Real.rpow_add hR_pos, show (5 / 2 : ℝ) + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hrhs : (2 : ℝ) ^ (k + 1) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) *
          (R : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (k + 1) * (A.card : ℝ) := by
        have h1 : (R : ℝ) ^ (-(1 / 2 : ℝ)) * (R : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hR_pos]; norm_num
        calc (2 : ℝ) ^ (k + 1) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ)
            = (2 : ℝ) ^ (k + 1) * (A.card : ℝ) *
                ((R : ℝ) ^ (-(1 / 2 : ℝ)) * (R : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = (2 : ℝ) ^ (k + 1) * (A.card : ℝ) := by rw [h1, mul_one]
      rw [hlhs, hrhs]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hA' : (R : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * (A.card : ℝ) := by
        have hge' : (R : ℝ) ^ (k + 1) / (2 : ℝ) ^ (k + 1) ≤ (A.card : ℝ) := by
          rwa [div_pow] at hA_ge
        have hmul := (div_le_iff₀ h2pos).mp hge'
        linarith
      exact le_trans (pow_le_pow_right₀ hR_ge1 (by omega : 3 ≤ k + 1)) hA'
    have hY_eq : Y ^ 2 = 4 * (K₂ + 1) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 *
        (R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ 2 := by
      have hq : ((R : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [sq, ← Real.rpow_add hR_pos]; norm_num
      calc Y ^ 2 = 4 * (K₂ + 1) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 *
            ((R : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * (A.card : ℝ) ^ 2 := by dsimp only [Y]; ring
        _ = 4 * (K₂ + 1) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 *
            (R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ 2 := by rw [hq]
    rw [div_eq_mul_inv, hθ_inv, hY_eq]
    have hK2_sq : K₂ + 1 ≤ (K₂ + 1) ^ 2 := by nlinarith
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2_sq : (2 : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by nlinarith
    have hstep1 : 4 * (K₂ + 1) * (A.card : ℝ) * (R : ℝ) ^ (5 / 2 : ℝ) ≤
        4 * (K₂ + 1) * (A.card : ℝ) *
          ((2 : ℝ) ^ (k + 1) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hR_pow (by positivity)
    have hstep2 : 4 * (K₂ + 1) * (2 : ℝ) ^ (k + 1) ≤
        4 * (K₂ + 1) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 := by
      have : (0 : ℝ) ≤ K₂ + 1 := by linarith
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
      nlinarith
    have hstep3 : 4 * (K₂ + 1) * (2 : ℝ) ^ (k + 1) *
          ((R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ 2) ≤
        4 * (K₂ + 1) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 *
          ((R : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hstep2 (by positivity)
    linarith
  by_contra hlt
  push_neg at hlt
  have hX_nonneg : 0 ≤ ∑ base, P.mass r δ θ base * |S base| :=
    Finset.sum_nonneg fun base _ => mul_nonneg (hmass_nonneg base) (abs_nonneg _)
  nlinarith [hmean_sq.trans hY_sq]

private lemma cell_sq_eventually {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀)
    (cells : Cells (k + 1) L R) (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hf0 : ∀ c, ∑ x ∈ cells.sites c, f x = 0)
    {β θ K₂ : ℝ} (hβ_pos : 0 < β) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1) (hK₂ : 1 ≤ K₂)
    (hrep : Represents P β θ)
    (hL_var : ∀ (β' h' : ℝ), 0 < β' → 0 < h' →
      ∀ (g : TorusSite (k + 1) L → ℝ) (A : Finset (TorusSite (k + 1) L)), (∀ x, |g x| ≤ 1) →
        (∀ x, x ∉ A → g x = 0) → ∑ x, g x = 0 →
        gibbsExpectation (torusHamiltonian C L) β' h'
          (weightedSpin C.S_twice L 2 g * weightedSpin C.S_twice L 2 g) ≤
          K₂ * A.card / (β' * h')) :
    ∀ᶠ r : ℕ in atTop, ∀ c : Fin cells.card,
      ∑ base, P.mass r (C.wSite * β / r) θ base *
        ((∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0) / 2) ^ 2 ≤
      K₂ * ((cells.sites c).card : ℝ) / θ + 1 := by
  set h : ℝ := -Real.log (1 - θ) / β
  have hneg_log : θ ≤ -Real.log (1 - θ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - θ)]
  have hh_pos : 0 < h := div_pos (by linarith) hβ_pos
  rw [Filter.eventually_all]
  intro c
  let g : TorusSite (k + 1) L → ℝ := fun x => if x ∈ cells.sites c then f x else 0
  have hg_abs : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]; split_ifs
    · exact hf x
    · simp
  have hg_supp : ∀ x, x ∉ cells.sites c → g x = 0 := fun x hx => by simp [g, hx]
  have hg_sum : ∑ x, g x = 0 := by
    simp only [g, Finset.sum_ite_mem, Finset.univ_inter]
    exact hf0 c
  have hvar := hL_var β h hβ_pos hh_pos g (cells.sites c) hg_abs hg_supp hg_sum
  have hβh : β * h = -Real.log (1 - θ) := mul_div_cancel₀ _ hβ_pos.ne'
  have hvar_θ : gibbsExpectation (torusHamiltonian C L) β h
      (weightedSpin C.S_twice L 2 g * weightedSpin C.S_twice L 2 g) ≤
      K₂ * ((cells.sites c).card : ℝ) / θ := by
    calc gibbsExpectation (torusHamiltonian C L) β h
          (weightedSpin C.S_twice L 2 g * weightedSpin C.S_twice L 2 g)
        ≤ K₂ * ((cells.sites c).card : ℝ) / (β * h) := hvar
      _ = K₂ * ((cells.sites c).card : ℝ) / (-Real.log (1 - θ)) := by rw [hβh]
      _ ≤ K₂ * ((cells.sites c).card : ℝ) / θ :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) (Nat.cast_nonneg _))
            hθ_pos hneg_log
  filter_upwards [hrep.2 g 1 zero_lt_one] with r hr_rep
  refine le_trans (le_of_eq ?_) (le_trans hr_rep (add_le_add hvar_θ le_rfl))
  refine Finset.sum_congr rfl fun base _ => ?_
  rw [mass_eq_layerMass]
  refine congrArg (fun x => layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
    (Field.outer (realSlots (k + 1) L (Fin C.S_twice))) (P.rate r (C.wSite * β / r) θ) base *
    (x / 2) ^ 2) ?_
  exact (sum_holeCut_eq_sum_hole P r base g).symm

private lemma cells_sum_bound (hk : 2 ≤ k) {C : FiniteRangeCoupling (k + 1)} {L R : ℕ} [NeZero L]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (r : ℕ)
    (cells : Cells (k + 1) L R) (f : TorusSite (k + 1) L → ℝ)
    {δ K₂ : ℝ} (hK₂ : 1 ≤ K₂) (hR2 : 2 ≤ R)
    (hp : ∀ t, 0 ≤ P.rate r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) t ∧
      P.rate r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) t ≤ 1)
    (hcells_r : ∀ c : Fin cells.card,
      ∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        ((∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0) / 2) ^ 2 ≤
      K₂ * ((cells.sites c).card : ℝ) / ((R : ℝ) ^ (-(5 / 2 : ℝ))) + 1) :
    ∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base * ∑ c,
        |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| ≤
      (2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1)) * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) := by
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hR_ge2]
  have hR4_le : (R : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)
  have hswp : (∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base * ∑ c,
      |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0|) =
      ∑ c, ∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
        |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0| := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswp]
  calc ∑ c, ∑ base, P.mass r δ ((R : ℝ) ^ (-(5 / 2 : ℝ))) base *
          |∑ i : P.Hole r base, if i.1.1 ∈ cells.sites c then f i.1.1 else 0|
      ≤ ∑ c, (2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1)) * (R : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((cells.sites c).card : ℝ) :=
        Finset.sum_le_sum fun c _ =>
          cell_abs_bound hk P r cells f c hK₂ hR2 hp (hcells_r c)
    _ = (2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1)) * (R : ℝ) ^ (-(1 / 4 : ℝ)) *
          ∑ c, ((cells.sites c).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = (2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1)) * (R : ℝ) ^ (-(1 / 4 : ℝ)) * (L : ℝ) ^ (k + 1) := by
        rw [cells.sum_card]
    _ ≤ (2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1)) * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) := by
        gcongr

private lemma first_term_bound {L R : ℕ} [NeZero L] (ℓ : ℕ) (cells : Cells (k + 1) L R)
    (f : TorusSite (k + 1) L → ℝ) (hf : ∀ x, |f x| ≤ 1) (hR2 : 2 ≤ R) :
    (R : ℝ) ^ (-(5 / 2 : ℝ)) * ((∑ v : TorusSite (k + 1) L × Fin ℓ, f v.1 ^ 2) / 4) ≤
      (ℓ : ℝ) / 4 * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) := by
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hR_ge2]
  have hθ_pos : (0 : ℝ) < (R : ℝ) ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hR_pos _
  have hθ_le : (R : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)
  have hcard_site : (Fintype.card (TorusSite (k + 1) L) : ℝ) = (L : ℝ) ^ (k + 1) := by
    have h1 := cells.sum_sites (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h1
    rw [← h1, cells.sum_card]
  have hsum_f : ∑ v : TorusSite (k + 1) L × Fin ℓ, f v.1 ^ 2 ≤ (L : ℝ) ^ (k + 1) * (ℓ : ℝ) := by
    calc ∑ v : TorusSite (k + 1) L × Fin ℓ, f v.1 ^ 2
        ≤ ∑ _v : TorusSite (k + 1) L × Fin ℓ, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            rw [← sq_abs]; nlinarith [hf v.1, abs_nonneg (f v.1)]
      _ = (Fintype.card (TorusSite (k + 1) L × Fin ℓ) : ℝ) := by simp
      _ = (Fintype.card (TorusSite (k + 1) L) : ℝ) * (ℓ : ℝ) := by
          rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
      _ = (L : ℝ) ^ (k + 1) * (ℓ : ℝ) := by rw [hcard_site]
  calc (R : ℝ) ^ (-(5 / 2 : ℝ)) * ((∑ v : TorusSite (k + 1) L × Fin ℓ, f v.1 ^ 2) / 4)
      ≤ (R : ℝ) ^ (-(5 / 2 : ℝ)) * (((L : ℝ) ^ (k + 1) * (ℓ : ℝ)) / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_f (by norm_num)) hθ_pos.le
    _ ≤ (R : ℝ) ^ (-(1 / 40 : ℝ)) * (((L : ℝ) ^ (k + 1) * (ℓ : ℝ)) / 4) :=
        mul_le_mul_of_nonneg_right hθ_le (by positivity)
    _ = (ℓ : ℝ) / 4 * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) := by ring

/-- **The transverse estimate** (9.7). The field `h` has `exp (-β h) = 1 - R ^ (-5 / 2)`. -/
theorem transverse (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ, β₀ ≤ β →
    ∃ (K : ℝ) (R₀ : ℕ), 1 ≤ K ∧ 2 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
      ∀ (cells : Cells (k + 1) L R) (f : TorusSite (k + 1) L → ℝ), (∀ x, |f x| ≤ 1) →
      (∀ c, ∑ x ∈ cells.sites c, f x = 0) →
        (R : ℝ) ^ (-(5 / 2 : ℝ)) * gibbsExpectation (torusHamiltonian C L) β
          (-Real.log (1 - (R : ℝ) ^ (-(5 / 2 : ℝ))) / β)
          (weightedSpin C.S_twice L 0 f * weightedSpin C.S_twice L 0 f) ≤
        K * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) := by
  obtain ⟨m₀, c₀, w₀, hc₀, hw₀, hL_round⟩ := exists_torusRound C
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp hL_round
  haveI : Nonempty (Fin C.S_twice) := ⟨⟨0, C.hS_pos⟩⟩
  obtain ⟨T₀, hT₀, hmp⟩ := TorusRound.mean_pairing hk C (Fin C.S_twice) m₀ c₀ w₀ hc₀ hw₀
  obtain ⟨K₂, hK₂, hL_var⟩ := longitudinal_variance C
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp hL_var
  have hw_pos : 0 < C.wSite := wSite_pos C
  refine ⟨T₀ / C.wSite, div_pos (by linarith only [hT₀]) hw_pos, fun β hβ₀ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos (by linarith only [hT₀]) hw_pos) hβ₀
  set T : ℝ := C.wSite * β
  have hT_ge : T₀ ≤ T := by
    have := (div_le_iff₀ hw_pos).mp hβ₀
    linarith only [this]
  have hT_pos : 0 < T := by linarith only [hT₀, hT_ge]
  obtain ⟨K₁, R₁, hK₁, hR₁, hmp_R⟩ := hmp T hT_ge
  set C_cell : ℝ := 2 * (K₂ + 1) * (2 : ℝ) ^ (k + 1)
  set K : ℝ := (C.S_twice : ℝ) / 4 + K₁ / 2 + C_cell / 2 + 1
  set R₀ : ℕ := max R₁ (max L₁ L₂)
  have hC_cell_nonneg : 0 ≤ C_cell := by positivity
  have hK_ge1 : 1 ≤ K := by
    have hS_nonneg : (0 : ℝ) ≤ (C.S_twice : ℝ) := Nat.cast_nonneg _
    dsimp only [K]
    linarith only [hK₁, hC_cell_nonneg, hS_nonneg]
  refine ⟨K, R₀, hK_ge1, le_trans hR₁ (le_max_left _ _),
    fun R hR L _ hRL cells f hf hf0 => ?_⟩
  have hR_R₁ : R₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : 2 ≤ R := le_trans hR₁ hR_R₁
  have hL_L₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hR hRL)
  have hL_L₂ : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hR hRL)
  obtain ⟨P, hP⟩ := hL₁ L hL_L₁
  set θ : ℝ := (R : ℝ) ^ (-(5 / 2 : ℝ))
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hR_pos _
  have hθ_lt1 : θ < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hR_ge2] : (1 : ℝ) < (R : ℝ))
      (by norm_num : -(5 / 2 : ℝ) < 0)
  have hrep := hP β θ hβ_pos hθ_pos hθ_lt1
  have hmp_r := hmp_R R hR_R₁ L hRL P cells f hf
  have hcell_all :=
    cell_sq_eventually P cells f hf hf0 hβ_pos hθ_pos hθ_lt1 hK₂ hrep (fun β' h' => hL₂ L hL_L₂ β' h')
  have hterm1 := first_term_bound C.S_twice cells f hf hR2
  have hr_large : ∀ᶠ r : ℕ in atTop, 2 ≤ r ∧ T ≤ (r : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨max 2 (Nat.ceil T), fun r hr => ⟨le_trans (le_max_left _ _) hr, ?_⟩⟩
    exact le_trans (Nat.le_ceil T) (by exact_mod_cast le_trans (le_max_right _ _) hr)
  refine le_of_tendsto ((hrep.1 f).const_mul θ) ?_
  filter_upwards [hr_large, hmp_r, hcell_all] with r ⟨hr2, hrT⟩ hmp_bound hcells_r
  have hr1 : 1 ≤ r := by omega
  have hδ : 0 ≤ T / (r : ℝ) ∧ T / (r : ℝ) ≤ 2 := by
    refine ⟨div_nonneg hT_pos.le (Nat.cast_nonneg r), ?_⟩
    have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hr_real]
    linarith only [hrT, hr_real]
  have hroom : 2 * (⌊(0 : ℝ) / (T / (r : ℝ))⌋₊ + 1) ≤ r := by
    rw [zero_div, Nat.floor_zero, zero_add, mul_one]
    exact hr2
  have hsch := P.scheme hc₀.le (s := 0) (r := r) (δ := T / (r : ℝ)) (θ := θ)
    hδ ⟨hθ_pos.le, hθ_lt1.le⟩ hroom
  have hp := hsch.unit
  have hsw := hsch.switch
  have hcells_sum := cells_sum_bound hk P r cells f hK₂ hR2 hp hcells_r
  rw [mul_add]
  refine le_trans (add_le_add hterm1 (offdiag_term_bound P r hr1 ⟨hθ_pos, hθ_lt1⟩ hp hsw f)) ?_
  have hhalf : (1 / 2) * ∑ base, P.mass r (T / r) θ base *
        |∑ i : P.Hole r base, f i.1.1 * P.resolved r (T / r) θ base f i| ≤
      (1 / 2) * (K₁ * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) +
        C_cell * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1)) :=
    mul_le_mul_of_nonneg_left (le_trans hmp_bound (add_le_add le_rfl hcells_sum)) (by norm_num)
  refine le_trans (add_le_add le_rfl hhalf) ?_
  have hcoeff : (C.S_twice : ℝ) / 4 * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) +
      (1 / 2) * (K₁ * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) +
        C_cell * (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1)) =
      ((C.S_twice : ℝ) / 4 + K₁ / 2 + C_cell / 2) *
        (R : ℝ) ^ (-(1 / 40 : ℝ)) * (L : ℝ) ^ (k + 1) := by ring
  rw [hcoeff]
  have hle : (C.S_twice : ℝ) / 4 + K₁ / 2 + C_cell / 2 ≤ K := by dsimp only [K]; linarith only
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)

end HeisenbergDyson.Torus
