-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LocalPoincare
public import HeisenbergDyson.EnvRev
public import HeisenbergDyson.Charts

@[expose] public section

/-!
# The oscillation of a test function near the exposed strands

Near every exposed strand fewer than `2 d` slots are not holes. Then the values of a function at two
holes near the strand differ by at most the root of the local Dirichlet form, and the local forms of
all strands add up to a multiple of the whole form, because few strands lie near one site.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

variable {d : ℕ}

/-- The first `Q` pairs of the list contain every pair of slots over a bond, with a weight at least
`w₀`, and no weight is negative. -/
structure CoversBonds (C : FiniteRangeCoupling d) {B : Type} (Λ : Finset (Fin d → ℤ))
    (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ) (w₀ : ℝ) : Prop where
  nonneg : ∀ i < Q, 0 ≤ w i
  cover : ∀ j j' : Slots (B := B) Λ, j'.1.val - j.1.val ∈ C.support → ∃ i < Q, w₀ ≤ w i ∧
    (a₀ i = j ∧ b₀ i = j' ∨ a₀ i = j' ∧ b₀ i = j)

/-- In the sup norm a radius bounds every coordinate. -/
private lemma norm_sub_le_iff {v u : Fin d → ℤ} {r : ℕ} :
    ‖v - u‖ ≤ (r : ℝ) ↔ ∀ j, |v j - u j| ≤ (r : ℤ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)]
  refine forall_congr' fun j => ?_
  rw [Pi.sub_apply, Int.norm_eq_abs]
  exact_mod_cast Iff.rfl

/-- The cube is the ball of the sup norm. -/
private lemma mem_cube_iff {x v : Fin d → ℤ} {r : ℕ} :
    v ∈ Paths.cube x r ↔ ‖v - x‖ ≤ (r : ℝ) := by
  rw [norm_sub_le_iff, Paths.cube, Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [Finset.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The sites on a segment of length `n` lie at distance at most `n` from its start. -/
private lemma norm_segment_le (u : Fin d → ℤ) (k : Fin d) {i n : ℕ} (hi : i ≤ n) :
    ‖u + Pi.single k (i : ℤ) - u‖ ≤ (n : ℝ) := by
  rw [norm_sub_le_iff]
  intro j
  rw [Pi.add_apply, add_sub_cancel_left]
  by_cases hj : j = k
  · subst hj
    rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg i)]
    exact_mod_cast hi
  · rw [Pi.single_eq_of_ne hj, abs_zero]
    exact Int.natCast_nonneg n

/-- A hole near a site. -/
theorem near_hole {B : Type} [Fintype B] [Nonempty B] (hd : 1 ≤ d) (Λ : Finset (Fin d → ℤ))
    (H : Set (Slots (B := B) Λ)) (u : Fin d → ℤ) (hΛ : ∀ v, ‖v - u‖ ≤ 2 * d → v ∈ Λ)
    (hfew : (Finset.univ.filter fun o : Slots (B := B) Λ => o ∉ H ∧ ‖o.1.val - u‖ ≤ 2 * d).card <
      2 * d) : ∃ j ∈ H, ‖j.1.val - u‖ ≤ 2 * d := by
  by_contra hno
  obtain ⟨b⟩ := ‹Nonempty B›
  have hp : ∀ i : Fin (2 * d), ‖u + Pi.single ⟨0, hd⟩ ((i : ℕ) : ℤ) - u‖ ≤ 2 * d := fun i => by
    exact_mod_cast norm_segment_le u ⟨0, hd⟩ i.2.le
  let site : Fin (2 * d) → Slots (B := B) Λ := fun i => (⟨_, hΛ _ (hp i)⟩, b)
  have hsite : Function.Injective site := fun i i' h => by
    have h1 : (u + Pi.single ⟨0, hd⟩ ((i : ℕ) : ℤ) : Fin d → ℤ) =
        u + Pi.single ⟨0, hd⟩ ((i' : ℕ) : ℤ) := congrArg (fun o => o.1.val) h
    exact Fin.ext (Nat.cast_injective (Pi.single_injective _ (add_left_cancel h1)))
  have hcard := Finset.card_le_card (s := Finset.univ.image site)
    (t := Finset.univ.filter fun o : Slots (B := B) Λ => o ∉ H ∧ ‖o.1.val - u‖ ≤ 2 * d)
    fun o ho => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ho
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hno ⟨_, h, hp i⟩, hp i⟩
  rw [Finset.card_image_of_injective _ hsite, Finset.card_fin] at hcard
  exact absurd hfew (not_lt.2 hcard)

section Extension

variable {B : Type} {Λ : Finset (Fin d → ℤ)}

/-- A set of slots as a set of pairs of a site and a label. -/
private def extSet (H : Set (Slots (B := B) Λ)) : Set ((Fin d → ℤ) × B) :=
  {q | ∃ h : q.1 ∈ Λ, (⟨q.1, h⟩, q.2) ∈ H}

/-- A function on the slots, extended by zero. -/
private def extFun (Y : Slots (B := B) Λ → ℝ) (q : (Fin d → ℤ) × B) : ℝ :=
  if h : q.1 ∈ Λ then Y (⟨q.1, h⟩, q.2) else 0

private lemma mem_extSet {H : Set (Slots (B := B) Λ)} {q : (Fin d → ℤ) × B} (hq : q ∈ extSet H) :
    ∃ j ∈ H, q = (j.1.val, j.2) :=
  let ⟨_, h⟩ := hq
  ⟨_, h, rfl⟩

private lemma extSet_slot {H : Set (Slots (B := B) Λ)} {j : Slots (B := B) Λ} (hj : j ∈ H) :
    (j.1.val, j.2) ∈ extSet H :=
  ⟨j.1.2, hj⟩

private lemma extFun_slot (Y : Slots (B := B) Λ → ℝ) (j : Slots (B := B) Λ) :
    extFun Y (j.1.val, j.2) = Y j :=
  dite_eq_left j.1.2

/-- A pair of slots as a site, a step and two labels. -/
private def code (j j' : Slots (B := B) Λ) : (Fin d → ℤ) × (Fin d → ℤ) × B × B :=
  (j.1.val, j'.1.val - j.1.val, j.2, j'.2)

/-- One term of the energy is at most a multiple of one term of the form, and the index of that term
determines the pair of slots up to the order. -/
private lemma exists_index {C : FiniteRangeCoupling d} {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ}
    {Q : ℕ} {w₀ : ℝ} (hw₀ : 0 < w₀) (hcov : CoversBonds C Λ a₀ b₀ w Q w₀)
    (H : Set (Slots (B := B) Λ)) (Y : Slots (B := B) Λ → ℝ) {x v : Fin d → ℤ} {c c' : B}
    (hv : v ∈ C.support) (h1 : (x, c) ∈ extSet H) (h2 : (x + v, c') ∈ extSet H) :
    ∃ i < Q, ((x, v, c, c') = code (a₀ i) (b₀ i) ∨ (x, v, c, c') = code (b₀ i) (a₀ i)) ∧
      (extFun Y (x + v, c') - extFun Y (x, c)) ^ 2 ≤
        w₀⁻¹ * if a₀ i ∈ H ∧ b₀ i ∈ H then w i * (Y (a₀ i) - Y (b₀ i)) ^ 2 else 0 := by
  obtain ⟨j, hj, hq⟩ := mem_extSet h1
  obtain ⟨j', hj', hq'⟩ := mem_extSet h2
  obtain ⟨hx, hc⟩ := Prod.mk.inj hq
  obtain ⟨hx', hc'⟩ := Prod.mk.inj hq'
  have hv' : v = j'.1.val - j.1.val := by rw [← hx', ← hx, add_sub_cancel_left]
  have hcode : (x, v, c, c') = code j j' := by rw [hv', hx, hc, hc']; rfl
  obtain ⟨i, hi, hwi, hab⟩ := hcov.cover j j' (hv' ▸ hv)
  have hle : (Y j' - Y j) ^ 2 ≤ w₀⁻¹ * (w i * (Y j' - Y j) ^ 2) := by
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [← inv_mul_cancel₀ hw₀.ne']
    exact mul_le_mul_of_nonneg_left hwi (inv_nonneg.2 hw₀.le)
  rw [hq, hq', extFun_slot, extFun_slot]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨i, hi, Or.inl (by rw [ha, hb, hcode]), ?_⟩
    rw [ha, hb, ite_eq_left ⟨hj, hj'⟩, sub_sq_comm (Y j) (Y j')]
    exact hle
  · refine ⟨i, hi, Or.inr (by rw [ha, hb, hcode]), ?_⟩
    rw [ha, hb, ite_eq_left ⟨hj', hj⟩]
    exact hle

/-- The energy of all sites is at most a multiple of the form. -/
private lemma total_le [Fintype B] {C : FiniteRangeCoupling d} {a₀ b₀ : ℕ → Slots (B := B) Λ}
    {w : ℕ → ℝ} {Q : ℕ} {w₀ : ℝ} (hw₀ : 0 < w₀) (hcov : CoversBonds C Λ a₀ b₀ w Q w₀)
    (H : Set (Slots (B := B) Λ)) (Y : Slots (B := B) Λ → ℝ) :
    ∑ x ∈ Λ, ∑ v ∈ C.support, ∑ c, ∑ c',
      (if (x, c) ∈ extSet H ∧ (x + v, c') ∈ extSet H then
        (extFun Y (x + v, c') - extFun Y (x, c)) ^ 2 else 0) ≤
      2 * w₀⁻¹ * Env.form a₀ b₀ w Q H Y := by
  set G : (Fin d → ℤ) × (Fin d → ℤ) × B × B → ℝ := fun q =>
    (extFun Y (q.1 + q.2.1, q.2.2.2) - extFun Y (q.1, q.2.2.1)) ^ 2
  set S : Finset ((Fin d → ℤ) × (Fin d → ℤ) × B × B) :=
    (Λ ×ˢ C.support ×ˢ Finset.univ ×ˢ Finset.univ).filter fun q =>
      (q.1, q.2.2.1) ∈ extSet H ∧ (q.1 + q.2.1, q.2.2.2) ∈ extSet H with hS
  set f : ℕ → ℝ := fun i => if a₀ i ∈ H ∧ b₀ i ∈ H then w i * (Y (a₀ i) - Y (b₀ i)) ^ 2 else 0
  have hf : ∀ i ∈ Finset.range Q, 0 ≤ w₀⁻¹ * f i := fun i hi => by
    refine mul_nonneg (inv_nonneg.2 hw₀.le) ?_
    simp only [f]
    split_ifs
    · exact mul_nonneg (hcov.nonneg i (Finset.mem_range.1 hi)) (sq_nonneg _)
    · exact le_rfl
  have hkey : ∀ q ∈ S, ∃ i < Q, (q = code (a₀ i) (b₀ i) ∨ q = code (b₀ i) (a₀ i)) ∧
      G q ≤ w₀⁻¹ * f i := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    exact exists_index hw₀ hcov H Y (Finset.mem_product.1 (Finset.mem_product.1 h1).2).1 h2 h3
  choose! idx h1 h2 h3 using hkey
  have hcard : ∀ i, (S.filter fun q => idx q = i).card ≤ 2 := fun i => by
    refine (Finset.card_le_card (t := {code (a₀ i) (b₀ i), code (b₀ i) (a₀ i)})
      fun q hq => ?_).trans Finset.card_le_two
    obtain ⟨hqS, hqi⟩ := Finset.mem_filter.1 hq
    rw [Finset.mem_insert, Finset.mem_singleton, ← hqi]
    exact h2 q hqS
  calc _ = ∑ q ∈ S, G q := by
        rw [hS, Finset.sum_filter]
        simp only [Finset.sum_product, G]
    _ ≤ ∑ q ∈ S, w₀⁻¹ * f (idx q) := Finset.sum_le_sum h3
    _ = ∑ i ∈ Finset.range Q, ∑ q ∈ S with idx q = i, w₀⁻¹ * f (idx q) :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_range.2 (h1 q hq)) _).symm
    _ ≤ ∑ i ∈ Finset.range Q, 2 * (w₀⁻¹ * f i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2],
          Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (hf i hi)
    _ = 2 * w₀⁻¹ * Env.form a₀ b₀ w Q H Y := by
        rw [Env.form, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- If at most `D₀` slots of `O` lie near one site, then the sums over the cubes around them cover
every site at most `D₀` times. -/
private lemma overlap_le (O : Finset (Slots (B := B) Λ)) (r D₀ : ℕ)
    (hΛ : ∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ (r : ℝ) → v ∈ Λ)
    (hD : ∀ u : Fin d → ℤ, (O.filter fun α => ‖α.1.val - u‖ ≤ (r : ℝ)).card ≤ D₀)
    (g : (Fin d → ℤ) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ α ∈ O, ∑ x ∈ Paths.cube α.1.val r, g x ≤ D₀ * ∑ x ∈ Λ, g x := by
  have h1 : ∀ α ∈ O, ∑ x ∈ Paths.cube α.1.val r, g x =
      ∑ x ∈ Λ, if ‖α.1.val - x‖ ≤ (r : ℝ) then g x else 0 := by
    intro α hα
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    rw [mem_cube_iff, Finset.mem_filter, norm_sub_rev α.1.val x]
    exact ⟨fun h => ⟨hΛ α hα x h, h⟩, And.right⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x) (hg x)

/-- The blocked sites of a cube in `Λ` are not more than the slots over the cube that are not in
`H`. -/
private lemma blocked_card_le [Fintype B] [Nonempty B] (H : Set (Slots (B := B) Λ))
    (x : Fin d → ℤ) (r : ℕ) (hΛ : ∀ v, ‖v - x‖ ≤ (r : ℝ) → v ∈ Λ) :
    ((Paths.cube x r).filter fun v => ∀ c, (v, c) ∉ extSet H).card ≤
      (Finset.univ.filter fun o : Slots (B := B) Λ => o ∉ H ∧ ‖o.1.val - x‖ ≤ (r : ℝ)).card := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine (Finset.card_le_card fun v hv => ?_).trans
    (Finset.card_image_le (f := fun o : Slots (B := B) Λ => o.1.val))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
  have h3 := mem_cube_iff.1 h1
  exact Finset.mem_image.2 ⟨(⟨v, hΛ v h3⟩, b),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h2 b (extSet_slot h), h3⟩, rfl⟩

end Extension

/-- **The oscillation near the strands of `O`.** `D₀` bounds the number of these strands near one
site. -/
theorem oscillation (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (Λ : Finset (Fin d → ℤ)) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
      (w₀ : ℝ) (H : Set (Slots (B := B) Λ)) (O : Finset (Slots (B := B) Λ)) (m D₀ : ℕ), 0 < w₀ →
      CoversBonds C Λ a₀ b₀ w Q w₀ →
      (∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ m + K → v ∈ Λ) →
      (∀ α ∈ O, (Finset.univ.filter fun o : Slots (B := B) Λ =>
        o ∉ H ∧ ‖o.1.val - α.1.val‖ ≤ m + K).card < 2 * d) →
      (∀ u : Fin d → ℤ, (O.filter fun α => ‖α.1.val - u‖ ≤ m + K).card ≤ D₀) →
      ∀ s t : Slots (B := B) Λ → Slots (B := B) Λ,
        (∀ α ∈ O, s α ∈ H ∧ t α ∈ H ∧ ‖(s α).1.val - α.1.val‖ ≤ m ∧ ‖(t α).1.val - α.1.val‖ ≤ m) →
        ∀ Y : Slots (B := B) Λ → ℝ, ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤
          K * (m + 1) * D₀ * w₀⁻¹ * Env.form a₀ b₀ w Q H Y := by
  obtain ⟨K₀, hK₀, hP⟩ := Paths.local_poincare (by have := C.hd; omega) C.support
    (fun v hv => by rwa [C.hJ_support, C.hJ_symm, ← C.hJ_support]) C.hJ_gen B
  refine ⟨2 * K₀, by omega, ?_⟩
  intro Λ a₀ b₀ w Q w₀ H O m D₀ hw₀ hcov hΛ hfew hD s t hst Y
  have hr : ((m + K₀ : ℕ) : ℝ) ≤ m + ((2 * K₀ : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀)]
  have hΛ' : ∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ ((m + K₀ : ℕ) : ℝ) → v ∈ Λ :=
    fun α hα v h => hΛ α hα v (h.trans hr)
  have hD' : ∀ u : Fin d → ℤ,
      (O.filter fun α => ‖α.1.val - u‖ ≤ ((m + K₀ : ℕ) : ℝ)).card ≤ D₀ := fun u =>
    (Finset.card_le_card (Finset.monotone_filter_right O fun _ _ h => h.trans hr)).trans (hD u)
  have hone : ∀ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤ K₀ * (m + 1) *
      Paths.cubeEnergy C.support (extSet H) (extFun Y) α.1.val (m + K₀) := by
    intro α hα
    obtain ⟨hs, ht, hs', ht'⟩ := hst α hα
    have hb := (blocked_card_le H α.1.val (m + K₀) (hΛ' α hα)).trans_lt
      ((Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h =>
        ⟨h.1, h.2.trans hr⟩)).trans_lt (hfew α hα))
    have h := hP (extSet H) α.1.val m hb (extFun Y) _ _ (extSet_slot hs) (extSet_slot ht)
      (norm_sub_le_iff.1 hs') (norm_sub_le_iff.1 ht')
    rwa [extFun_slot, extFun_slot] at h
  have hsum : ∑ α ∈ O, Paths.cubeEnergy C.support (extSet H) (extFun Y) α.1.val (m + K₀) ≤
      D₀ * (2 * w₀⁻¹ * Env.form a₀ b₀ w Q H Y) := by
    refine (overlap_le O (m + K₀) D₀ hΛ' hD' (fun x => ∑ v ∈ C.support, ∑ c, ∑ c',
      if (x, c) ∈ extSet H ∧ (x + v, c') ∈ extSet H then
        (extFun Y (x + v, c') - extFun Y (x, c)) ^ 2 else 0) fun x => ?_).trans
      (mul_le_mul_of_nonneg_left (total_le hw₀ hcov H Y) (Nat.cast_nonneg D₀))
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c _ =>
      Finset.sum_nonneg fun c' _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  calc _ ≤ ∑ α ∈ O, K₀ * (m + 1) *
        Paths.cubeEnergy C.support (extSet H) (extFun Y) α.1.val (m + K₀) := Finset.sum_le_sum hone
    _ ≤ K₀ * (m + 1) * (D₀ * (2 * w₀⁻¹ * Env.form a₀ b₀ w Q H Y)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
        push_cast
        ring

end HeisenbergDyson
