-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ProfileSpace
public import HeisenbergDyson.ProfileRound
public import HeisenbergDyson.MeshFacts
public import HeisenbergDyson.Envelope
public import HeisenbergDyson.ProfilePiecesPoint

@[expose] public section

/-!
# The profile on the mesh

The trial potential `h` of (4.3) to (4.5), and its evolution by the free layers through one period, in
two parts: `φ` from the later periods, `ψ` from the slot of the start. The same `h` serves the picture
(seam in the last round) and the reversed picture (seam in the first round).
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

variable {d : ℕ}

/-- `1 / (1 + v_z(i))`, the normalization of the trial potential. -/
def normC (C : FiniteRangeCoupling d) (β z : ℝ) : ℝ :=
  1 / (1 + Heat.later C β z 0 0 / C.S_twice)

/-- The mesh values of the profile `h`, for the picture `E` with the seam in the round `s`. -/
structure IsProfile (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    (E : Env (Slots (B := B) Λ)) (i₀ : Slots (B := B) Λ) (K β z R ρ T ε : ℝ) (m n Q : ℕ)
    (h : Slots (B := B) Λ → ℝ) (φ ψ : ℕ → Slots (B := B) Λ → ℝ) : Prop where
  start : ∀ x, φ 0 x + ψ 0 x = h x
  stop : ∀ x, z * (φ (m * n * Q) x + ψ (m * n * Q) x) =
    h x - normC C β z * if x = i₀ then 1 else 0
  smooth : ∀ i < m, ProfileBlock E st (st i₀) φ (i * n * Q) (n * Q) (R + C.range) ρ
    (fun u => K * Sums.smoothW β (u - st i₀)) (K * T * β⁻¹ + ε) (K * T * (β⁻¹ * R ^ (-(d : ℝ))) + ε)
  point : ∀ i < m, ProfileBlock E st (st i₀) ψ (i * n * Q) (n * Q) (R + C.range) ρ
    (fun u => K * pointSlope d ρ (i * T) (u - st i₀)) (K * T * (β⁻¹ * R ^ (-(d : ℝ))) + ε)
      (K * T * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) + ε)
  annulus : ∀ i < m, ∀ (Ψ : Slots (B := B) Λ → ℝ) (Ψ₀ : ℝ), (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) →
    (∀ x, R / 4 ≤ ‖st x - st i₀‖ → Ψ x ≤ Ψ₀) →
      ∑ j ∈ Finset.range (n * Q), ∑ x, |E.defect φ (i * n * Q + j) x| * Ψ x ≤ K * T * β⁻¹ * Ψ₀ + ε
  smooth_le : ∀ i < m, ∀ j ≤ n * Q, ∀ u x, ‖st x - u‖ ≤ ρ →
    φ (i * n * Q + j) x ≤ K * Sums.smoothG β (u - st i₀)
  point_le : ∀ i < m, ∀ j ≤ n * Q, ∀ u x, ‖st x - u‖ ≤ ρ →
    ψ (i * n * Q + j) x ≤ K * pointValue d ρ (i * T) (u - st i₀)

/-! ### From the interpolation to the blocks -/

section blocks
variable {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {C : FiniteRangeCoupling d}

/-- A positive number below finitely many positive numbers. -/
private lemma exists_low {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 < f i) {ε : ℝ}
    (hε : 0 < ε) : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ i ∈ S, ε' ≤ f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨ε, hε, le_rfl, by simp⟩
  | insert i S _ ih =>
    obtain ⟨e, h1, h2, h3⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine ⟨min e (f i), lt_min h1 (hf i (Finset.mem_insert_self i S)),
      (min_le_left _ _).trans h2, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 j hj)

/-- Finitely many sites are near a slot. -/
private lemma near_finite (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ)) (ρ : ℝ) :
    {u : Fin d → ℤ | ∃ x : Slots (B := B) Λ, ‖st x - u‖ ≤ ρ}.Finite := by
  have h1 : {u : Fin d → ℤ | ∃ x : Slots (B := B) Λ, ‖st x - u‖ ≤ ρ} ⊆
      ⋃ x : Slots (B := B) Λ, Metric.closedBall (st x) ρ := by
    rintro u ⟨x, hx⟩
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hx
  exact (Set.finite_iUnion fun x => (isCompact_closedBall (st x) ρ).finite_of_discrete).subset h1

/-- The bounds of a block may be enlarged; the slope counts only near the slots. -/
private lemma block_mono {V : Type} [Fintype V] {E : Env V} {site : V → Fin d → ℤ}
    {x₀ : Fin d → ℤ} {φ : ℕ → V → ℝ} {c m : ℕ} {Rs ρ : ℝ} {g g' : (Fin d → ℤ) → ℝ}
    {r₁ r₁' rs rs' : ℝ} (h : ProfileBlock E site x₀ φ c m Rs ρ g r₁ rs) (h0 : ∀ u, 0 ≤ g' u)
    (hg : ∀ u x, ‖site x - u‖ ≤ ρ → g u ≤ g' u) (h1 : r₁ ≤ r₁') (h2 : rs ≤ rs') :
    ProfileBlock E site x₀ φ c m Rs ρ g' r₁' rs' where
  unit := h.unit
  supp := h.supp
  nonneg := h0
  lip i hi u x y hx hy := (h.lip i hi u x y hx hy).trans
    (mul_le_mul_of_nonneg_left (hg u x hx) (by linarith [norm_nonneg (site x - site y)]))
  drift u x hx := (h.drift u x hx).trans (hg u x hx)
  path u x hx := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simpa using h0 u
    · exact (h.path u x hx).trans (hg u (x 0) (hx 0 hm))
  defect_l1 := h.defect_l1.trans h1
  defect_sup := by
    obtain ⟨s, hs, hsum⟩ := h.defect_sup
    exact ⟨s, hs, hsum.trans h2⟩

/-- The sum of a function on the slots in the ball of radius `2 R`. -/
private lemma sum_ball {Kb : ℝ}
    (hKb : ∀ (X : Finset (Fin d → ℤ)) (u : Fin d → ℤ) (R : ℝ), 1 ≤ R → (∀ v ∈ X, ‖v - u‖ ≤ R) →
      (X.card : ℝ) ≤ Kb * R ^ d) {x₀ : Fin d → ℤ} {R γ₀ : ℝ} (hR : 1 ≤ R) (h0 : 0 ≤ γ₀)
    {γ : Slots (B := B) Λ → ℝ} (h1 : ∀ x, γ x ≤ γ₀) (h2 : ∀ x, γ x ≠ 0 → ‖st x - x₀‖ ≤ 2 * R) :
    ∑ x, γ x ≤ Fintype.card B * (Kb * (2 * R) ^ d) * γ₀ := by
  have h3 : ∀ x : Slots (B := B) Λ, γ x ≤ if ‖st x - x₀‖ ≤ 2 * R then γ₀ else 0 := by
    intro x
    split_ifs with h
    · exact h1 x
    · by_contra h4
      exact h (h2 x (not_le.mp h4).ne')
  have h5 : ∑ x : Slots (B := B) Λ, (if ‖st x - x₀‖ ≤ 2 * R then γ₀ else 0) =
      Fintype.card B * (((Λ.filter fun v => ‖v - x₀‖ ≤ 2 * R).card : ℝ) * γ₀) := by
    rw [Fintype.sum_prod_type]
    have h6 : ∀ v : Λ, ∑ e : B, (if ‖st ((v, e) : Slots (B := B) Λ) - x₀‖ ≤ 2 * R then γ₀ else 0) =
        Fintype.card B * (if ‖v.val - x₀‖ ≤ 2 * R then γ₀ else 0) := by
      intro v
      have h7 : ∀ e : B, st ((v, e) : Slots (B := B) Λ) = v.val := fun e => rfl
      simp only [h7, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [h6]
    rw [← Finset.mul_sum, Finset.sum_coe_sort Λ fun v => if ‖v - x₀‖ ≤ 2 * R then γ₀ else 0,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h8 := hKb (Λ.filter fun v => ‖v - x₀‖ ≤ 2 * R) x₀ (2 * R) (by linarith)
    fun v hv => (Finset.mem_filter.mp hv).2
  calc ∑ x, γ x ≤ _ := Finset.sum_le_sum fun x _ => h3 x
    _ = _ := h5
    _ ≤ Fintype.card B * (Kb * (2 * R) ^ d * γ₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 h0) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The values between the starts of the rounds. -/
private lemma value_le {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {Q n m s : ℕ}
    {T ε₁ ε' R ρ γ₀ : ℝ} {Phi φ : ℕ → Slots (B := B) Λ → ℝ} {x₀ : Fin d → ℤ}
    {g G : ℕ → (Fin d → ℤ) → ℝ} {γ : ℕ → Slots (B := B) Λ → ℝ}
    (hF : Pieces.Feeds C a b w Q T ε₁ n m s Phi x₀ R ρ γ₀ g G γ) (hQ : 0 < Q)
    (hend : ∀ r ≤ m * n, φ (r * Q) = Phi r)
    (hin : ∀ r < m * n, ∀ j < Q, ∀ x, ∃ e, φ (r * Q + j) x ≤ Phi r (x.1, e) + ε') (hε : 0 ≤ ε')
    {i j : ℕ} (hi : i < m) (hj : j ≤ n * Q) {u : Fin d → ℤ} {x : Slots (B := B) Λ}
    (hx : ‖st x - u‖ ≤ ρ) : φ (i * n * Q + j) x ≤ G i u + ε' := by
  have hmn : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
  have h1 : (i + 1) * n = i * n + n := by ring
  rcases hj.lt_or_eq with hj | hj
  · have h2 : j / Q < n := (Nat.div_lt_iff_lt_mul hQ).mpr hj
    have h3 : i * n * Q + j = (i * n + j / Q) * Q + j % Q := by
      rw [add_mul, add_assoc, Nat.div_add_mod' j Q]
    have h5 : i * n + j / Q < (i + 1) * n := by rw [h1]; exact Nat.add_lt_add_left h2 _
    obtain ⟨e, he⟩ := hin (i * n + j / Q) (h5.trans_le hmn) (j % Q) (Nat.mod_lt _ hQ) x
    rw [h3]
    have h4 := hF.value i hi (i * n + j / Q) (Nat.le_add_right _ _) h5.le u (x.1, e) hx
    linarith
  · have h2 : i * n * Q + j = ((i + 1) * n) * Q := by rw [hj]; ring
    rw [h2, hend _ hmn]
    have h4 := hF.value i hi ((i + 1) * n) (Nat.mul_le_mul_right n (Nat.le_succ i)) le_rfl u x hx
    linarith

end blocks

/-! ### The trial potential -/

/-- The free potential of the periods after the first one, times `z`, is that of all periods. -/
private lemma later_shift (C : FiniteRangeCoupling d) {β z : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z)
    (hz1 : z ≤ 1) (y : Fin d → ℤ) :
    z * (Heat.later C β z β y + Heat.siteKernel C β y) = Heat.later C β z 0 y := by
  have h1 := Heat.later_summable C hβ hz hz1 le_rfl (by linarith) y
  have h2 : Heat.later C β z 0 y = z * Heat.siteKernel C β y + ∑' n : ℕ,
      z * (z ^ (n + 1) * Heat.siteKernel C (((n + 1 : ℕ) : ℝ) * β + β) y) := by
    unfold Heat.later
    rw [h1.tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr fun n => ?_
      have h3 : ((n + 1 + 1 : ℕ) : ℝ) * β + 0 = ((n + 1 : ℕ) : ℝ) * β + β := by push_cast; ring
      rw [h3, pow_succ z (n + 1)]
      ring
  rw [h2, tsum_mul_left, Heat.later]
  ring

private lemma normC_facts (C : FiniteRangeCoupling d) {β z : ℝ} (hβ : 1 ≤ β) (hz : 0 ≤ z) :
    0 ≤ normC C β z ∧ normC C β z ≤ 1 ∧
      Heat.smoothPart C β z (normC C β z) 0 0 = 1 - normC C β z := by
  have h1 := Heat.later_nonneg C hβ hz le_rfl (0 : Fin d → ℤ)
  have h2 := Pieces.one_le_twice C
  have h3 : 0 ≤ Heat.later C β z 0 0 / C.S_twice := div_nonneg h1 (by linarith)
  have h4 : normC C β z * (1 + Heat.later C β z 0 0 / C.S_twice) = 1 := by
    unfold normC
    rw [one_div, inv_mul_cancel₀ (by linarith)]
  have h5 : 0 ≤ normC C β z := by unfold normC; positivity
  refine ⟨h5, ?_, ?_⟩
  · unfold normC
    exact (div_le_one (by linarith)).mpr (by linarith)
  · unfold Heat.smoothPart
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith

section trial
variable {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}

/-- The trial potential: the smooth part at the time `0`, and the start slot. -/
private def trial (C : FiniteRangeCoupling d) (χ : (Fin d → ℤ) → ℝ) (β z : ℝ)
    (i₀ x : Slots (B := B) Λ) : ℝ :=
  χ (st x - st i₀) * Heat.smoothPart C β z (normC C β z) 0 (st x - st i₀) +
    if x = i₀ then normC C β z else 0

/-- At the time `0` the point part is the start slot. -/
private lemma point_start (C : FiniteRangeCoupling d) {χ : (Fin d → ℤ) → ℝ} (hχ : χ 0 = 1) (c : ℝ)
    (i₀ x : Slots (B := B) Λ) :
    χ (st x - st i₀) * Heat.pointPart C c 0 (st x - st i₀) + c * Pieces.slotDiff C i₀ x =
      if x = i₀ then c else 0 := by
  unfold Heat.pointPart Pieces.slotDiff
  rw [Heat.siteKernel_zero]
  by_cases h : st x = st i₀
  · rw [h, sub_self, hχ, if_pos rfl, if_pos rfl]
    by_cases h2 : x.2 = i₀.2
    · have h3 : x = i₀ := Prod.ext (Subtype.ext h) h2
      rw [if_pos h2, if_pos h3]
      ring
    · have h3 : x ≠ i₀ := fun h4 => h2 (by rw [h4])
      rw [if_neg h2, if_neg h3]
      ring
  · have h3 : x ≠ i₀ := fun h4 => h (by rw [h4])
    rw [if_neg (sub_ne_zero.mpr h), if_neg h, if_neg h3]
    ring

end trial

/-- A slot in the annulus, so that a bound on the annulus is not negative. -/
private lemma exists_far {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} (hd : 0 < d)
    (i₀ : Slots (B := B) Λ) {R : ℝ} (hR : 1 ≤ R) (hΛ : ∀ v, ‖v - st i₀‖ ≤ R → v ∈ Λ) :
    ∃ x : Slots (B := B) Λ, R / 4 ≤ ‖st x - st i₀‖ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set k : ℕ := ⌊R⌋₊ with hk
  have h1 : (k : ℝ) ≤ R := Nat.floor_le (by linarith)
  have h2 : R < k + 1 := Nat.lt_floor_add_one R
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.le_floor (by exact_mod_cast hR)
  have h4 : ‖(fun _ : Fin d => (k : ℤ))‖ = (k : ℝ) := by
    rw [pi_norm_const, ← Pieces.natAbs_norm, Int.natAbs_natCast]
  have h5 : st i₀ + (fun _ : Fin d => (k : ℤ)) ∈ Λ := hΛ _ (by rw [add_sub_cancel_left, h4]; exact h1)
  refine ⟨(⟨_, h5⟩, i₀.2), ?_⟩
  change R / 4 ≤ ‖st i₀ + (fun _ : Fin d => (k : ℤ)) - st i₀‖
  rw [add_sub_cancel_left, h4]
  linarith

/-- The defects of all slots during one block. -/
private lemma rate_sum {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {Kb : ℝ}
    (hKb : ∀ (X : Finset (Fin d → ℤ)) (u : Fin d → ℤ) (R : ℝ), 1 ≤ R → (∀ v ∈ X, ‖v - u‖ ≤ R) →
      (X.card : ℝ) ≤ Kb * R ^ d) {x₀ : Fin d → ℤ} {R T β A K p : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hK : Fintype.card B * (Kb * 2 ^ d) * A ≤ K)
    {γ : Slots (B := B) Λ → ℝ} (h1 : ∀ x, γ x ≤ A * (β⁻¹ * R ^ p))
    (h2 : ∀ x, γ x ≠ 0 → ‖st x - x₀‖ ≤ 2 * R) :
    T * ∑ x, γ x ≤ K * T * (β⁻¹ * R ^ ((d : ℝ) + p)) := by
  have hR0 : 0 < R := by linarith
  have hβi : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ
  have h3 := sum_ball hKb hR (mul_nonneg hA (mul_nonneg hβi (Real.rpow_nonneg hR0.le p))) h1 h2
  have h4 : R ^ d * R ^ p = R ^ ((d : ℝ) + p) := by
    rw [Real.rpow_add hR0, Real.rpow_natCast]
  calc T * ∑ x, γ x ≤ T * (Fintype.card B * (Kb * (2 * R) ^ d) * (A * (β⁻¹ * R ^ p))) :=
        mul_le_mul_of_nonneg_left h3 hT
    _ = Fintype.card B * (Kb * 2 ^ d) * A * (T * (β⁻¹ * (R ^ d * R ^ p))) := by rw [mul_pow]; ring
    _ = Fintype.card B * (Kb * 2 ^ d) * A * (T * (β⁻¹ * R ^ ((d : ℝ) + p))) := by rw [h4]
    _ ≤ K * (T * (β⁻¹ * R ^ ((d : ℝ) + p))) := mul_le_mul_of_nonneg_right hK
        (mul_nonneg hT (mul_nonneg hβi (Real.rpow_nonneg hR0.le _)))
    _ = _ := by ring

section trialFacts
variable {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {C : FiniteRangeCoupling d}
  {K₀ β z R ρ T : ℝ} {m n s : ℕ} {χ : (Fin d → ℤ) → ℝ} (hs : Pieces.Setting C K₀ β z R ρ T m χ)
include hs

private lemma cut_zero : χ 0 = 1 := hs.cut.one 0 (by rw [norm_zero]; linarith [hs.R1])

/-- The values and the support of the trial potential. -/
private lemma trial_facts (hsp : ∀ y, 0 ≤ Heat.smoothPart C β z (normC C β z) 0 y ∧
      Heat.smoothPart C β z (normC C β z) 0 y ≤ Heat.smoothPart C β z (normC C β z) 0 0)
    (i₀ : Slots (B := B) Λ) : (∀ x, 0 ≤ trial C χ β z i₀ x ∧ trial C χ β z i₀ x ≤ 1) ∧
      trial C χ β z i₀ i₀ = 1 ∧ ∀ x, trial C χ β z i₀ x ≠ 0 → ‖st x - st i₀‖ ≤ R := by
  obtain ⟨hc0, hc1, hctop⟩ := normC_facts C hs.β1 hs.z0
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hsp (st x - st i₀)
    rw [hctop] at h2
    have h3 := hs.cut.unit (st x - st i₀)
    have h4 := mul_nonneg h3.1 h1
    have h5 := mul_le_of_le_one_left h1 h3.2
    unfold trial
    split_ifs <;> constructor <;> linarith
  · unfold trial
    rw [sub_self, cut_zero hs, hctop, if_pos rfl]
    ring
  · by_contra h
    have h1 : x ≠ i₀ := fun h2 => h (by rw [h2, sub_self, norm_zero]; linarith [hs.R1])
    apply hx
    unfold trial
    rw [if_neg h1, hs.cut.zero _ (not_le.mp h).le]
    ring

/-- The two parts at the start of the period. -/
private lemma phi_start (i₀ x : Slots (B := B) Λ) :
    Pieces.smoothPhi C χ β z (normC C β z) T n (m * n) (st i₀) 0 x +
      Pieces.pointPhi C χ (normC C β z) T n (m * n) s i₀ 0 x = trial C χ β z i₀ x := by
  have h3 : Pieces.clock T n (m * n) 0 = 0 := by simp [Pieces.clock]
  unfold Pieces.smoothPhi Pieces.pointPhi Pieces.slotFactor trial
  rw [h3, if_pos (Nat.zero_le s), zero_mul, neg_zero, Real.exp_zero, mul_one,
    point_start C (cut_zero hs)]

/-- The two parts at the end of the period. -/
private lemma phi_end (hn : 0 < n) (hsn : s < m * n) (i₀ x : Slots (B := B) Λ) :
    z * (Pieces.smoothPhi C χ β z (normC C β z) T n (m * n) (st i₀) (m * n) x +
      Pieces.pointPhi C χ (normC C β z) T n (m * n) s i₀ (m * n) x) =
        trial C χ β z i₀ x - normC C β z * if x = i₀ then 1 else 0 := by
  have h3 := Pieces.clock_end hs hn (le_refl (m * n))
  unfold Pieces.smoothPhi Pieces.pointPhi Pieces.slotFactor trial
  rw [h3, if_neg (not_le.mpr hsn), zero_mul, add_zero]
  have h4 := later_shift C hs.β1 hs.z0 hs.z1 (st x - st i₀)
  have h5 : (if x = i₀ then normC C β z else 0) - normC C β z * (if x = i₀ then 1 else 0) = 0 := by
    split_ifs <;> ring
  rw [add_sub_assoc, h5, add_zero]
  unfold Heat.smoothPart Heat.pointPart
  rw [← h4]
  ring

/-- One error below all slopes and values that count. -/
private lemma exists_error (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) {ε : ℝ}
    (hε : 0 < ε) : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧
      ∀ i < m, ∀ (u : Fin d → ℤ) (x : Slots (B := B) Λ), ‖st x - u‖ ≤ ρ →
        (ε' ≤ Sums.smoothW β (u - x₀) ∧ ε' ≤ Sums.smoothG β (u - x₀)) ∧
          ε' ≤ pointSlope d ρ (i * T) (u - x₀) ∧ ε' ≤ pointValue d ρ (i * T) (u - x₀) := by
  obtain ⟨ε', hε', hεε, hlow⟩ := exists_low
    ((near_finite B Λ ρ).toFinset ×ˢ Finset.range m)
    (fun q => min (min (Sums.smoothW β (q.1 - x₀)) (Sums.smoothG β (q.1 - x₀)))
      (min (pointSlope d ρ (q.2 * T) (q.1 - x₀)) (pointValue d ρ (q.2 * T) (q.1 - x₀))))
    (fun q _ => lt_min (lt_min (Pieces.smoothW_pos hs.β1 _) (Pieces.smoothG_pos hs.β1 _))
      (lt_min (Pieces.pointSlope_pos hs.ρ1 (Pieces.block_nonneg hs _) _)
        (Pieces.pointValue_pos (Pieces.block_nonneg hs _) _))) hε
  refine ⟨ε', hε', hεε, fun i hi u x hx => ?_⟩
  have h1 := hlow (u, i) (Finset.mem_product.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr ⟨x, hx⟩, Finset.mem_range.mpr hi⟩)
  rwa [le_min_iff, le_min_iff, le_min_iff] at h1

end trialFacts

/-- The defects against a function that is small in the annulus. -/
private lemma rate_against {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    {C : FiniteRangeCoupling d} {i₀ : Slots (B := B) Λ} {R T γ₀ r : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hγ₀ : 0 ≤ γ₀) (hΛ : ∀ v, ‖v - st i₀‖ ≤ R → v ∈ Λ)
    (hr : T * ∑ x : Slots (B := B) Λ, Pieces.smoothRate C R γ₀ (st i₀) x ≤ r)
    {Ψ : Slots (B := B) Λ → ℝ} {Ψ₀ : ℝ} (hΨ : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1)
    (hΨ₀ : ∀ x, R / 4 ≤ ‖st x - st i₀‖ → Ψ x ≤ Ψ₀) :
    T * ∑ x, Pieces.smoothRate C R γ₀ (st i₀) x * Ψ x ≤ r * Ψ₀ := by
  obtain ⟨x₁, hx₁⟩ := exists_far (by have := C.hd; omega) i₀ hR hΛ
  have hΨ1 : 0 ≤ Ψ₀ := (hΨ x₁).1.trans (hΨ₀ x₁ hx₁)
  have h1 : ∑ x, Pieces.smoothRate C R γ₀ (st i₀) x * Ψ x ≤
      (∑ x : Slots (B := B) Λ, Pieces.smoothRate C R γ₀ (st i₀) x) * Ψ₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold Pieces.smoothRate
    split_ifs with h2
    · exact mul_le_mul_of_nonneg_left (hΨ₀ x h2.1) hγ₀
    · rw [zero_mul, zero_mul]
  calc _ ≤ T * ((∑ x : Slots (B := B) Λ, Pieces.smoothRate C R γ₀ (st i₀) x) * Ψ₀) :=
        mul_le_mul_of_nonneg_left h1 hT
    _ = (T * ∑ x : Slots (B := B) Λ, Pieces.smoothRate C R γ₀ (st i₀) x) * Ψ₀ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hΨ1

section assembly
variable {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {C : FiniteRangeCoupling d}

/-- The two interpolated parts satisfy all claims on the profile. -/
private lemma profile_of_feeds {K₀ β z R ρ T : ℝ} {m n s : ℕ} {χ : (Fin d → ℤ) → ℝ}
    (hs : Pieces.Setting C K₀ β z R ρ T m χ) (hn : 0 < n) (hsn : s < m * n)
    {Q : ℕ} (hQ : 0 < Q) {i₀ : Slots (B := B) Λ} (hΛ : ∀ v, ‖v - st i₀‖ ≤ R + 3 * C.range → v ∈ Λ)
    {A A' L L' K Kb ε ε' ε₁ : ℝ} (hL : 1 ≤ L) (hL' : 1 ≤ L') (hLK : 2 * L ≤ K) (hLK' : 2 * L' ≤ K)
    (hA0 : 0 ≤ A) (hAK : A ≤ K) (hAK' : A' ^ 2 ≤ K)
    (hKA : (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A ≤ K)
    (hKA' : (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A' ^ 2 ≤ K)
    (hKb : ∀ (X : Finset (Fin d → ℤ)) (u : Fin d → ℤ) (R : ℝ), 1 ≤ R → (∀ v ∈ X, ‖v - u‖ ≤ R) →
      (X.card : ℝ) ≤ Kb * R ^ d) (hε' : 0 < ε') (hεε : ε' ≤ ε)
    (hnear : ∀ i < m, ∀ (u : Fin d → ℤ) (x : Slots (B := B) Λ), ‖st x - u‖ ≤ ρ →
        (ε' ≤ Sums.smoothW β (u - st i₀) ∧ ε' ≤ Sums.smoothG β (u - st i₀)) ∧
          ε' ≤ pointSlope d ρ (i * T) (u - st i₀) ∧ ε' ≤ pointValue d ρ (i * T) (u - st i₀))
    {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {E : Env (Slots (B := B) Λ)}
    (hF : Pieces.Feeds C a b w Q T ε₁ n m s
      (Pieces.smoothPhi C χ β z (normC C β z) T n (m * n) (st i₀)) (st i₀) R ρ
      (A * (β⁻¹ * R ^ (-(d : ℝ)))) (fun _ u => L * Sums.smoothW β (u - st i₀))
      (fun _ u => L * Sums.smoothG β (u - st i₀))
      (fun _ => Pieces.smoothRate C R (A * (β⁻¹ * R ^ (-(d : ℝ)))) (st i₀)))
    (hF' : Pieces.Feeds C a b w Q T ε₁ n m s
      (Pieces.pointPhi C χ (normC C β z) T n (m * n) s i₀) (st i₀) R ρ
      (A' ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ)))))
      (fun i u => L' * pointSlope d ρ (i * T) (u - st i₀))
      (fun i u => L' * pointValue d ρ (i * T) (u - st i₀))
      (Pieces.pointRate C A' R T (A' ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) (st i₀)))
    {φ ψ : ℕ → Slots (B := B) Λ → ℝ}
    (hφend : ∀ r ≤ m * n, φ (r * Q) =
      Pieces.smoothPhi C χ β z (normC C β z) T n (m * n) (st i₀) r)
    (hφin : ∀ r < m * n, ∀ j < Q, ∀ x, ∃ e : B, φ (r * Q + j) x ≤
      Pieces.smoothPhi C χ β z (normC C β z) T n (m * n) (st i₀) r (x.1, e) + ε')
    (hφsum : ∀ i < m, ∀ Ψ : Slots (B := B) Λ → ℝ, (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) →
      ∑ j ∈ Finset.range (n * Q), ∑ x, |E.defect φ (i * n * Q + j) x| * Ψ x ≤
        T * ∑ x, Pieces.smoothRate C R (A * (β⁻¹ * R ^ (-(d : ℝ)))) (st i₀) x * Ψ x + ε')
    (hφblock : ∀ i < m, ProfileBlock E st (st i₀) φ (i * n * Q) (n * Q) (R + C.range) ρ
      (fun u => L * Sums.smoothW β (u - st i₀) + ε')
      (T * ∑ x : Slots (B := B) Λ, Pieces.smoothRate C R (A * (β⁻¹ * R ^ (-(d : ℝ)))) (st i₀) x + ε')
      (T * (A * (β⁻¹ * R ^ (-(d : ℝ)))) + ε'))
    (hψend : ∀ r ≤ m * n, ψ (r * Q) = Pieces.pointPhi C χ (normC C β z) T n (m * n) s i₀ r)
    (hψin : ∀ r < m * n, ∀ j < Q, ∀ x, ∃ e : B, ψ (r * Q + j) x ≤
      Pieces.pointPhi C χ (normC C β z) T n (m * n) s i₀ r (x.1, e) + ε')
    (hψblock : ∀ i < m, ProfileBlock E st (st i₀) ψ (i * n * Q) (n * Q) (R + C.range) ρ
      (fun u => L' * pointSlope d ρ (i * T) (u - st i₀) + ε')
      (T * ∑ x : Slots (B := B) Λ, Pieces.pointRate C A' R T
        (A' ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) (st i₀) i x + ε')
      (T * (A' ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) + ε')) :
    IsProfile C E i₀ K β z R ρ T ε m n Q (trial C χ β z i₀) φ ψ := by
  have hR1 := hs.R1
  have hrA : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  have hT0 : 0 < T := by linarith [hs.T1]
  have hβ0 : 0 < β := by linarith [hs.β1]
  have hR0 : 0 < R := by linarith
  have hβi : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ0.le
  have hK0 : 0 ≤ K := by linarith
  have hP : ∀ p : ℝ, 0 ≤ T * (β⁻¹ * R ^ p) := fun p =>
    mul_nonneg hT0.le (mul_nonneg hβi (Real.rpow_nonneg hR0.le _))
  have hwide : ∀ v : ℝ, v ≤ R + C.range → v ≤ 2 * R := fun v hv => by linarith [hs.range4]
  have hsum : ∀ i : ℕ, T * ∑ x : Slots (B := B) Λ,
      Pieces.smoothRate C R (A * (β⁻¹ * R ^ (-(d : ℝ)))) (st i₀) x ≤ K * T * β⁻¹ := by
    intro i
    have h1 := rate_sum hKb hR1 hT0.le hβ0.le hA0 hKA (fun x => (hF.rate i x).2)
      (fun x hx => hwide _ (hF.where_rate i x hx))
    rwa [add_neg_cancel, Real.rpow_zero, mul_one] at h1
  have hsum' : ∀ i : ℕ, T * ∑ x : Slots (B := B) Λ, Pieces.pointRate C A' R T
      (A' ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) (st i₀) i x ≤ K * T * (β⁻¹ * R ^ (-(d : ℝ))) := by
    intro i
    have h1 := rate_sum hKb hR1 hT0.le hβ0.le (sq_nonneg A') hKA' (fun x => (hF'.rate i x).2)
      (fun x hx => hwide _ (hF'.where_rate i x hx))
    rwa [show (d : ℝ) + -(2 * (d : ℝ)) = -(d : ℝ) by ring] at h1
  have hsup : ∀ {q p : ℝ}, q ≤ K → T * (q * (β⁻¹ * R ^ p)) + ε' ≤ K * T * (β⁻¹ * R ^ p) + ε := by
    intro q p hq
    have h1 := mul_le_mul_of_nonneg_right hq (hP p)
    have h2 : T * (q * (β⁻¹ * R ^ p)) = q * (T * (β⁻¹ * R ^ p)) := by ring
    have h3 : K * T * (β⁻¹ * R ^ p) = K * (T * (β⁻¹ * R ^ p)) := by ring
    rw [h2, h3]
    exact add_le_add h1 hεε
  -- a slope or value, and the error, with the final constant
  have hdouble : ∀ {l v : ℝ}, 1 ≤ l → 2 * l ≤ K → ε' ≤ v → l * v + ε' ≤ K * v := by
    intro l v h1 h2 h3
    have hv : 0 ≤ v := hε'.le.trans h3
    have h4 := mul_le_mul_of_nonneg_right h1 hv
    have h5 := mul_le_mul_of_nonneg_right h2 hv
    linarith
  refine ⟨fun x => ?_, fun x => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi Ψ Ψ₀ hΨ hΨ₀ => ?_,
    fun i hi j hj u x hx => ?_, fun i hi j hj u x hx => ?_⟩
  · have h1 := hφend 0 (Nat.zero_le _)
    have h2 := hψend 0 (Nat.zero_le _)
    rw [zero_mul] at h1 h2
    rw [h1, h2]
    exact phi_start hs i₀ x
  · rw [hφend (m * n) le_rfl, hψend (m * n) le_rfl]
    exact phi_end hs hn hsn i₀ x
  · exact block_mono (hφblock i hi)
      (fun u => mul_nonneg hK0 (Pieces.smoothW_pos hs.β1 _).le)
      (fun u x hx => hdouble hL hLK (hnear i hi u x hx).1.1) (add_le_add (hsum i) hεε) (hsup hAK)
  · exact block_mono (hψblock i hi)
      (fun u => mul_nonneg hK0 (Pieces.pointSlope_pos hs.ρ1 (Pieces.block_nonneg hs _) _).le)
      (fun u x hx => hdouble hL' hLK' (hnear i hi u x hx).2.1) (add_le_add (hsum' i) hεε) (hsup hAK')
  · exact (hφsum i hi Ψ hΨ).trans (add_le_add (rate_against hR1 hT0.le
      ((hF.rate i i₀).1.trans (hF.rate i i₀).2) (fun v hv => hΛ v (by linarith)) (hsum i) hΨ hΨ₀) hεε)
  · exact (value_le hF hQ hφend hφin hε'.le hi hj hx).trans
      (hdouble hL hLK (hnear i hi u x hx).1.2)
  · exact (value_le hF' hQ hψend hψin hε'.le hi hj hx).trans
      (hdouble hL' hLK' (hnear i hi u x hx).2.2)

end assembly

/-- **The profile exists** on every fine mesh, for every place `s` of the seam. A period of the length
`β` has `m` blocks of the length `T`, a block has `n` rounds. -/
theorem exists_profile (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B]
    (hB : Fintype.card B = C.S_twice) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (β z R ρ T : ℝ) (m : ℕ),
      K ≤ β → 0 ≤ z → z ≤ 1 → β ≤ R → 1 ≤ T → m * T = β → T ≤ ρ → 2 * C.range ≤ ρ → ρ ^ 2 ≤ β →
      ∀ (Λ D : Finset (Fin d → ℤ)) (i₀ : Slots (B := B) Λ),
        (∀ v, ‖v - st i₀‖ ≤ R + 3 * C.range → v ∈ D) → D ⊆ Λ →
        ∃ h : Slots (B := B) Λ → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ h i₀ = 1 ∧
          (∀ x, h x ≠ 0 → ‖st x - st i₀‖ ≤ R) ∧
          ∀ (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (Q m₀ : ℕ), Round C a b w σ Q m₀ →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : ℕ) (E : Env (Slots (B := B) Λ)),
            s < m * n → E.I = Pattern.inside B Λ D →
            Follows E a b w σ Q (m * n) s (m * n) (C.wSite * T / n) →
            ∃ φ ψ : ℕ → Slots (B := B) Λ → ℝ, IsProfile C E i₀ K β z R ρ T ε m n Q h φ ψ := by
  obtain ⟨K₀, -, hcut⟩ := exists_cutoff d
  obtain ⟨_, _, hspace⟩ := Heat.smooth_space C K₀
  obtain ⟨A, L, hA, hL, hsmooth⟩ := Pieces.smooth_feeds C K₀
  obtain ⟨A', L', hA', hL', hpoint⟩ := Pieces.point_feeds C K₀
  obtain ⟨Kb, hKb0, hKb⟩ := ball_card d
  obtain ⟨K, hLK, hLK', hAK, hAK', hKA, hKA'⟩ : ∃ K : ℝ, 2 * L ≤ K ∧ 2 * L' ≤ K ∧ A ≤ K ∧
      A' ^ 2 ≤ K ∧ (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A ≤ K ∧
        (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A' ^ 2 ≤ K := by
    have h1 : 0 ≤ (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A := by positivity
    have h2 : 0 ≤ (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A' ^ 2 := by positivity
    have h3 := sq_nonneg A'
    refine ⟨2 * L + 2 * L' + A + A' ^ 2 + (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A +
      (Fintype.card B : ℝ) * (Kb * 2 ^ d) * A' ^ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, by linarith, ?_⟩
  intro β z R ρ T m hKβ hz hz1 hβR hT hmT hTρ hrρ hρβ Λ D i₀ hD hDΛ
  have hβ1 : 1 ≤ β := by linarith
  obtain ⟨χ, hχ1, hχ2, hχ3, hχ4, hχ5⟩ := hcut R (hβ1.trans hβR)
  have hs : Pieces.Setting C K₀ β z R ρ T m χ :=
    ⟨hβ1, hz, hz1, hβR, hT, hmT, hTρ, hrρ, hρβ, ⟨hχ1, hχ2, hχ3, hχ4, hχ5⟩⟩
  have hrA : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  have hΛ : ∀ v, ‖v - st i₀‖ ≤ R + 3 * C.range → v ∈ Λ := fun v hv => hDΛ (hD v hv)
  obtain ⟨hc0, hc1, hctop⟩ := normC_facts C hβ1 hz
  obtain ⟨hh1, hh2, hh3⟩ := trial_facts hs (fun y => by
    have h1 := hspace β z (normC C β z) R χ hβ1 hz hz1 hc0 hc1 hβR hs.range4 hs.cut 0 le_rfl
      (by linarith) y
    exact ⟨h1.1, h1.2.1⟩) i₀
  refine ⟨trial C χ β z i₀, hh1, hh2, hh3, ?_⟩
  intro a b w σ Q m₀ hr ε hε
  have hT0 : 0 < T := by linarith
  have hβ0 : 0 < β := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨ε', hε', hεε, hnear⟩ := exists_error hs B Λ (st i₀) hε
  obtain ⟨ε₁, hε₁, hinter⟩ := exists_interpolation C D a b w σ Q m₀ hr T hT0 ε' hε'
  have hκ : 0 ≤ (A' + (C.spin * C.wSite) ^ 2) * T := mul_nonneg (by positivity) hT0.le
  have hAT : 0 ≤ A * T := mul_nonneg (by linarith) hT0.le
  have hlarge := (tendsto_const_div_atTop_nhds_zero_nat
    (A * T + (A' + (C.spin * C.wSite) ^ 2) * T)).eventually_le_const hε₁
  filter_upwards [hinter, hlarge, Filter.eventually_gt_atTop 0] with n hn hnε hn0
  intro s E hsn hEI hfol
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  rw [add_div] at hnε
  have hF := hsmooth β z (normC C β z) R ρ T m χ hs hc0 hc1 (by rw [hctop]; linarith) B hB Λ a b w σ
    Q m₀ hr (st i₀) hΛ n s ε₁ hn0 (by
      rw [← mul_div_assoc]; linarith [div_nonneg hκ hnr.le])
  have hF' := hpoint β z (normC C β z) R ρ T m χ hs hc0 hc1 B hB Λ a b w σ Q m₀ hr i₀ hΛ n s ε₁ hn0
    (by rw [← mul_div_assoc]; linarith [div_nonneg hAT hnr.le])
  obtain ⟨φ, hφend, hφin, hφsum, hφblock⟩ := hn m s E hsn hEI hfol _ _ _ _ _ _ _ hF.unit hF.supp
    hF.slope hF.rate hF.lip hF.drift hF.small hF.step
  obtain ⟨ψ, hψend, hψin, -, hψblock⟩ := hn m s E hsn hEI hfol _ _ _ _ _ _ _ hF'.unit hF'.supp
    hF'.slope hF'.rate hF'.lip hF'.drift hF'.small hF'.step
  exact ⟨φ, ψ, profile_of_feeds hs hn0 hsn hr.pos hΛ hL hL' hLK hLK' (by linarith) hAK hAK' hKA hKA'
    hKb hε' hεε hnear hF hF' hφend hφin hφsum hφblock hψend hψin hψblock⟩

end HeisenbergDyson
