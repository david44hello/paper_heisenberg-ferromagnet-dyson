-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.StrandFacts
public import HeisenbergDyson.Tree
public import HeisenbergDyson.BlockPairing
public import HeisenbergDyson.Oscillation

@[expose] public section

/-!
# The deviation over one block of a good picture

For one block: the total mass, the maximum and the square norm of the deviation, its pairing with a
slowly varying function, and its pairing with a test function on a good slice of the next block. The
right sides are sums over the exposed strands at the start of the block.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

section General
variable {V : Type} [Fintype V] {E : Env V} {site : V → Fin d → ℤ} {x₀ : Fin d → ℤ}
  {rA Q n r₀ A M N n' : ℕ} {S R₁ Rlone D κ Rs ρ : ℝ} {φ : ℕ → V → ℝ} {g : (Fin d → ℤ) → ℝ}
  {r₁ rs : ℝ}

/-- What is assumed about the block in all statements below. -/
structure BlockSetting (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (rA Q n r₀ A M N : ℕ)
    (S R₁ Rlone D κ Rs ρ : ℝ) (φ : ℕ → V → ℝ) (g : (Fin d → ℤ) → ℝ) (r₁ rs : ℝ) : Prop where
  window : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D
  tame : Tame E site rA Q N κ
  profile : ProfileBlock E site x₀ φ (r₀ * Q) (n * Q) Rs ρ g r₁ rs
  one_le : 1 ≤ rA
  pos : 0 < Q
  small : κ ≤ 1 / 8
  fits : r₀ + 2 * n ≤ N
  radius : rA * ((A : ℝ) + 1) ≤ ρ
  large : Rs + rA * (A + 1) ≤ S

variable (h : BlockSetting E site x₀ rA Q n r₀ A M N S R₁ Rlone D κ Rs ρ φ g r₁ rs)
include h

lemma BlockSetting.vanish (l : ℕ) (x : V) (hx : x ∉ E.I) : φ l x = 0 := by
  by_contra h0
  apply hx
  apply h.window.inner
  have h1 := h.profile.supp l x h0
  have h2 := h.large
  have h3 := h.window.radius_nonneg
  have h4 : (0 : ℝ) ≤ rA * (A + 1) := by positivity
  linarith

/-- The sources of the block, read in the next block. -/
theorem BlockSetting.carried (hmn : n * Q ≤ n') : E.T (r₀ * Q + n * Q) (n' - n * Q) *ᵥ
    E.dev φ (r₀ * Q) (n * Q) = (∑ α ∈ region E site x₀ (r₀ * Q) S, E.mass φ (r₀ * Q) (n * Q) n' α) +
      E.rest φ (r₀ * Q) (n * Q) n' := by
  rw [E.carried_dev φ h.vanish (r₀ * Q) hmn]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro α _ hα
  exact h.window.mass_outside h.tame h.profile.supp h.one_le h.large n' hα

lemma BlockSetting.dev_eq : E.dev φ (r₀ * Q) (n * Q) =
    (∑ α ∈ region E site x₀ (r₀ * Q) S, E.mass φ (r₀ * Q) (n * Q) (n * Q) α) +
      E.rest φ (r₀ * Q) (n * Q) (n * Q) := by
  have h1 := h.carried le_rfl
  rwa [Nat.sub_self, E.T_zero, Matrix.one_mulVec] at h1

/-- The bound for the total variation of the sources of the strand `α`. -/
def tvb (rA A : ℕ) (g : (Fin d → ℤ) → ℝ) (u : Fin d → ℤ) : ℝ := A * (1 + rA) * g u

omit h in
lemma tvb_nonneg (hg : ∀ u, 0 ≤ g u) (u : Fin d → ℤ) : 0 ≤ tvb rA A g u :=
  mul_nonneg (by positivity) (hg u)

/-- **Total mass of the deviation.** -/
theorem BlockSetting.l1 : ∑ x, |E.dev φ (r₀ * Q) (n * Q) x| ≤
    ∑ α ∈ region E site x₀ (r₀ * Q) S, tvb rA A g (site α) + r₁ := by
  rw [h.dev_eq]
  calc _ ≤ ∑ x, (∑ α ∈ region E site x₀ (r₀ * Q) S, |E.mass φ (r₀ * Q) (n * Q) (n * Q) α x| +
        |E.rest φ (r₀ * Q) (n * Q) (n * Q) x|) := by
        apply Finset.sum_le_sum
        intro x _
        rw [Pi.add_apply, Finset.sum_apply]
        exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ = ∑ α ∈ region E site x₀ (r₀ * Q) S, ∑ x, |E.mass φ (r₀ * Q) (n * Q) (n * Q) α x| +
        ∑ x, |E.rest φ (r₀ * Q) (n * Q) (n * Q) x| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun α hα =>
        strand_abs h.window h.tame h.profile h.radius hα _)
        ((E.rest_abs _ _ _).trans h.profile.defect_l1)

omit h in
lemma near_split (α : V) (x : V) (R : ℝ) (f : V → ℝ) :
    (if ‖site x - site α‖ ≤ R then 0 else |f x|) = if R < ‖site x - site α‖ then |f x| else 0 := by
  by_cases hx : ‖site x - site α‖ ≤ R
  · rw [if_pos hx, if_neg (not_lt.mpr hx)]
  · rw [if_neg hx, if_pos (not_le.mp hx)]

/-- **Maximum of the deviation.** -/
theorem BlockSetting.sup (hM : 2 * ((rA : ℝ) * M) ≤ R₁) {gm : ℝ}
    (hgm : ∀ α ∈ region E site x₀ (r₀ * Q) S, tvb rA A g (site α) ≤ gm) (hgm0 : 0 ≤ gm) (x : V) :
    |E.dev φ (r₀ * Q) (n * Q) x| ≤ 2 * d * gm +
      leak d A M n κ * ∑ α ∈ region E site x₀ (r₀ * Q) S, tvb rA A g (site α) + rs := by
  rw [h.dev_eq, Pi.add_apply, Finset.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ α ∈ region E site x₀ (r₀ * Q) S, |E.mass φ (r₀ * Q) (n * Q) (n * Q) α x| ≤
        (if ‖site α - site x‖ ≤ (rA : ℝ) * M then gm else 0) +
          leak d A M n κ * tvb rA A g (site α) := by
      intro α hα
      have h2 : 0 ≤ leak d A M n κ * tvb rA A g (site α) :=
        mul_nonneg (leak_nonneg _ _ _ _ _) (tvb_nonneg h.profile.nonneg _)
      split_ifs with hx
      · have h1 := (Finset.single_le_sum (f := fun y => |E.mass φ (r₀ * Q) (n * Q) (n * Q) α y|)
          (fun y _ => abs_nonneg _) (Finset.mem_univ x)).trans
            (strand_abs h.window h.tame h.profile h.radius hα (n * Q))
        have h3 := hgm α hα
        unfold tvb at h3 h2 ⊢
        linarith
      · have h1 := strand_far (n' := n * Q) h.window h.tame h.one_le h.pos h.small h.fits h.profile
          h.radius le_rfl (by nlinarith) hα
        have h3 := (Finset.single_le_sum (f := fun y => if (rA : ℝ) * M < ‖site y - site α‖ then
          |E.mass φ (r₀ * Q) (n * Q) (n * Q) α y| else 0) (fun y _ => by
            split_ifs
            exacts [abs_nonneg _, le_rfl]) (Finset.mem_univ x)).trans h1
        rw [norm_sub_rev] at hx
        simp only [if_pos (not_le.mp hx)] at h3
        rw [zero_add]
        exact h3
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ hgm0
    exact_mod_cast region_overlap h.window hM (site x)
  · obtain ⟨s, hs, hsum⟩ := h.profile.defect_sup
    exact (E.rest_sup _ _ _ s hs x).trans hsum

/-- **Square norm of the deviation.** -/
theorem BlockSetting.square (hM : 2 * ((rA : ℝ) * M) ≤ R₁) : sqn (E.dev φ (r₀ * Q) (n * Q)) ≤
    8 * d * ∑ α ∈ region E site x₀ (r₀ * Q) S, tvb rA A g (site α) ^ 2 +
      4 * (leak d A M n κ * ∑ α ∈ region E site x₀ (r₀ * Q) S, tvb rA A g (site α)) ^ 2 +
        2 * (rs * r₁) := by
  rw [h.dev_eq]
  refine (sqn_add_le _ _).trans ?_
  have h1 := sqn_masses (region E site x₀ (r₀ * Q) S)
    (fun α x => ‖site x - site α‖ ≤ (rA : ℝ) * M)
    (fun α => E.mass φ (r₀ * Q) (n * Q) (n * Q) α) (fun α => tvb rA A g (site α))
    (fun α => leak d A M n κ * tvb rA A g (site α)) (D₀ := 2 * d)
    (fun x => by
      have h2 := region_overlap h.window hM (site x)
      simpa only [norm_sub_rev] using h2)
    (fun α hα => strand_abs h.window h.tame h.profile h.radius hα _)
    (fun α hα => by
      simp only [near_split]
      exact strand_far (n' := n * Q) h.window h.tame h.one_le h.pos h.small h.fits h.profile
        h.radius le_rfl (by nlinarith) hα)
  rw [← Finset.mul_sum] at h1
  have h3 : (∑ α ∈ region E site x₀ (r₀ * Q) S, E.mass φ (r₀ * Q) (n * Q) (n * Q) α) =
      fun x => ∑ α ∈ region E site x₀ (r₀ * Q) S, E.mass φ (r₀ * Q) (n * Q) (n * Q) α x := by
    funext x
    rw [Finset.sum_apply]
  obtain ⟨s, hs, hsum⟩ := h.profile.defect_sup
  have h4 : sqn (E.rest φ (r₀ * Q) (n * Q) (n * Q)) ≤ rs * r₁ := by
    have h5 : ∀ x, |E.rest φ (r₀ * Q) (n * Q) (n * Q) x| ≤ rs := fun x =>
      (E.rest_sup _ _ _ s hs x).trans hsum
    refine (sqn_le_sup_mul_l1 h5).trans ?_
    exact mul_le_mul_of_nonneg_left ((E.rest_abs _ _ _).trans h.profile.defect_l1)
      ((abs_nonneg _).trans (h5 (E.a 0)))
  rw [h3]
  push_cast at h1
  linarith

/-- **Pairing with a slowly varying function** `b`, which differs near the strand `α` by at most
`gb (site α)` from `b₀ α`. On the sources of the diffuse part it is bounded by `br`. -/
theorem BlockSetting.against (hφI : ∀ l, φ l (E.a l) ≠ φ l (E.b l) → E.a l ∈ E.I ∧ E.b l ∈ E.I)
    {η : ℝ} (hη : 3 + D + leak d A M n κ * (A * (1 + rA)) ≤ η * (A * (1 + rA))) (b : V → ℝ)
    (b₀ : V → ℝ) (gb : (Fin d → ℤ) → ℝ) (hb : ∀ x, |b x| ≤ 1) (hb₀ : ∀ α, |b₀ α| ≤ 1)
    (hgb : ∀ u, 0 ≤ gb u) (hnear : ∀ α ∈ region E site x₀ (r₀ * Q) S, ∀ x,
      ‖site x - site α‖ ≤ (rA : ℝ) * M → |b x - b₀ α| ≤ gb (site α)) {rb : ℝ}
    (hrest : |∑ x, E.rest φ (r₀ * Q) (n * Q) (n * Q) x * b x| ≤ rb) :
    |∑ x, E.dev φ (r₀ * Q) (n * Q) x * b x| ≤ ∑ α ∈ region E site x₀ (r₀ * Q) S,
      tvb rA A g (site α) * (theta E site (r₀ * Q) Rlone η α * |b₀ α| + gb (site α) +
        2 * leak d A M n κ) + rb := by
  rw [h.dev_eq]
  simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ hrest)
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  refine (mass_against (fun x => ‖site x - site α‖ ≤ (rA : ℝ) * M) _ b hb (hb₀ α) (hgb _)
    (hnear α hα) (strand_abs h.window h.tame h.profile h.radius hα _)
    (strand_net (n' := n * Q) h.window h.tame h.one_le h.pos h.small h.fits h.profile h.radius hφI
      hη le_rfl (by nlinarith) hα)
    (tail := leak d A M n κ * tvb rA A g (site α)) (by
      simp only [near_split]
      exact strand_far (n' := n * Q) h.window h.tame h.one_le h.pos h.small h.fits h.profile
        h.radius le_rfl (by nlinarith) hα)).trans (le_of_eq ?_)
  unfold tvb
  ring

/-- The defects lie in the region. -/
lemma BlockSetting.defect_zero (hS : Rs + rA ≤ S) :
    ∀ l y, S < ‖site y - x₀‖ → E.defect φ l y = 0 := by
  intro l y hy
  have h0 : ∀ l' z, ‖site z - site y‖ ≤ rA → φ l' z = 0 := by
    intro l' z hz
    by_contra hne
    have h1 := h.profile.supp l' z hne
    have h2 : site y - x₀ = -(site z - site y) + (site z - x₀) := by abel
    rw [h2] at hy
    have h3 := norm_add_le (-(site z - site y)) (site z - x₀)
    rw [norm_neg] at h3
    linarith
  have hself : φ l y = 0 := h0 l y (by rw [sub_self, norm_zero]; exact Nat.cast_nonneg _)
  have hself' : φ (l + 1) y = 0 := h0 (l + 1) y (by rw [sub_self, norm_zero]; exact Nat.cast_nonneg _)
  have hswap : φ l (Equiv.swap (E.a l) (E.b l) y) = 0 := by
    apply h0
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, norm_sub_rev]; exact h.tame.step l
    · rw [h2]; exact h.tame.step l
    · rw [sub_self, norm_zero]; exact Nat.cast_nonneg _
  unfold Env.defect Source.freeLayer
  rw [hself, hself', hswap]
  ring

/-- **The diffuse part stays local.** `Ψ` is a weight on the end points, `ψ` bounds it near the
places where the defects are. -/
theorem BlockSetting.rest_local (hmn : n * Q ≤ n') (hn' : n' ≤ 2 * n * Q) (hS : Rs + rA ≤ S)
    (Ψ ψ : V → ℝ) (hΨ : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) (hψ : ∀ x y, ‖site x - site y‖ ≤ (rA : ℝ) * M →
      Ψ x ≤ ψ y) (hψ0 : ∀ y, 0 ≤ ψ y) :
    ∑ x, |E.rest φ (r₀ * Q) (n * Q) n' x| * Ψ x ≤ ∑ i ∈ Finset.range (n * Q), ∑ y,
      |E.defect φ (r₀ * Q + i) y| * (ψ y + leak d A M n κ) := by
  have hdefect := h.defect_zero hS
  calc ∑ x, |E.rest φ (r₀ * Q) (n * Q) n' x| * Ψ x
      ≤ ∑ x, ∑ i ∈ Finset.range (n * Q), ∑ y, E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y *
          |E.cut (r₀ * Q + i + 1) (E.defect φ (r₀ * Q + i)) y| * Ψ x := by
        apply Finset.sum_le_sum
        intro x _
        rw [Env.rest, Finset.sum_apply]
        simp only [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (hΨ x).1
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg ((E.T_sub _ _).nonneg x y)]
    _ = ∑ i ∈ Finset.range (n * Q), ∑ y, |E.cut (r₀ * Q + i + 1) (E.defect φ (r₀ * Q + i)) y| *
          ∑ x, E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y * Ψ x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have him := Finset.mem_range.mp hi
        apply Finset.sum_le_sum
        intro y _
        by_cases hy0 : E.cut (r₀ * Q + i + 1) (E.defect φ (r₀ * Q + i)) y = 0
        · rw [hy0, abs_zero, zero_mul]
          exact mul_nonneg (abs_nonneg _) (add_nonneg (hψ0 y) (leak_nonneg _ _ _ _ _))
        · have hyH : y ∈ E.H (r₀ * Q + i + 1) := by
            by_contra hne
            exact hy0 (if_neg fun h1 => hne h1.1)
          have hyS : ‖site y - x₀‖ ≤ S := by
            by_contra hne
            apply hy0
            unfold Env.cut
            rw [hdefect _ _ (not_le.mp hne)]
            split_ifs <;> rfl
          have hfew := h.window.few (site y) hyS
          have hfew' : Few E site (r₀ * Q) n' R₁ A (site y) := by
            refine ⟨hfew.1, fun o ho j hj hv => ?_⟩
            refine le_trans ?_ (hfew.2 o ho j (hj.trans hn') hv)
            unfold Env.marks
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn'))
          have hwalk := walk_near E site h.one_le h.pos h.small h.tame (r₀ := r₀) (n' := 2 * n)
            (n := n') (A := A) (M := M) hn' h.fits h.window.room hfew' h.window.le
            (fun x hx => h.window.inner x (by
              have h3 : site x - x₀ = (site x - site y) + (site y - x₀) := by abel
              rw [h3]
              exact (norm_add_le _ _).trans (by linarith)))
            (j := i + 1) (by omega) (y := y) hyH
            (by rw [sub_self, norm_zero]; positivity)
          have hleak : Real.exp (4 * d * A + 8 * (κ * ((2 * n : ℕ) + 1)) + A + 1 - M) =
              leak d A M n κ := by unfold leak; push_cast; rfl
          rw [hleak] at hwalk
          have hT := E.T_sub (r₀ * Q + i + 1) (n' - (i + 1))
          have hcol := hT.col y
          have hsum : ∑ x, E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y * Ψ x ≤
              ψ y + leak d A M n κ := by
            calc _ ≤ ∑ x, (E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y * ψ y +
                  if (rA : ℝ) * M < ‖site x - site y‖ then
                    E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y else 0) := by
                  apply Finset.sum_le_sum
                  intro x _
                  have h0 := hT.nonneg x y
                  split_ifs with hx
                  · have h1 := mul_le_of_le_one_right h0 (hΨ x).2
                    have h2 := mul_nonneg h0 (hψ0 y)
                    linarith
                  · rw [add_zero]
                    exact mul_le_mul_of_nonneg_left (hψ x y (not_lt.mp hx)) h0
              _ = (∑ x, E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y) * ψ y + ∑ x,
                    (if (rA : ℝ) * M < ‖site x - site y‖ then
                      E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y else 0) := by
                  rw [Finset.sum_add_distrib, Finset.sum_mul]
              _ ≤ _ := by
                  apply add_le_add (mul_le_of_le_one_left (hψ0 y) hcol)
                  have h5 : (∑ x, if (rA : ℝ) * M < ‖site x - site y‖ then
                      E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y else 0) +
                      (1 - ∑ x, E.T (r₀ * Q + i + 1) (n' - (i + 1)) x y) ≤ leak d A M n κ := hwalk
                  linarith
          exact mul_le_mul (E.cut_abs_le _ _ y) hsum
            (Finset.sum_nonneg fun x _ => mul_nonneg (hT.nonneg x y) (hΨ x).1) (abs_nonneg _)

/-- The diffuse part far from the region. -/
theorem BlockSetting.rest_far (hmn : n * Q ≤ n') (hn' : n' ≤ 2 * n * Q) (hS : Rs + rA ≤ S)
    {S' : ℝ} (hS' : S + rA * M ≤ S') :
    (∑ x, if S' < ‖site x - x₀‖ then |E.rest φ (r₀ * Q) (n * Q) n' x| else 0) ≤
      leak d A M n κ * r₁ := by
  have hdefect := h.defect_zero hS
  have h1 := h.rest_local hmn hn' hS (fun x => if S' < ‖site x - x₀‖ then 1 else 0)
    (fun y => if S < ‖site y - x₀‖ then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x y hxy => by
      split_ifs with h2 h3
      · exact le_rfl
      · exfalso
        have h4 : site x - x₀ = (site x - site y) + (site y - x₀) := by abel
        rw [h4] at h2
        have h5 := norm_add_le (site x - site y) (site y - x₀)
        push Not at h3
        linarith
      · exact zero_le_one
      · exact le_rfl) (fun y => by split_ifs <;> norm_num)
  have h2 : ∑ x, |E.rest φ (r₀ * Q) (n * Q) n' x| * (if S' < ‖site x - x₀‖ then (1 : ℝ) else 0) =
      ∑ x, if S' < ‖site x - x₀‖ then |E.rest φ (r₀ * Q) (n * Q) n' x| else 0 :=
    Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [h2] at h1
  refine h1.trans ?_
  calc _ = leak d A M n κ * ∑ i ∈ Finset.range (n * Q), ∑ y, |E.defect φ (r₀ * Q + i) y| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        split_ifs with h3
        · rw [hdefect _ _ h3, abs_zero, zero_mul, mul_zero]
        · rw [zero_add, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.profile.defect_l1 (leak_nonneg _ _ _ _ _)

end General

/-! ### The pairing on a good slice -/

section Lattice
variable {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B] {Λ : Finset (Fin d → ℤ)}

/-- The site of a slot. -/
abbrev st (j : Slots (B := B) Λ) : Fin d → ℤ := j.1.val

variable {E : Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ} {rA Q n r₀ A M N n' : ℕ}
  {S R₁ Rlone D κ Rs ρ : ℝ} {φ : ℕ → Slots (B := B) Λ → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ}

/-- The price of one block on a good slice, without the factor `KC`. -/
def price (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (rA A Q r₀ : ℕ) (S Rlone η : ℝ)
    (g : (Fin d → ℤ) → ℝ) (KP KC rest : ℝ) : ℝ :=
  3 * (KP * ∑ α ∈ region E st x₀ (r₀ * Q) S, tvb rA A g (st α) ^ 2 +
    KC * (1 + 4 * d) ^ ((d : ℝ) - 2) * ∑ α ∈ region E st x₀ (r₀ * Q) S,
      ∑ α' ∈ region E st x₀ (r₀ * Q) S,
        (theta E st (r₀ * Q) Rlone η α * tvb rA A g (st α)) *
          (theta E st (r₀ * Q) Rlone η α' * tvb rA A g (st α')) * kern (st α) (st α') +
    KC * rest)

/-- **One block against a test function on a good slice** `n'` layers after its start. `Ko` is the
constant of the oscillation, `KC` that of the charge bound, `Ck` that of the kernel sums. -/
theorem BlockSetting.pair (h : BlockSetting E st x₀ rA Q n r₀ A M N S R₁ Rlone D κ Rs ρ φ g r₁ rs)
    (hd : 3 ≤ d) (hmn : n * Q ≤ n') (hn' : n' ≤ 2 * n * Q)
    (hφI : ∀ l, φ l (E.a l) ≠ φ l (E.b l) → E.a l ∈ E.I ∧ E.b l ∈ E.I)
    (hball : ∀ v, ‖v - x₀‖ ≤ S + R₁ → v ∈ Λ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : 3 + D + leak d A M n κ * (A * (1 + rA)) ≤ η * (A * (1 + rA)))
    {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {w₀ KC Ck : ℝ} {Ko : ℕ} (hw : ∀ i < Q, 0 ≤ w i)
    (hw₀ : 0 < w₀) (hKC : 0 ≤ KC) (hcov : CoversBonds C Λ a₀ b₀ w Q w₀)
    (hosc : ∀ (H : Set (Slots (B := B) Λ)) (O : Finset (Slots (B := B) Λ)) (m D₀ : ℕ),
      (∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ m + Ko → v ∈ Λ) →
      (∀ α ∈ O, (Finset.univ.filter fun o : Slots (B := B) Λ =>
        o ∉ H ∧ ‖o.1.val - α.1.val‖ ≤ m + Ko).card < 2 * d) →
      (∀ u : Fin d → ℤ, (O.filter fun α => ‖α.1.val - u‖ ≤ m + Ko).card ≤ D₀) →
      ∀ s t : Slots (B := B) Λ → Slots (B := B) Λ,
        (∀ α ∈ O, s α ∈ H ∧ t α ∈ H ∧ ‖(s α).1.val - α.1.val‖ ≤ m ∧ ‖(t α).1.val - α.1.val‖ ≤ m) →
        ∀ Y : Slots (B := B) Λ → ℝ, ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤
          Ko * (m + 1) * D₀ * w₀⁻¹ * Env.form a₀ b₀ w Q H Y)
    (hR₁ : 2 * ((rA * M : ℕ) + (Ko : ℝ) + rA * A) ≤ R₁) (hM : 2 * d ≤ rA * M) (hS : Rs + rA ≤ S)
    {S' : ℝ} (hS' : S + rA * M ≤ S')
    (hC : ChargeBound st E.I {x | x ∈ E.H (r₀ * Q + n') ∧ ‖st x - x₀‖ ≤ S'}
      (Env.form a₀ b₀ w Q (E.H (r₀ * Q + n'))) KC)
    {ϱ : ℝ} (hϱ : 1 ≤ ϱ) (hCk : ∀ u : Fin d → ℤ, (∑ i : Slots (B := B) Λ,
      if ‖st i - u‖ ≤ ϱ then kern (st i) u else 0) ≤ Ck * ϱ ^ 2)
    (Y : Slots (B := B) Λ → ℝ) (hY : ∀ i, |Y i| ≤ 1)
    (hYsupp : ∀ x, x ∉ E.H (r₀ * Q + n') ∩ E.I → Y x = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (E.T (r₀ * Q + n * Q) (n' - n * Q) *ᵥ
        E.dev φ (r₀ * Q) (n * Q)) x * Y x| ≤
        e + leak d A M n κ * (2 * ∑ α ∈ region E st x₀ (r₀ * Q) S, tvb rA A g (st α) + r₁) ∧
      e ^ 2 ≤ price E x₀ rA A Q r₀ S Rlone η g (Ko * ((rA * M : ℕ) + 1) * (2 * d : ℕ) * w₀⁻¹) KC
        (r₁ * (rs * (Ck * ϱ ^ 2) + ϱ ^ (2 - (d : ℝ)) * r₁)) *
          Env.form a₀ b₀ w Q (E.H (r₀ * Q + n')) Y := by
  set H := E.H (r₀ * Q + n') with hH
  set O := region E st x₀ (r₀ * Q) S with hO
  set free : Set (Slots (B := B) Λ) := {x | x ∈ H ∧ ‖st x - x₀‖ ≤ S'} with hfree
  set τ := leak d A M n κ with hτ
  have hτ0 : 0 ≤ τ := leak_nonneg _ _ _ _ _
  have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
  have hKo0 : (0 : ℝ) ≤ Ko := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hcast : ((rA * M : ℕ) : ℝ) = (rA : ℝ) * M := by push_cast; ring
  have hform (Z : Slots (B := B) Λ → ℝ) : 0 ≤ Env.form a₀ b₀ w Q H Z := by
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact mul_nonneg (hw i (Finset.mem_range.mp hi)) (sq_nonneg _)
    · exact le_rfl
  -- few exposed strands near every strand of the region, also on the later slice
  have hfew : ∀ α ∈ O, (Finset.univ.filter fun o : Slots (B := B) Λ => o ∉ H ∧
      ‖o.1.val - α.1.val‖ ≤ (rA * M : ℕ) + (Ko : ℝ)).card < 2 * d := by
    intro α hα
    exact few_later E st h.tame (h.window.few (st α) (mem_region.mp hα).2)
      (by nlinarith) hn'
  have hballα : ∀ α ∈ O, ∀ v, ‖v - α.1.val‖ ≤ (rA * M : ℕ) + (Ko : ℝ) → v ∈ Λ := by
    intro α hα v hv
    apply hball
    have h3 : v - x₀ = (v - α.1.val) + (α.1.val - x₀) := by abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have := (mem_region.mp hα).2
    nlinarith
  have hover : ∀ u : Fin d → ℤ, (O.filter fun α => ‖α.1.val - u‖ ≤ (rA * M : ℕ) + (Ko : ℝ)).card ≤
      2 * d := fun u => region_overlap h.window (by nlinarith) u
  -- a hole near every strand
  have hnear : ∀ α ∈ O, ∃ j ∈ H, ‖j.1.val - α.1.val‖ ≤ 2 * d := by
    intro α hα
    have hMd : (2 * d : ℝ) ≤ (rA * M : ℕ) := by exact_mod_cast hM
    apply near_hole (by omega) Λ H α.1.val
    · intro v hv
      exact hballα α hα v (hv.trans (by linarith))
    · refine lt_of_le_of_lt (Finset.card_le_card ?_) (hfew α hα)
      intro o ho
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.trans (by linarith)⟩
  choose! near hnearH hnearD using hnear
  have hfreeD : ∀ α ∈ O, ∀ x ∈ H, ‖st x - st α‖ ≤ (rA : ℝ) * M → x ∈ free := by
    intro α hα x hx hxα
    refine ⟨hx, ?_⟩
    have h3 : st x - x₀ = (st x - st α) + (st α - x₀) := by abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have := (mem_region.mp hα).2
    linarith
  have hMd : (2 * d : ℝ) ≤ (rA : ℝ) * M := by rw [← hcast]; exact_mod_cast hM
  have hrest_r₁ : ∑ x, |E.rest φ (r₀ * Q) (n * Q) n' x| ≤ r₁ :=
    (E.rest_abs _ _ _).trans h.profile.defect_l1
  obtain ⟨s, hs, hsum⟩ := h.profile.defect_sup
  have hrest_sup : ∀ x, |E.rest φ (r₀ * Q) (n * Q) n' x| ≤ rs := fun x =>
    (E.rest_sup _ _ _ s hs x).trans hsum
  have hrs0 : 0 ≤ rs := (abs_nonneg _).trans (hrest_sup (E.a 0))
  haveI : Nonempty (Slots (B := B) Λ) := ⟨E.a 0⟩
  obtain ⟨e, he0, he1, he2⟩ := block_pairing (by omega) st E.I free (Env.form a₀ b₀ w Q H) hform hKC
    (KP := Ko * ((rA * M : ℕ) + 1) * (2 * d : ℕ) * w₀⁻¹)
    (mul_nonneg (by positivity) (inv_nonneg.mpr hw₀.le)) hC O
    (M := (rA : ℝ) * M) (D := 2 * d) hMd
    (fun s' t' hst Z _ => hosc H O (rA * M) (2 * d) hballα hfew hover s' t' (fun α hα => by
      obtain ⟨h1, h2, h3, h4⟩ := hst α hα
      rw [hcast]
      exact ⟨h1.1, h2.1, h3, h4⟩) Z) near
    (fun α hα => ⟨hfreeD α hα _ (hnearH α hα) ((hnearD α hα).trans hMd), hnearD α hα⟩)
    (fun α => E.mass φ (r₀ * Q) (n * Q) n' α) (fun α => tvb rA A g (st α))
    (fun α => theta E st (r₀ * Q) Rlone η α * tvb rA A g (st α)) (fun α => τ * tvb rA A g (st α))
    (fun α hα x hx hxα => by
      apply hfreeD α hα x _ hxα
      by_contra hxH
      exact hx (E.mass_support hmn fun h1 => hxH h1.1))
    (fun α hα => strand_abs h.window h.tame h.profile h.radius hα _)
    (fun α hα => strand_far h.window h.tame h.one_le h.pos h.small h.fits h.profile h.radius hmn hn' hα)
    (fun α hα => by
      have h1 := strand_net h.window h.tame h.one_le h.pos h.small h.fits h.profile h.radius hφI hη
        hmn hn' hα
      unfold tvb
      rw [← mul_assoc]
      exact h1)
    (E.rest φ (r₀ * Q) (n * Q) n') (r₁ := r₁) (rk := rs * (Ck * ϱ ^ 2) + ϱ ^ (2 - (d : ℝ)) * r₁)
    (rt := τ * r₁) hrest_r₁ (by
      intro x
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x' _ => by congr!))
        (?_ : (∑ x', (if x' ∈ free then |E.rest φ (r₀ * Q) (n * Q) n' x'| else 0) *
          kern (st x) (st x')) ≤ _)
      calc (∑ x', (if x' ∈ free then |E.rest φ (r₀ * Q) (n * Q) n' x'| else 0) * kern (st x) (st x'))
          ≤ ∑ x', (rs * (if ‖st x' - st x‖ ≤ ϱ then kern (st x') (st x) else 0) +
              ϱ ^ (2 - (d : ℝ)) * |E.rest φ (r₀ * Q) (n * Q) n' x'|) := by
            apply Finset.sum_le_sum
            intro x' _
            have hk := kern_pos (st x) (st x')
            have hr0 := abs_nonneg (E.rest φ (r₀ * Q) (n * Q) n' x')
            have hϱ0 : 0 ≤ ϱ ^ (2 - (d : ℝ)) := by positivity
            have h1 : (if x' ∈ free then |E.rest φ (r₀ * Q) (n * Q) n' x'| else 0) *
                kern (st x) (st x') ≤ |E.rest φ (r₀ * Q) (n * Q) n' x'| * kern (st x) (st x') := by
              apply mul_le_mul_of_nonneg_right _ hk.le
              split_ifs
              exacts [le_rfl, hr0]
            refine h1.trans ?_
            split_ifs with h2
            · rw [kern_comm (st x') (st x)]
              have := mul_le_mul_of_nonneg_right (hrest_sup x') hk.le
              nlinarith [mul_nonneg hϱ0 hr0]
            · rw [mul_zero, zero_add, mul_comm]
              apply mul_le_mul_of_nonneg_right _ hr0
              unfold kern
              apply Real.rpow_le_rpow_of_nonpos (by linarith)
              · rw [norm_sub_rev]
                push Not at h2
                linarith
              · have : (3 : ℝ) ≤ d := by exact_mod_cast hd
                linarith
        _ = rs * (∑ x', if ‖st x' - st x‖ ≤ ϱ then kern (st x') (st x) else 0) +
              ϱ ^ (2 - (d : ℝ)) * ∑ x', |E.rest φ (r₀ * Q) (n * Q) n' x'| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hCk _) hrs0)
            (mul_le_mul_of_nonneg_left hrest_r₁ (by positivity))) (by
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h.rest_far hmn hn' hS hS')
      by_cases hx : x ∈ free
      · rw [if_pos hx]
        split_ifs
        exacts [abs_nonneg _, le_rfl]
      · rw [if_neg hx]
        by_cases hxH : x ∈ H
        · rw [if_pos]
          by_contra h1
          exact hx ⟨hxH, not_lt.mp h1⟩
        · rw [E.rest_support hmn fun h1 => hxH h1.1, abs_zero]
          split_ifs <;> exact le_rfl)
    Y hY (fun i hi => hYsupp i fun h1 => hi h1.2)
  refine ⟨e, he0, ?_, ?_⟩
  · have h1 := h.carried hmn
    rw [h1]
    simp only [Pi.add_apply, Finset.sum_apply]
    refine he1.trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · refine he2.trans (le_of_eq ?_)
    unfold price
    rw [show (1 + 2 * (2 * (d : ℝ))) = 1 + 4 * d by ring]
    ring

end Lattice

end HeisenbergDyson
