-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Window

@[expose] public section

/-!
# One block of a good picture and a smooth profile

`GoodWindow` lists what the picture must satisfy in two consecutive blocks, `ProfileBlock` what the
profile must satisfy in the first of them. Then the sources of the strand `α` have total variation at
most `W * g`, they stay near `α` up to the part `τ`, and their net mass is at most `θ α * W * g`,
where `g` bounds the slope of the profile near `α` and `θ α` is small for a strand that is alone.
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson

variable {d : ℕ} {V : Type} [Fintype V]

/-- No other exposed strand is within distance `R` of the strand `α` at the cut `c`. -/
def Lone (E : Env V) (site : V → Fin d → ℤ) (c : ℕ) (R : ℝ) (α : V) : Prop :=
  ∀ o, o ∉ E.H c → o ≠ α → R < ‖site o - site α‖

/-- The factor of the net mass. -/
def theta (E : Env V) (site : V → Fin d → ℤ) (c : ℕ) (R η : ℝ) (α : V) : ℝ :=
  if Lone E site c R α then η else 1

/-- The part of the mass that a walk may carry away. -/
def leak (d A M n : ℕ) (κ : ℝ) : ℝ := Real.exp (4 * d * A + 8 * (κ * (2 * n + 1)) + A + 1 - M)

/-- **A good picture** in the `2 n` rounds after the round `r₀`, in the ball of radius `S` around
`x₀`: few strands with few moves, and a strand that is alone at the start ends within `D` of its
start, without meeting another one. -/
structure GoodWindow (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (rA Q n r₀ A M : ℕ)
    (S R₁ Rlone D : ℝ) : Prop where
  few : ∀ u, ‖u - x₀‖ ≤ S → Few E site (r₀ * Q) (2 * n * Q) R₁ A u
  active : ∀ α, α ∉ E.H (r₀ * Q) → ‖site α - x₀‖ ≤ S → E.activity (r₀ * Q) (n * Q) α ≤ A
  inner : ∀ x, ‖site x - x₀‖ ≤ S + R₁ → x ∈ E.I
  lone : ∀ α, α ∉ E.H (r₀ * Q) → ‖site α - x₀‖ ≤ S → Lone E site (r₀ * Q) Rlone α →
    ‖site (E.pos (r₀ * Q) (n * Q) α) - site α‖ ≤ D ∧ E.meetings (r₀ * Q) (n * Q) α = 0
  room : (rA : ℝ) * (M + 2 * A + 3) ≤ R₁
  le : A + 1 ≤ M

/-- **A smooth profile** in the `m` layers after the cut `c`: near the site `u` its slope and its
change in time are at most `g u`. The defects have the total size `r₁` and the total maximum `rs`. -/
structure ProfileBlock (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (φ : ℕ → V → ℝ)
    (c m : ℕ) (Rs ρ : ℝ) (g : (Fin d → ℤ) → ℝ) (r₁ rs : ℝ) : Prop where
  unit : ∀ l x, 0 ≤ φ l x ∧ φ l x ≤ 1
  supp : ∀ l x, φ l x ≠ 0 → ‖site x - x₀‖ ≤ Rs
  nonneg : ∀ u, 0 ≤ g u
  lip : ∀ i ≤ m, ∀ u x y, ‖site x - u‖ ≤ ρ → ‖site y - u‖ ≤ ρ →
    |φ (c + i) x - φ (c + i) y| ≤ (1 + ‖site x - site y‖) * g u
  drift : ∀ u x, ‖site x - u‖ ≤ ρ → |φ (c + m) x - φ c x| ≤ g u
  path : ∀ u (x : ℕ → V), (∀ i < m, ‖site (x i) - u‖ ≤ ρ) →
    ∑ i ∈ Finset.range m, |E.defect φ (c + i) (x i)| ≤ g u
  defect_l1 : ∑ i ∈ Finset.range m, ∑ x, |E.defect φ (c + i) x| ≤ r₁
  defect_sup : ∃ s : ℕ → ℝ, (∀ i < m, ∀ x, |E.defect φ (c + i) x| ≤ s i) ∧
    ∑ i ∈ Finset.range m, s i ≤ rs

section
variable {E : Env V} {site : V → Fin d → ℤ} {x₀ : Fin d → ℤ} {rA Q n r₀ A M N : ℕ}
  {S R₁ Rlone D κ Rs : ℝ} {φ : ℕ → V → ℝ} {g : (Fin d → ℤ) → ℝ} {r₁ rs : ℝ}

/-- The exposed strands that start in the region. -/
def region (E : Env V) (site : V → Fin d → ℤ) (x₀ : Fin d → ℤ) (c : ℕ) (S : ℝ) : Finset V :=
  Finset.univ.filter fun α => α ∉ E.H c ∧ ‖site α - x₀‖ ≤ S

lemma mem_region {c : ℕ} {α : V} : α ∈ region E site x₀ c S ↔ α ∉ E.H c ∧ ‖site α - x₀‖ ≤ S := by
  simp [region]

lemma leak_nonneg (d A M n : ℕ) (κ : ℝ) : 0 ≤ leak d A M n κ := (Real.exp_pos _).le

/-- The marks of a strand of the region, and its distance from the start. -/
lemma GoodWindow.pos_near (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) {α : V} (hα : α ∉ E.H (r₀ * Q)) {i : ℕ} (hi : i ≤ 2 * n * Q)
    {u : Fin d → ℤ} (hu : ‖u - x₀‖ ≤ S) (hvisit : ‖site (E.pos (r₀ * Q) i α) - u‖ ≤ R₁) {j : ℕ}
    (hj : j ≤ 2 * n * Q) : ‖site (E.pos (r₀ * Q) j α) - site α‖ ≤ rA * A := by
  refine (pos_dist E site hE (r₀ * Q) (2 * n * Q) α hj).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast (hw.few u hu).2 α hα i hi hvisit

lemma GoodWindow.radius_nonneg (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D) : 0 ≤ R₁ :=
  le_trans (by positivity) hw.room

lemma GoodWindow.start_near (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) {α : V} (hα : α ∈ region E site x₀ (r₀ * Q) S) {j : ℕ}
    (hj : j ≤ 2 * n * Q) : ‖site (E.pos (r₀ * Q) j α) - site α‖ ≤ rA * A := by
  obtain ⟨h1, h2⟩ := mem_region.mp hα
  refine hw.pos_near hE h1 (Nat.zero_le _) h2 ?_ hj
  change ‖site α - site α‖ ≤ R₁
  rw [sub_self, norm_zero]
  exact hw.radius_nonneg

/-- **Strands outside the region have no sources.** -/
theorem GoodWindow.mass_outside (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) (hprof : ∀ l x, φ l x ≠ 0 → ‖site x - x₀‖ ≤ Rs) (hrA : 1 ≤ rA)
    (hS : Rs + rA * (A + 1) ≤ S) (n' : ℕ) {α : V} (hα : α ∉ region E site x₀ (r₀ * Q) S) :
    E.mass φ (r₀ * Q) (n * Q) n' α = 0 := by
  have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
  have hzero : ∀ i < n * Q, E.strandSource φ (r₀ * Q) i α = 0 := by
    intro i hi
    have hsum := E.strandSource_abs φ (r₀ * Q) i α
    have hle : ∑ x, |E.strandSource φ (r₀ * Q) i α x| ≤ 0 := by
      by_cases hex : α ∉ E.H (r₀ * Q)
      · refine hsum.trans ?_
        split_ifs with ht
        · -- the profile vanishes at both slots of the layer
          have hboth : φ (r₀ * Q + i) (E.a (r₀ * Q + i)) = φ (r₀ * Q + i) (E.b (r₀ * Q + i)) := by
            by_contra hne
            obtain ⟨y, hy, hyab⟩ : ∃ y, φ (r₀ * Q + i) y ≠ 0 ∧
                (y = E.a (r₀ * Q + i) ∨ y = E.b (r₀ * Q + i)) := by
              by_cases h0 : φ (r₀ * Q + i) (E.a (r₀ * Q + i)) = 0
              · exact ⟨_, fun h1 => hne (h0.trans h1.symm), Or.inr rfl⟩
              · exact ⟨_, h0, Or.inl rfl⟩
            have hyx := hprof _ _ hy
            have hstep := hE.step (r₀ * Q + i)
            have hpy : ‖site (E.pos (r₀ * Q) i α) - site y‖ ≤ rA := by
              rcases ht with h1 | h1 <;> rcases hyab with h2 | h2 <;> rw [h1, h2]
              · rw [sub_self, norm_zero]; exact hrA0
              · exact hstep
              · rw [norm_sub_rev]; exact hstep
              · rw [sub_self, norm_zero]; exact hrA0
            have hyS : ‖site y - x₀‖ ≤ S := by nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
            have hi2 : i ≤ 2 * n * Q := by nlinarith
            have hroom := hw.room
            have hvis : ‖site (E.pos (r₀ * Q) i α) - site y‖ ≤ R₁ := by
              refine hpy.trans (le_trans ?_ hroom)
              nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
            have h3 := hw.pos_near hE hex hi2 hyS hvis hi2
            apply hα
            rw [mem_region]
            refine ⟨hex, ?_⟩
            have h4 : site α - x₀ = -(site (E.pos (r₀ * Q) i α) - site α) +
                (site (E.pos (r₀ * Q) i α) - site y) + (site y - x₀) := by abel
            rw [h4]
            refine (norm_add_le _ _).trans ?_
            have h5 := norm_add_le (-(site (E.pos (r₀ * Q) i α) - site α))
              (site (E.pos (r₀ * Q) i α) - site y)
            rw [norm_neg] at h5
            nlinarith
          rw [hboth, sub_self, abs_zero, mul_zero]
        · exact le_rfl
      · have h0 : ∀ x, E.strandSource φ (r₀ * Q) i α x = 0 := fun x => if_neg fun h => hex h.1
        simp [h0]
    funext x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg _)).mp
      (le_antisymm hle (Finset.sum_nonneg fun x _ => abs_nonneg _)) x (Finset.mem_univ x)
    exact abs_eq_zero.mp h1
  unfold Env.mass
  apply Finset.sum_eq_zero
  intro i hi
  rw [hzero i (Finset.mem_range.mp hi), Matrix.mulVec_zero]

variable {ρ : ℝ}

/-- The slope of the profile in the layers that touch a strand of the region. -/
lemma stepBound (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D) (hE : Tame E site rA Q N κ)
    (hp : ProfileBlock E site x₀ φ (r₀ * Q) (n * Q) Rs ρ g r₁ rs) (hρ : rA * ((A : ℝ) + 1) ≤ ρ)
    {α : V} (hα : α ∈ region E site x₀ (r₀ * Q) S) :
    E.StepBound φ (r₀ * Q) (n * Q) α ((1 + rA) * g (site α)) := by
  intro i hi ht
  have hstep := hE.step (r₀ * Q + i)
  have hpos := hw.start_near hE hα (j := i) (by nlinarith)
  have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
  have hab : ‖site (E.a (r₀ * Q + i)) - site α‖ ≤ ρ ∧ ‖site (E.b (r₀ * Q + i)) - site α‖ ≤ ρ := by
    rcases ht with h | h
    · rw [h] at hpos
      refine ⟨by nlinarith, ?_⟩
      have h1 : site (E.b (r₀ * Q + i)) - site α = -(site (E.a (r₀ * Q + i)) -
          site (E.b (r₀ * Q + i))) + (site (E.a (r₀ * Q + i)) - site α) := by abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      nlinarith
    · rw [h] at hpos
      refine ⟨?_, by nlinarith⟩
      have h1 : site (E.a (r₀ * Q + i)) - site α = (site (E.a (r₀ * Q + i)) -
          site (E.b (r₀ * Q + i))) + (site (E.b (r₀ * Q + i)) - site α) := by abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      nlinarith
  refine (hp.lip i hi.le (site α) _ _ hab.1 hab.2).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (hp.nonneg _)

variable {n' : ℕ}

/-- **Total variation** of the sources of a strand. -/
theorem strand_abs (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) (hp : ProfileBlock E site x₀ φ (r₀ * Q) (n * Q) Rs ρ g r₁ rs)
    (hρ : rA * ((A : ℝ) + 1) ≤ ρ) {α : V} (hα : α ∈ region E site x₀ (r₀ * Q) S) (n' : ℕ) :
    ∑ x, |E.mass φ (r₀ * Q) (n * Q) n' α x| ≤ A * (1 + rA) * g (site α) := by
  obtain ⟨h1, h2⟩ := mem_region.mp hα
  refine (E.mass_abs n' (stepBound hw hE hp hρ hα)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw.active α h1 h2)
    (mul_nonneg (by positivity) (hp.nonneg _))

/-- The sources of a strand of the region stay near the strand. -/
lemma strand_stays (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) (hrA : 1 ≤ rA) (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hN : r₀ + 2 * n ≤ N)
    (φ : ℕ → V → ℝ) (hmn : n * Q ≤ n') (hn' : n' ≤ 2 * n * Q) {α : V}
    (hα : α ∈ region E site x₀ (r₀ * Q) S) :
    E.Stays φ (r₀ * Q) (n * Q) n' α (fun x => (rA : ℝ) * M < ‖site x - site α‖)
      (leak d A M n κ) := by
  obtain ⟨h1, h2⟩ := mem_region.mp hα
  have hfew := hw.few (site α) h2
  have hfew' : Few E site (r₀ * Q) n' R₁ A (site α) := by
    refine ⟨hfew.1, fun o ho i hi hv => ?_⟩
    refine le_trans ?_ (hfew.2 o ho i (hi.trans hn') hv)
    unfold Env.marks
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn'))
  have h := stays_near E site hrA hQ hκ hE φ (r₀ := r₀) (n' := 2 * n) (m := n * Q) (n := n')
    (A := A) (M := M) hmn hn' hN hw.room hfew' hw.le (fun x hx => hw.inner x (by
      have h3 : site x - x₀ = (site x - site α) + (site α - x₀) := by abel
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      linarith))
  unfold leak
  push_cast at h
  exact h

/-- **The mass far from the strand.** -/
theorem strand_far (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) (hrA : 1 ≤ rA) (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hN : r₀ + 2 * n ≤ N)
    (hp : ProfileBlock E site x₀ φ (r₀ * Q) (n * Q) Rs ρ g r₁ rs) (hρ : rA * ((A : ℝ) + 1) ≤ ρ)
    (hmn : n * Q ≤ n') (hn' : n' ≤ 2 * n * Q) {α : V} (hα : α ∈ region E site x₀ (r₀ * Q) S) :
    (∑ x, if (rA : ℝ) * M < ‖site x - site α‖ then |E.mass φ (r₀ * Q) (n * Q) n' α x| else 0) ≤
      leak d A M n κ * (A * (1 + rA) * g (site α)) := by
  obtain ⟨h1, h2⟩ := mem_region.mp hα
  refine (E.mass_far (leak_nonneg _ _ _ _ _) (stepBound hw hE hp hρ hα)
    (strand_stays hw hE hrA hQ hκ hN φ hmn hn' hα)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (leak_nonneg _ _ _ _ _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw.active α h1 h2)
    (mul_nonneg (by positivity) (hp.nonneg _))

/-- **The net mass** of a strand. -/
theorem strand_net (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D)
    (hE : Tame E site rA Q N κ) (hrA : 1 ≤ rA) (hQ : 0 < Q) (hκ : κ ≤ 1 / 8) (hN : r₀ + 2 * n ≤ N)
    (hp : ProfileBlock E site x₀ φ (r₀ * Q) (n * Q) Rs ρ g r₁ rs) (hρ : rA * ((A : ℝ) + 1) ≤ ρ)
    (hφI : ∀ l, φ l (E.a l) ≠ φ l (E.b l) → E.a l ∈ E.I ∧ E.b l ∈ E.I) {η : ℝ}
    (hη : 3 + D + leak d A M n κ * (A * (1 + rA)) ≤ η * (A * (1 + rA)))
    (hmn : n * Q ≤ n') (hn' : n' ≤ 2 * n * Q) {α : V} (hα : α ∈ region E site x₀ (r₀ * Q) S) :
    |∑ x, E.mass φ (r₀ * Q) (n * Q) n' α x| ≤
      theta E site (r₀ * Q) Rlone η α * (A * (1 + rA)) * g (site α) := by
  obtain ⟨h1, h2⟩ := mem_region.mp hα
  have hg0 := hp.nonneg (site α)
  unfold theta
  split_ifs with hlone
  · obtain ⟨hdisp, hmeet⟩ := hw.lone α h1 h2 hlone
    have hrA0 : (0 : ℝ) ≤ rA := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
    have hstay := strand_stays hw hE hrA hQ hκ hN φ hmn hn' hα
    have hnet := E.mass_net h1 hφI (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + rA) hg0)
      (leak_nonneg _ _ _ _ _) (stepBound hw hE hp hρ hα) hstay
    have hendpos : ‖site (E.pos (r₀ * Q) (n * Q) α) - site α‖ ≤ ρ :=
      (hw.start_near hE hα (by nlinarith)).trans (le_trans (by nlinarith) hρ)
    have hself : ‖site α - site α‖ ≤ ρ := by rw [sub_self, norm_zero]; exact hρ0
    have hend : |φ (r₀ * Q + n * Q) (E.pos (r₀ * Q) (n * Q) α) - φ (r₀ * Q) α| ≤
        (2 + D) * g (site α) := by
      have h3 := hp.drift (site α) _ hendpos
      have h4 := hp.lip 0 (Nat.zero_le _) (site α) _ α hendpos hself
      rw [add_zero] at h4
      have h5 : (1 + ‖site (E.pos (r₀ * Q) (n * Q) α) - site α‖) * g (site α) ≤
          (1 + D) * g (site α) := mul_le_mul_of_nonneg_right (by linarith) hg0
      have h6 := abs_sub_le (φ (r₀ * Q + n * Q) (E.pos (r₀ * Q) (n * Q) α))
        (φ (r₀ * Q) (E.pos (r₀ * Q) (n * Q) α)) (φ (r₀ * Q) α)
      linarith
    have hpath := hp.path (site α) (fun i => E.pos (r₀ * Q) (i + 1) α) (fun i hi => by
      refine (hw.start_near hE hα (j := i + 1) (by nlinarith)).trans (le_trans (by nlinarith) hρ))
    have hact := mul_le_mul_of_nonneg_right (hw.active α h1 h2)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + rA) hg0)
    have hleak := mul_le_mul_of_nonneg_left hact (leak_nonneg d A M n κ)
    rw [hmeet, zero_mul, add_zero] at hnet
    have hη' := mul_le_mul_of_nonneg_right hη hg0
    calc _ ≤ _ := hnet
      _ ≤ (3 + D + leak d A M n κ * (A * (1 + rA))) * g (site α) := by nlinarith
      _ ≤ _ := hη'
  · rw [one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (strand_abs hw hE hp hρ hα n')

/-- The number of strands of the region near a point. -/
theorem region_overlap (hw : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D) {R : ℝ}
    (hR : 2 * R ≤ R₁) (u : Fin d → ℤ) :
    ((region E site x₀ (r₀ * Q) S).filter fun α => ‖site α - u‖ ≤ R).card ≤ 2 * d := by
  rcases ((region E site x₀ (r₀ * Q) S).filter fun α => ‖site α - u‖ ≤ R).eq_empty_or_nonempty
    with h | ⟨β, hβ⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨hβ1, hβ2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨_, h2⟩ := mem_region.mp hβ1
    refine le_trans (Finset.card_le_card ?_) (hw.few (site β) h2).1.le
    intro α hα
    obtain ⟨hα1, hα2⟩ := Finset.mem_filter.mp hα
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_region.mp hα1).1, ?_⟩
    have h3 : site α - site β = (site α - u) - (site β - u) := by abel
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)

end

end HeisenbergDyson
