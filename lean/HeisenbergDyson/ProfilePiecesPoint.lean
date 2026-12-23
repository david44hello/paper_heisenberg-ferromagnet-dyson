-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ProfilePieces

@[expose] public section

/-!
# The part of the profile that starts at one slot

Up to the round `s` of the seam the profile that starts at the slot `i₀` is the kernel of the sites,
divided by the number of slots, plus the decaying difference `slotDiff` on the site of the start. The
seam replaces the profile by its mean over each site, and the difference is gone.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame HeisenbergDyson.Heat

namespace HeisenbergDyson.Pieces

variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}

/-- The factor of the start slot at the start of the round `r`; it is `0` after the round `s`. -/
def slotFactor (C : FiniteRangeCoupling d) (c T : ℝ) (n N s r : ℕ) : ℝ :=
  if r ≤ s then c * Real.exp (-(clock T n N r * (C.spin * C.wSite))) else 0

/-- The part that starts at the slot `i₀`, at the start of the round `r`. -/
def pointPhi (C : FiniteRangeCoupling d) (χ : (Fin d → ℤ) → ℝ) (c T : ℝ) (n N s : ℕ)
    (i₀ : Slots (B := B) Λ) (r : ℕ) (x : Slots (B := B) Λ) : ℝ :=
  χ (st x - st i₀) * pointPart C c (clock T n N r) (st x - st i₀) +
    slotFactor C c T n N s r * slotDiff C i₀ x

/-- The size of the commutator in a block that starts at the time `t`. -/
def pointComm (d : ℕ) (A R T t : ℝ) (y : Fin d → ℤ) : ℝ :=
  A * (R⁻¹ * ((1 + t) ^ (-((d : ℝ) + 1) / 2) * decay (t + T) y) +
    R⁻¹ ^ 2 * ((1 + t) ^ (-(d : ℝ) / 2) * decay (t + T) y))

/-- The commutator of the point part with the cutoff. -/
def pointRate (C : FiniteRangeCoupling d) (A R T γ₀ : ℝ) (x₀ : Fin d → ℤ) (i : ℕ)
    (x : Slots (B := B) Λ) : ℝ :=
  if R / 2 ≤ ‖st x - x₀‖ + C.range ∧ ‖st x - x₀‖ ≤ R + C.range then
    min γ₀ (pointComm d A R T (i * T) (st x - x₀)) else 0

lemma pointComm_nonneg {A R T t : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (ht : 0 ≤ t) (y : Fin d → ℤ) :
    0 ≤ pointComm d A R T t y := by
  have h1 := decay_nonneg (t + T) y
  have h2 : 0 ≤ (1 + t) ^ (-((d : ℝ) + 1) / 2) := Real.rpow_nonneg (by linarith) _
  have h3 : 0 ≤ (1 + t) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  unfold pointComm
  positivity

lemma decay_mono {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') (y : Fin d → ℤ) : decay t y ≤ decay t' y := by
  unfold decay
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact div_le_div_of_nonneg_left (norm_nonneg y) (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_le_sqrt (by linarith))

/-- The powers fall and the decay grows during a block. -/
lemma pointSize_block (j : ℕ) {t t' T : ℝ} (ht : 0 ≤ t) (h1 : t ≤ t') (h2 : t' ≤ t + T)
    (y : Fin d → ℤ) :
    pointSize d j t' y ≤ (1 + t) ^ (-((d : ℝ) + j) / 2) * decay (t + T) y := by
  unfold pointSize
  apply mul_le_mul _ (decay_mono (by linarith) h2 y) (decay_nonneg _ _)
    (Real.rpow_nonneg (by linarith) _)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    (by have h3 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        have h4 := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
        linarith)

/-- The commutator during one block is below the slope. -/
lemma pointComm_le {A R ρ T t M : ℝ} (hA : 0 ≤ A) (hρ : 1 ≤ ρ) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hTρ : T ≤ ρ) (hρR : ρ ≤ R) (htR : 1 + t ≤ 2 * R) (hM : 0 ≤ M) {v u : Fin d → ℤ}
    (h : ‖v - u‖ ≤ M * ρ) :
    T * pointComm d A R T t v ≤ 3 * (A * Real.exp M) * pointSlope d ρ t u := by
  have hR : 0 < R := by linarith
  have h1 := size_one_le (t := t) (t' := t + T) hρ ht le_rfl (by linarith) (by linarith) hM h
  have h2 := le_slope (t := t) (t' := t + T) (a := 1) hρ ht le_rfl (by linarith) (by linarith) hM
    zero_le_one (one_le_wide hρ) h
  rw [one_mul] at h2
  have h3 : (1 + t) ^ (-(d : ℝ) / 2) = (1 + t) * (1 + t) ^ (-((d : ℝ) + 2) / 2) := by
    nth_rewrite 2 [← Real.rpow_one (1 + t)]
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  set X := (1 + t) ^ (-((d : ℝ) + 1) / 2) * decay (t + T) v with hX
  set Y := (1 + t) ^ (-((d : ℝ) + 2) / 2) * decay (t + T) v with hY
  have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg (by linarith) _) (decay_nonneg _ _)
  have hY0 : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg (by linarith) _) (decay_nonneg _ _)
  have h4 : T * R⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hR).mpr (by linarith)
  have h5 : T * R⁻¹ * ((1 + t) * R⁻¹) ≤ 1 * 2 := by
    apply mul_le_mul h4 _ (mul_nonneg (by linarith) (inv_nonneg.mpr hR.le)) zero_le_one
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hR).mpr htR
  have h6 : T * pointComm d A R T t v = A * (T * R⁻¹ * X + T * R⁻¹ * ((1 + t) * R⁻¹) * Y) := by
    unfold pointComm
    rw [h3, hX, hY]
    ring
  rw [h6]
  have h7 : T * R⁻¹ * X ≤ 1 * X := mul_le_mul_of_nonneg_right h4 hX0
  have h8 : T * R⁻¹ * ((1 + t) * R⁻¹) * Y ≤ 1 * 2 * Y := mul_le_mul_of_nonneg_right h5 hY0
  calc A * (T * R⁻¹ * X + T * R⁻¹ * ((1 + t) * R⁻¹) * Y)
      ≤ A * (3 * (Real.exp M * pointSlope d ρ t u)) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
    _ = _ := by ring

section factor
variable {C : FiniteRangeCoupling d} {K₀ β z c R ρ T : ℝ} {m n : ℕ} {χ : (Fin d → ℤ) → ℝ}
  (hs : Setting C K₀ β z R ρ T m χ) (hn : 0 < n) (hc : 0 ≤ c)

lemma rate_nonneg (C : FiniteRangeCoupling d) : 0 ≤ C.spin * C.wSite :=
  mul_nonneg (by unfold FiniteRangeCoupling.spin; positivity) (wSite_pos C).le

include hc in
lemma slotFactor_mem (N s r : ℕ) : 0 ≤ slotFactor C c T n N s r ∧
    slotFactor C c T n N s r ≤ c * Real.exp (-(clock T n N r * (C.spin * C.wSite))) := by
  have h1 := mul_nonneg hc (Real.exp_nonneg (-(clock T n N r * (C.spin * C.wSite))))
  unfold slotFactor
  split_ifs
  · exact ⟨h1, le_rfl⟩
  · exact ⟨le_rfl, h1⟩

include hs hn hc in
/-- One round changes the factor as the generator says, apart from the seam. -/
lemma slotFactor_step (hc1 : c ≤ 1) {s r : ℕ} (hr : r < m * n) :
    |(if r = s then 0 else slotFactor C c T n (m * n) s r) * (1 - T / n * (C.spin * C.wSite)) -
      slotFactor C c T n (m * n) s (r + 1)| ≤ (T / n * (C.spin * C.wSite)) ^ 2 := by
  have hτ := step_pos hs hn
  have hκ := rate_nonneg C
  rcases lt_trichotomy r s with h | h | h
  · rw [if_neg h.ne, slotFactor, slotFactor, if_pos h.le, if_pos (Nat.succ_le_of_lt h),
      clock_succ hs hn hr, add_mul, neg_add, Real.exp_add]
    set E := Real.exp (-(clock T n (m * n) r * (C.spin * C.wSite))) with hE
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (clock_mem hs hn r).1 hκ))
    have hE0 : 0 ≤ E := Real.exp_nonneg _
    have h1 := exp_second (mul_nonneg hτ.le hκ)
    have h2 : c * E * (1 - T / n * (C.spin * C.wSite)) -
        c * (E * Real.exp (-(T / n * (C.spin * C.wSite)))) =
        (c * E) * (1 - T / n * (C.spin * C.wSite) - Real.exp (-(T / n * (C.spin * C.wSite)))) := by
      ring
    rw [h2, abs_mul, abs_of_nonneg (mul_nonneg hc hE0)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hc1 hE0 hE1)).trans h1
  · rw [if_pos h, slotFactor, if_neg (by omega), zero_mul, sub_zero, abs_zero]
    positivity
  · rw [if_neg h.ne', slotFactor, slotFactor, if_neg (by omega), if_neg (by omega), zero_mul,
      sub_zero, abs_zero]
    positivity

end factor

lemma slotDiff_zero {C : FiniteRangeCoupling d} {i₀ x : Slots (B := B) Λ} (h : slotDiff C i₀ x ≠ 0) :
    st x = st i₀ := by
  by_contra h1
  exact h (if_neg h1)

/-- The seam and the generator on the sum of a function of the site and the start slot. -/
lemma seamed_eq [Nonempty B] {C : FiniteRangeCoupling d} (hB : Fintype.card B = C.S_twice)
    (i₀ : Slots (B := B) Λ) (f : (Fin d → ℤ) → ℝ) (q : ℝ) (s r : ℕ) :
    seamed s r (fun x : Slots (B := B) Λ => f (st x - st i₀) + q * slotDiff C i₀ x) =
      fun x => f (st x - st i₀) + (if r = s then 0 else q) * slotDiff C i₀ x := by
  unfold seamed
  split_ifs
  · rw [siteMean_add hB i₀ (fun x => f (st x - st i₀)) q, siteMean_site]
    funext x
    rw [zero_mul, add_zero]
  · rfl

theorem point_feeds (C : FiniteRangeCoupling d) (K₀ : ℝ) : ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧
    ∀ (β z c R ρ T : ℝ) (m : ℕ) (χ : (Fin d → ℤ) → ℝ), Setting C K₀ β z R ρ T m χ →
    0 ≤ c → c ≤ 1 →
    ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = C.S_twice →
    ∀ (Λ : Finset (Fin d → ℤ)) (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (Q m₀ : ℕ),
      Round C a b w σ Q m₀ →
    ∀ i₀ : Slots (B := B) Λ, (∀ v, ‖v - st i₀‖ ≤ R + 3 * C.range → v ∈ Λ) →
    ∀ (n s : ℕ) (ε₁ : ℝ), 0 < n → (A + (C.spin * C.wSite) ^ 2) * (T / n) ≤ ε₁ →
      Feeds C a b w Q T ε₁ n m s (pointPhi C χ c T n (m * n) s i₀) (st i₀) R ρ
        (A ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) (fun i u => K * pointSlope d ρ (i * T) (u - st i₀))
        (fun i u => K * pointValue d ρ (i * T) (u - st i₀))
        (pointRate C A R T (A ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) (st i₀)) := by
  obtain ⟨A, hA, hspace⟩ := point_space C K₀
  obtain ⟨P, hP, hpath⟩ := path_bound C
  set M : ℝ := 2 * P + 1 with hM
  have hM0 : 0 ≤ M := by linarith
  set D : ℝ := A * Real.exp M with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp hM0)
  have hPD : D ≤ P * D := le_mul_of_one_le_left (by linarith) hP
  refine ⟨A, 3 * (P * D), hA, by linarith, ?_⟩
  intro β z c R ρ T m χ hs hc hc1 B _ _ hB Λ a b w σ Q m₀ hr i₀ hΛ n s ε₁ hn hε
  have hrA : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  have hmem := clock_mem hs hn
  have hsp := fun r => hspace β c R χ hs.β1 hc hc1 hs.βR hs.range4 hs.cut
    (clock T n (m * n) r) (hmem r).1 (hmem r).2
  have hτ := step_pos hs hn
  have hβ0 : 0 < β := by linarith [hs.β1]
  have hR0 : 0 < R := by linarith [hs.R1]
  have hκ := rate_nonneg C
  have hℓ := one_le_twice C
  have hγ₀ : 0 ≤ A ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ)))) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hβ0.le) (Real.rpow_nonneg hR0.le _))
  have hρM : ρ ≤ M * ρ := le_mul_of_one_le_left (by linarith [hs.ρ1]) (by linarith)
  have hρ1 := hs.ρ1
  have hsupp : ∀ (t : ℝ) (y : Fin d → ℤ), χ y * pointPart C c t y ≠ 0 → ‖y‖ ≤ R := by
    intro t y hy
    by_contra h
    exact hy (by rw [hs.cut.zero y (not_le.mp h).le, zero_mul])
  have hfac := fun r => slotFactor_mem (C := C) (T := T) (n := n) hc (m * n) s r
  -- the start slot, against the slope and the value
  have hslot : ∀ i < m, ∀ r, i * n ≤ r → r ≤ (i + 1) * n → ∀ (u : Fin d → ℤ)
      (x : Slots (B := B) Λ), ‖st x - u‖ ≤ ρ →
      |slotFactor C c T n (m * n) s r * slotDiff C i₀ x| ≤ D * pointSlope d ρ (i * T) (u - st i₀) ∧
      |slotFactor C c T n (m * n) s r * slotDiff C i₀ x| ≤
        D * pointValue d ρ (i * T) (u - st i₀) := by
    intro i hi r h1 h2 u x hx
    have ht := block_nonneg hs i
    have hb := clock_block hs hn hi h1 h2
    have hS := (pointSlope_pos hρ1 ht (u - st i₀)).le
    have hV := (pointValue_pos (ρ := ρ) ht (u - st i₀)).le
    by_cases h0 : slotDiff C i₀ x = 0
    · rw [h0, mul_zero, abs_zero]
      exact ⟨mul_nonneg (by linarith) hS, mul_nonneg (by linarith) hV⟩
    · have hx0 := slotDiff_zero h0
      have h3 : ‖(0 : Fin d → ℤ) - (u - st i₀)‖ ≤ M * ρ := by
        have h4 := near_shift (x₀ := st i₀) hx
        rw [hx0, sub_self] at h4
        exact h4.trans hρM
      have h4 : decay (clock T n (m * n) r) (0 : Fin d → ℤ) = 1 := by simp [decay]
      have h5 : |slotFactor C c T n (m * n) s r * slotDiff C i₀ x| ≤
          A * (1 + clock T n (m * n) r) ^ (-((d : ℝ) + 2) / 2) := by
        rw [abs_mul, abs_of_nonneg (hfac r).1]
        calc slotFactor C c T n (m * n) s r * |slotDiff C i₀ x|
            ≤ slotFactor C c T n (m * n) s r * 1 :=
              mul_le_mul_of_nonneg_left (slotDiff_abs C i₀ x) (hfac r).1
          _ ≤ c * Real.exp (-(clock T n (m * n) r * (C.spin * C.wSite))) := by
              rw [mul_one]; exact (hfac r).2
          _ ≤ Real.exp (-(clock T n (m * n) r * (C.spin * C.wSite))) :=
              mul_le_of_le_one_left (Real.exp_nonneg _) hc1
          _ ≤ _ := (hsp r 0).2.2.2.1
      have h6 := le_slope (t := clock T n (m * n) r) (t' := clock T n (m * n) r) (a := 1) hρ1 ht
        hb.1 (hmem r).1 (by linarith [hs.Tρ]) hM0 zero_le_one (one_le_wide hρ1) h3
      have h7 := size_zero_le (t := clock T n (m * n) r) (t' := clock T n (m * n) r)
        (p := -((d : ℝ) + 2) / 2) hρ1 ht hb.1 (hmem r).1 (by linarith [hs.Tρ]) hM0 (by linarith) h3
      rw [h4, mul_one] at h6 h7
      rw [one_mul] at h6
      rw [hD, mul_assoc, mul_assoc]
      exact ⟨h5.trans (mul_le_mul_of_nonneg_left h6 (by linarith)),
        h5.trans (mul_le_mul_of_nonneg_left h7 (by linarith))⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- values
    intro r x
    obtain ⟨h1, h2, h3, -⟩ := hsp r (st x - st i₀)
    have h4 := hs.cut.unit (st x - st i₀)
    have h5 : c / C.S_twice ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    unfold pointPhi
    by_cases hx : st x = st i₀
    · have h6 : slotFactor C c T n (m * n) s r ≤ c * siteKernel C (clock T n (m * n) r) 0 :=
        (hfac r).2.trans (mul_le_mul_of_nonneg_left h3 hc)
      have h7 : slotFactor C c T n (m * n) s r ≤ c := (hfac r).2.trans
        (mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (hmem r).1 hκ))))
      have h8 := (hfac r).1
      rw [hx, sub_self] at h2 ⊢
      rw [hs.cut.one 0 (by rw [norm_zero]; linarith), one_mul, slotDiff, if_pos hx]
      have h9 : slotFactor C c T n (m * n) s r / C.S_twice ≤ pointPart C c (clock T n (m * n) r) 0 := by
        unfold pointPart
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h6 (by linarith)
      have h10 : slotFactor C c T n (m * n) s r / C.S_twice ≤ slotFactor C c T n (m * n) s r :=
        div_le_self h8 hℓ
      have h11 : (c - slotFactor C c T n (m * n) s r) / C.S_twice ≤
          c - slotFactor C c T n (m * n) s r := div_le_self (by linarith) hℓ
      rw [sub_div] at h11
      rw [mul_sub, mul_one_div]
      split_ifs <;> constructor <;> linarith
    · rw [slotDiff, if_neg hx, mul_zero, add_zero]
      exact ⟨mul_nonneg h4.1 h1, mul_le_one₀ h4.2 h1 (h2.trans h5)⟩
  · -- support
    intro r x h
    by_cases h0 : slotDiff C i₀ x = 0
    · rw [pointPhi, h0, mul_zero, add_zero] at h
      exact hsupp _ _ h
    · rw [slotDiff_zero h0, sub_self, norm_zero]
      exact hR0.le
  · intro i u
    exact mul_nonneg (by linarith) (pointSlope_pos hρ1 (block_nonneg hs i) _).le
  · intro i x
    unfold pointRate
    split_ifs
    · exact ⟨le_min hγ₀ (pointComm_nonneg (by linarith) hR0.le (block_nonneg hs i) _), min_le_left _ _⟩
    · exact ⟨le_rfl, hγ₀⟩
  · -- slope
    intro i hi r h1 h2 u x y hx hy
    have ht := block_nonneg hs i
    have hb := clock_block hs hn hi h1 h2
    have hS := (pointSlope_pos hρ1 ht (u - st i₀)).le
    have h3 := lip_of_steps hpath hP (mul_nonneg (by linarith : 0 ≤ D) hS)
      (f := fun v => χ v * pointPart C c (clock T n (m * n) r) v) (u := u - st i₀) (ρ := ρ)
      (fun v hv k hk => by
        refine ((hsp r v).2.2.2.2.2.1 k hk).trans ?_
        rw [hD, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have h4 := size_one_le hρ1 ht hb.1 (hmem r).1 (by linarith [hs.Tρ]) hM0 hv
        simpa [pointSize] using h4)
      (near_shift hx) (near_shift hy)
    rw [sub_sub_sub_cancel_right] at h3
    have h5 := (hslot i hi r h1 h2 u x hx).1
    have h6 := (hslot i hi r h1 h2 u y hy).1
    have h7 : pointPhi C χ c T n (m * n) s i₀ r x - pointPhi C χ c T n (m * n) s i₀ r y =
        (χ (st x - st i₀) * pointPart C c (clock T n (m * n) r) (st x - st i₀) -
          χ (st y - st i₀) * pointPart C c (clock T n (m * n) r) (st y - st i₀)) +
        (slotFactor C c T n (m * n) s r * slotDiff C i₀ x -
          slotFactor C c T n (m * n) s r * slotDiff C i₀ y) := by
      unfold pointPhi; ring
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    have h8 := abs_sub (slotFactor C c T n (m * n) s r * slotDiff C i₀ x)
      (slotFactor C c T n (m * n) s r * slotDiff C i₀ y)
    have h9 := norm_nonneg (st x - st y)
    set S := pointSlope d ρ (i * T) (u - st i₀)
    have h10 : D * S ≤ P * D * S := mul_le_mul_of_nonneg_right hPD hS
    have h11 : 0 ≤ ‖st x - st y‖ * (P * D * S) :=
      mul_nonneg h9 (mul_nonneg (by linarith) hS)
    have h12 : (0 : ℝ) ≤ P * D * S := mul_nonneg (by linarith) hS
    calc _ ≤ P * ‖st x - st y‖ * (D * S) + (D * S + D * S) := by linarith
      _ ≤ (1 + ‖st x - st y‖) * (3 * (P * D) * S) := by nlinarith
  · -- drift
    intro i hi r r' h1 h2 h3 h4 u x hx
    have ht := block_nonneg hs i
    have hS := (pointSlope_pos hρ1 ht (u - st i₀)).le
    have key : ∀ r r', i * n ≤ r → r ≤ (i + 1) * n → i * n ≤ r' → r' ≤ (i + 1) * n →
        clock T n (m * n) r ≤ clock T n (m * n) r' →
        |pointPart C c (clock T n (m * n) r') (st x - st i₀) -
          pointPart C c (clock T n (m * n) r) (st x - st i₀)| ≤
            D * pointSlope d ρ (i * T) (u - st i₀) := by
      intro r r' h1 h2 h3 h4 h5
      have hb := clock_block hs hn hi h1 h2
      have hb' := clock_block hs hn hi h3 h4
      refine ((hsp r (st x - st i₀)).2.2.2.2.2.2.1 _ h5 (hmem r').2).trans ?_
      rw [hD, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact le_slope hρ1 ht hb.1 (hmem r').1 (by linarith [hs.Tρ]) hM0 (by linarith)
        ((by linarith [hs.Tρ] : _ ≤ ρ).trans (le_max_right _ _)) ((near_shift hx).trans hρM)
    have h5 : |pointPart C c (clock T n (m * n) r) (st x - st i₀) -
          pointPart C c (clock T n (m * n) r') (st x - st i₀)| ≤
            D * pointSlope d ρ (i * T) (u - st i₀) := by
      rcases le_total (clock T n (m * n) r) (clock T n (m * n) r') with h | h
      · rw [abs_sub_comm]; exact key r r' h1 h2 h3 h4 h
      · exact key r' r h3 h4 h1 h2 h
    have h6 := (hslot i hi r h1 h2 u x hx).1
    have h7 := (hslot i hi r' h3 h4 u x hx).1
    have h8 := hs.cut.unit (st x - st i₀)
    have h9 : pointPhi C χ c T n (m * n) s i₀ r x - pointPhi C χ c T n (m * n) s i₀ r' x =
        χ (st x - st i₀) * (pointPart C c (clock T n (m * n) r) (st x - st i₀) -
          pointPart C c (clock T n (m * n) r') (st x - st i₀)) +
        (slotFactor C c T n (m * n) s r * slotDiff C i₀ x -
          slotFactor C c T n (m * n) s r' * slotDiff C i₀ x) := by
      unfold pointPhi; ring
    rw [h9]
    refine (abs_add_le _ _).trans ?_
    have h10 := abs_sub (slotFactor C c T n (m * n) s r * slotDiff C i₀ x)
      (slotFactor C c T n (m * n) s r' * slotDiff C i₀ x)
    rw [abs_mul, abs_of_nonneg h8.1]
    have h11 := (mul_le_of_le_one_left (abs_nonneg _) h8.2).trans h5
    set S := pointSlope d ρ (i * T) (u - st i₀)
    have h12 : D * S ≤ P * D * S := mul_le_mul_of_nonneg_right hPD hS
    calc _ ≤ D * S + (D * S + D * S) := by linarith
      _ ≤ 3 * (P * D) * S := by linarith
  · -- the commutator against the slope
    intro i hi u x hx
    have ht := block_nonneg hs i
    have hS := (pointSlope_pos hρ1 ht (u - st i₀)).le
    have hK : 3 * D * pointSlope d ρ (i * T) (u - st i₀) ≤
        3 * (P * D) * pointSlope d ρ (i * T) (u - st i₀) :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    unfold pointRate
    split_ifs with h
    · refine le_trans ?_ hK
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hs.T1])).trans ?_
      have h1 := block_le hs hi
      exact pointComm_le (by linarith) hρ1 ht (by linarith [hs.T1]) hs.Tρ hs.ρR
        (by linarith [hs.βR, hs.R1, hs.T1]) hM0 ((near_shift hx).trans hρM)
    · rw [mul_zero]
      exact mul_nonneg (by linarith) hS
  · -- one round
    intro i hi r h1 h2 x
    have hrN : r < m * n := h2.trans_le (Nat.mul_le_mul_right n hi)
    have ht := block_nonneg hs i
    have hb := clock_block hs hn hi h1 h2.le
    have hball : ∀ v, ‖v - st i₀‖ ≤ C.range → v ∈ Λ := fun v hv => hΛ v (by linarith)
    have hseam : seamed s r (pointPhi C χ c T n (m * n) s i₀ r) =
        fun x : Slots (B := B) Λ => (fun y => χ y * pointPart C c (clock T n (m * n) r) y)
          (st x - st i₀) +
          (if r = s then 0 else slotFactor C c T n (m * n) s r) * slotDiff C i₀ x :=
      seamed_eq hB i₀ (fun y => χ y * pointPart C c (clock T n (m * n) r) y) _ s r
    rw [hseam, listGen_add, listGen_site hr hB hΛ (hsupp _), listGen_slotDiff hr hB hball]
    have hfs := slotFactor_step (s := s) hs hn hc hc1 hrN
    set q := (if r = s then 0 else slotFactor C c T n (m * n) s r)
    set q' := slotFactor C c T n (m * n) s (r + 1) with hq'
    obtain ⟨-, -, -, -, -, -, -, htay, hcomm, hfar⟩ := hsp r (st x - st i₀)
    have h3 := htay (clock T n (m * n) (r + 1)) (by rw [clock_succ hs hn hrN]; linarith) (hmem _).2
    rw [clock_succ hs hn hrN, add_sub_cancel_left] at h3
    have h4 : |siteGen C (fun x => χ x * pointPart C c (clock T n (m * n) r) x) (st x - st i₀) -
        χ (st x - st i₀) * siteGen C (pointPart C c (clock T n (m * n) r)) (st x - st i₀)| ≤
          pointRate C A R T (A ^ 2 * (β⁻¹ * R ^ (-(2 * (d : ℝ))))) (st i₀) i x := by
      unfold pointRate
      by_cases h5 : R / 2 ≤ ‖st x - st i₀‖ + C.range ∧ ‖st x - st i₀‖ ≤ R + C.range
      · rw [if_pos h5] at hcomm ⊢
        rw [if_pos h5.1] at hfar
        refine le_min (hcomm.trans hfar) (hcomm.trans ?_)
        have h6 := pointSize_block 1 ht hb.1 hb.2 (st x - st i₀)
        have h7 := pointSize_block 0 ht hb.1 hb.2 (st x - st i₀)
        rw [Nat.cast_one] at h6
        rw [Nat.cast_zero, add_zero] at h7
        unfold pointComm
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact add_le_add (mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr hR0.le))
          (mul_le_mul_of_nonneg_left h7 (sq_nonneg _))
      · rw [if_neg h5] at hcomm ⊢
        exact hcomm
    have h5 := step_combine (hs.cut.unit (st x - st i₀)).1 (hs.cut.unit (st x - st i₀)).2 hτ.le h4 h3
    have h6 : |(q * (1 - T / n * (C.spin * C.wSite)) - q') * slotDiff C i₀ x| ≤
        (T / n * (C.spin * C.wSite)) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (slotDiff_abs C i₀ x)).trans hfs
    unfold pointPhi
    rw [clock_succ hs hn hrN, ← hq']
    have h7 := (abs_add_le _ _).trans (add_le_add h5 h6)
    refine (le_of_eq ?_).trans (h7.trans ?_)
    · congr 1
      ring
    · have h8 := mul_le_mul_of_nonneg_left hε hτ.le
      nlinarith
  · -- values in a block
    intro i hi r h1 h2 u x hx
    have ht := block_nonneg hs i
    have hb := clock_block hs hn hi h1 h2
    have hV := (pointValue_pos (ρ := ρ) ht (u - st i₀)).le
    have h3 := hsp r (st x - st i₀)
    have h4 := hs.cut.unit (st x - st i₀)
    have h5 := (le_abs_self _).trans (hslot i hi r h1 h2 u x hx).2
    have h6 := size_zero_le (p := -(d : ℝ) / 2) hρ1 ht hb.1 (hmem r).1 (by linarith [hs.Tρ]) hM0
      le_rfl ((near_shift (x₀ := st i₀) hx).trans hρM)
    have h7 : χ (st x - st i₀) * pointPart C c (clock T n (m * n) r) (st x - st i₀) ≤
        D * pointValue d ρ (i * T) (u - st i₀) := by
      refine (mul_le_of_le_one_left h3.1 h4.2).trans (h3.2.2.2.2.1.trans ?_)
      rw [hD, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simpa [pointSize] using h6
    set V := pointValue d ρ (i * T) (u - st i₀)
    have h8 : D * V ≤ P * D * V := mul_le_mul_of_nonneg_right hPD hV
    have h9 : 0 ≤ D * V := mul_nonneg (by linarith) hV
    unfold pointPhi
    calc _ ≤ D * V + D * V := add_le_add h7 h5
      _ ≤ 3 * (P * D) * V := by linarith
  · intro i x hx
    by_contra h
    exact hx (if_neg fun h' => h h'.2)

end HeisenbergDyson.Pieces
