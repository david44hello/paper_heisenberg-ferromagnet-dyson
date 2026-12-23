-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ProfilePiecesList

@[expose] public section

/-!
# The two parts of the profile at the starts of the rounds

`smoothPhi` and `pointPhi` are the two parts of the profile at the start of each round of a period.
`Feeds` lists what the interpolation inside the rounds needs of such a function: values, support,
slope and drift in each block, and the defect of one round, which is the commutator with the cutoff
up to an error of second order in the step.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame HeisenbergDyson.Heat

namespace HeisenbergDyson.Pieces

variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)} {C : FiniteRangeCoupling d}

/-! ### The numbers of one period -/

/-- The numbers of one period, and the cutoff. -/
structure Setting (C : FiniteRangeCoupling d) (K₀ β z R ρ T : ℝ) (m : ℕ)
    (χ : (Fin d → ℤ) → ℝ) : Prop where
  β1 : 1 ≤ β
  z0 : 0 ≤ z
  z1 : z ≤ 1
  βR : β ≤ R
  T1 : 1 ≤ T
  mT : m * T = β
  Tρ : T ≤ ρ
  rρ : 2 * C.range ≤ ρ
  ρβ : ρ ^ 2 ≤ β
  cut : Cut K₀ R χ

namespace Setting
variable {K₀ β z R ρ T : ℝ} {m : ℕ} {χ : (Fin d → ℤ) → ℝ} (h : Setting C K₀ β z R ρ T m χ)
include h

lemma ρ1 : 1 ≤ ρ := h.T1.trans h.Tρ

lemma R1 : 1 ≤ R := h.β1.trans h.βR

lemma ρs : ρ ≤ Real.sqrt β := Real.le_sqrt_of_sq_le h.ρβ

lemma s1 : 1 ≤ Real.sqrt β := h.ρ1.trans h.ρs

lemma sR : Real.sqrt β ≤ R := by
  refine (Real.sqrt_le_iff.mpr ⟨by linarith [h.β1], ?_⟩).trans h.βR
  nlinarith [h.β1]

lemma ρR : ρ ≤ R := h.ρs.trans h.sR

lemma range4 : 4 * (C.range : ℝ) ≤ R := by
  rcases Nat.eq_zero_or_pos C.range with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero]; linarith [h.R1]
  · have h1 : (1 : ℝ) ≤ C.range := by exact_mod_cast h0
    have h2 := h.rρ
    have h3 := h.ρβ
    have h4 := h.βR
    nlinarith

end Setting

/-- The time at the start of the round `r`, for `n` rounds in the time `T` and `N` rounds in all. -/
def clock (T : ℝ) (n N r : ℕ) : ℝ := ((min r N : ℕ) : ℝ) * (T / n)

section clock
variable {K₀ β z R ρ T : ℝ} {m n : ℕ} {χ : (Fin d → ℤ) → ℝ} (h : Setting C K₀ β z R ρ T m χ)
  (hn : 0 < n)
include h hn

lemma step_pos : 0 < T / n := div_pos (by linarith [h.T1]) (Nat.cast_pos.mpr hn)

lemma n_step : (n : ℝ) * (T / n) = T := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

lemma clock_end {r : ℕ} (hr : m * n ≤ r) : clock T n (m * n) r = β := by
  rw [clock, min_eq_right hr, Nat.cast_mul, mul_assoc, n_step h hn, h.mT]

lemma clock_mem (r : ℕ) : 0 ≤ clock T n (m * n) r ∧ clock T n (m * n) r ≤ β := by
  have h1 := step_pos h hn
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h1.le, ?_⟩
  rw [← clock_end h hn le_rfl, clock, clock, min_self]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) h1.le

lemma clock_succ {r : ℕ} (hr : r < m * n) :
    clock T n (m * n) (r + 1) = clock T n (m * n) r + T / n := by
  rw [clock, clock, min_eq_left hr.le, min_eq_left hr]
  push_cast
  ring

omit hn in
lemma block_le {i : ℕ} (hi : i < m) : (i : ℝ) * T + T ≤ β := by
  have h1 : ((i : ℝ) + 1) ≤ m := by exact_mod_cast hi
  have h2 := h.mT
  have h3 := h.T1
  nlinarith

omit hn in
lemma block_nonneg (i : ℕ) : 0 ≤ (i : ℝ) * T :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith [h.T1])

lemma clock_block {i r : ℕ} (hi : i < m) (h1 : i * n ≤ r) (h2 : r ≤ (i + 1) * n) :
    (i : ℝ) * T ≤ clock T n (m * n) r ∧ clock T n (m * n) r ≤ i * T + T := by
  have h3 : r ≤ m * n := h2.trans (Nat.mul_le_mul_right n hi)
  have h4 := step_pos h hn
  have h5 := n_step h hn
  rw [clock, min_eq_left h3]
  constructor
  · calc (i : ℝ) * T = ((i * n : ℕ) : ℝ) * (T / n) := by push_cast; rw [mul_assoc, h5]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h4.le
  · calc (r : ℝ) * (T / n) ≤ (((i + 1) * n : ℕ) : ℝ) * (T / n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2) h4.le
      _ = i * T + T := by push_cast; rw [mul_assoc, h5]; ring

end clock

/-! ### What the interpolation needs -/

/-- The conditions on the profile `Phi` at the starts of the rounds, with the slope `g i` and the
values `G i` in the block `i`, and the defect `γ i` for one unit of time. -/
structure Feeds (C : FiniteRangeCoupling d) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
    (T ε₁ : ℝ) (n m s : ℕ) (Phi : ℕ → Slots (B := B) Λ → ℝ) (x₀ : Fin d → ℤ) (R ρ γ₀ : ℝ)
    (g G : ℕ → (Fin d → ℤ) → ℝ) (γ : ℕ → Slots (B := B) Λ → ℝ) : Prop where
  unit : ∀ r x, 0 ≤ Phi r x ∧ Phi r x ≤ 1
  supp : ∀ r x, Phi r x ≠ 0 → ‖st x - x₀‖ ≤ R
  slope : ∀ i u, 0 ≤ g i u
  rate : ∀ i x, 0 ≤ γ i x ∧ γ i x ≤ γ₀
  lip : ∀ i < m, ∀ r, i * n ≤ r → r ≤ (i + 1) * n → ∀ u x y, ‖st x - u‖ ≤ ρ → ‖st y - u‖ ≤ ρ →
    |Phi r x - Phi r y| ≤ (1 + ‖st x - st y‖) * g i u
  drift : ∀ i < m, ∀ r r', i * n ≤ r → r ≤ (i + 1) * n → i * n ≤ r' → r' ≤ (i + 1) * n →
    ∀ u x, ‖st x - u‖ ≤ ρ → |Phi r x - Phi r' x| ≤ g i u
  small : ∀ i < m, ∀ u x, ‖st x - u‖ ≤ ρ → T * γ i x ≤ g i u
  step : ∀ i < m, ∀ r, i * n ≤ r → r < (i + 1) * n → ∀ x, |seamed s r (Phi r) x +
    T / n * listGen C a b w Q (seamed s r (Phi r)) x - Phi (r + 1) x| ≤ T / n * (γ i x + ε₁)
  value : ∀ i < m, ∀ r, i * n ≤ r → r ≤ (i + 1) * n → ∀ u x, ‖st x - u‖ ≤ ρ → Phi r x ≤ G i u
  where_rate : ∀ i x, γ i x ≠ 0 → ‖st x - x₀‖ ≤ R + C.range

/-! ### One step -/

lemma comm_zero {K₀ R : ℝ} {χ : (Fin d → ℤ) → ℝ} (hχ : Cut K₀ R χ) (f : (Fin d → ℤ) → ℝ)
    {y : Fin d → ℤ} (hy : ‖y‖ + C.range ≤ R / 2) :
    siteGen C (fun x => χ x * f x) y - χ y * siteGen C f y = 0 := by
  have h1 : siteGen C (fun x => χ x * f x) y = siteGen C f y := by
    unfold siteGen
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    have h2 := norm_le_range C hv
    change C.J v * (χ (y + v) * f (y + v) - χ y * f y) = _
    rw [hχ.one y (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ C.range)]),
      hχ.one (y + v) ((norm_add_le _ _).trans (by linarith)), one_mul, one_mul]
  rw [h1, hχ.one y (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ C.range)]), one_mul, sub_self]

/-- One step of the heat equation behind the cutoff. -/
lemma step_combine {q f f' L Lc τ γ A : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hτ : 0 ≤ τ)
    (hcomm : |Lc - q * L| ≤ γ) (htaylor : |f' - f - τ * L| ≤ A * τ ^ 2) :
    |q * f + τ * Lc - q * f'| ≤ τ * (γ + A * τ) := by
  have h2 : q * f + τ * Lc - q * f' = τ * (Lc - q * L) - q * (f' - f - τ * L) := by ring
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_nonneg h0]
  have h3 := mul_le_mul_of_nonneg_left hcomm hτ
  have h4 := mul_le_mul h1 htaylor (abs_nonneg _) zero_le_one
  nlinarith

lemma exp_second {t : ℝ} (ht : 0 ≤ t) : |1 - t - Real.exp (-t)| ≤ t ^ 2 := by
  have h1 := Real.add_one_le_exp (-t)
  rw [abs_le]
  constructor
  · by_cases h2 : t ≤ 1
    · have h3 := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rw [abs_neg, abs_of_nonneg ht]; exact h2)
      rw [abs_le] at h3
      nlinarith [h3.2]
    · have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      push_neg at h2
      nlinarith
  · nlinarith

/-! ### The smooth part -/

/-- The part of the later periods at the start of the round `r`. -/
def smoothPhi (C : FiniteRangeCoupling d) (χ : (Fin d → ℤ) → ℝ) (β z c T : ℝ) (n N : ℕ)
    (x₀ : Fin d → ℤ) (r : ℕ) (x : Slots (B := B) Λ) : ℝ :=
  χ (st x - x₀) * smoothPart C β z c (clock T n N r) (st x - x₀)

/-- The commutator of the smooth part with the cutoff. -/
def smoothRate (C : FiniteRangeCoupling d) (R γ₀ : ℝ) (x₀ : Fin d → ℤ) (x : Slots (B := B) Λ) : ℝ :=
  if R / 4 ≤ ‖st x - x₀‖ ∧ ‖st x - x₀‖ ≤ R + C.range then γ₀ else 0

lemma near_shift {u x x₀ : Fin d → ℤ} {ρ : ℝ} (h : ‖x - u‖ ≤ ρ) :
    ‖(x - x₀) - (u - x₀)‖ ≤ ρ := by rwa [sub_sub_sub_cancel_right]

theorem smooth_feeds (C : FiniteRangeCoupling d) (K₀ : ℝ) : ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧
    ∀ (β z c R ρ T : ℝ) (m : ℕ) (χ : (Fin d → ℤ) → ℝ), Setting C K₀ β z R ρ T m χ →
    0 ≤ c → c ≤ 1 → smoothPart C β z c 0 0 ≤ 1 →
    ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = C.S_twice →
    ∀ (Λ : Finset (Fin d → ℤ)) (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ) (Q m₀ : ℕ),
      Round C a b w σ Q m₀ →
    ∀ x₀ : Fin d → ℤ, (∀ v, ‖v - x₀‖ ≤ R + 3 * C.range → v ∈ Λ) →
    ∀ (n s : ℕ) (ε₁ : ℝ), 0 < n → A * (T / n) ≤ ε₁ →
      Feeds C a b w Q T ε₁ n m s (smoothPhi C χ β z c T n (m * n) x₀) x₀ R ρ
        (A * (β⁻¹ * R ^ (-(d : ℝ)))) (fun _ u => K * Sums.smoothW β (u - x₀))
        (fun _ u => K * Sums.smoothG β (u - x₀))
        (fun _ => smoothRate C R (A * (β⁻¹ * R ^ (-(d : ℝ)))) x₀) := by
  obtain ⟨A, hA, hspace⟩ := smooth_space C K₀
  obtain ⟨P, hP, hpath⟩ := path_bound C
  set D : ℝ := (2 * P + 1 + 1) ^ d with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by linarith)
  have h41 : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have hAD : 1 ≤ A * D := one_le_mul_of_one_le_of_one_le hA hD1
  have hPAD : A * D ≤ P * (A * D) := le_mul_of_one_le_left (by linarith) hP
  refine ⟨A, P * (A * D) * 4 ^ d, hA, one_le_mul_of_one_le_of_one_le (hAD.trans hPAD) h41, ?_⟩
  have hK1 : P * (A * D) ≤ P * (A * D) * 4 ^ d := le_mul_of_one_le_right (by linarith) h41
  have hK2 : A * 4 ^ d ≤ P * (A * D) * 4 ^ d :=
    mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by linarith) hD1).trans hPAD) (by linarith)
  intro β z c R ρ T m χ hs hc hc1 htop B _ _ hB Λ a b w σ Q m₀ hr x₀ hΛ n s ε₁ hn hε
  have hrA : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  have hmem := clock_mem hs hn
  have hsp := fun r => hspace β z c R χ hs.β1 hs.z0 hs.z1 hc hc1 hs.βR hs.range4 hs.cut
    (clock T n (m * n) r) (hmem r).1 (hmem r).2
  have hτ := step_pos hs hn
  have hβ0 : 0 < β := by linarith [hs.β1]
  have hR0 : 0 < R := by linarith [hs.R1]
  have hγ₀ : 0 ≤ A * (β⁻¹ * R ^ (-(d : ℝ))) :=
    mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.mpr hβ0.le) (Real.rpow_nonneg hR0.le _))
  have hWs : ∀ v u : Fin d → ℤ, ‖v - u‖ ≤ (2 * P + 1) * ρ →
      Sums.smoothW β v ≤ D * Sums.smoothW β u := fun v u h =>
    smoothW_shift C.hd hs.β1 (by linarith) (h.trans
      (mul_le_mul_of_nonneg_left hs.ρs (by linarith)))
  have hGs : ∀ v u : Fin d → ℤ, ‖v - u‖ ≤ (2 * P + 1) * ρ →
      Sums.smoothG β v ≤ D * Sums.smoothG β u := fun v u h =>
    smoothG_shift C.hd hs.β1 (by linarith) (h.trans
      (mul_le_mul_of_nonneg_left hs.ρs (by linarith)))
  have hρM : ρ ≤ (2 * P + 1) * ρ := le_mul_of_one_le_left (by linarith [hs.ρ1]) (by linarith)
  have hsupp : ∀ (t : ℝ) (y : Fin d → ℤ), χ y * smoothPart C β z c t y ≠ 0 → ‖y‖ ≤ R := by
    intro t y hy
    by_contra h
    exact hy (by rw [hs.cut.zero y (not_le.mp h).le, zero_mul])
  refine ⟨?_, fun r x h => hsupp _ _ h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- values
    intro r x
    obtain ⟨h1, h2, -⟩ := hsp r (st x - x₀)
    have h3 := hs.cut.unit (st x - x₀)
    exact ⟨mul_nonneg h3.1 h1, mul_le_one₀ h3.2 h1 (h2.trans htop)⟩
  · intro i u
    exact mul_nonneg (by linarith) (smoothW_pos hs.β1 _).le
  · intro i x
    unfold smoothRate
    split_ifs
    · exact ⟨hγ₀, le_rfl⟩
    · exact ⟨le_rfl, hγ₀⟩
  · -- slope
    intro i _ r _ _ u x y hx hy
    have hW := (smoothW_pos hs.β1 (u - x₀)).le
    have h1 := lip_of_steps hpath hP (mul_nonneg (by linarith : 0 ≤ A * D) hW)
      (f := fun v => χ v * smoothPart C β z c (clock T n (m * n) r) v) (u := u - x₀) (ρ := ρ)
      (fun v hv k hk => by
        refine ((hsp r v).2.2.2.1 k hk).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hWs v _ hv) (by linarith))
      (near_shift hx) (near_shift hy)
    rw [sub_sub_sub_cancel_right] at h1
    refine h1.trans ?_
    have h2 := norm_nonneg (st x - st y)
    calc P * ‖st x - st y‖ * (A * D * Sums.smoothW β (u - x₀))
        = ‖st x - st y‖ * (P * (A * D) * Sums.smoothW β (u - x₀)) := by ring
      _ ≤ (1 + ‖st x - st y‖) * (P * (A * D) * 4 ^ d * Sums.smoothW β (u - x₀)) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hK1 hW)
            (mul_nonneg (by linarith) hW) (by linarith)
  · -- drift
    intro i hi r r' h1 h2 h3 h4 u x hx
    have hW := (smoothW_pos hs.β1 (u - x₀)).le
    have hWx := (smoothW_pos hs.β1 (st x - x₀)).le
    have hb := clock_block hs hn hi h1 h2
    have hb' := clock_block hs hn hi h3 h4
    have h5 := (hsp r' (st x - x₀)).2.2.2.2.1 (clock T n (m * n) r) (hmem r).1 (hmem r).2
    have h6 := hs.cut.unit (st x - x₀)
    have h7 : |clock T n (m * n) r - clock T n (m * n) r'| ≤ Real.sqrt β := by
      rw [abs_le]
      constructor <;> linarith [hs.Tρ, hs.ρs]
    have hsq : 0 < Real.sqrt β := by linarith [hs.s1]
    unfold smoothPhi
    rw [← mul_sub, abs_mul, abs_of_nonneg h6.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) h6.2).trans (h5.trans ?_)
    calc A * |clock T n (m * n) r - clock T n (m * n) r'| *
          (Sums.smoothW β (st x - x₀) / Real.sqrt β)
        ≤ A * Real.sqrt β * (Sums.smoothW β (st x - x₀) / Real.sqrt β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by linarith))
            (div_nonneg hWx hsq.le)
      _ = A * Sums.smoothW β (st x - x₀) := by field_simp
      _ ≤ A * (D * Sums.smoothW β (u - x₀)) :=
          mul_le_mul_of_nonneg_left (hWs _ _ ((near_shift hx).trans hρM)) (by linarith)
      _ = A * D * Sums.smoothW β (u - x₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPAD.trans hK1) hW
  · -- the commutator against the slope
    intro i _ u x hx
    have hW := (smoothW_pos hs.β1 (u - x₀)).le
    unfold smoothRate
    split_ifs with h
    · have h1 : ‖u - x₀‖ ≤ ‖st x - x₀‖ + ρ := by
        have h2 : u - x₀ = (st x - x₀) - (st x - u) := by abel
        rw [h2]
        exact (norm_sub_le _ _).trans (by linarith)
      have h3 := le_smoothW C.hd hs.β1 (R := R) (u := u - x₀)
        (by linarith [hs.sR, hs.ρR, h.2, hs.range4])
      have h4 : 0 ≤ β⁻¹ * R ^ (-(d : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr hβ0.le) (Real.rpow_nonneg hR0.le _)
      calc T * (A * (β⁻¹ * R ^ (-(d : ℝ)))) = A * (T * (β⁻¹ * R ^ (-(d : ℝ)))) := by ring
        _ ≤ A * (R * (β⁻¹ * R ^ (-(d : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact mul_le_mul_of_nonneg_right (hs.Tρ.trans hs.ρR) h4
        _ = A * (β⁻¹ * (R * R ^ (-(d : ℝ)))) := by ring
        _ ≤ A * (4 ^ d * Sums.smoothW β (u - x₀)) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = A * 4 ^ d * Sums.smoothW β (u - x₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK2 hW
    · rw [mul_zero]
      exact mul_nonneg (by linarith) hW
  · -- one round
    intro i hi r _ h2 x
    have hrN : r < m * n := h2.trans_le (Nat.mul_le_mul_right n hi)
    have hseam : seamed s r (smoothPhi C χ β z c T n (m * n) x₀ r) =
        fun x : Slots (B := B) Λ => (fun y => χ y * smoothPart C β z c (clock T n (m * n) r) y)
          (st x - x₀) := by
      unfold seamed
      split_ifs
      · exact siteMean_site (fun y => χ y * smoothPart C β z c (clock T n (m * n) r) y) x₀
      · rfl
    rw [hseam, listGen_site hr hB hΛ (hsupp _)]
    set y := st x - x₀ with hy
    obtain ⟨-, -, -, -, -, htay, hcomm⟩ := hsp r y
    have h3 := htay (clock T n (m * n) (r + 1)) (hmem _).1 (hmem _).2
    rw [clock_succ hs hn hrN, add_sub_cancel_left] at h3
    have h4 : |siteGen C (fun x => χ x * smoothPart C β z c (clock T n (m * n) r) x) y -
        χ y * siteGen C (smoothPart C β z c (clock T n (m * n) r)) y| ≤
          smoothRate C R (A * (β⁻¹ * R ^ (-(d : ℝ)))) x₀ x := by
      unfold smoothRate
      rw [← hy]
      by_cases h5 : R / 4 ≤ ‖y‖
      · by_cases h6 : ‖y‖ ≤ R + C.range
        · rw [if_pos ⟨h5, h6⟩]
          rwa [if_pos h6] at hcomm
        · rw [if_neg fun h => h6 h.2]
          rwa [if_neg h6] at hcomm
      · rw [if_neg fun h => h5 h.1, comm_zero hs.cut _ (by linarith [hs.range4]), abs_zero]
    have h5 := step_combine (hs.cut.unit y).1 (hs.cut.unit y).2 hτ.le h4 h3
    unfold smoothPhi
    rw [← hy, clock_succ hs hn hrN]
    exact h5.trans (mul_le_mul_of_nonneg_left (by linarith) hτ.le)
  · -- values in a block
    intro i _ r _ _ u x hx
    have h1 := hsp r (st x - x₀)
    have h2 := hs.cut.unit (st x - x₀)
    have hG := (smoothG_pos hs.β1 (u - x₀)).le
    calc smoothPhi C χ β z c T n (m * n) x₀ r x
        ≤ smoothPart C β z c (clock T n (m * n) r) (st x - x₀) := mul_le_of_le_one_left h1.1 h2.2
      _ ≤ A * Sums.smoothG β (st x - x₀) := h1.2.2.1
      _ ≤ A * (D * Sums.smoothG β (u - x₀)) :=
          mul_le_mul_of_nonneg_left (hGs _ _ ((near_shift hx).trans hρM)) (by linarith)
      _ = A * D * Sums.smoothG β (u - x₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPAD.trans hK1) hG
  · intro i x hx
    by_contra h
    exact hx (if_neg fun h' => h h'.2)

end HeisenbergDyson.Pieces
