-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LocalMatrices
public import HeisenbergDyson.EquilibriumTorus

@[expose] public section

/-!
# The variational principle for translation-invariant interactions

A local self-adjoint matrix `h` on a finite set of sites is the energy per site, with the sign of an
exponent. The logarithm of the trace on large tori is the maximum of entropy plus energy over the
translation-invariant states.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg Filter Topology HeisenbergDyson.Entropy

namespace HeisenbergDyson

variable {d ℓ : ℕ}

/-- The matrix `A` at the sites `ι y`. -/
def placed {Y X : Type} [Fintype Y] [Fintype X] (ι : Y → X) (A : Observable Y ℓ) : Observable X ℓ :=
  fun σ τ => if ∀ x, x ∉ Set.range ι → σ x = τ x then A (σ ∘ ι) (τ ∘ ι) else 0

/-- The site `y`, counted from `x`, on the torus of side `L`. -/
def onTorus {Δ : Finset (Fin d → ℤ)} (L : ℕ) (x : HeisenbergFerromagnet.TorusSite d L) (y : Δ) :
    HeisenbergFerromagnet.TorusSite d L := x + fun j => (y.val j : ZMod L)

/-- The sum of all translates of `h` on the torus of side `L`. -/
def torusSum (L : ℕ) [NeZero L] {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) :
    Observable (HeisenbergFerromagnet.TorusSite d L) ℓ := ∑ x, placed (onTorus L x) h

/-- The logarithm of the trace per site. -/
def torusLog (n : ℕ) {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) : ℝ :=
  logTr (torusSum (evenSide n) h) / evenVolume d n

/-- The cube `{0, ..., n}^d`. -/
def corner (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (n : ℤ)

/-- **The entropy per site.** -/
def entropyDensity (ω : State d ℓ) : ℝ :=
  ⨅ n : ℕ, entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d

/-- The energy per site. -/
def energy {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) (ω : State d ℓ) : ℝ :=
  (ω.functional (loc Δ h)).re

/-- **An equilibrium state**: a translation-invariant state that maximizes entropy plus energy. -/
def IsEquilibrium {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) (ω : State d ℓ) : Prop :=
  TranslationInvariant ω ∧ ∀ ω' : State d ℓ, TranslationInvariant ω' →
    entropyDensity ω' + energy h ω' ≤ entropyDensity ω + energy h ω

/-- The mean of the local matrix `A` in the Gibbs state of the torus. -/
def torusMean (n : ℕ) {Δ Λ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) (A : Observable Λ ℓ) : ℂ :=
  (gibbs (torusSum (evenSide n) h) * placed (onTorus (evenSide n) 0) A).trace

/-! ### Entropy and energy per site of states -/

lemma corner_eq (d n : ℕ) : corner d n = boxAt d 0 (n + 1) := by
  ext x
  simp only [corner, boxAt, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ico]
  refine forall_congr' fun j => ?_
  push_cast
  omega

lemma entropy_corner (ω : State d ℓ) (n : ℕ) :
    entropy (density ω (corner d n)) = entropy (density ω (boxAt d 0 (n + 1))) := by
  rw [corner_eq]

lemma entropyDensity_le (ω : State d ℓ) (n : ℕ) :
    entropyDensity ω ≤ entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d := by
  have h := entropy_div_bddBelow ω
  simp only [← entropy_corner] at h
  exact ciInf_le h n

/-- **The entropy per site** of a translation-invariant state is a limit. -/
theorem entropy_corner_tendsto {ω : State d ℓ} (hω : TranslationInvariant ω) :
    Tendsto (fun n : ℕ => entropy (density ω (corner d n)) / ((n : ℝ) + 1) ^ d) atTop
      (𝓝 (entropyDensity ω)) := by
  unfold entropyDensity
  simp only [entropy_corner]
  exact entropy_box_tendsto hω

/-- The entropy per site is upper semicontinuous. -/
theorem entropyDensity_limit {ω : ℕ → State d ℓ} {ω₀ : State d ℓ}
    (hl : ∀ A, Tendsto (fun k => (ω k).functional A) atTop (𝓝 (ω₀.functional A)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, entropyDensity (ω k) ≤ entropyDensity ω₀ + ε := by
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (show entropyDensity ω₀ < entropyDensity ω₀ + ε / 2 by linarith)
  have hN : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
  have h := entropy_limit (fun k => density_isDensity (ω k) (corner d n)) (ρ₀ := density ω₀ (corner d n))
    (fun i j => hl _) (mul_pos (half_pos hε) hN)
  filter_upwards [h] with k hk
  refine (entropyDensity_le (ω k) n).trans ?_
  rw [div_lt_iff₀ hN] at hn
  rw [div_le_iff₀ hN]
  linarith

lemma energy_tendsto {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) {ω : ℕ → State d ℓ} {ω₀ : State d ℓ}
    (hl : ∀ A, Tendsto (fun k => (ω k).functional A) atTop (𝓝 (ω₀.functional A))) :
    Tendsto (fun k => energy h (ω k)) atTop (𝓝 (energy h ω₀)) :=
  (Complex.continuous_re.tendsto _).comp (hl _)

lemma translationInvariant_limit {ω : ℕ → State d ℓ} {ω₀ : State d ℓ}
    (hω : ∀ k, TranslationInvariant (ω k))
    (hl : ∀ A, Tendsto (fun k => (ω k).functional A) atTop (𝓝 (ω₀.functional A))) :
    TranslationInvariant ω₀ := fun x A =>
  tendsto_nhds_unique (hl (translation d ℓ x A)) (by simpa only [hω _ x A] using hl A)

/-- A limit of invariant states that almost maximize entropy plus energy is an equilibrium state. -/
theorem isEquilibrium_limit {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} {ω : ℕ → State d ℓ}
    {ω₀ : State d ℓ} (hω : ∀ k, TranslationInvariant (ω k))
    (hl : ∀ A, Tendsto (fun k => (ω k).functional A) atTop (𝓝 (ω₀.functional A)))
    (hm : ∀ ω' : State d ℓ, TranslationInvariant ω' → ∀ ε > 0, ∀ᶠ k in atTop,
      entropyDensity ω' + energy h ω' ≤ entropyDensity (ω k) + energy h (ω k) + ε) :
    IsEquilibrium h ω₀ := by
  refine ⟨translationInvariant_limit hω hl, fun ω' hω' => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have h3 : 0 < ε / 3 := by linarith
  have he := (tendsto_order.mp (energy_tendsto h hl)).2 (energy h ω₀ + ε / 3) (by linarith)
  obtain ⟨k, h1, h2, h4⟩ := ((hm ω' hω' _ h3).and ((entropyDensity_limit hl h3).and he)).exists
  linarith

/-! ### Mixtures -/

lemma mix_apply {ω ω₁ ω₂ : State d ℓ} {s : ℝ}
    (hω : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional)
    (A : QuasiLocal d ℓ) : ω.functional A =
      (s : ℂ) * ω₁.functional A + ((1 - s : ℝ) : ℂ) * ω₂.functional A := by
  rw [hω]
  rfl

lemma translationInvariant_mix {ω ω₁ ω₂ : State d ℓ} (h₁ : TranslationInvariant ω₁)
    (h₂ : TranslationInvariant ω₂) {s : ℝ}
    (hω : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional) :
    TranslationInvariant ω := by
  intro x A
  rw [mix_apply hω, mix_apply hω, h₁ x A, h₂ x A]

lemma energy_mix {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) {ω ω₁ ω₂ : State d ℓ} {s : ℝ}
    (hω : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional) :
    energy h ω = s * energy h ω₁ + (1 - s) * energy h ω₂ := by
  unfold energy
  rw [mix_apply hω, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- **The entropy per site is affine** on the translation-invariant states. In dimension zero there is
only one site and this is false. -/
theorem entropyDensity_mix (hd : 1 ≤ d) {ω ω₁ ω₂ : State d ℓ} (h₁ : TranslationInvariant ω₁)
    (h₂ : TranslationInvariant ω₂) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hω : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional) :
    entropyDensity ω = s * entropyDensity ω₁ + (1 - s) * entropyDensity ω₂ := by
  have hρ (n : ℕ) : density ω (corner d n) = (s : ℂ) • density ω₁ (corner d n) +
      ((1 - s : ℝ) : ℂ) • density ω₂ (corner d n) := by
    ext i j
    simp only [density, hω]
    rfl
  have hm (n : ℕ) := entropy_mix (density_isDensity ω₁ (corner d n)) (density_isDensity ω₂ (corner d n))
    h0 h1
  simp only [← hρ] at hm
  have hl := ((entropy_corner_tendsto h₁).const_mul s).add ((entropy_corner_tendsto h₂).const_mul (1 - s))
  have hN : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := hl.add (hN.const_div_atTop (Real.log 2))
  rw [add_zero] at h2
  have hω' := entropy_corner_tendsto (translationInvariant_mix h₁ h₂ hω)
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' hω' h2 fun n => ?_
    have hN : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
    rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (hm n).2 hN.le
  · refine le_of_tendsto_of_tendsto' hl hω' fun n => ?_
    have hN : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (hm n).1 hN.le

/-- **The equilibrium states are a face** of the translation-invariant states. -/
theorem equilibrium_face_of_pos (hd : 1 ≤ d) {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ}
    {ω ω₁ ω₂ : State d ℓ} (h₁ : TranslationInvariant ω₁) (h₂ : TranslationInvariant ω₂) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1)
    (hω : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional) :
    IsEquilibrium h ω ↔ IsEquilibrium h ω₁ ∧ IsEquilibrium h ω₂ := by
  have he := energy_mix h hω
  have hs := entropyDensity_mix hd h₁ h₂ h0.le h1.le hω
  have h3 : 0 < 1 - s := by linarith
  constructor
  · intro hE
    have e₁ := hE.2 ω₁ h₁
    have e₂ := hE.2 ω₂ h₂
    refine ⟨⟨h₁, fun ω' hω' => (hE.2 ω' hω').trans ?_⟩, ⟨h₂, fun ω' hω' => (hE.2 ω' hω').trans ?_⟩⟩
    · refine le_of_mul_le_mul_left ?_ h0
      nlinarith [mul_le_mul_of_nonneg_left e₂ h3.le]
    · refine le_of_mul_le_mul_left ?_ h3
      nlinarith [mul_le_mul_of_nonneg_left e₁ h0.le]
  · rintro ⟨e₁, e₂⟩
    refine ⟨translationInvariant_mix h₁ h₂ hω, fun ω' hω' => ?_⟩
    have f₁ := mul_le_mul_of_nonneg_left (e₁.2 ω' hω') h0.le
    have f₂ := mul_le_mul_of_nonneg_left (e₂.2 ω' hω') h3.le
    rw [he, hs]
    linarith

/-! ### Matrices at given sites -/

lemma placed_comp {Y X X' : Type} [Fintype Y] [Fintype X] [Fintype X'] (e : X ≃ X') (ι : Y → X)
    (A : Observable Y ℓ) : placed (e ∘ ι) A =
      Matrix.reindex (e.arrowCongr (Equiv.refl _)) (e.arrowCongr (Equiv.refl _)) (placed ι A) := by
  ext σ τ
  change (if ∀ x, x ∉ Set.range (e ∘ ι) → σ x = τ x then A (σ ∘ (e ∘ ι)) (τ ∘ (e ∘ ι)) else 0) =
    if ∀ x, x ∉ Set.range ι → σ (e x) = τ (e x) then A ((σ ∘ e) ∘ ι) ((τ ∘ e) ∘ ι) else 0
  have h : (∀ x, x ∉ Set.range (e ∘ ι) → σ x = τ x) ↔
      ∀ x, x ∉ Set.range ι → σ (e x) = τ (e x) := by
    rw [← e.forall_congr_right]
    simp
  simp only [h]
  rfl

lemma placed_equiv {Y Y' X : Type} [Fintype Y] [Fintype Y'] [Fintype X] (e : Y ≃ Y') (ι : Y' → X)
    (A : Observable Y ℓ) : placed ι (fun σ τ => A (σ ∘ e) (τ ∘ e)) = placed (ι ∘ e) A := by
  ext σ τ
  simp only [placed, e.surjective.range_comp]
  rfl

lemma placed_isHermitian {Y X : Type} [Fintype Y] [Fintype X] (ι : Y → X) {A : Observable Y ℓ}
    (hA : A.IsHermitian) : (placed ι A).IsHermitian := by
  ext σ τ
  have h : (∀ x, x ∉ Set.range ι → τ x = σ x) ↔ ∀ x, x ∉ Set.range ι → σ x = τ x :=
    forall₂_congr fun _ _ => eq_comm
  simp only [Matrix.conjTranspose_apply, placed, h]
  split_ifs
  · exact hA.apply _ _
  · simp

lemma widen_eq_placed {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ') (A : Observable Λ ℓ) :
    widen h A = placed (fun x : Λ => (⟨x.val, h x.property⟩ : Λ')) A := by
  ext σ τ
  have h1 : (∀ y : Λ', y ∉ Set.range (fun x : Λ => (⟨x.val, h x.property⟩ : Λ')) → σ y = τ y) ↔
      ∀ y : Λ', y.val ∉ Λ → σ y = τ y := by
    refine forall_congr' fun y => ?_
    have h2 : y ∈ Set.range (fun x : Λ => (⟨x.val, h x.property⟩ : Λ')) ↔ y.val ∈ Λ := by
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · exact fun hy => ⟨⟨y.val, hy⟩, rfl⟩
    rw [h2]
  simp only [placed, h1]
  rfl

section Torus
variable {L : ℕ} [NeZero L]

lemma placed_box {Λ : Finset (Fin d → ℤ)} {c : ℤ} (h : Λ ⊆ boxAt d c L) (A : Observable Λ ℓ) :
    placed (onTorus L 0) A = Matrix.reindex (confEquiv c L) (confEquiv c L) (widen h A) := by
  rw [widen_eq_placed, confEquiv, ← placed_comp]
  congr 1
  funext y
  exact zero_add _

/-- The mean of a local matrix in the density matrix of a state on the torus. -/
lemma wrap_mean (ω : State d ℓ) {c : ℤ} {Λ : Finset (Fin d → ℤ)} (h : Λ ⊆ boxAt d c L)
    (A : Observable Λ ℓ) :
    (wrap ω c L * placed (onTorus L 0) A).trace = ω.functional (loc Λ A) := by
  rw [placed_box h, wrap_trace]

lemma placed_moved (z : HeisenbergFerromagnet.TorusSite d L) (x : Fin d → ℤ)
    {Λ : Finset (Fin d → ℤ)} (A : Observable Λ ℓ) :
    placed (onTorus L z) (moved x A) = placed (onTorus L (z + toTorus L x)) A := by
  refine (placed_equiv (shiftEquiv x Λ) (onTorus L z) A).trans ?_
  congr 1
  funext y j
  change z j + ((x j + y.val j : ℤ) : ZMod L) = z j + (x j : ZMod L) + (y.val j : ZMod L)
  push_cast
  ring

/-- Relabeling by a translation of the torus. -/
def shiftConf (ℓ : ℕ) (z : HeisenbergFerromagnet.TorusSite d L) :
    (HeisenbergFerromagnet.TorusSite d L → Fin (ℓ + 1)) ≃
      (HeisenbergFerromagnet.TorusSite d L → Fin (ℓ + 1)) :=
  (Equiv.addLeft z).arrowCongr (Equiv.refl _)

lemma placed_shift (z x : HeisenbergFerromagnet.TorusSite d L) {Λ : Finset (Fin d → ℤ)}
    (A : Observable Λ ℓ) : placed (onTorus L (z + x)) A =
      Matrix.reindex (shiftConf ℓ z) (shiftConf ℓ z) (placed (onTorus L x) A) := by
  rw [shiftConf, ← placed_comp]
  congr 1
  funext y
  exact add_assoc _ _ _

lemma torusSum_shift (z : HeisenbergFerromagnet.TorusSite d L) {Δ : Finset (Fin d → ℤ)}
    (h : Observable Δ ℓ) :
    Matrix.reindex (shiftConf ℓ z) (shiftConf ℓ z) (torusSum L h) = torusSum L h := by
  have h1 : Matrix.reindex (shiftConf ℓ z) (shiftConf ℓ z) (torusSum L h) =
      ∑ x, Matrix.reindex (shiftConf ℓ z) (shiftConf ℓ z) (placed (onTorus L x) h) :=
    map_sum (Matrix.reindexLinearEquiv ℂ ℂ (shiftConf ℓ z) (shiftConf ℓ z)) _ _
  rw [h1]
  simp only [← placed_shift]
  exact Equiv.sum_comp (Equiv.addLeft z) fun x => placed (onTorus L x) h

/-- The Gibbs state of the torus is translation invariant. -/
lemma gibbs_mean (z : HeisenbergFerromagnet.TorusSite d L) {Δ Λ : Finset (Fin d → ℤ)}
    (h : Observable Δ ℓ) (A : Observable Λ ℓ) :
    (gibbs (torusSum L h) * placed (onTorus L z) A).trace =
      (gibbs (torusSum L h) * placed (onTorus L 0) A).trace := by
  have h1 := placed_shift z 0 A
  rw [add_zero] at h1
  have h2 := relabel_gibbs (shiftConf ℓ z) (torusSum L h)
  rw [torusSum_shift] at h2
  rw [h1]
  conv_lhs => rw [h2]
  rw [relabel_mul, relabel_trace]

lemma torusSum_isHermitian {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian) :
    (torusSum L h).IsHermitian := by
  unfold torusSum
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => placed_isHermitian _ hh

/-- Every density matrix on the torus gives bounded means at every place. -/
lemma mean_bound {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) {c : ℤ} (hc : Δ ⊆ boxAt d c L)
    {ρ : Observable (HeisenbergFerromagnet.TorusSite d L) ℓ} (hρ : IsDensity ρ)
    (x : HeisenbergFerromagnet.TorusSite d L) :
    ‖(ρ * placed (onTorus L x) h).trace‖ ≤ 4 * ‖loc Δ h‖ := by
  obtain ⟨ω, hω⟩ := exists_wrap c L (isDensity_reindex (shiftConf ℓ x).symm hρ)
  have h1 : ρ = Matrix.reindex (shiftConf ℓ x) (shiftConf ℓ x) (wrap ω c L) := by
    rw [hω]
    ext σ τ
    simp
  have h2 := placed_shift x 0 h
  rw [add_zero] at h2
  rw [h1, h2, relabel_mul, relabel_trace, wrap_mean ω hc]
  exact (ω.functional.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (state_norm_bound ω) (norm_nonneg _))

end Torus

/-! ### The upper bound -/

private lemma evenVolume_pos (d n : ℕ) : 0 < evenVolume d n := by
  unfold evenVolume evenSide
  positivity

/-- The logarithm of the trace is the entropy plus the energy of the Gibbs state. -/
lemma torusLog_eq (n : ℕ) {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian) :
    torusLog n h = entropy (gibbs (torusSum (evenSide n) h)) / evenVolume d n +
      (torusMean n h h).re := by
  have h1 := entropy_gibbs (torusSum_isHermitian (L := evenSide n) hh)
  have h2 : (gibbs (torusSum (evenSide n) h) * torusSum (evenSide n) h).trace =
      (evenVolume d n : ℂ) * torusMean n h h := by
    conv_lhs => enter [1, 2]; rw [torusSum]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp only [gibbs_mean]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul]
    simp [evenVolume, torusMean]
  rw [torusLog, ← h1, h2, Complex.re_ofReal_mul, add_div,
    mul_div_cancel_left₀ _ (evenVolume_pos d n).ne']

/-- A state with the Gibbs density of the torus on the centered cube. -/
lemma exists_torusState (n : ℕ) {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian) :
    ∃ ω : State d ℓ, wrap ω (-((n : ℤ) + 1)) (evenSide n) = gibbs (torusSum (evenSide n) h) :=
  exists_wrap _ _ (gibbs_density (torusSum_isHermitian hh))

section TorusState
variable {n : ℕ} {Δ Λ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} {ω : State d ℓ}

lemma torusState_mean
    (hω : wrap ω (-((n : ℤ) + 1)) (evenSide n) = gibbs (torusSum (evenSide n) h))
    (hΛ : Λ ⊆ boxAt d (-((n : ℤ) + 1)) (evenSide n)) (A : Observable Λ ℓ) :
    ω.functional (loc Λ A) = torusMean n h A := by
  rw [← wrap_mean ω hΛ, hω, torusMean]

lemma torusState_translation
    (hω : wrap ω (-((n : ℤ) + 1)) (evenSide n) = gibbs (torusSum (evenSide n) h)) (x : Fin d → ℤ)
    (hΛ : Λ ⊆ boxAt d (-((n : ℤ) + 1)) (evenSide n))
    (hx : Λ.map (addLeftEmbedding x) ⊆ boxAt d (-((n : ℤ) + 1)) (evenSide n)) (A : Observable Λ ℓ) :
    ω.functional (translation d ℓ x (loc Λ A)) = ω.functional (loc Λ A) := by
  rw [translation_loc, torusState_mean hω hx, torusState_mean hω hΛ, torusMean, placed_moved,
    gibbs_mean, torusMean]

lemma torusState_entropy
    (hω : wrap ω (-((n : ℤ) + 1)) (evenSide n) = gibbs (torusSum (evenSide n) h)) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n + 1) : entropy (gibbs (torusSum (evenSide n) h)) / evenVolume d n ≤
      filled d m (evenSide n) * (entropy (density ω (boxAt d 0 m)) / (m : ℝ) ^ d) +
        (1 - filled d m (evenSide n)) * Real.log (ℓ + 1) := by
  rw [← hω, entropy_wrap, evenVolume]
  refine box_entropy_le ω _ hm (Nat.pos_of_ne_zero (NeZero.ne _)) fun x hx =>
    (entropy_translate ω x fun A => torusState_translation hω x ?_ hx A).le
  intro y hy
  rw [mem_boxAt] at hy ⊢
  intro j
  have := hy j
  unfold evenSide
  push_cast
  omega

end TorusState

lemma translationInvariant_of_local {ω : State d ℓ}
    (h : ∀ (x : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ),
      ω.functional (translation d ℓ x (loc Λ A)) = ω.functional (loc Λ A)) :
    TranslationInvariant ω := by
  intro x A
  have hc : Continuous fun B => ω.functional (translation d ℓ x B) :=
    ω.functional.continuous.comp (translationLinear d ℓ x).continuous
  have hcl : IsClosed {B | ω.functional (translation d ℓ x B) = ω.functional B} :=
    isClosed_eq hc ω.functional.continuous
  have hA : A ∈ closure {B | ω.functional (translation d ℓ x B) = ω.functional B} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨Λ, B, hB⟩ := loc_dense A hε
    exact ⟨loc Λ B, h x Λ B, by rwa [dist_eq_norm]⟩
  rwa [hcl.closure_eq] at hA

/-- The entropy of the Gibbs states of the tori is at most the entropy per site of the limit. -/
lemma torus_entropy_upper {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} {η : ℕ → State d ℓ}
    (hη : ∀ n, wrap (η n) (-((n : ℤ) + 1)) (evenSide n) = gibbs (torusSum (evenSide n) h))
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {ω : State d ℓ}
    (hl : ∀ A, Tendsto (fun k => (η (κ k)).functional A) atTop (𝓝 (ω.functional A)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      entropy (gibbs (torusSum (evenSide (κ k)) h)) / evenVolume d (κ k) ≤ entropyDensity ω + ε := by
  obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (show entropyDensity ω < entropyDensity ω + ε / 4 by linarith)
  have hN : (0 : ℝ) < ((m : ℝ) + 1) ^ d := by positivity
  rw [entropy_corner, div_lt_iff₀ hN] at hm
  have h1 := entropy_limit (fun k => density_isDensity (η (κ k)) (boxAt d 0 (m + 1)))
    (ρ₀ := density ω (boxAt d 0 (m + 1))) (fun i j => hl _) (mul_pos (by linarith : 0 < ε / 4) hN)
  have hside : Tendsto (fun k => evenSide (κ k)) atTop atTop :=
    tendsto_atTop_mono (fun k => by unfold evenSide; omega) hκ
  have hf := (filled_tendsto d (Nat.succ_pos m)).comp hside
  have h2 := (hf.mul_const (entropyDensity ω + ε / 2)).add
    ((tendsto_const_nhds (x := (1 : ℝ)).sub hf).mul_const (Real.log (ℓ + 1)))
  rw [one_mul, sub_self, zero_mul, add_zero] at h2
  filter_upwards [h1, (tendsto_order.mp h2).2 (entropyDensity ω + ε) (by linarith),
    hκ.eventually_ge_atTop m] with k h3 h4 h5
  refine (torusState_entropy (hη _) (Nat.succ_pos m) (by omega)).trans (le_trans ?_ h4.le)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (filled_nonneg _ _ _)) le_rfl
  push_cast
  rw [div_le_iff₀ hN]
  linarith

/-- **The upper bound.** The Gibbs states of the tori have a cluster point whose entropy plus energy
bounds the logarithm of the trace. -/
theorem torus_upper {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian) {κ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) : ∃ (ω : State d ℓ) (κ' : ℕ → ℕ), StrictMono κ' ∧
      TranslationInvariant ω ∧ (∀ (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ),
        Tendsto (fun k => torusMean (κ (κ' k)) h A) atTop (𝓝 (ω.functional (loc Λ A)))) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, torusLog (κ (κ' k)) h ≤ entropyDensity ω + energy h ω + ε := by
  choose η hη using fun n => exists_torusState (d := d) n hh
  obtain ⟨ω, κ', hκ', hl⟩ := state_subsequence fun k => η (κ k)
  have hκκ : Tendsto (fun k => κ (κ' k)) atTop atTop := hκ.comp hκ'.tendsto_atTop
  have hmean (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ) :
      Tendsto (fun k => torusMean (κ (κ' k)) h A) atTop (𝓝 (ω.functional (loc Λ A))) := by
    refine (hl (loc Λ A)).congr' ?_
    filter_upwards [hκκ.eventually (eventually_subset Λ)] with k hk
    exact torusState_mean (hη _) hk A
  refine ⟨ω, κ', hκ', translationInvariant_of_local fun x Λ A => ?_, hmean, fun ε hε => ?_⟩
  · refine tendsto_nhds_unique (hl _) ((hl (loc Λ A)).congr' ?_)
    filter_upwards [hκκ.eventually (eventually_subset Λ),
      hκκ.eventually (eventually_subset (Λ.map (addLeftEmbedding x)))] with k h1 h2
    exact (torusState_translation (hη _) x h1 h2 A).symm
  · have h1 := torus_entropy_upper hη hκκ hl (half_pos hε)
    have h2 : Tendsto (fun k => (torusMean (κ (κ' k)) h h).re) atTop (𝓝 (energy h ω)) :=
      (Complex.continuous_re.tendsto _).comp (hmean Δ h)
    filter_upwards [h1, (tendsto_order.mp h2).2 (energy h ω + ε / 2) (by linarith)] with k h3 h4
    rw [torusLog_eq _ hh]
    linarith

/-! ### The lower bound -/

lemma entropyDensity_mul_le (ω : State d ℓ) {L : ℕ} (hL : 0 < L) :
    entropyDensity ω * (L : ℝ) ^ d ≤ entropy (density ω (boxAt d 0 L)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have h := entropyDensity_le ω k
  rw [entropy_corner, le_div_iff₀ (by positivity)] at h
  push_cast
  exact h

/-- The term of the energy at a place where it does not wrap around the torus. -/
lemma wrap_inner {L : ℕ} [NeZero L] {ω : State d ℓ} (hω : TranslationInvariant ω)
    {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) {y : Fin d → ℤ}
    (hy : Δ.map (addLeftEmbedding y) ⊆ boxAt d 0 L) :
    (wrap ω 0 L * placed (onTorus L (toTorus L y)) h).trace = ω.functional (loc Δ h) := by
  have h1 := placed_moved (0 : HeisenbergFerromagnet.TorusSite d L) y h
  rw [zero_add] at h1
  rw [← h1, wrap_mean ω hy, ← translation_loc, hω]

/-- The energy of an invariant state on the torus. -/
lemma wrap_energy {L R : ℕ} [NeZero L] {ω : State d ℓ} (hω : TranslationInvariant ω)
    {Δ : Finset (Fin d → ℤ)} (h : Observable Δ ℓ) {c : ℤ} (hc : Δ ⊆ boxAt d c L)
    (hR : ∀ x ∈ Δ, ∀ j, -(R : ℤ) ≤ x j ∧ x j ≤ R) :
    ((L - 2 * R : ℕ) : ℝ) ^ d * (energy h ω + 4 * ‖loc Δ h‖) - (L : ℝ) ^ d * (4 * ‖loc Δ h‖) ≤
      (wrap ω 0 L * torusSum L h).trace.re := by
  set C := 4 * ‖loc Δ h‖
  let f : HeisenbergFerromagnet.TorusSite d L → ℝ := fun x =>
    (wrap ω 0 L * placed (onTorus L x) h).trace.re + C
  have hf (x) : 0 ≤ f x := by
    have h1 := mean_bound h hc (wrap_isDensity ω 0 L) x
    have h2 := (abs_le.mp (Complex.abs_re_le_norm (wrap ω 0 L * placed (onTorus L x) h).trace)).1
    change 0 ≤ (wrap ω 0 L * placed (onTorus L x) h).trace.re + C
    linarith
  have hsum : ∑ x, f x = (wrap ω 0 L * torusSum L h).trace.re + (L : ℝ) ^ d * C := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, torusSum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hin (y : Fin d → ℤ) (hy : y ∈ boxAt d R (L - 2 * R)) :
      y ∈ boxAt d 0 L ∧ Δ.map (addLeftEmbedding y) ⊆ boxAt d 0 L := by
    rw [mem_boxAt] at hy
    constructor
    · rw [mem_boxAt]
      intro j
      have := hy j
      omega
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      rw [mem_boxAt]
      intro j
      have h1 := hy j
      have h2 := hR x hx j
      change 0 ≤ y j + x j ∧ y j + x j < 0 + L
      omega
  have hinj : Set.InjOn (toTorus L) (boxAt d R (L - 2 * R) : Set (Fin d → ℤ)) := by
    intro y hy y' hy' hyy
    exact congrArg Subtype.val ((toTorus_bijective 0 L).1
      (a₁ := ⟨y, (hin y hy).1⟩) (a₂ := ⟨y', (hin y' hy').1⟩) hyy)
  have hgood : ∑ x ∈ (boxAt d R (L - 2 * R)).image (toTorus L), f x =
      ((L - 2 * R : ℕ) : ℝ) ^ d * (energy h ω + C) := by
    rw [Finset.sum_image hinj, Finset.sum_congr rfl fun y hy => ?_, Finset.sum_const, card_boxAt,
      nsmul_eq_mul, Nat.cast_pow]
    change (wrap ω 0 L * placed (onTorus L (toTorus L y)) h).trace.re + C = _
    rw [wrap_inner hω h (hin y hy).2]
    rfl
  have h3 : ∑ x ∈ (boxAt d R (L - 2 * R)).image (toTorus L), f x ≤ ∑ x, f x :=
    Finset.sum_le_univ_sum_of_nonneg hf
  rw [hgood, hsum] at h3
  linarith

/-- **The lower bound.** -/
theorem torus_lower {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian) {ω : State d ℓ}
    (hω : TranslationInvariant ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, entropyDensity ω + energy h ω - ε ≤ torusLog n h := by
  obtain ⟨R, hR⟩ := exists_radius Δ
  set C := 4 * ‖loc Δ h‖
  have hr : Tendsto (fun n : ℕ => (((evenSide n - 2 * R : ℕ) : ℝ) / evenSide n) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - ((2 * R : ℕ) : ℝ) / evenSide n) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => evenSide n) atTop atTop :=
        tendsto_atTop_mono (fun n => by change n ≤ 2 * (n + 1); omega) tendsto_id
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_div_atTop_nhds_zero_nat ((2 * R : ℕ) : ℝ)).comp h2)
    have h3 := h1.pow d
    rw [one_pow] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop R] with n hn
    have h4 : (0 : ℝ) < evenSide n := by unfold evenSide; positivity
    rw [Nat.cast_sub (by unfold evenSide; omega), sub_div, div_self h4.ne']
  have hlim := (hr.mul_const (energy h ω + C)).const_add (entropyDensity ω)
  rw [one_mul] at hlim
  filter_upwards [(tendsto_order.mp hlim).1 (entropyDensity ω + (energy h ω + C) - ε) (by linarith),
    eventually_subset Δ] with n hn hc
  have hV := evenVolume_pos d n
  have h1 := entropy_add_le (wrap_isDensity ω 0 (evenSide n)) (torusSum_isHermitian (L := evenSide n) hh)
  have h2 := wrap_energy hω h hc hR
  have h3 := entropyDensity_mul_le ω (Nat.pos_of_ne_zero (NeZero.ne (evenSide n)))
  rw [entropy_wrap] at h1
  have h4 : (((evenSide n - 2 * R : ℕ) : ℝ) / evenSide n) ^ d * evenVolume d n =
      ((evenSide n - 2 * R : ℕ) : ℝ) ^ d := by
    rw [div_pow]
    exact div_mul_cancel₀ _ hV.ne'
  rw [torusLog, le_div_iff₀ hV]
  have h5 := mul_le_mul_of_nonneg_right hn.le hV.le
  rw [add_mul, mul_right_comm, h4] at h5
  change entropyDensity ω * evenVolume d n ≤ _ at h3
  change ((evenSide n - 2 * R : ℕ) : ℝ) ^ d * (energy h ω + C) - evenVolume d n * C ≤ _ at h2
  nlinarith

/-! ### The variational principle -/

lemma isEquilibrium_of_upper {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian)
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {ω : State d ℓ} (hω : TranslationInvariant ω)
    (hu : ∀ ε > 0, ∀ᶠ k in atTop, torusLog (κ k) h ≤ entropyDensity ω + energy h ω + ε) :
    IsEquilibrium h ω := by
  refine ⟨hω, fun ω' hω' => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨k, h1, h2⟩ :=
    ((hu _ (half_pos hε)).and (hκ.eventually (torus_lower hh hω' (half_pos hε)))).exists
  linarith

/-- The variational principle in every dimension. -/
theorem variational_principle₀ {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ}
    (hh : h.IsHermitian) : ∃ P : ℝ, Tendsto (fun n => torusLog n h) atTop (𝓝 P) ∧
      (∀ ω : State d ℓ, TranslationInvariant ω → entropyDensity ω + energy h ω ≤ P) ∧
      ∃ ω : State d ℓ, IsEquilibrium h ω ∧ entropyDensity ω + energy h ω = P := by
  obtain ⟨ω, κ₀, hκ₀, hω, -, hu⟩ := torus_upper (d := d) hh tendsto_id
  have hE := isEquilibrium_of_upper hh hκ₀.tendsto_atTop hω hu
  refine ⟨entropyDensity ω + energy h ω, ?_, hE.2, ω, hE, rfl⟩
  refine tendsto_of_subseq_tendsto fun κ hκ => ?_
  obtain ⟨ω', κ', hκ', hω', -, hu'⟩ := torus_upper (d := d) hh hκ
  have hκκ : Tendsto (fun k => κ (κ' k)) atTop atTop := hκ.comp hκ'.tendsto_atTop
  refine ⟨κ', tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · filter_upwards [hκκ.eventually (torus_lower hh hω
      (half_pos (sub_pos.mpr ha)))] with k hk
    linarith
  · filter_upwards [hu' _ (half_pos (sub_pos.mpr ha))] with k hk
    have := hE.2 ω' hω'
    linarith

/-- **The variational principle.** -/
theorem variational_principle (hd : 1 ≤ d) {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ}
    (hh : h.IsHermitian) : ∃ P : ℝ, Tendsto (fun n => torusLog n h) atTop (𝓝 P) ∧
      (∀ ω : State d ℓ, TranslationInvariant ω → entropyDensity ω + energy h ω ≤ P) ∧
      ∃ ω : State d ℓ, IsEquilibrium h ω ∧ entropyDensity ω + energy h ω = P := by
  exact variational_principle₀ hh

/-- **The local limits of the Gibbs states of the tori are equilibrium states.** -/
theorem torus_cluster (hd : 1 ≤ d) {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) : ∃ (ω : State d ℓ) (κ' : ℕ → ℕ), StrictMono κ' ∧
      IsEquilibrium h ω ∧ ∀ (Λ : Finset (Fin d → ℤ)) (A : Observable Λ ℓ),
        Tendsto (fun k => torusMean (κ (κ' k)) h A) atTop (𝓝 (ω.functional (loc Λ A))) := by
  obtain ⟨ω, κ', hκ', hω, hm, hu⟩ := torus_upper (d := d) hh hκ.tendsto_atTop
  exact ⟨ω, κ', hκ', isEquilibrium_of_upper hh (hκ.tendsto_atTop.comp hκ'.tendsto_atTop) hω hu, hm⟩

/-! ### The tangent formula -/

lemma energy_line {Δ : Finset (Fin d → ℤ)} (h a : Observable Δ ℓ) (t : ℝ) (ω : State d ℓ) :
    energy (h + (t : ℂ) • a) ω = energy h ω + t * energy a ω := by
  have h1 := map_add (meanMap ω Δ) h ((t : ℂ) • a)
  rw [map_smul, smul_eq_mul] at h1
  change (meanMap ω Δ (h + (t : ℂ) • a)).re = _
  rw [h1, Complex.add_re, Complex.re_ofReal_mul]
  rfl

lemma line_isHermitian {Δ : Finset (Fin d → ℤ)} {h a : Observable Δ ℓ} (hh : h.IsHermitian)
    (ha : a.IsHermitian) (t : ℝ) : (h + (t : ℂ) • a).IsHermitian := by
  refine hh.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ha]
  simp

/-- The limit is the value at every equilibrium state. -/
lemma equilibrium_value {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} (hh : h.IsHermitian) {P : ℝ}
    (hP : Tendsto (fun n => torusLog (d := d) n h) atTop (𝓝 P)) {ω : State d ℓ}
    (hω : IsEquilibrium h ω) : entropyDensity ω + energy h ω = P := by
  obtain ⟨P', hP', hle, ω', hω', h1⟩ := variational_principle₀ (d := d) hh
  rw [tendsto_nhds_unique hP hP']
  exact le_antisymm (hle ω hω.1) (h1 ▸ hω.2 ω' hω'.1)

/-- Equilibrium states for `h + t a` cluster at equilibrium states for `h` as `t` tends to zero. -/
lemma line_cluster {Δ : Finset (Fin d → ℤ)} {h a : Observable Δ ℓ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) {ω : ℕ → State d ℓ}
    (hω : ∀ k, IsEquilibrium (h + (t k : ℂ) • a) (ω k)) :
    ∃ (ω₀ : State d ℓ) (κ : ℕ → ℕ), StrictMono κ ∧ IsEquilibrium h ω₀ ∧
      Tendsto (fun k => energy a (ω (κ k))) atTop (𝓝 (energy a ω₀)) := by
  obtain ⟨ω₀, κ, hκ, hl⟩ := state_subsequence ω
  have ha := energy_tendsto a hl
  refine ⟨ω₀, κ, hκ, isEquilibrium_limit (fun k => (hω (κ k)).1) hl fun ω' hω' ε hε => ?_, ha⟩
  have h1 := (ht.comp hκ.tendsto_atTop).mul (ha.sub_const (energy a ω'))
  rw [zero_mul] at h1
  filter_upwards [(tendsto_order.mp h1).2 ε hε] with k hk
  have h2 := (hω (κ k)).2 ω' hω'
  rw [energy_line, energy_line] at h2
  simp only [Function.comp_apply, mul_sub] at hk
  linarith

/-- **The tangent formula.** The derivative of the pressure in the direction `a` is the maximal mean of
`a` in the equilibrium states. -/
theorem tangent_formula (hd : 1 ≤ d) {Δ : Finset (Fin d → ℤ)} {h a : Observable Δ ℓ}
    (hh : h.IsHermitian) (ha : a.IsHermitian) {P : ℝ → ℝ}
    (hP : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => torusLog n (h + (t : ℂ) • a)) atTop (𝓝 (P t))) :
    ∃ ω : State d ℓ, IsEquilibrium h ω ∧ (∀ ω', IsEquilibrium h ω' → energy a ω' ≤ energy a ω) ∧
      Tendsto (fun t : ℝ => (P t - P 0) / t) (𝓝[>] 0) (𝓝 (energy a ω)) := by
  have hW (t : ℝ) : ∃ ω : State d ℓ, IsEquilibrium (h + (t : ℂ) • a) ω := by
    obtain ⟨-, -, -, ω, hω, -⟩ := variational_principle₀ (d := d) (line_isHermitian hh ha t)
    exact ⟨ω, hω⟩
  choose W hW using hW
  have hP0 : Tendsto (fun n => torusLog (d := d) n h) atTop (𝓝 (P 0)) := by
    simpa using hP 0 le_rfl
  have lower (t : ℝ) (ht : 0 < t) (ω' : State d ℓ) (hω' : IsEquilibrium h ω') :
      energy a ω' ≤ (P t - P 0) / t := by
    have h1 := (hW t).2 ω' hω'.1
    rw [equilibrium_value (line_isHermitian hh ha t) (hP t ht.le) (hW t), energy_line] at h1
    have h2 := equilibrium_value hh hP0 hω'
    rw [le_div_iff₀ ht]
    linarith
  obtain ⟨ω₀, κ₀, hκ₀, hω₀, hl₀⟩ := line_cluster (h := h) (a := a) (t := fun k : ℕ => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => hW _)
  have upper (t : ℝ) (ht : 0 < t) : (P t - P 0) / t ≤ energy a (W t) := by
    have h1 := hω₀.2 (W t) (hW t).1
    have h2 := equilibrium_value (line_isHermitian hh ha t) (hP t ht.le) (hW t)
    rw [equilibrium_value hh hP0 hω₀] at h1
    rw [energy_line] at h2
    rw [div_le_iff₀ ht]
    linarith
  have hmax (ω' : State d ℓ) (hω' : IsEquilibrium h ω') : energy a ω' ≤ energy a ω₀ :=
    ge_of_tendsto' hl₀ fun k => (lower _ (by positivity) ω' hω').trans (upper _ (by positivity))
  refine ⟨ω₀, hω₀, hmax, tendsto_of_subseq_tendsto fun t ht => ?_⟩
  obtain ⟨ω₁, κ, hκ, hω₁, hl₁⟩ := line_cluster (h := h) (a := a)
    (tendsto_nhds_of_tendsto_nhdsWithin ht) (fun k => hW (t k))
  have hpos : ∀ᶠ k in atTop, 0 < t (κ k) :=
    hκ.tendsto_atTop.eventually (ht.eventually self_mem_nhdsWithin)
  have h1 : energy a ω₀ ≤ energy a ω₁ := by
    refine ge_of_tendsto hl₁ ?_
    filter_upwards [hpos] with k hk
    exact (lower _ hk ω₀ hω₀).trans (upper _ hk)
  rw [le_antisymm (hmax ω₁ hω₁) h1] at hl₁
  refine ⟨κ, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl₁ ?_ ?_⟩
  · filter_upwards [hpos] with k hk
    exact lower _ hk ω₀ hω₀
  · filter_upwards [hpos] with k hk
    exact upper _ hk

/-- **The equilibrium states are a face** of the translation-invariant states, for `1 ≤ d`. -/
theorem equilibrium_face (hd : 1 ≤ d) {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ}
    {ω ω₁ ω₂ : State d ℓ} (h₁ : TranslationInvariant ω₁) (h₂ : TranslationInvariant ω₂) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1)
    (hω : ω.functional = (s : ℂ) • ω₁.functional + ((1 - s : ℝ) : ℂ) • ω₂.functional) :
    IsEquilibrium h ω ↔ IsEquilibrium h ω₁ ∧ IsEquilibrium h ω₂ :=
  equilibrium_face_of_pos hd h₁ h₂ h0 h1 hω

/-- Limits of equilibrium states are equilibrium states. -/
theorem equilibrium_closed {Δ : Finset (Fin d → ℤ)} {h : Observable Δ ℓ} {ω : ℕ → State d ℓ}
    {ω₀ : State d ℓ} (hω : ∀ k, IsEquilibrium h (ω k))
    (hl : ∀ A, Tendsto (fun k => (ω k).functional A) atTop (𝓝 (ω₀.functional A))) :
    IsEquilibrium h ω₀ := by
  exact isEquilibrium_limit (fun k => (hω k).1) hl fun ω' hω' ε hε =>
    Eventually.of_forall fun k => by linarith [(hω k).2 ω' hω']

end HeisenbergDyson
