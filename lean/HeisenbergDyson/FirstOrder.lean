-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.RateDefs
public import HeisenbergDyson.CopiesTrace

@[expose] public section

/-!
# The pressure to first order

The logarithm of the trace of an exponential is a convex function of the exponent. On large tori the
exponent `-β H + u A`, with `A` the sum of the translates of the observable of the rate function, has the
logarithm of the trace `log Tr exp (-β H) + u V s(x)` up to `δ u V` for small `u`, uniformly for bounded
fields `x`.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg
open HeisenbergDyson.Entropy

namespace HeisenbergDyson.FirstOrder

variable {d : ℕ}

private lemma state_map_add {ℓ : ℕ} (ω : State d ℓ) (A B : QuasiLocal d ℓ) :
    ω.functional (A + B) = ω.functional A + ω.functional B :=
  ω.functional.map_add A B

private lemma state_map_smul {ℓ : ℕ} (ω : State d ℓ) (c : ℂ) (A : QuasiLocal d ℓ) :
    ω.functional (c • A) = c * ω.functional A := by
  simpa [smul_eq_mul] using ω.functional.map_smul c A

lemma energy_add {ℓ : ℕ} {Δ : Finset (Fin d → ℤ)} (A B : Observable Δ ℓ) (ω : State d ℓ) :
    energy (A + B) ω = energy A ω + energy B ω := by
  rw [energy, energy, energy, map_add, state_map_add, Complex.add_re]

lemma energy_smul_real {ℓ : ℕ} {Δ : Finset (Fin d → ℤ)} (r : ℝ) (A : Observable Δ ℓ)
    (ω : State d ℓ) :
    energy ((r : ℂ) • A) ω = r * energy A ω := by
  rw [energy, energy, map_smul, state_map_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

open scoped Matrix in
lemma spinMatrix_isHermitian (ℓ : ℕ) (a : Fin 3) :
    (spinMatrix ℓ a).IsHermitian := by
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm (spinRaise ℓ)ᴴ (spinRaise ℓ)]
    congr 1
    simp [Complex.star_def]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hI : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
      simp only [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]
      ring
    rw [hI, neg_smul, ← smul_neg, neg_sub]
  · change (spin3 ℓ)ᴴ = spin3 ℓ
    unfold spin3
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp [Complex.star_def]

open scoped Matrix in
lemma atSite_isHermitian {X : Type} [Fintype X] {ℓ : ℕ} (x : X)
    {A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ} (hA : A.IsHermitian) :
    (atSite x A).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, atSite]
  have heq : (∀ y, y ≠ x → τ y = σ y) ↔ (∀ y, y ≠ x → σ y = τ y) :=
    forall_congr' fun y => imp_congr_right fun _ => eq_comm
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [if_pos (heq.mpr h), if_pos h]
    simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq (σ x)) (τ x)
  · rw [if_neg (fun h' => h (heq.mp h')), if_neg h, star_zero]

open scoped Matrix in
private lemma coreSum_isHermitian (ℓ n W : ℕ) (a : Fin 3) :
    (coreSum (d := d) ℓ n W a).IsHermitian := by
  change (∑ x : corner d W, if x.1 ∈ corner d n then atSite x (spinMatrix ℓ a) else 0)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact atSite_isHermitian x (spinMatrix_isHermitian ℓ a)
  · exact Matrix.conjTranspose_zero

open scoped Matrix in
private lemma isHermitian_sq {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ}
    (hA : A.IsHermitian) : (A ^ 2).IsHermitian := by
  change (A ^ 2)ᴴ = A ^ 2
  rw [sq, Matrix.conjTranspose_mul, hA.eq]

open scoped Matrix in
lemma rateObs_isHermitian (ℓ b W : ℕ) (D x : ℝ) :
    (rateObs d ℓ b W D x).IsHermitian := by
  have h1 : (coreSum (d := d) ℓ b W 1 ^ 2).IsHermitian :=
    isHermitian_sq (coreSum_isHermitian ℓ b W 1)
  have h0 : (coreSum (d := d) ℓ W W 0 ^ 2).IsHermitian :=
    isHermitian_sq (coreSum_isHermitian ℓ W W 0)
  have h2 : (coreSum (d := d) ℓ W W 2 ^ 2).IsHermitian :=
    isHermitian_sq (coreSum_isHermitian ℓ W W 2)
  have h3 : (coreSum (d := d) ℓ 0 W 1).IsHermitian :=
    coreSum_isHermitian ℓ 0 W 1
  change (rateObs d ℓ b W D x)ᴴ = rateObs d ℓ b W D x
  unfold rateObs
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, h1.eq, h0.eq, h2.eq, h3.eq]

lemma widen_isHermitian {ℓ : ℕ} {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    {A : Observable Λ ℓ} (hA : A.IsHermitian) : (widen h A).IsHermitian := by
  rw [widen_eq_placed]
  exact placed_isHermitian _ hA

lemma energy_widen {ℓ : ℕ} {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    (A : Observable Λ ℓ) (ω : State d ℓ) :
    energy (widen h A) ω = energy A ω := by
  simp only [energy, loc_widen]

lemma isEquilibrium_widen {ℓ : ℕ} {Λ Λ' : Finset (Fin d → ℤ)} (h : Λ ⊆ Λ')
    (A : Observable Λ ℓ) (ω : State d ℓ) :
    IsEquilibrium (widen h A) ω ↔ IsEquilibrium A ω := by
  simp only [IsEquilibrium, energy_widen]

/-! ### Convexity -/

section Convex
variable {ι : Type} [Fintype ι]

lemma real_smul_hermitian (r : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (r • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, star_trivial, hA.eq]

lemma coe_smul_hermitian (r : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  rw [Complex.coe_smul]
  exact real_smul_hermitian r hA

/-- **The logarithm of the trace of the exponential is convex.** -/
theorem logTr_convexOn [Nonempty ι] :
    ConvexOn ℝ {A : Matrix ι ι ℂ | A.IsHermitian} logTr := by
  refine ⟨fun A hA B hB a b _ _ _ => (real_smul_hermitian a hA).add (real_smul_hermitian b hB),
    fun A hA B hB a b ha hb hab => ?_⟩
  have hM : (a • A + b • B).IsHermitian := (real_smul_hermitian a hA).add (real_smul_hermitian b hB)
  set M := a • A + b • B with hMdef
  have h1 := mul_le_mul_of_nonneg_left (logTr_ge hM hA) ha
  have h2 := mul_le_mul_of_nonneg_left (logTr_ge hM hB) hb
  have h3 : a * (gibbs M * (A - M)).trace.re + b * (gibbs M * (B - M)).trace.re = 0 := by
    have h4 : a • (A - M) + b • (B - M) = 0 := by
      rw [smul_sub, smul_sub]
      have h5 : a • M + b • M = M := by rw [← add_smul, hab, one_smul]
      calc a • A - a • M + (b • B - b • M) = (a • A + b • B) - (a • M + b • M) := by abel
        _ = 0 := by rw [h5, hMdef, sub_self]
    have h6 : (gibbs M * (a • (A - M) + b • (B - M))).trace.re = 0 := by
      rw [h4, mul_zero, Matrix.trace_zero, Complex.zero_re]
    rw [mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul,
      smul_eq_mul] at h6
    exact h6
  have h7 : a * logTr M + b * logTr M = logTr M := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- The change of the logarithm of the trace is bounded by the means of the change. -/
lemma logTr_sub_le [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ ρ : Matrix ι ι ℂ, IsDensity ρ → |(ρ * (A - B)).trace.re| ≤ c) :
    |logTr A - logTr B| ≤ c := by
  have h1 := logTr_ge hA hB
  have h2 := logTr_ge hB hA
  have h3 := abs_le.1 (h _ (gibbs_density hA))
  have h4 := abs_le.1 (h _ (gibbs_density hB))
  have h5 : (gibbs A * (B - A)).trace.re = -(gibbs A * (A - B)).trace.re := by
    rw [← neg_sub A B, mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end Convex

/-! ### Sums over the torus -/

lemma placed_add' {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ} (f : Y → X) (A B : Observable Y ℓ) :
    placed f (A + B) = placed f A + placed f B := by
  ext σ τ
  simp only [placed, Matrix.add_apply]
  split_ifs <;> simp

lemma placed_smul' {Y X : Type} [Fintype Y] [Fintype X] {ℓ : ℕ} (f : Y → X) (c : ℂ)
    (A : Observable Y ℓ) : placed f (c • A) = c • placed f A := by
  ext σ τ
  simp only [placed, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma placed_placed {Y X Z : Type} [Fintype Y] [Fintype X] [Fintype Z] {ℓ : ℕ} {f : X → Z}
    (hf : Function.Injective f) (e : Y → X) (A : Observable Y ℓ) :
    placed f (placed e A) = placed (f ∘ e) A := by
  ext σ τ
  simp only [placed]
  have h : (∀ z, z ∉ Set.range (f ∘ e) → σ z = τ z) ↔
      (∀ z, z ∉ Set.range f → σ z = τ z) ∧ ∀ x, x ∉ Set.range e → (σ ∘ f) x = (τ ∘ f) x := by
    constructor
    · refine fun h => ⟨fun z hz => h z fun ⟨y, hy⟩ => hz ⟨e y, hy⟩, fun x hx => h (f x) ?_⟩
      rintro ⟨y, hy⟩
      exact hx ⟨y, hf hy⟩
    · rintro ⟨h1, h2⟩ z hz
      by_cases hz1 : z ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hz1
        exact h2 x fun ⟨y, hy⟩ => hz ⟨y, congrArg f hy⟩
      · exact h1 z hz1
  by_cases h1 : ∀ z, z ∉ Set.range f → σ z = τ z
  · by_cases h2 : ∀ x, x ∉ Set.range e → (σ ∘ f) x = (τ ∘ f) x
    · rw [if_pos h1, if_pos h2, if_pos (h.2 ⟨h1, h2⟩)]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg fun h3 => h2 (h.1 h3).2]
  · rw [if_neg h1, if_neg fun h3 => h1 (h.1 h3).1]

section Torus
variable {L : ℕ} [NeZero L] {ℓ : ℕ}

lemma torusSum_add {Δ : Finset (Fin d → ℤ)} (A B : Observable Δ ℓ) :
    torusSum L (A + B) = torusSum L A + torusSum L B := by
  simp only [torusSum, placed_add', Finset.sum_add_distrib]

lemma torusSum_smul {Δ : Finset (Fin d → ℤ)} (c : ℂ) (A : Observable Δ ℓ) :
    torusSum L (c • A) = c • torusSum L A := by
  simp only [torusSum, placed_smul', Finset.smul_sum]

lemma onTorus_inj {Δ : Finset (Fin d → ℤ)} {c : ℤ} (h : Δ ⊆ boxAt d c L) (x : TorusSite d L) :
    Function.Injective (onTorus (Δ := Δ) L x) := by
  intro y z hyz
  refine Subtype.ext (funext fun i => ?_)
  have h1 := congrFun (add_left_cancel hyz) i
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h3 := mem_boxAt.1 (h y.property) i
  have h4 := mem_boxAt.1 (h z.property) i
  obtain ⟨q, hq⟩ := h2
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h5 : q = 0 := by
    rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
    · nlinarith [h3.1, h3.2, h4.1, h4.2]
    · exact hq0
    · nlinarith [h3.1, h3.2, h4.1, h4.2]
  rw [h5, mul_zero] at hq
  linarith

lemma torusSum_widen {Λ Δ : Finset (Fin d → ℤ)} {c : ℤ} (hΔ : Δ ⊆ boxAt d c L) (h : Λ ⊆ Δ)
    (A : Observable Λ ℓ) : torusSum L (widen h A) = torusSum L A := by
  unfold torusSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [widen_eq_placed, placed_placed (onTorus_inj hΔ x)]
  rfl

/-- Every density matrix gives a bounded mean per site of a sum of translates. -/
lemma torusSum_mean_bound {Δ : Finset (Fin d → ℤ)} {c : ℤ} (hΔ : Δ ⊆ boxAt d c L)
    (A : Observable Δ ℓ) {ρ : Observable (TorusSite d L) ℓ} (hρ : IsDensity ρ) :
    |(ρ * torusSum L A).trace.re| ≤ (L : ℝ) ^ d * (4 * ‖loc Δ A‖) := by
  have h1 : ‖(ρ * torusSum L A).trace‖ ≤ ∑ _x : TorusSite d L, 4 * ‖loc Δ A‖ := by
    unfold torusSum
    rw [Finset.mul_sum, Matrix.trace_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => mean_bound A hΔ hρ x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (Fintype.card (TorusSite d L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rw [h2] at h1
  exact (Complex.abs_re_le_norm _).trans h1

end Torus

lemma eventually_subset (Δ : Finset (Fin d → ℤ)) : ∃ c : ℤ, ∀ᶠ n : ℕ in atTop,
    Δ ⊆ boxAt d c (evenSide n) := by
  let b : ℕ := Δ.sup fun x => Finset.univ.sup fun i => (x i).natAbs
  refine ⟨-(b : ℤ), eventually_atTop.2 ⟨b, fun n hn x hx => mem_boxAt.2 fun i => ?_⟩⟩
  have h1 : (x i).natAbs ≤ b := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun x : Fin d → ℤ => Finset.univ.sup fun i => (x i).natAbs) hx)
  have h2 : ((evenSide n : ℕ) : ℤ) = 2 * (n + 1) := by simp [evenSide]
  rw [h2]
  omega

lemma evenSide_tendsto' : Tendsto evenSide atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [evenSide, id]; omega) tendsto_id

lemma evenVolume_pos' (d n : ℕ) : 0 < evenVolume d n := by
  unfold evenVolume evenSide
  positivity

/-! ### The first order for one field -/

/-- `-β H` on the `n`-th even torus. -/
def exponentAt (C : FiniteRangeCoupling d) (β : ℝ) (n : ℕ) :
    Observable (TorusSite d (evenSide n)) C.S_twice := -(β : ℂ) • torusHamiltonian C (evenSide n)

lemma exponentAt_eq (C : FiniteRangeCoupling d) (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, exponentAt C β n = torusSum (evenSide n) (siteEnergy C β) :=
  (evenSide_tendsto'.eventually (torusSum_siteEnergy C β)).mono fun n h => h.symm

/-- The first order at one value of the field. -/
lemma first_order_at (C : FiniteRangeCoupling d) {β : ℝ} {b W : ℕ} {D : ℝ} {s : ℝ → ℝ}
    (hs : IsRate C β b W D s) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ u₁ > 0, ∀ u : ℝ, 0 < u → u ≤ u₁ →
      ∀ᶠ n : ℕ in atTop,
        |logTr (exponentAt C β n + (u : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D x)) -
          logTr (exponentAt C β n) - u * evenVolume d n * s x| ≤ δ * u * evenVolume d n := by
  have hd : 1 ≤ d := by have := C.hd; omega
  let Δ : Finset (Fin d → ℤ) := star0 C ∪ corner d W
  have h1 : star0 C ⊆ Δ := Finset.subset_union_left
  have h2 : corner d W ⊆ Δ := Finset.subset_union_right
  let e := widen h1 (siteEnergy C β)
  let a := widen h2 (rateObs d C.S_twice b W D x)
  have he : e.IsHermitian := widen_isHermitian h1 (siteEnergy_hermitian C β)
  have ha : a.IsHermitian := widen_isHermitian h2 (rateObs_isHermitian _ _ _ _ _)
  have hline : ∀ t : ℝ, (e + (t : ℂ) • a).IsHermitian := fun t => he.add (coe_smul_hermitian t ha)
  choose P hP using fun t : ℝ => variational_principle hd (hline t)
  obtain ⟨ω, hω, hmax, hlim⟩ := tangent_formula hd he ha (P := P) fun t _ => (hP t).1
  have hsx : energy a ω = s x := by
    obtain ⟨⟨ω', hω', hval⟩, hle⟩ := hs x
    refine le_antisymm ?_ ?_
    · rw [energy_widen]
      exact hle ω ((isEquilibrium_widen h1 _ ω).1 hω)
    · rw [← hval, ← energy_widen h2]
      exact hmax ω' ((isEquilibrium_widen h1 _ ω').2 hω')
  rw [hsx] at hlim
  obtain ⟨u₁, hu₁, hu⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (δ / 2) (half_pos hδ)
  refine ⟨u₁ / 2, half_pos hu₁, fun u hu0 hule => ?_⟩
  have h3 := hu (x := u) hu0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; linarith)
  rw [Real.dist_eq] at h3
  have h4 : |P u - P 0 - u * s x| ≤ δ / 2 * u := by
    have h5 : P u - P 0 - u * s x = ((P u - P 0) / u - s x) * u := by field_simp
    rw [h5, abs_mul, abs_of_pos hu0]
    exact mul_le_mul_of_nonneg_right h3.le hu0.le
  obtain ⟨c, hc⟩ := eventually_subset Δ
  have h6 := Metric.tendsto_atTop'.1 (hP u).1 (δ / 4 * u) (by positivity)
  have h7 := Metric.tendsto_atTop'.1 (hP 0).1 (δ / 4 * u) (by positivity)
  obtain ⟨n₁, hn₁⟩ := h6
  obtain ⟨n₂, hn₂⟩ := h7
  filter_upwards [hc, exponentAt_eq C β, eventually_gt_atTop n₁, eventually_gt_atTop n₂]
    with n hcn hEn hn1 hn2
  have hV := evenVolume_pos' d n
  have h8 : ∀ t : ℝ, logTr (torusSum (evenSide n) (e + (t : ℂ) • a)) =
      torusLog n (e + (t : ℂ) • a) * evenVolume d n := fun t => by
    rw [torusLog, div_mul_cancel₀ _ hV.ne']
  have h9 : exponentAt C β n + (u : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D x) =
      torusSum (evenSide n) (e + (u : ℂ) • a) := by
    rw [torusSum_add, torusSum_smul, torusSum_widen hcn, torusSum_widen hcn, hEn]
  have h10 : exponentAt C β n = torusSum (evenSide n) (e + ((0 : ℝ) : ℂ) • a) := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, torusSum_widen hcn, hEn]
  rw [h9, h8 u, h10, h8 0]
  have h11 := hn₁ n hn1
  rw [Real.dist_eq, abs_lt] at h11
  have h12 := hn₂ n hn2
  rw [Real.dist_eq, abs_lt] at h12
  have h13 := abs_le.1 h4
  have h14 : |torusLog n (e + (u : ℂ) • a) - torusLog n (e + ((0 : ℝ) : ℂ) • a) - u * s x| ≤ δ * u := by
    rw [abs_le]
    constructor <;> linarith [h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]
  calc _ = |(torusLog n (e + (u : ℂ) • a) - torusLog n (e + ((0 : ℝ) : ℂ) • a) - u * s x) *
        evenVolume d n| := by congr 1; ring
    _ ≤ δ * u * evenVolume d n := by
      rw [abs_mul, abs_of_pos hV]
      exact mul_le_mul_of_nonneg_right h14 hV.le

/-! ### Uniformly for bounded fields -/

lemma rateObs_sub (ℓ b W : ℕ) (D x y : ℝ) : rateObs d ℓ b W D x - rateObs d ℓ b W D y =
    ((x - y : ℝ) : ℂ) • coreSum ℓ 0 W 1 := by
  unfold rateObs
  rw [add_sub_add_left_eq_sub, ← sub_smul, Complex.ofReal_sub]

lemma rate_lipschitz (C : FiniteRangeCoupling d) {β : ℝ} {b W : ℕ} {D : ℝ} {s : ℝ → ℝ}
    (hs : IsRate C β b W D s) (x y : ℝ) :
    s x - s y ≤ 4 * ‖loc (corner d W) (coreSum (d := d) C.S_twice 0 W 1)‖ * |x - y| := by
  obtain ⟨⟨ω, hω, hval⟩, -⟩ := hs x
  have h1 := (hs y).2 ω hω
  have h2 : energy (rateObs d C.S_twice b W D x) ω = energy (rateObs d C.S_twice b W D y) ω +
      (x - y) * energy (coreSum C.S_twice 0 W 1) ω := by
    rw [← energy_smul_real, ← rateObs_sub, ← energy_add, add_sub_cancel]
  have h3 : |energy (coreSum (d := d) C.S_twice 0 W 1) ω| ≤
      4 * ‖loc (corner d W) (coreSum (d := d) C.S_twice 0 W 1)‖ :=
    (Complex.abs_re_le_norm _).trans ((ω.functional.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (state_norm_bound ω) (norm_nonneg _)))
  have h4 : (x - y) * energy (coreSum (d := d) C.S_twice 0 W 1) ω ≤
      |x - y| * (4 * ‖loc (corner d W) (coreSum (d := d) C.S_twice 0 W 1)‖) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
  linarith

lemma exists_pos_le {ι : Type*} (F : Finset ι) (u : ι → ℝ) (h : ∀ i ∈ F, 0 < u i) :
    ∃ m > 0, ∀ i ∈ F, m ≤ u i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i F _ ih =>
    obtain ⟨m, hm, hm'⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    refine ⟨min m (u i), lt_min hm (h i (Finset.mem_insert_self i F)), fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hm' k hk)

/-- **The first order, uniformly for bounded fields.** -/
theorem first_order (C : FiniteRangeCoupling d) {β : ℝ} {b W : ℕ} {D : ℝ} {s : ℝ → ℝ}
    (hs : IsRate C β b W D s) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ u₁ > 0, ∀ u : ℝ, 0 < u → u ≤ u₁ →
      ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ K →
        |logTr (exponentAt C β n + (u : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D x)) -
          logTr (exponentAt C β n) - u * evenVolume d n * s x| ≤ δ * u * evenVolume d n := by
  set B : ℝ := 4 * ‖loc (corner d W) (coreSum (d := d) C.S_twice 0 W 1)‖ with hB
  have hB0 : 0 ≤ B := by positivity
  let η : ℝ := δ / (4 * (B + 1))
  have hη : 0 < η := by positivity
  have hBη : B * η ≤ δ / 4 := by
    have h1 : B * η = δ / 4 * (B / (B + 1)) := by
      simp only [η]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_Icc (a := -K) (b := K)).finite_cover_balls hη
  choose! u hu0 hu using fun y : ℝ => first_order_at C hs y (half_pos hδ)
  obtain ⟨m, hm, hmu⟩ := exists_pos_le htf.toFinset u fun y _ => hu0 y
  refine ⟨m, hm, fun v hv hvm => ?_⟩
  obtain ⟨c, hc⟩ := eventually_subset (corner d W)
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ y ∈ htf.toFinset,
      |logTr (exponentAt C β n + (v : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D y)) -
        logTr (exponentAt C β n) - v * evenVolume d n * s y| ≤ δ / 2 * v * evenVolume d n :=
    (Finset.eventually_all _).2 fun y hy => hu y v hv (hvm.trans (hmu y hy))
  filter_upwards [h1, hc, exponentAt_eq C β] with n hn hcn hEn x hx
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (hcov (abs_le.1 hx))
  have hxy' : |x - y| ≤ η := by
    have := Metric.mem_ball.1 hxy
    rw [Real.dist_eq] at this
    exact this.le
  have h2 := hn y (htf.mem_toFinset.2 hyt)
  have hV := evenVolume_pos' d n
  have hE : (exponentAt C β n).IsHermitian := by
    rw [hEn]; exact torusSum_isHermitian (siteEnergy_hermitian C β)
  have hO : ∀ z : ℝ, (exponentAt C β n + (v : ℂ) •
      torusSum (evenSide n) (rateObs d C.S_twice b W D z)).IsHermitian := fun z =>
    hE.add (coe_smul_hermitian v (torusSum_isHermitian (rateObs_isHermitian _ _ _ _ _)))
  have h3 : |logTr (exponentAt C β n + (v : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D x)) -
      logTr (exponentAt C β n + (v : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D y))| ≤
        v * |x - y| * (evenVolume d n * B) := by
    refine logTr_sub_le (hO x) (hO y) fun ρ hρ => ?_
    have h4 : exponentAt C β n + (v : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D x) -
        (exponentAt C β n + (v : ℂ) • torusSum (evenSide n) (rateObs d C.S_twice b W D y)) =
        ((v * (x - y) : ℝ) : ℂ) • torusSum (evenSide n) (coreSum (d := d) C.S_twice 0 W 1) := by
      have h5 : rateObs d C.S_twice b W D x = rateObs d C.S_twice b W D y +
          ((x - y : ℝ) : ℂ) • coreSum C.S_twice 0 W 1 := by rw [← rateObs_sub, add_sub_cancel]
      rw [h5, torusSum_add, torusSum_smul, smul_add, smul_smul, ← Complex.ofReal_mul]
      abel
    rw [h4, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_mul,
      abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left (torusSum_mean_bound hcn _ hρ) (by positivity)
  have h6 := rate_lipschitz C hs x y
  have h7 := rate_lipschitz C hs y x
  rw [abs_sub_comm y x] at h7
  rw [← hB] at h6 h7
  have h8 : B * |x - y| ≤ δ / 4 := (mul_le_mul_of_nonneg_left hxy' hB0).trans hBη
  have h9 : v * |x - y| * (evenVolume d n * B) ≤ v * evenVolume d n * (δ / 4) := by
    calc v * |x - y| * (evenVolume d n * B) = v * evenVolume d n * (B * |x - y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  have h10 : |v * evenVolume d n * (s x - s y)| ≤ v * evenVolume d n * (δ / 4) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < v * evenVolume d n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have k1 := abs_le.1 h2
  have k2 := abs_le.1 (h3.trans h9)
  have k3 := abs_le.1 h10
  rw [abs_le]
  constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end HeisenbergDyson.FirstOrder
