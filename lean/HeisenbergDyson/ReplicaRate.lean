-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.CrossTilt
import HeisenbergDyson.FirstOrder

/-!
# The pressure of the copies

The logarithm of the trace of the replica average is, to first order in `t`, the sum of the rates of the
copies.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet
open HeisenbergDyson.Entropy

namespace HeisenbergDyson

/-- The cross terms between the copies. A generator in the second direction is imaginary, its square is
negative. -/
def crossSum {d : ℕ} (ℓ L j : ℕ) [NeZero L] (S : Finset (Fin d → ℤ)) {N : ℕ} (i : Fin N → Fin 3)
    (g : Fin N → (Fin d → ℤ) → ℝ) : Observable (TorusSite d L × Fin j) ℓ :=
  ∑ y : TorusSite d L, ∑ μ, (if i μ = 1 then -1 else 1 : ℂ) • ∑ a : Fin j, ∑ a' : Fin j,
    if a = a' then 0 else
      spinField ℓ (i μ) (siteCoef S (g μ) y a) * spinField ℓ (i μ) (siteCoef S (g μ) y a')

/-! ### The cross terms -/

section Commute
variable {X : Type} [Fintype X] {ℓ : ℕ}

open private atSite_commute from HeisenbergDyson.SpinRotation in
private lemma spinField_commute (a : Fin 3) (v w : X → ℂ) :
    Commute (spinField ℓ a v) (spinField ℓ a w) := by
  unfold spinField
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  by_cases h : x = y
  · subst h; exact Commute.refl _
  · exact atSite_commute h _ _

private lemma spinField_commute' [inst : DecidableEq X] (a : Fin 3) (v w : X → ℂ) :
    Commute (spinField ℓ a v) (spinField ℓ a w) := by
  have h : inst = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst h
  exact spinField_commute a v w

private lemma spinField_hermitian (a : Fin 3) (v : X → ℝ) :
    (spinField ℓ a fun x => (v x : ℂ)).IsHermitian := by
  unfold spinField Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ =>
    (FirstOrder.coe_smul_hermitian (v x)
      (FirstOrder.atSite_isHermitian x (FirstOrder.spinMatrix_isHermitian ℓ a))).eq

end Commute

private lemma siteField_hermitian {d L : ℕ} (ℓ : ℕ) (a : Fin 3) (S : Finset (Fin d → ℤ))
    (g : (Fin d → ℤ) → ℝ) (y : TorusSite d L) [NeZero L] {j : ℕ} (b : Fin j) :
    (spinField ℓ a (siteCoef S g y b)).IsHermitian := by
  have h : siteCoef S g y b = fun p : TorusSite d L × Fin j =>
      ((if p.2 = b then ∑ u ∈ S, if y + (fun i => (u i : ZMod L)) = p.1 then g u else 0 else 0 : ℝ) : ℂ) := by
    funext p
    unfold siteCoef
    split_ifs <;> simp
  rw [h]
  exact spinField_hermitian a _

/-- One term of the cross sum: a generator and two copies. -/
private def crossTerm {d : ℕ} (ℓ L j : ℕ) [NeZero L] (S : Finset (Fin d → ℤ)) {N : ℕ} (i : Fin N → Fin 3)
    (g : Fin N → (Fin d → ℤ) → ℝ) (m : Fin N × Fin j × Fin j) : Observable (TorusSite d L × Fin j) ℓ :=
  ((if i m.1 = 1 then -1 else 1 : ℝ) : ℂ) • if m.2.1 = m.2.2 then 0 else
    ∑ y : TorusSite d L, spinField ℓ (i m.1) (siteCoef S (g m.1) y m.2.1) *
      spinField ℓ (i m.1) (siteCoef S (g m.1) y m.2.2)

private lemma crossSum_eq {d : ℕ} (ℓ L j : ℕ) [NeZero L] (S : Finset (Fin d → ℤ)) {N : ℕ}
    (i : Fin N → Fin 3) (g : Fin N → (Fin d → ℤ) → ℝ) :
    crossSum ℓ L j S i g = ∑ m, crossTerm ℓ L j S i g m := by
  unfold crossSum
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.smul_sum, Finset.sum_comm, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  unfold crossTerm
  have h1 : ((if i μ = 1 then -1 else 1 : ℝ) : ℂ) = if i μ = 1 then -1 else 1 := by
    split_ifs <;> simp
  rw [h1]
  congr 1
  by_cases h : a = a'
  · simp [h]
  · simp [h]

private lemma sum_hermitian {ι κ : Type} [Fintype ι] [Fintype κ] {A : κ → Matrix ι ι ℂ}
    (h : ∀ y, (A y).IsHermitian) : (∑ y, A y).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun y _ => (h y).eq

private lemma product_hermitian {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : Commute A B) : (A * B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
  exact h.eq.symm

private lemma crossTerm_hermitian {d : ℕ} (ℓ L j : ℕ) [NeZero L] (S : Finset (Fin d → ℤ)) {N : ℕ}
    (i : Fin N → Fin 3) (g : Fin N → (Fin d → ℤ) → ℝ) (m : Fin N × Fin j × Fin j) :
    (crossTerm ℓ L j S i g m).IsHermitian := by
  unfold crossTerm
  refine FirstOrder.coe_smul_hermitian _ ?_
  split_ifs
  · exact Matrix.isHermitian_zero
  · exact sum_hermitian fun y => product_hermitian
      (siteField_hermitian ℓ (i m.1) S (g m.1) y m.2.1)
      (siteField_hermitian ℓ (i m.1) S (g m.1) y m.2.2)
      (spinField_commute' (i m.1) (siteCoef S (g m.1) y m.2.1) (siteCoef S (g m.1) y m.2.2))

/-- Jensen's inequality for a sum of perturbations. -/
private lemma logTr_add_sum_le {ι : Type} [Fintype ι] [Nonempty ι] {I : Type} [Fintype I]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {T : I → Matrix ι ι ℂ} (hT : ∀ m, (T m).IsHermitian)
    (u : ℝ) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ m, logTr (H + (u * (Fintype.card I + 1)) • T m) ≤ logTr H + E) :
    logTr (H + u • ∑ m, T m) ≤ logTr H + E := by
  let M : ℝ := Fintype.card I + 1
  have hM : 0 < M := by positivity
  let p : Option I → Matrix ι ι ℂ := fun o => o.elim H fun m => H + (u * M) • T m
  have hcard : (Fintype.card (Option I) : ℝ) = M := by rw [Fintype.card_option]; push_cast; rfl
  have h1 := (FirstOrder.logTr_convexOn (ι := ι)).map_sum_le (t := Finset.univ)
    (w := fun _ : Option I => M⁻¹) (p := p) (fun _ _ => (inv_pos.2 hM).le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hM.ne'])
    (fun o _ => by
      cases o with
      | none => exact hH
      | some m => exact hH.add (FirstOrder.real_smul_hermitian _ (hT m)))
  have h2 : ∑ o : Option I, M⁻¹ • p o = H + u • ∑ m, T m := by
    rw [Fintype.sum_option]
    simp only [p, Option.elim_none, Option.elim_some, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, ← add_assoc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      ← add_smul, Finset.smul_sum]
    congr 1
    · have : M⁻¹ + (Fintype.card I : ℝ) * M⁻¹ = 1 := by
        rw [← one_add_mul, add_comm (1 : ℝ)]
        exact mul_inv_cancel₀ hM.ne'
      rw [this, one_smul]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul]
      congr 1
      field_simp
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ o : Option I, M⁻¹ • logTr (p o) ≤ ∑ _o : Option I, M⁻¹ * (logTr H + E) := by
        refine Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hM).le
        cases o with
        | none => exact le_add_of_nonneg_right hE0
        | some m => exact hE m
    _ = logTr H + E := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
          mul_inv_cancel₀ hM.ne', one_mul]

private lemma torus_hermitian {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) (n : ℕ) :
    (FirstOrder.exponentAt C β n).IsHermitian := by
  unfold FirstOrder.exponentAt
  rw [← Complex.ofReal_neg]
  exact FirstOrder.coe_smul_hermitian _ (torus_invariant C (evenSide n)).1

private lemma copies_hermitian {X : Type} [Fintype X] {ℓ : ℕ} (j : ℕ) {A : Observable X ℓ}
    (hA : A.IsHermitian) : (copies j A).IsHermitian := by
  unfold copies Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => (placed_isHermitian _ hA).eq

/-- The cross terms cost less than their coefficient. -/
private lemma cross_small {k : ℕ} (C : FiniteRangeCoupling (k + 1)) {β : ℝ}
    (h : ∀ (i : Fin 3) (S : Finset (Fin (k + 1) → ℤ)) (g g' : (Fin (k + 1) → ℤ) → ℝ),
      ∑ u ∈ S, g u = 0 → ∑ u ∈ S, g' u = 0 → ∀ ε : ℝ, 0 < ε → ∃ s₀ > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
        (j : ℕ) (a a' : Fin j), a ≠ a' → ∀ s : ℝ, |s| ≤ s₀ →
          logTr (copies j (-(β : ℂ) • torusHamiltonian C L) + (s : ℂ) • ∑ y : TorusSite (k + 1) L,
            spinField C.S_twice i (siteCoef S g y a) * spinField C.S_twice i (siteCoef S g' y a')) ≤
          logTr (copies j (-(β : ℂ) • torusHamiltonian C L)) + ε * |s| * (L : ℝ) ^ (k + 1))
    (S : Finset (Fin (k + 1) → ℤ)) (N : ℕ) (i : Fin N → Fin 3) (g : Fin N → (Fin (k + 1) → ℤ) → ℝ)
    (hg : ∀ μ, ∑ u ∈ S, g μ u = 0) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ u₀ →
      logTr (copies j (FirstOrder.exponentAt C β n) + u • crossSum C.S_twice (evenSide n) j S i g) ≤
        logTr (copies j (FirstOrder.exponentAt C β n)) + δ * |u| * evenVolume (k + 1) n := by
  let M : ℝ := Fintype.card (Fin N × Fin j × Fin j) + 1
  have hM : 0 < M := by positivity
  choose s hs hev using fun μ => h (i μ) S (g μ) (g μ) (hg μ) (hg μ) (δ / M) (div_pos hδ hM)
  obtain ⟨m₀, hm₀, hm⟩ := FirstOrder.exists_pos_le Finset.univ s fun μ _ => hs μ
  refine ⟨m₀ / M, div_pos hm₀ hM, ?_⟩
  filter_upwards [FirstOrder.evenSide_tendsto'.eventually (eventually_all.2 hev)] with n hn u hu
  have hV := FirstOrder.evenVolume_pos' (k + 1) n
  rw [crossSum_eq]
  refine logTr_add_sum_le (copies_hermitian j (torus_hermitian C β n))
    (crossTerm_hermitian _ _ _ _ _ _) u (by positivity) fun m => ?_
  change logTr (_ + (u * M) • crossTerm _ _ _ _ _ _ m) ≤ _
  unfold crossTerm
  by_cases hne : m.2.1 = m.2.2
  · rw [if_pos hne, smul_zero, smul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg hne, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
    have hσ : |(if i m.1 = 1 then -1 else 1 : ℝ)| = 1 := by split_ifs <;> simp
    have h1 : |u * M * (if i m.1 = 1 then -1 else 1 : ℝ)| = |u| * M := by
      rw [abs_mul, hσ, mul_one, abs_mul, abs_of_pos hM]
    have h2 := hn m.1 j m.2.1 m.2.2 hne (u * M * (if i m.1 = 1 then -1 else 1 : ℝ)) (by
      rw [h1]
      exact ((le_div_iff₀ hM).1 hu).trans (hm m.1 (Finset.mem_univ _)))
    refine h2.trans (le_of_eq ?_)
    rw [h1]
    have h3 : ((evenSide n : ℕ) : ℝ) ^ (k + 1) = evenVolume (k + 1) n := rfl
    rw [h3]
    congr 1
    field_simp

/-! ### The single copies -/

private lemma copies_add_single {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) (n j : ℕ) (u : ℝ)
    (A : Fin j → Observable (TorusSite d (evenSide n)) C.S_twice) (hA : ∀ a, (A a).IsHermitian) :
    logTr (copies j (FirstOrder.exponentAt C β n) + u • ∑ a, placed (fun y => (y, a)) (A a)) =
      ∑ a, logTr (FirstOrder.exponentAt C β n + (u : ℂ) • A a) := by
  have h := logTr_copies (fun a => FirstOrder.exponentAt C β n + (u : ℂ) • A a) fun a =>
    (torus_hermitian C β n).add (FirstOrder.coe_smul_hermitian u (hA a))
  have e : copies j (FirstOrder.exponentAt C β n) + u • ∑ a, placed (fun y => (y, a)) (A a) =
      ∑ a, placed (fun y => (y, a)) (FirstOrder.exponentAt C β n + (u : ℂ) • A a) := by
    unfold copies
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [FirstOrder.placed_add', FirstOrder.placed_smul', Complex.coe_smul]
  rw [e]
  convert h

private lemma logTr_copies_same {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) (n j : ℕ) :
    logTr (copies j (FirstOrder.exponentAt C β n)) = j * logTr (FirstOrder.exponentAt C β n) := by
  have h := logTr_copies (fun _ : Fin j => FirstOrder.exponentAt C β n) fun _ => torus_hermitian C β n
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold copies
  convert h

/-- The midpoint of two exponents. -/
private lemma logTr_midpoint {ι : Type} [Fintype ι] [Nonempty ι] {A B M : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) :
    logTr M ≤ 1 / 2 * logTr A + 1 / 2 * logTr B := by
  rw [h]
  exact FirstOrder.logTr_convexOn.2 hA hB (by norm_num) (by norm_num) (by norm_num)

/-- **The pressure of the copies** (9.30), uniformly for bounded fields. -/
theorem replica_rate {k : ℕ} (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) : ∃ β₀ > 0, ∀ β : ℝ,
    β₀ ≤ β → ∀ (b W : ℕ) (D : ℝ), b ≤ W → 0 ≤ D → ∀ s : ℝ → ℝ, IsRate C β b W D s →
      ∀ (S : Finset (Fin (k + 1) → ℤ)) (N : ℕ) (i : Fin N → Fin 3) (g : Fin N → (Fin (k + 1) → ℤ) → ℝ),
      (∀ μ, ∑ u ∈ S, g μ u = 0) → ∀ (j : ℕ) (K ε : ℝ), 0 < ε → ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ∀ᶠ n : ℕ in atTop, ∀ x : Fin j → ℝ, (∀ a, |x a| ≤ K) →
          |logTr (copies j (-(β : ℂ) • torusHamiltonian C (evenSide n)) + (t : ℂ) •
              ((∑ a, placed (fun y => (y, a))
                (torusSum (evenSide n) (rateObs (k + 1) C.S_twice b W D (x a)))) +
                crossSum C.S_twice (evenSide n) j S i g)) -
            j * logTr (-(β : ℂ) • torusHamiltonian C (evenSide n)) -
            t * evenVolume (k + 1) n * ∑ a, s (x a)| ≤ ε * t * evenVolume (k + 1) n := by
  obtain ⟨β₀, hβ₀, hct⟩ := cross_tilt hk C
  refine ⟨β₀, hβ₀, fun β hβ b W D _ _ s hs S N i g hg j K ε hε => ?_⟩
  let δ₁ : ℝ := ε / (2 * (j + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  have hjδ : j * δ₁ ≤ ε / 2 := by
    have h1 : j * δ₁ = ε / 2 * (j / (j + 1)) := by
      simp only [δ₁]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨u₀, hu₀, hcross⟩ := cross_small C (hct β hβ) S N i g hg j (half_pos hε)
  obtain ⟨u₁, hu₁, hsingle⟩ := FirstOrder.first_order C hs K hδ₁
  refine ⟨min u₀ u₁ / 2, half_pos (lt_min hu₀ hu₁), fun t ht htle => ?_⟩
  have ht0 : 2 * t ≤ u₀ := by linarith [min_le_left u₀ u₁]
  have ht1 : 2 * t ≤ u₁ := by linarith [min_le_right u₀ u₁]
  filter_upwards [hcross, hsingle (2 * t) (by positivity) ht1,
    hsingle (t / 2) (by positivity) (by linarith)] with n hc hup hlow x hx
  have hV := FirstOrder.evenVolume_pos' (k + 1) n
  set V := evenVolume (k + 1) n
  let R : Fin j → Observable (TorusSite (k + 1) (evenSide n)) C.S_twice := fun a =>
    torusSum (evenSide n) (rateObs (k + 1) C.S_twice b W D (x a))
  have hR : ∀ a, (R a).IsHermitian := fun a =>
    torusSum_isHermitian (FirstOrder.rateObs_isHermitian _ _ _ _ _)
  let A : Observable (TorusSite (k + 1) (evenSide n) × Fin j) C.S_twice :=
    ∑ a, placed (fun y => (y, a)) (R a)
  let X₀ := crossSum C.S_twice (evenSide n) j S i g
  let H₀ := copies j (FirstOrder.exponentAt C β n)
  have hA : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => (placed_isHermitian _ (hR a)).eq
  have hX : X₀.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [X₀]
    rw [crossSum_eq, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun m _ => (crossTerm_hermitian _ _ _ _ _ _ m).eq
  have hH : H₀.IsHermitian := copies_hermitian j (torus_hermitian C β n)
  have hH₀ : logTr H₀ = j * logTr (FirstOrder.exponentAt C β n) := logTr_copies_same C β n j
  change |logTr (H₀ + (t : ℂ) • (A + X₀)) - j * logTr (FirstOrder.exponentAt C β n) -
    t * V * ∑ a, s (x a)| ≤ ε * t * V
  rw [← hH₀, Complex.coe_smul]
  have hsum : ∀ u : ℝ, 0 < u → (∀ y : ℝ, |y| ≤ K →
      |logTr (FirstOrder.exponentAt C β n +
          (u : ℂ) • torusSum (evenSide n) (rateObs (k + 1) C.S_twice b W D y)) -
        logTr (FirstOrder.exponentAt C β n) - u * V * s y| ≤ δ₁ * u * V) →
      |logTr (H₀ + u • A) - logTr H₀ - u * V * ∑ a, s (x a)| ≤ ε / 2 * u * V := by
    intro u hu h
    have h1 : logTr (H₀ + u • A) - logTr H₀ - u * V * ∑ a, s (x a) =
        ∑ a, (logTr (FirstOrder.exponentAt C β n + (u : ℂ) • R a) -
          logTr (FirstOrder.exponentAt C β n) - u * V * s (x a)) := by
      rw [copies_add_single C β n j u R hR, hH₀, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [h1]
    calc _ ≤ ∑ _a : Fin j, δ₁ * u * V :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h (x a) (hx a))
      _ = j * δ₁ * (u * V) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ε / 2 * (u * V) := mul_le_mul_of_nonneg_right hjδ (by positivity)
      _ = _ := by ring
  have hup' := abs_le.1 (hsum (2 * t) (by positivity) hup)
  have hlow' := abs_le.1 (hsum (t / 2) (by positivity) hlow)
  have hc1 := hc (2 * t) (by rw [abs_of_pos (by positivity)]; exact ht0)
  have hc2 := hc (-t) (by rw [abs_neg, abs_of_pos ht]; linarith)
  rw [abs_of_pos (by positivity : 0 < 2 * t)] at hc1
  rw [abs_neg, abs_of_pos ht] at hc2
  have hs2 : ∀ u : ℝ, ∀ {B : Observable (TorusSite (k + 1) (evenSide n) × Fin j) C.S_twice},
      B.IsHermitian → (H₀ + u • B).IsHermitian := fun u _ hB =>
    hH.add (FirstOrder.real_smul_hermitian u hB)
  have hhalf : H₀ = (1 / 2 : ℝ) • H₀ + (1 / 2 : ℝ) • H₀ := by
    rw [← add_smul]; norm_num
  have m1 := logTr_midpoint (M := H₀ + t • (A + X₀)) (hs2 (2 * t) hA) (hs2 (2 * t) hX) (by
    conv_lhs => rw [hhalf]
    simp only [smul_add, smul_smul]
    rw [show (1 / 2 : ℝ) * (2 * t) = t by ring]
    abel)
  have m2 := logTr_midpoint (M := H₀ + (t / 2) • A) (hs2 t (hA.add hX)) (hs2 (-t) hX) (by
    conv_lhs => rw [hhalf]
    simp only [smul_add, smul_smul]
    rw [show (1 / 2 : ℝ) * t = t / 2 by ring, show (1 / 2 : ℝ) * -t = -(t / 2) by ring, neg_smul]
    abel)
  change logTr (H₀ + (2 * t) • X₀) ≤ logTr H₀ + _ at hc1
  change logTr (H₀ + (-t) • X₀) ≤ logTr H₀ + _ at hc2
  rw [abs_le]
  constructor
  · nlinarith [hlow'.1, hlow'.2]
  · nlinarith [hup'.1, hup'.2]

end HeisenbergDyson
