-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Selection

@[expose] public section

/-!
# Moments of random functions from the means of products

If the means of the products `Z(ζ₁) ⋯ Z(ζ_j)` of random functions come close to functions `R_j` that
have the exponential rate `s(x₁) + ⋯ + s(x_j)` at real points and are largest there, and if
`Z(-conj ζ)` is the complex conjugate of `Z(ζ)`, then the second and fourth moments have the rates of
`Selection.Moments`.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology

namespace HeisenbergDyson

/-- Random functions without zeros on the right half-plane. The means of products of at most `J` values
are within `η` of the functions `R`. -/
structure ReplicaSample (J : ℕ) (K η : ℝ) (R : ∀ j : ℕ, (Fin j → ℂ) → ℂ) (Ω : Type) [Fintype Ω]
    (w : Ω → ℝ) (Z : Ω → ℂ → ℂ) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  one : ∑ ω, w ω = 1
  entire : ∀ ω, Differentiable ℂ (Z ω)
  ne_zero : ∀ ω ζ, 0 < ζ.re → Z ω ζ ≠ 0
  conj : ∀ ω ζ, star (Z ω ζ) = Z ω (-star ζ)
  mean : ∀ j ≤ J, ∀ ζ : Fin j → ℂ, (∀ a, ‖ζ a‖ ≤ K) →
    ‖∑ ω, (w ω : ℂ) * ∏ a, Z ω (ζ a) - R j ζ‖ ≤ η

/-- The means of products of values have the rates `s(x₁) + ⋯ + s(x_j)`. -/
def ReplicaRates (s : ℝ → ℝ) : Prop :=
  ∀ (J : ℕ) (K ε T₀ : ℝ), 0 < ε → ∃ (T : ℝ) (R : ∀ j : ℕ, (Fin j → ℂ) → ℂ), T₀ ≤ T ∧ 0 < T ∧
    (∀ j ≤ J, ∀ ζ : Fin j → ℂ, ‖R j ζ‖ ≤ (R j fun a => ((ζ a).re : ℂ)).re) ∧
    (∀ j ≤ J, ∀ x : Fin j → ℝ, (∀ a, |x a| ≤ K) →
      Real.exp (T * (∑ a, s (x a) - ε)) ≤ (R j fun a => (x a : ℂ)).re ∧
        (R j fun a => (x a : ℂ)).re ≤ Real.exp (T * (∑ a, s (x a) + ε))) ∧
    ∀ η : ℝ, 0 < η → ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Z : Ω → ℂ → ℂ),
      ReplicaSample J K η R Ω w Z

namespace ReplicaSample

variable {J : ℕ} {K η : ℝ} {R : ∀ j : ℕ, (Fin j → ℂ) → ℂ} {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
  {Z : Ω → ℂ → ℂ}

lemma pair (h : ReplicaSample J K η R Ω w Z) (ω : Ω) (ζ : ℂ) :
    Z ω ζ * Z ω (-star ζ) = ((‖Z ω ζ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← h.conj, Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

lemma real_pair (h : ReplicaSample J K η R Ω w Z) (ω : Ω) (x : ℝ) :
    Z ω x * Z ω ((-x : ℝ) : ℂ) = ((‖Z ω x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← h.pair, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]

/-- The mean over a list of real points. -/
lemma mean_list (h : ReplicaSample J K η R Ω w Z) (l : List ℝ) (hl : l.length ≤ J)
    (hK : ∀ x ∈ l, |x| ≤ K) :
    ‖∑ ω, (w ω : ℂ) * (l.map fun x : ℝ => Z ω x).prod -
      R l.length (fun a => ((l.get a : ℝ) : ℂ))‖ ≤ η := by
  have h1 := h.mean l.length hl (fun a => ((l.get a : ℝ) : ℂ)) fun a => by
    rw [Complex.norm_real]
    exact hK _ (l.get_mem a)
  have h2 (ω : Ω) : ∏ a : Fin l.length, Z ω ((l.get a : ℝ) : ℂ) =
      (l.map fun x : ℝ => Z ω x).prod := by
    rw [← List.prod_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  simpa only [h2] using h1

end ReplicaSample

/-- A real number near a complex one. -/
private lemma near {a η : ℝ} {b : ℂ} (h : ‖(a : ℂ) - b‖ ≤ η) : a ≤ b.re + η ∧ b.re - η ≤ a := by
  have h1 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- The points of `p` and their negatives. -/
private def doubled (p : Finset ℝ) : List ℝ := p.toList ++ p.toList.map fun x => -x

private lemma doubled_length (p : Finset ℝ) : (doubled p).length = 2 * p.card := by
  simp [doubled]
  ring

private lemma doubled_bound {p : Finset ℝ} {K : ℝ} (h : ∀ x ∈ p, |x| ≤ K) :
    ∀ x ∈ doubled p, |x| ≤ K := by
  intro x hx
  rw [doubled, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact h x (Finset.mem_toList.mp hx)
  · rw [abs_neg]
    exact h y (Finset.mem_toList.mp hy)

private lemma doubled_sum {s : ℝ → ℝ} (hs : ∀ x, s (-x) = s x) (p : Finset ℝ) :
    ((doubled p).map s).sum = 2 * ∑ x ∈ p, s x := by
  rw [doubled, List.map_append, List.sum_append, List.map_map]
  have h1 : (s ∘ fun x => -x) = s := funext fun x => hs x
  rw [h1, Finset.sum_map_toList]
  ring

private lemma doubled_prod {J : ℕ} {K η : ℝ} {R : ∀ j : ℕ, (Fin j → ℂ) → ℂ} {Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {Z : Ω → ℂ → ℂ} (h : ReplicaSample J K η R Ω w Z) (p : Finset ℝ) (ω : Ω) :
    ((doubled p).map fun x : ℝ => Z ω x).prod = ((∏ x ∈ p, ‖Z ω x‖ ^ 2 : ℝ) : ℂ) := by
  rw [doubled, List.map_append, List.prod_append, List.map_map, Finset.prod_map_toList,
    Finset.prod_map_toList, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun x _ => h.real_pair ω x

private lemma list_sum_get (l : List ℝ) (s : ℝ → ℝ) : ∑ a, s (l.get a) = (l.map s).sum := by
  rw [← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

/-- Twice an exponential is at most an exponential with a slightly larger rate. -/
private lemma two_exp {T ε a b : ℝ} (hT : 4 / ε ≤ T) (hε : 0 < ε) (hab : a + ε / 2 ≤ b) :
    2 * Real.exp (T * a) ≤ Real.exp (T * b) := by
  have h4 : 4 ≤ T * ε := (div_le_iff₀ hε).mp hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : T * a + 1 ≤ T * b := by nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (T * a) ≤ Real.exp 1 * Real.exp (T * a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (T * a + 1) := by rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (T * b) := Real.exp_le_exp.mpr h1

/-- The mean over the points of a list is near the value of `R`. -/
private lemma list_near {J : ℕ} {K η : ℝ} {R : ∀ j : ℕ, (Fin j → ℂ) → ℂ} {Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {Z : Ω → ℂ → ℂ} (h : ReplicaSample J K η R Ω w Z) (l : List ℝ) (hl : l.length ≤ J)
    (hK : ∀ x ∈ l, |x| ≤ K) (F : Ω → ℝ) (hF : ∀ ω, (l.map fun x : ℝ => Z ω x).prod = (F ω : ℂ)) :
    ∑ ω, w ω * F ω ≤ (R l.length fun a => ((l.get a : ℝ) : ℂ)).re + η ∧
      (R l.length fun a => ((l.get a : ℝ) : ℂ)).re - η ≤ ∑ ω, w ω * F ω := by
  have h1 := h.mean_list l hl hK
  simp only [hF] at h1
  apply near
  push_cast
  exact h1

/-- The second moment at a complex point. -/
private lemma second_moment {J : ℕ} {K η T ε : ℝ} {s : ℝ → ℝ} (hs : ∀ x, s (-x) = s x)
    {R : ∀ j : ℕ, (Fin j → ℂ) → ℂ} {Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {Z : Ω → ℂ → ℂ} (h : ReplicaSample J K η R Ω w Z) (hJ : 2 ≤ J)
    (h1 : ∀ j ≤ J, ∀ ζ : Fin j → ℂ, ‖R j ζ‖ ≤ (R j fun a => ((ζ a).re : ℂ)).re)
    (h2 : ∀ j ≤ J, ∀ x : Fin j → ℝ, (∀ a, |x a| ≤ K) →
      (R j fun a => (x a : ℂ)).re ≤ Real.exp (T * (∑ a, s (x a) + ε))) {ζ : ℂ} (hζ : ‖ζ‖ ≤ K) :
    ∑ ω, w ω * ‖Z ω ζ‖ ^ 2 ≤ Real.exp (T * (2 * s ζ.re + ε)) + η := by
  have hre : |ζ.re| ≤ K := (Complex.abs_re_le_norm ζ).trans hζ
  have h3 := h.mean 2 hJ ![ζ, -star ζ] fun a => by
    fin_cases a
    · exact hζ
    · simpa using hζ
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h.pair] at h3
  have h4 : ‖((∑ ω, w ω * ‖Z ω ζ‖ ^ 2 : ℝ) : ℂ) - R 2 ![ζ, -star ζ]‖ ≤ η := by
    push_cast at h3 ⊢
    exact h3
  have h5 : (fun a => ((![ζ, -star ζ] a).re : ℂ)) = fun a => ((![ζ.re, -ζ.re] a : ℝ) : ℂ) := by
    funext a
    fin_cases a <;> simp
  have h6 := h1 2 hJ ![ζ, -star ζ]
  rw [h5] at h6
  have h7 := h2 2 hJ ![ζ.re, -ζ.re] fun a => by
    fin_cases a
    · exact hre
    · simpa using hre
  have h8 : ∑ a, s (![ζ.re, -ζ.re] a) = 2 * s ζ.re := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hs]
    ring
  rw [h8] at h7
  have h9 := (near h4).1
  linarith [Complex.re_le_norm (R 2 ![ζ, -star ζ])]

/-- **The moments from the rates of the means of products.** -/
theorem moments_of_replicaRates {s : ℝ → ℝ} (hs : ∀ x, s (-x) = s x)
    (hb : ∀ K : ℝ, ∃ B : ℝ, ∀ x, |x| ≤ K → B ≤ s x) (h : ReplicaRates s) : Selection.Moments s := by
  intro K p ε T₀ hK hp hε
  set K' : ℝ := K + ∑ x ∈ p, |x| with hK'
  have hp' : ∀ x ∈ p, |x| ≤ K' := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |x|) (fun y _ => abs_nonneg y) hx
    linarith
  have hKK : K ≤ K' := by
    have : 0 ≤ ∑ x ∈ p, |x| := Finset.sum_nonneg fun y _ => abs_nonneg y
    linarith
  obtain ⟨T, R, hT0, hT, hR1, hR2, hS⟩ := h (4 * p.card + 2) K' (ε / 4) (max T₀ (4 / ε)) (by positivity)
  have hTε : 4 / ε ≤ T := (le_max_right _ _).trans hT0
  obtain ⟨B, hB⟩ := hb K'
  set S : ℝ := ∑ x ∈ p, s x with hSdef
  set η : ℝ := min (Real.exp (T * (2 * B))) (min (Real.exp (T * (2 * S - ε))) (Real.exp (T * (4 * S))))
    with hη
  have hη0 : 0 < η := by simp only [hη, lt_min_iff]; exact ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
  have hη1 : η ≤ Real.exp (T * (2 * B)) := min_le_left _ _
  have hη2 : η ≤ Real.exp (T * (2 * S - ε)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ Real.exp (T * (4 * S)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ω, hΩ, w, Z, hZ⟩ := hS η hη0
  refine ⟨T, Ω, hΩ, w, Z, (le_max_left _ _).trans hT0, hT, hZ.nonneg, hZ.one, hZ.entire, hZ.ne_zero,
    fun ζ _ hζ => ?_, ?_, ?_⟩
  · have h1 := second_moment hs hZ (by omega) hR1 (fun j hj x hx => (hR2 j hj x hx).2)
      (hζ.trans hKK)
    have h2 : B ≤ s ζ.re := hB _ ((Complex.abs_re_le_norm ζ).trans (hζ.trans hKK))
    have h3 : Real.exp (T * (2 * B)) ≤ Real.exp (T * (2 * s ζ.re + ε / 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hT.le)
    have h4 := two_exp (a := 2 * s ζ.re + ε / 4) (b := 2 * s ζ.re + ε) hTε hε (by linarith)
    linarith
  · have hl : (doubled p).length ≤ 4 * p.card + 2 := by rw [doubled_length]; omega
    have h1 := (list_near hZ (doubled p) hl (doubled_bound hp') _ (doubled_prod hZ p)).2
    have h2 := (hR2 _ hl (fun a => (doubled p).get a) fun a =>
      doubled_bound hp' _ ((doubled p).get_mem a)).1
    rw [list_sum_get, doubled_sum hs] at h2
    have h4 := two_exp (a := 2 * S - ε) (b := 2 * S - ε / 4) hTε hε (by linarith)
    linarith
  · have hl : (doubled p ++ doubled p).length ≤ 4 * p.card + 2 := by
      rw [List.length_append, doubled_length]; omega
    have hb2 : ∀ x ∈ doubled p ++ doubled p, |x| ≤ K' := fun x hx =>
      (List.mem_append.mp hx).elim (doubled_bound hp' x) (doubled_bound hp' x)
    have h1 := (list_near hZ (doubled p ++ doubled p) hl hb2
      (fun ω => (∏ x ∈ p, ‖Z ω x‖ ^ 2) ^ 2) fun ω => by
        rw [List.map_append, List.prod_append, doubled_prod hZ p, ← Complex.ofReal_mul, sq]).1
    have h2 := (hR2 _ hl (fun a => (doubled p ++ doubled p).get a) fun a =>
      hb2 _ ((doubled p ++ doubled p).get_mem a)).2
    rw [list_sum_get, List.map_append, List.sum_append, doubled_sum hs] at h2
    have h3 : Real.exp (T * (4 * S)) ≤ Real.exp (T * (2 * S + 2 * S + ε / 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hT.le)
    have h4 := two_exp (a := 2 * S + 2 * S + ε / 4) (b := 4 * S + ε) hTε hε (by linarith)
    linarith

end HeisenbergDyson
