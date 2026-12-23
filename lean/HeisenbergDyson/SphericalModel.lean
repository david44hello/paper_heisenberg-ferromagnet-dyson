-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SpinRotation
public import HeisenbergDyson.TorusLimit
public import HeisenbergDyson.MainStatements
public import HeisenbergDyson.SphericalModelResults
public import HeisenbergFerromagnet.Spherical.ZerosAndLangevin

@[expose] public section

/-!
# From the order on the torus to the spherical law

If the mean square of the total spin per volume is at least the square of the magnetization, then the
total spin concentrates, and the laws of all components, the zeros and the crossover follow.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- **Order on the torus**, (9.33): the mean square of the total spin per volume is asymptotically at
least the square of the magnetization. -/
def TorusOrder (C : FiniteRangeCoupling d) (β : ℝ) : Prop :=
  ∀ r : ℝ, r < magnetization C β 0 ^ 2 → ∀ᶠ n : ℕ in atTop,
    r ≤ torusExpectation C n β 0 (casimir _ C.S_twice) / evenVolume d n ^ 2

open Spherical

section Parts
variable (C : FiniteRangeCoupling d) {β : ℝ}

/-- (1.20) from the moments without field. -/
lemma sphericalLaw_of (hm : 0 < magnetization C β 0) {n₀ : ℕ}
    (hzero : ∀ u : Fin 3 → ℝ, (∑ a : Fin 3, u a ^ 2 = 1) → ∀ k : ℕ,
      Tendsto (fun n => torusExpectation C (n + n₀) β 0
        (momentOp (Site d (n + n₀)) C.S_twice (euc u) k)) atTop
        (𝓝 (magnetization C β 0 ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k)))) :
    Main.SphericalLaw C β := by
  refine ⟨hm, fun u k hu => ?_⟩
  have h1 := hzero u.ofLp (sum_coords hu) k
  simp only [momentOp_eq]
  rw [Sphere.sphereAverage_inner_pow, hu, one_pow, one_mul, ← integral_Icc_pow]
  exact (tendsto_add_atTop_iff_nat (f := fun n => torusExpectation C n β 0
    (momentOp (Site d n) C.S_twice u k)) n₀).1 h1

/-- (1.22) from the limit and the zeros of `Φ`. -/
lemma scaledZeros_of (hβ : 0 < β) (hm : 0 < magnetization C β 0) {W : ℕ → ℕ → ℝ}
    (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n)) {n₀ : ℕ}
    (hPhi : ∀ R : ℝ, 0 < R → TendstoUniformlyOn
      (fun n => phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)))
      (sinhSinc (magnetization C β 0)) atTop (Metric.closedBall 0 R))
    (hzeros : ∀ K : ℕ, 1 ≤ K → ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ y : Fin K → ℝ,
      (∀ j : Fin K, |y j - Real.pi * ((j.1 + 1 : ℕ) : ℝ) / magnetization C β 0| < ε ∧
        phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) (Complex.I * (y j : ℂ)) = 0 ∧
        phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) (-Complex.I * (y j : ℂ)) = 0 ∧
        deriv (phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)))
          (Complex.I * (y j : ℂ)) ≠ 0 ∧
        deriv (phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)))
          (-Complex.I * (y j : ℂ)) ≠ 0) ∧
      ∀ t : ℂ, ‖t‖ ≤ ((K : ℝ) + 1 / 2) * Real.pi / magnetization C β 0 →
        phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) t = 0 →
          ∃ j : Fin K, t = Complex.I * (y j : ℂ) ∨ t = -Complex.I * (y j : ℂ)) :
    Main.ScaledZeros C β := by
  constructor
  · simp only [torus_ratio C hβ (hW _)]
    exact locally_of_balls (F := fun n t => phi (levels C n) (W n) (evenVolume d n) t) n₀ hPhi
  · intro K ε hε
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · refine Eventually.of_forall fun n => ⟨fun j => (j : ℝ) + 1, by norm_num, fun i j hij => ?_,
        by simp, by simp, fun _ _ => Or.inr (by simp)⟩
      have : (i : ℝ) < j := by exact_mod_cast hij
      simpa using this
    · have hpos : 0 < min ε (Real.pi / (4 * magnetization C β 0)) := lt_min hε (by positivity)
      obtain ⟨N₀, hN₀⟩ := hzeros K hK _ hpos
      refine eventually_shift n₀ (eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
      obtain ⟨y, hy, hall⟩ := hN₀ n hn
      obtain ⟨z, h1, h2, h3, h4, h5⟩ :=
        zeros_of_phi C hβ hW (n + n₀) hm (min_le_right _ _) hy hall hpos
      exact ⟨z, h1, h2, h3, fun j hj => (h4 j hj).trans (min_le_left _ _), h5⟩

/-- (1.23), the tilted moments and the concentration. -/
lemma langevinCrossover_of (hβ : 0 < β) (hm : 0 < magnetization C β 0) {W : ℕ → ℕ → ℝ}
    (hW : ∀ n, LevelLaw (torusGibbs C β n) (W n)) {n₀ : ℕ}
    (hlang : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun n (ξ : ℝ) =>
        deriv (fun x : ℝ =>
          (phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) (x : ℂ)).re) ξ /
            (phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) (ξ : ℂ)).re)
        (langevinMag (magnetization C β 0)) atTop (Set.Icc (-R) R) ∧
      TendstoUniformlyOn (fun n (ξ : ℝ) => deriv (fun y : ℝ =>
        deriv (fun x : ℝ =>
          (phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) (x : ℂ)).re) y /
            (phi (levels C (n + n₀)) (W (n + n₀)) (evenVolume d (n + n₀)) (y : ℂ)).re) ξ)
        (langevinSusc (magnetization C β 0)) atTop (Set.Icc (-R) R))
    (hmgf : ∀ (R : ℝ) (u : Fin 3 → ℝ), 0 < R → (∑ a : Fin 3, u a ^ 2 = 1) → TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => spinMean (tilted (torusGibbs C β (n + n₀)) p.1)
        (expOp (Site d (n + n₀)) C.S_twice (euc u) p.2))
      (fun p : ℝ × ℝ => (sinhSinc (magnetization C β 0)
        (√((p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2) : ℂ)).re /
          (sinhSinc (magnetization C β 0) (p.1 : ℂ)).re) atTop (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hconc : ∀ h_seq : ℕ → ℝ, (∀ n, 0 < h_seq n) → Tendsto h_seq atTop (𝓝 0) →
      Tendsto (fun n => β * evenVolume d (n + n₀) * h_seq n) atTop atTop →
      ∀ u : Fin 3 → ℝ, (∑ a : Fin 3, u a ^ 2 = 1) → ∀ k : ℕ,
        Tendsto (fun n => torusExpectation C (n + n₀) β (h_seq n)
          (momentOp (Site d (n + n₀)) C.S_twice (euc u) k)) atTop
          (𝓝 ((magnetization C β 0 * u 2) ^ k))) :
    Main.LangevinCrossover C β := by
  refine ⟨?_, ?_, fun u k hu => ?_, fun field h1 h2 h3 u k hu => ?_⟩
  · simp only [mean_third_scaled C hβ hW]
    refine locally_of_balls n₀ fun R hR => ?_
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact (hlang R hR).1
  · simp only [susceptibility_scaled C hβ hW]
    refine locally_of_balls n₀ fun R hR => ?_
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact (hlang R hR).2
  · simp only [momentOp_eq]
    have h4 := tilted_moments C hβ hW hm (magnetization_le C hβ) n₀ hu
      (fun R hR => hmgf R u.ofLp hR (sum_coords hu)) k
    refine locally_of_balls n₀ fun R _ => ?_
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall 0 R)).1 h4.tendstoLocallyUniformlyOn
  · simp only [momentOp_eq]
    exact (tendsto_add_atTop_iff_nat (f := fun n => torusExpectation C n β (field n)
      (momentOp (Site d n) C.S_twice u k)) n₀).1
        (hconc (fun n => field (n + n₀)) (fun n => h1 _) (h2.comp (tendsto_add_atTop_nat n₀))
          (h3.comp (tendsto_add_atTop_nat n₀)) u.ofLp (sum_coords hu) k)

end Parts

/-- **The spherical law, the zeros and the crossover.** -/
theorem spherical_of_order (C : FiniteRangeCoupling d) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < magnetization C β 0) (h : TorusOrder C β) :
    Main.SphericalLaw C β ∧ Main.ScaledZeros C β ∧ Main.LangevinCrossover C β := by
  obtain ⟨W, hW⟩ := exists_torus_laws C β
  have hc := torus_concentrates C hβ hm h hW
  obtain ⟨-, hzero, hPhi, hzeros, hlang, hmgf, hconc⟩ :=
    t09_spherical_law_lee_yang_zeros_and_langevin_crossover.2.2 d C
      (torusModel C hβ hm hW hc C.range le_rfl)
  exact ⟨sphericalLaw_of C hm hzero, scaledZeros_of C hβ hm hW hPhi hzeros,
    langevinCrossover_of C hβ hm hW hlang hmgf hconc⟩

end HeisenbergDyson
