-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.HullRoutes
import HeisenbergDyson.HolePoincare

/-!
# A Poincaré inequality at the exits of small holes

If all clusters of removed sites near a box are much smaller than the box, then every walk that starts in
the box soon meets a site that is not removed, and the values of a function at these exits fluctuate by at
most the energy over the edges between sites that are not removed.
-/

noncomputable section
open scoped Classical BigOperators
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeComponents

namespace HeisenbergDyson.Holes

open private mem_box_iff mem_box_zero_iff mean variance box_poincare
  walkEnergy walkEnergy_nonneg walk_diff_sq_le walk_length_le_card walkEnergy_le_sum
  from HeisenbergDyson.HolePoincare

/-- The energy of `g` over the lattice edges in the box, enlarged by `r`, that avoid `Z`. -/
def freeEnergy {d : ℕ} (Z : Set (Fin d → ℤ)) (lo hi : Fin d → ℤ) (r : ℕ) (g : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ box lo hi r, ∑ y ∈ box lo hi r, if Step x y ∧ x ∉ Z ∧ y ∉ Z then (g x - g y) ^ 2 else 0

private lemma freeEnergy_nonneg {d : ℕ} (Z : Set (Fin d → ℤ)) (lo hi : Fin d → ℤ) (r : ℕ)
    (g : (Fin d → ℤ) → ℝ) : 0 ≤ freeEnergy Z lo hi r g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs; exact sq_nonneg _; exact le_rfl

private lemma path_sum_aux (d : ℕ) (R : ℕ) (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρR : ρ ≤ (R : ℝ))
    (lo hi : Fin d → ℤ) (Z : Set (Fin d → ℤ)) (A : Finset (Fin d → ℤ))
    (e f : (Fin d → ℤ) → Fin d → ℤ) (hA : A ⊆ box lo hi 0)
    (hpaths : ∀ u ∈ A, ∃ p : (latticeGraph Zᶜ).Walk (e u) (f u),
      p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ ρ)
    (g : (Fin d → ℤ) → ℝ) :
    ∑ u ∈ A, (g (e u) - g (f u)) ^ 2 ≤ (5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g := by
  have hρ0 : 0 ≤ ρ := by linarith
  let r : ℕ := Nat.ceil ρ
  have hρ_le_r : ρ ≤ (r : ℝ) := Nat.le_ceil ρ
  have hr_le_R : r ≤ R := Nat.ceil_le.mpr hρR
  have hr_lt : (r : ℝ) < ρ + 1 := Nat.ceil_lt_add_one hρ0
  have h2r : 2 * (r : ℝ) + 1 ≤ 5 * ρ := by linarith
  let E : (Fin d → ℤ) → ℝ := fun x =>
    ∑ y ∈ box lo hi R, if Step x y ∧ x ∉ Z ∧ y ∉ Z then (g x - g y) ^ 2 else 0
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x =>
    Finset.sum_nonneg fun y _ => by split_ifs; exact sq_nonneg _; exact le_rfl
  have hball_sub : ∀ u ∈ box lo hi 0, ballFinset d r u ⊆ box lo hi R := by
    intro u hu z hz
    have hzball : z ∈ Ball (r : ℤ) u := (mem_ballFinset d r u z).mp hz
    refine (mem_box_iff lo hi R z).mpr fun j => ?_
    have huj := (mem_box_zero_iff lo hi u).mp hu j
    have hzj := abs_le.mp (hzball j)
    have hrRz : (r : ℤ) ≤ (R : ℤ) := by exact_mod_cast hr_le_R
    omega
  have hterm : ∀ u ∈ A,
      (g (e u) - g (f u)) ^ 2 ≤ (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x := by
    intro u hu
    have hu0 : u ∈ box lo hi 0 := hA hu
    obtain ⟨p, hpath, hpdist⟩ := hpaths u hu
    have hpsub : ∀ z ∈ p.support, z ∈ ballFinset d r u := by
      intro z hz
      rw [mem_ballFinset]
      exact (dist_le_iff_mem_ball u z).mp (le_trans (hpdist z hz) hρ_le_r)
    have hpbox : ∀ z ∈ p.support, z ∈ box lo hi R := fun z hz => hball_sub u hu0 (hpsub z hz)
    have h1 := walk_diff_sq_le g p
    have h2 : (p.length : ℝ) ≤ ((ballFinset d r u).card : ℝ) :=
      Nat.cast_le.mpr (walk_length_le_card p hpath (ballFinset d r u) hpsub)
    have h3 := walkEnergy_le_sum g (box lo hi R) p hpath (ballFinset d r u) hpsub hpbox
    have h3' : walkEnergy g p ≤ ∑ x ∈ ballFinset d r u, E x := by
      refine le_trans h3 (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : Step x y ∧ x ∉ Z ∧ y ∉ Z <;> simp [hxy]
    have hcard : ((ballFinset d r u).card : ℝ) = (2 * (r : ℝ) + 1) ^ d := by
      rw [ballFinset_card]; push_cast; rfl
    calc (g (e u) - g (f u)) ^ 2
        ≤ (p.length : ℝ) * walkEnergy g p := h1
      _ ≤ ((ballFinset d r u).card : ℝ) * walkEnergy g p :=
            mul_le_mul_of_nonneg_right h2 (walkEnergy_nonneg g p)
      _ ≤ ((ballFinset d r u).card : ℝ) * ∑ x ∈ ballFinset d r u, E x :=
            mul_le_mul_of_nonneg_left h3' (Nat.cast_nonneg _)
      _ = (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x := by rw [hcard]
  have hdouble :
      ∑ u ∈ A, ∑ x ∈ ballFinset d r u, E x ≤
      (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ box lo hi R, E x := by
    have hrewrite : ∑ u ∈ A, ∑ x ∈ ballFinset d r u, E x =
        ∑ u ∈ A, ∑ x ∈ box lo hi R, if x ∈ ballFinset d r u then E x else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_filter]
      have hfilt : (box lo hi R).filter (· ∈ ballFinset d r u) = ballFinset d r u := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx => hball_sub u (hA hu) hx
      rw [hfilt]
    rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : A.filter (fun u => x ∈ ballFinset d r u) ⊆ ballFinset d r x := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [mem_ballFinset] at hu ⊢
      exact ball_symm hu.2
    have hcard : ((A.filter (fun u => x ∈ ballFinset d r u)).card : ℝ) ≤
        (2 * (r : ℝ) + 1) ^ d := by
      calc ((A.filter (fun u => x ∈ ballFinset d r u)).card : ℝ)
          ≤ ((ballFinset d r x).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = (2 * (r : ℝ) + 1) ^ d := by rw [ballFinset_card]; push_cast; rfl
    exact mul_le_mul_of_nonneg_right hcard (hE_nonneg x)
  have hpow : (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d ≤
      (5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) := by
    calc (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d
        = (2 * (r : ℝ) + 1) ^ (2 * d) := by rw [two_mul d, pow_add]
      _ ≤ (5 * ρ) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h2r (2 * d)
      _ = (5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) := mul_pow 5 ρ (2 * d)
  have hS0 : 0 ≤ ∑ x ∈ box lo hi R, E x := Finset.sum_nonneg fun x _ => hE_nonneg x
  calc ∑ u ∈ A, (g (e u) - g (f u)) ^ 2
      ≤ ∑ u ∈ A, ((2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x) :=
          Finset.sum_le_sum hterm
    _ = (2 * (r : ℝ) + 1) ^ d * ∑ u ∈ A, ∑ x ∈ ballFinset d r u, E x := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * (r : ℝ) + 1) ^ d * ((2 * (r : ℝ) + 1) ^ d * ∑ x ∈ box lo hi R, E x) :=
          mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = ((2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d) * ∑ x ∈ box lo hi R, E x := by ring
    _ ≤ ((5 : ℝ) ^ (2 * d) * ρ ^ (2 * d)) * ∑ x ∈ box lo hi R, E x :=
          mul_le_mul_of_nonneg_right hpow hS0
    _ = (5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g := rfl

/-- **Poincaré inequality on a box for the images of a routing.** The routes of the steps in the box have
the size `ρ` at most and avoid `Z`. -/
theorem routed_poincare (d : ℕ) :
    ∃ K ≥ 0, ∀ (R : ℕ) (ρ : ℝ), 1 ≤ ρ → ρ ≤ R → ∀ lo hi : Fin d → ℤ,
      (∀ j, lo j ≤ hi j ∧ hi j - lo j ≤ 4 * R) →
      ∀ (Z : Set (Fin d → ℤ)) (ψ : (Fin d → ℤ) → Fin d → ℤ),
      (∀ u ∈ box lo hi 0, ∀ v ∈ box lo hi 0, Step u v → ∃ p : (latticeGraph Zᶜ).Walk (ψ u) (ψ v),
        p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ ρ) →
      ∀ g : (Fin d → ℤ) → ℝ, ∃ c : ℝ,
        ∑ u ∈ box lo hi 0, (g (ψ u) - c) ^ 2 ≤ K * (R : ℝ) ^ 2 * ρ ^ (2 * d) * freeEnergy Z lo hi R g := by
  refine ⟨20 * (d : ℝ) * (5 : ℝ) ^ (2 * d), by positivity, ?_⟩
  intro R ρ hρ1 hρR lo hi hlo Z ψ hroute g
  have hρ0 : 0 ≤ ρ := by linarith
  have hR1_real : (1 : ℝ) ≤ (R : ℝ) := le_trans hρ1 hρR
  have hFE0 : 0 ≤ freeEnergy Z lo hi R g := freeEnergy_nonneg Z lo hi R g
  have h4R : (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) ≤ 20 * (R : ℝ) ^ 2 := by
    have hdiff : 20 * (R : ℝ) ^ 2 - (4 * (R : ℝ) + 1) * (4 * (R : ℝ)) =
        4 * (R : ℝ) * ((R : ℝ) - 1) := by ring
    have hnn : 0 ≤ 4 * (R : ℝ) * ((R : ℝ) - 1) := by
      have : 0 ≤ (R : ℝ) - 1 := sub_nonneg.mpr hR1_real
      positivity
    push_cast
    linarith
  have hswap :
      ∑ u ∈ box lo hi 0, ∑ j : Fin d,
        (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0) =
      ∑ j : Fin d, ∑ u ∈ (box lo hi 0).filter (fun u => u j < hi j),
        (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
  have hj_bound : ∀ j : Fin d,
      ∑ u ∈ (box lo hi 0).filter (fun u => u j < hi j),
        (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 ≤
      (5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g := by
    intro j
    refine path_sum_aux d R ρ hρ1 hρR lo hi Z
      ((box lo hi 0).filter (fun u => u j < hi j))
      ψ (fun u => ψ (Function.update u j (u j + 1))) (Finset.filter_subset _ _) ?_ g
    intro u hu
    rw [Finset.mem_filter] at hu
    have hv : Function.update u j (u j + 1) ∈ box lo hi 0 := by
      refine (mem_box_zero_iff lo hi _).mpr fun k => ?_
      have huk := (mem_box_zero_iff lo hi u).mp hu.1 k
      have hlt := hu.2
      by_cases hkj : k = j
      · have hupd : Function.update u j (u j + 1) k = u j + 1 := by simp [hkj]
        rw [hupd, hkj]
        rw [hkj] at huk
        omega
      · have hupd : Function.update u j (u j + 1) k = u k := by simp [hkj]
        rw [hupd]
        exact huk
    exact hroute u hu.1 _ hv ⟨j, Or.inl (by simp), fun k hk => by simp [hk]⟩
  have hstep_sum :
      ∑ u ∈ box lo hi 0, ∑ j : Fin d,
        (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0) ≤
      (d : ℝ) * ((5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g) := by
    rw [hswap]
    calc ∑ j : Fin d, ∑ u ∈ (box lo hi 0).filter (fun u => u j < hi j),
            (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2
        ≤ ∑ _j : Fin d, ((5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g) :=
            Finset.sum_le_sum fun j _ => hj_bound j
      _ = (d : ℝ) * ((5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨mean (box lo hi 0) (fun u => g (ψ u)), ?_⟩
  have hpoinc := box_poincare d lo hi (4 * R)
    (fun j => ⟨(hlo j).1, by have h := (hlo j).2; push_cast at h ⊢; exact h⟩)
    (fun u => g (ψ u))
  calc ∑ u ∈ box lo hi 0, (g (ψ u) - mean (box lo hi 0) (fun u => g (ψ u))) ^ 2
      = variance (box lo hi 0) (fun u => g (ψ u)) := rfl
    _ ≤ (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
          ∑ u ∈ box lo hi 0, ∑ j : Fin d,
            (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0) :=
          hpoinc
    _ ≤ (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
          ((d : ℝ) * ((5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g)) :=
          mul_le_mul_of_nonneg_left hstep_sum (by positivity)
    _ ≤ (20 * (R : ℝ) ^ 2) *
          ((d : ℝ) * ((5 : ℝ) ^ (2 * d) * ρ ^ (2 * d) * freeEnergy Z lo hi R g)) :=
          mul_le_mul_of_nonneg_right h4R (by positivity)
    _ = (20 * (d : ℝ) * (5 : ℝ) ^ (2 * d)) * (R : ℝ) ^ 2 * ρ ^ (2 * d) * freeEnergy Z lo hi R g := by
          ring

/-- **One path.** A function changes along a path of the size `ρ` by at most the energy near the path. The
sum over the starting points in the box counts every edge a bounded number of times. -/
theorem path_sum (d : ℕ) :
    ∃ K ≥ 0, ∀ (R : ℕ) (ρ : ℝ), 1 ≤ ρ → ρ ≤ R → ∀ lo hi : Fin d → ℤ,
      ∀ (Z : Set (Fin d → ℤ)) (A : Finset (Fin d → ℤ)) (e f : (Fin d → ℤ) → Fin d → ℤ), A ⊆ box lo hi 0 →
      (∀ u ∈ A, ∃ p : (latticeGraph Zᶜ).Walk (e u) (f u), p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ ρ) →
      ∀ g : (Fin d → ℤ) → ℝ,
        ∑ u ∈ A, (g (e u) - g (f u)) ^ 2 ≤ K * ρ ^ (2 * d) * freeEnergy Z lo hi R g :=
  ⟨(5 : ℝ) ^ (2 * d), by positivity, fun R ρ hρ1 hρR lo hi Z A e f hA hpaths g =>
    path_sum_aux d R ρ hρ1 hρR lo hi Z A e f hA hpaths g⟩

private lemma sq_sub_le_two_mul (a b c : ℝ) :
    (b - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (a - c) ^ 2 := by
  have h : 2 * (a - b) ^ 2 + 2 * (a - c) ^ 2 - (b - c) ^ 2 = (2 * a - b - c) ^ 2 := by ring
  linarith [sq_nonneg (2 * a - b - c)]

/-- **Poincaré inequality at the exits.** The clusters of `Z` near the box have the size
`R ^ (1 / (100 d))` at most. Every site `x` of the box has a set `S x` around it, empty or containing `x`,
whose exits are not in `Z`. -/
theorem hole_exit (d : ℕ) (hd : 2 ≤ d) :
    ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ lo hi : Fin d → ℤ,
      (∀ j, lo j ≤ hi j ∧ hi j - lo j ≤ 4 * R) → ∀ Z : Set (Fin d → ℤ), Z ⊆ box lo hi R →
      (∀ z ∈ Z, ∀ w ∈ Component Z z, dist z w ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * d))) →
      ∃ S : (Fin d → ℤ) → Set (Fin d → ℤ),
        (∀ x, x ∈ S x ∨ S x = ∅) ∧
        (∀ x ∈ box lo hi 0, ∀ z ∈ S x, dist x z ≤ K * (R : ℝ) ^ ((1 : ℝ) / (100 * d))) ∧
        (∀ x y, ExitAt (S x) x y → y ∉ Z) ∧
        ∀ g : (Fin d → ℤ) → ℝ, ∃ c : ℝ, ∀ (A : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → Fin d → ℤ),
          A ⊆ box lo hi 0 → (∀ x ∈ A, ExitAt (S x) x (y x)) →
          ∑ x ∈ A, (g (y x) - c) ^ 2 ≤
            K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) * freeEnergy Z lo hi R g := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let ν : ℝ := (1 : ℝ) / (100 * (d : ℝ))
  have hν0 : 0 ≤ ν := by positivity
  have hν1 : ν < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨D, hD1, hroute⟩ := hull_routes hd ν 1 hν0 hν1 (by norm_num)
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨T, _hT1, hT⟩ := RoutingDecay.eventually_half (C := 8 * D) hν1
  obtain ⟨K₁, hK₁0, hps⟩ := path_sum d
  obtain ⟨K₂, hK₂0, hrp⟩ := routed_poincare d
  have hK₁_nonneg : 0 ≤ K₁ := hK₁0
  have hK₂_nonneg : 0 ≤ K₂ := hK₂0
  let K : ℝ := max (8 * D) ((2 * K₁ + 2 * K₂) * (8 * D) ^ (2 * d))
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), max 1 (Nat.ceil T), ?_⟩
  intro R hR lo hi hlo Z hZbox hcomp
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hRT : T ≤ (R : ℝ) :=
    le_trans (Nat.le_ceil T) (by exact_mod_cast le_trans (le_max_right _ _) hR)
  have hZfin : Z.Finite := (box lo hi R).finite_toSet.subset hZbox
  let j₀ : Fin d := ⟨0, by omega⟩
  let y₀ : Fin d → ℤ := fun j => if j = j₀ then lo j - 3 * (R : ℤ) else lo j
  have hcomp' : ∀ z ∈ Z, ∀ w ∈ Component Z z, dist z w ≤ 1 * (1 + dist z y₀) ^ ν := by
    intro z hz w hw
    have hnotball : z ∉ Ball (R : ℤ) y₀ := by
      intro hball
      have hj := hball j₀
      have hzj := ((mem_box_iff lo hi R z).mp (Finset.mem_coe.mp (hZbox hz)) j₀).1
      have hy0 : y₀ j₀ = lo j₀ - 3 * (R : ℤ) := if_pos rfl
      rw [hy0] at hj
      have hR1z : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR1
      have habs : z j₀ - (lo j₀ - 3 * (R : ℤ)) ≤ |z j₀ - (lo j₀ - 3 * (R : ℤ))| := le_abs_self _
      omega
    have hdist_gt : (R : ℝ) < dist z y₀ := by
      rw [dist_comm]
      by_contra hle
      push_neg at hle
      exact hnotball ((dist_le_iff_mem_ball (r := R) y₀ z).mp hle)
    rw [one_mul]
    exact le_trans (hcomp z hz w hw)
      (Real.rpow_le_rpow (by positivity) (by linarith) hν0)
  obtain ⟨ψ, S, _hψZ, hSmem, hSdist, hψstep, hSexit⟩ := hroute Z hZfin y₀ hcomp'
  let ρ : ℝ := 8 * D * (R : ℝ) ^ ν
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_le_R : ρ ≤ (R : ℝ) := by
    have hhalf := hT (R : ℝ) hRT
    linarith
  have hRν_ge_one : 1 ≤ (R : ℝ) ^ ν := Real.one_le_rpow hR1_real hν0
  have h1_le_ρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le (by linarith) hRν_ge_one
  have hdist_bound : ∀ u ∈ box lo hi 0, D * (1 + dist u y₀) ^ ν ≤ ρ := by
    intro u hu
    have huball : u ∈ Ball ((7 * R : ℕ) : ℤ) y₀ := by
      intro j
      have huj := (mem_box_zero_iff lo hi u).mp hu j
      have hloj := hlo j
      have hyj : y₀ j = if j = j₀ then lo j - 3 * (R : ℤ) else lo j := rfl
      rw [hyj]
      split_ifs <;> (rw [abs_le]; push_cast; omega)
    have hduy : dist u y₀ ≤ 7 * (R : ℝ) := by
      rw [dist_comm]
      have h := (dist_le_iff_mem_ball (r := 7 * R) y₀ u).mpr huball
      push_cast at h
      exact h
    have h1 : (1 + dist u y₀) ^ ν ≤ (8 * (R : ℝ)) ^ ν :=
      Real.rpow_le_rpow (by linarith [dist_nonneg (x := u) (y := y₀)]) (by linarith) hν0
    have h2 : (8 * (R : ℝ)) ^ ν = (8 : ℝ) ^ ν * (R : ℝ) ^ ν :=
      Real.mul_rpow (by norm_num) (by positivity)
    have h3 : (8 : ℝ) ^ ν ≤ 8 := by
      calc (8 : ℝ) ^ ν ≤ (8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hν1)
        _ = 8 := Real.rpow_one 8
    have hRν0 : 0 ≤ (R : ℝ) ^ ν := by positivity
    calc D * (1 + dist u y₀) ^ ν
        ≤ D * (8 * (R : ℝ)) ^ ν := mul_le_mul_of_nonneg_left h1 hD0
      _ = D * ((8 : ℝ) ^ ν * (R : ℝ) ^ ν) := by rw [h2]
      _ ≤ D * (8 * (R : ℝ) ^ ν) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hRν0) hD0
      _ = ρ := by ring
  refine ⟨S, hSmem, ?_, fun x y hxy => (hSexit x y hxy).1, ?_⟩
  · intro x hx z hz
    have h1 : dist x z ≤ ρ := le_trans (hSdist x z hz) (hdist_bound x hx)
    have hK8 : 8 * D ≤ K := le_max_left _ _
    exact le_trans h1 (mul_le_mul_of_nonneg_right hK8 (by positivity))
  · intro g
    have hψroute : ∀ u ∈ box lo hi 0, ∀ v ∈ box lo hi 0, Step u v →
        ∃ p : (latticeGraph Zᶜ).Walk (ψ u) (ψ v), p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ ρ := by
      intro u hu v _ huv
      obtain ⟨p, hpath, hpdist⟩ := hψstep u v huv
      exact ⟨p, hpath, fun z hz => le_trans (hpdist z hz) (hdist_bound u hu)⟩
    obtain ⟨c, hc⟩ := hrp R ρ h1_le_ρ hρ_le_R lo hi hlo Z ψ hψroute g
    refine ⟨c, ?_⟩
    intro A y hA hAexit
    have hApaths : ∀ u ∈ A, ∃ p : (latticeGraph Zᶜ).Walk (ψ u) (y u),
        p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ ρ := by
      intro u hu
      obtain ⟨_, p, hpath, hpdist⟩ := hSexit u (y u) (hAexit u hu)
      exact ⟨p, hpath, fun z hz => le_trans (hpdist z hz) (hdist_bound u (hA hu))⟩
    have h1 : ∑ x ∈ A, (g (ψ x) - g (y x)) ^ 2 ≤ K₁ * ρ ^ (2 * d) * freeEnergy Z lo hi R g :=
      hps R ρ h1_le_ρ hρ_le_R lo hi Z A ψ y hA hApaths g
    have h2 : ∑ x ∈ A, (g (ψ x) - c) ^ 2 ≤
        K₂ * (R : ℝ) ^ 2 * ρ ^ (2 * d) * freeEnergy Z lo hi R g :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _) hc
    have hsplit : ∑ x ∈ A, (g (y x) - c) ^ 2 ≤
        2 * ∑ x ∈ A, (g (ψ x) - g (y x)) ^ 2 + 2 * ∑ x ∈ A, (g (ψ x) - c) ^ 2 := by
      calc ∑ x ∈ A, (g (y x) - c) ^ 2
          ≤ ∑ x ∈ A, (2 * (g (ψ x) - g (y x)) ^ 2 + 2 * (g (ψ x) - c) ^ 2) :=
              Finset.sum_le_sum fun x _ => sq_sub_le_two_mul (g (ψ x)) (g (y x)) c
        _ = 2 * ∑ x ∈ A, (g (ψ x) - g (y x)) ^ 2 + 2 * ∑ x ∈ A, (g (ψ x) - c) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hFE0 : 0 ≤ freeEnergy Z lo hi R g := freeEnergy_nonneg Z lo hi R g
    have h1_le_Rsq : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (R : ℝ) * (R : ℝ) := mul_le_mul hR1_real hR1_real (by norm_num) (by linarith)
        _ = (R : ℝ) ^ 2 := by ring
    have h1' : ∑ x ∈ A, (g (ψ x) - g (y x)) ^ 2 ≤
        K₁ * (R : ℝ) ^ 2 * ρ ^ (2 * d) * freeEnergy Z lo hi R g := by
      refine le_trans h1 ?_
      have hmul : K₁ ≤ K₁ * (R : ℝ) ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le_Rsq hK₁_nonneg
      have hmul2 : K₁ * ρ ^ (2 * d) ≤ K₁ * (R : ℝ) ^ 2 * ρ ^ (2 * d) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
      exact mul_le_mul_of_nonneg_right hmul2 hFE0
    have hρpow : ρ ^ (2 * d) ≤ (8 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 20) := by
      have hmulpow : ρ ^ (2 * d) = (8 * D) ^ (2 * d) * ((R : ℝ) ^ ν) ^ (2 * d) :=
        mul_pow (8 * D) ((R : ℝ) ^ ν) (2 * d)
      have h4 : ((R : ℝ) ^ ν) ^ (2 * d) = (R : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [← Real.rpow_natCast ((R : ℝ) ^ ν) (2 * d), ← Real.rpow_mul (Nat.cast_nonneg R)]
        congr 1
        have h100d : (100 : ℝ) * (d : ℝ) ≠ 0 := by positivity
        rw [show ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) by push_cast; rfl]
        change (1 : ℝ) / (100 * (d : ℝ)) * (2 * (d : ℝ)) = (1 : ℝ) / 50
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff h100d (by norm_num)]
        ring
      have h5 : (R : ℝ) ^ ((1 : ℝ) / 50) ≤ (R : ℝ) ^ ((1 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hR1_real (by norm_num)
      rw [hmulpow, h4]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have hRexp : (R : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 20) = (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
      rw [Real.rpow_add hRpos, ← Real.rpow_natCast (R : ℝ) 2, Nat.cast_ofNat]
    have hcoeff : (2 * K₁ + 2 * K₂) * (R : ℝ) ^ 2 * ρ ^ (2 * d) ≤
        K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
      have hK_ge : (2 * K₁ + 2 * K₂) * (8 * D) ^ (2 * d) ≤ K := le_max_right _ _
      calc (2 * K₁ + 2 * K₂) * (R : ℝ) ^ 2 * ρ ^ (2 * d)
          ≤ (2 * K₁ + 2 * K₂) * (R : ℝ) ^ 2 * ((8 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 20)) :=
              mul_le_mul_of_nonneg_left hρpow (by positivity)
        _ = ((2 * K₁ + 2 * K₂) * (8 * D) ^ (2 * d)) * ((R : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 20)) := by
              ring
        _ = ((2 * K₁ + 2 * K₂) * (8 * D) ^ (2 * d)) * (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
              rw [hRexp]
        _ ≤ K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right hK_ge (by positivity)
    calc ∑ x ∈ A, (g (y x) - c) ^ 2
        ≤ 2 * ∑ x ∈ A, (g (ψ x) - g (y x)) ^ 2 + 2 * ∑ x ∈ A, (g (ψ x) - c) ^ 2 := hsplit
      _ ≤ 2 * (K₁ * (R : ℝ) ^ 2 * ρ ^ (2 * d) * freeEnergy Z lo hi R g) +
            2 * (K₂ * (R : ℝ) ^ 2 * ρ ^ (2 * d) * freeEnergy Z lo hi R g) := by
            linarith
      _ = ((2 * K₁ + 2 * K₂) * (R : ℝ) ^ 2 * ρ ^ (2 * d)) * freeEnergy Z lo hi R g := by ring
      _ ≤ (K * (R : ℝ) ^ (2 + (1 : ℝ) / 20)) * freeEnergy Z lo hi R g :=
            mul_le_mul_of_nonneg_right hcoeff hFE0
      _ = K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) * freeEnergy Z lo hi R g := rfl

end HeisenbergDyson.Holes
