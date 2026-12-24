-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OAI.MathematicalPhysics.Heisenberg.RoutedNetworks

@[expose] public section

/-!
# Routes around small clusters, and the exits of the clusters

The routing of `radial_routing` with one more conclusion. Every site `u` has a finite set `S u` around it,
the filled cluster that contains it, or the empty set. A walk that starts at `u` and leaves `S u` does so
at a site that is not removed and that is joined to the image of `u` by a short path. The proof is that of
`radial_routing` in OpenAI's file RoutedNetworks.lean (Apache 2.0), with the part on the exits added.
-/

noncomputable section
open scoped Classical
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeCut OAI.Heisenberg.LatticeHull
  OAI.Heisenberg.LatticeComponents OAI.Heisenberg.HullRouting

namespace HeisenbergDyson.Holes

variable {d : ℕ}

/-- `y` is the first site outside `S` of a walk that starts at `x`. -/
def ExitAt (S : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : Prop := y ∉ S ∧ (y = x ∨ ∃ z ∈ S, Step z y)

theorem hull_routes (hd : 2 ≤ d) (ν C : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hC : 0 ≤ C) :
    ∃ D ≥ 1, ∀ (Z : Set (Fin d → ℤ)) (_hZ : Z.Finite) (y : Fin d → ℤ),
      (∀ z ∈ Z, ∀ w ∈ Component Z z, dist z w ≤ C * (1 + dist z y) ^ ν) →
      ∃ (ψ : (Fin d → ℤ) → Fin d → ℤ) (S : (Fin d → ℤ) → Set (Fin d → ℤ)),
        (∀ u, ψ u ∉ Z) ∧ (∀ u, u ∈ S u ∨ S u = ∅) ∧
        (∀ u, ∀ z ∈ S u, dist u z ≤ D * (1 + dist u y) ^ ν) ∧
        (∀ u v, Step u v → ∃ p : (latticeGraph Zᶜ).Walk (ψ u) (ψ v),
          p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ D * (1 + dist u y) ^ ν) ∧
        ∀ u v, ExitAt (S u) u v → v ∉ Z ∧ ∃ p : (latticeGraph Zᶜ).Walk (ψ u) v,
          p.IsPath ∧ ∀ z ∈ p.support, dist u z ≤ D * (1 + dist u y) ^ ν := by
  obtain ⟨D, hD, hdisp⟩ := RoutingDecay.neighborhood_displacement (V := Fin d → ℤ) hν0 hν1
    (show 1 ≤ C + 6 by linarith)
  refine ⟨D, hD, ?_⟩
  intro Z hZ y hcomp
  obtain ⟨b, c, r, hb, hbound⟩ := radial_hull_bounds hd Z hZ y ν C hν0 hC hcomp
  obtain ⟨rep, hrep, hsurvive, hpaths⟩ := finite_hull_routing Z hZ b hb
  have hdisj := maxHulls_disjoint Z hZ b hb
  set F := maxHulls Z hZ b with hF
  set ψ := collapse F rep with hψ
  have hunit : ∀ u : Fin d → ℤ, 1 ≤ D * (1 + dist u y) ^ ν := fun u =>
    one_le_mul_of_one_le_of_one_le hD
      (Real.one_le_rpow (by linarith [dist_nonneg (x := u) (y := y)]) hν0)
  have hqc : ∀ H ∈ F, ∀ q ∈ H, dist q (c H) + 1 ≤ (C + 6) * (1 + dist (c H) y) ^ ν := by
    intro H hH q hq
    have h := (dist_le_iff_mem_ball (c H) q).mpr ((hbound H hH).1 hq)
    rw [dist_comm (c H) q] at h
    linarith [(hbound H hH).2]
  have hball : ∀ H ∈ F, ∀ z ∈ Ball ((r H : ℤ) + 1) (c H),
      dist z (c H) ≤ (C + 6) * (1 + dist (c H) y) ^ ν := by
    intro H hH z hz
    have h := (dist_le_iff_mem_ball (r := r H + 1) (c H) z).mpr
      (by simpa only [Nat.cast_add, Nat.cast_one] using hz)
    rw [dist_comm (c H) z] at h
    push_cast at h
    exact h.trans (hbound H hH).2
  refine ⟨ψ, fun u => {z | ∃ H ∈ F, u ∈ H ∧ z ∈ H}, hsurvive, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases h : ∃ H ∈ F, u ∈ H
    · obtain ⟨H, hH, hu⟩ := h
      exact Or.inl ⟨H, hH, hu, hu⟩
    · refine Or.inr (Set.eq_empty_of_forall_notMem ?_)
      rintro z ⟨H, hH, hu, -⟩
      exact h ⟨H, hH, hu⟩
  · rintro u z ⟨H, hH, hu, hz⟩
    have h1 := hqc H hH z hz
    exact hdisp y u u (c H) z (by simp) (hqc H hH u hu) (by linarith)
  · intro u v huv
    let U := RouteRegion Z F (fun H => Ball ((r H : ℤ) + 1) (c H)) u v
    obtain ⟨p, hp⟩ := hpaths c (fun H => r H) (fun H hH => (hbound H hH).1) u v huv
    have hG : latticeGraph U ≤ latticeGraph Zᶜ := by
      intro a b hab
      exact ⟨hab.1, hab.2.1.2, hab.2.2.2⟩
    refine ⟨p.mapLe hG, hp.mapLe hG, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hz
    have hstart : ψ u ∈ U := collapse_mem_region Z F rep c r hrep
      (fun H hH => (hbound H hH).1) hsurvive u v
    have hzU := walk_support_mem p hstart z hz
    rcases hzU.1 with rfl | rfl | ⟨H, hH, hincident, hzH⟩
    · exact (by simp : dist z z ≤ 1).trans (hunit _)
    · exact (step_dist_le_one huv).trans (hunit _)
    · rcases hincident with huH | hvH
      · exact hdisp y u u (c H) z (by simp) (hqc H hH u huH) (hball H hH z hzH)
      · exact hdisp y u v (c H) z (step_dist_le_one huv) (hqc H hH v hvH) (hball H hH z hzH)
  · rintro u v ⟨hvS, hv⟩
    by_cases h : ∃ H ∈ F, u ∈ H
    · obtain ⟨H, hH, hu⟩ := h
      have huv : v ≠ u := by
        rintro rfl
        exact hvS ⟨H, hH, hu, hu⟩
      obtain ⟨z, ⟨H', hH', hu', hz⟩, hstep⟩ := hv.resolve_left huv
      have hHH : H' = H := member_unique hdisj hH' hH hu' hu
      subst hHH
      have hvB : v ∈ Boundary H' := ⟨fun hv' => hvS ⟨H', hH', hu, hv'⟩, z, hz, hstep⟩
      obtain ⟨x, hx, he⟩ := (mem_allHulls ..).mp ((mem_maxHulls ..).mp hH').prop
      have hbC : b ∉ Thick 4 (Component Z x) := by
        rintro ⟨a, ha, hba⟩; exact hb ⟨a, ha.1, hba⟩
      have hvB' : v ∈ Boundary (Hull (Thick 4 (Component Z x)) b) := by
        simpa only [he] using hvB
      have hrB : rep H' ∈ Boundary (Hull (Thick 4 (Component Z x)) b) := by
        simpa only [he] using hrep H' hH'
      have hB : Hull (Thick 4 (Component Z x)) b ⊆ Ball (r H' : ℤ) (c H') := by
        simpa only [he] using (hbound H' hH').1
      have hvZ : v ∉ Z := boundary_unit_clear Z hbC hvB' (ball_self (by omega) v)
      have hreach := surviving_boundary_confined Z hx hbC (r H') hB (rep H') v hrB hvB'
      obtain ⟨p, hp⟩ := reach_has_simple_path _ _ _ hreach
      have hG : latticeGraph (Ball ((r H' : ℤ) + 1) (c H') ∩ Zᶜ) ≤ latticeGraph Zᶜ := by
        intro a b hab
        exact ⟨hab.1, hab.2.1.2, hab.2.2.2⟩
      have hψu : ψ u = rep H' := collapse_of_mem hdisj rep hH' hu
      refine ⟨hvZ, ?_⟩
      rw [hψu]
      refine ⟨p.mapLe hG, hp.mapLe hG, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_mapLe_eq_support] at hz
      have hrepB : rep H' ∈ Ball ((r H' : ℤ) + 1) (c H') ∩ Zᶜ :=
        ⟨boundary_subset_ball _ _ _ hB hrB, by
          have h1 := hsurvive u
          rwa [hψu] at h1⟩
      have hzU := walk_support_mem p hrepB z hz
      exact hdisp y u u (c H') z (by simp) (hqc H' hH' u hu) (hball H' hH' z hzU.1)
    · have hvu : v = u := by
        rcases hv with hv | ⟨z, ⟨H, hH, hu, -⟩, -⟩
        · exact hv
        · exact absurd ⟨H, hH, hu⟩ h
      have hψu : ψ u = u := collapse_free rep h
      subst hvu
      have hvZ : v ∉ Z := by
        have h1 := hsurvive v
        rwa [hψu] at h1
      refine ⟨hvZ, ?_⟩
      rw [hψu]
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact (by simp : dist z z ≤ 1).trans (hunit _)

end HeisenbergDyson.Holes
