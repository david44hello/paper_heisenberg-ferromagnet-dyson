-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.LocalNash

@[expose] public section

/-!
# Unit flows with sharp decay near the source and slightly weaker decay far away

On a slice that is regular around `x` at radius `R`, every free site `y` in the ball of radius `R`
carries a unit flow bounded by `(1 + h) ^ ((k + 1) ν - k)` everywhere and by `(1 + h) ^ (- k)` at
distance `h ≤ R`, where `d = k + 1`.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.RoutedFlow OAI.Heisenberg.Flow
  OAI.Heisenberg.HullRouting OAI.Heisenberg.LatticeComponents OAI.Heisenberg.LatticeHull
  OAI.Heisenberg.LatticeCut OAI.Heisenberg.LatticeRegular OAI.Heisenberg.RoutingDecay

namespace HeisenbergDyson.TwoScale

/-! ### Routing around holes whose size is bounded site by site -/

theorem free_hull_bounds {d : ℕ} (hd : 2 ≤ d) (Z : Set (Geometry.Site d)) (hZ : Z.Finite) (φ : Geometry.Site d → ℕ)
    (hcomp : ∀ z ∈ Z, ∀ w ∈ Component Z z, w ∈ Ball (φ z : ℤ) z) :
    ∃ (b : Geometry.Site d) (c : Set (Geometry.Site d) → Geometry.Site d), b ∉ Thick 4 Z ∧
      ∀ H ∈ maxHulls Z hZ b, c H ∈ Z ∧ H ⊆ Ball ((φ (c H) + 4 : ℕ) : ℤ) (c H) := by
  let ρ (z : Geometry.Site d) : ℕ := φ z + 4
  have hthick (z : Geometry.Site d) (hz : z ∈ Z) : Thick 4 (Component Z z) ⊆ Ball (ρ z : ℤ) z := by
    rintro w ⟨a, ha, hwa⟩
    simpa only [ρ, Nat.cast_add, Nat.cast_ofNat] using ball_triangle (hcomp z hz a ha) hwa
  let U : Set (Geometry.Site d) := ⋃ z ∈ Z, Ball (ρ z : ℤ) z
  have hU : U.Finite := hZ.biUnion (fun z _ => ball_finite (ρ z) z)
  obtain ⟨N, hN⟩ := finite_contained_box U hU
  let b : Geometry.Site d := fun _ => (N : ℤ) + 1
  have hbN : b ∉ Box (N : ℤ) := by
    intro h
    have h0 := h ⟨0, by omega⟩
    simp only [b, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (N : ℤ) + 1)] at h0
    omega
  have hb (z : Geometry.Site d) (hz : z ∈ Z) : b ∉ Ball (ρ z : ℤ) z := by
    intro h
    apply hbN (hN ?_)
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, h⟩⟩
  have hbZ : b ∉ Thick 4 Z := by
    rintro ⟨z, hz, hbz⟩
    apply hb z hz
    exact ball_mono (by dsimp [ρ]; omega) z hbz
  have hroot : ∀ H ∈ maxHulls Z hZ b, ∃ z ∈ Z, Hull (Thick 4 (Component Z z)) b = H := by
    intro H hH
    exact (mem_allHulls ..).mp ((mem_maxHulls ..).mp hH).prop
  let c (H : Set (Geometry.Site d)) : Geometry.Site d := if h : H ∈ maxHulls Z hZ b then (hroot H h).choose else 0
  have hc : ∀ H ∈ maxHulls Z hZ b, c H ∈ Z ∧ Hull (Thick 4 (Component Z (c H))) b = H := by
    intro H hH
    simpa only [c, dite_eq_left hH] using (hroot H hH).choose_spec
  refine ⟨b, c, hbZ, fun H hH => ⟨(hc H hH).1, ?_⟩⟩
  have h := hull_subset_ball hd _ _ (ρ (c H) : ℤ) (by positivity) (hthick _ (hc H hH).1)
    (hb _ (hc H hH).1)
  rwa [(hc H hH).2] at h

theorem free_routing {d : ℕ} (hd : 2 ≤ d) (Z : Set (Geometry.Site d)) (hZ : Z.Finite) (φ : Geometry.Site d → ℕ)
    (hcomp : ∀ z ∈ Z, ∀ w ∈ Component Z z, w ∈ Ball (φ z : ℤ) z) :
    ∃ ψ : Geometry.Site d → Geometry.Site d, (∀ u, ψ u ∉ Z) ∧ (∀ w, (ψ ⁻¹' {w}).Finite) ∧
      ∀ u v, Step u v → ∃ p : (latticeGraph Zᶜ).Walk (ψ u) (ψ v), p.IsPath ∧
        ∀ z ∈ p.support, dist u z ≤ 1 ∨
          ∃ c ∈ Z, dist u c ≤ (φ c : ℝ) + 5 ∧ dist z c ≤ (φ c : ℝ) + 5 := by
  obtain ⟨b, c, hb, hbound⟩ := free_hull_bounds hd Z hZ φ hcomp
  obtain ⟨rep, hrep, hsurvive, hpaths⟩ := finite_hull_routing Z hZ b hb
  let F := maxHulls Z hZ b
  let r : Set (Geometry.Site d) → ℕ := fun H => φ (c H) + 4
  let ψ := collapse F rep
  refine ⟨ψ, hsurvive, ?_, ?_⟩
  · apply collapse_finite_fibers
    intro H hH
    exact (ball_finite (r H) (c H)).subset (hbound H hH).2
  · intro u v huv
    let U := RouteRegion Z F (fun H => Ball ((r H : ℤ) + 1) (c H)) u v
    obtain ⟨p, hp⟩ := hpaths c (fun H => r H) (fun H hH => (hbound H hH).2) u v huv
    have hG : latticeGraph U ≤ latticeGraph Zᶜ := by
      intro a b hab
      exact ⟨hab.1, hab.2.1.2, hab.2.2.2⟩
    refine ⟨p.mapLe hG, hp.mapLe hG, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hz
    have hstart : ψ u ∈ U := collapse_mem_region Z F rep c r hrep
      (fun H hH => (hbound H hH).2) hsurvive u v
    have hzU := walk_support_mem p hstart z hz
    rcases hzU.1 with rfl | rfl | ⟨H, hH, hincident, hzH⟩
    · left; simp
    · left; exact step_dist_le_one huv
    · right
      have hzc : dist z (c H) ≤ (φ (c H) : ℝ) + 5 := by
        have h := (dist_le_iff_mem_ball (r := r H + 1) (c H) z).mpr
          (by simpa only [Nat.cast_add, Nat.cast_one] using hzH)
        rw [dist_comm (c H) z] at h
        dsimp only [r] at h
        push_cast at h
        linarith
      have hqc (q : Geometry.Site d) (hq : q ∈ H) : dist q (c H) ≤ (φ (c H) : ℝ) + 4 := by
        have h := (dist_le_iff_mem_ball (c H) q).mpr ((hbound H hH).2 hq)
        rw [dist_comm (c H) q] at h
        push_cast at h
        exact h
      refine ⟨c H, (hbound H hH).1, ?_, hzc⟩
      rcases hincident with huH | hvH
      · linarith [hqc u huH]
      · linarith [hqc v hvH, dist_triangle u v (c H), step_dist_le_one huv]

/-! ### Regular slices -/

lemma near_component {d : ℕ} (hd : 1 ≤ d) (Z : Set (Geometry.Site d)) (hZ : Z.Finite) (x : Geometry.Site d)
    (R M : ℕ) (hM : 8 * (2 * d) ≤ M) (ν : ℝ) (hreg : Regular Z x R M ν) {z : Geometry.Site d} (hz : z ∈ Z)
    (hnear : z ∈ Ball (10 * R : ℕ) x) {w : Geometry.Site d} (hw : w ∈ Component Z z) :
    w ∈ Ball ((16 * d : ℕ) : ℤ) z := by
  have hz11 : z ∈ Ball (11 * R : ℕ) x := ball_mono (by omega) x hnear
  have hcount : (hZ.toFinset.filter (fun w => w ∈ Ball (8 * ((2 * d - 1 : ℕ) : ℤ)) z)).card <
      2 * d := by
    apply lt_of_le_of_lt (Finset.card_le_card ?_) (hreg.1 z hz11)
    intro a ha
    obtain ⟨haZ, haB⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨(mem_ballFinset ..).mpr ?_, hZ.mem_toFinset.mp haZ⟩
    apply ball_mono _ z haB
    have hh : 8 * (2 * d - 1) ≤ M := (Nat.mul_le_mul_left 8 (Nat.sub_le ..)).trans hM
    exact_mod_cast hh
  have hc := small_component_of_local_count Z hZ hz (2 * d) (by omega) hcount
  have hb := component_radius Z hZ hz hw
  apply ball_mono _ z hb
  have : 8 * ((component_finite Z hZ z).toFinset.card - 1) ≤ 16 * d := by omega
  exact_mod_cast this

variable {k : ℕ}

lemma push_bound {Z : Set (ZSite k)} (y : ZSite k) (ψ : ZSite k → ZSite k)
    (P : (e : ZSite k × Fin (k + 1)) → (latticeGraph Zᶜ).Walk (ψ e.1) (ψ (next e.1 e.2)))
    (hsimple : ∀ e, (P e).IsPath) (hfin : ∀ t, {e | t ∈ (P e).darts}.Finite)
    (t : (latticeGraph Zᶜ).Dart) (ρ : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ e, t ∈ (P e).darts → dist e.1 t.fst ≤ ρ ∧ 1 + dist t.fst y ≤ K * (1 + dist e.1 y)) :
    |(routingOfPaths (lattice_neighbor_finite Zᶜ) (latticeNetwork k) ψ P hfin).push
        (fun e => latticeFlow (e.1 - y) e.2) t| ≤
      ((k + 1 : ℝ) * (2 * ρ + 1) ^ (k + 1)) * ((k.factorial : ℝ) * K ^ k / (1 + dist t.fst y) ^ k) := by
  set R := routingOfPaths (lattice_neighbor_finite Zᶜ) (latticeNetwork k) ψ P hfin with hR
  have hcur : ∀ e t, |R.current e t| ≤ 1 :=
    routingOfPaths_abs_le_one _ _ _ _ _ (fun e => (hsimple e).isTrail)
  have hmem (e) (he : R.current e t ≠ 0) : t ∈ (P e).darts := (pathCurrent_ne_zero_iff (P e) t).mp he
  have hr : (0 : ℝ) < 1 + dist t.fst y := by positivity
  set F := (k.factorial : ℝ) * K ^ k / (1 + dist t.fst y) ^ k with hF
  have hF0 : 0 ≤ F := by positivity
  have hFe (e : ZSite k × Fin (k + 1)) (he : R.current e t ≠ 0) :
      |latticeFlow (e.1 - y) e.2| ≤ F := by
    have hq : 0 < 1 + dist e.1 y := by positivity
    have hi := inverse_power_bound hK hq hr (h e (hmem e he)).2 k
    have hi' := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) k.factorial)
    exact (lattice_flow_dist_bound e.1 y e.2).trans
      (by simpa only [hF, div_eq_mul_inv, mul_assoc, one_mul] using hi')
  have hcard : ((R.locallyFinite t).toFinset.card : ℝ) ≤ (k + 1 : ℝ) * (2 * ρ + 1) ^ (k + 1) := by
    have hsub : (R.locallyFinite t).toFinset ⊆
        (ballFinset (k + 1) ρ t.fst) ×ˢ (Finset.univ : Finset (Fin (k + 1))) := by
      intro e he
      have he' : R.current e t ≠ 0 := (R.locallyFinite t).mem_toFinset.mp he
      refine Finset.mem_product.mpr ⟨(mem_ballFinset ..).mpr ((dist_le_iff_mem_ball ..).mp ?_),
        Finset.mem_univ _⟩
      rw [dist_comm]
      exact (h e (hmem e he')).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, ballFinset_card, Finset.card_univ, Fintype.card_fin, mul_comm] at hc
    exact_mod_cast hc
  exact (R.abs_push_le _ t F hF0 hFe (fun e => hcur e t)).trans
    (mul_le_mul_of_nonneg_right hcard hF0)

/-- The two-scale unit flow, (3.7) of the paper on one sublattice. -/
theorem two_scale_flow (hk : 1 ≤ k) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hq : 0 ≤ (k : ℝ) - (k + 1 : ℝ) * ν) :
    ∃ M : ℕ, ∃ B ≥ 0, ∃ R₀ : ℕ, ∀ (Z : Set (ZSite k)) (_ : Z.Finite) (x y : ZSite k) (R : ℕ),
      R₀ ≤ R → Regular Z x R M ν → y ∈ Ball (R : ℤ) x → y ∉ Z →
      ∃ J : (latticeGraph Zᶜ).Dart → ℝ, (Nash.net Z).UnitFlow J y ∧
        (∀ t, |J t| ≤ B * (1 + dist t.fst y) ^ ((k + 1 : ℝ) * ν - k)) ∧
        ∀ t, dist t.fst y ≤ R → |J t| ≤ B * Nash.ker k (Nash.nd t.fst y) := by
  set C₁ : ℝ := 16 * ((k + 1 : ℕ) : ℝ) + 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ : ℝ := C₁ + 7 with hC₂
  obtain ⟨D, hD, hdisp⟩ := neighborhood_displacement (V := ZSite k) hν0 hν1
    (show 1 ≤ C₂ by linarith)
  obtain ⟨K, hK, hinv⟩ := inverse_displacement (V := ZSite k) hν0 hν1 (show 0 ≤ D by linarith)
  obtain ⟨T, hT1, hT⟩ := eventually_half (C := C₂) hν1
  set A := D * K ^ ν with hA
  have hA0 : 0 ≤ A := by positivity
  let K₀ : ℕ := max ⌈D⌉₊ (16 * (k + 1))
  let M : ℕ := K₀ + 2 * (k + 1)
  let D₀ : ℕ := 2 * (16 * (k + 1) + 5)
  set B₁ : ℝ := ((k + 1 : ℝ) * (2 * A + 3) ^ (k + 1)) * ((k.factorial : ℝ) * K ^ k) with hB₁
  set B₂ : ℝ := ((k + 1 : ℝ) * (2 * D₀ + 1) ^ (k + 1)) * ((k.factorial : ℝ) * K ^ k) with hB₂
  set B₃ : ℝ := (1 + (M : ℝ)) ^ ((k : ℝ) - (k + 1 : ℝ) * ν) with hB₃
  set B₄ : ℝ := (1 + (M : ℝ)) ^ (k : ℝ) with hB₄
  have h1 : 0 ≤ B₁ := by positivity
  have h2 : 0 ≤ B₂ := by positivity
  have h3 : 0 ≤ B₃ := by positivity
  have h4 : 0 ≤ B₄ := by positivity
  refine ⟨M, B₁ + B₂ + B₃ + B₄, by positivity, ⌈T⌉₊ + 1, ?_⟩
  intro Z hZ x y R hR hreg hyx hyZ
  have hM : 8 * (2 * (k + 1)) ≤ M := by
    have : 16 * (k + 1) ≤ K₀ := le_max_right _ _
    omega
  have hR1 : (1 : ℝ) ≤ R := by
    have : 1 ≤ R := by omega
    exact_mod_cast this
  have hRT : T ≤ R := by
    have h := Nat.le_ceil T
    have h' : ((⌈T⌉₊ + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    push_cast at h'
    linarith
  have hxy : dist x y ≤ (R : ℝ) := (dist_le_iff_mem_ball x y).mpr hyx
  -- the radius of the component at a site
  let φ : ZSite k → ℕ := fun z =>
    if z ∈ Ball (10 * R : ℕ) x then 16 * (k + 1) else ⌈C₁ * (1 + dist z y) ^ ν⌉₊
  have hpow (z : ZSite k) : 1 ≤ (1 + dist z y) ^ ν :=
    Real.one_le_rpow (by linarith [dist_nonneg (x := z) (y := y)]) hν0
  have hφ (z : ZSite k) : (φ z : ℝ) + 6 ≤ C₂ * (1 + dist z y) ^ ν := by
    have hp := hpow z
    dsimp only [φ]
    split_ifs
    · have : ((16 * (k + 1) : ℕ) : ℝ) = C₁ - 2 := by rw [hC₁]; push_cast; ring
      rw [this]
      nlinarith
    · have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * (1 + dist z y) ^ ν by positivity)
      nlinarith
  have hcomp : ∀ z ∈ Z, ∀ w ∈ Component Z z, w ∈ Ball (φ z : ℤ) z := by
    intro z hz w hw
    dsimp only [φ]
    split_ifs with hnear
    · exact near_component (by omega) Z hZ x R M hM ν hreg hz hnear hw
    · apply (dist_le_iff_mem_ball z w).mp
      exact (regular_component_envelope (by omega) Z hZ x y R M hM ν hν0 hν1 hyx hreg z hz w hw).trans
        (Nat.le_ceil _)
  obtain ⟨ψ, hψ, hfib, hP⟩ := free_routing (by omega : 2 ≤ k + 1) Z hZ φ hcomp
  choose P hsimple hroute using
    fun e : ZSite k × Fin (k + 1) => hP e.1 (next e.1 e.2) (next_step e.1 e.2)
  have hglobal (e : ZSite k × Fin (k + 1)) (z : ZSite k) (hz : z ∈ (P e).support) :
      dist e.1 z ≤ D * (1 + dist e.1 y) ^ ν := by
    rcases hroute e z hz with h | ⟨c, _, huc, hzc⟩
    · exact h.trans (one_le_mul_of_one_le_of_one_le hD (hpow e.1))
    · exact hdisp y e.1 e.1 c z (by simp) (by linarith [hφ c]) (by linarith [hφ c])
  have hinverse (e : ZSite k × Fin (k + 1)) (t : (latticeGraph Zᶜ).Dart) (ht : t ∈ (P e).darts) :
      1 + dist t.fst y ≤ K * (1 + dist e.1 y) ∧ dist e.1 t.fst ≤ A * (1 + dist t.fst y) ^ ν :=
    hinv y e.1 t.fst (hglobal e t.fst ((P e).dart_fst_mem_support_of_mem_darts ht))
  have hfin (t : (latticeGraph Zᶜ).Dart) : {e | t ∈ (P e).darts}.Finite := by
    apply ((ballFinset (k + 1) ⌈A * (1 + dist t.fst y) ^ ν⌉₊ t.fst) ×ˢ
      (Finset.univ : Finset (Fin (k + 1)))).finite_toSet.subset
    intro e he
    refine Finset.mem_product.mpr ⟨(mem_ballFinset ..).mpr ((dist_le_iff_mem_ball ..).mp ?_),
      Finset.mem_univ _⟩
    rw [dist_comm]
    exact (hinverse e t he).2.trans (Nat.le_ceil _)
  let Q := routingOfPaths (lattice_neighbor_finite Zᶜ) (latticeNetwork k) ψ P hfin
  let J₀ := Q.push (fun e => latticeFlow (e.1 - y) e.2)
  have hunit : (Nash.net Z).UnitFlow J₀ (ψ y) := Q.push_unit hfib _ _ (translated_unit y)
  have hJ1 (t) : |J₀ t| ≤ B₁ * (1 + dist t.fst y) ^ ((k + 1 : ℝ) * ν - k) := by
    have hr : 1 ≤ 1 + dist t.fst y := by linarith [dist_nonneg (x := t.fst) (y := y)]
    refine (push_bound y ψ P hsimple hfin t ⌈A * (1 + dist t.fst y) ^ ν⌉₊ K (by linarith)
      (fun e he => ⟨(hinverse e t he).2.trans (Nat.le_ceil _), (hinverse e t he).1⟩)).trans ?_
    have hc := congestion_bound (k + 1) hA0 hν0 hr
    push_cast at hc
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
    rw [hB₁, Real.rpow_sub (by positivity), Real.rpow_natCast]
    ring
  have hJ2 (t) (ht : dist t.fst y ≤ R) : |J₀ t| ≤ B₂ * Nash.ker k (Nash.nd t.fst y) := by
    refine (push_bound y ψ P hsimple hfin t D₀ K (by linarith)
      (fun e he => ⟨?_, (hinverse e t he).1⟩)).trans ?_
    · have hDpos : (1 : ℝ) ≤ (D₀ : ℝ) := by
        have : 1 ≤ D₀ := by dsimp only [D₀]; omega
        exact_mod_cast this
      rcases hroute e t.fst ((P e).dart_fst_mem_support_of_mem_darts he) with h | ⟨c, _, huc, hzc⟩
      · exact h.trans hDpos
      · by_cases hc : c ∈ Ball (10 * R : ℕ) x
        · have hφc : (φ c : ℝ) = 16 * (k + 1) := by
            dsimp only [φ]; rw [if_pos hc]; push_cast; ring
          rw [hφc] at huc hzc
          have := dist_triangle e.1 c t.fst
          rw [dist_comm c t.fst] at this
          dsimp only [D₀]
          push_cast
          linarith
        · exfalso
          have hfar : ((10 * R : ℕ) : ℝ) < dist x c := lt_of_not_ge
            (mt (dist_le_iff_mem_ball x c).mp hc)
          push_cast at hfar
          have e1 := dist_triangle x y c
          have e2 := dist_triangle c t.fst y
          rw [dist_comm c t.fst] at e2
          rw [dist_comm y c] at e1
          have e3 := hT (1 + dist c y) (by linarith)
          linarith [hφ c]
    · rw [hB₂, Nash.ker, ← Nash.dist_eq_nd, div_eq_mul_inv]
      apply le_of_eq
      ring
  -- from the image of the source to the source
  have hψy : ψ y ∈ Ball (K₀ : ℤ) y := by
    apply (dist_le_iff_mem_ball ..).mp
    have h := hglobal (y, 0) (ψ y) (P (y, 0)).start_mem_support
    simp only [dist_self, add_zero, Real.one_rpow, mul_one] at h
    exact h.trans ((Nat.le_ceil D).trans (by exact_mod_cast le_max_left _ _))
  have hy11 : y ∈ Ball (11 * R : ℕ) x := ball_mono (by omega) x hyx
  have hK₀1 : 1 ≤ K₀ := by
    have : 16 * (k + 1) ≤ K₀ := le_max_right _ _
    omega
  obtain ⟨p, hp, _⟩ := local_connectivity (by omega : 2 ≤ k + 1) K₀ hK₀1 y (ψ y) Z hψy hyZ (hψ y)
    (hreg.1 y hy11)
  let hom : latticeGraph (Ball (M : ℤ) y \ Z) →g latticeGraph Zᶜ :=
    { toFun := id
      map_rel' := fun h => ⟨h.1, h.2.1.2, h.2.2.2⟩ }
  let p' := p.map hom
  have hp' : p'.IsTrail := (hp.map (by exact Function.injective_id)).isTrail
  have hnear : ∀ z ∈ p'.support, dist z y ≤ (M : ℝ) := by
    intro z hz
    have hzp : z ∈ p.support := by
      change z ∈ (p.map hom).support at hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨z', hz', heq⟩ := hz
      change z' = z at heq
      exact heq ▸ hz'
    have hyU : y ∈ Ball ((K₀ : ℤ) + 2 * (k + 1 : ℕ)) y \ Z :=
      ⟨by intro j; simp; positivity, hyZ⟩
    have hzU := walk_support_mem p hyU z hzp
    have hzB : z ∈ Ball (M : ℤ) y := by
      simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hzU.1
    simpa only [dist_comm] using (dist_le_iff_mem_ball y z).mpr hzB
  refine ⟨fun t => J₀ t + pathCurrent p' t, ?_, ?_, ?_⟩
  · intro g
    change (Nash.net Z).pairing (J₀ + (pathCurrent p' : (latticeGraph Zᶜ).Dart → ℝ)) g = g y
    rw [Network.pairing_add, hunit g, pathCurrent_pairing]
    change g (ψ y) + (g y - g (ψ y)) = g y
    ring
  · intro t
    have hb := path_current_decay p' hp' (by positivity : 0 ≤ (M : ℝ)) hq hnear t
    rw [show -((k : ℝ) - (k + 1 : ℝ) * ν) = (k + 1 : ℝ) * ν - k by ring] at hb
    have hx : 0 ≤ (1 + dist t.fst y) ^ ((k + 1 : ℝ) * ν - k) := by positivity
    calc _ ≤ |J₀ t| + |pathCurrent p' t| := abs_add_le _ _
      _ ≤ B₁ * (1 + dist t.fst y) ^ ((k + 1 : ℝ) * ν - k) +
          B₃ * (1 + dist t.fst y) ^ ((k + 1 : ℝ) * ν - k) := add_le_add (hJ1 t) hb
      _ = (B₁ + B₃) * (1 + dist t.fst y) ^ ((k + 1 : ℝ) * ν - k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx
  · intro t ht
    have hb : |pathCurrent p' t| ≤ B₄ * (1 + dist t.fst y) ^ (-(k : ℝ)) :=
      path_current_decay p' hp' (by positivity : 0 ≤ (M : ℝ)) (Nat.cast_nonneg k) hnear t
    have hker : (1 + dist t.fst y) ^ (-(k : ℝ)) = Nash.ker k (Nash.nd t.fst y) := by
      rw [Nash.ker, ← Nash.dist_eq_nd, Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hker] at hb
    have hx := Nash.ker_nonneg k (Nash.nd t.fst y)
    calc _ ≤ |J₀ t| + |pathCurrent p' t| := abs_add_le _ _
      _ ≤ B₂ * Nash.ker k (Nash.nd t.fst y) + B₄ * Nash.ker k (Nash.nd t.fst y) :=
          add_le_add (hJ2 t ht) hb
      _ = (B₂ + B₄) * Nash.ker k (Nash.nd t.fst y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx

end HeisenbergDyson.TwoScale
