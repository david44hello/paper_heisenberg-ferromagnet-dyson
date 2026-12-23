-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.TorusContact
import HeisenbergDyson.HullRoutes

/-!
# The exit of the holes over bad sites

A hole over a small set of bad sites is linked to a hole near a fine site at the boundary of this set, or
all holes that are linked to it lie over the set.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure
open HeisenbergDyson.Holes (ExitAt)

namespace HeisenbergDyson.Field

open private finRotate_pow from HeisenbergDyson.FieldIdentity

private lemma tick_zero_val {N l : ℕ} (hl : l < N + 1) :
    (HeisenbergDyson.tick (0 : Fin (N + 1)) l).val = l := by
  rw [HeisenbergDyson.tick, finRotate_pow, OAI.Heisenberg.Schedule.run_val]
  simp [Nat.mod_eq_of_lt hl]

end HeisenbergDyson.Field

namespace HeisenbergDyson.Torus.TorusRound

private lemma coupling_constants {k : ℕ} (C : FiniteRangeCoupling (k + 1)) :
    ∃ (R : ℕ) (wmin : ℝ), 1 ≤ R ∧ 0 < wmin ∧ wmin ≤ 1 ∧
      ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ) ∧ wmin ≤ C.J u / C.wSite := by
  have hne : C.support.Nonempty := by
    rcases C.support.eq_empty_or_nonempty with h | h
    · exfalso
      have hbot : (⊤ : AddSubgroup (Fin (k + 1) → ℤ)) = ⊥ := by
        rw [← C.hJ_gen, h, Finset.coe_empty, AddSubgroup.closure_empty]
      have hmem : (fun _ : Fin (k + 1) => (1 : ℤ)) ∈ (⊥ : AddSubgroup (Fin (k + 1) → ℤ)) := by
        rw [← hbot]
        exact AddSubgroup.mem_top _
      rw [AddSubgroup.mem_bot] at hmem
      have h10 : (1 : ℤ) = 0 := congrFun hmem ⟨0, Nat.succ_pos k⟩
      omega
    · exact h
  let R : ℕ := C.range + 1
  let jmin : ℝ := (C.support.image C.J).min' (hne.image C.J)
  have hjmin_mem : jmin ∈ C.support.image C.J := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hjmin_mem with ⟨u₀, hu₀, hu₀_eq⟩
  have hjmin_pos : 0 < jmin := by
    rw [← hu₀_eq]
    exact (C.hJ_support u₀).mp hu₀
  have hjmin_le_wSite : jmin ≤ C.wSite := by
    rw [← hu₀_eq]
    exact Finset.single_le_sum (fun v _ => C.hJ_nonneg v) hu₀
  have hwpos : 0 < C.wSite := lt_of_lt_of_le hjmin_pos hjmin_le_wSite
  refine ⟨R, jmin / C.wSite, by omega, div_pos hjmin_pos hwpos,
    (div_le_one hwpos).mpr hjmin_le_wSite, fun u hu => ⟨?_, ?_⟩⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ))]
    intro j
    have h1 : (u j).natAbs ≤ Finset.univ.sup (fun i : Fin (k + 1) => (u i).natAbs) :=
      Finset.le_sup (f := fun i : Fin (k + 1) => (u i).natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun i : Fin (k + 1) => (u i).natAbs) ≤ C.range :=
      Finset.le_sup
        (f := fun v : Fin (k + 1) → ℤ => Finset.univ.sup fun i : Fin (k + 1) => (v i).natAbs) hu
    have hna : (u j).natAbs ≤ R := by omega
    have hbound : -(R : ℤ) ≤ u j ∧ u j ≤ (R : ℤ) := by
      rcases Int.natAbs_eq (u j) with h | h <;> omega
    have hlo : -(R : ℝ) ≤ (u j : ℝ) := by
      have : ((-(R : ℤ) : ℤ) : ℝ) ≤ (u j : ℝ) := Int.cast_le.mpr hbound.1
      simpa using this
    have hhi : (u j : ℝ) ≤ (R : ℝ) := by
      have : (u j : ℝ) ≤ ((R : ℤ) : ℝ) := Int.cast_le.mpr hbound.2
      simpa using this
    rw [Int.norm_eq_abs, abs_le]
    exact ⟨hlo, hhi⟩
  · have hle : jmin ≤ C.J u := Finset.min'_le _ _ (Finset.mem_image_of_mem C.J hu)
    exact div_le_div_of_nonneg_right hle hwpos.le

private lemma exists_exit_between {d : ℕ} {S : Set (Fin d → ℤ)} {z₀ z z' : Fin d → ℤ} {R : ℕ}
    (hz₀ : z₀ ∈ S) (hz : z ∈ S) (hz' : z' ∉ S) (hdist : ‖z' - z‖ ≤ (R : ℝ)) :
    ∃ y, ExitAt S z₀ y ∧ ‖y - z‖ ≤ (R : ℝ) := by
  let _ := hz₀
  have hz_ball : z ∈ OAI.Heisenberg.Geometry.Ball (R : ℤ) z :=
    OAI.Heisenberg.Geometry.ball_self (by omega : (0 : ℤ) ≤ (R : ℤ)) z
  have hz'_ball : z' ∈ OAI.Heisenberg.Geometry.Ball (R : ℤ) z :=
    (OAI.Heisenberg.Geometry.dist_le_iff_mem_ball (r := R) z z').mp (by
      rw [dist_comm, dist_eq_norm]
      exact hdist)
  have hreach : OAI.Heisenberg.Geometry.Reach (OAI.Heisenberg.Geometry.Ball (R : ℤ) z) z z' :=
    OAI.Heisenberg.Geometry.ball_connected (R : ℤ) z z hz_ball z' hz'_ball
  have hex : ∀ b, OAI.Heisenberg.Geometry.Reach (OAI.Heisenberg.Geometry.Ball (R : ℤ) z) z b →
      b ∉ S → ∃ y ∈ OAI.Heisenberg.Geometry.Ball (R : ℤ) z, ExitAt S z₀ y := by
    intro b hrb
    induction hrb with
    | refl =>
      intro hnot
      exact absurd hz hnot
    | @tail a c _ hstep ih =>
      intro hcnot
      by_cases ha : a ∈ S
      · exact ⟨c, hstep.2.2, hcnot, Or.inr ⟨a, ha, hstep.1⟩⟩
      · exact ih ha
  obtain ⟨y, hy_ball, hy_exit⟩ := hex z' hreach hz'
  refine ⟨y, hy_exit, ?_⟩
  have hdy : dist z y ≤ (R : ℝ) :=
    (OAI.Heisenberg.Geometry.dist_le_iff_mem_ball (r := R) z y).mpr hy_ball
  rwa [dist_comm, dist_eq_norm] at hdy

private lemma last_add_one {k L m₀ : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
    {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} (hr : 1 ≤ r) :
    P.last r + 1 = r * P.Q := by
  unfold last Q
  have hq : 0 < P.q := P.q_pos
  have hmul : 0 < r * (P.q + P.c + P.n) := Nat.mul_pos hr (by omega)
  omega

private lemma bonds_le_last_add_one {k L m₀ : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} (hr : 1 ≤ r) :
    P.bonds r ≤ P.last r + 1 := by
  rw [last_add_one P hr]
  unfold bonds Q
  cases r with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.succ_mul]
    omega

private lemma dist_move_self_le {d L : ℕ} [NeZero L] (y : TorusSite d L) (v : Fin d → ℤ) :
    dist (pos (move y v)) (pos y) ≤ ‖v‖ := by
  simpa [move_zero] using dist_move_le y v 0

private lemma bond_sites_step {k L m₀ R : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀)
    (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ)) {j : ℕ} (hj : j < P.q)
    {s₁ s₂ : TorusSite (k + 1) L}
    (h₁ : (P.a j).1 = s₁ ∨ (P.b j).1 = s₁) (h₂ : (P.a j).1 = s₂ ∨ (P.b j).1 = s₂) :
    ∃ v : Fin (k + 1) → ℤ, ‖v‖ ≤ (R : ℝ) ∧ s₂ = move s₁ v := by
  rcases P.weight j hj with ⟨u, hu, hbu, _⟩
  have huR : ‖u‖ ≤ (R : ℝ) := hR u hu
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact ⟨0, by simp, (move_zero _).symm⟩
  · exact ⟨u, huR, hbu⟩
  · exact ⟨-u, by rwa [norm_neg], by rw [hbu]; simp [move_add, move_zero]⟩
  · exact ⟨0, by simp, (move_zero _).symm⟩

private lemma track_step_fwd {k L m₀ r R : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (i : P.Hole r base) {l : ℕ} (hl : l < P.bonds r) :
    ∃ v : Fin (k + 1) → ℤ, ‖v‖ ≤ (R : ℝ) ∧
      (P.track r hp base i.1 (l + 1)).1 = move (P.track r hp base i.1 l).1 v := by
  by_cases hEq : P.track r hp base i.1 (l + 1) = P.track r hp base i.1 l
  · exact ⟨0, by simp, by rw [hEq, move_zero]⟩
  · obtain ⟨_, _, hmv⟩ := P.track_move hp base hr hs i hl
    obtain ⟨t, _, hmark, hat1, hat2⟩ := hmv hEq
    exact bond_sites_step P hR hmark.1 hat1 hat2

private lemma track_step_bwd {k L m₀ r R : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (i : P.Hole r base) {l : ℕ} (hl : l < P.bonds r) :
    ∃ v : Fin (k + 1) → ℤ, ‖v‖ ≤ (R : ℝ) ∧
      (P.track r hp base i.1 l).1 = move (P.track r hp base i.1 (l + 1)).1 v := by
  obtain ⟨v, hv, hmv⟩ := track_step_fwd P hp base hr hs hR i hl
  exact ⟨-v, by rwa [norm_neg], by rw [hmv]; simp [move_add, move_zero]⟩

private lemma meet_symm {k L m₀ r : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
    {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    {i j : TSlots (k + 1) L B} {l : ℕ} (h : P.Meet r hp base i j l) :
    P.Meet r hp base j i l := by
  rcases h with ⟨hl, hlq, hcon, hi, hj⟩
  exact ⟨hl, hlq, hcon.symm, hj, hi⟩

private lemma meet_step {k L m₀ r R : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
    {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    {i j : TSlots (k + 1) L B} {l : ℕ} (h : P.Meet r hp base i j l) :
    ∃ v : Fin (k + 1) → ℤ, ‖v‖ ≤ (R : ℝ) ∧
      (P.track r hp base j l).1 = move (P.track r hp base i l).1 v := by
  rcases h with ⟨hl, hlq, hcon, _, _⟩
  have hlt : l < P.last r + 1 := lt_of_lt_of_le hl (bonds_le_last_add_one P hr)
  have htick : (HeisenbergDyson.tick (0 : Fin (P.last r + 1)) l).val = l :=
    HeisenbergDyson.Field.tick_zero_val hlt
  have ha : (P.env r hp base).a l = P.a (l % P.Q) := by
    change P.a ((HeisenbergDyson.tick (0 : Fin (P.last r + 1)) l).val % P.Q) = P.a (l % P.Q)
    rw [htick]
  have hb : (P.env r hp base).b l = P.b (l % P.Q) := by
    change P.b ((HeisenbergDyson.tick (0 : Fin (P.last r + 1)) l).val % P.Q) = P.b (l % P.Q)
    rw [htick]
  rw [ha, hb] at hcon
  rcases hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact bond_sites_step P hR hlq (Or.inl (congrArg Prod.fst h1)) (Or.inr (congrArg Prod.fst h2))
  · exact bond_sites_step P hR hlq (Or.inr (congrArg Prod.fst h2)) (Or.inl (congrArg Prod.fst h1))

private lemma route_stay_or_exit {k L R : ℕ} [NeZero L]
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ z : Fin (k + 1) → ℤ}
    (hz₀ : z₀ ∈ S) (hz : z ∈ S)
    {n : ℕ} {σ : ℕ → TorusSite (k + 1) L} {v : ℕ → Fin (k + 1) → ℤ}
    (h0 : σ 0 = move x z)
    (hstep : ∀ s < n, ‖v s‖ ≤ (R : ℝ) ∧ σ (s + 1) = move (σ s) (v s)) :
    (∀ s ≤ n, ∃ z' ∈ S, σ s = move x z') ∨
    ∃ s < n, ∃ y, ExitAt S z₀ y ∧ dist (pos (σ s)) (pos (move x y)) ≤ (R : ℝ) := by
  let ζ : ℕ → Fin (k + 1) → ℤ := Nat.rec z (fun s acc => acc + v s)
  have hζ0 : ζ 0 = z := rfl
  have hζs : ∀ s, ζ (s + 1) = ζ s + v s := fun _ => rfl
  have hmove : ∀ s ≤ n, move x (ζ s) = σ s := by
    intro s hs
    induction s with
    | zero => exact h0.symm
    | succ s ih =>
      rw [hζs, ← move_add, ih (Nat.le_of_succ_le hs), (hstep s hs).2]
  by_cases hall : ∀ s ≤ n, ζ s ∈ S
  · exact Or.inl fun s hs => ⟨ζ s, hall s hs, (hmove s hs).symm⟩
  · push_neg at hall
    have hex : ∃ m, m ≤ n ∧ ζ m ∉ S := hall
    let m := Nat.find hex
    have hm : m ≤ n ∧ ζ m ∉ S := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h
      have h0' : m = 0 := Nat.eq_zero_of_not_pos h
      rw [h0', hζ0] at hm
      exact hm.2 hz
    let s := m - 1
    have hsm : s + 1 = m := Nat.sub_add_cancel hm_pos
    have hs_lt_m : s < m := by omega
    have hs_lt_n : s < n := by omega
    have hζ_in : ζ s ∈ S := by
      by_contra hnot
      exact Nat.find_min hex hs_lt_m ⟨le_of_lt hs_lt_n, hnot⟩
    have hζ_out : ζ (s + 1) ∉ S := by rw [hsm]; exact hm.2
    have hnorm : ‖ζ (s + 1) - ζ s‖ ≤ (R : ℝ) := by
      rw [hζs, add_sub_cancel_left]
      exact (hstep s hs_lt_n).1
    obtain ⟨y, hy, hyR⟩ := exists_exit_between hz₀ hζ_in hζ_out hnorm
    refine Or.inr ⟨s, hs_lt_n, y, hy, ?_⟩
    rw [← hmove s (le_of_lt hs_lt_n)]
    calc dist (pos (move x (ζ s))) (pos (move x y))
        ≤ ‖ζ s - y‖ := dist_move_le x (ζ s) y
      _ = ‖y - ζ s‖ := norm_sub_rev (ζ s) y
      _ ≤ (R : ℝ) := hyR

private lemma meet_near_fine {k L m₀ r h M J D R : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (hD : (4 * R + 4) * (J + 1) ≤ D) {F : TorusSite (k + 1) L}
    (hF : P.Fine r base M J (2 * D) h F) {i₁ i₂ : P.Hole r base} {l l₁ : ℕ}
    (hmeet : P.Meet r hp base i₁.1 i₂.1 l) (hl₁ : l₁ ≤ P.bonds r)
    (hd₁ : dist (pos (P.track r hp base i₁.1 l₁).1) (pos F) ≤ (R : ℝ)) :
    (∀ l' ≤ P.bonds r, dist (pos (P.track r hp base i₁.1 l').1) (pos F) ≤ (D : ℝ)) ∧
    (∀ l' ≤ P.bonds r, dist (pos (P.track r hp base i₂.1 l').1) (pos F) ≤ (D : ℝ)) := by
  have hRD : (R : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by
    have : R ≤ 2 * D := by nlinarith
    exact_mod_cast this
  have hnc₁ : ¬ P.Chain r base J (P.track r hp base i₁.1 l₁).1 := (hF _ (hd₁.trans hRD)).2.1
  have h₁ : ∀ l' ≤ P.bonds r,
      dist (pos (P.track r hp base i₁.1 l').1) (pos F) ≤ (R : ℝ) * ((J : ℝ) + 1) := by
    intro l' hl'
    have htr := P.track_near r hp hr hs hR i₁ hl₁ hl' hnc₁
    calc dist (pos (P.track r hp base i₁.1 l').1) (pos F)
        ≤ dist (pos (P.track r hp base i₁.1 l').1) (pos (P.track r hp base i₁.1 l₁).1) +
          dist (pos (P.track r hp base i₁.1 l₁).1) (pos F) := dist_triangle _ _ _
      _ ≤ (R : ℝ) * (J : ℝ) + (R : ℝ) := add_le_add htr hd₁
      _ = (R : ℝ) * ((J : ℝ) + 1) := by ring
  have hl_le : l ≤ P.bonds r := le_of_lt hmeet.1
  obtain ⟨v, hvR, hmv⟩ := meet_step P hp base hr hR hmeet
  have hd_step :
      dist (pos (P.track r hp base i₂.1 l).1) (pos (P.track r hp base i₁.1 l).1) ≤ (R : ℝ) := by
    rw [hmv]
    exact (dist_move_self_le _ v).trans hvR
  have hd₂ : dist (pos (P.track r hp base i₂.1 l).1) (pos F) ≤ (R : ℝ) * ((J : ℝ) + 2) := by
    calc dist (pos (P.track r hp base i₂.1 l).1) (pos F)
        ≤ dist (pos (P.track r hp base i₂.1 l).1) (pos (P.track r hp base i₁.1 l).1) +
          dist (pos (P.track r hp base i₁.1 l).1) (pos F) := dist_triangle _ _ _
      _ ≤ (R : ℝ) + (R : ℝ) * ((J : ℝ) + 1) := add_le_add hd_step (h₁ l hl_le)
      _ = (R : ℝ) * ((J : ℝ) + 2) := by ring
  have hRJ2 : (R : ℝ) * ((J : ℝ) + 2) ≤ ((2 * D : ℕ) : ℝ) := by
    have : R * (J + 2) ≤ 2 * D := by nlinarith
    exact_mod_cast this
  have hnc₂ : ¬ P.Chain r base J (P.track r hp base i₂.1 l).1 := (hF _ (hd₂.trans hRJ2)).2.1
  have h₂ : ∀ l' ≤ P.bonds r,
      dist (pos (P.track r hp base i₂.1 l').1) (pos F) ≤ (D : ℝ) := by
    intro l' hl'
    have htr := P.track_near r hp hr hs hR i₂ hl_le hl' hnc₂
    have hbound : (R : ℝ) * (J : ℝ) + (R : ℝ) * ((J : ℝ) + 2) ≤ (D : ℝ) := by
      have : R * J + R * (J + 2) ≤ D := by nlinarith
      exact_mod_cast this
    calc dist (pos (P.track r hp base i₂.1 l').1) (pos F)
        ≤ dist (pos (P.track r hp base i₂.1 l').1) (pos (P.track r hp base i₂.1 l).1) +
          dist (pos (P.track r hp base i₂.1 l).1) (pos F) := dist_triangle _ _ _
      _ ≤ (R : ℝ) * (J : ℝ) + (R : ℝ) * ((J : ℝ) + 2) := add_le_add htr hd₂
      _ ≤ (D : ℝ) := hbound
  refine ⟨fun l' hl' => (h₁ l' hl').trans ?_, h₂⟩
  have : R * (J + 1) ≤ D := by nlinarith
  exact_mod_cast this

private lemma meet_analysis {k L m₀ r h M J D ρ R : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (hD : (4 * R + 4) * (J + 1) ≤ D)
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ : Fin (k + 1) → ℤ}
    (hz₀ : z₀ ∈ S) (hS : ∀ z ∈ S, dist z₀ z ≤ (ρ : ℝ))
    (hfine : ∀ y, ExitAt S z₀ y → P.Fine r base M J (2 * D) h (move x y))
    (hflag : ∀ w, dist (pos w) (pos (move x z₀)) ≤ ((ρ + 2 * D : ℕ) : ℝ) →
      ¬ P.Flag r base (2 * D) h w)
    {i j : P.Hole r base} {l : ℕ} (hi : ∃ z ∈ S, i.1.1 = move x z)
    (hm : P.Meet r hp base i.1 j.1 l) :
    (¬ P.Flag r base (2 * D) h (P.track r hp base i.1 l).1 ∧
      ¬ P.Flag r base (2 * D) h (P.track r hp base j.1 l).1) ∧
    ((∃ z' ∈ S, j.1.1 = move x z') ∨
      ∃ y, ExitAt S z₀ y ∧ dist (pos j.1.1) (pos (move x y)) ≤ (D : ℝ)) := by
  obtain ⟨z, hzS, hiz⟩ := hi
  let n := 2 * l + 1
  let σ : ℕ → TorusSite (k + 1) L := fun s =>
    if s ≤ l then (P.track r hp base i.1 s).1
    else (P.track r hp base j.1 (2 * l + 1 - s)).1
  have hσ0 : σ 0 = move x z := by
    simp only [σ, Nat.zero_le, ↓reduceIte, track, Env.line]
    exact hiz
  have hσn : σ n = j.1.1 := by
    have hnot : ¬ (n ≤ l) := by omega
    have hsub : 2 * l + 1 - n = 0 := by omega
    simp only [σ, hnot, ↓reduceIte, hsub, track, Env.line]
  have hσl : σ l = (P.track r hp base i.1 l).1 := by simp [σ]
  have hσl1 : σ (l + 1) = (P.track r hp base j.1 l).1 := by
    have hnot : ¬ (l + 1 ≤ l) := by omega
    have hsub : 2 * l + 1 - (l + 1) = l := by omega
    simp only [σ, hnot, ↓reduceIte, hsub]
  have hstep_ex : ∀ s < n, ∃ w : Fin (k + 1) → ℤ, ‖w‖ ≤ (R : ℝ) ∧ σ (s + 1) = move (σ s) w := by
    intro s hs_lt
    by_cases hsl : s < l
    · have h1 : s ≤ l := le_of_lt hsl
      have h2 : s + 1 ≤ l := hsl
      simp only [σ, h1, h2, ↓reduceIte]
      exact track_step_fwd P hp base hr hs hR i (lt_trans hsl hm.1)
    · by_cases hseq : s = l
      · subst hseq
        have h2 : ¬ (s + 1 ≤ s) := by omega
        have hsub : 2 * s + 1 - (s + 1) = s := by omega
        simp only [σ, le_refl, h2, ↓reduceIte, hsub]
        exact meet_step P hp base hr hR hm
      · have h1 : ¬ (s ≤ l) := by omega
        have h2 : ¬ (s + 1 ≤ l) := by omega
        let m := 2 * l - s
        have hm_lt : m < P.bonds r := by have := hm.1; omega
        have hs1 : 2 * l + 1 - s = m + 1 := by omega
        have hs2 : 2 * l + 1 - (s + 1) = m := by omega
        simp only [σ, h1, h2, ↓reduceIte, hs1, hs2]
        exact track_step_bwd P hp base hr hs hR j hm_lt
  let v : ℕ → Fin (k + 1) → ℤ := fun s => if hlt : s < n then (hstep_ex s hlt).choose else 0
  have hv : ∀ s < n, ‖v s‖ ≤ (R : ℝ) ∧ σ (s + 1) = move (σ s) (v s) := fun s hlt => by
    simp only [v, hlt, ↓reduceDIte]
    exact (hstep_ex s hlt).choose_spec
  rcases route_stay_or_exit hz₀ hzS hσ0 hv with hstay | ⟨s, hs_lt, y, hy, hdist_s⟩
  · have hnoflag : ∀ s ≤ n, ¬ P.Flag r base (2 * D) h (σ s) := by
      intro s hs_le
      obtain ⟨z', hz'S, hzeq⟩ := hstay s hs_le
      refine hflag (σ s) ?_
      calc dist (pos (σ s)) (pos (move x z₀))
          = dist (pos (move x z')) (pos (move x z₀)) := by rw [hzeq]
        _ ≤ ‖z' - z₀‖ := dist_move_le x z' z₀
        _ = dist z₀ z' := by rw [← dist_eq_norm, dist_comm]
        _ ≤ (ρ : ℝ) := hS z' hz'S
        _ ≤ ((ρ + 2 * D : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
    · rw [← hσl]; exact hnoflag l (by omega)
    · rw [← hσl1]; exact hnoflag (l + 1) (by omega)
    · rw [← hσn]; exact hstay n le_rfl
  · have hF := hfine y hy
    have hboth :
        (∀ l' ≤ P.bonds r, dist (pos (P.track r hp base i.1 l').1) (pos (move x y)) ≤ (D : ℝ)) ∧
        (∀ l' ≤ P.bonds r, dist (pos (P.track r hp base j.1 l').1) (pos (move x y)) ≤ (D : ℝ)) := by
      by_cases hsl : s ≤ l
      · simp only [σ, hsl, ↓reduceIte] at hdist_s
        exact meet_near_fine P hp base hr hs hR hD hF hm (by have := hm.1; omega) hdist_s
      · simp only [σ, hsl, ↓reduceIte] at hdist_s
        exact (meet_near_fine P hp base hr hs hR hD hF (meet_symm P hp base hm)
          (by have := hm.1; omega) hdist_s).symm
    have hD2D : (D : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨⟨?_, ?_⟩, Or.inr ⟨y, hy, ?_⟩⟩
    · exact (hF _ ((hboth.1 l (le_of_lt hm.1)).trans hD2D)).2.2
    · exact (hF _ ((hboth.2 l (le_of_lt hm.1)).trans hD2D)).2.2
    · exact hboth.2 0 (Nat.zero_le _)

private lemma carry_fwd_exit {k L m₀ r h M J D R : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (hD : (4 * R + 4) * (J + 1) ≤ D)
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ : Fin (k + 1) → ℤ}
    (hz₀ : z₀ ∈ S)
    (hfine : ∀ y, ExitAt S z₀ y → P.Fine r base M J (2 * D) h (move x y))
    {i j : P.Hole r base} (hi : ∃ z ∈ S, i.1.1 = move x z)
    (hc : P.Carry r hp base i.1 j.1) :
    (∃ z' ∈ S, j.1.1 = move x z') ∨
    ∃ y, ExitAt S z₀ y ∧ dist (pos j.1.1) (pos (move x y)) ≤ (D : ℝ) := by
  obtain ⟨z, hzS, hiz⟩ := hi
  let n := P.bonds r
  let σ : ℕ → TorusSite (k + 1) L := fun s => (P.track r hp base i.1 s).1
  have hσ0 : σ 0 = move x z := by simpa [σ, track, Env.line] using hiz
  have hσn : σ n = j.1.1 := (P.carry_site hp base hr i hc).1.symm
  let v : ℕ → Fin (k + 1) → ℤ := fun s =>
    if hlt : s < n then (track_step_fwd P hp base hr hs hR i hlt).choose else 0
  have hv : ∀ s < n, ‖v s‖ ≤ (R : ℝ) ∧ σ (s + 1) = move (σ s) (v s) := fun s hlt => by
    simp only [v, hlt, ↓reduceDIte]
    exact (track_step_fwd P hp base hr hs hR i hlt).choose_spec
  rcases route_stay_or_exit hz₀ hzS hσ0 hv with hstay | ⟨s, hs_lt, y, hy, hdist_s⟩
  · exact Or.inl (by rw [← hσn]; exact hstay n le_rfl)
  · have hF := hfine y hy
    have hRD : (R : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by
      have : R ≤ 2 * D := by nlinarith
      exact_mod_cast this
    have hnc : ¬ P.Chain r base J (P.track r hp base i.1 s).1 := (hF _ (hdist_s.trans hRD)).2.1
    have htr := P.track_near r hp hr hs hR i (le_of_lt hs_lt) le_rfl hnc
    have hbound : (R : ℝ) * (J : ℝ) + (R : ℝ) ≤ (D : ℝ) := by
      have : R * J + R ≤ D := by nlinarith
      exact_mod_cast this
    refine Or.inr ⟨y, hy, ?_⟩
    rw [← hσn]
    calc dist (pos (σ n)) (pos (move x y))
        ≤ dist (pos (σ n)) (pos (σ s)) + dist (pos (σ s)) (pos (move x y)) := dist_triangle _ _ _
      _ ≤ (R : ℝ) * (J : ℝ) + (R : ℝ) := add_le_add htr hdist_s
      _ ≤ (D : ℝ) := hbound

private lemma carry_bwd_exit {k L m₀ r h M J D R : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (hD : (4 * R + 4) * (J + 1) ≤ D)
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ : Fin (k + 1) → ℤ}
    (hz₀ : z₀ ∈ S)
    (hfine : ∀ y, ExitAt S z₀ y → P.Fine r base M J (2 * D) h (move x y))
    {i j : P.Hole r base} (hi : ∃ z ∈ S, i.1.1 = move x z)
    (hc : P.Carry r hp base j.1 i.1) :
    (∃ z' ∈ S, j.1.1 = move x z') ∨
    ∃ y, ExitAt S z₀ y ∧ dist (pos j.1.1) (pos (move x y)) ≤ (D : ℝ) := by
  obtain ⟨z, hzS, hiz⟩ := hi
  let n := P.bonds r
  let σ : ℕ → TorusSite (k + 1) L := fun s => (P.track r hp base j.1 (n - s)).1
  have hσ0 : σ 0 = move x z := by
    simp only [σ, Nat.sub_zero]
    rw [← (P.carry_site hp base hr j hc).1]
    exact hiz
  have hσn : σ n = j.1.1 := by simp [σ, track, Env.line]
  have hstep_ex : ∀ s < n, ∃ w : Fin (k + 1) → ℤ, ‖w‖ ≤ (R : ℝ) ∧ σ (s + 1) = move (σ s) w := by
    intro s hs_lt
    let m := n - 1 - s
    have hm_lt : m < P.bonds r := by omega
    have hs1 : n - s = m + 1 := by omega
    have hs2 : n - (s + 1) = m := by omega
    simp only [σ, hs1, hs2]
    exact track_step_bwd P hp base hr hs hR j hm_lt
  let v : ℕ → Fin (k + 1) → ℤ := fun s => if hlt : s < n then (hstep_ex s hlt).choose else 0
  have hv : ∀ s < n, ‖v s‖ ≤ (R : ℝ) ∧ σ (s + 1) = move (σ s) (v s) := fun s hlt => by
    simp only [v, hlt, ↓reduceDIte]
    exact (hstep_ex s hlt).choose_spec
  rcases route_stay_or_exit hz₀ hzS hσ0 hv with hstay | ⟨s, hs_lt, y, hy, hdist_s⟩
  · exact Or.inl (by rw [← hσn]; exact hstay n le_rfl)
  · have hF := hfine y hy
    have hRD : (R : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by
      have : R ≤ 2 * D := by nlinarith
      exact_mod_cast this
    have hnc : ¬ P.Chain r base J (P.track r hp base j.1 (n - s)).1 :=
      (hF _ (hdist_s.trans hRD)).2.1
    have htr := P.track_near r hp hr hs hR j (Nat.sub_le n s) (Nat.zero_le _) hnc
    have hbound : (R : ℝ) * (J : ℝ) + (R : ℝ) ≤ (D : ℝ) := by
      have : R * J + R ≤ D := by nlinarith
      exact_mod_cast this
    refine Or.inr ⟨y, hy, ?_⟩
    calc dist (pos j.1.1) (pos (move x y))
        ≤ dist (pos (P.track r hp base j.1 0).1) (pos (P.track r hp base j.1 (n - s)).1) +
          dist (pos (P.track r hp base j.1 (n - s)).1) (pos (move x y)) := dist_triangle _ _ _
      _ ≤ (R : ℝ) * (J : ℝ) + (R : ℝ) := add_le_add htr hdist_s
      _ ≤ (D : ℝ) := hbound

private lemma link_exit_or_stay {k L m₀ r h M J D ρ R : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (hD : (4 * R + 4) * (J + 1) ≤ D)
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ : Fin (k + 1) → ℤ}
    (hz₀ : z₀ ∈ S) (hS : ∀ z ∈ S, dist z₀ z ≤ (ρ : ℝ))
    (hfine : ∀ y, ExitAt S z₀ y → P.Fine r base M J (2 * D) h (move x y))
    (hflag : ∀ w, dist (pos w) (pos (move x z₀)) ≤ ((ρ + 2 * D : ℕ) : ℝ) →
      ¬ P.Flag r base (2 * D) h w)
    {i j : P.Hole r base} (hi : ∃ z ∈ S, i.1.1 = move x z)
    (hlink : P.Link r hp base i j) :
    (∃ z' ∈ S, j.1.1 = move x z') ∨
    ∃ y, ExitAt S z₀ y ∧ dist (pos j.1.1) (pos (move x y)) ≤ (D : ℝ) := by
  rcases hlink with ⟨l, hm⟩ | hc | hc
  · exact (meet_analysis P hp base hr hs hR hD hz₀ hS hfine hflag hi hm).2
  · exact carry_fwd_exit P hp base hr hs hR hD hz₀ hfine hi hc
  · exact carry_bwd_exit P hp base hr hs hR hD hz₀ hfine hi hc

private lemma energyAt_nonneg {k L m₀ r : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1) (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ) (i : P.Hole r base) :
    0 ≤ P.energyAt r δ θ base u i := by
  unfold energyAt
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg ((P.step_stochastic base hr hθ hp).nonneg i j) (sq_nonneg _)

private lemma nearEnergy_nonneg {k L m₀ r : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1) (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ)
    (x : TorusSite (k + 1) L) (D : ℕ) :
    0 ≤ P.nearEnergy r δ θ base u x D := by
  unfold nearEnergy
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact energyAt_nonneg P hr hθ hp base u i
  · exact le_rfl

private lemma link_strong {k L m₀ r h M J D ρ R : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ T θ wmin κ₁ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool)
    (hr : 1 ≤ r) (hT : 0 < T) (hh2 : 2 ≤ h) (hr2h : 2 * h ≤ r)
    (hθ : 0 ≤ θ ∧ θ < 1) (hs : P.Sane r (T / r) θ base)
    (hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ))
    (hwmin0 : 0 < wmin) (hwmin1 : wmin ≤ 1)
    (hwmin : ∀ u ∈ C.support, wmin ≤ C.J u / C.wSite)
    (hD : (4 * R + 4) * (J + 1) ≤ D)
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ : Fin (k + 1) → ℤ}
    (hz₀ : z₀ ∈ S) (hS : ∀ z ∈ S, dist z₀ z ≤ (ρ : ℝ))
    (hfine : ∀ y, ExitAt S z₀ y → P.Fine r base M J (2 * D) h (move x y))
    (hflag : ∀ w, dist (pos w) (pos (move x z₀)) ≤ ((ρ + 2 * D : ℕ) : ℝ) →
      ¬ P.Flag r base (2 * D) h w)
    (hκ₁ : 1 ≤ κ₁)
    (hlinks : ∀ (u : P.Hole r base → ℝ) (i j : P.Hole r base),
      (P.Carry r hp base i.1 j.1 → (u i - u j) ^ 2 ≤ κ₁ * P.energyAt r (T / r) θ base u i) ∧
      ∀ (A : Finset (Fin (P.last r + 1))) (α : ℝ), i ≠ j →
        (∀ t ∈ A, P.Meet r hp base i.1 j.1 t.val) →
        0 < α → α ≤ 1 → α ≤ ∑ t ∈ A, P.rate r (T / r) θ t →
        (u i - u j) ^ 2 ≤ κ₁ / α *
          (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j))
    {i j : P.Hole r base} (hi : ∃ z ∈ S, i.1.1 = move x z)
    (hlink : P.Link r hp base i j)
    (u : P.Hole r base → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαh : α ≤ (h : ℝ) * (T / r)) :
    (u i - u j) ^ 2 ≤ (4 * κ₁ / wmin) / α *
      (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j) := by
  have hei : 0 ≤ P.energyAt r (T / r) θ base u i := energyAt_nonneg P hr hθ hp base u i
  have hej : 0 ≤ P.energyAt r (T / r) θ base u j := energyAt_nonneg P hr hθ hp base u j
  have hcoeff_nonneg : 0 ≤ (4 * κ₁ / wmin) / α :=
    div_nonneg (div_nonneg (by linarith) hwmin0.le) hα0.le
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg hcoeff_nonneg (add_nonneg hei hej)
  · have hκ₁_le : κ₁ ≤ (4 * κ₁ / wmin) / α := by
      rw [div_div, le_div_iff₀ (mul_pos hwmin0 hα0)]
      have hwa : wmin * α ≤ 1 := by nlinarith
      nlinarith
    rcases hlink with ⟨l, hm⟩ | hc | hc
    · obtain ⟨⟨hni, hnj⟩, _⟩ := meet_analysis P hp base hr hs hR hD hz₀ hS hfine hflag hi hm
      have hD2 : ∀ v ∈ C.support, ‖v‖ ≤ ((2 * D : ℕ) : ℝ) := by
        intro v hv
        have hRD : (R : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by
          have : R ≤ 2 * D := by nlinarith
          exact_mod_cast this
        exact (hR v hv).trans hRD
      have hTr0 : 0 ≤ T / (r : ℝ) := div_nonneg hT.le (Nat.cast_nonneg r)
      obtain ⟨A, v, hv, hA, hsum⟩ :=
        P.meet_lasts r hp hs hr2h (by omega : 1 ≤ h) hD2 hTr0 i j hm hni hnj
      have hwv : wmin ≤ C.J v / C.wSite := hwmin v hv
      let α' : ℝ := α * wmin / 4
      have hα'0 : 0 < α' := by dsimp [α']; positivity
      have hα'1 : α' ≤ 1 := by dsimp [α']; nlinarith
      have hh2_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
      have hα'_le : α' ≤ ∑ t ∈ A, P.rate r (T / r) θ t := by
        have hs1 : α' ≤ ((h : ℝ) / 2) * ((T / (r : ℝ)) * wmin / 2) := by
          have : α * wmin ≤ ((h : ℝ) * (T / (r : ℝ))) * wmin :=
            mul_le_mul_of_nonneg_right hαh hwmin0.le
          dsimp [α']
          linarith
        have hs2 : ((h : ℝ) / 2) * ((T / (r : ℝ)) * wmin / 2) ≤
            ((h : ℝ) - 1) * ((T / (r : ℝ)) * (C.J v / C.wSite) / 2) := by
          have h1 : (h : ℝ) / 2 ≤ (h : ℝ) - 1 := by linarith
          have h2 : (T / (r : ℝ)) * wmin / 2 ≤ (T / (r : ℝ)) * (C.J v / C.wSite) / 2 := by
            have := mul_le_mul_of_nonneg_left hwv hTr0
            linarith
          exact mul_le_mul h1 h2 (by positivity) (by linarith)
        exact hs1.trans (hs2.trans hsum)
      have hbound := (hlinks u i j).2 A α' hij hA hα'0 hα'1 hα'_le
      have hcoeff : κ₁ / α' = (4 * κ₁ / wmin) / α := by
        dsimp [α']
        field_simp [hα0.ne', hwmin0.ne']
      rwa [hcoeff] at hbound
    · calc (u i - u j) ^ 2
          ≤ κ₁ * P.energyAt r (T / r) θ base u i := (hlinks u i j).1 hc
        _ ≤ (4 * κ₁ / wmin) / α * P.energyAt r (T / r) θ base u i :=
            mul_le_mul_of_nonneg_right hκ₁_le hei
        _ ≤ (4 * κ₁ / wmin) / α *
              (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hej) hcoeff_nonneg
    · have hsq : (u i - u j) ^ 2 = (u j - u i) ^ 2 := by ring
      rw [hsq]
      calc (u j - u i) ^ 2
          ≤ κ₁ * P.energyAt r (T / r) θ base u j := (hlinks u j i).1 hc
        _ ≤ (4 * κ₁ / wmin) / α * P.energyAt r (T / r) θ base u j :=
            mul_le_mul_of_nonneg_right hκ₁_le hej
        _ ≤ (4 * κ₁ / wmin) / α *
              (P.energyAt r (T / r) θ base u i + P.energyAt r (T / r) θ base u j) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hei) hcoeff_nonneg

private lemma reflTransGen_exists_path {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (p : ℕ → α), p 0 = a ∧ p n = b ∧ ∀ t < n, R (p t) (p (t + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, p, h0, hn, hstep⟩ := ih
    refine ⟨n + 1, fun t => if t ≤ n then p t else d, by simp [h0], by simp, fun t ht => ?_⟩
    by_cases htn : t < n
    · have h1 : t ≤ n := le_of_lt htn
      have h2 : t + 1 ≤ n := htn
      simp only [h1, h2, ↓reduceIte]
      exact hstep t htn
    · have hteq : t = n := by omega
      subst hteq
      have h2 : ¬ (t + 1 ≤ t) := by omega
      simp only [le_refl, h2, ↓reduceIte]
      rw [hn]
      exact hcd

private lemma exists_min_exit_path {α : Type*} {R : α → α → Prop} {Q : α → Prop} {i b : α}
    (hi : Q i) (hb : ¬ Q b) (hreach : Relation.ReflTransGen R i b) :
    ∃ (m : ℕ) (p : ℕ → α), 1 ≤ m ∧ p 0 = i ∧ ¬ Q (p m) ∧
      (∀ t < m, Q (p t)) ∧ (∀ t < m, R (p t) (p (t + 1))) ∧
      (∀ t₁ ≤ m, ∀ t₂ ≤ m, p t₁ = p t₂ → t₁ = t₂) := by
  let HasPath : ℕ → Prop := fun n =>
    ∃ p : ℕ → α, p 0 = i ∧ ¬ Q (p n) ∧ ∀ t < n, R (p t) (p (t + 1))
  have hex : ∃ n, HasPath n := by
    obtain ⟨n, p, h0, hn, hstep⟩ := reflTransGen_exists_path hreach
    exact ⟨n, p, h0, hn ▸ hb, hstep⟩
  let m := Nat.find hex
  obtain ⟨p, h0, hpm, hstep⟩ := Nat.find_spec hex
  change ¬ Q (p m) at hpm
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, h0] at hpm
    exact hpm hi
  have hQ : ∀ t < m, Q (p t) := by
    intro t ht
    by_contra hnot
    exact Nat.find_min hex ht ⟨p, h0, hnot, fun s hs => hstep s (lt_trans hs ht)⟩
  have hinj_lt : ∀ t₁ < m, ∀ t₂ < m, p t₁ = p t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    suffices ∀ a c, a < c → c < m → p a = p c → False by
      rcases lt_or_gt_of_ne hne with h | h
      · exact this t₁ t₂ h ht₂ heq
      · exact this t₂ t₁ h ht₁ heq.symm
    intro a c hac hcm hpac
    let m' := m - (c - a)
    have hm'_lt : m' < m := by omega
    let q : ℕ → α := fun t => if t ≤ a then p t else p (t + (c - a))
    have hq0 : q 0 = i := by simp [q, h0]
    have hqm' : ¬ Q (q m') := by
      have hnot : ¬ (m' ≤ a) := by omega
      have hadd : m' + (c - a) = m := by omega
      simp only [q, hnot, ↓reduceIte, hadd]
      exact hpm
    have hqstep : ∀ t < m', R (q t) (q (t + 1)) := by
      intro t ht
      by_cases hta : t < a
      · have h1 : t ≤ a := le_of_lt hta
        have h2 : t + 1 ≤ a := hta
        simp only [q, h1, h2, ↓reduceIte]
        exact hstep t (by omega)
      · by_cases hteq : t = a
        · subst hteq
          have h2 : ¬ (t + 1 ≤ t) := by omega
          have hadd : t + 1 + (c - t) = c + 1 := by omega
          simp only [q, le_refl, h2, ↓reduceIte, hadd]
          rw [hpac]
          exact hstep c hcm
        · have h1 : ¬ (t ≤ a) := by omega
          have h2 : ¬ (t + 1 ≤ a) := by omega
          have hadd : t + 1 + (c - a) = t + (c - a) + 1 := by omega
          simp only [q, h1, h2, ↓reduceIte, hadd]
          exact hstep (t + (c - a)) (by omega)
    exact Nat.find_min hex hm'_lt ⟨q, hq0, hqm', hqstep⟩
  have hinj : ∀ t₁ ≤ m, ∀ t₂ ≤ m, p t₁ = p t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases lt_or_eq_of_le ht₁ with h1 | rfl <;> rcases lt_or_eq_of_le ht₂ with h2 | rfl
    · exact hinj_lt t₁ h1 t₂ h2 heq
    · exact absurd (heq ▸ hQ t₁ h1) hpm
    · exact absurd (heq.symm ▸ hQ t₂ h2) hpm
    · rfl
  exact ⟨m, p, hm1, h0, hpm, hQ, hstep, hinj⟩

private lemma card_holes_over_le {k L m₀ r : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type}
    [Fintype B] {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (base : Fin (P.last r + 1) → Bool) (x : TorusSite (k + 1) L)
    (S : Set (Fin (k + 1) → ℤ)) (z₀ : Fin (k + 1) → ℤ) (ρ : ℕ)
    (hS : ∀ z ∈ S, dist z₀ z ≤ (ρ : ℝ)) :
    (Finset.univ.filter fun h : P.Hole r base => ∃ z ∈ S, h.1.1 = move x z).card ≤
      (2 * ρ + 1) ^ (k + 1) * Fintype.card B := by
  let box : Finset (Fin (k + 1) → ℤ) :=
    Fintype.piFinset fun j => Finset.Icc (z₀ j - (ρ : ℤ)) (z₀ j + (ρ : ℤ))
  have hbox_card : box.card = (2 * ρ + 1) ^ (k + 1) := by
    simp only [box, Fintype.card_piFinset]
    have h1 : ∀ j : Fin (k + 1),
        (Finset.Icc (z₀ j - (ρ : ℤ)) (z₀ j + (ρ : ℤ))).card = 2 * ρ + 1 := by
      intro j
      rw [Int.card_Icc]
      convert Int.toNat_natCast (2 * ρ + 1)
      push_cast
      ring
    simp [h1]
  let T : Finset (TSlots (k + 1) L B) :=
    (box ×ˢ (Finset.univ : Finset B)).image fun p => (move x p.1, Sum.inl p.2)
  let H := Finset.univ.filter fun h : P.Hole r base => ∃ z ∈ S, h.1.1 = move x z
  have hsub : H.image Subtype.val ⊆ T := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨h, hh, rfl⟩
    obtain ⟨z, hzS, hzeq⟩ := (Finset.mem_filter.mp hh).2
    obtain ⟨b, hb⟩ := h.2.2
    refine Finset.mem_image.mpr ⟨(z, b), Finset.mem_product.mpr ⟨?_, Finset.mem_univ b⟩, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
      have hdz : ‖z₀ - z‖ ≤ (ρ : ℝ) := by rw [← dist_eq_norm]; exact hS z hzS
      have hcoord : |(z₀ j - z j : ℝ)| ≤ (ρ : ℝ) := by
        have h1 : ‖(z₀ - z) j‖ ≤ (ρ : ℝ) := (norm_le_pi_norm (z₀ - z) j).trans hdz
        simpa [Pi.sub_apply, Int.norm_eq_abs] using h1
      rw [abs_le] at hcoord
      have hlo : -((ρ : ℤ) : ℝ) ≤ ((z₀ j - z j : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((z₀ j - z j : ℤ) : ℝ) ≤ ((ρ : ℤ) : ℝ) := by push_cast; linarith
      have hlo' : -(ρ : ℤ) ≤ z₀ j - z j := by exact_mod_cast hlo
      have hhi' : z₀ j - z j ≤ (ρ : ℤ) := by exact_mod_cast hhi
      change z₀ j - (ρ : ℤ) ≤ z j ∧ z j ≤ z₀ j + (ρ : ℤ)
      omega
    · exact Prod.ext hzeq.symm hb.symm
  calc H.card
      = (H.image Subtype.val).card := (Finset.card_image_of_injective H Subtype.val_injective).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (box ×ˢ (Finset.univ : Finset B)).card := Finset.card_image_le
    _ = box.card * Fintype.card B := by rw [Finset.card_product, Finset.card_univ]
    _ = (2 * ρ + 1) ^ (k + 1) * Fintype.card B := by rw [hbox_card]

private lemma dist_exit_le {k L : ℕ} [NeZero L]
    {x : TorusSite (k + 1) L} {S : Set (Fin (k + 1) → ℤ)} {z₀ y : Fin (k + 1) → ℤ} {ρ : ℕ}
    (hz₀ : z₀ ∈ S) (hS : ∀ z ∈ S, dist z₀ z ≤ (ρ : ℝ)) (hy : ExitAt S z₀ y) :
    dist (pos (move x y)) (pos (move x z₀)) ≤ (ρ : ℝ) + 1 := by
  rcases hy with ⟨hyS, rfl | ⟨z, hzS, hstep⟩⟩
  · exact absurd hz₀ hyS
  · have h1 : dist z₀ y ≤ (ρ : ℝ) + 1 := by
      calc dist z₀ y ≤ dist z₀ z + dist z y := dist_triangle z₀ z y
        _ ≤ (ρ : ℝ) + 1 := add_le_add (hS z hzS) (OAI.Heisenberg.Geometry.step_dist_le_one hstep)
    calc dist (pos (move x y)) (pos (move x z₀))
        ≤ ‖y - z₀‖ := dist_move_le x y z₀
      _ = dist y z₀ := (dist_eq_norm y z₀).symm
      _ = dist z₀ y := dist_comm y z₀
      _ ≤ (ρ : ℝ) + 1 := h1

private lemma telescope_sub (f : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.range m, (f t - f (t + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) - (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) +
          (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h3 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h4 : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, h1, h3, h4]
    ring
  linarith

private lemma sum_range_le_nearEnergy {k L m₀ r : ℕ} {C : FiniteRangeCoupling (k + 1)}
    {B : Type} [Fintype B] {c₀ w₀ δ θ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) [NeZero L]
    (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1) (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ)
    (x : TorusSite (k + 1) L) (R' m : ℕ) (q : ℕ → P.Hole r base)
    (hinj : ∀ t₁ < m, ∀ t₂ < m, q t₁ = q t₂ → t₁ = t₂)
    (hnear : ∀ t < m, dist (pos (q t).1.1) (pos x) ≤ (R' : ℝ)) :
    ∑ t ∈ Finset.range m, P.energyAt r δ θ base u (q t) ≤
      P.nearEnergy r δ θ base u x R' := by
  have h1 : ∑ t ∈ Finset.range m, P.energyAt r δ θ base u (q t) =
      ∑ v ∈ (Finset.range m).image q,
        if dist (pos v.1.1) (pos x) ≤ (R' : ℝ) then P.energyAt r δ θ base u v else 0 := by
    rw [Finset.sum_image (fun a ha b hb hab =>
      hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab)]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact (if_pos (hnear t (Finset.mem_range.mp ht))).symm
  rw [h1]
  unfold nearEnergy
  refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
  split_ifs
  · exact energyAt_nonneg P hr hθ hp base u v
  · exact le_rfl

variable {k : ℕ} (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B]

/-- **The exit.** The hole `i` lies over the set `S` of radius `ρ`, whose exits are fine, and there is no
flag near `S`. Then all holes linked to `i` lie over `S`, or `i` has nearly the value of a hole near an
exit. -/
theorem exit (m₀ : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) : ∃ E₀ : ℕ, 1 ≤ E₀ ∧ ∀ T : ℝ, 0 < T →
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ (L : ℕ) [NeZero L] (w₀ : ℝ) (P : TorusRound C L B m₀ c₀ w₀)
      (r h M J D ρ : ℕ), E₀ * (J + 1) ≤ D → 8 * (ρ + 2 * D) ≤ L → 1 ≤ r → T ≤ r → 2 ≤ h → 2 * h ≤ r →
      ∀ (θ : ℝ), 0 ≤ θ ∧ θ < 1 → ∀ (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
      (base : Fin (P.last r + 1) → Bool), P.Sane r (T / r) θ base →
      ∀ (x : TorusSite (k + 1) L) (S : Set (Fin (k + 1) → ℤ)) (z₀ : Fin (k + 1) → ℤ), z₀ ∈ S →
      (∀ z ∈ S, dist z₀ z ≤ ρ) → (∀ y, ExitAt S z₀ y → P.Fine r base M J (2 * D) h (move x y)) →
      (∀ w, dist (pos w) (pos (move x z₀)) ≤ (ρ + 2 * D : ℕ) → ¬ P.Flag r base (2 * D) h w) →
      ∀ i : P.Hole r base, i.1.1 = move x z₀ →
      (∀ j, Relation.ReflTransGen (P.Link r hp base) i j → ∃ z ∈ S, j.1.1 = move x z) ∨
      ∃ y, ExitAt S z₀ y ∧ ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move x y)) ≤ D ∧
        ∀ (u : P.Hole r base → ℝ) (α : ℝ), 0 < α → α ≤ 1 → α ≤ h * (T / r) →
          (u i - u j) ^ 2 ≤ κ * ((ρ : ℝ) + 1) ^ (k + 1) / α *
            P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) := by
  obtain ⟨R, wmin, hR1, hwmin0, hwmin1, hC⟩ := coupling_constants C
  have hR : ∀ u ∈ C.support, ‖u‖ ≤ (R : ℝ) := fun u hu => (hC u hu).1
  have hwmin : ∀ u ∈ C.support, wmin ≤ C.J u / C.wSite := fun u hu => (hC u hu).2
  refine ⟨4 * R + 4, by omega, fun T hT => ?_⟩
  obtain ⟨κ₁, hκ₁, hlinks⟩ := links C B m₀ c₀ hc₀ T hT
  let κ₂ : ℝ := 4 * κ₁ / wmin
  let κ : ℝ := max 1 ((2 : ℝ) ^ (k + 2) * (Fintype.card B : ℝ) * κ₂)
  refine ⟨κ, le_max_left _ _, fun L _ w₀ P r h M J D ρ hD _hL hr hTr hh2 hr2h θ hθ hp base hs
      x S z₀ hz₀ hS hfine hflag i hi => ?_⟩
  by_cases hall : ∀ j, Relation.ReflTransGen (P.Link r hp base) i j → ∃ z ∈ S, j.1.1 = move x z
  · exact Or.inl hall
  · push_neg at hall
    obtain ⟨j₀, hreach, hj₀⟩ := hall
    let OverS : P.Hole r base → Prop := fun v => ∃ z ∈ S, v.1.1 = move x z
    obtain ⟨m, p, hm1, hp0, hpm, hQ, hstep, hinj⟩ :=
      exists_min_exit_path (Q := OverS) ⟨z₀, hz₀, hi⟩
        (show ¬ OverS j₀ from fun ⟨z, hz, heq⟩ => hj₀ z hz heq) hreach
    have hlast_exit : ∃ y, ExitAt S z₀ y ∧ dist (pos (p m).1.1) (pos (move x y)) ≤ (D : ℝ) := by
      have hres := link_exit_or_stay P hp base hr hs hR hD hz₀ hS hfine hflag
        (hQ (m - 1) (by omega))
        (by
          have h := hstep (m - 1) (by omega)
          rwa [Nat.sub_add_cancel hm1] at h)
      rcases hres with hstay | hexit
      · exact absurd hstay hpm
      · exact hexit
    obtain ⟨y, hy, hdist_j⟩ := hlast_exit
    refine Or.inr ⟨y, hy, p m, hdist_j, fun u α hα0 hα1 hαh => ?_⟩
    have hlinks_P := hlinks L w₀ P r hr hTr θ hθ hp base hs
    have hm_card : m ≤ (2 * ρ + 1) ^ (k + 1) * Fintype.card B := by
      let H := Finset.univ.filter fun v : P.Hole r base => ∃ z ∈ S, v.1.1 = move x z
      have hsub : (Finset.range m).image p ⊆ H := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ t (Finset.mem_range.mp ht)⟩
      calc m = (Finset.range m).card := (Finset.card_range m).symm
        _ = ((Finset.range m).image p).card :=
            (Finset.card_image_of_injOn fun a ha b hb hab =>
              hinj a (le_of_lt (Finset.mem_range.mp ha))
                b (le_of_lt (Finset.mem_range.mp hb)) hab).symm
        _ ≤ H.card := Finset.card_le_card hsub
        _ ≤ (2 * ρ + 1) ^ (k + 1) * Fintype.card B := card_holes_over_le P base x S z₀ ρ hS
    have hnear_p : ∀ t ≤ m, dist (pos (p t).1.1) (pos (move x z₀)) ≤ ((ρ + 2 * D : ℕ) : ℝ) := by
      intro t ht
      rcases lt_or_eq_of_le ht with hlt | hteq
      · obtain ⟨z, hzS, hzeq⟩ := hQ t hlt
        calc dist (pos (p t).1.1) (pos (move x z₀))
            = dist (pos (move x z)) (pos (move x z₀)) := by rw [hzeq]
          _ ≤ ‖z - z₀‖ := dist_move_le x z z₀
          _ = dist z₀ z := by rw [← dist_eq_norm, dist_comm]
          _ ≤ (ρ : ℝ) := hS z hzS
          _ ≤ ((ρ + 2 * D : ℕ) : ℝ) := by push_cast; linarith
      · rw [hteq]
        have h1D : (1 : ℝ) ≤ (D : ℝ) := by
          have : 1 ≤ D := by nlinarith
          exact_mod_cast this
        calc dist (pos (p m).1.1) (pos (move x z₀))
            ≤ dist (pos (p m).1.1) (pos (move x y)) +
              dist (pos (move x y)) (pos (move x z₀)) := dist_triangle _ _ _
          _ ≤ (D : ℝ) + ((ρ : ℝ) + 1) := add_le_add hdist_j (dist_exit_le hz₀ hS hy)
          _ ≤ ((ρ + 2 * D : ℕ) : ℝ) := by push_cast; linarith
    have htele : u i - u (p m) = ∑ t ∈ Finset.range m, (u (p t) - u (p (t + 1))) := by
      rw [telescope_sub (fun t => u (p t)) m, hp0]
    have hcs : (u i - u (p m)) ^ 2 ≤
        (m : ℝ) * ∑ t ∈ Finset.range m, (u (p t) - u (p (t + 1))) ^ 2 := by
      rw [htele]
      simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq' (Finset.range m)
        (fun t => u (p t) - u (p (t + 1)))
    have hsum_links : ∑ t ∈ Finset.range m, (u (p t) - u (p (t + 1))) ^ 2 ≤
        (κ₂ / α) * ∑ t ∈ Finset.range m,
          (P.energyAt r (T / r) θ base u (p t) + P.energyAt r (T / r) θ base u (p (t + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have htm : t < m := Finset.mem_range.mp ht
      exact link_strong P hp base hr hT hh2 hr2h hθ hs hR hwmin0 hwmin1 hwmin hD
        hz₀ hS hfine hflag hκ₁ hlinks_P (hQ t htm) (hstep t htm) u hα0 hα1 hαh
    have hsum_e1 : ∑ t ∈ Finset.range m, P.energyAt r (T / r) θ base u (p t) ≤
        P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) :=
      sum_range_le_nearEnergy P hr hθ hp base u (move x z₀) (ρ + 2 * D) m p
        (fun t₁ h1 t₂ h2 heq => hinj t₁ (le_of_lt h1) t₂ (le_of_lt h2) heq)
        (fun t ht => hnear_p t (le_of_lt ht))
    have hsum_e2 : ∑ t ∈ Finset.range m, P.energyAt r (T / r) θ base u (p (t + 1)) ≤
        P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) :=
      sum_range_le_nearEnergy P hr hθ hp base u (move x z₀) (ρ + 2 * D) m (fun t => p (t + 1))
        (fun t₁ h1 t₂ h2 heq => by
          have := hinj (t₁ + 1) h1 (t₂ + 1) h2 heq
          omega)
        (fun t ht => hnear_p (t + 1) ht)
    have hsum_e : ∑ t ∈ Finset.range m,
        (P.energyAt r (T / r) θ base u (p t) + P.energyAt r (T / r) θ base u (p (t + 1))) ≤
        2 * P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) := by
      rw [Finset.sum_add_distrib]
      linarith
    have hm_real : 2 * (m : ℝ) * κ₂ ≤ κ * ((ρ : ℝ) + 1) ^ (k + 1) := by
      have hκ₂_pos : 0 ≤ κ₂ := by
        dsimp [κ₂]
        exact div_nonneg (by linarith) hwmin0.le
      have h2ρ : (2 * (ρ : ℝ) + 1) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * ((ρ : ℝ) + 1) ^ (k + 1) := by
        have hbase : (2 * (ρ : ℝ) + 1) ^ (k + 1) ≤ (2 * ((ρ : ℝ) + 1)) ^ (k + 1) := by
          gcongr
          linarith
        rwa [mul_pow] at hbase
      have hm_r : (m : ℝ) ≤ (2 * (ρ : ℝ) + 1) ^ (k + 1) * (Fintype.card B : ℝ) := by
        exact_mod_cast hm_card
      have hm_r2 :
          (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) * ((ρ : ℝ) + 1) ^ (k + 1) * (Fintype.card B : ℝ) :=
        hm_r.trans (mul_le_mul_of_nonneg_right h2ρ (Nat.cast_nonneg _))
      have hκ_le : (2 : ℝ) ^ (k + 2) * (Fintype.card B : ℝ) * κ₂ ≤ κ := le_max_right _ _
      calc 2 * (m : ℝ) * κ₂
          ≤ 2 * ((2 : ℝ) ^ (k + 1) * ((ρ : ℝ) + 1) ^ (k + 1) * (Fintype.card B : ℝ)) * κ₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_r2 (by norm_num)) hκ₂_pos
        _ = ((2 : ℝ) ^ (k + 2) * (Fintype.card B : ℝ) * κ₂) * ((ρ : ℝ) + 1) ^ (k + 1) := by
            rw [pow_succ]; ring
        _ ≤ κ * ((ρ : ℝ) + 1) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hκ_le (by positivity)
    have hE_nonneg : 0 ≤ P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) :=
      nearEnergy_nonneg P hr hθ hp base u (move x z₀) (ρ + 2 * D)
    have hκ₂α_nonneg : 0 ≤ κ₂ / α := by
      dsimp [κ₂]
      exact div_nonneg (div_nonneg (by linarith) hwmin0.le) hα0.le
    calc (u i - u (p m)) ^ 2
        ≤ (m : ℝ) * ∑ t ∈ Finset.range m, (u (p t) - u (p (t + 1))) ^ 2 := hcs
      _ ≤ (m : ℝ) * ((κ₂ / α) * ∑ t ∈ Finset.range m,
            (P.energyAt r (T / r) θ base u (p t) + P.energyAt r (T / r) θ base u (p (t + 1)))) :=
          mul_le_mul_of_nonneg_left hsum_links (Nat.cast_nonneg m)
      _ ≤ (m : ℝ) * ((κ₂ / α) * (2 * P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_e hκ₂α_nonneg)
            (Nat.cast_nonneg m)
      _ = (2 * (m : ℝ) * κ₂) / α * P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) := by
          ring
      _ ≤ κ * ((ρ : ℝ) + 1) ^ (k + 1) / α *
            P.nearEnergy r (T / r) θ base u (move x z₀) (ρ + 2 * D) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_real hα0.le) hE_nonneg

end HeisenbergDyson.Torus.TorusRound
