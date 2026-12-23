-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SharpLeakage
public import OAI.MathematicalPhysics.Heisenberg.PeriodicReturnEstimate
public import OAI.MathematicalPhysics.Heisenberg.ClockTails

@[expose] public section

/-!
# The expected number of returns at the diffusive rate

The sharp loss of an exposed sweep, applied to the forward and to the backward half period, bounds
the expected number of returns to a set of at most `m` slots at one time by
`C (ρ + 2 ^ (- R) + s ^ (- (d + 1) / 2))`. The scheme of the sweeps is that of the coarse estimate.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast RealInnerProductSpace
open Filter Topology

namespace HeisenbergDyson.Sharp
@[reducible] local instance sharpDecEq (α : Type*) : DecidableEq α := Classical.decEq α
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.SpatialFrame
  OAI.Heisenberg.MeshPair OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular
open HeisenbergDyson.Numerics
variable {d : ℕ}

set_option maxHeartbeats 1600000 in
/-- The sharp loss for a scheme of rounds that is given by indices. -/
theorem indexed_sharp_leakage (hd : 2 ≤ d) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) :
    ∃ M : ℕ, ∃ C ≥ 0, ∃ R₀ : ℕ, ∀ (Λ F : Finset (Geometry.Site (d + 1))) (q : ℕ) [NeZero q]
      (edge : Fin q ≃ Edges (B := B) Step Λ)
      (a₀ b₀ : ℕ → Slots (B := B) Λ)
      (_ha₀ : ∀ j : Fin q, a₀ j = (edge j).val.1)
      (_hb₀ : ∀ j : Fin q, b₀ j = (edge j).val.2)
      (ε : ℝ), 0 < ε →
      ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → δ ≤ 2 →
      ∀ (T : Type) [Fintype T] (m Q : ℕ) [NeZero m]
        (s : Equiv.Perm T) (ι : Fin m ≃ T)
        (_hι : ∀ j, s (ι j) = ι (finRotate m j))
        (_hQ : 0 < Q) (_hqQ : q ≤ Q) (_hdiv : Q ∣ m)
        (a b : T → Slots (B := B) Λ)
        (_hab : ∀ j : Fin m, ∀ _hj : j.val % Q < q,
          a (ι j) = a₀ (j.val % Q) ∧ b (ι j) = b₀ (j.val % Q))
        (_hsite : ∀ j : Fin m, q ≤ j.val % Q → (a (ι j)).1.val = (b (ι j)).1.val)
        (p : T → ℝ) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
        (_hrate : ∀ j : Fin m, j.val % Q < q → p (ι j) = δ / 2)
        (P : Set (T × Slots (B := B) Λ)) (t : Fin m)
        (J : Finset (Slots (B := B) Λ))
        (f : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
        (n R : ℕ) (ρ : ℝ),
        J.card ≤ m₀ → 2 ≤ n → Schedule.cut t Q n ≤ m → 0 ≤ ρ →
        F ⊆ Λ → (∀ z ∈ F, ∀ w, Step z w → w ∈ Λ) →
        1 ≤ δ / 2 * n → 4 * (δ / 2 * n) ≤ R → R₀ ≤ R →
        (n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) ≤
          tau d (δ / 2 * n) →
        (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∧
          j.1.val ∈ F) →
        (∀ base j, j ∈ J → (f base).ofLp j = 1) →
        (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
        (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∩
          {j | j.1.val ∈ F} → (f base).ofLp j = 0) →
        (∀ (i : Fin n) (j : J), (∑ base, Exposure.layerMass s a b P p base *
          (if ¬Regular (blocked Λ (holeCut s (fun l => Equiv.swap (a l) (b l)) base P
              (ι (run t (Schedule.cut t Q i)))))
            j.val.1.val R M (1 / (100 * (d + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ) →
        (J.card : ℝ) - C * (ρ + ((n + 2 + R).choose R : ℝ) *
            (2 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * δ) ^ R + tau d (δ / 2 * n)) ≤
        ∑ base, Exposure.layerMass s a b P p base *
          (‖f base‖ ^ 2 - ‖exposedSweep s a b base P {v | v.1.val ∈ F} p
            (fun l => ι (run t l)) (Schedule.cut t Q n) (f base)‖ ^ 2) := by
  obtain ⟨M, C, hC, R₀, hflow⟩ := sharp_prefix_leakage (k := d) hd B m₀
  refine ⟨M, C, hC, R₀, ?_⟩
  intro Λ F q _ edge a₀ b₀ ha₀ hb₀ ε hε
  have hab₀ : ∀ j, j < q → a₀ j ≠ b₀ j := by
    intro j hj he
    apply edge_site_ne (edge ⟨j, hj⟩)
    have he' : (edge ⟨j, hj⟩).val.1 = (edge ⟨j, hj⟩).val.2 :=
      (ha₀ ⟨j, hj⟩).symm.trans (he.trans (hb₀ ⟨j, hj⟩))
    exact congrArg (fun z : Slots (B := B) Λ => z.1.val) he'
  filter_upwards [round_energy a₀ b₀ q hab₀ hε] with δ hδE
  intro hδ hδ2 T _ m Q _ s ι hι hQ hqQ hdiv a b hab hsite p hp hrate P t J f n R ρ hJm hn hhor hρ
    hF hframe hs1 hsR hR hnrem hJ hfJ hf hs hbad
  let r : ℕ → T := fun l => ι (run t l)
  let c : ℕ → ℕ := Schedule.cut t Q
  have hr : ∀ j, r (j + 1) = s (r j) := by intro j; simp only [r, run_succ, ← hι]
  have hc (i : ℕ) : c i + q ≤ c (i + 1) := by
    dsimp only [c]
    rw [cut_step]
    omega
  have hmod (i j : ℕ) (hj : j < q) : (run t (c i + j)).val % Q = j := by
    rw [cut_mod t hQ hdiv, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hqQ)]
  have ha : ∀ i j, j < q → a (r (c i + j)) = a₀ j := by
    intro i j hj
    have h := hab (run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.1
  have hb : ∀ i j, j < q → b (r (c i + j)) = b₀ j := by
    intro i j hj
    have h := hab (run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.2
  have hrate' : ∀ i j, j < q → p (r (c i + j)) = δ / 2 := by
    intro i j hj
    exact hrate _ (by rw [hmod i j hj]; exact hj)
  have hrem : 0 ≤ ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2 := by positivity
  apply hflow T Λ F s a b p hp P r c J f a₀ b₀ q n R edge (δ / 2) ρ
    (((n + 2 + R).choose R : ℝ) * (2 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * δ) ^ R)
    (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) hJm hn (by positivity) hrem hρ
    (by positivity) hr ha₀ hb₀ hF hframe hs1 hsR hR hnrem
    (by simpa only [r, run_zero] using hJ) hfJ hf (by simpa only [r, run_zero] using hs) hbad
  · intro i j
    have hcn : c i ≤ c n := by
      dsimp only [c, Schedule.cut]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _
    have hcu : c i ≤ (n + 1) * Q := by
      have hw := warm_le (Q := Q) t
      dsimp only [c, Schedule.cut]
      nlinarith [i.isLt]
    convert frame_indexed_localization s ι hι hQ hqQ hdiv Λ edge
      (fun j : Fin q => a₀ j) (fun j : Fin q => b₀ j) ha₀ hb₀ a b hab hsite
      P {v | v.1.val ∈ F} p hp δ hδ.le (fun j hj => by rw [hrate j hj]; ring_nf; exact le_refl δ)
      t (c i) (n + 1) R (hcn.trans hhor) hcu j.val (fun base => hJ base j.val j.property) using 1
  · intro h h1 h0 i
    have h := hδE hδ.le hδ2 T s a b r c hr hc ha hb p hp hrate' P {v | v.1.val ∈ F} h h1
      (by simpa only [r, run_zero, swap_classical] using h0) i
    simpa only [swap_classical, exposedSweep_classical, show 2 * (δ / 2) = δ by ring, add_assoc]
      using h

lemma tau_anti {k : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : tau k t ≤ tau k s :=
  Real.rpow_le_rpow_of_nonpos hs hst (by
    have : (0 : ℝ) ≤ (k + 1 : ℝ) / 2 := by positivity
    linarith)

lemma tau_quarter (k : ℕ) {s : ℝ} (hs : 0 < s) :
    tau k (s / 4) = 4 ^ ((k + 1 : ℝ) / 2) * tau k s := by
  rw [tau, tau, div_eq_mul_inv, Real.mul_rpow hs.le (by norm_num), Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_comm]

attribute [-instance] instDecidableEqFin
attribute [local irreducible] Pin.pinDensity LayeredExchange.layerWeight
  LayeredExchange.coinWiring Exposure.layerMass Exposure.layerHistory Cycle.MissingSet
  Return.HasHit Exposure.exposedSweep
open OAI.Heisenberg.Cycle OAI.Heisenberg.Bootstrap

set_option maxHeartbeats 1600000 in
/-- **The expected number of returns at the diffusive rate.** -/
theorem periodic_return_sharp (d : ℕ) (hd : 2 ≤ d) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) :
    ∃ M : ℕ, ∃ C ≥ 0, ∃ R₀ : ℕ, ∀ (s : ℝ) (R : ℕ) (ρ : ℝ), 4 ≤ s → 2 * s ≤ R → R₀ ≤ R → 0 ≤ ρ →
      8 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * Real.exp 1 * s ≤ R →
      ∀ (Λ F : Finset (Geometry.Site (d + 1))) (q : ℕ) [NeZero q]
        (edge : Fin q ≃ Edges (B := B) Step Λ)
        (a₀ b₀ : ℕ → Slots (B := B) Λ)
        (_ha₀ : ∀ j : Fin q, a₀ j = (edge j).val.1)
        (_hb₀ : ∀ j : Fin q, b₀ j = (edge j).val.2),
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (_hQ : 0 < Q) (_hqQ : q ≤ Q) (_hdiv : Q ∣ N + 1)
          (a b : Fin (N + 1) → Slots (B := B) Λ)
          (_hab : ∀ j : Fin (N + 1), j.val % Q < q →
            a j = a₀ (j.val % Q) ∧ b j = b₀ (j.val % Q))
          (_hsite : ∀ j : Fin (N + 1), q ≤ j.val % Q → (a j).1.val = (b j).1.val)
          (rates : Fin (N + 1) → ℝ) (_hp : ∀ j, 0 ≤ rates j ∧ rates j ≤ 1)
          (_hrate : ∀ j : Fin (N + 1), j.val % Q < q → rates j = δ / 2)
          (P : Set (Fin (N + 1) × Slots (B := B) Λ))
          (_hP : ∀ z, z.2.1.val ∉ F → z ∈ P)
          (t : Fin (N + 1)) (T : Finset P) (J : Finset (Slots (B := B) Λ)),
          T.image Subtype.val = Serial.targetsAt N t J → J.card ≤ m₀ →
          (∀ j ∈ J, j.1.val ∈ F) → (∀ j ∈ J, (t, j) ∈ P) →
          F ⊆ Λ → (∀ z ∈ F, ∀ w, Step z w → w ∈ Λ) →
          2 * (⌊s / δ⌋₊ + 1) * Q ≤ N + 1 →
          (∀ u x, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            (if ¬Regular (blocked Λ (holeCut (finRotate (N + 1))
                (fun i => Equiv.swap (a i) (b i)) c P u))
              x R M (1 / (100 * (d + 1 : ℝ))) then (1 : ℝ) else 0)) ≤ ρ) →
          (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            returnCount (layerHistory (finRotate (N + 1))
              (fun i => Equiv.swap (a i) (b i)) c) P T) ≤ C * (ρ + (1 / 2) ^ R + tau d s) := by
  obtain ⟨M, C, hC, R₀, hflow⟩ := indexed_sharp_leakage hd B m₀
  refine ⟨M, C * 4 ^ ((d + 1 : ℝ) / 2), by positivity, max R₀ 1, ?_⟩
  intro s R ρ hs4 hsR hR₀ hρ hR Λ F q _ edge a₀ b₀ ha₀ hb₀
  have hs : 0 < s := by linarith
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR₀
  have hτ : 0 < tau d s := tau_pos hs
  let ar : ℕ → Slots (B := B) Λ := fun j => a₀ (q - 1 - j)
  let br : ℕ → Slots (B := B) Λ := fun j => b₀ (q - 1 - j)
  let er : Fin q ≃ Edges (B := B) Step Λ := Fin.revPerm.trans edge
  have har (j : Fin q) : ar j = (er j).val.1 := by
    simpa [ar, er, Fin.rev, Nat.sub_sub, Nat.add_comm] using ha₀ j.rev
  have hbr (j : Fin q) : br j = (er j).val.2 := by
    simpa [br, er, Fin.rev, Nat.sub_sub, Nat.add_comm] using hb₀ j.rev
  let ε : ℝ := tau d s / (16 * s * ((Fintype.card (Slots (B := B) Λ) : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h1 : (0 : ℝ) < s / 2 := by positivity
  have h2 : (0 : ℝ) < s / (R + 2) := by positivity
  have h3 : (0 : ℝ) < tau d s / (16 * s * ((q : ℝ) ^ 2 + 1)) := by positivity
  have h4 : (0 : ℝ) < s / 4 := by positivity
  filter_upwards [hflow Λ F q edge a₀ b₀ ha₀ hb₀ ε hε,
    hflow Λ F q er ar br har hbr ε hε,
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 2)), eventually_le_nhds h1,
    eventually_le_nhds h2, eventually_le_nhds h3, eventually_le_nhds h4]
    with δ hforward hback hδ2 hδs hδR hsmall hδ4
  intro hδ N Q hQ hqQ hdiv a b hab hsite rates hrates hrate P hP t T J hTJ hJm hJF hJP hF hframe
    hroom hbad
  let : NeZero Q := ⟨hQ.ne'⟩
  let n := ⌊s / δ⌋₊
  have hnd : s / 2 ≤ δ * (n : ℝ) := (mesh_floor s δ hs hδ hδs).2.1
  have hdn : (n : ℝ) * δ ≤ s := by
    simpa only [mul_comm] using (mesh_floor s δ hs hδ hδs).2.2
  have hn2 : 2 ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ hδ]
    push_cast
    linarith
  have hs1 : 1 ≤ δ / 2 * (n : ℝ) := by linarith
  have hsR' : 4 * (δ / 2 * (n : ℝ)) ≤ R := by nlinarith
  have hτn : tau d s ≤ tau d (δ / 2 * n) := tau_anti (by linarith) (by nlinarith)
  have hτn' : tau d (δ / 2 * n) ≤ 4 ^ ((d + 1 : ℝ) / 2) * tau d s := by
    rw [← tau_quarter d hs]
    exact tau_anti h4 (by linarith)
  have htail : ((n + 2 + R).choose R : ℝ) *
      (2 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * δ) ^ R ≤ (1 / 2) ^ R := by
    apply Clocks.clock_tail (Nat.cast_nonneg _) hδ.le (by omega)
    have h := round_clock_bound s δ hs hδ R hδR
    have h' := mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ 4 * Real.exp 1 * ((4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) : ℝ))
    refine le_trans (le_of_eq ?_) (h'.trans (le_trans (le_of_eq ?_) hR))
    · dsimp only [n]; ring
    · ring
  have hremainder : (n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) ≤
      tau d (δ / 2 * n) := by
    have h := mesh_remainder (tau d s) s δ ε hτ hs hδ
      (Fintype.card (Slots (B := B) Λ)) q n 1 le_rfl hdn rfl hsmall
    push_cast at h
    linarith
  set loss : ℝ := C * 4 ^ ((d + 1 : ℝ) / 2) * (ρ + (1 / 2) ^ R + tau d s) with hloss
  have hpow4 : (1 : ℝ) ≤ 4 ^ ((d + 1 : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have harith : (J.card : ℝ) - loss ≤ (J.card : ℝ) - C * (ρ + ((n + 2 + R).choose R : ℝ) *
      (2 * (4 * (d + 1) * (Fintype.card B) ^ 2 : ℕ) * δ) ^ R + tau d (δ / 2 * n)) := by
    apply sub_le_sub_left
    rw [hloss, mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC
    have e1 : (0 : ℝ) ≤ (1 / 2) ^ R := by positivity
    have e2 : ρ ≤ 4 ^ ((d + 1 : ℝ) / 2) * ρ := le_mul_of_one_le_left hρ hpow4
    have e3 : (1 / 2 : ℝ) ^ R ≤ 4 ^ ((d + 1 : ℝ) / 2) * (1 / 2) ^ R :=
      le_mul_of_one_le_left e1 hpow4
    have e4 : 4 ^ ((d + 1 : ℝ) / 2) * (ρ + (1 / 2 : ℝ) ^ R + tau d s) =
        4 ^ ((d + 1 : ℝ) / 2) * ρ + 4 ^ ((d + 1 : ℝ) / 2) * (1 / 2 : ℝ) ^ R +
          4 ^ ((d + 1 : ℝ) / 2) * tau d s := by ring
    rw [e4]
    linarith
  have hc (u : Fin (N + 1)) : Schedule.cut u Q n ≤ (n + 1) * Q := by
    have hh := warm_le (Q := Q) u
    dsimp only [Schedule.cut]
    nlinarith
  have hroom' : Schedule.cut t Q n + Schedule.cut (reverseIndex q t) Q n ≤ N + 1 := by
    have hct := hc t
    have hcr := hc (reverseIndex q t)
    dsimp only [n] at hct hcr ⊢
    nlinarith
  have hret := period_return_two_ends N q a b rates hrates P {v | v.1.val ∈ F} hP t T J
    (by with_reducible convert hTJ using 1; congr! 20) hJF
    (Schedule.cut t Q n) (Schedule.cut (reverseIndex q t) Q n) hroom'
    ((J.card : ℝ) - loss) ((J.card : ℝ) - loss) ?_ ?_
  · have hfin : (J.card : ℝ) - ((J.card : ℝ) - loss + ((J.card : ℝ) - loss)) / 2 = loss := by ring
    rw [hfin] at hret
    with_reducible convert hret using 1
    congr! 20
  · intro f hf hfJ hfs
    apply harith.trans
    have hh := hforward hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)) (Equiv.refl _)
      (fun _ => rfl) hQ hqQ hdiv a b hab hsite rates hrates hrate P t J f n R ρ hJm hn2 (by omega)
      hρ hF hframe hs1 hsR' ((le_max_left _ _).trans hR₀) hremainder ?_ hfJ hf hfs ?_
    · convert hh using 1; first | rfl | (congr 2; first | rfl | exact Subsingleton.elim _ _)
    · intro c j hj
      refine ⟨?_, hJF j hj⟩
      exact fun h => Set.disjoint_left.mp (missing_disjoint_pins _ P) h (hJP j hj)
    · intro i j
      exact hbad _ _
  · intro f hf hfJ hfs
    apply harith.trans
    have hh := hback hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)).symm (reverseIndex q)
      (reverseIndex_next) hQ hqQ hdiv
      (a ∘ (finRotate (N + 1)).symm) (b ∘ (finRotate (N + 1)).symm) ?_ ?_
      (rates ∘ (finRotate (N + 1)).symm) (fun j => hrates _) ?_ P (reverseIndex q t) J f n R ρ
      hJm hn2 (by omega) hρ hF hframe hs1 hsR' ((le_max_left _ _).trans hR₀) hremainder
      ?_ hfJ hf ?_ ?_
    · convert hh using 1; first | rfl | (congr 2; first | rfl | exact Subsingleton.elim _ _)
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have hj' : q - 1 - j.val % Q < q := by omega
      have ht := hab ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; exact hj')
      simpa only [Function.comp_apply, hh, ar, br] using ht
    · intro j hj
      exact hsite _ (reverse_phase_completion hdiv (NeZero.pos q) hqQ j hj)
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      exact hrate _ (by rw [hh]; omega)
    · intro c j hj
      have ht : reverseIndex q (reverseIndex q t) = t := by
        exact sub_sub_cancel (q : Fin (N + 1)) t
      rw [ht]
      refine ⟨?_, hJF j hj⟩
      exact fun h => Set.disjoint_left.mp (missing_disjoint_pins _ P) h (hJP j hj)
    · have ht : reverseIndex q (reverseIndex q t) = t := by
        exact sub_sub_cancel (q : Fin (N + 1)) t
      simp only [ht, Function.comp_apply]
      convert hfs using 1
    · intro i j
      have he := regularity_reverse (finRotate (N + 1)) a b P rates
        (fun D : Set (Slots (B := B) Λ) =>
          ¬Regular (blocked Λ D) j.val.1.val R M (1 / (100 * (d + 1 : ℝ))))
        (reverseIndex q (run (reverseIndex q t) (Schedule.cut (reverseIndex q t) Q i.val)))
      have hx := hbad (reverseIndex q (run (reverseIndex q t)
        (Schedule.cut (reverseIndex q t) Q i.val))) j.val.1.val
      have hz := he.le.trans (show _ ≤ ρ from by convert hx using 1; congr! 20)
      simp only [Function.comp_apply]
      convert hz using 1; congr! 20

end HeisenbergDyson.Sharp
