-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ChargeSlots
public import HeisenbergDyson.RangeScheme
public import HeisenbergDyson.SharpReturns

@[expose] public section

/-!
# The expected number of returns for a coupling of finite range

The sharp loss of an exposed sweep, applied to the forward and to the backward half period, bounds
the expected number of returns to a set of at most `m₀` slots at one time.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast RealInnerProductSpace
open Filter Topology
open HeisenbergFerromagnet

namespace HeisenbergDyson.Range
open OAI OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.Schedule OAI.Heisenberg.SpatialFrame
  OAI.Heisenberg.MeshPair OAI.Heisenberg.Exposure OAI.Heisenberg.LatticeRegular
open HeisenbergDyson.Numerics

variable {k : ℕ}

/-! ### The list of pairs -/

section Pattern

variable {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
  {Λ : Finset (Geometry.Site (k + 1))} {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ}

/-- The two slots of a pair lie at different sites, since `J 0 = 0`. -/
private lemma BondPattern.ne (h : BondPattern C Λ a₀ b₀ w q w₀) (j : ℕ) (hj : j < q) :
    a₀ j ≠ b₀ j := by
  intro he
  have h1 := h.bond j hj
  rw [he, sub_self, C.hJ_support, C.hJ_zero] at h1
  exact lt_irrefl _ h1

/-- The reversed list has the same properties. -/
private lemma BondPattern.reverse (h : BondPattern C Λ a₀ b₀ w q w₀) :
    BondPattern C Λ (fun j => a₀ (q - 1 - j)) (fun j => b₀ (q - 1 - j)) (fun j => w (q - 1 - j))
      q w₀ := by
  refine ⟨⟨fun i hi => h.covers.nonneg _ (by omega), fun j j' hjj => ?_⟩,
    fun j hj => h.le_one _ (by omega), fun j hj => h.bond _ (by omega), fun x => ?_⟩
  · obtain ⟨i, hi, hw, hab⟩ := h.covers.cover j j' hjj
    have he : q - 1 - (q - 1 - i) = i := by omega
    exact ⟨q - 1 - i, by omega, by simpa only [he] using hw, by simpa only [he] using hab⟩
  · refine (Finset.card_le_card_of_injOn (fun j => q - 1 - j) ?_ ?_).trans (h.degree x)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have h1 : q - 1 - j < q := by
        have := Finset.mem_range.mp hj'.1
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hj'.2⟩
    · intro i hi j hj hij
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp only at hij
      omega

end Pattern

/-! ### The probability to leave a ball -/

section Escape

variable {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
  {Λ : Finset (Geometry.Site (k + 1))}

/-- The site in units of the range, so that one exchange moves a slot by at most one. -/
private def scaled (C : FiniteRangeCoupling (k + 1)) (x : Geometry.Site (k + 1)) :
    Fin (k + 1) → ℝ := ((C.range : ℝ) + 1)⁻¹ • fun i => (x i : ℝ)

private lemma dist_scaled (x y : Geometry.Site (k + 1)) :
    dist (scaled C x) (scaled C y) = ((C.range : ℝ) + 1)⁻¹ * dist x y := by
  have h : dist (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = dist x y := by
    simp only [dist_pi_def, nndist_dist, Int.dist_cast_real]
  rw [scaled, scaled, dist_smul₀, h, Real.norm_of_nonneg (by positivity)]

private lemma scaled_injective : Function.Injective (scaled (k := k) C) := by
  intro x y h
  have h1 := dist_scaled (C := C) x y
  rw [h, dist_self] at h1
  have h2 : ((C.range : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  exact dist_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left h2)

private lemma norm_le_range {v : Fin (k + 1) → ℤ} (h : v ∈ C.support) : ‖v‖ ≤ C.range := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have h1 : (v i).natAbs ≤ Finset.univ.sup fun j => (v j).natAbs :=
    Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j => (v j).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun v : Fin (k + 1) → ℤ => Finset.univ.sup fun j => (v j).natAbs) h
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

/-- Two sites of one bond have distance at most one in units of the range. -/
private lemma dist_scaled_bond {x y : Geometry.Site (k + 1)} (h : y - x ∈ C.support) :
    dist (scaled C y) (scaled C x) ≤ 1 := by
  have h1 : dist y x ≤ C.range := by rw [dist_eq_norm]; exact norm_le_range h
  rw [dist_scaled, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The bound for the number of pairs of the list at one site. -/
def siteDegree (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B] : ℕ :=
  Fintype.card B * (2 * C.support.card * Fintype.card B)

variable {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {q : ℕ} {w₀ : ℝ}

/-- The pairs of the list with an end over the point `x`. -/
private def pairsAt (C : FiniteRangeCoupling (k + 1)) (a₀ b₀ : ℕ → Slots (B := B) Λ) (q : ℕ)
    (x : Fin (k + 1) → ℝ) : Finset (Fin q) :=
  Finset.univ.filter fun e => scaled C (a₀ e).1.val = x ∨ scaled C (b₀ e).1.val = x

private lemma pairsAt_card (h : BondPattern C Λ a₀ b₀ w q w₀) (x : Fin (k + 1) → ℝ) :
    (pairsAt C a₀ b₀ q x).card ≤ siteDegree C B := by
  let S : Finset (Slots (B := B) Λ) := Finset.univ.filter fun v => scaled C v.1.val = x
  have hS : S.card ≤ Fintype.card B := by
    refine Finset.card_le_card_of_injOn (t := Finset.univ) (fun v => v.2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro u hu v hv huv
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact Prod.ext (Subtype.ext (scaled_injective (h1.trans h2.symm))) huv
  let U : Slots (B := B) Λ → Finset ℕ := fun v =>
    (Finset.range q).filter fun j => a₀ j = v ∨ b₀ j = v
  have h1 : (pairsAt C a₀ b₀ q x).card ≤ (S.biUnion U).card := by
    refine Finset.card_le_card_of_injOn (fun e : Fin q => e.val) ?_ Fin.val_injective.injOn
    intro e he
    rcases (Finset.mem_filter.mp he).2 with h2 | h2
    · exact Finset.mem_biUnion.mpr ⟨a₀ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨b₀ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, Or.inr rfl⟩⟩
  calc _ ≤ (S.biUnion U).card := h1
    _ ≤ S.card * (2 * C.support.card * Fintype.card B) :=
      Finset.card_biUnion_le_card_mul _ _ _ fun v _ => h.degree v
    _ ≤ _ := Nat.mul_le_mul_right _ hS

/-- The other end of a pair. -/
private def otherEnd (C : FiniteRangeCoupling (k + 1)) (a₀ b₀ : ℕ → Slots (B := B) Λ) (q : ℕ)
    (x : Fin (k + 1) → ℝ) (e : Fin q) : Fin (k + 1) → ℝ :=
  if scaled C (a₀ e).1.val = x then scaled C (b₀ e).1.val else scaled C (a₀ e).1.val

private lemma swap_scaled_dist (h : BondPattern C Λ a₀ b₀ w q w₀) (e : Fin q)
    (v : Slots (B := B) Λ) :
    dist (scaled C (Equiv.swap (a₀ e) (b₀ e) v).1.val) (scaled C v.1.val) ≤ 1 := by
  have h1 := dist_scaled_bond (h.bond e e.isLt)
  by_cases ha : v = a₀ e
  · subst ha
    rwa [Equiv.swap_apply_left]
  by_cases hb : v = b₀ e
  · subst hb
    rwa [Equiv.swap_apply_right, dist_comm]
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb, dist_self]
    exact zero_le_one

omit [Fintype B] in
private lemma swap_scaled_move (e : Fin q) (v : Slots (B := B) Λ)
    (hv : scaled C (Equiv.swap (a₀ e) (b₀ e) v).1.val ≠ scaled C v.1.val) :
    e ∈ pairsAt C a₀ b₀ q (scaled C v.1.val) ∧
      scaled C (Equiv.swap (a₀ e) (b₀ e) v).1.val = otherEnd C a₀ b₀ q (scaled C v.1.val) e := by
  by_cases ha : v = a₀ e
  · subst ha
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
    rw [Equiv.swap_apply_left, otherEnd, ite_eq_left rfl]
  by_cases hb : v = b₀ e
  · subst hb
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
    rw [Equiv.swap_apply_right] at hv ⊢
    rw [otherEnd, ite_eq_right hv]
  · exact absurd (by rw [Equiv.swap_apply_of_ne_of_ne ha hb]) hv

/-- A slot outside the balls of radius `R` around the common centre `u₀` of all cosets is far from
the site with the coordinates `u₀`. -/
private lemma far_of_not_near (ch : Charts C) {γ₀ : Fin ch.cosets} {u₀ y : Geometry.Site (k + 1)}
    {R r : ℕ} (hR : ch.scale * (1 + (C.range + 1) * r) ≤ R)
    (hy : ¬ NearCentre ch (fun _ => u₀) R y) :
    (r : ℝ) < dist (scaled C y) (scaled C (ch.chart γ₀ u₀)) := by
  obtain ⟨⟨γ, u⟩, hu⟩ := ch.bijective.2 y
  change ch.chart γ u = y at hu
  by_contra hr
  apply hy
  refine ⟨γ, u, hu, ?_⟩
  rw [not_lt, dist_scaled, inv_mul_le_iff₀ (by positivity), dist_eq_norm] at hr
  have h1 := ch.cross γ γ₀ u u₀
  rw [hu] at h1
  have h2 : (ch.scale : ℝ) * (1 + (C.range + 1) * r) ≤ R := by exact_mod_cast hR
  rw [dist_eq_norm]
  refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h2)
  linarith

/-- The averaged mass that leaves the balls of radius `R` is bounded by the probability of `r`
exchanges, where `r` is of the order of `R`. -/
lemma range_localization (ch : Charts C) [NeZero q] (hpat : BondPattern C Λ a₀ b₀ w q w₀)
    {T : Type} [Fintype T] {m Q : ℕ} [NeZero m] (s : Equiv.Perm T) (ι : Fin m ≃ T)
    (hι : ∀ j, s (ι j) = ι (finRotate m j)) (hQ : 0 < Q) (hqQ : q ≤ Q) (hdiv : Q ∣ m)
    (a b : T → Slots (B := B) Λ)
    (hab : ∀ j : Fin m, j.val % Q < q → a (ι j) = a₀ (j.val % Q) ∧ b (ι j) = b₀ (j.val % Q))
    (hsite : ∀ j : Fin m, q ≤ j.val % Q → (a (ι j)).1.val = (b (ι j)).1.val)
    (P : Set (T × Slots (B := B) Λ)) (I : Set (Slots (B := B) Λ)) (p : T → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hrate : ∀ j : Fin m, j.val % Q < q → 2 * p (ι j) ≤ δ)
    (t : Fin m) (n u R r : ℕ) (hn : n ≤ m) (hu : n ≤ u * Q)
    (hR : ch.scale * (1 + (C.range + 1) * r) ≤ R) (v : Slots (B := B) Λ) (γ₀ : Fin ch.cosets)
    (u₀ : Geometry.Site (k + 1)) (hu₀ : ch.chart γ₀ u₀ = v.1.val)
    (hv : ∀ base, v ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∩ I) :
    (∑ base, Exposure.layerMass s a b P p base *
      (∑ j, if ¬ NearCentre ch (fun _ => u₀) R j.1.val then
        prefixMatrix (fun l => exposedStep s a b base P I p (ι (run t l))) n j v else 0)) ≤
      ((u + 1 + r).choose r : ℝ) * (2 * (siteDegree C B : ℝ) * δ) ^ r := by
  have hmain := indexed_cyclic_localization s ι hι hQ hqQ hdiv
    (fun v : Slots (B := B) Λ => scaled C v.1.val) (pairsAt C a₀ b₀ q) (otherEnd C a₀ b₀ q)
    (siteDegree C B) (pairsAt_card hpat) (fun j => a₀ j) (fun j => b₀ j) a b hab
    (fun j hj => congrArg (scaled C) (hsite j hj)) (swap_scaled_dist hpat)
    (fun e v => swap_scaled_move e v) P I p hp δ hδ hrate t n u r hn hu v hv
  refine le_trans (Finset.sum_le_sum fun base _ => ?_) hmain
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
    (layerMass_nonneg s a b P p hp base)
  have h0 : 0 ≤ prefixMatrix (fun l => exposedStep s a b base P I p (ι (run t l))) n j v :=
    (prefix_substochastic _ _ fun l _ =>
      exposedStep_substochastic s a b base P I p hp (ι (run t l))).nonneg j v
  by_cases hj : NearCentre ch (fun _ => u₀) R j.1.val
  · rw [ite_eq_right (not_not.mpr hj)]
    split_ifs
    exacts [h0, le_rfl]
  · rw [ite_eq_left hj, ite_eq_left (by rw [← hu₀]; exact far_of_not_near ch hR hj)]

end Escape

/-- The tail of the number of exchanges, with a rate that beats a constant factor in the radius. -/
private lemma scaled_clock_tail {N D r R : ℕ} {G δ : ℝ} (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hr : 0 < r)
    (hR : R ≤ 2 * D * r)
    (h : 4 * Real.exp 1 * (G * 4 ^ D) * ((N + r : ℕ) : ℝ) * δ ≤ r) :
    ((N + r).choose r : ℝ) * (2 * G * δ) ^ r ≤ (1 / 2) ^ R := by
  have h1 := Clocks.clock_tail (N := N) (B := G * 4 ^ D) (by positivity) hδ hr h
  have h2 : (2 * (G * 4 ^ D) * δ) ^ r = (2 * G * δ) ^ r * 2 ^ (2 * D * r) := by
    rw [show 2 * (G * 4 ^ D) * δ = 2 * G * δ * 4 ^ D by ring, mul_pow, pow_mul, pow_mul]
    norm_num
  have h3 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (0 : ℝ) < 2 ^ (2 * D * r) := by positivity
  rw [h2, ← mul_assoc] at h1
  calc _ ≤ 1 / 2 ^ (2 * D * r) := by
        rw [le_div_iff₀ h4]
        exact h1.trans h3
    _ = (1 / 2 : ℝ) ^ (2 * D * r) := by rw [one_div_pow]
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hR

/-- In a half period of `s / δ` rounds the walk makes `R / D` exchanges with probability at most
`(1 / 2) ^ R`, if `R` is a large multiple of `s`. -/
lemma half_period_tail {D R : ℕ} {G s δ : ℝ} (hG : 0 ≤ G) (hD : 1 ≤ D) (hDR : D ≤ R)
    (hs : 0 < s) (hδ : 0 < δ) (hδr : δ ≤ s / ((R / D : ℕ) + 2))
    (hK : 16 * D * Real.exp 1 * (G * 4 ^ D) * s ≤ R) :
    ((⌊s / δ⌋₊ + 2 + R / D).choose (R / D) : ℝ) * (2 * G * δ) ^ (R / D) ≤ (1 / 2) ^ R := by
  have hr : 0 < R / D := Nat.div_pos hDR hD
  have hRr : R ≤ 2 * D * (R / D) := by
    have h1 : R < D * (R / D + 1) := Nat.lt_mul_div_succ R hD
    have h2 : D * 1 ≤ D * (R / D) := Nat.mul_le_mul_left D hr
    nlinarith
  apply scaled_clock_tail hG hδ.le hr hRr
  have h1 := mul_le_mul_of_nonneg_left (Bootstrap.round_clock_bound s δ hs hδ (R / D) hδr)
    (by positivity : 0 ≤ 4 * Real.exp 1 * (G * 4 ^ D))
  have h2 : (R : ℝ) ≤ 2 * D * (R / D : ℕ) := by exact_mod_cast hRr
  have h3 : (0 : ℝ) < 2 * D := by exact_mod_cast Nat.mul_pos two_pos hD
  have h4 : 2 * D * (4 * Real.exp 1 * (G * 4 ^ D) * (2 * s)) ≤ 2 * D * ((R / D : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) (hK.trans h2)
    ring
  have h5 := le_of_mul_le_mul_left h4 h3
  linarith

/-- A common factor `c ≥ 1` in front of all three errors. -/
private lemma error_le {L c ρ ζ ζ' τ τ' : ℝ} (hL : 0 ≤ L) (hc : 1 ≤ c) (hρ : 0 ≤ ρ) (hζ' : 0 ≤ ζ')
    (hζ : ζ ≤ ζ') (hτ : τ' ≤ c * τ) : L * (ρ + ζ + τ') ≤ L * c * (ρ + ζ' + τ) := by
  rw [mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ hL
  have h1 : ρ ≤ c * ρ := le_mul_of_one_le_left hρ hc
  have h2 : ζ' ≤ c * ζ' := le_mul_of_one_le_left hζ' hc
  rw [mul_add, mul_add]
  linarith

/-! ### The loss of one half period -/

set_option maxHeartbeats 1600000 in
/-- The sharp loss for a scheme of rounds that is given by indices. -/
private theorem indexed_range_leakage (hk : 2 ≤ k) {C : FiniteRangeCoupling (k + 1)}
    (ch : Charts C) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ L ≥ 0, ∃ R₀ : ℕ, ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
      (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (_hpat : BondPattern C Λ a₀ b₀ w q w₀)
      (ε : ℝ), 0 < ε →
      ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → δ ≤ 2 →
      ∀ (T : Type) [Fintype T] (m Q : ℕ) [NeZero m]
        (s : Equiv.Perm T) (ι : Fin m ≃ T)
        (_hι : ∀ j, s (ι j) = ι (finRotate m j))
        (_hQ : 0 < Q) (_hqQ : q ≤ Q) (_hdiv : Q ∣ m)
        (a b : T → Slots (B := B) Λ)
        (_hab : ∀ j : Fin m, j.val % Q < q →
          a (ι j) = a₀ (j.val % Q) ∧ b (ι j) = b₀ (j.val % Q))
        (_hsite : ∀ j : Fin m, q ≤ j.val % Q → (a (ι j)).1.val = (b (ι j)).1.val)
        (p : T → ℝ) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
        (_hrate : ∀ j : Fin m, j.val % Q < q → p (ι j) = δ * w (j.val % Q) / 2)
        (P : Set (T × Slots (B := B) Λ)) (t : Fin m)
        (J : Finset (Slots (B := B) Λ))
        (f : (T → Bool) → EuclideanSpace ℝ (Slots (B := B) Λ))
        (n R r : ℕ) (ρ : ℝ),
        J.card ≤ m₀ → 2 ≤ n → Schedule.cut t Q n ≤ m → 0 ≤ ρ →
        F ⊆ Λ → (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) →
        1 ≤ δ / 2 * n → 4 * (δ / 2 * n) ≤ R → R₀ ≤ R →
        ch.scale * (1 + (C.range + 1) * r) ≤ R →
        (n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) ≤
          tau k (δ / 2 * n) →
        (∀ base j, j ∈ J → j ∈ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∧
          j.1.val ∈ F) →
        (∀ base j, j ∈ J → (f base).ofLp j = 1) →
        (∀ base j, 0 ≤ (f base).ofLp j ∧ (f base).ofLp j ≤ 1) →
        (∀ base j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) base P (ι t) ∩
          {j | j.1.val ∈ F} → (f base).ofLp j = 0) →
        (∀ (i : Fin n) x, (∑ base, Exposure.layerMass s a b P p base *
          (if ¬ RegularSlice ch Λ (holeCut s (fun l => Equiv.swap (a l) (b l)) base P
              (ι (run t (Schedule.cut t Q i)))) x R M then (1 : ℝ) else 0)) ≤ ρ) →
        (J.card : ℝ) - L * (ρ + ((n + 2 + r).choose r : ℝ) *
            (2 * (siteDegree C B : ℝ) * δ) ^ r + tau k (δ / 2 * n)) ≤
        ∑ base, Exposure.layerMass s a b P p base *
          (‖f base‖ ^ 2 - ‖exposedSweep s a b base P {v | v.1.val ∈ F} p
            (fun l => ι (run t l)) (Schedule.cut t Q n) (f base)‖ ^ 2) := by
  obtain ⟨M, L, hL, R₀, hflow⟩ := range_prefix_leakage ch hk B m₀ w₀ hw₀
  refine ⟨M, L, hL, R₀, ?_⟩
  intro Λ F q _ a₀ b₀ w hpat ε hε
  filter_upwards [Weighted.weighted_round_energy a₀ b₀ q w hpat.ne
    (fun j hj => ⟨hpat.covers.nonneg j hj, hpat.le_one j hj⟩) hε] with δ hδE
  intro hδ hδ2 T _ m Q _ s ι hι hQ hqQ hdiv a b hab hsite p hp hrate P t J f n R r ρ hJm hn hhor hρ
    hF hframe hs1 hsR hR hRr hnrem hJ hfJ hf hs hbad
  let l : ℕ → T := fun i => ι (run t i)
  let c : ℕ → ℕ := Schedule.cut t Q
  have hr : ∀ j, l (j + 1) = s (l j) := by intro j; simp only [l, run_succ, ← hι]
  have hc (i : ℕ) : c i + q ≤ c (i + 1) := by
    dsimp only [c]
    rw [cut_step]
    omega
  have hmod (i j : ℕ) (hj : j < q) : (run t (c i + j)).val % Q = j := by
    rw [cut_mod t hQ hdiv, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hqQ)]
  have ha : ∀ i j, j < q → a (l (c i + j)) = a₀ j := by
    intro i j hj
    have h := hab (run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.1
  have hb : ∀ i j, j < q → b (l (c i + j)) = b₀ j := by
    intro i j hj
    have h := hab (run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h.2
  have hrate' : ∀ i j, j < q → p (l (c i + j)) = δ * w j / 2 := by
    intro i j hj
    have h := hrate (run t (c i + j)) (by rw [hmod i j hj]; exact hj)
    simpa only [hmod i j hj] using h
  have hrate2 : ∀ j : Fin m, j.val % Q < q → 2 * p (ι j) ≤ δ := by
    intro j hj
    rw [hrate j hj]
    have := mul_le_mul_of_nonneg_left (hpat.le_one _ hj) hδ.le
    linarith
  -- the centre of all cosets is the coordinate of the site of the slot in its own coset
  choose cen hcen using fun y : Geometry.Site (k + 1) => ch.bijective.2 y
  have hrem : 0 ≤ ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2 := by positivity
  apply hflow T Λ F s a b p hp P l c J (fun j _ => (cen j.1.val).2) f a₀ b₀ w q n R (δ / 2) ρ
    (((n + 2 + r).choose r : ℝ) * (2 * (siteDegree C B : ℝ) * δ) ^ r)
    (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) hJm hn (by positivity) hrem hρ
    (by positivity) hr (hpat.covers.cosets ch) hF hframe hs1 hsR hR hnrem
    (by simpa only [l, run_zero] using hJ) hfJ hf (by simpa only [l, run_zero] using hs)
    (fun i j => by
      have h := hbad i fun _ => (cen j.val.1.val).2
      unfold RegularSlice at h
      convert h)
  · intro i j
    have hcn : c i ≤ c n := by
      dsimp only [c, Schedule.cut]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _
    have hcu : c i ≤ (n + 1) * Q := by
      have hw := warm_le (Q := Q) t
      dsimp only [c, Schedule.cut]
      nlinarith [i.isLt]
    exact range_localization ch hpat s ι hι hQ hqQ hdiv a b hab hsite
      P {v | v.1.val ∈ F} p hp δ hδ.le hrate2 t (c i) (n + 1) R r (hcn.trans hhor) hcu hRr j.val
      (cen j.val.1.val).1 (cen j.val.1.val).2 (hcen j.val.1.val)
      (fun base => hJ base j.val j.property)
  · intro h h1 h0 i
    have h := hδE hδ.le hδ2 T s a b l c hr hc ha hb p hp hrate' P {v | v.1.val ∈ F} h h1
      (by simpa only [l, run_zero, swap_classical] using h0) i
    simpa only [swap_classical, exposedSweep_classical, show 2 * (δ / 2) = δ by ring, add_assoc]
      using h

attribute [local irreducible] Pin.pinDensity LayeredExchange.layerWeight
  LayeredExchange.coinWiring Exposure.layerMass Exposure.layerHistory Cycle.MissingSet
  Return.HasHit Exposure.exposedSweep

set_option maxHeartbeats 1600000 in
/-- **The expected number of returns for a coupling of finite range.** The mean number of returns to
at most `m₀` slots of one time is at most `L * (ρ + 2 ^ (- R) + s ^ (- (k + 1) / 2))`, where `ρ` bounds
the probability of an irregular slice. -/
theorem range_periodic_return (hk : 2 ≤ k) {C : FiniteRangeCoupling (k + 1)} (ch : Charts C)
    (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ M : ℕ, ∃ L ≥ 0, ∃ R₀ : ℕ, ∃ K₀ : ℝ, ∀ (s : ℝ) (R : ℕ) (ρ : ℝ), 4 ≤ s → K₀ * s ≤ R → R₀ ≤ R →
      0 ≤ ρ → ∀ (Λ F : Finset (Geometry.Site (k + 1))) (q : ℕ) [NeZero q]
        (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ), BondPattern C Λ a₀ b₀ w q w₀ →
        ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ →
        ∀ (N Q : ℕ) (a b : Fin (N + 1) → Slots (B := B) Λ) (rates : Fin (N + 1) → ℝ),
          Scheme C Λ F q a₀ b₀ w s δ N Q a b rates →
          ∀ P : Set (Fin (N + 1) × Slots (B := B) Λ), (∀ z, z.2.1.val ∉ F → z ∈ P) →
          ∀ (t : Fin (N + 1)) (T : Finset P) (J : Finset (Slots (B := B) Λ)),
          T.image Subtype.val = Serial.targetsAt N t J → J.card ≤ m₀ →
          (∀ j ∈ J, j.1.val ∈ F) → (∀ j ∈ J, (t, j) ∈ P) →
          (∀ u x, (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            (if ¬ RegularSlice ch Λ (holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i))
              c P u) x R M then (1 : ℝ) else 0)) ≤ ρ) →
          (∑ c, Exposure.layerMass (finRotate (N + 1)) a b P rates c *
            returnCount (layerHistory (finRotate (N + 1))
              (fun i => Equiv.swap (a i) (b i)) c) P T) ≤ L * (ρ + (1 / 2) ^ R + tau k s) := by
  obtain ⟨M, L, hL, R₁, hflow⟩ := indexed_range_leakage hk ch B m₀ w₀ hw₀
  let D : ℕ := ch.scale * (C.range + 2)
  let G : ℝ := siteDegree C B
  have hD : 1 ≤ D := Nat.mul_pos ch.one_le_scale (by omega)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  refine ⟨M, L * 4 ^ ((k + 1 : ℝ) / 2), by positivity, max R₁ D,
    2 + 16 * D * Real.exp 1 * (G * 4 ^ D), ?_⟩
  intro s R ρ hs4 hKR hR₀ hρ Λ F q _ a₀ b₀ w hpat
  have hs : 0 < s := by linarith
  have hDR : D ≤ R := (le_max_right _ _).trans hR₀
  have hK : 0 ≤ 16 * D * Real.exp 1 * (G * 4 ^ D) * s := by positivity
  have hsR : 2 * s ≤ R := by linarith
  -- the number of exchanges that a walk needs to leave the ball of radius `R`
  let r : ℕ := R / D
  have hrR : ch.scale * (1 + (C.range + 1) * r) ≤ R := by
    have h1 : D * r ≤ R := Nat.mul_div_le R D
    have h2 : 0 < r := Nat.div_pos hDR hD
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hτ : 0 < tau k s := tau_pos hs
  let ε : ℝ := tau k s / (16 * s * ((Fintype.card (Slots (B := B) Λ) : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h1 : (0 : ℝ) < s / 2 := by positivity
  have h2 : (0 : ℝ) < s / (r + 2) := by positivity
  have h3 : (0 : ℝ) < tau k s / (16 * s * ((q : ℝ) ^ 2 + 1)) := by positivity
  have h4 : (0 : ℝ) < s / 4 := by positivity
  filter_upwards [hflow Λ F q a₀ b₀ w hpat ε hε, hflow Λ F q _ _ _ hpat.reverse ε hε,
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 2)), eventually_le_nhds h1,
    eventually_le_nhds h2, eventually_le_nhds h3, eventually_le_nhds h4]
    with δ hforward hback hδ2 hδs hδr hsmall hδ4
  intro hδ N Q a b rates hS P hP t T J hTJ hJm hJF hJP hbad
  obtain ⟨hQ, hqQ, hdiv, hab, hsite, hrates, hrate, hF, hframe, hroom⟩ := hS
  let : NeZero Q := ⟨hQ.ne'⟩
  let n := ⌊s / δ⌋₊
  have hnd : s / 2 ≤ δ * (n : ℝ) := (Bootstrap.mesh_floor s δ hs hδ hδs).2.1
  have hdn : (n : ℝ) * δ ≤ s := by
    simpa only [mul_comm] using (Bootstrap.mesh_floor s δ hs hδ hδs).2.2
  have hn2 : 2 ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ hδ]
    push_cast
    linarith
  have hs1 : 1 ≤ δ / 2 * (n : ℝ) := by linarith
  have hsR' : 4 * (δ / 2 * (n : ℝ)) ≤ R := by nlinarith
  have hτn : tau k s ≤ tau k (δ / 2 * n) := Sharp.tau_anti (by linarith) (by nlinarith)
  have hτn' : tau k (δ / 2 * n) ≤ 4 ^ ((k + 1 : ℝ) / 2) * tau k s := by
    rw [← Sharp.tau_quarter k hs]
    exact Sharp.tau_anti h4 (by linarith)
  have hremainder : (n : ℝ) * (ε * δ * Fintype.card (Slots (B := B) Λ) + δ ^ 2 * q ^ 2) ≤
      tau k (δ / 2 * n) := by
    have h := Bootstrap.mesh_remainder (tau k s) s δ ε hτ hs hδ
      (Fintype.card (Slots (B := B) Λ)) q n 1 le_rfl hdn rfl hsmall
    push_cast at h
    linarith
  set loss : ℝ := L * 4 ^ ((k + 1 : ℝ) / 2) * (ρ + (1 / 2) ^ R + tau k s) with hloss
  have harith : (J.card : ℝ) - loss ≤ (J.card : ℝ) - L * (ρ + ((n + 2 + r).choose r : ℝ) *
      (2 * (siteDegree C B : ℝ) * δ) ^ r + tau k (δ / 2 * n)) :=
    sub_le_sub_left (error_le hL (Real.one_le_rpow (by norm_num) (by positivity)) hρ (by positivity)
      (half_period_tail hG hD hDR hs hδ hδr (by linarith)) hτn') _
  have hc (u : Fin (N + 1)) : Schedule.cut u Q n ≤ (n + 1) * Q := by
    have hh := warm_le (Q := Q) u
    dsimp only [Schedule.cut]
    nlinarith
  have hroom' : Schedule.cut t Q n + Schedule.cut (reverseIndex q t) Q n ≤ N + 1 := by
    have hct := hc t
    have hcr := hc (reverseIndex q t)
    dsimp only [n] at hct hcr ⊢
    nlinarith
  have hinv : reverseIndex q (reverseIndex q t) = t := sub_sub_cancel (q : Fin (N + 1)) t
  have hhole : ∀ c, ∀ j ∈ J,
      j ∈ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t :=
    fun c j hj h => Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) h (hJP j hj)
  have hret := period_return_two_ends N q a b rates hrates P {v | v.1.val ∈ F} hP t T J
    (by convert hTJ) hJF
    (Schedule.cut t Q n) (Schedule.cut (reverseIndex q t) Q n) hroom'
    ((J.card : ℝ) - loss) ((J.card : ℝ) - loss) ?_ ?_
  · have hfin : (J.card : ℝ) - ((J.card : ℝ) - loss + ((J.card : ℝ) - loss)) / 2 = loss := by ring
    rw [hfin] at hret
    exact hret
  · intro f hf hfJ hfs
    apply harith.trans
    have hh := hforward hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)) (Equiv.refl _)
      (fun _ => rfl) hQ hqQ hdiv a b hab hsite rates hrates hrate P t J f n R r ρ hJm hn2 (by omega)
      hρ hF hframe hs1 hsR' ((le_max_left _ _).trans hR₀) hrR hremainder
      (fun c j hj => ⟨hhole c j hj, hJF j hj⟩) hfJ hf hfs
      (fun i x => by convert hbad _ x)
    convert hh using 1
    congr!
  · intro f hf hfJ hfs
    apply harith.trans
    have hh := hback hδ hδ2 (Fin (N + 1)) (N + 1) Q (finRotate (N + 1)).symm (reverseIndex q)
      (reverseIndex_next) hQ hqQ hdiv
      (a ∘ (finRotate (N + 1)).symm) (b ∘ (finRotate (N + 1)).symm) ?_ ?_
      (rates ∘ (finRotate (N + 1)).symm) (fun j => hrates _) ?_ P (reverseIndex q t) J f n R r ρ
      hJm hn2 (by omega) hρ hF hframe hs1 hsR' ((le_max_left _ _).trans hR₀) hrR hremainder
      ?_ hfJ hf ?_ ?_
    · convert hh using 1
      congr!
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have hj' : q - 1 - j.val % Q < q := by omega
      have ht := hab ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; exact hj')
      simpa only [Function.comp_apply, hh] using ht
    · intro j hj
      exact hsite _ (reverse_phase_completion hdiv (NeZero.pos q) hqQ j hj)
    · intro j hj
      have hh := reverse_phase_spatial hdiv (NeZero.pos q) hqQ j hj
      have ht := hrate ((finRotate (N + 1)).symm (reverseIndex q j)) (by rw [hh]; omega)
      simpa only [Function.comp_apply, hh] using ht
    · intro c j hj
      rw [hinv]
      exact ⟨fun h => Set.disjoint_left.mp (Cycle.missing_disjoint_pins _ P) h (hJP j hj), hJF j hj⟩
    · simp only [hinv, Function.comp_apply]
      exact hfs
    · intro i x
      have he := regularity_reverse (finRotate (N + 1)) a b P rates
        (fun H : Set (Slots (B := B) Λ) => ¬ RegularSlice ch Λ H x R M)
        (reverseIndex q (run (reverseIndex q t) (Schedule.cut (reverseIndex q t) Q i.val)))
      have hx := hbad (reverseIndex q (run (reverseIndex q t)
        (Schedule.cut (reverseIndex q t) Q i.val))) x
      have hz := he.le.trans (show _ ≤ ρ from by convert hx)
      simp only [Function.comp_apply]
      convert hz

end HeisenbergDyson.Range
