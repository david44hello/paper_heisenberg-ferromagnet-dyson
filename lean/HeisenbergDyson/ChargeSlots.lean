-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.NetCharges
public import HeisenbergDyson.RangePairing
public import HeisenbergDyson.Oscillation
public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# The charge bound on a regular slice, for a coupling of finite range

On a slice whose blocked sites are regular in every coset chart, charges on the holes near the centre
have the charge bound for the Dirichlet form of all weighted pairs.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeRegular
  OAI.Heisenberg.RoutedFlow OAI.Heisenberg.SpatialFrame OAI.Heisenberg.Flow

namespace HeisenbergDyson

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)}

/-! ### Free nearest neighbors -/

/-- The nearest neighbors of a site. -/
private def nb (z : ZSite k) (p : Fin (k + 1) × Bool) : ZSite k :=
  Function.update z p.1 (z p.1 + if p.2 then 1 else -1)

private lemma nb_step (z : ZSite k) (p : Fin (k + 1) × Bool) : Step z (nb z p) := by
  refine ⟨p.1, ?_, fun i hi => by simp [nb, hi]⟩
  rcases p with ⟨j, _ | _⟩ <;> simp [nb]

private lemma nb_injective (z : ZSite k) : Function.Injective (nb z) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij
    cases b <;> cases c <;> simp [nb] at h1 ⊢
  · exfalso
    cases b <;> simp [nb, hij] at h1

/-- If fewer than `2 d` sites near `z` are blocked, then a nearest neighbor of `z` is free. -/
private lemma free_neighbor {Z : Set (ZSite k)} {M : ℕ} (hM : 1 ≤ M) {z : ZSite k}
    (h : ((ballFinset (k + 1) M z).filter (· ∈ Z)).card < 2 * (k + 1)) :
    ∃ z', Step z z' ∧ z' ∉ Z := by
  by_contra hno
  have hno' : ∀ y, Step z y → y ∈ Z := fun y hy => by
    by_contra hyZ
    exact hno ⟨y, hy, hyZ⟩
  have h1 : Finset.univ.image (nb z) ⊆ (ballFinset (k + 1) M z).filter (· ∈ Z) := by
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_filter.2 ⟨(mem_ballFinset ..).2 ((dist_le_iff_mem_ball ..).1 ?_),
      hno' _ (nb_step z p)⟩
    exact (step_dist_le_one (nb_step z p)).trans (by exact_mod_cast hM)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ (nb_injective z), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at h2
  omega

/-- Regularity with a larger radius of counting is stronger. -/
private lemma regular_mono {Z : Set (ZSite k)} {x : ZSite k} {R M M' : ℕ} {ν : ℝ} (hM : M ≤ M')
    (h : Regular Z x R M' ν) : Regular Z x R M ν := by
  refine ⟨fun z hz => (Finset.card_le_card ?_).trans_lt (h.1 z hz), h.2⟩
  refine Finset.filter_subset_filter _ fun y hy => ?_
  exact (mem_ballFinset ..).2 (ball_mono (by exact_mod_cast hM) z ((mem_ballFinset ..).1 hy))

/-! ### One value for each site -/

section Lattice

variable {B : Type} [Fintype B] [Nonempty B]

/-- The value at a hole and the largest value at the holes of the same site differ by at most the
energy of the pairs over the bonds of this site, if a nearest neighbor is free. -/
private lemma sub_value_sq (Λ F : Finset (ZSite k)) (H : Set (Slots (B := B) Λ))
    (Y : Slots (B := B) Λ → ℝ) (hframe : ∀ z ∈ F, ∀ w, Step z w → w ∈ Λ)
    (hY : ∀ j, j.1.val ∉ F → Y j = 0) (j : Slots (B := B) Λ) (hj : j ∈ H) {z' : ZSite k}
    (hs : Step j.1.val z') (hz' : z' ∉ blocked Λ H) :
    (Y j - SlotMaximum.value (available Λ H j.1.val) (extend Λ Y j.1.val)) ^ 2 ≤
      4 * ∑ y ∈ Λ, if Step j.1.val y then ∑ a ∈ available Λ H j.1.val, ∑ b ∈ available Λ H y,
        (extend Λ Y j.1.val a - extend Λ Y y b) ^ 2 else 0 := by
  let T : ZSite k → ℝ := fun y => ∑ a ∈ available Λ H j.1.val, ∑ b ∈ available Λ H y,
    (extend Λ Y j.1.val a - extend Λ Y y b) ^ 2
  have hT : ∀ y ∈ Λ, 0 ≤ if Step j.1.val y then T y else 0 := fun y _ => by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  by_cases hΛ : z' ∈ Λ
  · have hja : j.2 ∈ available Λ H j.1.val := (available_apply Λ H j.1 j.2).2 hj
    obtain ⟨a, ha, hea⟩ := SlotMaximum.attained ⟨_, hja⟩ (extend Λ Y j.1.val)
    obtain ⟨b, hb⟩ := available_unblocked Λ H z' hz'
    have key : ∀ c ∈ available Λ H j.1.val,
        (extend Λ Y j.1.val c - extend Λ Y z' b) ^ 2 ≤ T z' := fun c hc =>
      (Finset.single_le_sum (f := fun b => (extend Λ Y j.1.val c - extend Λ Y z' b) ^ 2)
        (fun _ _ => sq_nonneg _) hb).trans
      (Finset.single_le_sum (f := fun c => ∑ b ∈ available Λ H z',
        (extend Λ Y j.1.val c - extend Λ Y z' b) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hc)
    have hle : T z' ≤ ∑ y ∈ Λ, if Step j.1.val y then T y else 0 := by
      have h := Finset.single_le_sum hT hΛ
      rwa [ite_eq_left hs] at h
    have h1 := key _ hja
    have h2 := key _ ha
    rw [extend_apply] at h1
    rw [hea]
    change _ ≤ 4 * ∑ y ∈ Λ, if Step j.1.val y then T y else 0
    linarith [sq_nonneg ((Y j - extend Λ Y z' b) + (extend Λ Y j.1.val a - extend Λ Y z' b))]
  · have hF : j.1.val ∉ F := fun h => hΛ (hframe _ h _ hs)
    rw [hY j hF, SlotMaximum.zero_of_zero _ _ fun a _ => extend_supported Λ F Y hY _ hF a, sub_zero,
      zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg hT)

omit [Nonempty B] in
/-- The sum over the slots of the energy of the pairs over the bonds of their sites. -/
private lemma sum_slot_energy (Λ : Finset (ZSite k)) (T : ZSite k → ℝ) :
    ∑ j : Slots (B := B) Λ, 4 * T j.1.val = 4 * Fintype.card B * ∑ z ∈ Λ, T z := by
  rw [Pairing.sum_slots Λ (fun z _ => 4 * T z), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The energy of the charges for the lattice kernel. -/
private def charge (Λ : Finset (ZSite k)) (q : Slots (B := B) Λ → ℝ) : ℝ :=
  ∑ i, ∑ j, |q i| * |q j| * ((1 + (Nash.nd i.1.val j.1.val : ℝ)) ^ (k - 1))⁻¹

omit [Nonempty B] in
private lemma sum_sq_le_charge (Λ : Finset (ZSite k)) (q : Slots (B := B) Λ → ℝ) :
    ∑ j, q j ^ 2 ≤ charge Λ q := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.single_le_sum (f := fun j : Slots (B := B) Λ =>
    |q i| * |q j| * ((1 + (Nash.nd i.1.val j.1.val : ℝ)) ^ (k - 1))⁻¹)
    (fun j _ => by positivity) (Finset.mem_univ i)
  have h0 : Nash.nd i.1.val i.1.val = 0 := by simp [Nash.nd]
  simp only [h0, Nat.cast_zero, add_zero, one_pow, inv_one, mul_one, abs_mul_abs_self] at h
  rw [pow_two]
  exact h

/-- The charge bound with slots for the nearest neighbors of the lattice. -/
private lemma slot_charges (hk : 2 ≤ k) (B : Type) [Fintype B] [Nonempty B] :
    ∃ M : ℕ, ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ (Λ F : Finset (ZSite k)) (H : Set (Slots (B := B) Λ))
      (x : ZSite k) (R s : ℕ) (q Y : Slots (B := B) Λ → ℝ), R₀ ≤ R → 4 * s ≤ R →
      (s : ℝ) ^ (k - 1) ≤ (R : ℝ) ^ ((k : ℝ) - 1 - 1 / 50) → F ⊆ Λ →
      (∀ z ∈ F, ∀ w, Step z w → w ∈ Λ) → (∀ j, j.1.val ∉ F → Y j = 0) →
      (∀ j, q j ≠ 0 → j ∈ H ∧ dist j.1.val x ≤ s) →
      Regular (blocked Λ H) x R M (1 / (100 * (k + 1 : ℝ))) →
      (∑ j, q j * Y j) ^ 2 ≤
        K * frameEnergy Step Λ (available Λ H) (extend Λ Y) * charge Λ q := by
  obtain ⟨M, K, hK, R₀, hnet⟩ := Charges.net_charges hk
  refine ⟨max M 1, 2 * K + 8 * Fintype.card B, by positivity, R₀, ?_⟩
  intro Λ F H x R s q Y hR hs hsR hF hframe hY hq hreg
  have hvext : ∀ z, z ∉ F → ∀ c ∈ available Λ H z, extend Λ Y z c = 0 :=
    fun z hz c _ => extend_supported Λ F Y hY z hz c
  let g := SlotMaximum.test (available Λ H) (extend Λ Y) F hvext
  let S : ZSite k → ℝ := fun z => ∑ y ∈ Λ, if Step z y then
    ∑ a ∈ available Λ H z, ∑ b ∈ available Λ H y, (extend Λ Y z a - extend Λ Y y b) ^ 2 else 0
  set E := frameEnergy Step Λ (available Λ H) (extend Λ Y) with hE
  have hES : E = ∑ z ∈ Λ, S z := rfl
  have hE0 : 0 ≤ E := frameEnergy_nonneg _ _ _ _
  have hD0 : 0 ≤ charge Λ q :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  let J : Finset (Slots (B := B) Λ) := Finset.univ.filter fun j => q j ≠ 0
  have hJ : ∀ j ∈ J, j ∈ H ∧ j.1.val ∈ Ball (s : ℤ) x := fun j hj => by
    obtain ⟨h1, h2⟩ := hq j (Finset.mem_filter.1 hj).2
    exact ⟨h1, (dist_le_iff_mem_ball ..).1 (by rwa [dist_comm])⟩
  have henergy : Nash.energy (blocked Λ H) g ≤ E := by
    refine le_trans ?_ (finite_frame_energy (latticeGraph (blocked Λ H)ᶜ)
      (lattice_neighbor_finite (blocked Λ H)ᶜ) Step (fun _ _ h => h.1) Λ F hF
      (fun z hz w h => hframe z hz w h.1) (available Λ H) (extend Λ Y) hvext)
    apply Finset.sum_le_sum
    intro t _
    exact SlotMaximum.edge_energy _ _ (available_unblocked Λ H _ t.adj.2.1)
      (available_unblocked Λ H _ t.adj.2.2) _ _
  have h1 : (∑ j ∈ J, q j * g j.1.val) ^ 2 ≤ K * E * charge Λ q := by
    refine (hnet (blocked Λ H) (blocked_finite Λ H) x R s hR hs hsR
      (regular_mono (le_max_left M 1) hreg) _ J q (fun j => j.1.val)
      (fun j hj => ⟨(hJ j hj).2, hole_not_blocked Λ H j (hJ j hj).1⟩) g).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left henergy hK) ?_
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)
      (mul_nonneg hK hE0)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ J) fun j _ _ => by positivity).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      fun i _ _ => Finset.sum_nonneg fun j _ => by positivity
  have h2 : ∀ j ∈ J, (Y j - g j.1.val) ^ 2 ≤ 4 * S j.1.val := fun j hj => by
    obtain ⟨z', hz', hfree⟩ := free_neighbor (le_max_right M 1)
      (hreg.1 _ (ball_mono (by push_cast; omega) x (hJ j hj).2))
    exact sub_value_sq Λ F H Y hframe hY j (hJ j hj).1 hz' hfree
  have hS0 : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  have h3 : ∑ j ∈ J, (Y j - g j.1.val) ^ 2 ≤ 4 * Fintype.card B * E := by
    rw [hES, ← sum_slot_energy (B := B) Λ S]
    exact (Finset.sum_le_sum h2).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ J) fun j _ _ => mul_nonneg (by norm_num) (hS0 _))
  have h4 : (∑ j ∈ J, q j * (Y j - g j.1.val)) ^ 2 ≤
      charge Λ q * (4 * Fintype.card B * E) := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ h3
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hD0)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      fun _ _ _ => sq_nonneg _).trans (sum_sq_le_charge Λ q)
  have h5 : ∑ j, q j * Y j =
      ∑ j ∈ J, q j * g j.1.val + ∑ j ∈ J, q j * (Y j - g j.1.val) := by
    rw [← Finset.sum_add_distrib]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ J) (fun j hj => ?_)
      fun j _ => by ring
    have h : q j = 0 := by
      by_contra h
      exact (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
    rw [h, zero_mul]
  rw [h5]
  calc _ ≤ 2 * ((∑ j ∈ J, q j * g j.1.val) ^ 2 +
        (∑ j ∈ J, q j * (Y j - g j.1.val)) ^ 2) := add_sq_le
    _ ≤ 2 * (K * E * charge Λ q + charge Λ q * (4 * Fintype.card B * E)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h4) (by norm_num)
    _ = _ := by ring

end Lattice

/-! ### The slots of the cosets -/

section Cosets

variable (ch : Range.Charts C) {B : Type}

/-- The slots over the cosets are all slots, each once. -/
private lemma lift_bijective (Λ : Finset (ZSite k)) : Function.Bijective
    fun p : (γ : Fin ch.cosets) × Slots (B := B) (Range.part ch Λ γ) =>
      Range.lift ch Λ p.1 p.2 := by
  constructor
  · rintro ⟨γ, ⟨u, hu⟩, c⟩ ⟨γ', ⟨u', hu'⟩, c'⟩ h
    have h1 : ch.chart γ u = ch.chart γ' u' := congrArg (fun j => j.1.val) h
    have h2 : c = c' := congrArg Prod.snd h
    have h3 := ch.bijective.1 (a₁ := (γ, u)) (a₂ := (γ', u')) h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    subst h2
    rfl
  · rintro ⟨⟨y, hy⟩, c⟩
    obtain ⟨⟨γ, u⟩, hu⟩ := ch.bijective.2 y
    change ch.chart γ u = y at hu
    subst hu
    exact ⟨⟨γ, ⟨u, Finset.mem_preimage.mpr hy⟩, c⟩, rfl⟩

private lemma lift_injective (Λ : Finset (ZSite k)) (γ : Fin ch.cosets) :
    Function.Injective (Range.lift (B := B) ch Λ γ) := by
  intro i j h
  have h1 := (lift_bijective (B := B) ch Λ).1 (a₁ := ⟨γ, i⟩) (a₂ := ⟨γ, j⟩) h
  exact eq_of_heq (Sigma.mk.inj h1).2

private lemma near_lift (Λ : Finset (ZSite k)) (x : Fin ch.cosets → ZSite k) (R : ℝ)
    (γ : Fin ch.cosets) (j : Slots (B := B) (Range.part ch Λ γ)) :
    Range.NearCentre ch x R (Range.lift ch Λ γ j).1.val ↔ dist j.1.val (x γ) ≤ R := by
  constructor
  · rintro ⟨γ', u, h, hd⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ch.bijective.1 (a₁ := (γ', u)) (a₂ := (γ, j.1.val)) h)
    exact hd
  · exact fun h => ⟨γ, j.1.val, rfl, h⟩

/-- A nearest-neighbor step in a chart is a bond of the coupling. -/
private lemma step_support (γ : Fin ch.cosets) {z w : ZSite k} (h : Step z w) :
    ch.chart γ w - ch.chart γ z ∈ C.support := by
  obtain ⟨j, hj, hne⟩ := h
  rcases hj with hj | hj
  · have hw : w = z + Pi.single j 1 := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simp [hne i hi, hi]
    rw [hw]
    exact ch.step γ z j
  · have hz : z = w + Pi.single j 1 := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simp [hne i hi, hi]
    have h1 := ch.step γ w j
    rw [← hz, C.hJ_support, ← C.hJ_symm, neg_sub, ← C.hJ_support] at h1
    exact h1

variable [Fintype B]

private lemma sum_lift (Λ : Finset (ZSite k)) (f : Slots (B := B) Λ → ℝ) :
    ∑ j, f j = ∑ γ, ∑ j, f (Range.lift ch Λ γ j) := by
  rw [← (lift_bijective (B := B) ch Λ).sum_comp f, Fintype.sum_sigma]

private lemma sum_lift_le (Λ : Finset (ZSite k)) (f : Slots (B := B) Λ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (γ : Fin ch.cosets) : ∑ j, f (Range.lift ch Λ γ j) ≤ ∑ j, f j := by
  rw [sum_lift ch Λ f]
  exact Finset.single_le_sum (f := fun γ => ∑ j, f (Range.lift ch Λ γ j))
    (fun γ _ => Finset.sum_nonneg fun j _ => hf _) (Finset.mem_univ γ)

/-- If the ordered pairs `f e` are distinct and each is one of the pairs `(a i, b i)`, `i < q`, up
to the order, then each `i` occurs at most twice. -/
private lemma sum_two_to_one {E V : Type} [Fintype E] (f : E → V × V)
    (hf : Function.Injective f) (a b : ℕ → V) (J : E → ℕ) (q : ℕ) (hJ : ∀ e, J e < q)
    (hab : ∀ e, f e = (a (J e), b (J e)) ∨ f e = (b (J e), a (J e))) (T : ℕ → ℝ)
    (hT : ∀ i < q, 0 ≤ T i) : ∑ e, T (J e) ≤ 2 * ∑ i ∈ Finset.range q, T i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range q) (g := J)
    (fun e _ => Finset.mem_range.mpr (hJ e)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : ∑ e ∈ Finset.univ.filter (fun e => J e = i), T (J e) =
      (Finset.univ.filter (fun e => J e = i)).card * T i := by
    rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_const, nsmul_eq_mul]
  have h2 : (Finset.univ.filter (fun e => J e = i)).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn f (t := {(a i, b i), (b i, a i)}) ?_ hf.injOn).trans
      Finset.card_le_two
    intro e he
    have he' : J e = i := (Finset.mem_filter.mp he).2
    have h3 := hab e
    rw [he'] at h3
    simpa using h3
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (hT i (Finset.mem_range.mp hi))

/-- The energy of the nearest-neighbor pairs of one coset is at most a multiple of the form. -/
private lemma coset_frame_le (Λ : Finset (ZSite k)) (H : Set (Slots (B := B) Λ))
    (Y : Slots (B := B) Λ → ℝ) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ) (w₀ : ℝ)
    (hw₀ : 0 < w₀) (hc : Range.CoversCosets ch Λ a₀ b₀ w Q w₀) (γ : Fin ch.cosets) :
    frameEnergy Step (Range.part ch Λ γ) (available _ (Range.lift ch Λ γ ⁻¹' H))
      (extend _ fun j => Y (Range.lift ch Λ γ j)) ≤ 2 * w₀⁻¹ * Env.form a₀ b₀ w Q H Y := by
  choose J hJ hwJ hab using hc.cover γ
  let T : ℕ → ℝ := fun i => if a₀ i ∈ H ∧ b₀ i ∈ H then w i * (Y (a₀ i) - Y (b₀ i)) ^ 2 else 0
  have hT : ∀ i < Q, 0 ≤ T i := by
    intro i hi
    have := hc.nonneg i hi
    dsimp only [T]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ e : Edges (B := B) Step (Range.part ch Λ γ),
      (if e.val.1 ∈ Range.lift ch Λ γ ⁻¹' H ∧ e.val.2 ∈ Range.lift ch Λ γ ⁻¹' H then
        (Y (Range.lift ch Λ γ e.val.1) - Y (Range.lift ch Λ γ e.val.2)) ^ 2 else 0) ≤
        w₀⁻¹ * T (J e) := by
    intro e
    have h1 : ∀ r : ℝ, 0 ≤ r → r ≤ w₀⁻¹ * (w (J e) * r) := by
      intro r hr
      rw [← mul_assoc]
      apply le_mul_of_one_le_left hr
      rw [← inv_mul_cancel₀ hw₀.ne']
      exact mul_le_mul_of_nonneg_left (hwJ e) (inv_nonneg.mpr hw₀.le)
    simp only [Set.mem_preimage, T]
    rcases hab e with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
      split_ifs
      · exact h1 _ (sq_nonneg _)
      · simp
    · rw [h2, h3]
      by_cases h4 : Range.lift ch Λ γ e.val.1 ∈ H ∧ Range.lift ch Λ γ e.val.2 ∈ H
      · rw [ite_eq_left h4, ite_eq_left h4.symm, sub_sq_comm]
        exact h1 _ (sq_nonneg _)
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.symm, mul_zero]
  have hinj : Function.Injective fun e : Edges (B := B) Step (Range.part ch Λ γ) =>
      (Range.lift ch Λ γ e.val.1, Range.lift ch Λ γ e.val.2) := by
    intro e₁ e₂ h
    exact Subtype.ext (Prod.ext (lift_injective ch Λ γ (Prod.mk.inj h).1)
      (lift_injective ch Λ γ (Prod.mk.inj h).2))
  have h2 := sum_two_to_one _ hinj a₀ b₀ J Q hJ (fun e => by
    rcases hab e with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · left; rw [h2, h3]
    · right; rw [h2, h3]) T hT
  rw [frame_eq_pairs]
  calc _ ≤ ∑ e, w₀⁻¹ * T (J e) := Finset.sum_le_sum fun e _ => hterm e
    _ = w₀⁻¹ * ∑ e, T (J e) := by rw [← Finset.mul_sum]
    _ ≤ w₀⁻¹ * (2 * ∑ i ∈ Finset.range Q, T i) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hw₀.le)
    _ = _ := by unfold Env.form; ring

omit [Fintype B] in
/-- The lattice kernel in a chart is at most a multiple of the kernel of the lattice. -/
private lemma chart_kern (hk : 1 ≤ k) (γ : Fin ch.cosets) (u u' : ZSite k) :
    ((1 + (Nash.nd u u' : ℝ)) ^ (k - 1))⁻¹ ≤
      (ch.scale : ℝ) ^ (k - 1) * kern (ch.chart γ u) (ch.chart γ u') := by
  have hs : (1 : ℝ) ≤ ch.scale := by exact_mod_cast ch.one_le_scale
  have h1 : 1 + ‖ch.chart γ u - ch.chart γ u'‖ ≤ ch.scale * (1 + (Nash.nd u u' : ℝ)) := by
    have h := ch.chart_le γ u u'
    rw [← dist_eq_norm u u', Nash.dist_eq_nd] at h
    linarith
  have h2 : kern (ch.chart γ u) (ch.chart γ u') =
      ((1 + ‖ch.chart γ u - ch.chart γ u'‖) ^ (k - 1))⁻¹ := by
    rw [kern, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), Nat.cast_sub hk]
    congr 1
    push_cast
    ring
  have h3 := pow_le_pow_left₀ (by positivity) h1 (k - 1)
  rw [mul_pow] at h3
  rw [h2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact h3

/-- The energy of the charges of one coset is at most a multiple of the energy of all charges. -/
private lemma coset_charge_le (hk : 1 ≤ k) (Λ : Finset (ZSite k)) (q : Slots (B := B) Λ → ℝ)
    (γ : Fin ch.cosets) : charge _ (fun j => q (Range.lift ch Λ γ j)) ≤
      (ch.scale : ℝ) ^ (k - 1) * ∑ i, ∑ j, |q i| * |q j| * kern i.1.val j.1.val := by
  have hn : ∀ i j : Slots (B := B) Λ, 0 ≤ |q i| * |q j| * kern i.1.val j.1.val :=
    fun i j => mul_nonneg (by positivity) (kern_pos _ _).le
  calc _ ≤ ∑ i, ∑ j, (ch.scale : ℝ) ^ (k - 1) * (|q (Range.lift ch Λ γ i)| *
        |q (Range.lift ch Λ γ j)| * kern (Range.lift ch Λ γ i).1.val
          (Range.lift ch Λ γ j).1.val) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h := mul_le_mul_of_nonneg_left (chart_kern ch hk γ i.1.val j.1.val)
          (show 0 ≤ |q (Range.lift ch Λ γ i)| * |q (Range.lift ch Λ γ j)| by positivity)
        refine h.trans (le_of_eq ?_)
        rw [mul_left_comm]
        rfl
    _ = (ch.scale : ℝ) ^ (k - 1) * ∑ i, ∑ j, (|q (Range.lift ch Λ γ i)| *
        |q (Range.lift ch Λ γ j)| * kern (Range.lift ch Λ γ i).1.val
          (Range.lift ch Λ γ j).1.val) := by simp only [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum fun i _ => sum_lift_le ch Λ
          (fun j => |q (Range.lift ch Λ γ i)| * |q j| *
            kern (Range.lift ch Λ γ i).1.val j.1.val) (fun j => hn _ j) γ).trans ?_
        exact sum_lift_le ch Λ (fun i => ∑ j, |q i| * |q j| * kern i.1.val j.1.val)
          (fun i => Finset.sum_nonneg fun j _ => hn i j) γ

end Cosets

/-- The list that contains all pairs over the bonds contains the pairs of all cosets. -/
theorem CoversBonds.cosets (ch : Range.Charts C) {B : Type} [Fintype B] {Λ : Finset (ZSite k)}
    {a₀ b₀ : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {Q : ℕ} {w₀ : ℝ}
    (h : CoversBonds C Λ a₀ b₀ w Q w₀) : Range.CoversCosets ch Λ a₀ b₀ w Q w₀ :=
  ⟨h.nonneg, fun γ e => h.cover _ _ (step_support ch γ e.property)⟩

/-- **The charge bound on a regular slice.** -/
theorem chargeBound_of_regular (ch : Range.Charts C) (B : Type) [Fintype B] [Nonempty B] :
    ∃ M : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, ∀ (Λ F : Finset (ZSite k)) (H : Set (Slots (B := B) Λ))
      (x : Fin ch.cosets → ZSite k) (R s : ℕ) (a₀ b₀ : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ) (Q : ℕ)
      (w₀ : ℝ), 0 < w₀ → CoversBonds C Λ a₀ b₀ w Q w₀ → F ⊆ Λ →
      (∀ z ∈ F, ∀ u ∈ C.support, z + u ∈ Λ) → R₀ ≤ R → 4 * s ≤ R →
      (s : ℝ) ^ (k - 1) ≤ (R : ℝ) ^ ((k : ℝ) - 1 - 1 / 50) →
      (∀ γ, Regular (blocked (Range.part ch Λ γ) (Range.lift ch Λ γ ⁻¹' H)) (x γ) R M
        (1 / (100 * (k + 1 : ℝ)))) →
      ChargeBound (fun j : Slots (B := B) Λ => j.1.val) {j | j.1.val ∈ F}
        {j | j ∈ H ∧ Range.NearCentre ch x s j.1.val} (Env.form a₀ b₀ w Q H) (K * w₀⁻¹) := by
  have hk : 2 ≤ k := by have := C.hd; omega
  obtain ⟨M, K, hK, R₀, hslot⟩ := slot_charges hk B
  refine ⟨M, (ch.cosets : ℝ) ^ 2 * K * 2 * (ch.scale : ℝ) ^ (k - 1) + 1, by positivity, R₀, ?_⟩
  intro Λ F H x R s a₀ b₀ w Q w₀ hw₀ hc hF hframe hR hs hsR hreg q Y hq hY
  have hw : 0 ≤ w₀⁻¹ := inv_nonneg.2 hw₀.le
  set E := Env.form a₀ b₀ w Q H Y with hE
  set D := ∑ i, ∑ j, |q i| * |q j| * kern i.1.val j.1.val with hD
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i hi => by
    split_ifs
    · exact mul_nonneg (hc.nonneg i (Finset.mem_range.1 hi)) (sq_nonneg _)
    · exact le_rfl
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (kern_pos _ _).le
  let S : Fin ch.cosets → ℝ := fun γ => ∑ j, q (Range.lift ch Λ γ j) * Y (Range.lift ch Λ γ j)
  set A := K * (2 * w₀⁻¹ * E) * ((ch.scale : ℝ) ^ (k - 1) * D) with hA
  have hcoset : ∀ γ, S γ ^ 2 ≤ A := by
    intro γ
    refine (hslot (Range.part ch Λ γ) (Range.part ch F γ) (Range.lift ch Λ γ ⁻¹' H) (x γ) R s
      (fun j => q (Range.lift ch Λ γ j)) (fun j => Y (Range.lift ch Λ γ j)) hR hs hsR
      (fun u hu => Finset.mem_preimage.mpr (hF (Finset.mem_preimage.mp hu)))
      (fun z hz u hu => Finset.mem_preimage.mpr (by
        have := hframe _ (Finset.mem_preimage.mp hz) _ (step_support ch γ hu)
        rwa [add_sub_cancel] at this))
      (fun j hj => hY _ fun h => hj (Finset.mem_preimage.mpr h))
      (fun j hj => ⟨(hq _ hj).1, (near_lift ch Λ x s γ j).1 (hq _ hj).2⟩) (hreg γ)).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left
      (coset_frame_le ch Λ H Y a₀ b₀ w Q w₀ hw₀ (hc.cosets ch) γ) hK)
      (coset_charge_le ch (by omega) Λ q γ) ?_ (by positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [sum_lift ch Λ fun j => q j * Y j]
  calc (∑ γ, S γ) ^ 2 ≤ (ch.cosets : ℝ) * ∑ γ, S γ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := S)
    _ ≤ (ch.cosets : ℝ) * ∑ _γ : Fin ch.cosets, A :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hcoset γ) (Nat.cast_nonneg _)
    _ = (ch.cosets : ℝ) ^ 2 * K * 2 * (ch.scale : ℝ) ^ (k - 1) * (w₀⁻¹ * E * D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA]
        ring
    _ ≤ ((ch.cosets : ℝ) ^ 2 * K * 2 * (ch.scale : ℝ) ^ (k - 1) + 1) * (w₀⁻¹ * E * D) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end HeisenbergDyson
