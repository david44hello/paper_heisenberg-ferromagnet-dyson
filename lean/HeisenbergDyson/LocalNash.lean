-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OAI.MathematicalPhysics.Heisenberg.FlowCongestion

@[expose] public section

/-!
# A local Nash inequality on the lattice with finitely many sites removed

Unit flows with the sharp decay `(1 + h) ^ (1 - d)` exist at every site whose neighborhood misses
fewer than `2 d` sites. Pairing a function with these flows and splitting them at the radius
`(‖g‖₁ / ‖g‖₂) ^ (2 / d)` gives the Nash inequality at the sharp power.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.RoutedFlow OAI.Heisenberg.Flow

namespace HeisenbergDyson.Nash

variable {k : ℕ}

/-! ### Counting lattice sites by distance -/

/-- The supremum distance as a natural number. -/
def nd (x y : ZSite k) : ℕ := Finset.univ.sup fun j => (x j - y j).natAbs

lemma nd_le_iff (x y : ZSite k) (r : ℕ) : nd x y ≤ r ↔ ∀ j, (x j - y j).natAbs ≤ r := by
  simp [nd, Finset.sup_le_iff]

lemma nd_comm (x y : ZSite k) : nd x y = nd y x := by
  unfold nd
  congr 1
  funext j
  omega

lemma mem_ball_iff (x y : ZSite k) (r : ℕ) : x ∈ ballFinset (k + 1) r y ↔ nd x y ≤ r := by
  rw [mem_ballFinset, nd_le_iff]
  apply forall_congr'
  intro j
  rw [Int.abs_eq_natAbs]
  exact Int.ofNat_le

lemma dist_eq_nd (x y : ZSite k) : dist x y = (nd x y : ℝ) := by
  have h (j : Fin (k + 1)) : dist (x j) (y j) = ((x j - y j).natAbs : ℝ) := by
    rw [Int.dist_eq, Nat.cast_natAbs]
    push_cast
    rfl
  apply le_antisymm
  · rw [dist_pi_le_iff (Nat.cast_nonneg _)]
    intro j
    rw [h]
    exact_mod_cast Finset.le_sup (f := fun j => (x j - y j).natAbs) (Finset.mem_univ j)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j : Fin (k + 1) => (x j - y j).natAbs)
    rw [nd, hj, ← h]
    exact dist_le_pi_dist x y j

lemma pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * (a - b) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have h2 : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left ih ha
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)
    push_cast
    calc _ ≤ a * ((n + 1) * (a - b) * a ^ n) + (a - b) * a ^ (n + 1) := add_le_add h3 h4
      _ = _ := by ring

/-- At most `2 (k + 1) (2 h + 1) ^ k` sites lie at distance `h`. -/
lemma shell_card (y : ZSite k) (X : Finset (ZSite k)) (h : ℕ) :
    ((X.filter fun x => nd x y = h).card : ℝ) ≤ 2 * (k + 1) * (2 * h + 1) ^ k := by
  rcases h with _ | h
  · have h1 : X.filter (fun x => nd x y = 0) ⊆ ballFinset (k + 1) 0 y := by
      intro x hx
      exact (mem_ball_iff x y 0).mpr (Finset.mem_filter.mp hx).2.le
    have h2 := Finset.card_le_card h1
    rw [ballFinset_card] at h2
    have h3 : ((X.filter fun x => nd x y = 0).card : ℝ) ≤ 1 := by
      have : (2 * 0 + 1) ^ (k + 1) = 1 := by simp
      rw [this] at h2
      exact_mod_cast h2
    refine h3.trans ?_
    simp
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have h1 : X.filter (fun x => nd x y = h + 1) ⊆
        ballFinset (k + 1) (h + 1) y \ ballFinset (k + 1) h y := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_sdiff, mem_ball_iff, mem_ball_iff, hx']
      omega
    have hsub : ballFinset (k + 1) h y ⊆ ballFinset (k + 1) (h + 1) y := by
      intro x hx
      rw [mem_ball_iff] at hx ⊢
      omega
    have h2 := Finset.card_le_card h1
    rw [Finset.card_sdiff_of_subset hsub, ballFinset_card, ballFinset_card] at h2
    have h3 : ((X.filter fun x => nd x y = h + 1).card : ℝ) ≤
        (2 * ((h + 1 : ℕ) : ℝ) + 1) ^ (k + 1) - (2 * (h : ℝ) + 1) ^ (k + 1) := by
      have hle : (2 * h + 1) ^ (k + 1) ≤ (2 * (h + 1) + 1) ^ (k + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have := (Nat.cast_le (α := ℝ)).mpr h2
      rw [Nat.cast_sub hle] at this
      push_cast at this ⊢
      exact this
    refine h3.trans ((pow_sub_pow_le (by positivity) (by push_cast; linarith) k).trans ?_)
    apply le_of_eq
    push_cast
    ring

lemma sum_by_distance (y : ZSite k) (X : Finset (ZSite k)) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (s : Finset ℕ) :
    ∑ x ∈ X.filter (fun x => nd x y ∈ s), f (nd x y) ≤
      ∑ h ∈ s, 2 * (k + 1) * (2 * h + 1) ^ k * f h := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.filter (fun x => nd x y ∈ s)) (t := s)
    (g := fun x => nd x y) (fun x hx => (Finset.mem_filter.mp hx).2)]
  apply Finset.sum_le_sum
  intro h _
  have h1 : ∑ x ∈ (X.filter fun x => nd x y ∈ s).filter (fun x => nd x y = h), f (nd x y) =
      (((X.filter fun x => nd x y ∈ s).filter fun x => nd x y = h).card : ℝ) * f h := by
    rw [Finset.sum_congr rfl (g := fun _ => f h) (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
    simp
  rw [h1]
  exact mul_le_mul_of_nonneg_right (shell_card y _ h) (hf h)

/-- The decay of the unit flows. -/
def ker (k h : ℕ) : ℝ := ((1 + (h : ℝ)) ^ k)⁻¹

lemma ker_nonneg (k h : ℕ) : 0 ≤ ker k h := by unfold ker; positivity

lemma shell_mul_ker (k h : ℕ) :
    2 * (k + 1) * (2 * (h : ℝ) + 1) ^ k * ker k h ≤ 2 * (k + 1) * 2 ^ k := by
  have h1 : (2 * (h : ℝ) + 1) ^ k ≤ 2 ^ k * (1 + h) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  unfold ker
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k + 1))
  linarith

def Ashell (k : ℕ) : ℝ := 2 * (k + 1) * 2 ^ k

lemma Ashell_pos (k : ℕ) : 0 < Ashell k := by unfold Ashell; positivity

lemma near_sum (y : ZSite k) (X : Finset (ZSite k)) {s : ℕ} (hs : 1 ≤ s) :
    ∑ x ∈ X, (if nd x y ≤ s then ker k (nd x y) else 0) ≤ 2 * Ashell k * s := by
  rw [← Finset.sum_filter]
  have h0 : X.filter (fun x => nd x y ≤ s) =
      X.filter (fun x => nd x y ∈ Finset.range (s + 1)) := by
    apply Finset.filter_congr
    intro x _
    rw [Finset.mem_range]
    omega
  rw [h0]
  refine (sum_by_distance y X (ker k) (ker_nonneg k) _).trans ?_
  refine (Finset.sum_le_sum fun h _ => shell_mul_ker k h).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have := Ashell_pos k
  change ((s + 1 : ℕ) : ℝ) * Ashell k ≤ _
  push_cast
  nlinarith

lemma telescoping_tail (s n : ℕ) (hs : 1 ≤ s) :
    ∑ h ∈ Finset.Ico (s + 1) (s + 1 + n), ((1 + (h : ℝ)) ^ 2)⁻¹ ≤
      (s : ℝ)⁻¹ - ((s + n : ℕ) : ℝ)⁻¹ := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have h1 : ((1 + ((s + 1 + n : ℕ) : ℝ)) ^ 2)⁻¹ ≤
        ((s + n : ℕ) : ℝ)⁻¹ - ((s + (n + 1) : ℕ) : ℝ)⁻¹ := by
      push_cast
      have hp : (0 : ℝ) < s + n := by positivity
      rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma far_sum (hk : 2 ≤ k) (y : ZSite k) (X : Finset (ZSite k)) {s : ℕ} (hs : 1 ≤ s) :
    ∑ x ∈ X, (if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) ≤ Ashell k * ((s : ℝ) ^ (k - 1))⁻¹ := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ X, nd x y < s + 1 + n := by
    refine ⟨X.sup (fun x => nd x y), fun x hx => ?_⟩
    have h : nd x y ≤ X.sup (fun x => nd x y) := Finset.le_sup (f := fun x => nd x y) hx
    omega
  have h0 : ∑ x ∈ X, (if nd x y ≤ s then 0 else ker k (nd x y) ^ 2) =
      ∑ x ∈ X.filter (fun x => nd x y ∈ Finset.Ico (s + 1) (s + 1 + n)), ker k (nd x y) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have := hn x hx
    simp only [Finset.mem_Ico]
    split_ifs <;> first | rfl | omega
  rw [h0]
  refine (sum_by_distance y X (fun h => ker k h ^ 2) (fun h => by positivity) _).trans ?_
  have h1 : ∀ h ∈ Finset.Ico (s + 1) (s + 1 + n),
      2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * ker k h ^ 2 ≤
        Ashell k * ((s : ℝ) ^ (k - 2))⁻¹ * ((1 + (h : ℝ)) ^ 2)⁻¹ := by
    intro h hh
    have hsh : (s : ℝ) ≤ 1 + h := by
      have := (Finset.mem_Ico.mp hh).1
      have h2 : ((s + 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast this
      push_cast at h2
      linarith
    have h3 : ker k h ≤ ((s : ℝ) ^ (k - 2))⁻¹ * ((1 + (h : ℝ)) ^ 2)⁻¹ := by
      unfold ker
      rw [← mul_inv]
      apply inv_anti₀ (by positivity)
      calc (s : ℝ) ^ (k - 2) * (1 + (h : ℝ)) ^ 2 ≤ (1 + (h : ℝ)) ^ (k - 2) * (1 + (h : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsh _) (by positivity)
        _ = (1 + (h : ℝ)) ^ k := by rw [← pow_add]; congr 1; omega
    calc 2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * ker k h ^ 2
        = (2 * ((k : ℝ) + 1) * (2 * (h : ℝ) + 1) ^ k * ker k h) * ker k h := by ring
      _ ≤ Ashell k * (((s : ℝ) ^ (k - 2))⁻¹ * ((1 + (h : ℝ)) ^ 2)⁻¹) :=
          mul_le_mul (shell_mul_ker k h) h3 (ker_nonneg k h) (Ashell_pos k).le
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ h ∈ Finset.Ico (s + 1) (s + 1 + n), ((1 + (h : ℝ)) ^ 2)⁻¹ ≤ (s : ℝ)⁻¹ :=
    (telescoping_tail s n hs).trans (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_left h2 (by have := Ashell_pos k; positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← mul_inv, ← pow_succ]
  congr 3
  omega

/-! ### The two kernel bounds -/

lemma schur {α β : Type*} (X : Finset α) (Y : Finset β) (g : β → ℝ) (a : α → β → ℝ)
    (ha : ∀ x y, 0 ≤ a x y) {A B : ℝ} (hA : 0 ≤ A) (h1 : ∀ x ∈ X, ∑ y ∈ Y, a x y ≤ A)
    (h2 : ∀ y ∈ Y, ∑ x ∈ X, a x y ≤ B) :
    ∑ x ∈ X, (∑ y ∈ Y, g y * a x y) ^ 2 ≤ A * B * ∑ y ∈ Y, g y ^ 2 := by
  have h3 : ∀ x ∈ X, (∑ y ∈ Y, g y * a x y) ^ 2 ≤ A * ∑ y ∈ Y, g y ^ 2 * a x y := by
    intro x hx
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Y (f := fun y => a x y)
      (g := fun y => g y ^ 2 * a x y) (fun y _ => ha x y)
      (fun y _ => mul_nonneg (sq_nonneg _) (ha x y)) (fun y _ => by ring)).trans ?_
    exact mul_le_mul_of_nonneg_right (h1 x hx)
      (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (ha x y))
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (h2 y hy) (sq_nonneg _)

lemma far_schur {α β : Type*} (X : Finset α) (Y : Finset β) (g : β → ℝ) (hg : ∀ y, 0 ≤ g y)
    (b : α → β → ℝ) {T : ℝ} (h : ∀ y ∈ Y, ∑ x ∈ X, b x y ^ 2 ≤ T) :
    ∑ x ∈ X, (∑ y ∈ Y, g y * b x y) ^ 2 ≤ T * (∑ y ∈ Y, g y) ^ 2 := by
  have h3 : ∀ x ∈ X, (∑ y ∈ Y, g y * b x y) ^ 2 ≤
      (∑ y ∈ Y, g y) * ∑ y ∈ Y, g y * b x y ^ 2 := by
    intro x _
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Y (fun y _ => hg y)
      (fun y _ => mul_nonneg (hg y) (sq_nonneg _)) (fun y _ => by ring)
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hN : 0 ≤ ∑ y ∈ Y, g y := Finset.sum_nonneg fun y _ => hg y
  calc _ ≤ (∑ y ∈ Y, g y) * ∑ y ∈ Y, g y * T := by
        apply mul_le_mul_of_nonneg_left _ hN
        apply Finset.sum_le_sum
        intro y hy
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h y hy) (hg y)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-! ### Darts -/

lemma darts_from_card (Z : Set (ZSite k)) (E : Finset (latticeGraph Zᶜ).Dart) (x : ZSite k) :
    (E.filter fun e => e.fst = x).card ≤ 3 ^ (k + 1) := by
  have h1 : (E.filter fun e => e.fst = x).card ≤ (ballFinset (k + 1) 1 (0 : ZSite k)).attach.card := by
    apply Finset.card_le_card_of_injOn (fun e => (Flow.edgeCode e).1)
    · intro e _
      exact Finset.mem_attach _ _
    · intro e he f hf hef
      apply Flow.edgeCode_injective Z
      apply Prod.ext hef
      have he' : e.fst = x := (Finset.mem_filter.mp he).2
      have hf' : f.fst = x := (Finset.mem_filter.mp hf).2
      change e.fst = f.fst
      rw [he', hf']
  rwa [Finset.card_attach, ballFinset_card] at h1

lemma sum_darts_le (Z : Set (ZSite k)) (E : Finset (latticeGraph Zᶜ).Dart) (φ : ZSite k → ℝ)
    (hφ : ∀ x, 0 ≤ φ x) :
    ∑ e ∈ E, φ e.fst ≤ 3 ^ (k + 1) * ∑ x ∈ E.image (fun e => e.fst), φ x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := E.image (fun e => e.fst))
    (g := fun e => e.fst) (fun e he => Finset.mem_image_of_mem _ he), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have h1 : ∑ e ∈ E.filter (fun e => e.fst = x), φ e.fst =
      ((E.filter fun e => e.fst = x).card : ℝ) * φ x := by
    rw [Finset.sum_congr rfl (g := fun _ => φ x) (fun e he => by rw [(Finset.mem_filter.mp he).2])]
    simp
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast darts_from_card Z E x) (hφ x)

/-! ### The Nash inequality -/

/-- The network of the lattice without the sites of `Z`. -/
abbrev net (Z : Set (ZSite k)) := graphNetwork (latticeGraph Zᶜ) (lattice_neighbor_finite Zᶜ)

/-- The Dirichlet form, every edge counted in both directions. -/
def energy (Z : Set (ZSite k)) (g : ZSite k →₀ ℝ) : ℝ :=
  ∑ e ∈ (net Z).edges g, (net Z).gradient g e ^ 2

/-- What a site needs so that it carries a unit flow with the sharp decay. -/
def GoodSite (Z : Set (ZSite k)) (M : ℕ) (C : ℝ) (y : ZSite k) : Prop :=
  y ∉ Z ∧ ((ballFinset (k + 1) M y).filter (· ∈ Z)).card < 2 * (k + 1) ∧
    ∀ z ∈ Z, ∀ w ∈ LatticeComponents.Component Z z, dist z w ≤ C

lemma flow_exists (hk : 1 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℕ, ∃ B ≥ 0, ∀ (Z : Set (ZSite k)) (_ : Z.Finite) (y : ZSite k), GoodSite Z M C y →
      ∃ F : (latticeGraph Zᶜ).Dart → ℝ, (net Z).UnitFlow F y ∧
        ∀ t, |F t| ≤ B * ker k (nd t.fst y) := by
  obtain ⟨M, B, hB, h⟩ := Flow.connected_envelope hk 0 C le_rfl zero_lt_one (by simp) hC
  refine ⟨M, B, hB, fun Z hZ y hy => ?_⟩
  obtain ⟨F, hF, hb⟩ := h Z hZ y hy.1 hy.2.1 (fun z hz w hw => by simpa using hy.2.2 z hz w hw)
  refine ⟨F, hF, fun t => (hb t).trans (le_of_eq ?_)⟩
  rw [dist_eq_nd, mul_zero, zero_sub, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

/-- The inequality before the choice of the radius `s`. -/
lemma split_bound (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ (Z : Set (ZSite k)) (_ : Z.Finite) (g : ZSite k →₀ ℝ)
      (_ : ∀ x, 0 ≤ g x) (_ : ∀ y ∈ g.support, GoodSite Z M C y) (s : ℕ) (_ : 1 ≤ s),
      (∑ y ∈ g.support, g y ^ 2) ^ 2 ≤ K * energy Z g *
        ((s : ℝ) ^ 2 * (∑ y ∈ g.support, g y ^ 2) +
          ((s : ℝ) ^ (k - 1))⁻¹ * (∑ y ∈ g.support, g y) ^ 2) := by
  obtain ⟨M, B, hB, hflow⟩ := flow_exists (k := k) (by omega) C hC
  have hA := Ashell_pos k
  refine ⟨M, 2 * B ^ 2 * 3 ^ (k + 1) * (4 * Ashell k ^ 2 + Ashell k), by positivity, ?_⟩
  intro Z hZ g hg hgood s hs
  choose! F hF hFb using fun y (hy : y ∈ g.support) => hflow Z hZ y (hgood y hy)
  set E := (net Z).edges g with hE
  set Y := g.support with hY
  set N2 := ∑ y ∈ Y, g y ^ 2 with hN2
  set N1 := ∑ y ∈ Y, g y with hN1
  let a : ZSite k → ZSite k → ℝ := fun x y => if nd x y ≤ s then ker k (nd x y) else 0
  let b : ZSite k → ZSite k → ℝ := fun x y => if nd x y ≤ s then 0 else ker k (nd x y)
  let φ : ZSite k → ℝ := fun x => (∑ y ∈ Y, g y * a x y) + ∑ y ∈ Y, g y * b x y
  have ha (x y) : 0 ≤ a x y := by dsimp only [a]; split_ifs; exacts [ker_nonneg _ _, le_rfl]
  have hb (x y) : 0 ≤ b x y := by dsimp only [b]; split_ifs; exacts [le_rfl, ker_nonneg _ _]
  have hab (x y) : a x y + b x y = ker k (nd x y) := by
    dsimp only [a, b]; split_ifs <;> simp
  have hφ (x) : 0 ≤ φ x := add_nonneg
    (Finset.sum_nonneg fun y _ => mul_nonneg (hg y) (ha x y))
    (Finset.sum_nonneg fun y _ => mul_nonneg (hg y) (hb x y))
  have h1 : N2 = ∑ e ∈ E, (net Z).gradient g e * ∑ y ∈ Y, g y * F y e := by
    rw [hN2]
    have : ∀ y ∈ Y, g y ^ 2 = ∑ e ∈ E, g y * (F y e * (net Z).gradient g e) := by
      intro y hy
      rw [← Finset.mul_sum]
      have := hF y hy g
      unfold Network.pairing at this
      rw [this]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have h2 : ∀ e ∈ E, |∑ y ∈ Y, g y * F y e| ≤ B * φ e.fst := by
    intro e _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [φ]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    rw [abs_mul, abs_of_nonneg (hg y), ← mul_add, hab]
    calc g y * |F y e| ≤ g y * (B * ker k (nd e.fst y)) :=
          mul_le_mul_of_nonneg_left (hFb y hy e) (hg y)
      _ = _ := by ring
  have h3 : N2 ^ 2 ≤ energy Z g * (B ^ 2 * ∑ e ∈ E, φ e.fst ^ 2) := by
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun e _ => sq_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2 e he) 2
  set X := E.image (fun e => e.fst) with hX
  have h4 : ∑ e ∈ E, φ e.fst ^ 2 ≤ 3 ^ (k + 1) * ∑ x ∈ X, φ x ^ 2 :=
    sum_darts_le Z E (fun x => φ x ^ 2) (fun x => sq_nonneg _)
  have hnear : ∑ x ∈ X, (∑ y ∈ Y, g y * a x y) ^ 2 ≤
      (2 * Ashell k * s) * (2 * Ashell k * s) * N2 := by
    apply schur X Y g a ha (by positivity)
    · intro x _
      have := near_sum x Y hs
      simpa only [a, nd_comm x] using this
    · intro y _
      exact near_sum y X hs
  have hfar : ∑ x ∈ X, (∑ y ∈ Y, g y * b x y) ^ 2 ≤
      (Ashell k * ((s : ℝ) ^ (k - 1))⁻¹) * N1 ^ 2 := by
    apply far_schur X Y g hg b
    intro y _
    have := far_sum hk y X hs
    convert this using 2 with x
    dsimp only [b]
    split_ifs <;> simp
  have h5 : ∑ x ∈ X, φ x ^ 2 ≤ 2 * ((2 * Ashell k * s) * (2 * Ashell k * s) * N2 +
      (Ashell k * ((s : ℝ) ^ (k - 1))⁻¹) * N1 ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hnear hfar) zero_le_two)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [φ]
    nlinarith [sq_nonneg ((∑ y ∈ Y, g y * a x y) - ∑ y ∈ Y, g y * b x y)]
  have hen : 0 ≤ energy Z g := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hN2' : 0 ≤ N2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hinv : 0 ≤ ((s : ℝ) ^ (k - 1))⁻¹ * N1 ^ 2 := by positivity
  have hs2 : 0 ≤ (s : ℝ) ^ 2 * N2 := by positivity
  calc N2 ^ 2 ≤ energy Z g * (B ^ 2 * (3 ^ (k + 1) * (2 * ((2 * Ashell k * s) *
          (2 * Ashell k * s) * N2 + (Ashell k * ((s : ℝ) ^ (k - 1))⁻¹) * N1 ^ 2)))) := by
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hen)
        exact mul_le_mul_of_nonneg_left (h4.trans
          (mul_le_mul_of_nonneg_left h5 (by positivity))) (sq_nonneg _)
    _ = 2 * B ^ 2 * 3 ^ (k + 1) * energy Z g * (4 * Ashell k ^ 2 * ((s : ℝ) ^ 2 * N2) +
          Ashell k * (((s : ℝ) ^ (k - 1))⁻¹ * N1 ^ 2)) := by ring
    _ ≤ 2 * B ^ 2 * 3 ^ (k + 1) * energy Z g * ((4 * Ashell k ^ 2 + Ashell k) *
          ((s : ℝ) ^ 2 * N2) + (4 * Ashell k ^ 2 + Ashell k) *
          (((s : ℝ) ^ (k - 1))⁻¹ * N1 ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by linarith) hs2
        · exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Ashell k)]) hinv
    _ = _ := by ring

/-- **Local Nash inequality** at the sharp power, on the lattice in dimension `d = k + 1 ≥ 3`:
`‖g‖₂ ^ (2 + 4 / d) ≤ K · D(g) · ‖g‖₁ ^ (4 / d)`. -/
theorem local_nash (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℕ, ∃ K ≥ 0, ∀ (Z : Set (ZSite k)) (_ : Z.Finite) (g : ZSite k →₀ ℝ)
      (_ : ∀ x, 0 ≤ g x) (_ : ∀ y ∈ g.support, GoodSite Z M C y),
      (∑ y ∈ g.support, g y ^ 2) ^ (1 + 2 / (k + 1 : ℝ)) ≤
        K * energy Z g * (∑ y ∈ g.support, g y) ^ (4 / (k + 1 : ℝ)) := by
  obtain ⟨M, K, hK, h⟩ := split_bound hk C hC
  refine ⟨M, 8 * K, by positivity, ?_⟩
  intro Z hZ g hg hgood
  set N2 := ∑ y ∈ g.support, g y ^ 2 with hN2
  set N1 := ∑ y ∈ g.support, g y with hN1
  have hen : 0 ≤ energy Z g := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hd : (0 : ℝ) < k + 1 := by positivity
  have hN2nn : 0 ≤ N2 := Finset.sum_nonneg fun y _ => sq_nonneg (g y)
  rcases hN2nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
    have : 0 ≤ N1 := Finset.sum_nonneg fun y _ => hg y
    positivity
  have hN1' : 0 ≤ N1 := Finset.sum_nonneg fun y _ => hg y
  have hle : N2 ≤ N1 ^ 2 := by
    rw [hN2, hN1, sq]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro y hy
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun z _ => hg z) hy) (hg y)
  have hN1pos : 0 < N1 := by
    rcases hN1'.eq_or_lt with h1 | h1
    · rw [← h1] at hle; nlinarith
    · exact h1
  -- the radius
  set r := N1 ^ 2 / N2 with hr
  have hr1 : 1 ≤ r := (one_le_div hpos).mpr hle
  set t := r ^ (1 / (k + 1 : ℝ)) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hr1 (by positivity)
  have htp : t ^ (k + 1) = r := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    rw [one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hs1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hst : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  have hst2 : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ t)).le
    linarith
  have hmain := h Z hZ g hg hgood ⌈t⌉₊ hs1
  have h1 : ((⌈t⌉₊ : ℝ) ^ (k - 1))⁻¹ * N1 ^ 2 ≤ t ^ 2 * N2 := by
    have h2 : N1 ^ 2 = t ^ 2 * t ^ (k - 1) * N2 := by
      rw [← pow_add, show 2 + (k - 1) = k + 1 by omega, htp, hr, div_mul_cancel₀ _ hpos.ne']
    rw [h2, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    have : t ^ (k - 1) ≤ (⌈t⌉₊ : ℝ) ^ (k - 1) := pow_le_pow_left₀ (by linarith) hst _
    calc t ^ 2 * t ^ (k - 1) * N2 = t ^ 2 * N2 * t ^ (k - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : (⌈t⌉₊ : ℝ) ^ 2 * N2 ≤ 4 * (t ^ 2 * N2) := by
    have : (⌈t⌉₊ : ℝ) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) hst2 2
    nlinarith
  have h3 : N2 ^ 2 ≤ K * energy Z g * (5 * (t ^ 2 * N2)) :=
    hmain.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h4 : N2 ≤ 5 * K * energy Z g * t ^ 2 := by
    have : N2 * N2 ≤ (5 * K * energy Z g * t ^ 2) * N2 := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  -- back to the powers
  have h5 : t ^ 2 = N1 ^ (4 / (k + 1 : ℝ)) / N2 ^ (2 / (k + 1 : ℝ)) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hr,
      Real.div_rpow (by positivity) hpos.le, ← Real.rpow_natCast N1, ← Real.rpow_mul hN1']
    congr 2 <;> (push_cast; ring)
  rw [Real.rpow_add hpos, Real.rpow_one]
  have h6 : 0 < N2 ^ (2 / (k + 1 : ℝ)) := Real.rpow_pos_of_pos hpos _
  rw [h5, ← mul_div_assoc, le_div_iff₀ h6] at h4
  have h7 : 0 ≤ K * energy Z g * N1 ^ (4 / (k + 1 : ℝ)) := by positivity
  linarith

end HeisenbergDyson.Nash
