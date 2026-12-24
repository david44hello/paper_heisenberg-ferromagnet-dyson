-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.RangeScheme
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# The torus: positions, lifts of balls to the lattice, slots with stationary partners

A site of the torus of side `L` has a position on the product of circles of length `L`, so that the
distance of two positions is the wrapped supremum distance. The map `move y` sends the lattice to the
torus, with the origin at the anchor `y`; it keeps distances up to `L / 2`. Every slot has a
stationary partner on the same site: `(x, inl b)` is a slot, `(x, inr b)` its partner.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet

namespace HeisenbergDyson.Torus
open OAI.Heisenberg OAI.Heisenberg.Geometry HeisenbergDyson.Range

variable {d k L : ℕ}

/-- The position of a site on the product of circles of length `L`. -/
def pos (x : TorusSite d L) : Fin d → AddCircle (L : ℝ) := fun j => (((x j).val : ℝ) : AddCircle (L : ℝ))

/-- The site with the lattice coordinates `z` around the anchor `y`. -/
def move (y : TorusSite d L) (z : Fin d → ℤ) : TorusSite d L := fun j => y j + (z j : ZMod L)

/-- The slots `(x, inl b)` and their stationary partners `(x, inr b)`. -/
abbrev TSlots (d L : ℕ) (B : Type) := TorusSite d L × (B ⊕ B)

/-- The slots without the stationary partners. -/
def realSlots (d L : ℕ) (B : Type) : Set (TSlots d L B) := {v | ∃ b, v.2 = Sum.inl b}

/-- The site `x` has a slot in `H`. -/
def Free {B : Type} (H : Set (TSlots d L B)) (x : TorusSite d L) : Prop := ∃ b, (x, Sum.inl b) ∈ H

/-! ### Geometry -/

theorem move_zero (y : TorusSite d L) : move y 0 = y := by
  funext j; simp [move]

theorem move_add (y : TorusSite d L) (z w : Fin d → ℤ) : move (move y z) w = move y (z + w) := by
  funext j; simp [move, add_assoc]

private lemma addCircle_int_eq {a b : ℤ} (h : (a : ZMod L) = (b : ZMod L)) :
    ((a : ℝ) : AddCircle (L : ℝ)) = ((b : ℝ) : AddCircle (L : ℝ)) := by
  have hdvd : (L : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨m, hm⟩ := hdvd
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩)
  have hm' : (a : ℝ) - (b : ℝ) = (L : ℝ) * (m : ℝ) := by exact_mod_cast hm
  calc
    (-m) • (L : ℝ) = -((L : ℝ) * (m : ℝ)) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    _ = -(a : ℝ) + (b : ℝ) := by linarith

private lemma pos_move [NeZero L] (y : TorusSite d L) (z : Fin d → ℤ) (j : Fin d) :
    pos (move y z) j = (((((y j).val : ℤ) + z j : ℤ) : ℝ) : AddCircle (L : ℝ)) := by
  have h : (((move y z j).val : ℤ) : ZMod L) = ((((y j).val : ℤ) + z j : ℤ) : ZMod L) := by
    simp [move, ZMod.natCast_zmod_val]
  simpa [pos] using addCircle_int_eq (L := L) h

private lemma dist_pos_move_coord [NeZero L] (y : TorusSite d L) (z z' : Fin d → ℤ) (j : Fin d) :
    dist (pos (move y z) j) (pos (move y z') j) =
      ‖(((z j - z' j : ℤ) : ℝ) : AddCircle (L : ℝ))‖ := by
  rw [dist_eq_norm, pos_move, pos_move]
  congr 1
  have hring : ((((y j).val : ℤ) + z j : ℤ) : ℝ) - ((((y j).val : ℤ) + z' j : ℤ) : ℝ) =
      ((z j - z' j : ℤ) : ℝ) := by
    push_cast
    ring
  exact (map_sub (QuotientAddGroup.mk' (AddSubgroup.zmultiples (L : ℝ))) _ _).symm.trans
    (congrArg (QuotientAddGroup.mk' (AddSubgroup.zmultiples (L : ℝ))) hring)

private lemma addCircle_norm_eq_abs [NeZero L] {t : ℝ} (ht : |t| ≤ (L : ℝ) / 2) :
    ‖(t : AddCircle (L : ℝ))‖ = |t| := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  rw [AddCircle.norm_coe_eq_abs_iff]
  · rwa [abs_of_pos hLpos]
  · exact hLne

private lemma addCircle_norm_le_abs [NeZero L] (t : ℝ) :
    ‖(t : AddCircle (L : ℝ))‖ ≤ |t| := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  by_cases ht : |t| ≤ (L : ℝ) / 2
  · rw [addCircle_norm_eq_abs ht]
  · have ht' : (L : ℝ) / 2 < |t| := not_le.mp ht
    set m : ℤ := ⌊t / (L : ℝ) + 1 / 2⌋
    have h1 : (m : ℝ) ≤ t / (L : ℝ) + 1 / 2 := Int.floor_le _
    have h2 : t / (L : ℝ) + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hle : |t - (m : ℝ) * (L : ℝ)| ≤ (L : ℝ) / 2 := by
      have h1' : (m : ℝ) * (L : ℝ) ≤ t + (L : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_right h1 hLpos.le
        rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at this
        linarith
      have h2' : t + (L : ℝ) / 2 ≤ (m : ℝ) * (L : ℝ) + (L : ℝ) := by
        have := mul_le_mul_of_nonneg_right h2.le hLpos.le
        rw [add_mul, div_mul_cancel₀ _ hLpos.ne', add_mul, one_mul] at this
        linarith
      rw [abs_le]
      constructor <;> linarith
    have heq : (t : AddCircle (L : ℝ)) = ((t - (m : ℝ) * (L : ℝ) : ℝ) : AddCircle (L : ℝ)) := by
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩)
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [heq, addCircle_norm_eq_abs hle]
    exact hle.trans ht'.le

private lemma int_norm_eq_natAbs (a : ℤ) : ‖a‖ = (a.natAbs : ℝ) := by
  have h : ‖a‖ = |(a : ℝ)| := by simp [Int.norm_eq_abs]
  rw [h]
  cases a with
  | ofNat n =>
    change |((n : ℤ) : ℝ)| = (n : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  | negSucc n =>
    rw [Int.cast_negSucc, Int.natAbs_negSucc, abs_neg]
    rw [abs_of_nonneg (by positivity)]

lemma sup_natAbs_eq_norm (x : Fin d → ℤ) :
    ((Finset.univ.sup fun j : Fin d => (x j).natAbs : ℕ) : ℝ) = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => (x j).natAbs)
      rw [hj₀, ← int_norm_eq_natAbs]
      exact norm_le_pi_norm x j₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro j
    rw [int_norm_eq_natAbs]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ j))

/-- The lattice distance bounds the wrapped distance. -/
theorem dist_move_le [NeZero L] (y : TorusSite d L) (z z' : Fin d → ℤ) :
    dist (pos (move y z)) (pos (move y z')) ≤ ‖z - z'‖ := by
  rw [dist_pi_le_iff (norm_nonneg _)]
  intro j
  rw [dist_pos_move_coord]
  calc
    ‖(((z j - z' j : ℤ) : ℝ) : AddCircle (L : ℝ))‖
      ≤ |((z j - z' j : ℤ) : ℝ)| := addCircle_norm_le_abs _
    _ = ‖(z - z') j‖ := by simp [Int.norm_eq_abs]
    _ ≤ ‖z - z'‖ := norm_le_pi_norm (z - z') j

/-- Up to `L / 2` both distances agree. -/
theorem dist_move_eq [NeZero L] (y : TorusSite d L) (z z' : Fin d → ℤ) (h : 2 * ‖z - z'‖ ≤ L) :
    dist (pos (move y z)) (pos (move y z')) = ‖z - z'‖ := by
  refine le_antisymm (dist_move_le y z z') ?_
  rw [pi_norm_le_iff_of_nonneg dist_nonneg]
  intro j
  have hle : |((z j - z' j : ℤ) : ℝ)| ≤ (L : ℝ) / 2 := by
    have hj : |((z j - z' j : ℤ) : ℝ)| ≤ ‖z - z'‖ := by
      have : |((z j - z' j : ℤ) : ℝ)| = ‖(z - z') j‖ := by simp [Int.norm_eq_abs]
      rw [this]
      exact norm_le_pi_norm (z - z') j
    linarith
  have hcoord : ‖(z - z') j‖ = dist (pos (move y z) j) (pos (move y z') j) := by
    rw [dist_pos_move_coord, addCircle_norm_eq_abs hle]
    simp [Int.norm_eq_abs]
  rw [hcoord]
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl j

/-- Every site has coordinates of the size of its distance. -/
theorem exists_move [NeZero L] (y x : TorusSite d L) :
    ∃ z : Fin d → ℤ, move y z = x ∧ ‖z‖ = dist (pos x) (pos y) := by
  let z : Fin d → ℤ := fun j =>
    if 2 * (x j - y j).val ≤ L then ((x j - y j).val : ℤ)
    else ((x j - y j).val : ℤ) - (L : ℤ)
  have hmove : move y z = x := by
    funext j
    dsimp only [move, z]
    split_ifs
    · simp [ZMod.natCast_zmod_val]
    · simp [ZMod.natCast_zmod_val, ZMod.natCast_self]
  have hnorm : 2 * ‖z‖ ≤ (L : ℝ) := by
    have hle : ‖z‖ ≤ (L : ℝ) / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [int_norm_eq_natAbs]
      have hlt : (x j - y j).val < L := ZMod.val_lt (x j - y j)
      have h2nat : 2 * (z j).natAbs ≤ L := by
        dsimp only [z]
        split_ifs <;> omega
      have h2 : (2 : ℝ) * ((z j).natAbs : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2nat
      linarith
    linarith
  refine ⟨z, hmove, ?_⟩
  have hdist := dist_move_eq y z 0 (by simpa using hnorm)
  rw [hmove, move_zero, sub_zero] at hdist
  exact hdist.symm

/-- `move y` is injective on coordinates that differ by less than `L`. -/
theorem move_inj [NeZero L] (y : TorusSite d L) {z z' : Fin d → ℤ} (h : ‖z - z'‖ < L)
    (he : move y z = move y z') : z = z' := by
  funext j
  have hej : y j + (z j : ZMod L) = y j + (z' j : ZMod L) := congr_fun he j
  have hzmod : ((z j - z' j : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact add_left_cancel hej
  have hdvd : (L : ℤ) ∣ z j - z' j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzmod
  have hlt : |((z j - z' j : ℤ) : ℝ)| < (L : ℝ) := by
    have : |((z j - z' j : ℤ) : ℝ)| = ‖(z - z') j‖ := by simp [Int.norm_eq_abs]
    rw [this]
    exact (norm_le_pi_norm (z - z') j).trans_lt h
  have hltZ : -(L : ℤ) < z j - z' j ∧ z j - z' j < (L : ℤ) := by
    rw [abs_lt] at hlt
    exact ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
  obtain ⟨m, hm⟩ := hdvd
  have hL0 : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have hm1 : m ≤ -1 := by omega
    have : (L : ℤ) * m ≤ -(L : ℤ) := by nlinarith
    omega
  · simp at hm
    omega
  · have hm1 : 1 ≤ m := by omega
    have : (L : ℤ) ≤ (L : ℤ) * m := by nlinarith
    omega

/-- The sum of a power of the distance over the torus, uniformly in the side. -/
theorem torus_sum (d : ℕ) (s : ℝ) (hs : (d : ℝ) < s) :
    ∃ M ≥ 0, ∀ (L : ℕ) [NeZero L] (y : TorusSite d L),
      ∑ x : TorusSite d L, (1 + dist (pos x) (pos y)) ^ (-s) ≤ M := by
  have hsum : Summable (fun z : Fin d → ℤ => (1 + ‖z‖) ^ (-s)) := by
    refine (OAI.Heisenberg.LatticeSum.summable_radius_rpow d (-s) (by linarith)).congr fun z => ?_
    show (((Finset.univ.sup fun j : Fin d => (z j).natAbs : ℕ) : ℝ) + 1) ^ (-s) = (1 + ‖z‖) ^ (-s)
    rw [sup_natAbs_eq_norm, add_comm]
  have hnonneg : ∀ z : Fin d → ℤ, 0 ≤ (1 + ‖z‖) ^ (-s) := fun z =>
    Real.rpow_nonneg (by linarith [norm_nonneg z]) (-s)
  refine ⟨∑' z : Fin d → ℤ, (1 + ‖z‖) ^ (-s), tsum_nonneg hnonneg, ?_⟩
  intro L _ y
  choose z hz_move hz_norm using fun x : TorusSite d L => exists_move y x
  have hz_inj : Function.Injective z := by
    intro x₁ x₂ hx
    have := congr_arg (move y) hx
    rwa [hz_move x₁, hz_move x₂] at this
  calc
    ∑ x : TorusSite d L, (1 + dist (pos x) (pos y)) ^ (-s)
      = ∑ x : TorusSite d L, (1 + ‖z x‖) ^ (-s) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hz_norm x]
    _ = ∑ w ∈ (Finset.univ : Finset (TorusSite d L)).image z, (1 + ‖w‖) ^ (-s) := by
        rw [Finset.sum_image (fun x₁ _ x₂ _ h => hz_inj h)]
    _ ≤ ∑' w : Fin d → ℤ, (1 + ‖w‖) ^ (-s) :=
        hsum.sum_le_tsum _ (fun w _ => hnonneg w)

/-- A sparse set of lattice points in the window of radius `L / 4` has a sparse image. -/
theorem growth_move [NeZero L] {B : Type} (y : TorusSite d L) (β : B) {α A : ℝ} (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (hA : 0 ≤ A) (F : Finset (Fin d → ℤ))
    (hF : SparseWitness.Sparse α A F) (hwin : ∀ z ∈ F, 4 * ‖z‖ ≤ L) :
    (F.image fun z => ((move y z, Sum.inl β) : TSlots d L B)).card = F.card ∧
      Exposure.localGrowth (fun v : TSlots d L B => pos v.1) α (2 * A)
        (F.image fun z => (move y z, Sum.inl β)) := by
  let g : (Fin d → ℤ) → TSlots d L B := fun z => (move y z, Sum.inl β)
  have h2le : ∀ z₁ ∈ F, ∀ z₂ ∈ F, 2 * ‖z₁ - z₂‖ ≤ (L : ℝ) := by
    intro z₁ hz₁ z₂ hz₂
    have h1 := hwin z₁ hz₁
    have h2 := hwin z₂ hz₂
    have htri := norm_sub_le z₁ z₂
    linarith
  have hinj : Set.InjOn g F := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have hlt : ‖z₁ - z₂‖ < (L : ℝ) := by linarith [h2le z₁ hz₁ z₂ hz₂]
    exact move_inj y hlt (congr_arg Prod.fst heq)
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro c h hh
  let S := (F.image g).filter fun v => dist (pos v.1) c ≤ h
  change (S.card : ℝ) ≤ (2 * A) * (1 + h) ^ α
  by_cases hne : S.Nonempty
  · obtain ⟨v₁, hv₁⟩ := hne
    have hv₁' : v₁ ∈ F.image g ∧ dist (pos v₁.1) c ≤ h := Finset.mem_filter.mp hv₁
    obtain ⟨z₁, hz₁F, rfl⟩ := Finset.mem_image.mp hv₁'.1
    have hv₁dist : dist (pos (move y z₁)) c ≤ h := hv₁'.2
    have hsub : S ⊆ (F.filter fun z => dist z z₁ ≤ 2 * h).image g := by
      intro v hv
      have hv' : v ∈ F.image g ∧ dist (pos v.1) c ≤ h := Finset.mem_filter.mp hv
      obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hv'.1
      have hvdist : dist (pos (move y z)) c ≤ h := hv'.2
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzF, ?_⟩, rfl⟩
      calc
        dist z z₁ = ‖z - z₁‖ := dist_eq_norm z z₁
        _ = dist (pos (move y z)) (pos (move y z₁)) :=
          (dist_move_eq y z z₁ (h2le z hzF z₁ hz₁F)).symm
        _ ≤ dist (pos (move y z)) c + dist c (pos (move y z₁)) := dist_triangle _ _ _
        _ = dist (pos (move y z)) c + dist (pos (move y z₁)) c := by rw [dist_comm c]
        _ ≤ h + h := add_le_add hvdist hv₁dist
        _ = 2 * h := by ring
    have hcard : S.card ≤ (F.filter fun z => dist z z₁ ≤ 2 * h).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2pow : (2 : ℝ) ^ α ≤ 2 := by
      calc
        (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 2 := Real.rpow_one 2
    calc
      (S.card : ℝ)
        ≤ ((F.filter fun z => dist z z₁ ≤ 2 * h).card : ℝ) := by exact_mod_cast hcard
      _ ≤ A * (1 + 2 * h) ^ α := hF z₁ (2 * h) (by linarith)
      _ ≤ A * (2 * (1 + h)) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hα) hA
      _ = A * ((2 : ℝ) ^ α * (1 + h) ^ α) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ A * (2 * (1 + h) ^ α) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) α)) hA
      _ = (2 * A) * (1 + h) ^ α := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) α)

/-! ### Charts around an anchor -/

section Charts
variable {C : FiniteRangeCoupling (k + 1)} (ch : Charts C) {B : Type}

/-- The coordinates of the origin in its coset. They are the common centre of all cosets. -/
def centre : Fin (k + 1) → ℤ := (Function.surjInv ch.bijective.2 0).2

theorem chart_centre : ch.chart (Function.surjInv ch.bijective.2 0).1 (centre ch) = 0 :=
  Function.surjInv_eq ch.bijective.2 0

/-- The coordinates in the coset `γ` of the sites near the anchor `y` that have no slot in `H`. The
window has the radius `L / 4`, outside of it nothing is blocked. -/
def blockedAt (H : Set (TSlots (k + 1) L B)) (y : TorusSite (k + 1) L) (γ : Fin ch.cosets) :
    Set (Geometry.Site (k + 1)) :=
  {u | 4 * ‖ch.chart γ u‖ ≤ L ∧ ¬ Free H (move y (ch.chart γ u))}

/-- The blocked sites are regular in every coset around the anchor `y`. -/
def RegularAt (H : Set (TSlots (k + 1) L B)) (y : TorusSite (k + 1) L) (R M : ℕ) : Prop :=
  ∀ γ, LatticeRegular.Regular (blockedAt ch H y γ) (centre ch) R M (1 / (100 * (k + 1 : ℝ)))

/-- The site `x` has coordinates at distance at most `R` from the centre. -/
def NearAt (y : TorusSite (k + 1) L) (R : ℝ) (x : TorusSite (k + 1) L) : Prop :=
  ∃ (γ : Fin ch.cosets) (u : Geometry.Site (k + 1)), move y (ch.chart γ u) = x ∧
    dist u (centre ch) ≤ R

/-- The growth constant of the sets of slots for which the pin bound is stated. -/
def growthOf : ℝ := (2 * (k + 1) : ℕ) * (4 * ch.scale)

end Charts

/-! ### Rounds on the torus -/

/-- The first `q` pairs of the list are the pairs of slots over the bonds of `C` on the torus, with
weights between `w₀` and `1`. No pair contains a stationary partner. -/
structure TorusPattern (C : FiniteRangeCoupling (k + 1)) {B : Type} [Fintype B]
    (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ) (q : ℕ) (w₀ : ℝ) : Prop where
  nonneg : ∀ j < q, 0 ≤ w j
  le_one : ∀ j < q, w j ≤ 1
  ne : ∀ j < q, a₀ j ≠ b₀ j
  real : ∀ j < q, a₀ j ∈ realSlots (k + 1) L B ∧ b₀ j ∈ realSlots (k + 1) L B
  bond : ∀ j < q, ∃ u ∈ C.support, (b₀ j).1 = move (a₀ j).1 u
  cover : ∀ (x : TorusSite (k + 1) L), ∀ u ∈ C.support, ∀ b b' : B, ∃ j < q, w₀ ≤ w j ∧
    (a₀ j = (x, Sum.inl b) ∧ b₀ j = (move x u, Sum.inl b') ∨
      a₀ j = (move x u, Sum.inl b') ∧ b₀ j = (x, Sum.inl b))
  degree : ∀ v : TSlots (k + 1) L B,
    ((Finset.range q).filter fun j => a₀ j = v ∨ b₀ j = v).card ≤ 2 * C.support.card * Fintype.card B

/-- A block of consecutive layers exchanges every slot of `I` once with a slot outside `I`, each with
the probability `θ`. -/
def Switches {V : Type} (I : Set V) (N : ℕ) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (θ : ℝ) : Prop :=
  ∃ (n t₀ : ℕ) (e g : Fin n → V), t₀ + n ≤ N + 1 ∧ (∀ v ∈ I, ∃! i, e i = v) ∧
    (∀ i, e i ∈ I ∧ g i ∉ I) ∧
    ∀ (i : Fin n) (j : Fin (N + 1)), j.val = t₀ + i.val → a j = e i ∧ b j = g i ∧ p j = θ

/-- The scheme of rounds on the torus: the first `q` layers of every block of `Q` layers exchange the
pairs of the list at the rates `δ * w j / 2`, the other layers exchange slots of one site. In one block
of layers every slot meets its stationary partner with the probability `θ`. -/
structure TorusScheme {B : Type} [Fintype B] (q : ℕ) (a₀ b₀ : ℕ → TSlots (k + 1) L B) (w : ℕ → ℝ)
    (s δ θ : ℝ) (N Q : ℕ) (a b : Fin (N + 1) → TSlots (k + 1) L B) (rates : Fin (N + 1) → ℝ) :
    Prop where
  pos : 0 < Q
  le : q ≤ Q
  dvd : Q ∣ N + 1
  pairs : ∀ j : Fin (N + 1), j.val % Q < q → a j = a₀ (j.val % Q) ∧ b j = b₀ (j.val % Q)
  onsite : ∀ j : Fin (N + 1), q ≤ j.val % Q → (a j).1 = (b j).1
  unit : ∀ j, 0 ≤ rates j ∧ rates j ≤ 1
  rate : ∀ j : Fin (N + 1), j.val % Q < q → rates j = δ * w (j.val % Q) / 2
  switch : Switches (realSlots (k + 1) L B) N a b rates θ
  room : 2 * (⌊s / δ⌋₊ + 1) * Q ≤ N + 1

end HeisenbergDyson.Torus
