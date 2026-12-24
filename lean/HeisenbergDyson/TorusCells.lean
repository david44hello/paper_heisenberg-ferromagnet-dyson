-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFrame
public import HeisenbergDyson.HolePoincare

@[expose] public section

/-!
# Partitions of the torus into boxes
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet
open HeisenbergDyson.Holes (box)

namespace HeisenbergDyson.Torus

/-- A partition of the torus of side `L` into boxes with sides between `R / 2` and `4 R`. -/
structure Cells (d L R : ℕ) where
  card : ℕ
  lo : Fin card → Fin d → ℤ
  hi : Fin card → Fin d → ℤ
  side : ∀ c j, lo c j ≤ hi c j ∧ (R : ℤ) ≤ 2 * (hi c j - lo c j + 1) ∧ hi c j - lo c j + 1 ≤ 4 * R
  cover : ∀ x : TorusSite d L, ∃! p : Fin card × (Fin d → ℤ),
    p.2 ∈ box (lo p.1) (hi p.1) 0 ∧ move 0 p.2 = x

namespace Cells

private lemma mem_box {d : ℕ} (lo hi : Fin d → ℤ) (r : ℕ) (u : Fin d → ℤ) :
    u ∈ box lo hi r ↔ ∀ j, lo j - r ≤ u j ∧ u j ≤ hi j + r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

private def moveEquiv {d L : ℕ} (v : Fin d → ℤ) : TorusSite d L ≃ TorusSite d L where
  toFun x := move x v
  invFun x := move x (-v)
  left_inv x := by dsimp only; rw [move_add]; simp [move_zero]
  right_inv x := by dsimp only; rw [move_add]; simp [move_zero]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | insert a s ha ih =>
    intro hf hfg
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i
        ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hga hfs
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hprod (hfa.trans hga)

variable {d L R : ℕ} (P : Cells d L R)

/-- The sites of the cell `c`. -/
def sites (c : Fin P.card) : Finset (TorusSite d L) := (box (P.lo c) (P.hi c) 0).image (move 0)

/-- The coordinates in a cell are unique. -/
theorem inj (c : Fin P.card) : Set.InjOn (move (0 : TorusSite d L)) (box (P.lo c) (P.hi c) 0 : Finset _) := by
  intro z hz z' hz' h
  obtain ⟨p, -, hp⟩ := P.cover (move 0 z)
  have h1 : (c, z) = p := hp (c, z) ⟨Finset.mem_coe.mp hz, rfl⟩
  have h2 : (c, z') = p := hp (c, z') ⟨Finset.mem_coe.mp hz', h.symm⟩
  exact congrArg Prod.snd (h1.trans h2.symm)

/-- The cells are a partition. -/
theorem sum_eq [NeZero L] (F : TorusSite d L → ℝ) :
    ∑ c, ∑ z ∈ box (P.lo c) (P.hi c) 0, F (move 0 z) = ∑ x, F x := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => move 0 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro _ _
    simp
  · intro p₁ h₁ p₂ h₂ heq
    rcases p₁ with ⟨c₁, z₁⟩
    rcases p₂ with ⟨c₂, z₂⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨q, -, hq⟩ := P.cover (move 0 z₁)
    have eq1 : (c₁, z₁) = q := hq (c₁, z₁) ⟨h₁, rfl⟩
    have eq2 : (c₂, z₂) = q := hq (c₂, z₂) ⟨h₂, heq.symm⟩
    rcases Prod.mk.inj (eq1.trans eq2.symm) with ⟨rfl, rfl⟩
    rfl
  · intro x _
    obtain ⟨⟨c, z⟩, ⟨hz, hmx⟩, -⟩ := P.cover x
    exact ⟨⟨c, z⟩, by simp [hz], hmx⟩

theorem sum_sites [NeZero L] (F : TorusSite d L → ℝ) : ∑ c, ∑ x ∈ P.sites c, F x = ∑ x, F x := by
  calc ∑ c, ∑ x ∈ P.sites c, F x
      = ∑ c, ∑ z ∈ box (P.lo c) (P.hi c) 0, F (move 0 z) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [sites]
        exact Finset.sum_image (fun z hz z' hz' h => P.inj c hz hz' h)
    _ = ∑ x, F x := P.sum_eq F

/-- The volume of a cell. -/
theorem card_ge (c : Fin P.card) : ((R : ℝ) / 2) ^ d ≤ (P.sites c).card := by
  have hcard : (P.sites c).card = ∏ j : Fin d, (Finset.Icc (P.lo c j) (P.hi c j)).card := by
    rw [sites, Finset.card_image_of_injOn (P.inj c), box, Fintype.card_piFinset]
    simp only [Nat.cast_zero, sub_zero, add_zero]
  have hside : ∀ j : Fin d, (R : ℝ) / 2 ≤ ((Finset.Icc (P.lo c j) (P.hi c j)).card : ℝ) := by
    intro j
    obtain ⟨hlo, hR, -⟩ := P.side c j
    have hcard_int : ((Finset.Icc (P.lo c j) (P.hi c j)).card : ℤ) = P.hi c j - P.lo c j + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      omega
    have hR_int : (R : ℤ) ≤ 2 * ((Finset.Icc (P.lo c j) (P.hi c j)).card : ℤ) := by
      rw [hcard_int]
      exact hR
    have hR_real : ((R : ℤ) : ℝ) ≤ ((2 * ((Finset.Icc (P.lo c j) (P.hi c j)).card : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr hR_int
    push_cast at hR_real
    linarith
  rw [hcard, Nat.cast_prod]
  calc ((R : ℝ) / 2) ^ d
      = ∏ _j : Fin d, ((R : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin d, ((Finset.Icc (P.lo c j) (P.hi c j)).card : ℝ) :=
        prod_le_prod_real Finset.univ (fun _ => (R : ℝ) / 2)
          (fun j => ((Finset.Icc (P.lo c j) (P.hi c j)).card : ℝ))
          (fun _ _ => by positivity) (fun j _ => hside j)

/-- The volumes of the cells have the sum `L ^ d`. -/
theorem sum_card [NeZero L] : ∑ c, ((P.sites c).card : ℝ) = (L : ℝ) ^ d := by
  have h := P.sum_sites (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  have hcard : Fintype.card (TorusSite d L) = L ^ d := by
    rw [Fintype.card_congr (Equiv.refl _ : TorusSite d L ≃ (Fin d → ZMod L)),
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [h, hcard, Nat.cast_pow]

/-- **The enlarged cells overlap a bounded number of times.** -/
theorem sum_le (d : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (L R : ℕ) [NeZero L] (P : Cells d L R), 1 ≤ R →
    ∀ F : TorusSite d L → ℝ, (∀ x, 0 ≤ F x) →
      ∑ c, ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) ≤ K * ∑ x, F x := by
  refine ⟨(26 : ℝ) ^ d, ?_, ?_⟩
  · induction d with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith
  intro L R _ P hR F hF
  let V : Finset (Fin d → ℤ) := box 0 0 (6 * R)
  have hcell : ∀ c : Fin P.card,
      ((R : ℝ) / 2) ^ d * ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) ≤
        ∑ w ∈ box (P.lo c) (P.hi c) 0, ∑ v ∈ V, F (move 0 (w + v)) := by
    intro c
    have hterm : ∀ w ∈ box (P.lo c) (P.hi c) 0,
        ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) ≤ ∑ v ∈ V, F (move 0 (w + v)) := by
      intro w hw
      have hsub : (box (P.lo c) (P.hi c) (2 * R)).image (fun z => z - w) ⊆ V := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
        dsimp only [V]
        rw [mem_box] at hw hz ⊢
        intro j
        have hwj := hw j
        have hzj := hz j
        have hsj := P.side c j
        simp only [Pi.zero_apply, Pi.sub_apply, Nat.cast_zero, sub_zero, add_zero, zero_sub,
          zero_add] at hwj ⊢
        push_cast at hzj ⊢
        omega
      have hinj : Set.InjOn (fun z : Fin d → ℤ => z - w)
          (box (P.lo c) (P.hi c) (2 * R) : Finset _) := by
        intro z₁ _ z₂ _ h
        have h' : (z₁ - w) + w = (z₂ - w) + w := congrArg (· + w) h
        calc z₁ = (z₁ - w) + w := by abel
          _ = (z₂ - w) + w := h'
          _ = z₂ := by abel
      calc ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z)
          = ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 (w + (z - w))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [show w + (z - w) = z by abel]
        _ = ∑ v ∈ (box (P.lo c) (P.hi c) (2 * R)).image (fun z => z - w), F (move 0 (w + v)) := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ v ∈ V, F (move 0 (w + v)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _)
    have hcard_box : ((R : ℝ) / 2) ^ d ≤ ((box (P.lo c) (P.hi c) 0).card : ℝ) := by
      have h1 := P.card_ge c
      rw [sites, Finset.card_image_of_injOn (P.inj c)] at h1
      exact h1
    have hsum_nonneg : 0 ≤ ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) :=
      Finset.sum_nonneg fun _ _ => hF _
    calc ((R : ℝ) / 2) ^ d * ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z)
        ≤ ((box (P.lo c) (P.hi c) 0).card : ℝ) *
            ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) :=
          mul_le_mul_of_nonneg_right hcard_box hsum_nonneg
      _ = ∑ _w ∈ box (P.lo c) (P.hi c) 0,
            ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ box (P.lo c) (P.hi c) 0, ∑ v ∈ V, F (move 0 (w + v)) :=
          Finset.sum_le_sum hterm
  have hVcard : V.card = (12 * R + 1) ^ d := by
    dsimp only [V]
    rw [box, Fintype.card_piFinset]
    simp only [Pi.zero_apply, zero_sub, zero_add, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show ((6 * R : ℕ) : ℤ) + 1 - -((6 * R : ℕ) : ℤ) = ((12 * R + 1 : ℕ) : ℤ) by
      push_cast; ring]
    rfl
  have hVle : (V.card : ℝ) ≤ (26 : ℝ) ^ d * ((R : ℝ) / 2) ^ d := by
    rw [hVcard, Nat.cast_pow, ← mul_pow]
    gcongr
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast
    linarith
  have hpos : 0 < ((R : ℝ) / 2) ^ d := by
    have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
    positivity
  have hmain : ((R : ℝ) / 2) ^ d * ∑ c, ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) ≤
      ((R : ℝ) / 2) ^ d * ((26 : ℝ) ^ d * ∑ x, F x) := by
    calc ((R : ℝ) / 2) ^ d * ∑ c, ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z)
        = ∑ c, ((R : ℝ) / 2) ^ d * ∑ z ∈ box (P.lo c) (P.hi c) (2 * R), F (move 0 z) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ c, ∑ w ∈ box (P.lo c) (P.hi c) 0, ∑ v ∈ V, F (move 0 (w + v)) :=
          Finset.sum_le_sum fun c _ => hcell c
      _ = ∑ c, ∑ v ∈ V, ∑ w ∈ box (P.lo c) (P.hi c) 0, F (move 0 (w + v)) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ v ∈ V, ∑ c, ∑ w ∈ box (P.lo c) (P.hi c) 0, F (move 0 (w + v)) :=
          Finset.sum_comm
      _ = ∑ v ∈ V, ∑ x : TorusSite d L, F (move x v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have h1 : ∑ c, ∑ w ∈ box (P.lo c) (P.hi c) 0, F (move 0 (w + v)) =
              ∑ c, ∑ w ∈ box (P.lo c) (P.hi c) 0, F (move (move 0 w) v) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
            rw [move_add]
          rw [h1]
          exact P.sum_eq (fun x => F (move x v))
      _ = ∑ v ∈ V, ∑ x : TorusSite d L, F x := by
          refine Finset.sum_congr rfl fun v _ => ?_
          exact Fintype.sum_equiv (moveEquiv v) (fun x => F (move x v)) F (fun _ => rfl)
      _ = (V.card : ℝ) * ∑ x : TorusSite d L, F x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((26 : ℝ) ^ d * ((R : ℝ) / 2) ^ d) * ∑ x : TorusSite d L, F x :=
          mul_le_mul_of_nonneg_right hVle (Finset.sum_nonneg fun _ _ => hF _)
      _ = ((R : ℝ) / 2) ^ d * ((26 : ℝ) ^ d * ∑ x : TorusSite d L, F x) := by ring
  exact le_of_mul_le_mul_left hmain hpos

end Cells

end HeisenbergDyson.Torus
