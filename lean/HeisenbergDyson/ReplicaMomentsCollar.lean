-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ReplicaMomentsCopies
public import HeisenbergDyson.TorusLimit
public import HeisenbergDyson.Collar
public import HeisenbergDyson.Rate

@[expose] public section

/-!
# The collar identity on the spins

The compression of the collar identity: the squares of the generators give an exchange term, the sum of
all translates of the observable of the rate function without field, and a constant.
-/

noncomputable section
open scoped Classical BigOperators Matrix NNReal
open Filter Topology HeisenbergFerromagnet OAI.Heisenberg HeisenbergDyson.LeeYang

namespace HeisenbergDyson

open HeisenbergDyson.Main (eq_of_residues)

/-! ### Any choice of the instances on the configurations -/

section Instances

variable {X Y : Type} [Fintype X] [Fintype Y] {ℓ : ℕ}

lemma placed_sq {ι : Y → X} (hι : Function.Injective ι) [F : Fintype (Y → Fin (ℓ + 1))]
    [E : DecidableEq (Y → Fin (ℓ + 1))] [F' : Fintype (X → Fin (ℓ + 1))]
    [E' : DecidableEq (X → Fin (ℓ + 1))] (A : Observable Y ℓ) :
    placed ι (A ^ 2) = placed ι A ^ 2 := by
  rw [sq, sq, placed_mul' hι]

lemma compress_slotSum_mul' [F : Fintype ((X × Fin ℓ) → Bool)] [F' : Fintype (X → Fin (ℓ + 1))]
    (v w : X → ℝ) (a b : Fin 3) :
    compress ℓ (slotSum (fun i : X × Fin ℓ => v i.1) a * slotSum (fun i : X × Fin ℓ => w i.1) b) =
      (spinField ℓ a fun x => (v x : ℂ)) * spinField ℓ b fun x => (w x : ℂ) := by
  have h := compress_slotSum_mul (ℓ := ℓ) v w a b
  convert h using 1
  · congr!
  · congr!

lemma compress_slotSum_sq [F : Fintype ((X × Fin ℓ) → Bool)] [E : DecidableEq ((X × Fin ℓ) → Bool)]
    [F' : Fintype (X → Fin (ℓ + 1))] [E' : DecidableEq (X → Fin (ℓ + 1))] (v : X → ℝ) (a : Fin 3) :
    compress ℓ (slotSum (fun i : X × Fin ℓ => v i.1) a ^ 2) =
      (spinField ℓ a fun x => (v x : ℂ)) ^ 2 := by
  rw [sq, sq, compress_slotSum_mul']

lemma compress_one' [E : DecidableEq ((X × Fin ℓ) → Bool)] [E' : DecidableEq (X → Fin (ℓ + 1))] :
    compress (X := X) ℓ (1 : Matrix ((X × Fin ℓ) → Bool) ((X × Fin ℓ) → Bool) ℂ) = 1 := by
  have h := compress_one (X := X) (ℓ := ℓ)
  convert h using 1
  · congr!
  · congr!

end Instances

variable {d ℓ L : ℕ} [NeZero L]

/-! ### Cubes on the torus -/

/-- The component `a` of the total spin of the cube `{0, ..., n}^d`, moved by `y`. -/
def cubeSpin (ℓ n : ℕ) (a : Fin 3) (y : TorusSite d L) : Observable (TorusSite d L) ℓ :=
  ∑ u ∈ corner d n, atSite (y + fun j => (u j : ZMod L)) (spinMatrix ℓ a)

/-- The number of points of the cube at `y` over the site `x`. -/
private def cubeCount (n : ℕ) (y x : TorusSite d L) : ℝ :=
  ∑ u ∈ corner d n, if y + (fun j => (u j : ZMod L)) = x then 1 else 0

private lemma cubeCoef_eq (n : ℕ) (y : TorusSite d L) :
    cubeCoef ℓ n y = fun i => cubeCount n y i.1 := rfl

private lemma spinField_cube (n : ℕ) (a : Fin 3) (y : TorusSite d L) :
    (spinField ℓ a fun x => (cubeCount n y x : ℂ)) = cubeSpin ℓ n a y := by
  unfold spinField cubeCount cubeSpin
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (y + fun j => (u j : ZMod L))]
  · simp
  · intro x _ hx
    simp [hx.symm]
  · simp

private lemma onTorus_corner_injective {W : ℕ} (hW : W < L) (y : TorusSite d L) :
    Function.Injective (onTorus (Δ := corner d W) L y) := by
  intro u v h
  refine Subtype.ext (eq_of_residues (L := L) (fun i => ?_) (add_left_cancel h))
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp u.2 i)
  have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp v.2 i)
  rw [abs_lt]
  constructor <;> omega

lemma corner_subset {n W : ℕ} (h : n ≤ W) : corner d n ⊆ corner d W :=
  Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc_right (by exact_mod_cast h)

private lemma placed_coreSum {n W : ℕ} (hn : n ≤ W) (hW : W < L) (a : Fin 3) (y : TorusSite d L) :
    placed (onTorus L y) (coreSum ℓ n W a) = cubeSpin ℓ n a y := by
  have h0 : placed (onTorus L y) (0 : Observable (corner d W) ℓ) = 0 := by
    ext σ τ
    simp [placed]
  have h1 (x : corner d W) : placed (onTorus L y)
      (if x.1 ∈ corner d n then atSite x (spinMatrix ℓ a) else 0) =
        if x.1 ∈ corner d n then atSite (y + fun j => (x.1 j : ZMod L)) (spinMatrix ℓ a) else 0 := by
    split_ifs
    · exact placed_atSite (onTorus_corner_injective hW y) x _
    · exact h0
  rw [coreSum, placed_sum_siteEnergy, Finset.sum_congr rfl fun x _ => h1 x,
    Finset.sum_coe_sort (corner d W) fun u : Fin d → ℤ => if u ∈ corner d n then
      atSite (y + fun j => (u j : ZMod L)) (spinMatrix ℓ a) else 0,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr (corner_subset hn), cubeSpin]

/-- **The sum of the translates of the observable of the rate function.** -/
lemma torusSum_rateObs {b W : ℕ} (hb : b ≤ W) (hW : W < L) (D x : ℝ) :
    torusSum L (rateObs d ℓ b W D x) =
      ((-((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℝ) : ℂ) • ∑ y : TorusSite d L, cubeSpin ℓ b 1 y ^ 2 -
        ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) •
          ∑ y : TorusSite d L, (cubeSpin ℓ W 0 y ^ 2 + cubeSpin ℓ W 2 y ^ 2) +
        (x : ℂ) • ∑ y : TorusSite d L, cubeSpin ℓ 0 1 y := by
  have h (y : TorusSite d L) : placed (onTorus L y) (rateObs d ℓ b W D x) =
      ((-((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℝ) : ℂ) • cubeSpin ℓ b 1 y ^ 2 -
        ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (cubeSpin ℓ W 0 y ^ 2 + cubeSpin ℓ W 2 y ^ 2) +
        (x : ℂ) • cubeSpin ℓ 0 1 y := by
    have hι := onTorus_corner_injective hW y
    rw [rateObs, placed_add, placed_sub, placed_smul_siteEnergy, placed_smul_siteEnergy, placed_smul_siteEnergy, placed_add,
      placed_sq hι, placed_sq hι, placed_sq hι, placed_coreSum hb hW, placed_coreSum le_rfl hW,
      placed_coreSum le_rfl hW, placed_coreSum (Nat.zero_le W) hW]
  rw [torusSum, Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]

private lemma corner_zero : corner d 0 = {0} := by
  ext u
  simp only [corner, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    have := h i
    simp only [Pi.zero_apply]
    omega
  · rintro rfl i
    simp

private lemma cubeSpin_zero (a : Fin 3) (y : TorusSite d L) :
    cubeSpin ℓ 0 a y = atSite y (spinMatrix ℓ a) := by
  rw [cubeSpin, corner_zero, Finset.sum_singleton]
  congr 1
  funext j
  simp

/-- The sum of the cubes of one site is the total spin. -/
lemma sum_cubeSpin_zero (a : Fin 3) :
    ∑ y : TorusSite d L, cubeSpin ℓ 0 a y = totalSpin ℓ a := by
  simp only [cubeSpin_zero]
  rfl

private lemma compress_cube_sq (n : ℕ) (a : Fin 3) (y : TorusSite d L) :
    compress ℓ (slotSum (cubeCoef ℓ n y) a ^ 2) = cubeSpin ℓ n a y ^ 2 := by
  rw [cubeCoef_eq, compress_slotSum_sq, spinField_cube]

private lemma compress_cube_dot (x y : TorusSite d L) :
    compress ℓ (∑ a : Fin 3, slotSum (cubeCoef ℓ 0 x) a * slotSum (cubeCoef ℓ 0 y) a) =
      spinDot ℓ x y := by
  rw [compress_sum, spinDot]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cubeCoef_eq, cubeCoef_eq, compress_slotSum_mul', spinField_cube, spinField_cube, cubeSpin_zero,
    cubeSpin_zero]
  congr!

/-- The field term of the observable is the total spin. -/
lemma torusSum_line {b W : ℕ} (hb : b ≤ W) (hW : W < L) (D x : ℝ) :
    torusSum L (rateObs d ℓ b W D x) =
      torusSum L (rateObs d ℓ b W D 0) + (x : ℂ) • totalSpin ℓ 1 := by
  rw [torusSum_rateObs hb hW, torusSum_rateObs hb hW, sum_cubeSpin_zero, Complex.ofReal_zero,
    zero_smul, add_zero]

/-- **The collar identity on the spins.** -/
theorem compress_collar (C : FiniteRangeCoupling d) {b W : ℕ} (hb : b ≤ W) (hW : W < L)
    (D c κ : ℝ) (m : ℕ) :
    compress C.S_twice ((c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
            ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
              slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) -
          (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) •
            (∑ y : TorusSite d L, slotSum (cubeCoef C.S_twice b y) 1 ^ 2) -
          ((D / (((W : ℝ) + 1) ^ d) ^ 2 : ℝ) : ℂ) • (∑ y : TorusSite d L,
            (slotSum (cubeCoef C.S_twice W y) 0 ^ 2 + slotSum (cubeCoef C.S_twice W y) 2 ^ 2)) +
          ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1) =
      (c : ℂ) • (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
          spinDot C.S_twice x (x + fun j => (u j : ZMod L))) +
        torusSum L (rateObs d C.S_twice b W D 0) + ((κ * (L : ℝ) ^ d : ℝ) : ℂ) • 1 := by
  have h1 : compress C.S_twice (∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
      ∑ a : Fin 3, slotSum (cubeCoef C.S_twice 0 x) a *
        slotSum (cubeCoef C.S_twice 0 (x + fun j => (u j : ZMod L))) a) =
      ∑ x : TorusSite d L, ∑ u ∈ C.support, (collarWeight C m u : ℂ) •
        spinDot C.S_twice x (x + fun j => (u j : ZMod L)) := by
    rw [compress_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [compress_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [compress_smul, compress_cube_dot]
  have h2 : (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℂ) = (((((b : ℝ) + 1) ^ d) ^ 2)⁻¹ : ℝ) := by push_cast; rfl
  rw [compress_add, compress_sub, compress_sub, compress_smul, compress_smul, compress_smul,
    compress_smul, compress_one', h1, compress_sum, compress_sum, torusSum_rateObs hb hW, h2,
    Complex.ofReal_neg, Complex.ofReal_zero, zero_smul, add_zero, neg_smul]
  simp only [compress_add, compress_cube_sq]
  abel

end HeisenbergDyson
