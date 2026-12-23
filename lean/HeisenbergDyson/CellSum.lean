-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFine
public import HeisenbergDyson.TorusExit
public import HeisenbergDyson.HoleExit

@[expose] public section

/-!
# The fluctuation in one cell

In a fixed picture the values of a function at the holes over a box differ from a constant by at most a
multiple of the energy near the box, up to the holes with a flag near them and the holes in a small class.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.SparseWitness
open HeisenbergDyson.Holes (box)

namespace HeisenbergDyson.Torus.TorusRound

variable {k : ℕ}

/-- The hole `i` has a flag within the distance `ρ`, or it is linked to at most `N` holes. -/
def Exceptional {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) [NeZero L] {δ θ : ℝ}
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (base : Fin (P.last r + 1) → Bool) (D h : ℕ)
    (ρ N : ℝ) (i : P.Hole r base) : Prop :=
  (∃ w, dist (pos w) (pos i.1.1) ≤ ρ ∧ P.Flag r base D h w) ∨
    (Nat.card {j // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ) ≤ N

private lemma two_le_dim (C : FiniteRangeCoupling (k + 1)) : 2 ≤ k + 1 := by
  have := C.hd
  omega

/-! ### Elementary algebra and real-power estimates -/

private lemma sq_sub_le_two_mul_add (a b c : ℝ) :
    (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b + c)]

private lemma abs_clamp_le_one (c' : ℝ) : |max (-1 : ℝ) (min 1 c')| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma sq_sub_clamp_le {a : ℝ} (ha : |a| ≤ 1) (c' : ℝ) :
    (a - max (-1 : ℝ) (min 1 c')) ^ 2 ≤ (a - c') ^ 2 := by
  rw [abs_le] at ha
  rcases le_total c' (-1) with h1 | h1
  · have h2 : c' ≤ 1 := by linarith
    rw [min_eq_right h2, max_eq_left h1]
    nlinarith
  · rcases le_total c' 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      nlinarith

private lemma one_le_rpow_nu (k R : ℕ) (hR : 1 ≤ R) :
    (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) :=
  Real.one_le_rpow (by exact_mod_cast hR) (by positivity)

private lemma rpow_nu_le_sqrt (k R : ℕ) (hR : 1 ≤ R) :
    (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) ≤ Real.sqrt (R : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR)
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hdiv : (1 : ℝ) / (100 * ((k + 1 : ℕ) : ℝ)) ≤ (1 : ℝ) / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma rpow_nu_pow (k R : ℕ) (hR : 1 ≤ R) :
    ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) = (R : ℝ) ^ ((1 : ℝ) / 100) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk]

private lemma rpow_nu_pow_sq_le (k R : ℕ) (hR : 1 ≤ R) :
    ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) *
        ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) ≤
      (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
  rw [rpow_nu_pow k R hR]
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [← Real.rpow_add hR0]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by norm_num)

private lemma two_mul_J_le_rpow_nu (k J R : ℕ) (hR : (2 * J) ^ (100 * (k + 1)) ≤ R) :
    2 * (J : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) := by
  have hpow : (2 * (J : ℝ)) ^ (100 * (k + 1)) ≤ (R : ℝ) := by
    have hcast : (((2 * J) ^ (100 * (k + 1)) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    simpa [Nat.cast_pow, Nat.cast_mul] using hcast
  have hle := Real.rpow_le_rpow (by positivity) hpow
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (100 * (k + 1 : ℕ)))
  have hcancel :
      ((2 * (J : ℝ)) ^ (100 * (k + 1))) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) = 2 * (J : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hexp : ((100 * (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (100 * (k + 1 : ℕ))) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [hexp, Real.rpow_one]
  linarith

private lemma eight_mul_rho_add_le (k D' R : ℕ) (K₁' : ℝ) (hK₁' : 1 ≤ K₁')
    (hR1 : 1 ≤ R) (hR2 : 16 * (2 * D' + 1) ≤ R) (hR3 : ⌈(16 * K₁') ^ 2⌉₊ ≤ R) :
    8 * (⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ + 2 * D') ≤ R := by
  set n : ℝ := (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))
  have hn_le : n ≤ Real.sqrt (R : ℝ) := rpow_nu_le_sqrt k R hR1
  have hsq : (16 * K₁') ^ 2 ≤ (R : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hR3)
  have h16 : 16 * K₁' ≤ Real.sqrt (R : ℝ) := Real.le_sqrt_of_sq_le hsq
  have hmul : 16 * K₁' * Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have h := mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg (R : ℝ))
    rwa [Real.mul_self_sqrt (by positivity)] at h
  have hKn : K₁' * n ≤ K₁' * Real.sqrt (R : ℝ) :=
    mul_le_mul_of_nonneg_left hn_le (by linarith)
  have hceil : (⌈K₁' * n⌉₊ : ℝ) < K₁' * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD' : 16 * (2 * (D' : ℝ) + 1) ≤ (R : ℝ) := by exact_mod_cast hR2
  have htot : ((8 * (⌈K₁' * n⌉₊ + 2 * D') : ℕ) : ℝ) ≤ (R : ℝ) := by
    push_cast
    linarith
  exact_mod_cast htot

/-! ### Boxes, cubes, and lattice floor division -/

private lemma mem_box_iff' {d : ℕ} (lo hi : Fin d → ℤ) (r : ℕ) (z : Fin d → ℤ) :
    z ∈ box lo hi r ↔ ∀ j, lo j - (r : ℤ) ≤ z j ∧ z j ≤ hi j + (r : ℤ) := by
  simp only [HeisenbergDyson.Holes.box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma mem_cube_iff' {d : ℕ} (x : Fin d → ℤ) (r : ℕ) (z : Fin d → ℤ) :
    z ∈ HeisenbergDyson.Paths.cube x r ↔ ∀ j, x j - (r : ℤ) ≤ z j ∧ z j ≤ x j + (r : ℤ) := by
  simp [HeisenbergDyson.Paths.cube, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma box_subset_of_le {d : ℕ} (lo hi : Fin d → ℤ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    box lo hi r₁ ⊆ box lo hi r₂ := by
  intro z hz
  rw [mem_box_iff'] at hz ⊢
  intro j
  have hzj := hz j
  omega

private lemma mem_cube_of_dist_le {d : ℕ} {x z : Fin d → ℤ} {r : ℕ}
    (h : dist x z ≤ (r : ℝ)) : z ∈ HeisenbergDyson.Paths.cube x r := by
  rw [OAI.Heisenberg.Geometry.dist_le_iff_mem_ball] at h
  rw [mem_cube_iff']
  intro j
  have hj := h j
  rw [abs_le] at hj
  omega

private lemma card_Icc_symm_le (a : ℤ) (r : ℕ) :
    (Finset.Icc (a - (r : ℤ)) (a + (r : ℤ))).card ≤ 2 * r + 1 := by
  have h := Finset.card_le_card_of_injOn (fun z : ℤ => (z - (a - (r : ℤ))).toNat)
    (s := Finset.Icc (a - (r : ℤ)) (a + (r : ℤ))) (t := Finset.range (2 * r + 1))
    (fun z hz => by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hz ⊢
      have h1 : ((z - (a - (r : ℤ))).toNat : ℤ) = z - (a - (r : ℤ)) :=
        Int.toNat_of_nonneg (by omega)
      omega)
    (fun z₁ hz₁ z₂ hz₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hz₁ hz₂
      dsimp only at heq
      have h1 : ((z₁ - (a - (r : ℤ))).toNat : ℤ) = z₁ - (a - (r : ℤ)) :=
        Int.toNat_of_nonneg (by omega)
      have h2 : ((z₂ - (a - (r : ℤ))).toNat : ℤ) = z₂ - (a - (r : ℤ)) :=
        Int.toNat_of_nonneg (by omega)
      have heq' : ((z₁ - (a - (r : ℤ))).toNat : ℤ) = ((z₂ - (a - (r : ℤ))).toNat : ℤ) :=
        congrArg Nat.cast heq
      omega)
  simpa using h

private lemma card_cube_le {d : ℕ} (x : Fin d → ℤ) (r : ℕ) :
    (HeisenbergDyson.Paths.cube x r).card ≤ (2 * r + 1) ^ d := by
  rw [HeisenbergDyson.Paths.cube, Fintype.card_piFinset]
  calc
    ∏ j : Fin d, (Finset.Icc (x j - (r : ℤ)) (x j + (r : ℤ))).card
      ≤ ∏ _j : Fin d, (2 * r + 1) := Finset.prod_le_prod' fun j _ => card_Icc_symm_le (x j) r
    _ = (2 * r + 1) ^ d := by simp

private lemma int_mul_ediv_add_emod (a b : ℤ) : b * (a / b) + a % b = a := by
  have h := EuclideanDomain.div_add_mod a b
  first | exact h | (rw [mul_comm] at h; exact h)

private def fl (J : ℕ) (z : Fin (k + 1) → ℤ) : Fin (k + 1) → ℤ :=
  fun j => z j / (J : ℤ)

private lemma abs_sub_mul_fl_le (J : ℕ) (hJ : 1 ≤ J) (z : Fin (k + 1) → ℤ) (j : Fin (k + 1)) :
    |z j - (J • fl J z) j| ≤ (J : ℤ) := by
  simp only [fl, Pi.smul_apply, nsmul_eq_mul]
  have hdiv := int_mul_ediv_add_emod (z j) (J : ℤ)
  have h0 : 0 ≤ z j % (J : ℤ) := Int.emod_nonneg (z j) (by omega)
  have hlt : z j % (J : ℤ) < (J : ℤ) := Int.emod_lt_of_pos (z j) (by omega)
  rw [abs_le]
  omega

private lemma dist_move_fl_le {L : ℕ} [NeZero L] (J : ℕ) (hJ : 1 ≤ J) (z : Fin (k + 1) → ℤ) :
    dist (pos (move (0 : TorusSite (k + 1) L) z))
      (pos (move (0 : TorusSite (k + 1) L) (J • fl J z))) ≤ (J : ℝ) := by
  calc
    dist (pos (move (0 : TorusSite (k + 1) L) z))
        (pos (move (0 : TorusSite (k + 1) L) (J • fl J z)))
      ≤ ‖z - J • fl J z‖ := dist_move_le 0 z (J • fl J z)
    _ = dist z (J • fl J z) := (dist_eq_norm z (J • fl J z)).symm
    _ ≤ (J : ℝ) := by
      rw [OAI.Heisenberg.Geometry.dist_le_iff_mem_ball]
      intro j
      have h := abs_sub_mul_fl_le J hJ z j
      rwa [abs_sub_comm] at h

private lemma abs_ediv_sub_le (a b : ℤ) {J : ℕ} (hJ : 1 ≤ J) (h : |a - b| ≤ 8) :
    |a / (J : ℤ) - b / (J : ℤ)| ≤ 8 := by
  have hJ' : (1 : ℤ) ≤ (J : ℤ) := by exact_mod_cast hJ
  have ha := int_mul_ediv_add_emod a (J : ℤ)
  have hb := int_mul_ediv_add_emod b (J : ℤ)
  have ha0 : 0 ≤ a % (J : ℤ) := Int.emod_nonneg a (by omega)
  have halt : a % (J : ℤ) < (J : ℤ) := Int.emod_lt_of_pos a (by omega)
  have hb0 : 0 ≤ b % (J : ℤ) := Int.emod_nonneg b (by omega)
  have hblt : b % (J : ℤ) < (J : ℤ) := Int.emod_lt_of_pos b (by omega)
  rw [abs_le] at h ⊢
  have h1 : (J : ℤ) * (a / (J : ℤ) - b / (J : ℤ)) < (J : ℤ) * 9 := by
    rw [mul_sub]
    linarith
  have h2 : (J : ℤ) * (b / (J : ℤ) - a / (J : ℤ)) < (J : ℤ) * 9 := by
    rw [mul_sub]
    linarith
  have h1' : a / (J : ℤ) - b / (J : ℤ) < 9 := lt_of_mul_lt_mul_left h1 (by omega)
  have h2' : b / (J : ℤ) - a / (J : ℤ) < 9 := lt_of_mul_lt_mul_left h2 (by omega)
  omega

private lemma dist_le_mul_dist_fl (z w : Fin (k + 1) → ℤ) {J : ℕ} (hJ : 1 ≤ J) :
    dist z w ≤ (J : ℝ) * dist (fl J z) (fl J w) + (J : ℝ) := by
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hle : dist (fl J z j) (fl J w j) ≤ dist (fl J z) (fl J w) :=
    dist_le_pi_dist (fl J z) (fl J w) j
  rw [Int.dist_eq] at hle ⊢
  set rz : ℤ := z j % (J : ℤ)
  set rw_ : ℤ := w j % (J : ℤ)
  have hz : (J : ℤ) * fl J z j + rz = z j := int_mul_ediv_add_emod (z j) (J : ℤ)
  have hw : (J : ℤ) * fl J w j + rw_ = w j := int_mul_ediv_add_emod (w j) (J : ℤ)
  have hz0 : 0 ≤ rz := Int.emod_nonneg (z j) (by omega)
  have hzlt : rz < (J : ℤ) := Int.emod_lt_of_pos (z j) (by omega)
  have hw0 : 0 ≤ rw_ := Int.emod_nonneg (w j) (by omega)
  have hwlt : rw_ < (J : ℤ) := Int.emod_lt_of_pos (w j) (by omega)
  have hzR : (z j : ℝ) = (J : ℝ) * (fl J z j : ℝ) + (rz : ℝ) := by
    exact_mod_cast hz.symm
  have hwR : (w j : ℝ) = (J : ℝ) * (fl J w j : ℝ) + (rw_ : ℝ) := by
    exact_mod_cast hw.symm
  have hz0R : (0 : ℝ) ≤ (rz : ℝ) := by exact_mod_cast hz0
  have hzltR : (rz : ℝ) < (J : ℝ) := by exact_mod_cast hzlt
  have hw0R : (0 : ℝ) ≤ (rw_ : ℝ) := by exact_mod_cast hw0
  have hwltR : (rw_ : ℝ) < (J : ℝ) := by exact_mod_cast hwlt
  have hJR : (0 : ℝ) ≤ (J : ℝ) := by positivity
  rw [abs_le] at hle ⊢
  have hmul1 : -((J : ℝ) * dist (fl J z) (fl J w)) ≤ (J : ℝ) * ((fl J z j : ℝ) - (fl J w j : ℝ)) := by
    nlinarith
  have hmul2 : (J : ℝ) * ((fl J z j : ℝ) - (fl J w j : ℝ)) ≤ (J : ℝ) * dist (fl J z) (fl J w) := by
    nlinarith
  constructor <;> linarith

/-! ### Step 1: Bad sites and fine sites -/

private lemma flag_mono {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {base : Fin (P.last r + 1) → Bool} {D₁ D₂ h : ℕ} (hD : D₁ ≤ D₂) {x : TorusSite (k + 1) L}
    (hf : P.Flag r base D₁ h x) : P.Flag r base D₂ h x := by
  rcases hf with ⟨t, hm, hat, h1 | h2 | ⟨t', hne, hm', ⟨w, hdist, hat'⟩, hr1, hr2⟩⟩
  · exact ⟨t, hm, hat, Or.inl h1⟩
  · exact ⟨t, hm, hat, Or.inr (Or.inl h2)⟩
  · exact ⟨t, hm, hat, Or.inr (Or.inr ⟨t', hne, hm',
      ⟨w, le_trans hdist (by exact_mod_cast hD), hat'⟩, hr1, hr2⟩)⟩

private def badSet {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B]
    {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    (base : Fin (P.last r + 1) → Bool) (M J E h : ℕ)
    (lo hi : Fin (k + 1) → ℤ) (R : ℕ) : Set (Fin (k + 1) → ℤ) :=
  {z | z ∈ box lo hi R ∧ P.BadNear r base M J (E * J) h (move 0 (J • fl J z))}

private lemma fine_of_not_mem_badSet {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {base : Fin (P.last r + 1) → Bool} {M J E D' h R : ℕ} (hJ : 1 ≤ J)
    (hEJ : 2 * D' + J ≤ E * J) {lo hi : Fin (k + 1) → ℤ} {z : Fin (k + 1) → ℤ}
    (hz : z ∈ box lo hi R) (hzZ : z ∉ badSet P r base M J E h lo hi R) :
    P.Fine r base M J (2 * D') h (move 0 z) := by
  have hnb : ¬ P.BadNear r base M J (E * J) h (move 0 (J • fl J z)) :=
    fun hb => hzZ ⟨hz, hb⟩
  intro y hy
  have hdist : dist (pos y) (pos (move (0 : TorusSite (k + 1) L) (J • fl J z))) ≤ ((E * J : ℕ) : ℝ) := by
    have h1 := dist_move_fl_le (L := L) J hJ z
    have h2 : dist (pos y) (pos (move (0 : TorusSite (k + 1) L) (J • fl J z))) ≤
        dist (pos y) (pos (move 0 z)) +
          dist (pos (move (0 : TorusSite (k + 1) L) z))
            (pos (move (0 : TorusSite (k + 1) L) (J • fl J z))) :=
      dist_triangle _ _ _
    have h3 : ((2 * D' : ℕ) : ℝ) + (J : ℝ) ≤ ((E * J : ℕ) : ℝ) := by
      exact_mod_cast hEJ
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hthin; exact hnb ⟨y, hdist, Or.inl hthin⟩
  · intro hchain; exact hnb ⟨y, hdist, Or.inr (Or.inl hchain)⟩
  · intro hflag
    exact hnb ⟨y, hdist, Or.inr (Or.inr (flag_mono P r (by omega : 2 * D' ≤ E * J) hflag))⟩

/-! ### Step 2: Clusters of `badSet` have small diameter -/

private lemma exists_path_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ (p : ℕ → α) (m : ℕ), p 0 = a ∧ p m = b ∧ ∀ i < m, R (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨fun _ => a, 0, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail c d _ hstep ih =>
    rcases ih with ⟨p, m, hp0, hpm, hsteps⟩
    refine ⟨fun i => if i ≤ m then p i else d, m + 1, by simp [hp0], by simp, fun i hi => ?_⟩
    by_cases him : i < m
    · have h1 : i ≤ m := le_of_lt him
      have h2 : i + 1 ≤ m := him
      simpa [h1, h2] using hsteps i him
    · have him' : i = m := by omega
      subst him'
      simpa [hpm] using hstep

private lemma component_dist_le {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)
    {base : Fin (P.last r + 1) → Bool} {M J E h R : ℕ} (hJ : 1 ≤ J) (hJR : J ≤ R)
    (h2J : 2 * (J : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
    {lo hi : Fin (k + 1) → ℤ}
    (hcross : ∀ z ∈ box lo hi (2 * R), ¬ Crosses {w : Fin (k + 1) → ℤ |
      P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
        ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J)))
    {z w : Fin (k + 1) → ℤ} (hz : z ∈ badSet P r base M J E h lo hi R)
    (hw : w ∈ OAI.Heisenberg.LatticeComponents.Component (badSet P r base M J E h lo hi R) z) :
    dist z w ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) := by
  set Z := badSet P r base M J E h lo hi R
  set n : ℝ := (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))
  by_contra hgt
  push_neg at hgt
  obtain ⟨p, m, hp0, hpm, hsteps⟩ := exists_path_of_reflTransGen hw.2
  have hpZ : ∀ i ≤ m, p i ∈ Z := by
    intro i hi
    cases i with
    | zero => simpa [hp0] using hz
    | succ j => exact (hsteps j (by omega)).2.2
  set k₀ : Fin (k + 1) → ℤ := fl J z
  set q : ℕ → Fin (k + 1) → ℤ := fun i => fl J (p i) - k₀
  have hmem : J • k₀ ∈ box lo hi (2 * R) := by
    rw [mem_box_iff']
    intro j
    have hzj := (mem_box_iff' lo hi R z).mp hz.1 j
    have hflj := abs_sub_mul_fl_le J hJ z j
    rw [abs_le] at hflj
    dsimp only [k₀]
    omega
  apply hcross (J • k₀) hmem
  refine ⟨q, m, ?_, ?_, ?_, ?_⟩
  · simp [q, k₀, hp0]
  · intro i hi
    change P.BadNear r base M J (E * J) h (move (move 0 (J • k₀)) (J • q i))
    rw [move_add, ← smul_add]
    have hadd : k₀ + q i = fl J (p i) := add_sub_cancel k₀ (fl J (p i))
    rw [hadd]
    exact (hpZ i hi).2
  · intro i hi
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, OAI.Heisenberg.Geometry.dist_le_iff_mem_ball]
    intro j
    have hstep_j := (hsteps i hi).1 j
    have h8 := abs_ediv_sub_le (p (i + 1) j) (p i j) hJ hstep_j
    have heq : q (i + 1) j - q i j = p (i + 1) j / (J : ℤ) - p i j / (J : ℤ) := by
      dsimp [q, fl]
      ring
    rw [heq]
    simpa using h8
  · have hqdist : dist (q 0) (q m) = dist (fl J z) (fl J w) := by
      simp [q, hp0, hpm, dist_sub_right]
    rw [hqdist, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (J : ℝ))]
    have hzw := dist_le_mul_dist_fl z w hJ
    linarith

/-! ### Step 4: Comparing `nearEnergy` and `freeEnergy` with the box energy -/

private def boxEnergy {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) (δ θ : ℝ)
    (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ)
    (lo hi : Fin (k + 1) → ℤ) (R : ℕ) : ℝ :=
  ∑ z ∈ box lo hi (2 * R), ∑ i : P.Hole r base,
    if i.1.1 = move 0 z then P.energyAt r δ θ base u i else 0

private lemma energyAt_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
    (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ) (i : P.Hole r base) :
    0 ≤ P.energyAt r δ θ base u i := by
  have hst := P.step_stochastic (base := base) hr hθ hp
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hst.nonneg i j) (sq_nonneg _)

private lemma nearEnergy_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r δ θ base u i) (x : TorusSite (k + 1) L) (q : ℕ) :
    0 ≤ P.nearEnergy r δ θ base u x q := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact he i
  · exact le_rfl

private lemma boxEnergy_nonneg {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r δ θ base u i) (lo hi : Fin (k + 1) → ℤ) (R : ℕ) :
    0 ≤ boxEnergy P r δ θ base u lo hi R := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact he i
  · exact le_rfl

private lemma nearEnergy_mono_shift {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r δ θ base u i) {x y : TorusSite (k + 1) L} {q s q' : ℕ}
    (hxy : dist (pos y) (pos x) ≤ (s : ℝ)) (hqs : q + s ≤ q') :
    P.nearEnergy r δ θ base u y q ≤ P.nearEnergy r δ θ base u x q' := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    have htri := dist_triangle (pos i.1.1) (pos y) (pos x)
    have hcast : (q : ℝ) + (s : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqs
    linarith
  · exact he i
  · exact le_rfl

private lemma nearEnergy_le_sum_cube {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r δ θ base u i) (x : Fin (k + 1) → ℤ) (q : ℕ) :
    P.nearEnergy r δ θ base u (move 0 x) q ≤
      ∑ v ∈ HeisenbergDyson.Paths.cube 0 q, ∑ i : P.Hole r base,
        if i.1.1 = move 0 (x + v) then P.energyAt r δ θ base u i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hdist
  · obtain ⟨v, hv_move, hv_norm⟩ := exists_move (move (0 : TorusSite (k + 1) L) x) i.1.1
    have hv_mem : v ∈ HeisenbergDyson.Paths.cube 0 q := by
      apply mem_cube_of_dist_le
      rw [dist_zero_left, hv_norm]
      exact hdist
    have hsite : i.1.1 = move 0 (x + v) := by
      rw [← move_add, hv_move]
    have hsingle :
        (if i.1.1 = move 0 (x + v) then P.energyAt r δ θ base u i else 0) ≤
          ∑ w ∈ HeisenbergDyson.Paths.cube 0 q,
            if i.1.1 = move 0 (x + w) then P.energyAt r δ θ base u i else 0 :=
      Finset.single_le_sum
        (f := fun w => if i.1.1 = move 0 (x + w) then P.energyAt r δ θ base u i else 0)
        (fun w _ => by split_ifs <;> [exact he i; exact le_rfl]) hv_mem
    simpa [hsite] using hsingle
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact he i; exact le_rfl]

private lemma sum_nearEnergy_le_boxEnergy {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r : ℕ} {δ θ : ℝ}
    {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r δ θ base u i) (lo hi : Fin (k + 1) → ℤ) {R s q : ℕ}
    (hsq : s + q ≤ 2 * R) :
    (∑ x ∈ box lo hi s, P.nearEnergy r δ θ base u (move 0 x) q) ≤
      ((2 * q + 1 : ℕ) : ℝ) ^ (k + 1) * boxEnergy P r δ θ base u lo hi R := by
  let f : (Fin (k + 1) → ℤ) → ℝ := fun w =>
    ∑ i : P.Hole r base, if i.1.1 = move 0 w then P.energyAt r δ θ base u i else 0
  have hf_nonneg : ∀ w, 0 ≤ f w := fun w =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> [exact he i; exact le_rfl]
  calc
    (∑ x ∈ box lo hi s, P.nearEnergy r δ θ base u (move 0 x) q)
      ≤ ∑ x ∈ box lo hi s, ∑ v ∈ HeisenbergDyson.Paths.cube 0 q, f (x + v) :=
          Finset.sum_le_sum fun x _ => nearEnergy_le_sum_cube P he x q
    _ = ∑ v ∈ HeisenbergDyson.Paths.cube 0 q, ∑ x ∈ box lo hi s, f (x + v) := Finset.sum_comm
    _ ≤ ∑ _v ∈ HeisenbergDyson.Paths.cube 0 q, boxEnergy P r δ θ base u lo hi R := by
          refine Finset.sum_le_sum fun v hv => ?_
          have himg : (box lo hi s).image (fun x => x + v) ⊆ box lo hi (2 * R) := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
            rw [mem_box_iff'] at hx ⊢
            rw [mem_cube_iff'] at hv
            intro j
            have hxj := hx j
            have hvj := hv j
            simp only [Pi.zero_apply, Pi.add_apply] at hvj ⊢
            omega
          have hsum_eq : (∑ x ∈ box lo hi s, f (x + v)) =
              ∑ w ∈ (box lo hi s).image (fun x => x + v), f w :=
            (Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)).symm
          rw [hsum_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun w _ _ => hf_nonneg w)
    _ = ((HeisenbergDyson.Paths.cube (0 : Fin (k + 1) → ℤ) q).card : ℝ) *
          boxEnergy P r δ θ base u lo hi R := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * q + 1 : ℕ) : ℝ) ^ (k + 1) * boxEnergy P r δ θ base u lo hi R := by
          refine mul_le_mul_of_nonneg_right ?_ (boxEnergy_nonneg P he lo hi R)
          exact_mod_cast card_cube_le (0 : Fin (k + 1) → ℤ) q

private lemma freeEnergy_le_boxEnergy {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ T α κ₁ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r h M J E D' R : ℕ}
    (hJ : 1 ≤ J) (hD'2 : 2 ≤ D') (hEJ : 2 * D' + J ≤ E * J) (h2D'R : 2 * D' ≤ R)
    (hκ₁ : 1 ≤ κ₁) (hα0 : 0 < α)
    {θ : ℝ} {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r (T / r) θ base u i)
    (hnf : ∀ x : TorusSite (k + 1) L, P.Fine r base M J (2 * D') h x →
      ∀ (i j : P.Hole r base), dist (pos i.1.1) (pos x) ≤ D' → dist (pos j.1.1) (pos x) ≤ D' →
        (u i - u j) ^ 2 ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u x (2 * D'))
    {lo hi : Fin (k + 1) → ℤ} {g : (Fin (k + 1) → ℤ) → ℝ}
    (hg : ∀ w ∈ box lo hi R, w ∉ badSet P r base M J E h lo hi R →
      ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move 0 w)) ≤ 1 ∧ g w = u j) :
    HeisenbergDyson.Holes.freeEnergy (badSet P r base M J E h lo hi R) lo hi R g ≤
      ((3 : ℝ) ^ (k + 1) * κ₁ * ((4 * D' + 1 : ℕ) : ℝ) ^ (k + 1)) / α *
        boxEnergy P r (T / r) θ base u lo hi R := by
  set Z := badSet P r base M J E h lo hi R
  have hstep_bound : ∀ x ∈ box lo hi R, ∀ y ∈ box lo hi R,
      OAI.Heisenberg.Geometry.Step x y → x ∉ Z → y ∉ Z →
      (g x - g y) ^ 2 ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 x) (2 * D') := by
    intro x hx y hy hstep hxZ hyZ
    obtain ⟨ix, hix, hgx⟩ := hg x hx hxZ
    obtain ⟨iy, hiy, hgy⟩ := hg y hy hyZ
    have hfine : P.Fine r base M J (2 * D') h (move 0 x) :=
      fine_of_not_mem_badSet P r hJ hEJ hx hxZ
    have hxy : dist (pos (move (0 : TorusSite (k + 1) L) y))
        (pos (move (0 : TorusSite (k + 1) L) x)) ≤ 1 := by
      calc
        dist (pos (move (0 : TorusSite (k + 1) L) y)) (pos (move (0 : TorusSite (k + 1) L) x))
          ≤ ‖y - x‖ := dist_move_le 0 y x
        _ = dist y x := (dist_eq_norm y x).symm
        _ = dist x y := dist_comm y x
        _ ≤ 1 := OAI.Heisenberg.Geometry.step_dist_le_one hstep
    have hixD : dist (pos ix.1.1) (pos (move 0 x)) ≤ (D' : ℝ) := by
      have : (1 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast (by omega : 1 ≤ D')
      linarith
    have hiyD : dist (pos iy.1.1) (pos (move 0 x)) ≤ (D' : ℝ) := by
      have htri := dist_triangle (pos iy.1.1) (pos (move 0 y)) (pos (move 0 x))
      have : (2 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'2
      linarith
    rw [hgx, hgy]
    exact hnf (move 0 x) hfine ix iy hixD hiyD
  have hrow : ∀ x ∈ box lo hi R,
      (∑ y ∈ box lo hi R,
        if OAI.Heisenberg.Geometry.Step x y ∧ x ∉ Z ∧ y ∉ Z then (g x - g y) ^ 2 else 0) ≤
      (3 : ℝ) ^ (k + 1) * (κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 x) (2 * D')) := by
    intro x hx
    set Cx : ℝ := κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 x) (2 * D')
    have hCx0 : 0 ≤ Cx := mul_nonneg (by positivity) (nearEnergy_nonneg P he (move 0 x) (2 * D'))
    calc
      (∑ y ∈ box lo hi R,
          if OAI.Heisenberg.Geometry.Step x y ∧ x ∉ Z ∧ y ∉ Z then (g x - g y) ^ 2 else 0)
        ≤ ∑ y ∈ box lo hi R, if y ∈ HeisenbergDyson.Paths.cube x 1 then Cx else 0 := by
            refine Finset.sum_le_sum fun y hy => ?_
            split_ifs with h1 h2
            · exact hstep_bound x hx y hy h1.1 h1.2.1 h1.2.2
            · exfalso
              exact h2 (mem_cube_of_dist_le
                (by simpa using OAI.Heisenberg.Geometry.step_dist_le_one h1.1))
            · exact hCx0
            · exact le_rfl
      _ = (((box lo hi R).filter (· ∈ HeisenbergDyson.Paths.cube x 1)).card : ℝ) * Cx := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((HeisenbergDyson.Paths.cube x 1).card : ℝ) * Cx := by
            refine mul_le_mul_of_nonneg_right ?_ hCx0
            exact_mod_cast Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2)
      _ ≤ ((2 * 1 + 1 : ℕ) : ℝ) ^ (k + 1) * Cx := by
            refine mul_le_mul_of_nonneg_right ?_ hCx0
            exact_mod_cast card_cube_le x 1
      _ = (3 : ℝ) ^ (k + 1) * Cx := by norm_num
  calc
    HeisenbergDyson.Holes.freeEnergy Z lo hi R g
      ≤ ∑ x ∈ box lo hi R,
          (3 : ℝ) ^ (k + 1) * (κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 x) (2 * D')) :=
        Finset.sum_le_sum hrow
    _ = (3 : ℝ) ^ (k + 1) * (κ₁ / α) *
          ∑ x ∈ box lo hi R, P.nearEnergy r (T / r) θ base u (move 0 x) (2 * D') := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
    _ ≤ (3 : ℝ) ^ (k + 1) * (κ₁ / α) *
          (((2 * (2 * D') + 1 : ℕ) : ℝ) ^ (k + 1) * boxEnergy P r (T / r) θ base u lo hi R) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_nearEnergy_le_boxEnergy P he lo hi (by omega : R + 2 * D' ≤ 2 * R)
    _ = ((3 : ℝ) ^ (k + 1) * κ₁ * ((4 * D' + 1 : ℕ) : ℝ) ^ (k + 1)) / α *
          boxEnergy P r (T / r) θ base u lo hi R := by
        have h4 : 2 * (2 * D') + 1 = 4 * D' + 1 := by omega
        rw [h4]
        ring

/-! ### Step 5: Comparing one non-exceptional hole to an exit -/

private lemma dist_of_exitAt {d : ℕ} {S : Set (Fin d → ℤ)} {z y : Fin d → ℤ} {ρ : ℕ}
    (hS : ∀ z' ∈ S, dist z z' ≤ (ρ : ℝ)) (hy : HeisenbergDyson.Holes.ExitAt S z y) :
    dist z y ≤ ((ρ + 1 : ℕ) : ℝ) := by
  rcases hy.2 with rfl | ⟨z', hz', hstep⟩
  · simp
    positivity
  · have h1 := hS z' hz'
    have h2 : dist z' y ≤ 1 := OAI.Heisenberg.Geometry.step_dist_le_one hstep
    have h3 := dist_triangle z z' y
    push_cast
    linarith

private lemma mem_box_of_exitAt {d : ℕ} {lo hi : Fin d → ℤ} {R ρ : ℕ}
    (hρR : ρ + 1 ≤ R) {S : Set (Fin d → ℤ)} {z y : Fin d → ℤ}
    (hz : z ∈ box lo hi 0) (hS : ∀ z' ∈ S, dist z z' ≤ (ρ : ℝ))
    (hy : HeisenbergDyson.Holes.ExitAt S z y) : y ∈ box lo hi R := by
  have hd : dist z y ≤ ((ρ + 1 : ℕ) : ℝ) := dist_of_exitAt hS hy
  rw [OAI.Heisenberg.Geometry.dist_le_iff_mem_ball] at hd
  rw [mem_box_iff'] at hz ⊢
  intro j
  have hzj := hz j
  have hdj := hd j
  rw [abs_le] at hdj
  omega

private lemma one_hole_exit {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ T α K K₁' κ₁ κ₂ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) {r h M J E D' R : ℕ}
    (hJ : 1 ≤ J) (hD'1 : 1 ≤ D') (hEJ : 2 * D' + J ≤ E * J) (hR1 : 1 ≤ R)
    (hK₁' : 1 ≤ K₁') (hκ₁ : 1 ≤ κ₁) (hκ₂ : 1 ≤ κ₂) (hα0 : 0 < α)
    (hK_flag : K₁' + 1 + 2 * (D' : ℝ) ≤ K)
    (hK_card : (2 * K₁' + 3) ^ (k + 1) * (Fintype.card B : ℝ) ≤ K)
    {θ : ℝ} {hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1}
    {base : Fin (P.last r + 1) → Bool} {u : P.Hole r base → ℝ}
    (he : ∀ i, 0 ≤ P.energyAt r (T / r) θ base u i)
    (hnf : ∀ x : TorusSite (k + 1) L, P.Fine r base M J (2 * D') h x →
      ∀ (i j : P.Hole r base), dist (pos i.1.1) (pos x) ≤ D' → dist (pos j.1.1) (pos x) ≤ D' →
        (u i - u j) ^ 2 ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u x (2 * D'))
    {lo hi : Fin (k + 1) → ℤ} {S : (Fin (k + 1) → ℤ) → Set (Fin (k + 1) → ℤ)}
    (hS_mem : ∀ x, x ∈ S x ∨ S x = ∅)
    (hS_rad : ∀ x ∈ box lo hi 0, ∀ z' ∈ S x,
      dist x z' ≤ K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
    (hS_exit : ∀ x y, HeisenbergDyson.Holes.ExitAt (S x) x y → y ∉ badSet P r base M J E h lo hi R)
    (hρR : ⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ + 1 ≤ R)
    (hexit : ∀ (S₀ : Set (Fin (k + 1) → ℤ)) (z₀ : Fin (k + 1) → ℤ), z₀ ∈ S₀ →
      (∀ z' ∈ S₀, dist z₀ z' ≤ (⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ : ℝ)) →
      (∀ y, HeisenbergDyson.Holes.ExitAt S₀ z₀ y → P.Fine r base M J (2 * D') h (move 0 y)) →
      (∀ w, dist (pos w) (pos (move 0 z₀)) ≤
          ((⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ + 2 * D' : ℕ) : ℝ) →
        ¬ P.Flag r base (2 * D') h w) →
      ∀ i : P.Hole r base, i.1.1 = move 0 z₀ →
      (∀ j, Relation.ReflTransGen (P.Link r hp base) i j → ∃ z' ∈ S₀, j.1.1 = move 0 z') ∨
      ∃ y, HeisenbergDyson.Holes.ExitAt S₀ z₀ y ∧
        ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move 0 y)) ≤ D' ∧
          (u i - u j) ^ 2 ≤
            κ₂ * ((⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ : ℝ) + 1) ^ (k + 1) / α *
              P.nearEnergy r (T / r) θ base u (move 0 z₀)
                (⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ + 2 * D'))
    {g : (Fin (k + 1) → ℤ) → ℝ}
    (hg : ∀ w ∈ box lo hi R, w ∉ badSet P r base M J E h lo hi R →
      ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move 0 w)) ≤ 1 ∧ g w = u j)
    {z : Fin (k + 1) → ℤ} (hz : z ∈ box lo hi 0) {i : P.Hole r base}
    (hi_site : i.1.1 = move 0 z)
    (hnot_exc : ¬ P.Exceptional r hp base (2 * D') h
      (K * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) (K * (R : ℝ) ^ ((1 : ℝ) / 50)) i) :
    ∃ y, HeisenbergDyson.Holes.ExitAt (S z) z y ∧
      (u i - g y) ^ 2 ≤
        (2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁) *
          ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))) ^ (k + 1) / α *
          P.nearEnergy r (T / r) θ base u (move 0 z)
            (⌈K₁' * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))⌉₊ + 1 + 2 * D') := by
  set n : ℝ := (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))
  set ρ : ℕ := ⌈K₁' * n⌉₊
  have hn1 : 1 ≤ n := one_le_rpow_nu k R hR1
  have hnpow1 : 1 ≤ n ^ (k + 1) := one_le_pow₀ hn1
  have hρ_lt : (ρ : ℝ) < K₁' * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hEz0 : 0 ≤ P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
    nearEnergy_nonneg P he (move 0 z) (ρ + 1 + 2 * D')
  rcases hS_mem z with hzS | hSempty
  · have hSrad : ∀ z' ∈ S z, dist z z' ≤ (ρ : ℝ) := fun z' hz' =>
      le_trans (hS_rad z hz z' hz') (Nat.le_ceil _)
    have hSfine : ∀ y, HeisenbergDyson.Holes.ExitAt (S z) z y →
        P.Fine r base M J (2 * D') h (move 0 y) := fun y hy =>
      fine_of_not_mem_badSet P r hJ hEJ (mem_box_of_exitAt hρR hz hSrad hy) (hS_exit z y hy)
    have hnoflag : ∀ w, dist (pos w) (pos (move 0 z)) ≤ ((ρ + 2 * D' : ℕ) : ℝ) →
        ¬ P.Flag r base (2 * D') h w := by
      intro w hw hflag
      apply hnot_exc
      left
      refine ⟨w, ?_, hflag⟩
      rw [hi_site]
      have h1 : ((ρ + 2 * D' : ℕ) : ℝ) ≤ (K₁' + 1 + 2 * (D' : ℝ)) * n := by
        push_cast
        nlinarith
      have h2 : (K₁' + 1 + 2 * (D' : ℝ)) * n ≤ K * n :=
        mul_le_mul_of_nonneg_right hK_flag (by positivity)
      linarith
    rcases hexit (S z) z hzS hSrad hSfine hnoflag i hi_site with hstay | ⟨y, hy, j', hj', hij'⟩
    · exfalso
      apply hnot_exc
      right
      rw [Nat.card_eq_fintype_card]
      have hcard :
          Fintype.card {j : P.Hole r base // Relation.ReflTransGen (P.Link r hp base) i j} ≤
            (((HeisenbergDyson.Paths.cube z ρ).image (move (0 : TorusSite (k + 1) L))) ×ˢ
              ((Finset.univ : Finset B).image (Sum.inl : B → B ⊕ B))).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn (fun j => j.1.1) ?_ ?_
        · intro j _
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
            true_and]
          rcases hstay j.1 j.2 with ⟨z', hz'S, hsite⟩
          rcases j.1.2.2 with ⟨b, hb⟩
          exact ⟨⟨z', mem_cube_of_dist_le (hSrad z' hz'S), hsite.symm⟩, ⟨b, hb.symm⟩⟩
        · intro j₁ _ j₂ _ heq
          exact Subtype.ext (Subtype.ext heq)
      have hcard_le :
          Fintype.card {j : P.Hole r base // Relation.ReflTransGen (P.Link r hp base) i j} ≤
            (2 * ρ + 1) ^ (k + 1) * Fintype.card B := by
        calc
          Fintype.card {j : P.Hole r base // Relation.ReflTransGen (P.Link r hp base) i j}
            ≤ (((HeisenbergDyson.Paths.cube z ρ).image (move (0 : TorusSite (k + 1) L))) ×ˢ
                ((Finset.univ : Finset B).image (Sum.inl : B → B ⊕ B))).card := hcard
          _ = ((HeisenbergDyson.Paths.cube z ρ).image (move (0 : TorusSite (k + 1) L))).card *
                ((Finset.univ : Finset B).image (Sum.inl : B → B ⊕ B)).card :=
              Finset.card_product _ _
          _ ≤ (HeisenbergDyson.Paths.cube z ρ).card * (Finset.univ : Finset B).card :=
              Nat.mul_le_mul Finset.card_image_le Finset.card_image_le
          _ ≤ (2 * ρ + 1) ^ (k + 1) * Fintype.card B := by
              rw [Finset.card_univ]
              exact Nat.mul_le_mul_right _ (card_cube_le z ρ)
      have h2ρ : ((2 * ρ + 1 : ℕ) : ℝ) ≤ (2 * K₁' + 3) * n := by
        push_cast
        nlinarith
      have h2ρ_pow : ((2 * ρ + 1 : ℕ) : ℝ) ^ (k + 1) ≤ (2 * K₁' + 3) ^ (k + 1) * n ^ (k + 1) := by
        calc
          ((2 * ρ + 1 : ℕ) : ℝ) ^ (k + 1)
            ≤ ((2 * K₁' + 3) * n) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h2ρ (k + 1)
          _ = (2 * K₁' + 3) ^ (k + 1) * n ^ (k + 1) := mul_pow _ _ _
      have hrpow_le : (R : ℝ) ^ ((1 : ℝ) / 100) ≤ (R : ℝ) ^ ((1 : ℝ) / 50) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1) (by norm_num)
      calc
        (Fintype.card {j : P.Hole r base // Relation.ReflTransGen (P.Link r hp base) i j} : ℝ)
          ≤ ((2 * ρ + 1 : ℕ) : ℝ) ^ (k + 1) * (Fintype.card B : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((2 * K₁' + 3) ^ (k + 1) * n ^ (k + 1)) * (Fintype.card B : ℝ) :=
            mul_le_mul_of_nonneg_right h2ρ_pow (by positivity)
        _ = (2 * K₁' + 3) ^ (k + 1) * (Fintype.card B : ℝ) * n ^ (k + 1) := by ring
        _ = (2 * K₁' + 3) ^ (k + 1) * (Fintype.card B : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 100) := by
            rw [rpow_nu_pow k R hR1]
        _ ≤ K * (R : ℝ) ^ ((1 : ℝ) / 50) :=
            mul_le_mul hK_card hrpow_le (by positivity) (by linarith [hK_flag])
    · refine ⟨y, hy, ?_⟩
      have hy_box : y ∈ box lo hi R := mem_box_of_exitAt hρR hz hSrad hy
      have hy_notZ : y ∉ badSet P r base M J E h lo hi R := hS_exit z y hy
      obtain ⟨iy, hiy, hgy⟩ := hg y hy_box hy_notZ
      have hiyD : dist (pos iy.1.1) (pos (move 0 y)) ≤ (D' : ℝ) := by
        have : (1 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'1
        linarith
      have hj'g : (u j' - g y) ^ 2 ≤
          κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 y) (2 * D') := by
        rw [hgy]
        exact hnf (move 0 y) (hSfine y hy) j' iy hj' hiyD
      have hdist_yz : dist (pos (move (0 : TorusSite (k + 1) L) y))
          (pos (move (0 : TorusSite (k + 1) L) z)) ≤ ((ρ + 1 : ℕ) : ℝ) := by
        calc
          dist (pos (move (0 : TorusSite (k + 1) L) y))
              (pos (move (0 : TorusSite (k + 1) L) z))
            ≤ ‖y - z‖ := dist_move_le 0 y z
          _ = dist y z := (dist_eq_norm y z).symm
          _ = dist z y := dist_comm y z
          _ ≤ ((ρ + 1 : ℕ) : ℝ) := dist_of_exitAt hSrad hy
      have hEy : P.nearEnergy r (T / r) θ base u (move 0 y) (2 * D') ≤
          P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
        nearEnergy_mono_shift P he hdist_yz (by omega)
      have hEz1 : P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 2 * D') ≤
          P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
        nearEnergy_mono_shift P he (by simp : dist (pos (move 0 z)) (pos (move 0 z)) ≤ (0 : ℕ))
          (by omega)
      have hρ1 : ((ρ : ℝ) + 1) ^ (k + 1) ≤ (K₁' + 2) ^ (k + 1) * n ^ (k + 1) := by
        have hle : (ρ : ℝ) + 1 ≤ (K₁' + 2) * n := by nlinarith
        calc
          ((ρ : ℝ) + 1) ^ (k + 1)
            ≤ ((K₁' + 2) * n) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hle (k + 1)
          _ = (K₁' + 2) ^ (k + 1) * n ^ (k + 1) := mul_pow _ _ _
      have hcoef :
          2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α) + 2 * (κ₁ / α) ≤
            (2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁) * n ^ (k + 1) / α := by
        have hnum : 2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1)) + 2 * κ₁ ≤
            (2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁) * n ^ (k + 1) := by
          have h1 : 2 * κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) ≤
              2 * κ₂ * ((K₁' + 2) ^ (k + 1) * n ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hρ1 (by positivity)
          have h2 : 2 * κ₁ ≤ 2 * κ₁ * n ^ (k + 1) := by nlinarith
          linarith
        have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hα0)
        have hlhs : 2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α) + 2 * (κ₁ / α) =
            (2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1)) + 2 * κ₁) / α := by ring
        linarith
      calc
        (u i - g y) ^ 2
          ≤ 2 * (u i - u j') ^ 2 + 2 * (u j' - g y) ^ 2 := sq_sub_le_two_mul_add _ _ _
        _ ≤ 2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α *
              P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 2 * D')) +
            2 * (κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 y) (2 * D')) := by
            linarith
        _ ≤ 2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α *
              P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D')) +
            2 * (κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D')) := by
            have h1 := mul_le_mul_of_nonneg_left hEz1
              (by positivity : 0 ≤ κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α)
            have h2 := mul_le_mul_of_nonneg_left hEy (by positivity : 0 ≤ κ₁ / α)
            linarith
        _ = (2 * (κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α) + 2 * (κ₁ / α)) *
              P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') := by ring
        _ ≤ (2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁) * n ^ (k + 1) / α *
              P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
            mul_le_mul_of_nonneg_right hcoef hEz0
  · have hExit : HeisenbergDyson.Holes.ExitAt (S z) z z := by
      refine ⟨?_, Or.inl rfl⟩
      rw [hSempty]
      exact Set.notMem_empty z
    refine ⟨z, hExit, ?_⟩
    have hz_box : z ∈ box lo hi R := box_subset_of_le lo hi (Nat.zero_le R) hz
    have hz_notZ : z ∉ badSet P r base M J E h lo hi R := hS_exit z z hExit
    obtain ⟨iz, hiz, hgz⟩ := hg z hz_box hz_notZ
    have hfine : P.Fine r base M J (2 * D') h (move 0 z) :=
      fine_of_not_mem_badSet P r hJ hEJ hz_box hz_notZ
    have hiD : dist (pos i.1.1) (pos (move 0 z)) ≤ (D' : ℝ) := by
      rw [hi_site, dist_self]
      positivity
    have hizD : dist (pos iz.1.1) (pos (move 0 z)) ≤ (D' : ℝ) := by
      have : (1 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'1
      linarith
    have hdiff : (u i - g z) ^ 2 ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 z) (2 * D') := by
      rw [hgz]
      exact hnf (move 0 z) hfine i iz hiD hizD
    have hEz : P.nearEnergy r (T / r) θ base u (move 0 z) (2 * D') ≤
        P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
      nearEnergy_mono_shift P he (by simp : dist (pos (move 0 z)) (pos (move 0 z)) ≤ (0 : ℕ))
        (by omega)
    have hcoef : κ₁ / α ≤ (2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁) * n ^ (k + 1) / α := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hα0)
      have hpos : 0 ≤ 2 * κ₂ * (K₁' + 2) ^ (k + 1) := by positivity
      nlinarith
    calc
      (u i - g z) ^ 2
        ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 z) (2 * D') := hdiff
      _ ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
          mul_le_mul_of_nonneg_left hEz (by positivity)
      _ ≤ (2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁) * n ^ (k + 1) / α *
            P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
          mul_le_mul_of_nonneg_right hcoef hEz0

/-! ### Step 6: Re-indexing holes over a site and summing fibers -/

private lemma sum_hole_at_site {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L]
    {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ) (base : Fin (P.last r + 1) → Bool)
    (x : TorusSite (k + 1) L) (F : P.Hole r base → ℝ) :
    (∑ i : P.Hole r base, if i.1.1 = x then F i else 0) =
      ∑ b : B, if h : (x, Sum.inl b) ∈ P.holes r base ∧ (x, Sum.inl b) ∈ realSlots (k + 1) L B
        then F ⟨(x, Sum.inl b), h⟩ else 0 := by
  rw [← Finset.sum_filter]
  have hrhs :
      (∑ b : B, if h : (x, Sum.inl b) ∈ P.holes r base ∧ (x, Sum.inl b) ∈ realSlots (k + 1) L B
        then F ⟨(x, Sum.inl b), h⟩ else 0) =
      ∑ b ∈ Finset.univ.filter
        (fun b : B => (x, Sum.inl b) ∈ P.holes r base ∧ (x, Sum.inl b) ∈ realSlots (k + 1) L B),
        if h : (x, Sum.inl b) ∈ P.holes r base ∧ (x, Sum.inl b) ∈ realSlots (k + 1) L B
        then F ⟨(x, Sum.inl b), h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : (x, Sum.inl b) ∈ P.holes r base ∧ (x, Sum.inl b) ∈ realSlots (k + 1) L B
    · simp [h]
    · simp [h]
  rw [hrhs]
  symm
  refine Finset.sum_bij
    (fun b hb => (⟨(x, Sum.inl b), (Finset.mem_filter.mp hb).2⟩ : P.Hole r base))
    (fun b _ => by simp)
    (fun b₁ _ b₂ _ heq => by
      have h2 := congrArg (fun v : P.Hole r base => v.1.2) heq
      exact Sum.inl.inj h2)
    (fun i hi => by
      have hix : i.1.1 = x := (Finset.mem_filter.mp hi).2
      rcases i.2.2 with ⟨b, hb⟩
      have hpair : (x, Sum.inl b) = i.1 := Prod.ext hix.symm hb.symm
      have hmem : (x, Sum.inl b) ∈ P.holes r base ∧ (x, Sum.inl b) ∈ realSlots (k + 1) L B := by
        rw [hpair]
        exact i.2
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmem⟩, ?_⟩
      exact Subtype.ext hpair)
    (fun b hb => by
      rw [dif_pos (Finset.mem_filter.mp hb).2])

/-- **The fluctuation in one cell.** No bad boxes cross near the cell with the corners `lo` and `hi`. -/
theorem cell_sum (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B] [Nonempty B] (m₀ : ℕ)
    (c₀ : ℝ) (hc₀ : 0 < c₀) : ∃ M E : ℕ, 1 ≤ M ∧ 1 ≤ E ∧ ∀ T : ℝ, 0 < T → ∀ J : ℕ, 1 ≤ J →
      ∃ (K : ℝ) (D R₀ : ℕ), 1 ≤ K ∧ 1 ≤ D ∧ ∀ R : ℕ, R₀ ≤ R → ∀ (L : ℕ) [NeZero L], R ≤ L →
      ∀ (w₀ : ℝ) (P : TorusRound C L B m₀ c₀ w₀) (r h : ℕ), 1 ≤ r → T ≤ r → 2 ≤ h → 2 * h ≤ r →
      ∀ (θ : ℝ), 0 ≤ θ ∧ θ < 1 → ∀ (hp : ∀ t, 0 ≤ P.rate r (T / r) θ t ∧ P.rate r (T / r) θ t ≤ 1)
      (base : Fin (P.last r + 1) → Bool), P.Sane r (T / r) θ base → ∀ lo hi : Fin (k + 1) → ℤ,
      (∀ j, lo j ≤ hi j ∧ hi j - lo j ≤ 4 * R) →
      (∀ z ∈ box lo hi (2 * R), ¬ Crosses {w : Fin (k + 1) → ℤ |
        P.BadNear r base M J (E * J) h (move (move 0 z) (J • w))} 0
          ((R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))) / (2 * J))) →
      ∀ (u : P.Hole r base → ℝ), (∀ i, |u i| ≤ 1) → ∀ α : ℝ, 0 < α → α ≤ 1 → α ≤ h * (T / r) →
      ∃ c : ℝ, |c| ≤ 1 ∧
        ∑ z ∈ box lo hi 0, ∑ i : P.Hole r base, (if i.1.1 = move 0 z then (u i - c) ^ 2 else 0) ≤
          K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * (∑ z ∈ box lo hi (2 * R), ∑ i : P.Hole r base,
            if i.1.1 = move 0 z then P.energyAt r (T / r) θ base u i else 0) +
          4 * ∑ z ∈ box lo hi 0, ∑ i : P.Hole r base, if i.1.1 = move 0 z ∧
            P.Exceptional r hp base D h (K * (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ))))
              (K * (R : ℝ) ^ ((1 : ℝ) / 50)) i then (1 : ℝ) else 0 := by
  obtain ⟨M, D₀, hM1, hD₀1, hnf_all⟩ := near_fine C B m₀ c₀ hc₀
  obtain ⟨E₀, hE₀1, hexit_all⟩ := exit C B m₀ c₀ hc₀
  obtain ⟨K₁, hK₁0, R₁, hhole_exit⟩ := HeisenbergDyson.Holes.hole_exit (k + 1) (two_le_dim C)
  let E : ℕ := 4 * (E₀ + D₀ + 2) + 1
  refine ⟨M, E, hM1, by omega, fun T hT J hJ => ?_⟩
  let D' : ℕ := (E₀ + D₀ + 2) * (J + 1)
  have hE₀D' : E₀ * (J + 1) ≤ D' := Nat.mul_le_mul_right (J + 1) (by omega)
  have hD₀D' : D₀ ≤ D' := by
    calc D₀ ≤ E₀ + D₀ + 2 := by omega
      _ = (E₀ + D₀ + 2) * 1 := (mul_one _).symm
      _ ≤ (E₀ + D₀ + 2) * (J + 1) := Nat.mul_le_mul_left _ (by omega)
  have hD'2 : 2 ≤ D' := by
    calc 2 ≤ E₀ + D₀ + 2 := by omega
      _ = (E₀ + D₀ + 2) * 1 := (mul_one _).symm
      _ ≤ (E₀ + D₀ + 2) * (J + 1) := Nat.mul_le_mul_left _ (by omega)
  have hEJ : 2 * D' + J ≤ E * J := by
    dsimp only [D', E]
    have hJ1 : J + 1 ≤ 2 * J := by omega
    nlinarith
  obtain ⟨κ₁, hκ₁1, hnf⟩ := hnf_all T hT D' hD₀D'
  obtain ⟨κ₂, hκ₂1, hexit⟩ := hexit_all T hT
  let K₁' : ℝ := max K₁ 1
  have hK₁'1 : 1 ≤ K₁' := le_max_right K₁ 1
  have hK₁K₁' : K₁ ≤ K₁' := le_max_left K₁ 1
  let K₂ : ℝ := (3 : ℝ) ^ (k + 1) * κ₁ * ((4 * D' + 1 : ℕ) : ℝ) ^ (k + 1)
  let K₃ : ℝ := 2 * κ₂ * (K₁' + 2) ^ (k + 1) + 2 * κ₁
  let K : ℝ := max 1 (max (K₁' + 1 + 2 * (D' : ℝ))
    (max ((2 * K₁' + 3) ^ (k + 1) * (Fintype.card B : ℝ))
      ((Fintype.card B : ℝ) * (2 * K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) + 2 * K₁ * K₂))))
  let D : ℕ := 2 * D'
  let R₀ : ℕ := max R₁ (max (max 1 J)
    (max ((2 * J) ^ (100 * (k + 1))) (max (16 * (2 * D' + 1)) ⌈(16 * K₁') ^ 2⌉₊)))
  refine ⟨K, D, R₀, le_max_left _ _, by dsimp only [D]; omega, ?_⟩
  intro R hR L _ hRL w₀ P r h hr hTr hh h2hr θ hθ hp base hsane lo hi hbox hcross u hu α hα0 hα1 hαh
  have hR₁ : R₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR1 : 1 ≤ R :=
    le_trans (le_max_left 1 J) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
  have hJR : J ≤ R :=
    le_trans (le_max_right 1 J) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
  have hRJ : (2 * J) ^ (100 * (k + 1)) ≤ R :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
  have hRD' : 16 * (2 * D' + 1) ≤ R :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)))
  have hRK₁' : ⌈(16 * K₁') ^ 2⌉₊ ≤ R :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)))
  set n : ℝ := (R : ℝ) ^ ((1 : ℝ) / (100 * (k + 1 : ℕ)))
  set ρ : ℕ := ⌈K₁' * n⌉₊
  have hn1 : 1 ≤ n := one_le_rpow_nu k R hR1
  have h2J : 2 * (J : ℝ) ≤ n := two_mul_J_le_rpow_nu k J R hRJ
  have h8ρR : 8 * (ρ + 2 * D') ≤ R := eight_mul_rho_add_le k D' R K₁' hK₁'1 hR1 hRD' hRK₁'
  have h8ρL : 8 * (ρ + 2 * D') ≤ L := le_trans h8ρR hRL
  have h8D'L : 8 * D' ≤ L := by omega
  have hL3 : 3 ≤ L := by omega
  have h2D'R : 2 * D' ≤ R := by omega
  have hρ1R : ρ + 1 ≤ R := by omega
  have hρD'R : ρ + 1 + 2 * D' ≤ 2 * R := by omega
  set Z : Set (Fin (k + 1) → ℤ) := badSet P r base M J E h lo hi R
  have hZsub : Z ⊆ (box lo hi R : Set (Fin (k + 1) → ℤ)) := fun _ hz => hz.1
  have hZcomp : ∀ z ∈ Z, ∀ w ∈ OAI.Heisenberg.LatticeComponents.Component Z z, dist z w ≤ n :=
    fun z hz w hw => component_dist_le P r hJ hJR h2J hcross hz hw
  obtain ⟨S, hS_mem, hS_rad0, hS_exit, hS_poinc⟩ := hhole_exit R hR₁ lo hi hbox Z hZsub hZcomp
  have hS_rad : ∀ x ∈ box lo hi 0, ∀ z' ∈ S x, dist x z' ≤ K₁' * n := fun x hx z' hz' =>
    le_trans (hS_rad0 x hx z' hz') (mul_le_mul_of_nonneg_right hK₁K₁' (by positivity))
  have hex_hole : ∀ w, w ∈ box lo hi R ∧ w ∉ Z →
      ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move 0 w)) ≤ 1 := fun w hw =>
    P.exists_hole r hL3 hM1 (fine_of_not_mem_badSet P r hJ hEJ hw.1 hw.2)
  let g : (Fin (k + 1) → ℤ) → ℝ := fun w =>
    if hw : w ∈ box lo hi R ∧ w ∉ Z then u (Classical.choose (hex_hole w hw)) else 0
  have hg_spec : ∀ w ∈ box lo hi R, w ∉ Z →
      ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move 0 w)) ≤ 1 ∧ g w = u j := by
    intro w hw1 hw2
    refine ⟨Classical.choose (hex_hole w ⟨hw1, hw2⟩),
      Classical.choose_spec (hex_hole w ⟨hw1, hw2⟩), ?_⟩
    simp [g, hw1, hw2]
  have hg_abs : ∀ w, |g w| ≤ 1 := by
    intro w
    dsimp only [g]
    split_ifs
    · exact hu _
    · norm_num
  obtain ⟨c', hc'_poinc⟩ := hS_poinc g
  let c : ℝ := max (-1 : ℝ) (min 1 c')
  have hc_abs : |c| ≤ 1 := abs_clamp_le_one c'
  refine ⟨c, hc_abs, ?_⟩
  have he : ∀ i, 0 ≤ P.energyAt r (T / r) θ base u i :=
    fun i => energyAt_nonneg P hr hθ hp base u i
  have hnf' : ∀ x : TorusSite (k + 1) L, P.Fine r base M J (2 * D') h x →
      ∀ (i j : P.Hole r base), dist (pos i.1.1) (pos x) ≤ D' → dist (pos j.1.1) (pos x) ≤ D' →
        (u i - u j) ^ 2 ≤ κ₁ / α * P.nearEnergy r (T / r) θ base u x (2 * D') :=
    fun x hfine i j hi hj =>
      hnf L w₀ P r h J h8D'L hr hTr (by omega) h2hr θ hθ base hsane x hfine u i j α hi hj
        hα0 hα1 hαh
  have hfree : HeisenbergDyson.Holes.freeEnergy Z lo hi R g ≤
      K₂ / α * boxEnergy P r (T / r) θ base u lo hi R :=
    freeEnergy_le_boxEnergy P hJ hD'2 hEJ h2D'R hκ₁1 hα0 he hnf' hg_spec
  set Exc : P.Hole r base → Prop :=
    P.Exceptional r hp base D h (K * n) (K * (R : ℝ) ^ ((1 : ℝ) / 50))
  have hsplit :
      (∑ z ∈ box lo hi 0, ∑ i : P.Hole r base, (if i.1.1 = move 0 z then (u i - c) ^ 2 else 0)) ≤
        (∑ z ∈ box lo hi 0, ∑ i : P.Hole r base,
          if i.1.1 = move 0 z ∧ ¬ Exc i then (u i - c) ^ 2 else 0) +
        4 * ∑ z ∈ box lo hi 0, ∑ i : P.Hole r base,
          if i.1.1 = move 0 z ∧ Exc i then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i.1.1 = move 0 z
    · by_cases h2 : Exc i
      · simp only [h1, h2, true_and, not_true_eq_false, ↓reduceIte, zero_add, mul_one]
        have hui := hu i
        rw [abs_le] at hui hc_abs
        nlinarith
      · simp [h1, h2]
    · simp [h1]
  have hK_flag : K₁' + 1 + 2 * (D' : ℝ) ≤ K :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_card : (2 * K₁' + 3) ^ (k + 1) * (Fintype.card B : ℝ) ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK_main : (Fintype.card B : ℝ) *
      (2 * K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) + 2 * K₁ * K₂) ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hexit' : ∀ (S₀ : Set (Fin (k + 1) → ℤ)) (z₀ : Fin (k + 1) → ℤ), z₀ ∈ S₀ →
      (∀ z' ∈ S₀, dist z₀ z' ≤ (ρ : ℝ)) →
      (∀ y, HeisenbergDyson.Holes.ExitAt S₀ z₀ y → P.Fine r base M J (2 * D') h (move 0 y)) →
      (∀ w, dist (pos w) (pos (move 0 z₀)) ≤ ((ρ + 2 * D' : ℕ) : ℝ) →
        ¬ P.Flag r base (2 * D') h w) →
      ∀ i : P.Hole r base, i.1.1 = move 0 z₀ →
      (∀ j, Relation.ReflTransGen (P.Link r hp base) i j → ∃ z' ∈ S₀, j.1.1 = move 0 z') ∨
      ∃ y, HeisenbergDyson.Holes.ExitAt S₀ z₀ y ∧
        ∃ j : P.Hole r base, dist (pos j.1.1) (pos (move 0 y)) ≤ D' ∧
          (u i - u j) ^ 2 ≤ κ₂ * ((ρ : ℝ) + 1) ^ (k + 1) / α *
            P.nearEnergy r (T / r) θ base u (move 0 z₀) (ρ + 2 * D') := by
    intro S₀ z₀ hz₀ hrad hfine hnoflag i hi_site
    rcases hexit L w₀ P r h M J D' ρ hE₀D' h8ρL hr hTr hh h2hr θ hθ hp base hsane 0 S₀ z₀ hz₀
        hrad hfine hnoflag i hi_site with hleft | ⟨y, hy, j, hj, hbound⟩
    · exact Or.inl hleft
    · exact Or.inr ⟨y, hy, j, hj, hbound u α hα0 hα1 hαh⟩
  have hgood_eq :
      (∑ z ∈ box lo hi 0, ∑ i : P.Hole r base,
        if i.1.1 = move 0 z ∧ ¬ Exc i then (u i - c) ^ 2 else 0) =
      ∑ b : B, ∑ z ∈ box lo hi 0,
        if hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
            (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B
        then (if ¬ Exc ⟨(move 0 z, Sum.inl b), hslot⟩
          then (u ⟨(move 0 z, Sum.inl b), hslot⟩ - c) ^ 2 else 0)
        else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hrew : (∑ i : P.Hole r base, if i.1.1 = move 0 z ∧ ¬ Exc i then (u i - c) ^ 2 else 0) =
        ∑ i : P.Hole r base, if i.1.1 = move 0 z then (if ¬ Exc i then (u i - c) ^ 2 else 0) else 0 :=
      Finset.sum_congr rfl fun i _ => by by_cases h1 : i.1.1 = move 0 z <;> simp [h1]
    rw [hrew]
    exact sum_hole_at_site P r base (move 0 z) (fun i => if ¬ Exc i then (u i - c) ^ 2 else 0)
  have hfiber : ∀ b : B,
      (∑ z ∈ box lo hi 0,
        if hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
            (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B
        then (if ¬ Exc ⟨(move 0 z, Sum.inl b), hslot⟩
          then (u ⟨(move 0 z, Sum.inl b), hslot⟩ - c) ^ 2 else 0)
        else 0) ≤
      (2 * K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) + 2 * K₁ * K₂) *
        (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R := by
    intro b
    let Pb : (Fin (k + 1) → ℤ) → Prop := fun z =>
      ∃ hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
        (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B, ¬ Exc ⟨(move 0 z, Sum.inl b), hslot⟩
    let Ab : Finset (Fin (k + 1) → ℤ) := (box lo hi 0).filter Pb
    let ub : (Fin (k + 1) → ℤ) → ℝ := fun z =>
      if hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
          (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B
      then u ⟨(move 0 z, Sum.inl b), hslot⟩ else 0
    have hAb_eq :
        (∑ z ∈ box lo hi 0,
          if hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
              (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B
          then (if ¬ Exc ⟨(move 0 z, Sum.inl b), hslot⟩
            then (u ⟨(move 0 z, Sum.inl b), hslot⟩ - c) ^ 2 else 0)
          else 0) = ∑ z ∈ Ab, (ub z - c) ^ 2 := by
      dsimp only [Ab]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
          (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B
      · by_cases hne : ¬ Exc ⟨(move 0 z, Sum.inl b), hslot⟩
        · have hPb : Pb z := ⟨hslot, hne⟩
          simp [hslot, hne, hPb, ub]
        · have hPb : ¬ Pb z := fun ⟨_, hne'⟩ => hne hne'
          simp [hslot, hne, hPb]
      · have hPb : ¬ Pb z := fun ⟨hslot', _⟩ => hslot hslot'
        simp [hslot, hPb]
    rw [hAb_eq]
    have hex_y : ∀ z ∈ Ab, ∃ y, HeisenbergDyson.Holes.ExitAt (S z) z y ∧
        (ub z - g y) ^ 2 ≤ K₃ * n ^ (k + 1) / α *
          P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') := by
      intro z hz
      have hz0 : z ∈ box lo hi 0 := (Finset.mem_filter.mp hz).1
      rcases (Finset.mem_filter.mp hz).2 with ⟨hslot, hne⟩
      have hub : ub z = u ⟨(move 0 z, Sum.inl b), hslot⟩ := dif_pos hslot
      rw [hub]
      exact one_hole_exit P hJ (by omega) hEJ hR1 hK₁'1 hκ₁1 hκ₂1 hα0 hK_flag hK_card he hnf'
        hS_mem hS_rad hS_exit hρ1R hexit' hg_spec hz0 rfl hne
    let yb : (Fin (k + 1) → ℤ) → Fin (k + 1) → ℤ := fun z =>
      if hz : z ∈ Ab then Classical.choose (hex_y z hz) else 0
    have hyb_exit : ∀ z ∈ Ab, HeisenbergDyson.Holes.ExitAt (S z) z (yb z) := by
      intro z hz
      simpa [yb, hz] using (Classical.choose_spec (hex_y z hz)).1
    have hyb_diff : ∀ z ∈ Ab, (ub z - g (yb z)) ^ 2 ≤ K₃ * n ^ (k + 1) / α *
        P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') := by
      intro z hz
      simpa [yb, hz] using (Classical.choose_spec (hex_y z hz)).2
    have hsum1 : (∑ z ∈ Ab, (ub z - g (yb z)) ^ 2) ≤
        K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) *
          (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R := by
      have hρ_lt : (ρ : ℝ) < K₁' * n + 1 := Nat.ceil_lt_add_one (by positivity)
      have hrad_le : ((2 * (ρ + 1 + 2 * D') + 1 : ℕ) : ℝ) ≤ (2 * K₁' + 4 * (D' : ℝ) + 5) * n := by
        push_cast
        nlinarith
      have hrad_pow :
          ((2 * (ρ + 1 + 2 * D') + 1 : ℕ) : ℝ) ^ (k + 1) ≤
            (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) * n ^ (k + 1) := by
        calc
          ((2 * (ρ + 1 + 2 * D') + 1 : ℕ) : ℝ) ^ (k + 1)
            ≤ ((2 * K₁' + 4 * (D' : ℝ) + 5) * n) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) hrad_le (k + 1)
          _ = (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) * n ^ (k + 1) := mul_pow _ _ _
      have hbox0 := boxEnergy_nonneg P he lo hi R
      calc
        (∑ z ∈ Ab, (ub z - g (yb z)) ^ 2)
          ≤ ∑ z ∈ Ab, K₃ * n ^ (k + 1) / α *
              P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
            Finset.sum_le_sum hyb_diff
        _ = K₃ * n ^ (k + 1) / α *
              ∑ z ∈ Ab, P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ K₃ * n ^ (k + 1) / α *
              ∑ z ∈ box lo hi 0, P.nearEnergy r (T / r) θ base u (move 0 z) (ρ + 1 + 2 * D') := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun z _ _ => nearEnergy_nonneg P he (move 0 z) (ρ + 1 + 2 * D'))
        _ ≤ K₃ * n ^ (k + 1) / α *
              (((2 * (ρ + 1 + 2 * D') + 1 : ℕ) : ℝ) ^ (k + 1) *
                boxEnergy P r (T / r) θ base u lo hi R) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_nearEnergy_le_boxEnergy P he lo hi (by omega : 0 + (ρ + 1 + 2 * D') ≤ 2 * R)
        _ ≤ K₃ * n ^ (k + 1) / α *
              (((2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) * n ^ (k + 1)) *
                boxEnergy P r (T / r) θ base u lo hi R) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrad_pow hbox0) (by positivity)
        _ = K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) * (n ^ (k + 1) * n ^ (k + 1)) / α *
              boxEnergy P r (T / r) θ base u lo hi R := by ring
        _ ≤ K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
              boxEnergy P r (T / r) θ base u lo hi R := by
            refine mul_le_mul_of_nonneg_right ?_ hbox0
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hα0)
            refine mul_le_mul_of_nonneg_left (rpow_nu_pow_sq_le k R hR1) (by positivity)
    have hsum2 : (∑ z ∈ Ab, (g (yb z) - c') ^ 2) ≤
        K₁ * K₂ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R := by
      calc
        (∑ z ∈ Ab, (g (yb z) - c') ^ 2)
          ≤ K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) * HeisenbergDyson.Holes.freeEnergy Z lo hi R g :=
            hc'_poinc Ab yb (Finset.filter_subset _ _) hyb_exit
        _ ≤ K₁ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) *
              (K₂ / α * boxEnergy P r (T / r) θ base u lo hi R) :=
            mul_le_mul_of_nonneg_left hfree (by positivity)
        _ = K₁ * K₂ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
              boxEnergy P r (T / r) θ base u lo hi R := by ring
    have hAb_split : (∑ z ∈ Ab, (ub z - c) ^ 2) ≤
        2 * (∑ z ∈ Ab, (ub z - g (yb z)) ^ 2) + 2 * (∑ z ∈ Ab, (g (yb z) - c') ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have h1 := sq_sub_le_two_mul_add (ub z) (g (yb z)) c
      have h2 := sq_sub_clamp_le (hg_abs (yb z)) c'
      linarith
    have hcomb :
        2 * (K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) *
              (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R) +
        2 * (K₁ * K₂ * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α *
              boxEnergy P r (T / r) θ base u lo hi R) =
        (2 * K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) + 2 * K₁ * K₂) *
          (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R := by ring
    linarith
  have hgood :
      (∑ z ∈ box lo hi 0, ∑ i : P.Hole r base,
        if i.1.1 = move 0 z ∧ ¬ Exc i then (u i - c) ^ 2 else 0) ≤
      K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R := by
    rw [hgood_eq]
    calc
      (∑ b : B, ∑ z ∈ box lo hi 0,
          if hslot : (move 0 z, Sum.inl b) ∈ P.holes r base ∧
              (move 0 z, Sum.inl b) ∈ realSlots (k + 1) L B
          then (if ¬ Exc ⟨(move 0 z, Sum.inl b), hslot⟩
            then (u ⟨(move 0 z, Sum.inl b), hslot⟩ - c) ^ 2 else 0)
          else 0)
        ≤ ∑ _b : B,
            (2 * K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) + 2 * K₁ * K₂) *
              (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R :=
          Finset.sum_le_sum fun b _ => hfiber b
      _ = (Fintype.card B : ℝ) *
            (2 * K₃ * (2 * K₁' + 4 * (D' : ℝ) + 5) ^ (k + 1) + 2 * K₁ * K₂) *
            ((R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ K * ((R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R) := by
          refine mul_le_mul_of_nonneg_right hK_main ?_
          exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R) _) (le_of_lt hα0))
            (boxEnergy_nonneg P he lo hi R)
      _ = K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R := by ring
  change (∑ z ∈ box lo hi 0, ∑ i : P.Hole r base, (if i.1.1 = move 0 z then (u i - c) ^ 2 else 0)) ≤
    K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) / α * boxEnergy P r (T / r) θ base u lo hi R +
    4 * ∑ z ∈ box lo hi 0, ∑ i : P.Hole r base, if i.1.1 = move 0 z ∧ Exc i then (1 : ℝ) else 0
  linarith

end HeisenbergDyson.Torus.TorusRound
