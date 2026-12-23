-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Family
public import HeisenbergDyson.Envelope

@[expose] public section

/-!
# The sizes of the means in powers of `β`

`Scale` fixes the relations between the lengths. The block length `T` is a small power of `β`, the
region has the radius `β ^ (3 / 2 + ε / 4)` up to a constant, a slot is exposed with a probability of
order `β ^ (- d / 2)`. Then the means of one block are bounded by explicit powers.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ}

/-- The radius of the cutoff. -/
def cutR (d : ℕ) (β : ℝ) : ℝ := β ^ (3 / 2 + deltaExp d / 4)

/-- The allowed size of one block: `(T / β) * β ^ (- (d + 2) / 2 - ε / 4)`. -/
def small (d : ℕ) (β T : ℝ) : ℝ := T / β * β ^ (-((d : ℝ) + 2) / 2 - deltaExp d / 4)

/-- **The relations between the numbers**, with one constant `c`. -/
structure Scale (C : FiniteRangeCoupling d) (u : Nums) (lam : ℝ) (Kc : ℕ) (β T c : ℝ) : Prop where
  c_ge : 1 ≤ c
  β_ge : 1 ≤ β
  T_ge : β ^ deltaExp d ≤ T
  T_le : T ≤ 2 * β ^ deltaExp d
  steps : (u.A : ℝ) * (1 + C.range) ≤ c * T
  KP : 0 ≤ u.KP C ∧ u.KP C ≤ c * T
  KC : 0 ≤ u.KC ∧ u.KC ≤ c
  KC' : u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) ≤ c
  lam : 0 ≤ lam ∧ lam ≤ c * β ^ (-(d : ℝ) / 2)
  Kc : (Kc : ℝ) ≤ c * T ^ d
  η : 0 ≤ u.η ∧ u.η ≤ c * T ^ (-(1 / 4 : ℝ))
  S : 1 ≤ u.S ∧ u.S ≤ c * cutR d β
  ϱ : u.ϱ = cutR d β
  Ck : 0 ≤ u.Ck ∧ u.Ck ≤ c
  ρ : 1 ≤ u.ρ ∧ u.ρ ≤ c * T
  lk : u.lk d ≤ β ^ (-(10 * (d : ℝ)))
  round : c⁻¹ * T ≤ u.δ * (u.n / 2)

/-- The slope of the smooth part. -/
def slopeS (K β : ℝ) (x₀ : Fin d → ℤ) (v : Fin d → ℤ) : ℝ := K * Sums.smoothW β (v - x₀)

/-- The slope of the point part in the block that starts at the time `s`. -/
def slopeP (K ρ : ℝ) (x₀ : Fin d → ℤ) (s : ℝ) (v : Fin d → ℤ) : ℝ := K * pointSlope d ρ s (v - x₀)

/-! ### Auxiliary exponent and `Scale` lemmas -/

private lemma deltaExp_eq (d : ℕ) (hd : 3 ≤ d) :
    deltaExp d = 1 / (100 * (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
  simp only [deltaExp]
  all_goals try push_cast
  all_goals field_simp
  all_goals ring

private lemma deltaExp_pos (d : ℕ) (hd : 3 ≤ d) : 0 < deltaExp d := by
  rw [deltaExp_eq d hd]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  positivity

private lemma deltaExp_le (d : ℕ) (hd : 3 ≤ d) : deltaExp d ≤ 1 / 300 := by
  rw [deltaExp_eq d hd]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h100 : (0 : ℝ) < 100 * (d : ℝ) := by linarith
  rw [div_le_div_iff₀ h100 (by norm_num)]
  linarith

private lemma mul_deltaExp (d : ℕ) (hd : 3 ≤ d) : (d : ℝ) * deltaExp d = 1 / 100 := by
  rw [deltaExp_eq d hd]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  field_simp
  all_goals ring

private lemma inv_le_inv_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : b⁻¹ * a ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hb.le)
  rw [inv_mul_cancel₀ hb.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ha.le)
  simpa [mul_assoc, mul_inv_cancel₀ ha.ne'] using h2

private lemma rpow_mul_le {β e₁ e₂ e₃ : ℝ} (hβ : 1 ≤ β) (he : e₁ + e₂ ≤ e₃) :
    β ^ e₁ * β ^ e₂ ≤ β ^ e₃ := by
  have hβ0 : 0 < β := by linarith
  rw [← Real.rpow_add hβ0]
  exact Real.rpow_le_rpow_of_exponent_le hβ he

private lemma rpow_le_one' {β e : ℝ} (hβ : 1 ≤ β) (he : e ≤ 0) : β ^ e ≤ 1 := by
  calc β ^ e ≤ β ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ he
    _ = 1 := Real.rpow_zero β

private lemma rpow_le_rpow_nonpos' {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : x ^ (-z) ≤ y ^ (-z) := Real.rpow_le_rpow hx.le hxy (by linarith)
  have h2 : (y ^ (-z))⁻¹ ≤ (x ^ (-z))⁻¹ := inv_le_inv_pos (Real.rpow_pos_of_pos hx (-z)) h1
  have h3 : y ^ z = (y ^ (-z))⁻¹ := by rw [← Real.rpow_neg hy.le, neg_neg]
  have h4 : x ^ z = (x ^ (-z))⁻¹ := by rw [← Real.rpow_neg hx.le, neg_neg]
  rw [h3, h4]
  exact h2

private lemma rpow_sq {β : ℝ} (hβ : 0 ≤ β) (e : ℝ) : (β ^ e) ^ 2 = β ^ (2 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
  congr 1
  push_cast
  ring

private lemma sq_eq_rpow_two (x : ℝ) : x ^ 2 = x ^ (2 : ℝ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma inv_sq_eq_rpow_neg_two {β : ℝ} (hβ : 0 < β) : β⁻¹ ^ 2 = β ^ (-2 : ℝ) := by
  rw [← Real.rpow_neg_one β, rpow_sq hβ.le]
  congr 1
  norm_num

private lemma scale_β_pos {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) : 0 < β := by
  linarith [hS.β_ge]

private lemma scale_T_ge_one {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) : 1 ≤ T :=
  le_trans (Real.one_le_rpow hS.β_ge (deltaExp_pos d hd).le) hS.T_ge

private lemma scale_T_pos {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) : 0 < T := by
  linarith [scale_T_ge_one hd hS]

private lemma scale_T_pow_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) (k : ℕ) :
    T ^ k ≤ 2 ^ k * β ^ ((k : ℝ) * deltaExp d) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT0 : 0 ≤ T := (scale_T_pos hd hS).le
  calc T ^ k
      ≤ (2 * β ^ deltaExp d) ^ k := pow_le_pow_left₀ hT0 hS.T_le k
    _ = 2 ^ k * (β ^ deltaExp d) ^ k := mul_pow 2 (β ^ deltaExp d) k
    _ = 2 ^ k * (β ^ deltaExp d) ^ (k : ℝ) := by rw [Real.rpow_natCast (β ^ deltaExp d) k]
    _ = 2 ^ k * β ^ (deltaExp d * (k : ℝ)) := by rw [← Real.rpow_mul hβ0.le]
    _ = 2 ^ k * β ^ ((k : ℝ) * deltaExp d) := by rw [mul_comm (deltaExp d) (k : ℝ)]

private lemma scale_cutR_pos {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) : 0 < cutR d β :=
  Real.rpow_pos_of_pos (scale_β_pos hS) _

private lemma scale_cutR_ge_β {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) : β ≤ cutR d β := by
  unfold cutR
  calc β = β ^ (1 : ℝ) := (Real.rpow_one β).symm
    _ ≤ β ^ (3 / 2 + deltaExp d / 4) := by
      apply Real.rpow_le_rpow_of_exponent_le hS.β_ge
      have := deltaExp_pos d hd
      linarith

private lemma scale_cutR_ge_one {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) : 1 ≤ cutR d β :=
  le_trans hS.β_ge (scale_cutR_ge_β hd hS)

private lemma scale_cutR_rpow {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) (e : ℝ) :
    cutR d β ^ e = β ^ ((3 / 2 + deltaExp d / 4) * e) := by
  unfold cutR
  rw [← Real.rpow_mul (scale_β_pos hS).le]

private lemma scale_Kc_mul_lam_le_rpow {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) :
    (Kc : ℝ) * lam ≤ (c ^ 2 * 2 ^ d) * β ^ (1 / 100 - (d : ℝ) / 2) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hKc : (Kc : ℝ) ≤ c * (2 ^ d * β ^ (1 / 100 : ℝ)) := by
    have h1 := le_trans hS.Kc (mul_le_mul_of_nonneg_left (scale_T_pow_le hd hS d) hc0)
    rwa [mul_deltaExp d hd] at h1
  have hadd : (1 / 100 : ℝ) + -(d : ℝ) / 2 = 1 / 100 - (d : ℝ) / 2 := by ring
  calc (Kc : ℝ) * lam
      ≤ (c * (2 ^ d * β ^ (1 / 100 : ℝ))) * (c * β ^ (-(d : ℝ) / 2)) :=
        mul_le_mul hKc hS.lam.2 hS.lam.1 (by positivity)
    _ = (c ^ 2 * 2 ^ d) * (β ^ (1 / 100 : ℝ) * β ^ (-(d : ℝ) / 2)) := by ring
    _ = (c ^ 2 * 2 ^ d) * β ^ (1 / 100 - (d : ℝ) / 2) := by
        rw [← Real.rpow_add hβ0, hadd]

private lemma scale_Kc_mul_lam_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) :
    (Kc : ℝ) * lam ≤ c ^ 2 * 2 ^ d := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  calc (Kc : ℝ) * lam
      ≤ (c ^ 2 * 2 ^ d) * β ^ (1 / 100 - (d : ℝ) / 2) := scale_Kc_mul_lam_le_rpow hd hS
    _ ≤ (c ^ 2 * 2 ^ d) * 1 :=
        mul_le_mul_of_nonneg_left (rpow_le_one' hS.β_ge (by linarith)) (by positivity)
    _ = c ^ 2 * 2 ^ d := by ring

private lemma scale_Kc_mul_lam_le_eps {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) :
    (Kc : ℝ) * lam ≤ (c ^ 2 * 2 ^ d) * β ^ (-deltaExp d / 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε : deltaExp d ≤ 1 / 300 := deltaExp_le d hd
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  calc (Kc : ℝ) * lam
      ≤ (c ^ 2 * 2 ^ d) * β ^ (1 / 100 - (d : ℝ) / 2) := scale_Kc_mul_lam_le_rpow hd hS
    _ ≤ (c ^ 2 * 2 ^ d) * β ^ (-deltaExp d / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hS.β_ge (by linarith)) (by positivity)

private lemma scale_eta_sq_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) :
    u.η ^ 2 ≤ c ^ 2 * β ^ (-deltaExp d / 2) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have h1 : T ^ (-(1 / 4 : ℝ)) ≤ β ^ (deltaExp d * -(1 / 4 : ℝ)) := by
    calc T ^ (-(1 / 4 : ℝ))
        ≤ (β ^ deltaExp d) ^ (-(1 / 4 : ℝ)) :=
          rpow_le_rpow_nonpos' (Real.rpow_pos_of_pos hβ0 _) hS.T_ge (by norm_num)
      _ = β ^ (deltaExp d * -(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hβ0.le]
  have hη : u.η ≤ c * β ^ (deltaExp d * -(1 / 4 : ℝ)) :=
    le_trans hS.η.2 (mul_le_mul_of_nonneg_left h1 hc0)
  have hexp : 2 * (deltaExp d * -(1 / 4 : ℝ)) = -deltaExp d / 2 := by ring
  calc u.η ^ 2
      ≤ (c * β ^ (deltaExp d * -(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ hS.η.1 hη 2
    _ = c ^ 2 * (β ^ (deltaExp d * -(1 / 4 : ℝ))) ^ 2 := mul_pow _ _ 2
    _ = c ^ 2 * β ^ (2 * (deltaExp d * -(1 / 4 : ℝ))) := by rw [rpow_sq hβ0.le]
    _ = c ^ 2 * β ^ (-deltaExp d / 2) := by rw [hexp]

private lemma scale_eta_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) : u.η ≤ c := by
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  calc u.η ≤ c * T ^ (-(1 / 4 : ℝ)) := hS.η.2
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left
        (rpow_le_one' (scale_T_ge_one hd hS) (by norm_num)) hc0
    _ = c := mul_one c

private lemma scale_lk_nonneg (u : Nums) (d : ℕ) : 0 ≤ u.lk d := by
  unfold Nums.lk
  exact leak_nonneg d u.A u.M u.n u.κ

private lemma scale_lk_le_one {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) : u.lk d ≤ 1 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact le_trans hS.lk (rpow_le_one' hS.β_ge (by linarith))

private lemma scale_lk_sq_le_rpow {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) : u.lk d ^ 2 ≤ β ^ (-(20 * (d : ℝ))) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hexp : 2 * (-(10 * (d : ℝ))) = -(20 * (d : ℝ)) := by ring
  calc u.lk d ^ 2
      ≤ (β ^ (-(10 * (d : ℝ)))) ^ 2 := pow_le_pow_left₀ (scale_lk_nonneg u d) hS.lk 2
    _ = β ^ (2 * (-(10 * (d : ℝ)))) := rpow_sq hβ0.le _
    _ = β ^ (-(20 * (d : ℝ))) := by rw [hexp]

private lemma scale_lam_sq_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) : lam ^ 2 ≤ c ^ 2 * β ^ (-(d : ℝ)) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hexp : 2 * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
  calc lam ^ 2
      ≤ (c * β ^ (-(d : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hS.lam.1 hS.lam.2 2
    _ = c ^ 2 * (β ^ (-(d : ℝ) / 2)) ^ 2 := mul_pow _ _ 2
    _ = c ^ 2 * β ^ (2 * (-(d : ℝ) / 2)) := by rw [rpow_sq hβ0.le]
    _ = c ^ 2 * β ^ (-(d : ℝ)) := by rw [hexp]

private lemma scale_small_eq {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) :
    small d β T = T * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hexp : (-1 : ℝ) + (-((d : ℝ) + 2) / 2 - deltaExp d / 4) =
      -((d : ℝ) + 4) / 2 - deltaExp d / 4 := by ring
  unfold small
  rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one β, ← Real.rpow_add hβ0, hexp]

private lemma scale_T_mul_small_eq {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hS : Scale C u lam Kc β T c) :
    T * small d β T = T ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4) := by
  rw [scale_small_eq hS]
  ring

private lemma scale_small_nonneg {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c : ℝ} (hd : 3 ≤ d) (hS : Scale C u lam Kc β T c) : 0 ≤ small d β T := by
  rw [scale_small_eq hS]
  exact mul_nonneg (scale_T_pos hd hS).le (Real.rpow_pos_of_pos (scale_β_pos hS) _).le

/-! ### Lattice sums over the shifted region -/

private def shiftedRegion (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (S : ℝ) :
    Finset (Fin d → ℤ) :=
  (Λ.filter fun v => ‖v - x₀‖ ≤ S).image (fun v => v - x₀)

private lemma mem_shiftedRegion_norm {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {S : ℝ}
    {y : Fin d → ℤ} (hy : y ∈ shiftedRegion Λ x₀ S) : ‖y‖ ≤ S := by
  rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
  exact (Finset.mem_filter.mp hv).2

private lemma sum_shiftedRegion (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (S : ℝ)
    (f : (Fin d → ℤ) → ℝ) :
    ∑ v ∈ Λ.filter (fun v => ‖v - x₀‖ ≤ S), f (v - x₀) =
      ∑ y ∈ shiftedRegion Λ x₀ S, f y := by
  symm
  unfold shiftedRegion
  rw [Finset.sum_image]
  intro a _ b _ h
  have h' := congrArg (· + x₀) h
  simpa only [sub_add_cancel] using h'

private lemma tvb_scaled_eq (C : FiniteRangeCoupling d) (u : Nums) (K : ℝ)
    (h : (Fin d → ℤ) → ℝ) (x₀ v : Fin d → ℤ) :
    tvb C.range u.A (fun w => K * h (w - x₀)) v =
      ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) * h (v - x₀) := by
  unfold tvb
  try push_cast
  ring

private lemma kern_sub_eq (x₀ u v : Fin d → ℤ) :
    kern u v = kern (u - x₀) (v - x₀) := by
  unfold kern
  have h : u - v = (u - x₀) - (v - x₀) := by abel
  rw [h]

private lemma reg1_nonneg (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (g : (Fin d → ℤ) → ℝ)
    (hg : ∀ v, 0 ≤ g v) : 0 ≤ reg1 C B Λ x₀ u g :=
  Finset.sum_nonneg fun α _ => tvb_nonneg hg (st α)

private lemma reg2_nonneg (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (g : (Fin d → ℤ) → ℝ) :
    0 ≤ reg2 C B Λ x₀ u g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma regN_nonneg (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (g : (Fin d → ℤ) → ℝ)
    (hg : ∀ v, 0 ≤ g v) : 0 ≤ regN C B Λ x₀ u g :=
  Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun α' _ =>
    mul_nonneg (mul_nonneg (tvb_nonneg hg (st α)) (tvb_nonneg hg (st α'))) (kern_pos _ _).le

private lemma reg1_scaled_le (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) {K M : ℝ}
    (hK : 0 ≤ K) (hM : (u.A : ℝ) * (1 + C.range) * K ≤ M)
    (h : (Fin d → ℤ) → ℝ) (hh : ∀ y, 0 ≤ h y) :
    reg1 C B Λ x₀ u (fun v => K * h (v - x₀)) ≤
      (Fintype.card B : ℝ) * M * ∑ y ∈ shiftedRegion Λ x₀ u.S, h y := by
  have hg : ∀ v, 0 ≤ K * h (v - x₀) := fun v => mul_nonneg hK (hh (v - x₀))
  have h1 := sum_inRegion (B := B) (Λ := Λ) x₀ u.S
    (fun v => tvb C.range u.A (fun w => K * h (w - x₀)) v)
    (fun v => tvb_nonneg hg v)
  have hsum_eq : ∑ v ∈ Λ.filter (fun v => ‖v - x₀‖ ≤ u.S),
      tvb C.range u.A (fun w => K * h (w - x₀)) v =
      ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) * ∑ y ∈ shiftedRegion Λ x₀ u.S, h y := by
    simp_rw [tvb_scaled_eq, ← Finset.mul_sum]
    rw [sum_shiftedRegion]
  have hsum_nn : 0 ≤ ∑ y ∈ shiftedRegion Λ x₀ u.S, h y :=
    Finset.sum_nonneg fun y _ => hh y
  calc reg1 C B Λ x₀ u (fun v => K * h (v - x₀))
      ≤ (Fintype.card B : ℝ) * ∑ v ∈ Λ.filter (fun v => ‖v - x₀‖ ≤ u.S),
          tvb C.range u.A (fun w => K * h (w - x₀)) v := h1
    _ = (Fintype.card B : ℝ) * (((u.A : ℝ) * (1 + (C.range : ℝ)) * K) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, h y) := by rw [hsum_eq]
    _ = ((Fintype.card B : ℝ) * ((u.A : ℝ) * (1 + (C.range : ℝ)) * K)) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, h y := by ring
    _ ≤ ((Fintype.card B : ℝ) * M) * ∑ y ∈ shiftedRegion Λ x₀ u.S, h y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) hsum_nn

private lemma reg2_scaled_le (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) {K M : ℝ}
    (hK : 0 ≤ K) (hM : (u.A : ℝ) * (1 + C.range) * K ≤ M)
    (h : (Fin d → ℤ) → ℝ) :
    reg2 C B Λ x₀ u (fun v => K * h (v - x₀)) ≤
      (Fintype.card B : ℝ) * M ^ 2 * ∑ y ∈ shiftedRegion Λ x₀ u.S, h y ^ 2 := by
  have h1 := sum_inRegion (B := B) (Λ := Λ) x₀ u.S
    (fun v => tvb C.range u.A (fun w => K * h (w - x₀)) v ^ 2)
    (fun _ => sq_nonneg _)
  have hterm : ∀ v, tvb C.range u.A (fun w => K * h (w - x₀)) v ^ 2 =
      ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2 * h (v - x₀) ^ 2 := fun v => by
    rw [tvb_scaled_eq]; ring
  have hsum_eq : ∑ v ∈ Λ.filter (fun v => ‖v - x₀‖ ≤ u.S),
      tvb C.range u.A (fun w => K * h (w - x₀)) v ^ 2 =
      ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2 * ∑ y ∈ shiftedRegion Λ x₀ u.S, h y ^ 2 := by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_shiftedRegion Λ x₀ u.S (fun y => h y ^ 2)]
  have hsum_nn : 0 ≤ ∑ y ∈ shiftedRegion Λ x₀ u.S, h y ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfac_nn : 0 ≤ (u.A : ℝ) * (1 + (C.range : ℝ)) * K := by positivity
  calc reg2 C B Λ x₀ u (fun v => K * h (v - x₀))
      ≤ (Fintype.card B : ℝ) * ∑ v ∈ Λ.filter (fun v => ‖v - x₀‖ ≤ u.S),
          tvb C.range u.A (fun w => K * h (w - x₀)) v ^ 2 := h1
    _ = (Fintype.card B : ℝ) * (((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2 *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, h y ^ 2) := by rw [hsum_eq]
    _ = ((Fintype.card B : ℝ) * ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, h y ^ 2 := by ring
    _ ≤ ((Fintype.card B : ℝ) * M ^ 2) * ∑ y ∈ shiftedRegion Λ x₀ u.S, h y ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfac_nn hM 2) (Nat.cast_nonneg _)) hsum_nn

private lemma regN_scaled_le (C : FiniteRangeCoupling d) (B : Type) [Fintype B]
    (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) {K M : ℝ}
    (hK : 0 ≤ K) (hM : (u.A : ℝ) * (1 + C.range) * K ≤ M)
    (h : (Fin d → ℤ) → ℝ) (hh : ∀ y, 0 ≤ h y) :
    regN C B Λ x₀ u (fun v => K * h (v - x₀)) ≤
      (Fintype.card B : ℝ) ^ 2 * M ^ 2 *
        ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S,
          h y * h y' * kern y y' := by
  set F := Λ.filter (fun v => ‖v - x₀‖ ≤ u.S)
  set g : (Fin d → ℤ) → ℝ := fun v => K * h (v - x₀)
  have hg : ∀ v, 0 ≤ g v := fun v => mul_nonneg hK (hh (v - x₀))
  have hstep1 : regN C B Λ x₀ u g ≤
      ∑ α ∈ inRegion B Λ x₀ u.S,
        (Fintype.card B : ℝ) * ∑ v' ∈ F,
          tvb C.range u.A g (st α) * tvb C.range u.A g v' * kern (st α) v' := by
    unfold regN
    apply Finset.sum_le_sum
    intro α _
    exact sum_inRegion (B := B) (Λ := Λ) x₀ u.S
      (fun v' => tvb C.range u.A g (st α) * tvb C.range u.A g v' * kern (st α) v')
      (fun v' => mul_nonneg (mul_nonneg (tvb_nonneg hg (st α)) (tvb_nonneg hg v'))
        (kern_pos _ _).le)
  have hstep2 : ∑ α ∈ inRegion B Λ x₀ u.S,
      (Fintype.card B : ℝ) * ∑ v' ∈ F,
        tvb C.range u.A g (st α) * tvb C.range u.A g v' * kern (st α) v' ≤
      (Fintype.card B : ℝ) ^ 2 * ∑ v ∈ F, ∑ v' ∈ F,
        tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ v' ∈ F, ∑ α ∈ inRegion B Λ x₀ u.S,
        tvb C.range u.A g (st α) * tvb C.range u.A g v' * kern (st α) v' ≤
        ∑ v' ∈ F, (Fintype.card B : ℝ) * ∑ v ∈ F,
          tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' := by
      apply Finset.sum_le_sum
      intro v' _
      exact sum_inRegion (B := B) (Λ := Λ) x₀ u.S
        (fun v => tvb C.range u.A g v * tvb C.range u.A g v' * kern v v')
        (fun v => mul_nonneg (mul_nonneg (tvb_nonneg hg v) (tvb_nonneg hg v')) (kern_pos _ _).le)
    calc (Fintype.card B : ℝ) * ∑ v' ∈ F, ∑ α ∈ inRegion B Λ x₀ u.S,
            tvb C.range u.A g (st α) * tvb C.range u.A g v' * kern (st α) v'
        ≤ (Fintype.card B : ℝ) * ∑ v' ∈ F, (Fintype.card B : ℝ) * ∑ v ∈ F,
            tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
      _ = (Fintype.card B : ℝ) ^ 2 * ∑ v' ∈ F, ∑ v ∈ F,
            tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' := by
          rw [← Finset.mul_sum]; ring
      _ = (Fintype.card B : ℝ) ^ 2 * ∑ v ∈ F, ∑ v' ∈ F,
            tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' := by
          rw [Finset.sum_comm]
  have hterm : ∀ v v', tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' =
      ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2 *
        (h (v - x₀) * h (v' - x₀) * kern (v - x₀) (v' - x₀)) := by
    intro v v'
    rw [tvb_scaled_eq, tvb_scaled_eq, kern_sub_eq x₀ v v']
    ring
  have hsum_eq : ∑ v ∈ F, ∑ v' ∈ F, tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' =
      ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2 *
        ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S, h y * h y' * kern y y' := by
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ v ∈ F, ∑ v' ∈ F, h (v - x₀) * h (v' - x₀) * kern (v - x₀) (v' - x₀)
        = ∑ v ∈ F, ∑ y' ∈ shiftedRegion Λ x₀ u.S, h (v - x₀) * h y' * kern (v - x₀) y' := by
          apply Finset.sum_congr rfl
          intro v _
          exact sum_shiftedRegion Λ x₀ u.S (fun y' => h (v - x₀) * h y' * kern (v - x₀) y')
      _ = ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S, h y * h y' * kern y y' :=
          sum_shiftedRegion Λ x₀ u.S (fun y => ∑ y' ∈ shiftedRegion Λ x₀ u.S, h y * h y' * kern y y')
  have hsum_nn : 0 ≤ ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S,
      h y * h y' * kern y y' :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ =>
      mul_nonneg (mul_nonneg (hh y) (hh y')) (kern_pos _ _).le
  have hfac_nn : 0 ≤ (u.A : ℝ) * (1 + (C.range : ℝ)) * K := by positivity
  calc regN C B Λ x₀ u g
      ≤ (Fintype.card B : ℝ) ^ 2 * ∑ v ∈ F, ∑ v' ∈ F,
          tvb C.range u.A g v * tvb C.range u.A g v' * kern v v' := le_trans hstep1 hstep2
    _ = ((Fintype.card B : ℝ) ^ 2 * ((u.A : ℝ) * (1 + (C.range : ℝ)) * K) ^ 2) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S, h y * h y' * kern y y' := by
        rw [hsum_eq]; ring
    _ ≤ ((Fintype.card B : ℝ) ^ 2 * M ^ 2) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S, h y * h y' * kern y y' :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfac_nn hM 2) (sq_nonneg _)) hsum_nn

/-! ### Smooth-part bounds -/

private lemma smoothW_nonneg {β : ℝ} (hβ : 1 ≤ β) (y : Fin d → ℤ) :
    0 ≤ Sums.smoothW β y := by
  unfold Sums.smoothW
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by positivity) _)

private lemma scale_tvb_factor_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c) :
    (u.A : ℝ) * (1 + C.range) * K ≤ c ^ 2 * T := by
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  calc (u.A : ℝ) * (1 + C.range) * K
      ≤ (c * T) * c := mul_le_mul hS.steps hKc hK0 (by positivity)
    _ = c ^ 2 * T := by ring

private lemma smooth_reg2_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K K₂ : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hK₂ : Summable (fun y : Fin d → ℤ => Sums.smoothW β y ^ 2) ∧
      ∑' y : Fin d → ℤ, Sums.smoothW β y ^ 2 ≤ K₂ * β ^ (-1 - (d : ℝ) / 2)) :
    reg2 C B Λ x₀ u (slopeS K β x₀) ≤
      ((Fintype.card B : ℝ) * c ^ 4 * K₂) * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2)) := by
  have hM := scale_tvb_factor_le hS hK0 hKc
  have h1 := reg2_scaled_le C B Λ x₀ u hK0 hM (Sums.smoothW β)
  have hsum : ∑ y ∈ shiftedRegion Λ x₀ u.S, Sums.smoothW β y ^ 2 ≤
      K₂ * β ^ (-1 - (d : ℝ) / 2) :=
    le_trans (hK₂.1.sum_le_tsum (shiftedRegion Λ x₀ u.S) (fun _ _ => sq_nonneg _)) hK₂.2
  calc reg2 C B Λ x₀ u (slopeS K β x₀)
      ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) ^ 2 *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, Sums.smoothW β y ^ 2 := h1
    _ ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) ^ 2 * (K₂ * β ^ (-1 - (d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((Fintype.card B : ℝ) * c ^ 4 * K₂) * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2)) := by ring

private lemma smooth_regN_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K KE : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c) (hKE0 : 0 < KE)
    (hKE : ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S,
      Sums.smoothW β y * Sums.smoothW β y' * (1 + ‖y - y'‖) ^ (2 - (d : ℝ)) ≤
        KE * β⁻¹ ^ 2 * u.S) :
    regN C B Λ x₀ u (slopeS K β x₀) ≤
      ((Fintype.card B : ℝ) ^ 2 * c ^ 5 * KE) * (T ^ 2 * β ^ (-1 / 2 + deltaExp d / 4)) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hM := scale_tvb_factor_le hS hK0 hKc
  have h1 := regN_scaled_le C B Λ x₀ u hK0 hM (Sums.smoothW β) (smoothW_nonneg hS.β_ge)
  have hexp : (-2 : ℝ) + (3 / 2 + deltaExp d / 4) = -1 / 2 + deltaExp d / 4 := by ring
  have hsum : KE * β⁻¹ ^ 2 * u.S ≤ KE * c * β ^ (-1 / 2 + deltaExp d / 4) := by
    calc KE * β⁻¹ ^ 2 * u.S
        ≤ KE * β⁻¹ ^ 2 * (c * cutR d β) :=
          mul_le_mul_of_nonneg_left hS.S.2 (by positivity)
      _ = KE * c * (β ^ (-2 : ℝ) * β ^ (3 / 2 + deltaExp d / 4)) := by
          rw [inv_sq_eq_rpow_neg_two hβ0]; unfold cutR; ring
      _ = KE * c * β ^ (-1 / 2 + deltaExp d / 4) := by
          rw [← Real.rpow_add hβ0, hexp]
  calc regN C B Λ x₀ u (slopeS K β x₀)
      ≤ (Fintype.card B : ℝ) ^ 2 * (c ^ 2 * T) ^ 2 *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S,
            Sums.smoothW β y * Sums.smoothW β y' * kern y y' := h1
    _ ≤ (Fintype.card B : ℝ) ^ 2 * (c ^ 2 * T) ^ 2 * (KE * c * β ^ (-1 / 2 + deltaExp d / 4)) :=
        mul_le_mul_of_nonneg_left (le_trans hKE hsum) (by positivity)
    _ = ((Fintype.card B : ℝ) ^ 2 * c ^ 5 * KE) * (T ^ 2 * β ^ (-1 / 2 + deltaExp d / 4)) := by
        ring

private lemma smooth_reg1_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K K₁ : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c) (hK₁0 : 0 < K₁)
    (hK₁ : ∑ y ∈ shiftedRegion Λ x₀ u.S, Sums.smoothW β y ≤ K₁ * β⁻¹ * u.S) :
    reg1 C B Λ x₀ u (slopeS K β x₀) ≤
      ((Fintype.card B : ℝ) * c ^ 3 * K₁) * (T * β ^ (1 / 2 + deltaExp d / 4)) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hM := scale_tvb_factor_le hS hK0 hKc
  have h1 := reg1_scaled_le C B Λ x₀ u hK0 hM (Sums.smoothW β) (smoothW_nonneg hS.β_ge)
  have hexp : (-1 : ℝ) + (3 / 2 + deltaExp d / 4) = 1 / 2 + deltaExp d / 4 := by ring
  have hsum : K₁ * β⁻¹ * u.S ≤ K₁ * c * β ^ (1 / 2 + deltaExp d / 4) := by
    calc K₁ * β⁻¹ * u.S
        ≤ K₁ * β⁻¹ * (c * cutR d β) :=
          mul_le_mul_of_nonneg_left hS.S.2 (by positivity)
      _ = K₁ * c * (β ^ (-1 : ℝ) * β ^ (3 / 2 + deltaExp d / 4)) := by
          rw [← Real.rpow_neg_one β]; unfold cutR; ring
      _ = K₁ * c * β ^ (1 / 2 + deltaExp d / 4) := by
          rw [← Real.rpow_add hβ0, hexp]
  calc reg1 C B Λ x₀ u (slopeS K β x₀)
      ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, Sums.smoothW β y := h1
    _ ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) * (K₁ * c * β ^ (1 / 2 + deltaExp d / 4)) :=
        mul_le_mul_of_nonneg_left (le_trans hK₁ hsum) (by positivity)
    _ = ((Fintype.card B : ℝ) * c ^ 3 * K₁) * (T * β ^ (1 / 2 + deltaExp d / 4)) := by ring

private lemma smooth_rest_rpow_le (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)) ≤
      β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4) := by
  have hβ0 : 0 < β := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε0 : 0 < deltaExp d := deltaExp_pos d hd
  have hdiff : (-((d : ℝ) + 4) / 2 - deltaExp d / 4) -
      ((-2 : ℝ) + (3 / 2 + deltaExp d / 4) * (2 - (d : ℝ))) =
      ((d : ℝ) - 3) * (1 + deltaExp d / 4) := by ring
  have hnn : 0 ≤ ((d : ℝ) - 3) * (1 + deltaExp d / 4) :=
    mul_nonneg (by linarith) (by linarith)
  have hexp : (-2 : ℝ) + (3 / 2 + deltaExp d / 4) * (2 - (d : ℝ)) ≤
      -((d : ℝ) + 4) / 2 - deltaExp d / 4 := by linarith
  unfold cutR
  rw [← Real.rpow_mul hβ0.le]
  exact rpow_mul_le hβ hexp

private lemma smooth_rest_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c r₁ rs : ℝ} (hS : Scale C u lam Kc β T c)
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * β⁻¹))
    (hrs0 : 0 ≤ rs) (hrs : rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ))))) :
    u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)) ≤
      (c ^ 4 + c ^ 3) * (T * small d β T) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hR0 : 0 < cutR d β := scale_cutR_pos hS
  rw [hS.ϱ]
  have hCkR : u.Ck * cutR d β ^ 2 ≤ c * cutR d β ^ (2 : ℝ) := by
    rw [sq_eq_rpow_two]
    exact mul_le_mul_of_nonneg_right hS.Ck.2 (Real.rpow_pos_of_pos hR0 _).le
  have hexpR : -(d : ℝ) + 2 = 2 - (d : ℝ) := by ring
  have hrs_part : rs * (u.Ck * cutR d β ^ 2) ≤ c ^ 2 * T * β⁻¹ * cutR d β ^ (2 - (d : ℝ)) := by
    calc rs * (u.Ck * cutR d β ^ 2)
        ≤ (c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ))))) * (c * cutR d β ^ (2 : ℝ)) :=
          mul_le_mul hrs hCkR (mul_nonneg hS.Ck.1 (sq_nonneg _)) (by positivity)
      _ = c ^ 2 * T * β⁻¹ * (cutR d β ^ (-(d : ℝ)) * cutR d β ^ (2 : ℝ)) := by ring
      _ = c ^ 2 * T * β⁻¹ * cutR d β ^ (2 - (d : ℝ)) := by rw [← Real.rpow_add hR0, hexpR]
  have ht1 : r₁ * (rs * (u.Ck * cutR d β ^ 2)) ≤
      c ^ 3 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)))) := by
    calc r₁ * (rs * (u.Ck * cutR d β ^ 2))
        ≤ (c * (T * β⁻¹)) * (c ^ 2 * T * β⁻¹ * cutR d β ^ (2 - (d : ℝ))) :=
          mul_le_mul hr₁ hrs_part
            (mul_nonneg hrs0 (mul_nonneg hS.Ck.1 (sq_nonneg _))) (by positivity)
      _ = c ^ 3 * (T ^ 2 * (β⁻¹ ^ 2 * cutR d β ^ (2 - (d : ℝ)))) := by ring
      _ = c ^ 3 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)))) := by
          rw [inv_sq_eq_rpow_neg_two hβ0]
  have ht2 : r₁ * (cutR d β ^ (2 - (d : ℝ)) * r₁) ≤
      c ^ 2 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)))) := by
    calc r₁ * (cutR d β ^ (2 - (d : ℝ)) * r₁)
        ≤ (c * (T * β⁻¹)) * (cutR d β ^ (2 - (d : ℝ)) * (c * (T * β⁻¹))) :=
          mul_le_mul hr₁
            (mul_le_mul_of_nonneg_left hr₁ (Real.rpow_pos_of_pos hR0 _).le)
            (mul_nonneg (Real.rpow_pos_of_pos hR0 _).le hr₁0) (by positivity)
      _ = c ^ 2 * (T ^ 2 * (β⁻¹ ^ 2 * cutR d β ^ (2 - (d : ℝ)))) := by ring
      _ = c ^ 2 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)))) := by
          rw [inv_sq_eq_rpow_neg_two hβ0]
  have hsum_nn : 0 ≤ r₁ * (rs * (u.Ck * cutR d β ^ 2) + cutR d β ^ (2 - (d : ℝ)) * r₁) :=
    mul_nonneg hr₁0 (add_nonneg (mul_nonneg hrs0 (mul_nonneg hS.Ck.1 (sq_nonneg _)))
      (mul_nonneg (Real.rpow_pos_of_pos hR0 _).le hr₁0))
  have hbr := smooth_rest_rpow_le C.hd hS.β_ge
  calc u.KC * (r₁ * (rs * (u.Ck * cutR d β ^ 2) + cutR d β ^ (2 - (d : ℝ)) * r₁))
      ≤ c * (r₁ * (rs * (u.Ck * cutR d β ^ 2) + cutR d β ^ (2 - (d : ℝ)) * r₁)) :=
        mul_le_mul_of_nonneg_right hS.KC.2 hsum_nn
    _ = c * (r₁ * (rs * (u.Ck * cutR d β ^ 2)) + r₁ * (cutR d β ^ (2 - (d : ℝ)) * r₁)) := by ring
    _ ≤ c * (c ^ 3 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)))) +
          c ^ 2 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hc0
    _ = (c ^ 4 + c ^ 3) * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - (d : ℝ)))) := by ring
    _ ≤ (c ^ 4 + c ^ 3) * (T ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr (sq_nonneg T)) (by positivity)
    _ = (c ^ 4 + c ^ 3) * (T * small d β T) := by rw [scale_T_mul_small_eq hS]

private lemma smooth_meanPrice_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K r₁ rs C₂ CE : ℝ} (hS : Scale C u lam Kc β T c)
    (hK0 : 0 ≤ K) (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * β⁻¹))
    (hrs0 : 0 ≤ rs) (hrs : rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))
    (hC₂0 : 0 ≤ C₂) (hCE0 : 0 ≤ CE)
    (hreg2 : reg2 C B Λ x₀ u (slopeS K β x₀) ≤ C₂ * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2)))
    (hregN : regN C B Λ x₀ u (slopeS K β x₀) ≤ CE * (T ^ 2 * β ^ (-1 / 2 + deltaExp d / 4))) :
    meanPrice C B Λ x₀ u lam Kc (slopeS K β x₀) r₁ rs ≤
      3 * (2 * c ^ 2 * C₂ + c * ((1 + c ^ 2 * 2 ^ d) * (c * C₂) +
        c ^ 4 * (1 + 2 * 2 ^ d) * CE) + (c ^ 4 + c ^ 3)) * (T * small d β T) := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
  have hε1 : deltaExp d ≤ 1 / 300 := deltaExp_le d C.hd
  have hg : ∀ v, 0 ≤ slopeS K β x₀ v := fun v => mul_nonneg hK0 (smoothW_nonneg hS.β_ge _)
  have hlam_reg2 : lam * reg2 C B Λ x₀ u (slopeS K β x₀) ≤
      (c * C₂) * (T ^ 2 * β ^ (-1 - (d : ℝ))) := by
    have hexp : -(d : ℝ) / 2 + (-1 - (d : ℝ) / 2) = -1 - (d : ℝ) := by ring
    calc lam * reg2 C B Λ x₀ u (slopeS K β x₀)
        ≤ (c * β ^ (-(d : ℝ) / 2)) * (C₂ * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2))) :=
          mul_le_mul hS.lam.2 hreg2 (reg2_nonneg _ _ _ _ _ _) (by positivity)
      _ = (c * C₂) * (T ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-1 - (d : ℝ) / 2))) := by ring
      _ = (c * C₂) * (T ^ 2 * β ^ (-1 - (d : ℝ))) := by rw [← Real.rpow_add hβ0, hexp]
  have hP1 : u.KP C * (lam * reg2 C B Λ x₀ u (slopeS K β x₀)) ≤
      (2 * c ^ 2 * C₂) * (T * small d β T) := by
    have hKP : u.KP C ≤ 2 * c * β ^ deltaExp d := by
      calc u.KP C ≤ c * T := hS.KP.2
        _ ≤ c * (2 * β ^ deltaExp d) := mul_le_mul_of_nonneg_left hS.T_le hc0
        _ = 2 * c * β ^ deltaExp d := by ring
    calc u.KP C * (lam * reg2 C B Λ x₀ u (slopeS K β x₀))
        ≤ (2 * c * β ^ deltaExp d) * ((c * C₂) * (T ^ 2 * β ^ (-1 - (d : ℝ)))) :=
          mul_le_mul hKP hlam_reg2 (mul_nonneg hS.lam.1 (reg2_nonneg _ _ _ _ _ _)) (by positivity)
      _ = (2 * c ^ 2 * C₂) * (T ^ 2 * (β ^ deltaExp d * β ^ (-1 - (d : ℝ)))) := by ring
      _ ≤ (2 * c ^ 2 * C₂) * (T ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (sq_nonneg T))
            (by positivity)
      _ = (2 * c ^ 2 * C₂) * (T * small d β T) := by rw [scale_T_mul_small_eq hS]
  have hP2 : (lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeS K β x₀) ≤
      ((1 + c ^ 2 * 2 ^ d) * (c * C₂)) * (T * small d β T) := by
    have hfac : lam + (Kc : ℝ) * lam ^ 2 ≤ (1 + c ^ 2 * 2 ^ d) * lam := by
      have hKc := scale_Kc_mul_lam_le C.hd hS
      calc lam + (Kc : ℝ) * lam ^ 2
          = (1 + (Kc : ℝ) * lam) * lam := by ring
        _ ≤ (1 + c ^ 2 * 2 ^ d) * lam := mul_le_mul_of_nonneg_right (by linarith) hS.lam.1
    calc (lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeS K β x₀)
        ≤ (1 + c ^ 2 * 2 ^ d) * (lam * reg2 C B Λ x₀ u (slopeS K β x₀)) := by
          have := mul_le_mul_of_nonneg_right hfac (reg2_nonneg C B Λ x₀ u (slopeS K β x₀))
          linarith
      _ ≤ (1 + c ^ 2 * 2 ^ d) * ((c * C₂) * (T ^ 2 * β ^ (-1 - (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlam_reg2 (by positivity)
      _ = ((1 + c ^ 2 * 2 ^ d) * (c * C₂)) * (T ^ 2 * β ^ (-1 - (d : ℝ))) := by ring
      _ ≤ ((1 + c ^ 2 * 2 ^ d) * (c * C₂)) *
            (T ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hS.β_ge (by linarith)) (sq_nonneg T))
            (by positivity)
      _ = ((1 + c ^ 2 * 2 ^ d) * (c * C₂)) * (T * small d β T) := by rw [scale_T_mul_small_eq hS]
  have hP3 : (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeS K β x₀) ≤
      (c ^ 4 * (1 + 2 * 2 ^ d) * CE) * (T * small d β T) := by
    have hcoeff : u.η ^ 2 + 2 * (Kc : ℝ) * lam ≤
        (c ^ 2 * (1 + 2 * 2 ^ d)) * β ^ (-deltaExp d / 2) := by
      have hη := scale_eta_sq_le hS
      have hKc := scale_Kc_mul_lam_le_eps C.hd hS
      linarith
    have hpre : u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3 ≤
        (c ^ 4 * (1 + 2 * 2 ^ d)) * β ^ (-deltaExp d / 2 - (d : ℝ)) := by
      have hadd : -deltaExp d / 2 + -(d : ℝ) = -deltaExp d / 2 - (d : ℝ) := by ring
      calc u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3
          = (u.η ^ 2 + 2 * (Kc : ℝ) * lam) * lam ^ 2 := by ring
        _ ≤ ((c ^ 2 * (1 + 2 * 2 ^ d)) * β ^ (-deltaExp d / 2)) * (c ^ 2 * β ^ (-(d : ℝ))) :=
            mul_le_mul hcoeff (scale_lam_sq_le hS) (sq_nonneg lam) (by positivity)
        _ = (c ^ 4 * (1 + 2 * 2 ^ d)) * (β ^ (-deltaExp d / 2) * β ^ (-(d : ℝ))) := by ring
        _ = (c ^ 4 * (1 + 2 * 2 ^ d)) * β ^ (-deltaExp d / 2 - (d : ℝ)) := by
            rw [← Real.rpow_add hβ0, hadd]
    calc (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeS K β x₀)
        ≤ ((c ^ 4 * (1 + 2 * 2 ^ d)) * β ^ (-deltaExp d / 2 - (d : ℝ))) *
            (CE * (T ^ 2 * β ^ (-1 / 2 + deltaExp d / 4))) :=
          mul_le_mul hpre hregN (regN_nonneg _ _ _ _ _ _ hg) (by positivity)
      _ = (c ^ 4 * (1 + 2 * 2 ^ d) * CE) *
            (T ^ 2 * (β ^ (-deltaExp d / 2 - (d : ℝ)) * β ^ (-1 / 2 + deltaExp d / 4))) := by ring
      _ ≤ (c ^ 4 * (1 + 2 * 2 ^ d) * CE) *
            (T ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) (sq_nonneg T))
            (by positivity)
      _ = (c ^ 4 * (1 + 2 * 2 ^ d) * CE) * (T * small d β T) := by rw [scale_T_mul_small_eq hS]
  have hmid_nn : 0 ≤ (lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeS K β x₀) +
      (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeS K β x₀) :=
    add_nonneg
      (mul_nonneg (add_nonneg hS.lam.1 (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (reg2_nonneg _ _ _ _ _ _))
      (mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hS.lam.1 3)))
        (regN_nonneg _ _ _ _ _ _ hg))
  have hmid : u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) *
      ((lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeS K β x₀) +
        (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeS K β x₀)) ≤
      c * ((1 + c ^ 2 * 2 ^ d) * (c * C₂) + c ^ 4 * (1 + 2 * 2 ^ d) * CE) *
        (T * small d β T) := by
    calc u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) *
          ((lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeS K β x₀) +
            (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeS K β x₀))
        ≤ c * ((lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeS K β x₀) +
            (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeS K β x₀)) :=
          mul_le_mul_of_nonneg_right hS.KC' hmid_nn
      _ ≤ c * (((1 + c ^ 2 * 2 ^ d) * (c * C₂)) * (T * small d β T) +
            (c ^ 4 * (1 + 2 * 2 ^ d) * CE) * (T * small d β T)) :=
          mul_le_mul_of_nonneg_left (add_le_add hP2 hP3) hc0
      _ = c * ((1 + c ^ 2 * 2 ^ d) * (c * C₂) + c ^ 4 * (1 + 2 * 2 ^ d) * CE) *
            (T * small d β T) := by ring
  have hrest := smooth_rest_le hS hr₁0 hr₁ hrs0 hrs
  unfold meanPrice
  linarith

private lemma smooth_meanSq_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K r₁ rs C₁ C₂ : ℝ} (hS : Scale C u lam Kc β T c)
    (hK0 : 0 ≤ K) (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * β⁻¹))
    (hrs0 : 0 ≤ rs) (hrs : rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hreg1 : reg1 C B Λ x₀ u (slopeS K β x₀) ≤ C₁ * (T * β ^ (1 / 2 + deltaExp d / 4)))
    (hreg2 : reg2 C B Λ x₀ u (slopeS K β x₀) ≤ C₂ * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2))) :
    meanSq C B Λ x₀ u lam (slopeS K β x₀) r₁ rs ≤
      (16 * (d : ℝ) * c * C₂ + 8 * c * C₂ + 8 * c ^ 2 * C₁ ^ 2 + 4 * c ^ 2) * small d β T := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
  have hε1 : deltaExp d ≤ 1 / 300 := deltaExp_le d C.hd
  have hdε : (d : ℝ) * deltaExp d = 1 / 100 := mul_deltaExp d C.hd
  have hg : ∀ v, 0 ≤ slopeS K β x₀ v := fun v => mul_nonneg hK0 (smoothW_nonneg hS.β_ge _)
  have hT2 : T ^ 2 ≤ 2 * (T * β ^ deltaExp d) := by
    calc T ^ 2 = T * T := sq T
      _ ≤ T * (2 * β ^ deltaExp d) := mul_le_mul_of_nonneg_left hS.T_le hT0
      _ = 2 * (T * β ^ deltaExp d) := by ring
  have hlam_reg2 : lam * reg2 C B Λ x₀ u (slopeS K β x₀) ≤ (2 * c * C₂) * small d β T := by
    have hexp : -(d : ℝ) / 2 + (-1 - (d : ℝ) / 2) = -1 - (d : ℝ) := by ring
    calc lam * reg2 C B Λ x₀ u (slopeS K β x₀)
        ≤ (c * β ^ (-(d : ℝ) / 2)) * (C₂ * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2))) :=
          mul_le_mul hS.lam.2 hreg2 (reg2_nonneg _ _ _ _ _ _) (by positivity)
      _ = (c * C₂) * (T ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-1 - (d : ℝ) / 2))) := by ring
      _ = (c * C₂) * (T ^ 2 * β ^ (-1 - (d : ℝ))) := by rw [← Real.rpow_add hβ0, hexp]
      _ ≤ (c * C₂) * ((2 * (T * β ^ deltaExp d)) * β ^ (-1 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT2 (Real.rpow_pos_of_pos hβ0 _).le) (by positivity)
      _ = (2 * c * C₂) * (T * (β ^ deltaExp d * β ^ (-1 - (d : ℝ)))) := by ring
      _ ≤ (2 * c * C₂) * (T * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) hT0) (by positivity)
      _ = (2 * c * C₂) * small d β T := by rw [scale_small_eq hS]
  have hQ1 : 8 * (d : ℝ) * (lam * reg2 C B Λ x₀ u (slopeS K β x₀)) ≤
      (16 * (d : ℝ) * c * C₂) * small d β T := by
    have := mul_le_mul_of_nonneg_left hlam_reg2 (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ))
    linarith
  have hQ2 : 4 * (u.lk d ^ 2 * (lam * reg2 C B Λ x₀ u (slopeS K β x₀))) ≤
      (8 * c * C₂) * small d β T := by
    have hlk1 : u.lk d ^ 2 ≤ 1 := by
      calc u.lk d ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (scale_lk_nonneg u d) (scale_lk_le_one hS) 2
        _ = 1 := one_pow 2
    have h1 : u.lk d ^ 2 * (lam * reg2 C B Λ x₀ u (slopeS K β x₀)) ≤
        1 * ((2 * c * C₂) * small d β T) :=
      mul_le_mul hlk1 hlam_reg2 (mul_nonneg hS.lam.1 (reg2_nonneg _ _ _ _ _ _)) (by norm_num)
    linarith
  have hQ3 : 4 * (u.lk d ^ 2 * (lam ^ 2 * reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2)) ≤
      (8 * c ^ 2 * C₁ ^ 2) * small d β T := by
    have hexp1 : 2 * (1 / 2 + deltaExp d / 4) = 1 + deltaExp d / 2 := by ring
    have hreg1_sq : reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2 ≤
        C₁ ^ 2 * (T ^ 2 * β ^ (1 + deltaExp d / 2)) := by
      calc reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2
          ≤ (C₁ * (T * β ^ (1 / 2 + deltaExp d / 4))) ^ 2 :=
            pow_le_pow_left₀ (reg1_nonneg _ _ _ _ _ _ hg) hreg1 2
        _ = C₁ ^ 2 * (T ^ 2 * (β ^ (1 / 2 + deltaExp d / 4)) ^ 2) := by ring
        _ = C₁ ^ 2 * (T ^ 2 * β ^ (1 + deltaExp d / 2)) := by rw [rpow_sq hβ0.le, hexp1]
    have hreg1_sq' : reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2 ≤
        (2 * C₁ ^ 2) * (T * β ^ (1 + 3 * deltaExp d / 2)) := by
      have hexp2 : deltaExp d + (1 + deltaExp d / 2) = 1 + 3 * deltaExp d / 2 := by ring
      calc reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2
          ≤ C₁ ^ 2 * ((2 * (T * β ^ deltaExp d)) * β ^ (1 + deltaExp d / 2)) :=
            le_trans hreg1_sq (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hT2 (Real.rpow_pos_of_pos hβ0 _).le) (sq_nonneg C₁))
        _ = (2 * C₁ ^ 2) * (T * (β ^ deltaExp d * β ^ (1 + deltaExp d / 2))) := by ring
        _ = (2 * C₁ ^ 2) * (T * β ^ (1 + 3 * deltaExp d / 2)) := by
            rw [← Real.rpow_add hβ0, hexp2]
    have hprod1 : u.lk d ^ 2 * lam ^ 2 ≤ c ^ 2 * β ^ (-(21 * (d : ℝ))) := by
      have hexp3 : -(20 * (d : ℝ)) + -(d : ℝ) = -(21 * (d : ℝ)) := by ring
      calc u.lk d ^ 2 * lam ^ 2
          ≤ β ^ (-(20 * (d : ℝ))) * (c ^ 2 * β ^ (-(d : ℝ))) :=
            mul_le_mul (scale_lk_sq_le_rpow hS) (scale_lam_sq_le hS) (sq_nonneg lam) (by positivity)
        _ = c ^ 2 * (β ^ (-(20 * (d : ℝ))) * β ^ (-(d : ℝ))) := by ring
        _ = c ^ 2 * β ^ (-(21 * (d : ℝ))) := by rw [← Real.rpow_add hβ0, hexp3]
    calc 4 * (u.lk d ^ 2 * (lam ^ 2 * reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2))
        = 4 * ((u.lk d ^ 2 * lam ^ 2) * reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2) := by ring
      _ ≤ 4 * ((c ^ 2 * β ^ (-(21 * (d : ℝ)))) *
            ((2 * C₁ ^ 2) * (T * β ^ (1 + 3 * deltaExp d / 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hprod1 hreg1_sq' (sq_nonneg _) (by positivity)) (by norm_num)
      _ = (8 * c ^ 2 * C₁ ^ 2) *
            (T * (β ^ (-(21 * (d : ℝ))) * β ^ (1 + 3 * deltaExp d / 2))) := by ring
      _ ≤ (8 * c ^ 2 * C₁ ^ 2) * (T * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) hT0) (by positivity)
      _ = (8 * c ^ 2 * C₁ ^ 2) * small d β T := by rw [scale_small_eq hS]
  have hQ4 : 2 * (rs * r₁) ≤ (4 * c ^ 2) * small d β T := by
    have hR0 : 0 < cutR d β := scale_cutR_pos hS
    have hRs : cutR d β ^ (-(d : ℝ)) = β ^ ((3 / 2 + deltaExp d / 4) * -(d : ℝ)) :=
      scale_cutR_rpow hS _
    have hexp_r : (-2 : ℝ) + (3 / 2 + deltaExp d / 4) * -(d : ℝ) =
        -2 - 3 / 2 * (d : ℝ) - (d : ℝ) * deltaExp d / 4 := by ring
    have hexp_le : deltaExp d + (-2 - 3 / 2 * (d : ℝ) - (d : ℝ) * deltaExp d / 4) ≤
        -((d : ℝ) + 4) / 2 - deltaExp d / 4 := by
      rw [hdε]; linarith
    calc 2 * (rs * r₁)
        ≤ 2 * ((c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ))))) * (c * (T * β⁻¹))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrs hr₁ hr₁0 (by positivity)) (by norm_num)
      _ = (2 * c ^ 2) * (T ^ 2 * (β⁻¹ ^ 2 * cutR d β ^ (-(d : ℝ)))) := by ring
      _ = (2 * c ^ 2) * (T ^ 2 * (β ^ (-2 : ℝ) * β ^ ((3 / 2 + deltaExp d / 4) * -(d : ℝ)))) := by
          rw [inv_sq_eq_rpow_neg_two hβ0, hRs]
      _ = (2 * c ^ 2) * (T ^ 2 * β ^ (-2 - 3 / 2 * (d : ℝ) - (d : ℝ) * deltaExp d / 4)) := by
          rw [← Real.rpow_add hβ0, hexp_r]
      _ ≤ (2 * c ^ 2) * ((2 * (T * β ^ deltaExp d)) *
            β ^ (-2 - 3 / 2 * (d : ℝ) - (d : ℝ) * deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT2 (Real.rpow_pos_of_pos hβ0 _).le) (by positivity)
      _ = (4 * c ^ 2) * (T * (β ^ deltaExp d *
            β ^ (-2 - 3 / 2 * (d : ℝ) - (d : ℝ) * deltaExp d / 4))) := by ring
      _ ≤ (4 * c ^ 2) * (T * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge hexp_le) hT0) (by positivity)
      _ = (4 * c ^ 2) * small d β T := by rw [scale_small_eq hS]
  calc meanSq C B Λ x₀ u lam (slopeS K β x₀) r₁ rs
      = 8 * (d : ℝ) * (lam * reg2 C B Λ x₀ u (slopeS K β x₀)) +
          4 * (u.lk d ^ 2 * (lam * reg2 C B Λ x₀ u (slopeS K β x₀))) +
          4 * (u.lk d ^ 2 * (lam ^ 2 * reg1 C B Λ x₀ u (slopeS K β x₀) ^ 2)) +
          2 * (rs * r₁) := by unfold meanSq; ring
    _ ≤ (16 * (d : ℝ) * c * C₂) * small d β T + (8 * c * C₂) * small d β T +
          (8 * c ^ 2 * C₁ ^ 2) * small d β T + (4 * c ^ 2) * small d β T := by linarith
    _ = (16 * (d : ℝ) * c * C₂ + 8 * c * C₂ + 8 * c ^ 2 * C₁ ^ 2 + 4 * c ^ 2) *
          small d β T := by ring

private lemma smooth_meanErr_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K r₁ C₁ : ℝ} (hS : Scale C u lam Kc β T c)
    (hK0 : 0 ≤ K) (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * β⁻¹)) (hC₁0 : 0 ≤ C₁)
    (hreg1 : reg1 C B Λ x₀ u (slopeS K β x₀) ≤ C₁ * (T * β ^ (1 / 2 + deltaExp d / 4))) :
    meanErr C B Λ x₀ u lam (slopeS K β x₀) r₁ ≤ (2 * c * C₁ + c) * small d β T := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
  have hε1 : deltaExp d ≤ 1 / 300 := deltaExp_le d C.hd
  have hg : ∀ v, 0 ≤ slopeS K β x₀ v := fun v => mul_nonneg hK0 (smoothW_nonneg hS.β_ge _)
  have hE1 : u.lk d * (2 * (lam * reg1 C B Λ x₀ u (slopeS K β x₀))) ≤
      (2 * c * C₁) * small d β T := by
    have hlam1 : lam * reg1 C B Λ x₀ u (slopeS K β x₀) ≤
        (c * C₁) * (T * β ^ (-(d : ℝ) / 2 + (1 / 2 + deltaExp d / 4))) := by
      calc lam * reg1 C B Λ x₀ u (slopeS K β x₀)
          ≤ (c * β ^ (-(d : ℝ) / 2)) * (C₁ * (T * β ^ (1 / 2 + deltaExp d / 4))) :=
            mul_le_mul hS.lam.2 hreg1 (reg1_nonneg _ _ _ _ _ _ hg) (by positivity)
        _ = (c * C₁) * (T * (β ^ (-(d : ℝ) / 2) * β ^ (1 / 2 + deltaExp d / 4))) := by ring
        _ = (c * C₁) * (T * β ^ (-(d : ℝ) / 2 + (1 / 2 + deltaExp d / 4))) := by
            rw [← Real.rpow_add hβ0]
    calc u.lk d * (2 * (lam * reg1 C B Λ x₀ u (slopeS K β x₀)))
        ≤ β ^ (-(10 * (d : ℝ))) *
            (2 * ((c * C₁) * (T * β ^ (-(d : ℝ) / 2 + (1 / 2 + deltaExp d / 4))))) :=
          mul_le_mul hS.lk (mul_le_mul_of_nonneg_left hlam1 (by norm_num))
            (mul_nonneg (by norm_num) (mul_nonneg hS.lam.1 (reg1_nonneg _ _ _ _ _ _ hg)))
            (by positivity)
      _ = (2 * c * C₁) * (T * (β ^ (-(10 * (d : ℝ))) *
            β ^ (-(d : ℝ) / 2 + (1 / 2 + deltaExp d / 4)))) := by ring
      _ ≤ (2 * c * C₁) * (T * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) hT0) (by positivity)
      _ = (2 * c * C₁) * small d β T := by rw [scale_small_eq hS]
  have hE2 : u.lk d * r₁ ≤ c * small d β T := by
    calc u.lk d * r₁
        ≤ β ^ (-(10 * (d : ℝ))) * (c * (T * β⁻¹)) :=
          mul_le_mul hS.lk hr₁ hr₁0 (by positivity)
      _ = c * (T * (β ^ (-(10 * (d : ℝ))) * β ^ (-1 : ℝ))) := by
          rw [← Real.rpow_neg_one β]; ring
      _ ≤ c * (T * β ^ (-((d : ℝ) + 4) / 2 - deltaExp d / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_mul_le hS.β_ge (by linarith)) hT0) hc0
      _ = c * small d β T := by rw [scale_small_eq hS]
  unfold meanErr
  linarith

/-- **One block of the part of the later periods.** -/
theorem budget_smooth (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (c : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T K r₁ rs : ℝ), Scale C u lam Kc β T c → 0 ≤ K → K ≤ c → 0 ≤ r₁ → r₁ ≤ c * (T * β⁻¹) →
      0 ≤ rs → rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))) →
        meanPrice C B Λ x₀ u lam Kc (slopeS K β x₀) r₁ rs ≤ c' * (T * small d β T) ∧
        meanSq C B Λ x₀ u lam (slopeS K β x₀) r₁ rs ≤ c' * small d β T ∧
        meanErr C B Λ x₀ u lam (slopeS K β x₀) r₁ ≤ c' * small d β T := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := Sums.smoothW_sum C.hd
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := Sums.smoothW_sq C.hd
  obtain ⟨KE, hKE_pos, hKE⟩ := Sums.smoothW_energy C.hd
  let C₁ : ℝ := (Fintype.card B : ℝ) * c ^ 3 * K₁
  let C₂ : ℝ := (Fintype.card B : ℝ) * c ^ 4 * K₂
  let CE : ℝ := (Fintype.card B : ℝ) ^ 2 * c ^ 5 * KE
  let M₁ : ℝ := 3 * (2 * c ^ 2 * C₂ + c * ((1 + c ^ 2 * 2 ^ d) * (c * C₂) +
    c ^ 4 * (1 + 2 * 2 ^ d) * CE) + (c ^ 4 + c ^ 3))
  let M₂ : ℝ := 16 * (d : ℝ) * c * C₂ + 8 * c * C₂ + 8 * c ^ 2 * C₁ ^ 2 + 4 * c ^ 2
  let M₃ : ℝ := 2 * c * C₁ + c
  refine ⟨max 1 (max M₁ (max M₂ M₃)), le_max_left _ _, ?_⟩
  intro Λ x₀ u lam Kc β T K r₁ rs hS hK0 hKc hr₁0 hr₁ hrs0 hrs
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hCE0 : 0 ≤ CE := by positivity
  have hreg1 : reg1 C B Λ x₀ u (slopeS K β x₀) ≤ C₁ * (T * β ^ (1 / 2 + deltaExp d / 4)) :=
    smooth_reg1_bound hS hK0 hKc hK₁_pos
      (hK₁ β (shiftedRegion Λ x₀ u.S) u.S hS.β_ge hS.S.1 (fun _ hy => mem_shiftedRegion_norm hy))
  have hreg2 : reg2 C B Λ x₀ u (slopeS K β x₀) ≤ C₂ * (T ^ 2 * β ^ (-1 - (d : ℝ) / 2)) :=
    smooth_reg2_bound hS hK0 hKc (hK₂ β hS.β_ge)
  have hregN : regN C B Λ x₀ u (slopeS K β x₀) ≤ CE * (T ^ 2 * β ^ (-1 / 2 + deltaExp d / 4)) :=
    smooth_regN_bound hS hK0 hKc hKE_pos
      (hKE β (shiftedRegion Λ x₀ u.S) u.S hS.β_ge hS.S.1 (fun _ hy => mem_shiftedRegion_norm hy))
  have hsm0 : 0 ≤ small d β T := scale_small_nonneg C.hd hS
  have hTsm0 : 0 ≤ T * small d β T := mul_nonneg (scale_T_pos C.hd hS).le hsm0
  have hM₁ : M₁ ≤ max 1 (max M₁ (max M₂ M₃)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂ : M₂ ≤ max 1 (max M₁ (max M₂ M₃)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM₃ : M₃ ≤ max 1 (max M₁ (max M₂ M₃)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (smooth_meanPrice_le hS hK0 hr₁0 hr₁ hrs0 hrs hC₂0 hCE0 hreg2 hregN)
      (mul_le_mul_of_nonneg_right hM₁ hTsm0)
  · exact le_trans (smooth_meanSq_le hS hK0 hr₁0 hr₁ hrs0 hrs hC₁0 hC₂0 hreg1 hreg2)
      (mul_le_mul_of_nonneg_right hM₂ hsm0)
  · exact le_trans (smooth_meanErr_le hS hK0 hr₁0 hr₁ hC₁0 hreg1)
      (mul_le_mul_of_nonneg_right hM₃ hsm0)

/-! ### Point-part bounds -/

private def pointBud (d : ℕ) (β T s : ℝ) : ℝ :=
  T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)

private lemma pointBud_nonneg {β T s : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hs : 0 ≤ s) :
    0 ≤ pointBud d β T s := by
  unfold pointBud
  have h1s : 0 < 1 + s := by linarith
  exact mul_nonneg (mul_nonneg (pow_nonneg hT _) (Real.rpow_pos_of_pos hβ _).le)
    (Real.rpow_pos_of_pos h1s _).le

private lemma wide_ratio_le (d : ℕ) {ρ s : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s) :
    (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide ρ s)⁻¹ ≤
      ρ ^ (d + 2) * (1 + s) ^ (-(1 / 2 : ℝ)) := by
  have ha1 : 1 ≤ Real.sqrt (1 + s) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)
  have ha0 : 0 < Real.sqrt (1 + s) := by linarith
  have hb_ge_a : Real.sqrt (1 + s) ≤ wide ρ s := le_max_left _ _
  have hb0 : 0 < wide ρ s := lt_of_lt_of_le ha0 hb_ge_a
  have hb_le : wide ρ s ≤ ρ * Real.sqrt (1 + s) := by
    unfold wide
    apply max_le
    · nlinarith
    · nlinarith
  have hdiv : wide ρ s / Real.sqrt (1 + s) ≤ ρ := (div_le_iff₀ ha0).mpr hb_le
  have hpow : (wide ρ s / Real.sqrt (1 + s)) ^ (d + 2) ≤ ρ ^ (d + 2) :=
    pow_le_pow_left₀ (div_nonneg hb0.le ha0.le) hdiv (d + 2)
  have hinv : (wide ρ s)⁻¹ ≤ (Real.sqrt (1 + s))⁻¹ := inv_le_inv_pos ha0 hb_ge_a
  have hsq : (Real.sqrt (1 + s))⁻¹ = (1 + s) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + s)]
    all_goals (congr 1; norm_num)
  rw [← hsq]
  exact mul_le_mul hpow hinv (inv_nonneg.mpr hb0.le) (pow_nonneg (by linarith) _)

private lemma point_lam_mul_one_add_s (hd : 3 ≤ d) {β s : ℝ} (hβ : 1 ≤ β) (hs : s ≤ β) :
    β ^ (-(d : ℝ) / 2) * (1 + s) ≤ 2 := by
  have hβ0 : 0 < β := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1s : 1 + s ≤ 2 * β := by linarith
  calc β ^ (-(d : ℝ) / 2) * (1 + s)
      ≤ β ^ (-(d : ℝ) / 2) * (2 * β) :=
        mul_le_mul_of_nonneg_left h1s (Real.rpow_pos_of_pos hβ0 _).le
    _ = 2 * (β ^ (-(d : ℝ) / 2) * β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 2 * β ^ (-(d : ℝ) / 2 + 1) := by rw [← Real.rpow_add hβ0]
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (rpow_le_one' hβ (by linarith)) (by norm_num)
    _ = 2 := by ring

private lemma point_lam_mul_one_add_s_rpow {β s : ℝ} (hβ : 1 ≤ β) (hs0 : 0 ≤ s) (hs : s ≤ β) :
    β ^ (-(d : ℝ) / 2) * (1 + s) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
  have hβ0 : 0 < β := by linarith
  have h1s0 : 0 ≤ 1 + s := by linarith
  have h1s : 1 + s ≤ 2 * β := by linarith
  have hd0 : 0 ≤ (d : ℝ) / 2 := by positivity
  have hzero : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
  calc β ^ (-(d : ℝ) / 2) * (1 + s) ^ ((d : ℝ) / 2)
      ≤ β ^ (-(d : ℝ) / 2) * (2 * β) ^ ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1s0 h1s hd0) (Real.rpow_pos_of_pos hβ0 _).le
    _ = β ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * β ^ ((d : ℝ) / 2)) := by
        rw [Real.mul_rpow (by norm_num) hβ0.le]
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2)) := by ring
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2 + (d : ℝ) / 2) := by rw [← Real.rpow_add hβ0]
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) := by rw [hzero, Real.rpow_zero, mul_one]

private lemma point_rpow_le_bud {β T s e : ℝ} {k : ℕ} (hβ : 1 ≤ β) (hT : 1 ≤ T)
    (hs0 : 0 ≤ s) (hs : s ≤ β) (hk : k ≤ 2 * d + 6) (he : e ≤ -(d : ℝ) - 1) :
    T ^ k * β ^ e ≤ (2 : ℝ) ^ (((d : ℝ) + 2) / 2) * pointBud d β T s := by
  have hβ0 : 0 < β := by linarith
  have hT0 : 0 ≤ T := by linarith
  have h1s0 : 0 < 1 + s := by linarith
  have h1s : 1 + s ≤ 2 * β := by linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hTpow : T ^ k ≤ T ^ (2 * d + 6) := pow_le_pow_right₀ hT hk
  have hexp : β ^ e ≤ β ^ (-(d : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le hβ he
  have hlow : (2 * β) ^ (-((d : ℝ) + 2) / 2) ≤ (1 + s) ^ (-((d : ℝ) + 2) / 2) :=
    rpow_le_rpow_nonpos' h1s0 h1s (by linarith)
  have h2inv : (2 : ℝ) ^ (((d : ℝ) + 2) / 2) * (2 : ℝ) ^ (-((d : ℝ) + 2) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : ((d : ℝ) + 2) / 2 + -((d : ℝ) + 2) / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  have hβeq : β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2) = β ^ (-(d : ℝ) - 1) := by
    rw [← Real.rpow_add hβ0]
    congr 1; ring
  have hsplit : β ^ (-(d : ℝ) - 1) = (2 : ℝ) ^ (((d : ℝ) + 2) / 2) *
      (β ^ (-(d : ℝ) / 2) * (2 * β) ^ (-((d : ℝ) + 2) / 2)) := by
    rw [Real.mul_rpow (by norm_num) hβ0.le]
    calc β ^ (-(d : ℝ) - 1)
        = 1 * (β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2)) := by rw [hβeq, one_mul]
      _ = ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * (2 : ℝ) ^ (-((d : ℝ) + 2) / 2)) *
            (β ^ (-(d : ℝ) / 2) * β ^ (-((d : ℝ) + 2) / 2)) := by rw [h2inv]
      _ = (2 : ℝ) ^ (((d : ℝ) + 2) / 2) * (β ^ (-(d : ℝ) / 2) *
            ((2 : ℝ) ^ (-((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2))) := by ring
  have hβbound : β ^ (-(d : ℝ) - 1) ≤ (2 : ℝ) ^ (((d : ℝ) + 2) / 2) *
      (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlow (Real.rpow_pos_of_pos hβ0 _).le)
      (Real.rpow_pos_of_pos (by norm_num) _).le
  calc T ^ k * β ^ e
      ≤ T ^ (2 * d + 6) * β ^ (-(d : ℝ) - 1) :=
        mul_le_mul hTpow hexp (Real.rpow_pos_of_pos hβ0 _).le (pow_nonneg hT0 _)
    _ ≤ T ^ (2 * d + 6) * ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) *
          (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
        mul_le_mul_of_nonneg_left hβbound (pow_nonneg hT0 _)
    _ = (2 : ℝ) ^ (((d : ℝ) + 2) / 2) * pointBud d β T s := by unfold pointBud; ring

private lemma point_rest_rpow_le (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)) ≤ β ^ (-(d : ℝ) - 1) := by
  have hβ0 : 0 < β := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR : β ≤ cutR d β := by
    unfold cutR
    calc β = β ^ (1 : ℝ) := (Real.rpow_one β).symm
      _ ≤ β ^ (3 / 2 + deltaExp d / 4) := by
        apply Real.rpow_le_rpow_of_exponent_le hβ
        have := deltaExp_pos d hd; linarith
  have h1 : cutR d β ^ (2 - 3 * (d : ℝ)) ≤ β ^ (2 - 3 * (d : ℝ)) :=
    rpow_le_rpow_nonpos' hβ0 hR (by linarith)
  calc β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ))
      ≤ β ^ (-2 : ℝ) * β ^ (2 - 3 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hβ0 _).le
    _ ≤ β ^ (-(d : ℝ) - 1) := rpow_mul_le hβ (by linarith)

private lemma point_reg2_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K s Kp : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs0 : 0 ≤ s) (hKp0 : 0 < Kp)
    (hsum : ∑ y ∈ shiftedRegion Λ x₀ u.S, pointSlope d u.ρ s y ^ 2 ≤
      Kp * u.ρ ^ (d + 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) :
    reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      ((Fintype.card B : ℝ) * c ^ (d + 6) * Kp) *
        (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by
  have hM := scale_tvb_factor_le hS hK0 hKc
  have h1 := reg2_scaled_le C B Λ x₀ u hK0 hM (pointSlope d u.ρ s)
  have hρpow : u.ρ ^ (d + 2) ≤ c ^ (d + 2) * T ^ (d + 2) := by
    calc u.ρ ^ (d + 2) ≤ (c * T) ^ (d + 2) :=
          pow_le_pow_left₀ (by linarith [hS.ρ.1]) hS.ρ.2 (d + 2)
      _ = c ^ (d + 2) * T ^ (d + 2) := mul_pow c T (d + 2)
  have h1s0 : 0 < 1 + s := by linarith
  have hc_pow : c ^ 4 * c ^ (d + 2) = c ^ (d + 6) := by rw [← pow_add]; congr 1; omega
  have hT_pow : T ^ 2 * T ^ (d + 2) = T ^ (d + 4) := by rw [← pow_add]; congr 1; omega
  calc reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)
      ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) ^ 2 *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, pointSlope d u.ρ s y ^ 2 := h1
    _ ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) ^ 2 *
          (Kp * (c ^ (d + 2) * T ^ (d + 2)) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hsum (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρpow hKp0.le) (Real.rpow_pos_of_pos h1s0 _).le)
    _ = ((Fintype.card B : ℝ) * (c ^ 4 * c ^ (d + 2)) * Kp) *
          ((T ^ 2 * T ^ (d + 2)) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by ring
    _ = ((Fintype.card B : ℝ) * c ^ (d + 6) * Kp) *
          (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by rw [hc_pow, hT_pow]

private lemma point_regN_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K s Kp : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs0 : 0 ≤ s) (hKp0 : 0 < Kp)
    (hsum : ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S,
      pointSlope d u.ρ s y * pointSlope d u.ρ s y' * kern y y' ≤
        Kp * u.ρ ^ (d + 4) * (1 + s) ^ (-(d : ℝ) / 2)) :
    regN C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      ((Fintype.card B : ℝ) ^ 2 * c ^ (d + 8) * Kp) *
        (T ^ (d + 6) * (1 + s) ^ (-(d : ℝ) / 2)) := by
  have hM := scale_tvb_factor_le hS hK0 hKc
  have h1 := regN_scaled_le C B Λ x₀ u hK0 hM (pointSlope d u.ρ s)
    (fun y => (pointSlope_le C.hd hS.ρ.1 hs0 y).1)
  have hρpow : u.ρ ^ (d + 4) ≤ c ^ (d + 4) * T ^ (d + 4) := by
    calc u.ρ ^ (d + 4) ≤ (c * T) ^ (d + 4) :=
          pow_le_pow_left₀ (by linarith [hS.ρ.1]) hS.ρ.2 (d + 4)
      _ = c ^ (d + 4) * T ^ (d + 4) := mul_pow c T (d + 4)
  have h1s0 : 0 < 1 + s := by linarith
  have hc_pow : c ^ 4 * c ^ (d + 4) = c ^ (d + 8) := by rw [← pow_add]; congr 1; omega
  have hT_pow : T ^ 2 * T ^ (d + 4) = T ^ (d + 6) := by rw [← pow_add]; congr 1; omega
  calc regN C B Λ x₀ u (slopeP K u.ρ x₀ s)
      ≤ (Fintype.card B : ℝ) ^ 2 * (c ^ 2 * T) ^ 2 *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, ∑ y' ∈ shiftedRegion Λ x₀ u.S,
            pointSlope d u.ρ s y * pointSlope d u.ρ s y' * kern y y' := h1
    _ ≤ (Fintype.card B : ℝ) ^ 2 * (c ^ 2 * T) ^ 2 *
          (Kp * (c ^ (d + 4) * T ^ (d + 4)) * (1 + s) ^ (-(d : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hsum (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρpow hKp0.le) (Real.rpow_pos_of_pos h1s0 _).le)
    _ = ((Fintype.card B : ℝ) ^ 2 * (c ^ 4 * c ^ (d + 4)) * Kp) *
          ((T ^ 2 * T ^ (d + 4)) * (1 + s) ^ (-(d : ℝ) / 2)) := by ring
    _ = ((Fintype.card B : ℝ) ^ 2 * c ^ (d + 8) * Kp) *
          (T ^ (d + 6) * (1 + s) ^ (-(d : ℝ) / 2)) := by rw [hc_pow, hT_pow]

private lemma point_reg1_bound_wide {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K s Kp : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs0 : 0 ≤ s)
    (hsum : ∑ y ∈ shiftedRegion Λ x₀ u.S, pointSlope d u.ρ s y ≤
      Kp * (wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹) :
    reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      ((Fintype.card B : ℝ) * c ^ 2 * Kp) *
        (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹)) := by
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hM := scale_tvb_factor_le hS hK0 hKc
  have h1 := reg1_scaled_le C B Λ x₀ u hK0 hM (pointSlope d u.ρ s)
    (fun y => (pointSlope_le C.hd hS.ρ.1 hs0 y).1)
  calc reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s)
      ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) *
          ∑ y ∈ shiftedRegion Λ x₀ u.S, pointSlope d u.ρ s y := h1
    _ ≤ (Fintype.card B : ℝ) * (c ^ 2 * T) *
          (Kp * (wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((Fintype.card B : ℝ) * c ^ 2 * Kp) *
          (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹)) := by ring

private lemma point_reg1_bound {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K s Kp : ℝ} (hS : Scale C u lam Kc β T c) (hK0 : 0 ≤ K) (hKc : K ≤ c)
    (hs0 : 0 ≤ s) (hKp0 : 0 < Kp)
    (hsum : ∑ y ∈ shiftedRegion Λ x₀ u.S, pointSlope d u.ρ s y ≤
      Kp * (wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹) :
    reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      ((Fintype.card B : ℝ) * c ^ (d + 4) * Kp) *
        (T ^ (d + 3) * (1 + s) ^ (-(1 / 2 : ℝ))) := by
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have h1s0 : 0 < 1 + s := by linarith
  have hwide := point_reg1_bound_wide (B := B) hS hK0 hKc hs0 hsum
  have hrat := wide_ratio_le d hS.ρ.1 hs0
  have hρpow : u.ρ ^ (d + 2) ≤ c ^ (d + 2) * T ^ (d + 2) := by
    calc u.ρ ^ (d + 2) ≤ (c * T) ^ (d + 2) :=
          pow_le_pow_left₀ (by linarith [hS.ρ.1]) hS.ρ.2 (d + 2)
      _ = c ^ (d + 2) * T ^ (d + 2) := mul_pow c T (d + 2)
  have hc_pow : c ^ 2 * c ^ (d + 2) = c ^ (d + 4) := by rw [← pow_add]; congr 1; omega
  have hT_pow : T * T ^ (d + 2) = T ^ (d + 3) := by rw [← pow_succ']
  calc reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s)
      ≤ ((Fintype.card B : ℝ) * c ^ 2 * Kp) *
          (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹)) := hwide
    _ ≤ ((Fintype.card B : ℝ) * c ^ 2 * Kp) *
          (T * ((c ^ (d + 2) * T ^ (d + 2)) * (1 + s) ^ (-(1 / 2 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hT0
        exact le_trans hrat (mul_le_mul_of_nonneg_right hρpow (Real.rpow_pos_of_pos h1s0 _).le)
    _ = ((Fintype.card B : ℝ) * (c ^ 2 * c ^ (d + 2)) * Kp) *
          ((T * T ^ (d + 2)) * (1 + s) ^ (-(1 / 2 : ℝ))) := by ring
    _ = ((Fintype.card B : ℝ) * c ^ (d + 4) * Kp) *
          (T ^ (d + 3) * (1 + s) ^ (-(1 / 2 : ℝ))) := by rw [hc_pow, hT_pow]

private lemma point_rest_le {C : FiniteRangeCoupling d} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c r₁ rs s : ℝ} (hS : Scale C u lam Kc β T c) (hs0 : 0 ≤ s) (hs : s ≤ β)
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))
    (hrs0 : 0 ≤ rs) (hrs : rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ)))))) :
    u.KC * (r₁ * (rs * (u.Ck * u.ϱ ^ 2) + u.ϱ ^ (2 - (d : ℝ)) * r₁)) ≤
      ((c ^ 4 + c ^ 3) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT1 : 1 ≤ T := scale_T_ge_one C.hd hS
  have hT0 : 0 ≤ T := by linarith
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hR0 : 0 < cutR d β := scale_cutR_pos hS
  rw [hS.ϱ]
  have hCkR : u.Ck * cutR d β ^ 2 ≤ c * cutR d β ^ (2 : ℝ) := by
    rw [sq_eq_rpow_two]
    exact mul_le_mul_of_nonneg_right hS.Ck.2 (Real.rpow_pos_of_pos hR0 _).le
  have hexp1 : -(2 * (d : ℝ)) + 2 = 2 - 2 * (d : ℝ) := by ring
  have hexp2 : -(d : ℝ) + (2 - 2 * (d : ℝ)) = 2 - 3 * (d : ℝ) := by ring
  have hexp3 : (2 - (d : ℝ)) + -(d : ℝ) = 2 - 2 * (d : ℝ) := by ring
  have hrs_part : rs * (u.Ck * cutR d β ^ 2) ≤
      c ^ 2 * T * β⁻¹ * cutR d β ^ (2 - 2 * (d : ℝ)) := by
    calc rs * (u.Ck * cutR d β ^ 2)
        ≤ (c * (T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ)))))) * (c * cutR d β ^ (2 : ℝ)) :=
          mul_le_mul hrs hCkR (mul_nonneg hS.Ck.1 (sq_nonneg _)) (by positivity)
      _ = c ^ 2 * T * β⁻¹ * (cutR d β ^ (-(2 * (d : ℝ))) * cutR d β ^ (2 : ℝ)) := by ring
      _ = c ^ 2 * T * β⁻¹ * cutR d β ^ (2 - 2 * (d : ℝ)) := by
          rw [← Real.rpow_add hR0, hexp1]
  have ht1 : r₁ * (rs * (u.Ck * cutR d β ^ 2)) ≤
      c ^ 3 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) := by
    calc r₁ * (rs * (u.Ck * cutR d β ^ 2))
        ≤ (c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ))))) *
            (c ^ 2 * T * β⁻¹ * cutR d β ^ (2 - 2 * (d : ℝ))) :=
          mul_le_mul hr₁ hrs_part
            (mul_nonneg hrs0 (mul_nonneg hS.Ck.1 (sq_nonneg _))) (by positivity)
      _ = c ^ 3 * (T ^ 2 * (β⁻¹ ^ 2 *
            (cutR d β ^ (-(d : ℝ)) * cutR d β ^ (2 - 2 * (d : ℝ))))) := by ring
      _ = c ^ 3 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) := by
          rw [inv_sq_eq_rpow_neg_two hβ0, ← Real.rpow_add hR0, hexp2]
  have ht2 : r₁ * (cutR d β ^ (2 - (d : ℝ)) * r₁) ≤
      c ^ 2 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) := by
    calc r₁ * (cutR d β ^ (2 - (d : ℝ)) * r₁)
        ≤ (c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ))))) *
            (cutR d β ^ (2 - (d : ℝ)) * (c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))) :=
          mul_le_mul hr₁
            (mul_le_mul_of_nonneg_left hr₁ (Real.rpow_pos_of_pos hR0 _).le)
            (mul_nonneg (Real.rpow_pos_of_pos hR0 _).le hr₁0) (by positivity)
      _ = c ^ 2 * (T ^ 2 * (β⁻¹ ^ 2 * (cutR d β ^ (-(d : ℝ)) *
            (cutR d β ^ (2 - (d : ℝ)) * cutR d β ^ (-(d : ℝ)))))) := by ring
      _ = c ^ 2 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) := by
          rw [inv_sq_eq_rpow_neg_two hβ0, ← Real.rpow_add hR0, hexp3, ← Real.rpow_add hR0, hexp2]
  have hsum_nn : 0 ≤ r₁ * (rs * (u.Ck * cutR d β ^ 2) + cutR d β ^ (2 - (d : ℝ)) * r₁) :=
    mul_nonneg hr₁0 (add_nonneg (mul_nonneg hrs0 (mul_nonneg hS.Ck.1 (sq_nonneg _)))
      (mul_nonneg (Real.rpow_pos_of_pos hR0 _).le hr₁0))
  have hbr := point_rest_rpow_le C.hd hS.β_ge
  have hbud := point_rpow_le_bud (d := d) hS.β_ge hT1 hs0 hs (by omega : 2 ≤ 2 * d + 6) le_rfl
  calc u.KC * (r₁ * (rs * (u.Ck * cutR d β ^ 2) + cutR d β ^ (2 - (d : ℝ)) * r₁))
      ≤ c * (r₁ * (rs * (u.Ck * cutR d β ^ 2) + cutR d β ^ (2 - (d : ℝ)) * r₁)) :=
        mul_le_mul_of_nonneg_right hS.KC.2 hsum_nn
    _ = c * (r₁ * (rs * (u.Ck * cutR d β ^ 2)) + r₁ * (cutR d β ^ (2 - (d : ℝ)) * r₁)) := by ring
    _ ≤ c * (c ^ 3 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) +
          c ^ 2 * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hc0
    _ = (c ^ 4 + c ^ 3) * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) := by ring
    _ ≤ (c ^ 4 + c ^ 3) * (T ^ 2 * β ^ (-(d : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr (sq_nonneg T)) (by positivity)
    _ ≤ (c ^ 4 + c ^ 3) * ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * pointBud d β T s) :=
        mul_le_mul_of_nonneg_left hbud (by positivity)
    _ = ((c ^ 4 + c ^ 3) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by ring

private lemma point_claim5_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K s P₁ P₂ : ℝ} (hS : Scale C u lam Kc β T c)
    (hK0 : 0 ≤ K) (hs0 : 0 ≤ s) (hs : s ≤ β) (hP₁0 : 0 ≤ P₁) (hP₂0 : 0 ≤ P₂)
    (hreg1 : reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤ P₁ * (T ^ (d + 3) * (1 + s) ^ (-(1 / 2 : ℝ))))
    (hreg2 : reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      P₂ * (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :
    lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
      lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2 ≤
      (c * P₂ + c ^ 2 * P₁ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * pointBud d β T s := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT1 : 1 ≤ T := scale_T_ge_one C.hd hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have h1s0 : 0 < 1 + s := by linarith
  have hg : ∀ v, 0 ≤ slopeP K u.ρ x₀ s v :=
    fun v => mul_nonneg hK0 (pointSlope_le C.hd hS.ρ.1 hs0 _).1
  have ht1 : lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤ (c * P₂) * pointBud d β T s := by
    have hTpow : T ^ (d + 4) ≤ T ^ (2 * d + 6) := pow_le_pow_right₀ hT1 (by omega)
    calc lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)
        ≤ (c * β ^ (-(d : ℝ) / 2)) * (P₂ * (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
          mul_le_mul hS.lam.2 hreg2 (reg2_nonneg _ _ _ _ _ _) (by positivity)
      _ = (c * P₂) * (T ^ (d + 4) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) := by
          ring
      _ ≤ (c * P₂) * (T ^ (2 * d + 6) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hTpow
              (mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le (Real.rpow_pos_of_pos h1s0 _).le))
            (by positivity)
      _ = (c * P₂) * pointBud d β T s := by unfold pointBud; ring
  have ht2 : lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2 ≤
      (c ^ 2 * P₁ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * pointBud d β T s := by
    have hTpow : (T ^ (d + 3)) ^ 2 = T ^ (2 * d + 6) := by rw [← pow_mul]; congr 1; omega
    have h1s_sq : ((1 + s) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + s) ^ (-1 : ℝ) := by
      rw [rpow_sq h1s0.le]; congr 1; norm_num
    have h1s_split : (1 + s) ^ (-1 : ℝ) =
        (1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add h1s0]; congr 1; ring
    have hreg1_sq : reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2 ≤
        P₁ ^ 2 * (T ^ (2 * d + 6) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ ((d : ℝ) / 2))) := by
      calc reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2
          ≤ (P₁ * (T ^ (d + 3) * (1 + s) ^ (-(1 / 2 : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (reg1_nonneg _ _ _ _ _ _ hg) hreg1 2
        _ = P₁ ^ 2 * ((T ^ (d + 3)) ^ 2 * ((1 + s) ^ (-(1 / 2 : ℝ))) ^ 2) := by ring
        _ = P₁ ^ 2 * (T ^ (2 * d + 6) *
              ((1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ ((d : ℝ) / 2))) := by
            rw [hTpow, h1s_sq, h1s_split]
    have hlam_sq : lam ^ 2 ≤ c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by
      calc lam ^ 2 ≤ (c * β ^ (-(d : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hS.lam.1 hS.lam.2 2
        _ = c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
    have hbd := point_lam_mul_one_add_s_rpow (d := d) hS.β_ge hs0 hs
    calc lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2
        ≤ (c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2))) *
            (P₁ ^ 2 * (T ^ (2 * d + 6) *
              ((1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ ((d : ℝ) / 2)))) :=
          mul_le_mul hlam_sq hreg1_sq (sq_nonneg _) (by positivity)
      _ = (c ^ 2 * P₁ ^ 2) * pointBud d β T s *
            (β ^ (-(d : ℝ) / 2) * (1 + s) ^ ((d : ℝ) / 2)) := by unfold pointBud; ring
      _ ≤ (c ^ 2 * P₁ ^ 2) * pointBud d β T s * (2 : ℝ) ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hbd
            (mul_nonneg (by positivity) (pointBud_nonneg hβ0 (by linarith) hs0))
      _ = (c ^ 2 * P₁ ^ 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * pointBud d β T s := by ring
  linarith

private lemma point_meanPrice_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K r₁ rs s P₂ PN : ℝ} (hS : Scale C u lam Kc β T c)
    (hK0 : 0 ≤ K) (hs0 : 0 ≤ s) (hs : s ≤ β)
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))
    (hrs0 : 0 ≤ rs) (hrs : rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ))))))
    (hP₂0 : 0 ≤ P₂) (hPN0 : 0 ≤ PN)
    (hreg2 : reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      P₂ * (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2)))
    (hregN : regN C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      PN * (T ^ (d + 6) * (1 + s) ^ (-(d : ℝ) / 2))) :
    meanPrice C B Λ x₀ u lam Kc (slopeP K u.ρ x₀ s) r₁ rs ≤
      3 * (c ^ 2 * P₂ + c * ((1 + c ^ 2 * 2 ^ d) * (c * P₂) +
        2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) +
        (c ^ 4 + c ^ 3) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT1 : 1 ≤ T := scale_T_ge_one C.hd hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have h1s0 : 0 < 1 + s := by linarith
  have hg : ∀ v, 0 ≤ slopeP K u.ρ x₀ s v :=
    fun v => mul_nonneg hK0 (pointSlope_le C.hd hS.ρ.1 hs0 _).1
  have hlam_reg2_raw : lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      (c * P₂) * (T ^ (d + 4) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) := by
    calc lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)
        ≤ (c * β ^ (-(d : ℝ) / 2)) * (P₂ * (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
          mul_le_mul hS.lam.2 hreg2 (reg2_nonneg _ _ _ _ _ _) (by positivity)
      _ = (c * P₂) * (T ^ (d + 4) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) := by
          ring
  have hP1 : u.KP C * (lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)) ≤
      (c ^ 2 * P₂) * pointBud d β T s := by
    have hTpow : T * T ^ (d + 4) ≤ T ^ (2 * d + 6) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hT1 (by omega)
    calc u.KP C * (lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s))
        ≤ (c * T) * ((c * P₂) * (T ^ (d + 4) *
            (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)))) :=
          mul_le_mul hS.KP.2 hlam_reg2_raw
            (mul_nonneg hS.lam.1 (reg2_nonneg _ _ _ _ _ _)) (by positivity)
      _ = (c ^ 2 * P₂) * ((T * T ^ (d + 4)) *
            (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) := by ring
      _ ≤ (c ^ 2 * P₂) * (T ^ (2 * d + 6) *
            (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hTpow
              (mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le (Real.rpow_pos_of_pos h1s0 _).le))
            (by positivity)
      _ = (c ^ 2 * P₂) * pointBud d β T s := by unfold pointBud; ring
  have hP2 : (lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      ((1 + c ^ 2 * 2 ^ d) * (c * P₂)) * pointBud d β T s := by
    have hfac : lam + (Kc : ℝ) * lam ^ 2 ≤ (1 + c ^ 2 * 2 ^ d) * lam := by
      have hKc := scale_Kc_mul_lam_le C.hd hS
      calc lam + (Kc : ℝ) * lam ^ 2
          = (1 + (Kc : ℝ) * lam) * lam := by ring
        _ ≤ (1 + c ^ 2 * 2 ^ d) * lam := mul_le_mul_of_nonneg_right (by linarith) hS.lam.1
    have hTpow : T ^ (d + 4) ≤ T ^ (2 * d + 6) := pow_le_pow_right₀ hT1 (by omega)
    calc (lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)
        ≤ (1 + c ^ 2 * 2 ^ d) * (lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)) := by
          have := mul_le_mul_of_nonneg_right hfac (reg2_nonneg C B Λ x₀ u (slopeP K u.ρ x₀ s))
          linarith
      _ ≤ (1 + c ^ 2 * 2 ^ d) * ((c * P₂) * (T ^ (d + 4) *
            (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)))) :=
          mul_le_mul_of_nonneg_left hlam_reg2_raw (by positivity)
      _ ≤ (1 + c ^ 2 * 2 ^ d) * ((c * P₂) * (T ^ (2 * d + 6) *
            (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hTpow
              (mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le (Real.rpow_pos_of_pos h1s0 _).le))
            (by positivity)) (by positivity)
      _ = ((1 + c ^ 2 * 2 ^ d) * (c * P₂)) * pointBud d β T s := by unfold pointBud; ring
  have hP3 : (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      (2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) * pointBud d β T s := by
    have hη2 : u.η ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hS.η.1 (scale_eta_le C.hd hS) 2
    have hKc := scale_Kc_mul_lam_le C.hd hS
    have hcoeff : u.η ^ 2 + 2 * (Kc : ℝ) * lam ≤ c ^ 2 * (1 + 2 * 2 ^ d) := by linarith
    have hlam_sq : lam ^ 2 ≤ c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by
      calc lam ^ 2 ≤ (c * β ^ (-(d : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hS.lam.1 hS.lam.2 2
        _ = c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
    have hpre : u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3 ≤
        (c ^ 4 * (1 + 2 * 2 ^ d)) * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by
      calc u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3
          = (u.η ^ 2 + 2 * (Kc : ℝ) * lam) * lam ^ 2 := by ring
        _ ≤ (c ^ 2 * (1 + 2 * 2 ^ d)) * (c ^ 2 * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2))) :=
            mul_le_mul hcoeff hlam_sq (sq_nonneg lam) (by positivity)
        _ = (c ^ 4 * (1 + 2 * 2 ^ d)) * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := by ring
    have h1s_split : (1 + s) ^ (-(d : ℝ) / 2) = (1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) := by
      calc (1 + s) ^ (-(d : ℝ) / 2)
          = (1 + s) ^ (-((d : ℝ) + 2) / 2 + 1) := by congr 1; ring
        _ = (1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) ^ (1 : ℝ) := Real.rpow_add h1s0 _ _
        _ = (1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s) := by rw [Real.rpow_one]
    have hTpow : T ^ (d + 6) ≤ T ^ (2 * d + 6) := pow_le_pow_right₀ hT1 (by omega)
    have hlam1s := point_lam_mul_one_add_s C.hd hS.β_ge hs
    calc (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeP K u.ρ x₀ s)
        ≤ ((c ^ 4 * (1 + 2 * 2 ^ d)) * (β ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2))) *
            (PN * (T ^ (d + 6) * ((1 + s) ^ (-((d : ℝ) + 2) / 2) * (1 + s)))) := by
          rw [← h1s_split]
          exact mul_le_mul hpre hregN (regN_nonneg _ _ _ _ _ _ hg) (by positivity)
      _ = (c ^ 4 * (1 + 2 * 2 ^ d) * PN) *
            (T ^ (d + 6) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) *
            (β ^ (-(d : ℝ) / 2) * (1 + s)) := by ring
      _ ≤ (c ^ 4 * (1 + 2 * 2 ^ d) * PN) *
            (T ^ (2 * d + 6) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) * 2 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hTpow
                (mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le (Real.rpow_pos_of_pos h1s0 _).le))
              (by positivity)
          · exact hlam1s
          · exact mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le h1s0.le
          · exact mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg (by linarith) _)
                (mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le (Real.rpow_pos_of_pos h1s0 _).le))
      _ = (2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) * pointBud d β T s := by unfold pointBud; ring
  have hmid_nn : 0 ≤ (lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
      (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeP K u.ρ x₀ s) :=
    add_nonneg
      (mul_nonneg (add_nonneg hS.lam.1 (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (reg2_nonneg _ _ _ _ _ _))
      (mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hS.lam.1 3)))
        (regN_nonneg _ _ _ _ _ _ hg))
  have hmid : u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) *
      ((lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
        (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeP K u.ρ x₀ s)) ≤
      c * ((1 + c ^ 2 * 2 ^ d) * (c * P₂) + 2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) *
        pointBud d β T s := by
    calc u.KC * (1 + 4 * d) ^ ((d : ℝ) - 2) *
          ((lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
            (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeP K u.ρ x₀ s))
        ≤ c * ((lam + (Kc : ℝ) * lam ^ 2) * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
            (u.η ^ 2 * lam ^ 2 + 2 * (Kc : ℝ) * lam ^ 3) * regN C B Λ x₀ u (slopeP K u.ρ x₀ s)) :=
          mul_le_mul_of_nonneg_right hS.KC' hmid_nn
      _ ≤ c * (((1 + c ^ 2 * 2 ^ d) * (c * P₂)) * pointBud d β T s +
            (2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) * pointBud d β T s) :=
          mul_le_mul_of_nonneg_left (add_le_add hP2 hP3) hc0
      _ = c * ((1 + c ^ 2 * 2 ^ d) * (c * P₂) + 2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) *
            pointBud d β T s := by ring
  have hrest := point_rest_le hS hs0 hs hr₁0 hr₁ hrs0 hrs
  unfold meanPrice
  linarith

private lemma point_meanSq_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K r₁ rs s P₂ P₅ : ℝ} (hS : Scale C u lam Kc β T c)
    (hs0 : 0 ≤ s) (hs : s ≤ β)
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))
    (hrs0 : 0 ≤ rs) (hrs : rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ))))))
    (hP₂0 : 0 ≤ P₂)
    (hreg2 : reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      P₂ * (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2)))
    (hc5 : lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
      lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2 ≤ P₅ * pointBud d β T s) :
    meanSq C B Λ x₀ u lam (slopeP K u.ρ x₀ s) r₁ rs ≤
      (8 * (d : ℝ) * c * P₂ + 4 * P₅ + 2 * c ^ 2 * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) *
        pointBud d β T s := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT1 : 1 ≤ T := scale_T_ge_one C.hd hS
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have h1s0 : 0 < 1 + s := by linarith
  have hR0 : 0 < cutR d β := scale_cutR_pos hS
  have hR1 : 1 ≤ cutR d β := scale_cutR_ge_one C.hd hS
  have hQ1 : 8 * (d : ℝ) * (lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)) ≤
      (8 * (d : ℝ) * c * P₂) * pointBud d β T s := by
    have hTpow : T ^ (d + 4) ≤ T ^ (2 * d + 6) := pow_le_pow_right₀ hT1 (by omega)
    have hlam2 : lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤ (c * P₂) * pointBud d β T s := by
      calc lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s)
          ≤ (c * β ^ (-(d : ℝ) / 2)) * (P₂ * (T ^ (d + 4) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
            mul_le_mul hS.lam.2 hreg2 (reg2_nonneg _ _ _ _ _ _) (by positivity)
        _ = (c * P₂) * (T ^ (d + 4) * (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) := by
            ring
        _ ≤ (c * P₂) * (T ^ (2 * d + 6) *
              (β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hTpow
                (mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le (Real.rpow_pos_of_pos h1s0 _).le))
              (by positivity)
        _ = (c * P₂) * pointBud d β T s := by unfold pointBud; ring
    have := mul_le_mul_of_nonneg_left hlam2 (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ))
    linarith
  have hQ2 : 4 * (u.lk d ^ 2 * (lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
      lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2)) ≤ (4 * P₅) * pointBud d β T s := by
    have hlk1 : u.lk d ^ 2 ≤ 1 := by
      calc u.lk d ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (scale_lk_nonneg u d) (scale_lk_le_one hS) 2
        _ = 1 := one_pow 2
    have hnn : 0 ≤ lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
        lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2 :=
      add_nonneg (mul_nonneg hS.lam.1 (reg2_nonneg _ _ _ _ _ _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 := mul_le_mul hlk1 hc5 hnn (by norm_num)
    linarith
  have hQ3 : 2 * (rs * r₁) ≤ (2 * c ^ 2 * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by
    have hexp : -(2 * (d : ℝ)) + -(d : ℝ) = -(3 * (d : ℝ)) := by ring
    have hRle : cutR d β ^ (-(3 * (d : ℝ))) ≤ cutR d β ^ (2 - 3 * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have hbr := point_rest_rpow_le C.hd hS.β_ge
    have hbud := point_rpow_le_bud (d := d) hS.β_ge hT1 hs0 hs (by omega : 2 ≤ 2 * d + 6) le_rfl
    calc 2 * (rs * r₁)
        ≤ 2 * ((c * (T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ)))))) *
            (c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrs hr₁ hr₁0 (by positivity)) (by norm_num)
      _ = (2 * c ^ 2) * (T ^ 2 * (β⁻¹ ^ 2 *
            (cutR d β ^ (-(2 * (d : ℝ))) * cutR d β ^ (-(d : ℝ))))) := by ring
      _ = (2 * c ^ 2) * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (-(3 * (d : ℝ))))) := by
          rw [inv_sq_eq_rpow_neg_two hβ0, ← Real.rpow_add hR0, hexp]
      _ ≤ (2 * c ^ 2) * (T ^ 2 * (β ^ (-2 : ℝ) * cutR d β ^ (2 - 3 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRle (Real.rpow_pos_of_pos hβ0 _).le) (sq_nonneg T))
            (by positivity)
      _ ≤ (2 * c ^ 2) * (T ^ 2 * β ^ (-(d : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr (sq_nonneg T)) (by positivity)
      _ ≤ (2 * c ^ 2) * ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * pointBud d β T s) :=
          mul_le_mul_of_nonneg_left hbud (by positivity)
      _ = (2 * c ^ 2 * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by ring
  unfold meanSq
  linarith

private lemma point_meanErr_le {C : FiniteRangeCoupling d} {B : Type} [Fintype B]
    {Λ : Finset (Fin d → ℤ)} {x₀ : Fin d → ℤ} {u : Nums} {lam : ℝ} {Kc : ℕ}
    {β T c K r₁ s P₁ : ℝ} (hS : Scale C u lam Kc β T c)
    (hK0 : 0 ≤ K) (hs0 : 0 ≤ s) (hs : s ≤ β)
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ))))) (hP₁0 : 0 ≤ P₁)
    (hreg1 : reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤
      P₁ * (T ^ (d + 3) * (1 + s) ^ (-(1 / 2 : ℝ)))) :
    meanErr C B Λ x₀ u lam (slopeP K u.ρ x₀ s) r₁ ≤
      (2 * c * P₁ * (2 : ℝ) ^ (((d : ℝ) + 2) / 2) + c * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) *
        pointBud d β T s := by
  have hβ0 : 0 < β := scale_β_pos hS
  have hT1 : 1 ≤ T := scale_T_ge_one C.hd hS
  have hT0 : 0 ≤ T := by linarith
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.hd
  have hg : ∀ v, 0 ≤ slopeP K u.ρ x₀ s v :=
    fun v => mul_nonneg hK0 (pointSlope_le C.hd hS.ρ.1 hs0 _).1
  have hE1 : u.lk d * (2 * (lam * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s))) ≤
      (2 * c * P₁ * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by
    have hreg1' : reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤ P₁ * T ^ (d + 3) := by
      calc reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s)
          ≤ P₁ * (T ^ (d + 3) * (1 + s) ^ (-(1 / 2 : ℝ))) := hreg1
        _ ≤ P₁ * (T ^ (d + 3) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (rpow_le_one' (by linarith) (by norm_num))
                (pow_nonneg hT0 _)) hP₁0
        _ = P₁ * T ^ (d + 3) := by ring
    have hbud := point_rpow_le_bud (d := d) hS.β_ge hT1 hs0 hs (by omega : d + 3 ≤ 2 * d + 6)
      (by linarith : -(10 * (d : ℝ)) + -(d : ℝ) / 2 ≤ -(d : ℝ) - 1)
    calc u.lk d * (2 * (lam * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s)))
        ≤ β ^ (-(10 * (d : ℝ))) * (2 * ((c * β ^ (-(d : ℝ) / 2)) * (P₁ * T ^ (d + 3)))) :=
          mul_le_mul hS.lk
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hS.lam.2 hreg1' (reg1_nonneg _ _ _ _ _ _ hg) (by positivity))
              (by norm_num))
            (mul_nonneg (by norm_num) (mul_nonneg hS.lam.1 (reg1_nonneg _ _ _ _ _ _ hg)))
            (by positivity)
      _ = (2 * c * P₁) * (T ^ (d + 3) * (β ^ (-(10 * (d : ℝ))) * β ^ (-(d : ℝ) / 2))) := by ring
      _ = (2 * c * P₁) * (T ^ (d + 3) * β ^ (-(10 * (d : ℝ)) + -(d : ℝ) / 2)) := by
          rw [← Real.rpow_add hβ0]
      _ ≤ (2 * c * P₁) * ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * pointBud d β T s) :=
          mul_le_mul_of_nonneg_left hbud (by positivity)
      _ = (2 * c * P₁ * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by ring
  have hE2 : u.lk d * r₁ ≤ (c * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by
    have hr₁' : r₁ ≤ c * (T * β⁻¹) := by
      have hRle : cutR d β ^ (-(d : ℝ)) ≤ 1 :=
        rpow_le_one' (scale_cutR_ge_one C.hd hS) (by linarith)
      calc r₁ ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))) := hr₁
        _ ≤ c * (T * (β⁻¹ * 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hRle (inv_nonneg.mpr hβ0.le)) hT0) hc0
        _ = c * (T * β⁻¹) := by ring
    have hbud := point_rpow_le_bud (d := d) hS.β_ge hT1 hs0 hs (by omega : 1 ≤ 2 * d + 6)
      (by linarith : -(10 * (d : ℝ)) + (-1 : ℝ) ≤ -(d : ℝ) - 1)
    calc u.lk d * r₁
        ≤ β ^ (-(10 * (d : ℝ))) * (c * (T * β⁻¹)) := mul_le_mul hS.lk hr₁' hr₁0 (by positivity)
      _ = c * (T ^ 1 * (β ^ (-(10 * (d : ℝ))) * β ^ (-1 : ℝ))) := by
          rw [pow_one, ← Real.rpow_neg_one β]; ring
      _ = c * (T ^ 1 * β ^ (-(10 * (d : ℝ)) + (-1 : ℝ))) := by rw [← Real.rpow_add hβ0]
      _ ≤ c * ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * pointBud d β T s) :=
          mul_le_mul_of_nonneg_left hbud hc0
      _ = (c * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) * pointBud d β T s := by ring
  unfold meanErr
  linarith

/-- **One block of the part that starts at one slot**, at the time `s`. -/
theorem budget_point (C : FiniteRangeCoupling d) (B : Type) [Fintype B] (c : ℝ) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (u : Nums) (lam : ℝ) (Kc : ℕ)
      (β T K r₁ rs s : ℝ), Scale C u lam Kc β T c → 0 ≤ K → K ≤ c → 0 ≤ s → s ≤ β → 0 ≤ r₁ →
      r₁ ≤ c * (T * (β⁻¹ * cutR d β ^ (-(d : ℝ)))) → 0 ≤ rs →
      rs ≤ c * (T * (β⁻¹ * cutR d β ^ (-(2 * (d : ℝ))))) →
        meanPrice C B Λ x₀ u lam Kc (slopeP K u.ρ x₀ s) r₁ rs ≤
          c' * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) ∧
        meanSq C B Λ x₀ u lam (slopeP K u.ρ x₀ s) r₁ rs ≤
          c' * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) ∧
        meanErr C B Λ x₀ u lam (slopeP K u.ρ x₀ s) r₁ ≤
          c' * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) ∧
        lam * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤ c' * (β ^ (-(d : ℝ) / 2) *
          (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹))) ∧
        lam * reg2 C B Λ x₀ u (slopeP K u.ρ x₀ s) +
          lam ^ 2 * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ^ 2 ≤
          c' * (T ^ (2 * d + 6) * β ^ (-(d : ℝ) / 2) * (1 + s) ^ (-((d : ℝ) + 2) / 2)) := by
  obtain ⟨Kp, hKp1, hKp⟩ := point_sums C.hd
  have hKp0 : 0 < Kp := by linarith
  let P₁a : ℝ := (Fintype.card B : ℝ) * c ^ 2 * Kp
  let P₁b : ℝ := (Fintype.card B : ℝ) * c ^ (d + 4) * Kp
  let P₂ : ℝ := (Fintype.card B : ℝ) * c ^ (d + 6) * Kp
  let PN : ℝ := (Fintype.card B : ℝ) ^ 2 * c ^ (d + 8) * Kp
  let C₅ : ℝ := c * P₂ + c ^ 2 * P₁b ^ 2 * (2 : ℝ) ^ ((d : ℝ) / 2)
  let C₁ : ℝ := 3 * (c ^ 2 * P₂ + c * ((1 + c ^ 2 * 2 ^ d) * (c * P₂) +
    2 * c ^ 4 * (1 + 2 * 2 ^ d) * PN) + (c ^ 4 + c ^ 3) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2))
  let C₂ : ℝ := 8 * (d : ℝ) * c * P₂ + 4 * C₅ + 2 * c ^ 2 * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)
  let C₃ : ℝ := 2 * c * P₁b * (2 : ℝ) ^ (((d : ℝ) + 2) / 2) + c * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)
  let C₄ : ℝ := c * P₁a
  refine ⟨max 1 (max C₁ (max C₂ (max C₃ (max C₄ C₅)))), le_max_left _ _, ?_⟩
  intro Λ x₀ u lam Kc β T K r₁ rs s hS hK0 hKc hs0 hs hr₁0 hr₁ hrs0 hrs
  have hβ0 : 0 < β := scale_β_pos hS
  have hT0 : 0 ≤ T := (scale_T_pos C.hd hS).le
  have hc0 : 0 ≤ c := by linarith [hS.c_ge]
  have hP₁b0 : 0 ≤ P₁b := by positivity
  have hP₂0 : 0 ≤ P₂ := by positivity
  have hPN0 : 0 ≤ PN := by positivity
  have hps := hKp u.ρ s (shiftedRegion Λ x₀ u.S) hS.ρ.1 hs0
  have hreg1w := point_reg1_bound_wide (B := B) hS hK0 hKc hs0 hps.1
  have hreg1 := point_reg1_bound (B := B) hS hK0 hKc hs0 hKp0 hps.1
  have hreg2 := point_reg2_bound (B := B) hS hK0 hKc hs0 hKp0 hps.2.2.1
  have hregN := point_regN_bound (B := B) hS hK0 hKc hs0 hKp0 hps.2.2.2
  have hc5 := point_claim5_le hS hK0 hs0 hs hP₁b0 hP₂0 hreg1 hreg2
  have hbud0 : 0 ≤ pointBud d β T s := pointBud_nonneg hβ0 hT0 hs0
  have hC₁ : C₁ ≤ max 1 (max C₁ (max C₂ (max C₃ (max C₄ C₅)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₂ : C₂ ≤ max 1 (max C₁ (max C₂ (max C₃ (max C₄ C₅)))) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC₃ : C₃ ≤ max 1 (max C₁ (max C₂ (max C₃ (max C₄ C₅)))) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hC₄ : C₄ ≤ max 1 (max C₁ (max C₂ (max C₃ (max C₄ C₅)))) :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hC₅ : C₅ ≤ max 1 (max C₁ (max C₂ (max C₃ (max C₄ C₅)))) :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (point_meanPrice_le hS hK0 hs0 hs hr₁0 hr₁ hrs0 hrs hP₂0 hPN0 hreg2 hregN)
      (mul_le_mul_of_nonneg_right hC₁ hbud0)
  · exact le_trans (point_meanSq_le hS hs0 hs hr₁0 hr₁ hrs0 hrs hP₂0 hreg2 hc5)
      (mul_le_mul_of_nonneg_right hC₂ hbud0)
  · exact le_trans (point_meanErr_le hS hK0 hs0 hs hr₁0 hr₁ hP₁b0 hreg1)
      (mul_le_mul_of_nonneg_right hC₃ hbud0)
  · have hg : ∀ v, 0 ≤ slopeP K u.ρ x₀ s v :=
      fun v => mul_nonneg hK0 (pointSlope_le C.hd hS.ρ.1 hs0 _).1
    have hwide_nn : 0 ≤ β ^ (-(d : ℝ) / 2) *
        (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹)) := by
      have hb0 : 0 ≤ wide u.ρ s := le_trans (by linarith [hS.ρ.1]) (le_max_right _ _)
      have ha0 : 0 ≤ Real.sqrt (1 + s) := Real.sqrt_nonneg _
      exact mul_nonneg (Real.rpow_pos_of_pos hβ0 _).le
        (mul_nonneg hT0 (mul_nonneg (pow_nonneg (div_nonneg hb0 ha0) _) (inv_nonneg.mpr hb0)))
    have hc4 : lam * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s) ≤ C₄ * (β ^ (-(d : ℝ) / 2) *
        (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹))) := by
      calc lam * reg1 C B Λ x₀ u (slopeP K u.ρ x₀ s)
          ≤ (c * β ^ (-(d : ℝ) / 2)) * (P₁a *
              (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹))) :=
            mul_le_mul hS.lam.2 hreg1w (reg1_nonneg _ _ _ _ _ _ hg) (by positivity)
        _ = C₄ * (β ^ (-(d : ℝ) / 2) *
              (T * ((wide u.ρ s / Real.sqrt (1 + s)) ^ (d + 2) * (wide u.ρ s)⁻¹))) := by
            dsimp only [C₄]; ring
    exact le_trans hc4 (mul_le_mul_of_nonneg_right hC₄ hwide_nn)
  · exact le_trans hc5 (mul_le_mul_of_nonneg_right hC₅ hbud0)

end HeisenbergDyson
