-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects

@[expose] public section

/-!
# The exchange energy per site of the fully polarized configuration

The sum of the couplings `J (y - x)` over all pairs of a cube, divided by the number of sites, tends
to the total coupling weight of one site.
-/

noncomputable section
open scoped BigOperators Topology
open Filter HeisenbergFerromagnet

namespace HeisenbergDyson.Ground

variable {d : ℕ} (C : FiniteRangeCoupling d)

lemma mem_cube {N : ℕ} {x : Fin d → ℤ} : x ∈ cube d N ↔ ∀ i, -(N : ℤ) ≤ x i ∧ x i ≤ N := by
  simp [cube, Fintype.mem_piFinset]

lemma card_cube (d N : ℕ) : (cube d N).card = (2 * N + 1) ^ d := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

lemma card_cube_pos (d N : ℕ) : 0 < (cube d N).card := by
  rw [card_cube]
  positivity

lemma J_eq_zero {v : Fin d → ℤ} (h : v ∉ C.support) : C.J v = 0 :=
  le_antisymm (not_lt.mp fun h' => h ((C.hJ_support v).mpr h')) (C.hJ_nonneg v)

lemma abs_le_range {v : Fin d → ℤ} (h : v ∈ C.support) (i : Fin d) : |v i| ≤ C.range := by
  have h1 : (v i).natAbs ≤ Finset.univ.sup fun j => (v j).natAbs :=
    Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j => (v j).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun v : Fin d → ℤ => Finset.univ.sup fun j => (v j).natAbs) h
  have h3 := h1.trans h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

/-- The coupling of the site `x` to the set `Λ`. -/
lemma row_eq (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    ∑ y ∈ Λ, C.J (y - x) = ∑ v ∈ C.support, if x + v ∈ Λ then C.J v else 0 := by
  classical
  have hinj : Set.InjOn (fun v : Fin d → ℤ => x + v) (C.support.filter fun v => x + v ∈ Λ) :=
    fun _ _ _ _ h => add_left_cancel h
  rw [← Finset.sum_filter]
  have h1 : ∑ v ∈ C.support.filter (fun v => x + v ∈ Λ), C.J v =
      ∑ y ∈ (C.support.filter fun v => x + v ∈ Λ).image (fun v => x + v), C.J (y - x) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro v _
    rw [add_sub_cancel_left]
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hv).2
  · intro y hy hy'
    apply J_eq_zero
    intro h
    exact hy' (Finset.mem_image.mpr ⟨y - x, Finset.mem_filter.mpr ⟨h, by simpa using hy⟩, by simp⟩)

lemma row_le (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : ∑ y ∈ Λ, C.J (y - x) ≤ C.wSite := by
  rw [row_eq]
  apply Finset.sum_le_sum
  intro v _
  split_ifs
  · exact le_rfl
  · exact C.hJ_nonneg v

lemma row_inner {N : ℕ} {x : Fin d → ℤ} (hx : x ∈ cube d (N - C.range)) (hN : C.range ≤ N) :
    ∑ y ∈ cube d N, C.J (y - x) = C.wSite := by
  rw [row_eq]
  apply Finset.sum_congr rfl
  intro v hv
  rw [if_pos]
  rw [mem_cube] at hx ⊢
  intro i
  have h1 := hx i
  have h2 := abs_le.mp (abs_le_range C hv i)
  rw [Nat.cast_sub hN] at h1
  simp only [Pi.add_apply]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The sum of the couplings over the ordered pairs of a finite set. -/
def pairSum (Λ : Finset (Fin d → ℤ)) : ℝ := ∑ x ∈ Λ, ∑ y ∈ Λ, C.J (y - x)

lemma pairSum_le (Λ : Finset (Fin d → ℤ)) : pairSum C Λ ≤ Λ.card * C.wSite := by
  refine (Finset.sum_le_sum fun x _ => row_le C Λ x).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

lemma cube_mono {M N : ℕ} (h : M ≤ N) : cube d M ⊆ cube d N := by
  intro x hx
  rw [mem_cube] at hx ⊢
  intro i
  have h1 := hx i
  have h2 : (M : ℤ) ≤ N := by exact_mod_cast h
  constructor <;> linarith [h1.1, h1.2]

lemma le_pairSum {N : ℕ} (hN : C.range ≤ N) :
    (cube d (N - C.range)).card * C.wSite ≤ pairSum C (cube d N) := by
  have h1 : ∑ x ∈ cube d (N - C.range), ∑ y ∈ cube d N, C.J (y - x) =
      (cube d (N - C.range)).card * C.wSite := by
    rw [Finset.sum_congr rfl fun x hx => row_inner C hx hN, Finset.sum_const, nsmul_eq_mul]
  rw [← h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg (cube_mono (Nat.sub_le _ _))
  intro x _ _
  exact Finset.sum_nonneg fun y _ => C.hJ_nonneg _

lemma ratio_tendsto (r d : ℕ) :
    Tendsto (fun N : ℕ => ((cube d (N - r)).card : ℝ) / (cube d N).card) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => 1 - (2 * r : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
      tendsto_atTop_mono (fun N => (by omega : N ≤ 2 * N + 1)) tendsto_id
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * r : ℝ)).comp h2).const_sub 1
  have h3 : Tendsto (fun N : ℕ => (1 - (2 * r : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) ^ d) atTop (𝓝 1) := by
    simpa using h1.pow d
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop r] with N hN
  rw [card_cube, card_cube, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  congr 1
  have h4 : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]
  push_cast [Nat.cast_sub hN]
  ring

/-- **The exchange energy per site.** -/
theorem pairSum_tendsto :
    Tendsto (fun N : ℕ => pairSum C (cube d N) / (cube d N).card) atTop (𝓝 C.wSite) := by
  have h1 : Tendsto (fun N : ℕ => ((cube d (N - C.range)).card : ℝ) / (cube d N).card * C.wSite)
      atTop (𝓝 C.wSite) := by
    simpa using (ratio_tendsto C.range d).mul_const C.wSite
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop C.range] with N hN
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_pairSum C hN) (Nat.cast_nonneg _)
  · filter_upwards with N
    have h2 : (0 : ℝ) < (cube d N).card := by exact_mod_cast card_cube_pos d N
    rw [div_le_iff₀ h2, mul_comm]
    exact pairSum_le C _

end HeisenbergDyson.Ground
