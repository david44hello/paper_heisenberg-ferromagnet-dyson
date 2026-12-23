-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import HeisenbergDyson.ObjectChecks
public import HeisenbergDyson.PartitionBridge

@[expose] public section

/-!
# The law of the total spin

For a positive matrix that commutes with the total spin, the third component has the law of a uniform
level of a random total spin `J = j / 2`.
-/

noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
open OAI.Heisenberg

namespace HeisenbergDyson

variable {X : Type} [Fintype X] {ℓ : ℕ}

/-- A positive matrix that is invariant under rotations of all spins. -/
structure SpinInvariant (G : Observable X ℓ) : Prop where
  pos : G.PosSemidef
  comm : ∀ a, Commute G (totalSpin ℓ a)
  trace_pos : 0 < G.trace.re

/-- The mean of `O` in the state with the density `G / Tr G`. -/
def spinMean (G O : Observable X ℓ) : ℝ := ((O * G).trace / G.trace).re

/-- The function `f` of the third component of the total spin. -/
def levelFn (X : Type) [Fintype X] (ℓ : ℕ) (f : ℝ → ℝ) : Observable X ℓ :=
  Matrix.diagonal fun k => (f (∑ x, ((k x).val - (ℓ : ℝ) / 2)) : ℂ)

/-- The square of the total spin. -/
def casimir (X : Type) [Fintype X] (ℓ : ℕ) : Observable X ℓ :=
  ∑ a : Fin 3, totalSpin ℓ a * totalSpin ℓ a

/-! ### Sequences with two jumps

Let `t` be a sequence on `ℤ` that vanishes outside `[0, N]`, with
`(r - μ (μ + 1)) (t z - t (z + 1)) = 0` for `μ = z - N / 2`. It can jump only where `μ (μ + 1) = r`. So
it is constant on an interval that is symmetric about `N / 2`, and `0` outside. -/

/-- The value of the squared total spin for the total spin `j / 2`. -/
private def lvl (j : ℕ) : ℝ := (j : ℝ) / 2 * ((j : ℝ) / 2 + 1)

/-- `μ (μ + 1)` for `μ = z - N / 2`. -/
private def mid (N : ℕ) (z : ℤ) : ℝ := ((z : ℝ) - (N : ℝ) / 2) * ((z : ℝ) - (N : ℝ) / 2 + 1)

private lemma lvl_inj : Function.Injective lvl := by
  intro a b h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : ((a : ℝ) - b) * (a + b + 2) = 0 := by
    unfold lvl at h
    linear_combination 4 * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact_mod_cast sub_eq_zero.mp h2
  · exfalso
    linarith

private lemma mid_eq_lvl {N j : ℕ} {z : ℤ} (h : lvl j = mid N z) :
    2 * z - N = j ∨ 2 * z - N = -j - 2 := by
  have h1 : ((2 * z - N - j : ℤ) : ℝ) * ((2 * z - N + j + 2 : ℤ) : ℝ) = 0 := by
    push_cast
    unfold lvl mid at h
    linear_combination -4 * h
  have h2 : (2 * z - N - j) * (2 * z - N + j + 2) = 0 := by exact_mod_cast h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; omega
  · right; omega

private lemma mid_upper {N j : ℕ} {z : ℤ} (h : (j : ℤ) = 2 * z - N) : mid N z = lvl j := by
  have h1 : (j : ℝ) = 2 * z - N := by exact_mod_cast h
  unfold mid lvl
  rw [h1]
  ring

private lemma mid_lower {N j : ℕ} {z : ℤ} (h : (j : ℤ) = N - 2 - 2 * z) : mid N z = lvl j := by
  have h1 : (j : ℝ) = N - 2 - 2 * z := by exact_mod_cast h
  unfold mid lvl
  rw [h1]
  ring

private lemma ladder_top {N : ℕ} {r : ℝ} {t : ℤ → ℝ}
    (hrec : ∀ z, (r - mid N z) * t z = (r - mid N z) * t (z + 1))
    (hhi : ∀ z, (N : ℤ) < z → t z = 0) (z : ℤ)
    (h : ∀ y, z ≤ y → y ≤ N → r ≠ mid N y) : t z = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (N : ℤ) < z + n := ⟨(N - z + 1).toNat, by omega⟩
  induction n generalizing z with
  | zero => exact hhi z (by simpa using hn)
  | succ n ih =>
    by_cases hz : (N : ℤ) < z
    · exact hhi z hz
    · rw [mul_left_cancel₀ (sub_ne_zero.mpr (h z le_rfl (by omega))) (hrec z)]
      exact ih (z + 1) (fun y hy hy' => h y (by omega) hy') (by push_cast at hn; omega)

private lemma ladder_bot {N : ℕ} {r : ℝ} {t : ℤ → ℝ}
    (hrec : ∀ z, (r - mid N z) * t z = (r - mid N z) * t (z + 1))
    (hlo : ∀ z, z < 0 → t z = 0) (z : ℤ)
    (h : ∀ y, y < z → -1 ≤ y → r ≠ mid N y) : t z = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z - n < 0 := ⟨(z + 1).toNat, by omega⟩
  induction n generalizing z with
  | zero => exact hlo z (by simpa using hn)
  | succ n ih =>
    by_cases hz : z < 0
    · exact hlo z hz
    · have h1 := hrec (z - 1)
      rw [sub_add_cancel] at h1
      rw [← mul_left_cancel₀ (sub_ne_zero.mpr (h (z - 1) (by omega) (by omega))) h1]
      exact ih (z - 1) (fun y hy hy' => h y (by omega) hy') (by push_cast at hn; omega)

private lemma ladder_other {N : ℕ} {r : ℝ} {t : ℤ → ℝ}
    (hrec : ∀ z, (r - mid N z) * t z = (r - mid N z) * t (z + 1))
    (hlo : ∀ z, z < 0 → t z = 0) (hhi : ∀ z, (N : ℤ) < z → t z = 0)
    (h : ∀ j : ℕ, j ≤ N → (N + j) % 2 = 0 → r ≠ lvl j) (z : ℤ) : t z = 0 := by
  by_cases hz : (N : ℤ) ≤ 2 * z
  · refine ladder_top hrec hhi z fun y hy hy' => ?_
    rw [mid_upper (j := (2 * y - N).toNat) (by omega)]
    exact h _ (by omega) (by omega)
  · refine ladder_bot hrec hlo z fun y hy hy' => ?_
    rw [mid_lower (j := (N - 2 - 2 * y).toNat) (by omega)]
    exact h _ (by omega) (by omega)

private lemma ladder_out {N j : ℕ} {t : ℤ → ℝ}
    (hrec : ∀ z, (lvl j - mid N z) * t z = (lvl j - mid N z) * t (z + 1))
    (hlo : ∀ z, z < 0 → t z = 0) (hhi : ∀ z, (N : ℤ) < z → t z = 0) (z : ℤ)
    (hz : 2 * z < N - j ∨ (N : ℤ) + j < 2 * z) : t z = 0 := by
  rcases hz with hz | hz
  · refine ladder_bot hrec hlo z fun y hy _ e => ?_
    rcases mid_eq_lvl e with h | h <;> omega
  · refine ladder_top hrec hhi z fun y hy _ e => ?_
    rcases mid_eq_lvl e with h | h <;> omega

private lemma ladder_in {N j : ℕ} {t : ℤ → ℝ}
    (hrec : ∀ z, (lvl j - mid N z) * t z = (lvl j - mid N z) * t (z + 1))
    {b : ℤ} (hb : 2 * b = N + j) (z : ℤ) (h1 : (N : ℤ) - j ≤ 2 * z) (h2 : z ≤ b) : t z = t b := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z + n = b := ⟨(b - z).toNat, by omega⟩
  induction n generalizing z with
  | zero => rw [← hn]; simp
  | succ n ih =>
    push_cast at hn
    have hne : lvl j ≠ mid N z := fun e => by
      rcases mid_eq_lvl e with h | h <;> omega
    rw [mul_left_cancel₀ (sub_ne_zero.mpr hne) (hrec z)]
    exact ih (z + 1) (by omega) (by omega) (by omega)

/-- The sum over one plateau. -/
private lemma ladder_sum {N j : ℕ} {t : ℤ → ℝ} (hj : j ≤ N) (hp : (N + j) % 2 = 0)
    (hrec : ∀ z, (lvl j - mid N z) * t z = (lvl j - mid N z) * t (z + 1))
    (hlo : ∀ z, z < 0 → t z = 0) (hhi : ∀ z, (N : ℤ) < z → t z = 0) (f : ℝ → ℝ) :
    ∑ z ∈ Finset.range (N + 1), f ((z : ℝ) - (N : ℝ) / 2) * t z =
      t (((N + j) / 2 : ℕ) : ℤ) * ∑ i ∈ Finset.range (j + 1), f (i - (j : ℝ) / 2) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, N = 2 * a + j := ⟨(N - j) / 2, by omega⟩
  have hsub : Finset.Ico a (a + (j + 1)) ⊆ Finset.range (N + 1) := by
    intro z hz
    rw [Finset.mem_Ico] at hz
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Nat.add_sub_cancel_left]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ladder_in hrec (b := (((N + j) / 2 : ℕ) : ℤ)) (by omega) _ (by push_cast; omega)
      (by push_cast; omega), mul_comm]
    congr 2
    rw [ha]
    push_cast
    ring
  · intro z hz hz'
    rw [Finset.mem_range] at hz
    rw [Finset.mem_Ico] at hz'
    rw [ladder_out hrec hlo hhi z (by omega), mul_zero]

/-- A finite family of such sequences, summed over the family and over `z`. -/
private lemma ladder_family (N : ℕ) (Λ : Finset ℝ) (t : ℤ → ℝ → ℝ)
    (hrec : ∀ z r, (r - mid N z) * t z r = (r - mid N z) * t (z + 1) r)
    (hlo : ∀ z r, z < 0 → t z r = 0) (hhi : ∀ z r, (N : ℤ) < z → t z r = 0)
    (hΛ : ∀ z r, r ∉ Λ → t z r = 0) (g f : ℝ → ℝ) :
    ∑ z ∈ Finset.range (N + 1), f ((z : ℝ) - (N : ℝ) / 2) * ∑ r ∈ Λ, g r * t z r =
      ∑ j ∈ Finset.range (N + 1),
        (if (N + j) % 2 = 0 then t (((N + j) / 2 : ℕ) : ℤ) (lvl j) else 0) * g (lvl j) *
          ∑ i ∈ Finset.range (j + 1), f (i - (j : ℝ) / 2) := by
  set J := (Finset.range (N + 1)).filter fun j => (N + j) % 2 = 0 with hJ
  have h1 (z : ℕ) : ∑ r ∈ Λ, g r * t z r = ∑ j ∈ J, g (lvl j) * t z (lvl j) := by
    rw [← Finset.sum_image (f := fun r => g r * t z r) (g := lvl) lvl_inj.injOn]
    trans ∑ r ∈ Λ ∪ J.image lvl, g r * t z r
    · exact Finset.sum_subset Finset.subset_union_left fun r _ hr => by rw [hΛ z r hr, mul_zero]
    · symm
      refine Finset.sum_subset Finset.subset_union_right fun r _ hr => ?_
      rw [ladder_other (fun y => hrec y r) (fun y => hlo y r) (fun y => hhi y r), mul_zero]
      rintro j hj hp rfl
      exact hr (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩))
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm, hJ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  split_ifs with hp
  · have h2 := ladder_sum (by omega) hp (fun y => hrec y (lvl j)) (fun y => hlo y _)
      (fun y => hhi y _) f
    rw [← Finset.mul_sum, mul_right_comm, ← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  · simp

/-! ### Weights and eigenvalues of the squared total spin -/

section Weights
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The projection on the weight `z`. -/
private def wt (q : I → ℕ) (z : ℤ) : Matrix I I ℂ :=
  Matrix.diagonal fun k => if (q k : ℤ) = z then 1 else 0

omit [Fintype I] in
private lemma wt_herm (q : I → ℕ) (z : ℤ) : (wt q z)ᴴ = wt q z := by
  rw [wt, Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  rw [Pi.star_apply]
  split_ifs <;> simp

private lemma wt_sq (q : I → ℕ) (z : ℤ) : wt q z * wt q z = wt q z := by
  rw [wt, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  split_ifs <;> simp

omit [Fintype I] in
private lemma wt_eq_zero {q : I → ℕ} {z : ℤ} (h : ∀ k, (q k : ℤ) ≠ z) : wt q z = 0 := by
  rw [wt, ← Matrix.diagonal_zero]
  congr 1
  funext k
  rw [ite_eq_right (h k)]

private lemma wt_mul_diag (q : I → ℕ) (z : ℤ) (c : ℂ) :
    wt q z * Matrix.diagonal (fun k => (q k : ℂ) - c) = ((z : ℂ) - c) • wt q z := by
  rw [wt, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext k
  rw [Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [← h]; push_cast; ring
  · ring

/-- The spectral projections of a Hermitian matrix. -/
private lemma exists_eigenprojections {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    ∃ (Λ : Finset ℝ) (Q : ℝ → Matrix I I ℂ), (∀ r, (Q r)ᴴ = Q r) ∧ (∀ r, Q r * Q r = Q r) ∧
      (∀ r, C * Q r = (r : ℂ) • Q r) ∧ (∀ r A, A * C = C * A → A * Q r = Q r * A) ∧
      ∑ r ∈ Λ, Q r = 1 ∧ ∀ r, r ∉ Λ → Q r = 0 := by
  set U : Matrix I I ℂ := (hC.eigenvectorUnitary : Matrix I I ℂ) with hUdef
  set e := hC.eigenvalues with he
  have hU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hC.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at this
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hs : C = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    have := hC.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  set D : ℝ → Matrix I I ℂ := fun r => Matrix.diagonal fun i => if e i = r then 1 else 0 with hD
  have hDD (r : ℝ) : D r * D r = D r := by
    simp only [hD]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hconj (A B : Matrix I I ℂ) : U * A * Uᴴ * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    calc U * A * Uᴴ * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one]; simp only [mul_assoc]
  refine ⟨Finset.univ.image e, fun r => U * D r * Uᴴ, fun r => ?_, fun r => ?_, fun r => ?_,
    fun r A hA => ?_, ?_, fun r hr => ?_⟩
  · have hDr : (D r)ᴴ = D r := by
      simp only [hD]
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      rw [Pi.star_apply]
      split_ifs <;> simp
    change (U * D r * Uᴴ)ᴴ = U * D r * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDr,
      mul_assoc]
  · rw [hconj, hDD]
  · have hDr : Matrix.diagonal (fun i => (e i : ℂ)) * D r = (r : ℂ) • D r := by
      simp only [hD]
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
      congr 1
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · simp
    conv_lhs => rw [hs]
    rw [hconj, hDr, Matrix.mul_smul, Matrix.smul_mul]
  · set B := Uᴴ * A * U with hB
    have hA' : A = U * B * Uᴴ := by
      calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU', one_mul, mul_one]
        _ = _ := by rw [hB]; simp only [mul_assoc]
    have hBe : B * Matrix.diagonal (fun i => (e i : ℂ)) =
        Matrix.diagonal (fun i => (e i : ℂ)) * B := by
      have h1 : Uᴴ * (A * C) * U = Uᴴ * (C * A) * U := by rw [hA]
      have h2 (M : Matrix I I ℂ) : Uᴴ * (U * M * Uᴴ) * U = M := by
        calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [mul_assoc]
          _ = M := by rw [hU, one_mul, mul_one]
      rwa [hA', hs, hconj, hconj, h2, h2] at h1
    have hBD : B * D r = D r * B := by
      ext i k
      have h1 := congrFun (congrFun hBe i) k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
      simp only [hD]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hik : e i = e k
      · rw [hik, mul_comm]
      · have h2 : B i k = 0 := by
          have h3 : ((e i : ℂ) - e k) * B i k = 0 := by linear_combination -h1
          rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd (by exact_mod_cast sub_eq_zero.mp h4) hik
          · exact h4
        rw [h2, zero_mul, mul_zero]
    rw [hA', hconj, hconj, hBD]
  · have hsum : ∑ r ∈ Finset.univ.image e, D r = 1 := by
      ext i k
      rw [Matrix.sum_apply]
      simp only [hD, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, hU']
  · have hDr : D r = 0 := by
      simp only [hD]
      rw [← Matrix.diagonal_zero]
      congr 1
      funext i
      rw [ite_eq_right]
      rintro rfl
      exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change U * D r * Uᴴ = 0
    rw [hDr, mul_zero, zero_mul]

/-- Moving the lowering matrix `F` around the trace. -/
private lemma trace_step {q : I → ℕ} {c : ℂ} {E F C B : Matrix I I ℂ} {M : Matrix I I ℂ}
    (hM : M = Matrix.diagonal fun k => (q k : ℂ) - c)
    (hF : ∀ z, wt q z * F = F * wt q (z + 1)) (hFE : F * E = C - M * M - M)
    (hEF : E * F = C - M * M + M) (hB : B * F = F * B) (z : ℤ) :
    (wt q z * (C - (((z : ℂ) - c) * ((z : ℂ) - c + 1)) • 1) * B).trace =
      (wt q (z + 1) * (C - (((z : ℂ) - c) * ((z : ℂ) - c + 1)) • 1) * B).trace := by
  have hw (y : ℤ) : wt q y * M = ((y : ℂ) - c) • wt q y := by rw [hM, wt_mul_diag]
  have hw2 (y : ℤ) : wt q y * (M * M) = (((y : ℂ) - c) * ((y : ℂ) - c)) • wt q y := by
    rw [← mul_assoc, hw, Matrix.smul_mul, hw, smul_smul]
  have h1 : wt q z * (C - (((z : ℂ) - c) * ((z : ℂ) - c + 1)) • 1) = wt q z * (F * E) := by
    rw [hFE]
    simp only [mul_sub, hw, hw2, Matrix.mul_smul, mul_one]
    module
  have h2 : wt q (z + 1) * (C - (((z : ℂ) - c) * ((z : ℂ) - c + 1)) • 1) =
      wt q (z + 1) * (E * F) := by
    rw [hEF]
    simp only [mul_sub, mul_add, hw, hw2, Matrix.mul_smul, mul_one]
    push_cast
    module
  rw [h1, h2]
  calc (wt q z * (F * E) * B).trace = (F * (wt q (z + 1) * E * B)).trace := by
        rw [← mul_assoc, hF]; simp only [mul_assoc]
    _ = (wt q (z + 1) * E * B * F).trace := Matrix.trace_mul_comm _ _
    _ = (wt q (z + 1) * (E * F) * B).trace := by
        rw [mul_assoc _ B F, hB]; simp only [mul_assoc]

/-- The squared total spin commutes with the lowering matrix. -/
private lemma casimir_lower {E F C M : Matrix I I ℂ} (hMF : M * F = F * M - F)
    (hFE : F * E = C - M * M - M) (hEF : E * F = C - M * M + M) : F * C = C * F := by
  have h2 : M * M * F = F * M * M - F * M - F * M + F := by
    rw [mul_assoc, hMF, mul_sub, ← mul_assoc, hMF]
    noncomm_ring
  have h3 : F * E * F = F * (E * F) := mul_assoc _ _ _
  rw [hFE, hEF] at h3
  have h4 : C * F - M * M * F - M * F = F * C - F * M * M + F * M := by
    calc C * F - M * M * F - M * F = (C - M * M - M) * F := by noncomm_ring
      _ = F * (C - M * M + M) := h3
      _ = _ := by noncomm_ring
  rw [h2, hMF] at h4
  have h5 : F * C - C * F = (F * C - F * M * M + F * M) - (C * F - (F * M * M - F * M - F * M + F) -
      (F * M - F)) := by abel
  rw [← h4, sub_self] at h5
  exact sub_eq_zero.mp h5

/-- **The weights of an invariant positive matrix, split by the eigenvalues of the squared total
spin.** `t z r` is the trace of `G` over the weight `z` and the eigenvalue `r`. -/
private lemma exists_split {q : I → ℕ} {N : ℕ} (hq : ∀ k, q k ≤ N) {E F C M G : Matrix I I ℂ}
    (hM : M = Matrix.diagonal fun k => (q k : ℂ) - (N : ℂ) / 2)
    (hF : ∀ z, wt q z * F = F * wt q (z + 1)) (hE : ∀ z, wt q (z + 1) * E = E * wt q z)
    (hFE : F * E = C - M * M - M) (hEF : E * F = C - M * M + M) (hMF : M * F = F * M - F)
    (hC : C.IsHermitian) (hG : G.PosSemidef) (hGF : G * F = F * G) :
    ∃ (Λ : Finset ℝ) (t : ℤ → ℝ → ℝ), (∀ z r, 0 ≤ t z r) ∧
      (∀ z r, (r - mid N z) * t z r = (r - mid N z) * t (z + 1) r) ∧
      (∀ z r, z < 0 → t z r = 0) ∧ (∀ z r, (N : ℤ) < z → t z r = 0) ∧
      (∀ z r, r ∉ Λ → t z r = 0) ∧ (∀ z, ∑ r ∈ Λ, t z r = (wt q z * G).trace.re) ∧
      ∀ z, ∑ r ∈ Λ, r * t z r = (C * wt q z * G).trace.re := by
  obtain ⟨Λ, Q, hQh, hQQ, hCQ, hcomm, hone, hzero⟩ := exists_eigenprojections hC
  have hwM (z : ℤ) : wt q z * M = M * wt q z := by
    rw [hM, wt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have hwC (z : ℤ) : wt q z * C = C * wt q z := by
    have h1 : C = F * E + M * M + M := by rw [hFE]; abel
    have h2 : wt q z * (F * E) = F * E * wt q z := by
      rw [← mul_assoc, hF, mul_assoc, hE, mul_assoc]
    have h3 : wt q z * (M * M) = M * M * wt q z := by
      rw [← mul_assoc, hwM, mul_assoc, hwM, mul_assoc]
    rw [h1, mul_add, mul_add, add_mul, add_mul, h2, h3, hwM]
  have hFC := casimir_lower hMF hFE hEF
  have hw0 (z : ℤ) (hz : z < 0 ∨ (N : ℤ) < z) : wt q z = 0 := wt_eq_zero fun k => by
    have := hq k
    omega
  refine ⟨Λ, fun z r => (wt q z * Q r * G).trace.re, fun z r => ?_, fun z r => ?_, fun z r hz => ?_,
    fun z r hz => ?_, fun z r hr => ?_, fun z => ?_, fun z => ?_⟩
  · set P := wt q z * Q r with hP
    have hwQ := hcomm r _ (hwC z)
    have hPh : Pᴴ = P := by rw [hP, Matrix.conjTranspose_mul, hQh, wt_herm, hwQ]
    have hPP : P * P = P := by
      calc P * P = wt q z * (Q r * wt q z) * Q r := by rw [hP]; simp only [mul_assoc]
        _ = (wt q z * wt q z) * (Q r * Q r) := by rw [← hwQ]; simp only [mul_assoc]
        _ = P := by rw [wt_sq, hQQ]
    have h1 := (hG.mul_mul_conjTranspose_same P).trace_nonneg
    rw [hPh, Matrix.trace_mul_comm, ← mul_assoc, hPP] at h1
    exact (Complex.le_def.mp h1).1
  · have hQF := hcomm r F hFC
    have hB : Q r * G * F = F * (Q r * G) := by rw [mul_assoc, hGF, ← mul_assoc, ← hQF, mul_assoc]
    have h1 := trace_step hM hF hFE hEF hB z
    have h2 (y : ℤ) : (wt q y * (C - (((z : ℂ) - N / 2) * ((z : ℂ) - N / 2 + 1)) • 1) *
        (Q r * G)).trace = ((r - mid N z : ℝ) : ℂ) * (wt q y * Q r * G).trace := by
      have h3 : (C - (((z : ℂ) - N / 2) * ((z : ℂ) - N / 2 + 1)) • 1) * Q r =
          ((r - mid N z : ℝ) : ℂ) • Q r := by
        rw [sub_mul, hCQ, Matrix.smul_mul, one_mul, ← sub_smul, mid]
        push_cast
        rfl
      rw [← mul_assoc, mul_assoc (wt q y), h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    rw [h2, h2] at h1
    have h4 := congrArg Complex.re h1
    rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h4
  · simp [hw0 z (Or.inl hz)]
  · simp [hw0 z (Or.inr hz)]
  · simp [hzero r hr]
  · rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hone, mul_one]
  · have h1 (r : ℝ) : r * (wt q z * Q r * G).trace.re = (wt q z * (C * Q r) * G).trace.re := by
      rw [hCQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
    simp only [h1]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      hone, mul_one, hwC]

end Weights

/-! ### The relations of the total spin -/

private lemma atSite_eq (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    atSite x A = OAI.Heisenberg.TensorMatrix.onsite x A := by
  ext σ τ
  rw [LeeYang.onsite_apply, atSite]

private lemma atSite_herm (x : X) (A : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℂ) :
    (atSite x A)ᴴ = atSite x Aᴴ := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, atSite, atSite, Matrix.conjTranspose_apply]
  have h : (∀ y, y ≠ x → τ y = σ y) ↔ ∀ y, y ≠ x → σ y = τ y :=
    forall₂_congr fun _ _ => eq_comm
  simp only [h]
  split_ifs <;> simp

private lemma spinMatrix_herm (a : Fin 3) : (spinMatrix ℓ a)ᴴ = spinMatrix ℓ a := by
  fin_cases a
  · change ((1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ))ᴴ =
      (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ)
    have h : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, h,
      add_comm (spinRaise ℓ)ᴴ]
  · change ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ))ᴴ =
      (1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)
    have h : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
      simp [Complex.inv_I]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, h]
    module
  · change (spin3 ℓ)ᴴ = spin3 ℓ
    rw [spin3, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp

private lemma totalSpin_herm (a : Fin 3) : (totalSpin ℓ a : Observable X ℓ)ᴴ = totalSpin ℓ a := by
  rw [totalSpin, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [atSite_herm, spinMatrix_herm]

private lemma totalSpin_comm : (totalSpin ℓ 0 * totalSpin ℓ 1 - totalSpin ℓ 1 * totalSpin ℓ 0 :
    Observable X ℓ) = Complex.I • totalSpin ℓ 2 := by
  have h1 (x : X) : ∑ y, (atSite x (spinMatrix ℓ 0) * atSite y (spinMatrix ℓ 1) -
      atSite y (spinMatrix ℓ 1) * atSite x (spinMatrix ℓ 0)) =
        Complex.I • atSite x (spinMatrix ℓ 2) := by
    rw [Finset.sum_eq_single x]
    · rw [← LeeYang.atSite_smul, ← spin_commutator_12, LeeYang.atSite_sub]
      simp only [atSite_eq, OAI.Heisenberg.TensorMatrix.local_mul]
    · intro y _ hy
      rw [atSite_eq, atSite_eq, sub_eq_zero]
      exact (OAI.Heisenberg.TensorMatrix.local_commute (Ne.symm hy) _ _).eq
    · simp
  simp only [totalSpin]
  rw [Finset.smul_sum, ← Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.sum_comm (f := fun y x => atSite y (spinMatrix ℓ 1) *
      atSite x (spinMatrix ℓ 0)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_sub_distrib]

/-- The total level `∑ x, k x`. -/
private def level (k : X → Fin (ℓ + 1)) : ℕ := ∑ x, (k x).val

private lemma level_le (k : X → Fin (ℓ + 1)) : level k ≤ Fintype.card X * ℓ := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun x => (k x).val) ℓ
    fun x _ => Nat.lt_succ_iff.mp (k x).isLt
  simpa [level, Finset.card_univ] using h

private lemma level_mag (k : X → Fin (ℓ + 1)) :
    ∑ x, (((k x).val : ℝ) - (ℓ : ℝ) / 2) = level k - ((Fintype.card X * ℓ : ℕ) : ℝ) / 2 := by
  rw [Finset.sum_sub_distrib, level]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- `M¹ - i M²` is the sum of the lowering matrices of the sites. -/
private lemma lower_eq : (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1 : Observable X ℓ) =
    ∑ x, atSite x (spinRaise ℓ)ᴴ := by
  rw [totalSpin, totalSpin, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← LeeYang.atSite_smul, ← LeeYang.atSite_sub]
  congr 1
  change (1 / 2 : ℂ) • (spinRaise ℓ + (spinRaise ℓ)ᴴ) -
    Complex.I • ((1 / (2 * Complex.I) : ℂ) • (spinRaise ℓ - (spinRaise ℓ)ᴴ)) = _
  have h : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by
    field_simp
  rw [smul_smul, h]
  module

private lemma lower_apply {k k' : X → Fin (ℓ + 1)} (h : level k' ≠ level k + 1) :
    (∑ x, atSite x (spinRaise ℓ)ᴴ : Observable X ℓ) k k' = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [atSite]
  split_ifs with hx
  · rw [raise_star_apply, ite_eq_right]
    intro hk
    apply h
    rw [level, level, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun y => (k y).val) (Finset.mem_univ x), hk,
      Finset.sum_congr rfl fun y hy => by rw [← hx y (Finset.ne_of_mem_erase hy)]]
    omega
  · rfl

private lemma lower_wt (z : ℤ) :
    wt level z * (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1 : Observable X ℓ) =
      (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) * wt level (z + 1) := by
  rw [lower_eq]
  ext k k'
  rw [wt, wt, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : level k' = level k + 1
  · have h1 : ((level k : ℤ) = z) ↔ ((level k' : ℤ) = z + 1) := by omega
    simp only [h1, mul_comm]
  · rw [lower_apply h, mul_zero, zero_mul]

private lemma raise_wt (z : ℤ) :
    wt level (z + 1) * (totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1 : Observable X ℓ) =
      (totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1) * wt level z := by
  have h := congrArg Matrix.conjTranspose (lower_wt (X := X) (ℓ := ℓ) z)
  have h1 : (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1 : Observable X ℓ)ᴴ =
      totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, totalSpin_herm, totalSpin_herm]
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, wt_herm, wt_herm] at h
  exact h.symm

private lemma totalSpin_diag : (totalSpin ℓ 2 : Observable X ℓ) =
    Matrix.diagonal fun k => (level k : ℂ) - ((Fintype.card X * ℓ : ℕ) : ℂ) / 2 := by
  rw [LeeYang.totalSpin_eq]
  congr 1
  funext k
  have h := level_mag k
  have h1 : OAI.Heisenberg.SlotTensor.physicalMagnetization ℓ k =
      level k - ((Fintype.card X * ℓ : ℕ) : ℝ) / 2 := by
    rw [← h]
    rfl
  rw [h1]
  push_cast
  ring

private lemma casimir_eq : casimir X ℓ = totalSpin ℓ 0 * totalSpin ℓ 0 +
    totalSpin ℓ 1 * totalSpin ℓ 1 + totalSpin ℓ 2 * totalSpin ℓ 2 := by
  rw [casimir, Fin.sum_univ_three]

private lemma casimir_herm : (casimir X ℓ).IsHermitian := by
  rw [Matrix.IsHermitian, casimir, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.conjTranspose_mul, totalSpin_herm]

private lemma lower_raise : (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1 : Observable X ℓ) *
    (totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1) =
      casimir X ℓ - totalSpin ℓ 2 * totalSpin ℓ 2 - totalSpin ℓ 2 := by
  have h : (totalSpin ℓ 2 : Observable X ℓ) =
      -(Complex.I • (totalSpin ℓ 0 * totalSpin ℓ 1 - totalSpin ℓ 1 * totalSpin ℓ 0)) := by
    rw [totalSpin_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have h2 : (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1 : Observable X ℓ) *
      (totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1) = totalSpin ℓ 0 * totalSpin ℓ 0 +
        totalSpin ℓ 1 * totalSpin ℓ 1 +
        Complex.I • (totalSpin ℓ 0 * totalSpin ℓ 1 - totalSpin ℓ 1 * totalSpin ℓ 0) := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    module
  rw [h2, casimir_eq, totalSpin_comm, smul_smul, Complex.I_mul_I]
  module

private lemma raise_lower : (totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1 : Observable X ℓ) *
    (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) =
      casimir X ℓ - totalSpin ℓ 2 * totalSpin ℓ 2 + totalSpin ℓ 2 := by
  have h2 : (totalSpin ℓ 0 + Complex.I • totalSpin ℓ 1 : Observable X ℓ) *
      (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) = totalSpin ℓ 0 * totalSpin ℓ 0 +
        totalSpin ℓ 1 * totalSpin ℓ 1 -
        Complex.I • (totalSpin ℓ 0 * totalSpin ℓ 1 - totalSpin ℓ 1 * totalSpin ℓ 0) := by
    simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    module
  rw [h2, casimir_eq, totalSpin_comm, smul_smul, Complex.I_mul_I]
  module

private lemma diag_lower : (totalSpin ℓ 2 : Observable X ℓ) *
    (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) =
      (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) * totalSpin ℓ 2 -
        (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) := by
  rw [lower_eq, totalSpin_diag]
  ext k k'
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : level k' = level k + 1
  · rw [h]
    push_cast
    ring
  · rw [lower_apply h]
    ring

private lemma levelFn_eq (f : ℝ → ℝ) : levelFn X ℓ f =
    ∑ z ∈ Finset.range (Fintype.card X * ℓ + 1),
      ((f ((z : ℝ) - ((Fintype.card X * ℓ : ℕ) : ℝ) / 2) : ℝ) : ℂ) • wt level (z : ℤ) := by
  ext k k'
  rw [Matrix.sum_apply, levelFn, Matrix.diagonal_apply]
  simp only [Matrix.smul_apply, wt, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hk : k = k'
  · subst hk
    have hle := level_le k
    simp only [ite_true, level_mag, Nat.cast_inj]
    rw [Finset.sum_eq_single (level k)]
    · simp
    · intro z _ hz
      rw [ite_eq_right (Ne.symm hz), mul_zero]
    · intro hz
      exact absurd (Finset.mem_range.mpr (by omega)) hz
  · simp [hk]

/-- The mean of a matrix times a function of `M³` as a sum over the weights. -/
private lemma spinMean_levelFn {G : Observable X ℓ} (h : SpinInvariant G) (A : Observable X ℓ)
    (f : ℝ → ℝ) : spinMean G (A * levelFn X ℓ f) =
      (∑ z ∈ Finset.range (Fintype.card X * ℓ + 1), f ((z : ℝ) - ((Fintype.card X * ℓ : ℕ) : ℝ) / 2) *
        (A * wt level (z : ℤ) * G).trace.re) / G.trace.re := by
  have h1 : G.trace = ((G.trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact (Complex.le_def.mp h.pos.trace_nonneg).2.symm
  rw [spinMean, h1, Complex.div_ofReal_re, ← h1]
  congr 1
  rw [levelFn_eq, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- **The law of the total spin.** `W j` is the probability of the total spin `j / 2`. -/
theorem level_law {G : Observable X ℓ} (h : SpinInvariant G) : ∃ W : ℕ → ℝ, (∀ j, 0 ≤ W j) ∧
    (∀ j, Fintype.card X * ℓ < j → W j = 0) ∧
    ∑ j ∈ Finset.range (Fintype.card X * ℓ + 1), W j = 1 ∧
    (∀ f : ℝ → ℝ, spinMean G (levelFn X ℓ f) =
      ∑ j ∈ Finset.range (Fintype.card X * ℓ + 1), W j / (j + 1) *
        ∑ i ∈ Finset.range (j + 1), f (i - (j : ℝ) / 2)) ∧
    ∀ f : ℝ → ℝ, spinMean G (casimir X ℓ * levelFn X ℓ f) =
      ∑ j ∈ Finset.range (Fintype.card X * ℓ + 1), W j / (j + 1) * ((j : ℝ) / 2 * ((j : ℝ) / 2 + 1)) *
        ∑ i ∈ Finset.range (j + 1), f (i - (j : ℝ) / 2) := by
  set N := Fintype.card X * ℓ with hN
  have hGF : G * (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) =
      (totalSpin ℓ 0 - Complex.I • totalSpin ℓ 1) * G :=
    ((h.comm 0).sub_right ((h.comm 1).smul_right _)).eq
  obtain ⟨Λ, t, hpos, hrec, hlo, hhi, hΛ, hsum, hcas⟩ := exists_split (q := level (X := X) (ℓ := ℓ))
    level_le totalSpin_diag lower_wt raise_wt lower_raise raise_lower diag_lower casimir_herm h.pos hGF
  have hT := h.trace_pos
  set T := G.trace.re with hTdef
  set W : ℕ → ℝ := fun j => if j ≤ N ∧ (N + j) % 2 = 0 then
    (j + 1) * (t (((N + j) / 2 : ℕ) : ℤ) (lvl j) / T) else 0 with hW
  have hWj (j : ℕ) (hj : j ∈ Finset.range (N + 1)) : W j / (j + 1) =
      (if (N + j) % 2 = 0 then t (((N + j) / 2 : ℕ) : ℤ) (lvl j) else 0) / T := by
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hW, hjN, true_and]
    split_ifs
    · rw [mul_div_cancel_left₀ _ hj1]
    · simp
  have key (g f : ℝ → ℝ) : (∑ z ∈ Finset.range (N + 1), f ((z : ℝ) - (N : ℝ) / 2) *
      ∑ r ∈ Λ, g r * t z r) / T = ∑ j ∈ Finset.range (N + 1), W j / (j + 1) * g (lvl j) *
        ∑ i ∈ Finset.range (j + 1), f (i - (j : ℝ) / 2) := by
    rw [ladder_family N Λ t hrec hlo hhi hΛ g f, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hWj j hj]
    ring
  have hlevel (f : ℝ → ℝ) : spinMean G (levelFn X ℓ f) = ∑ j ∈ Finset.range (N + 1), W j / (j + 1) *
      ∑ i ∈ Finset.range (j + 1), f (i - (j : ℝ) / 2) := by
    have h1 := spinMean_levelFn h 1 f
    have h2 := key (fun _ => 1) f
    simp only [one_mul, mul_one, hsum] at h1 h2
    rw [h1, ← h2]
  refine ⟨W, fun j => ?_, fun j hj => ?_, ?_, hlevel, fun f => ?_⟩
  · simp only [hW]
    split_ifs
    · exact mul_nonneg (by positivity) (div_nonneg (hpos _ _) hT.le)
    · exact le_rfl
  · simp only [hW]
    rw [ite_eq_right (by omega)]
  · have h1 := hlevel fun _ => 1
    have h2 : levelFn X ℓ (fun _ => 1) = 1 := by
      rw [levelFn, ← Matrix.diagonal_one]
      simp
    have h3 : spinMean G 1 = 1 := by
      have h0 : G.trace ≠ 0 := fun h0 => by
        rw [hTdef, h0, Complex.zero_re] at hT
        exact lt_irrefl _ hT
      rw [spinMean, one_mul, div_self h0, Complex.one_re]
    rw [h2, h3] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rw [div_mul_cancel₀ _ hj1]
  · have h1 := spinMean_levelFn h (casimir X ℓ) f
    have h2 := key (fun r => r) f
    simp only [hcas] at h2
    rw [h1, h2]
    rfl

end HeisenbergDyson
