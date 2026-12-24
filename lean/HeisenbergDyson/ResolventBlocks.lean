-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The resolvent of a doubly stochastic matrix

`K` is doubly stochastic, `0 < q ≤ 1`, and `D = 1 - (1 - q) K`. The solution `u = q D⁻¹ f` is bounded
by the bound of `f` and has a small energy. The number of closed classes of `K` is at most `q` times
the trace of `D⁻¹`.
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson.Blocks

variable {H : Type} [Fintype H]

/-- Nonnegative entries, all row sums and all column sums are one. -/
structure IsDoublyStochastic (K : Matrix H H ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  row : ∀ i, ∑ j, K i j = 1
  col : ∀ j, ∑ i, K i j = 1

variable {K : Matrix H H ℝ} {q : ℝ}

private lemma mulVec_D_apply (K : Matrix H H ℝ) (q : ℝ) (x : H → ℝ) (i : H) :
    (1 - (1 - q) • K).mulVec x i = x i - (1 - q) * ∑ j, K i j * x j := by
  have h0 : (1 - (1 - q) • K).mulVec x i =
      ∑ j, ((1 : Matrix H H ℝ) i j * x j - (1 - q) * (K i j * x j)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : ∑ j, (1 : Matrix H H ℝ) i j * x j = x i := by
    simp [Matrix.one_apply]
  rw [h0, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]

private lemma max_principle (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    {x : H → ℝ} {c : ℝ} (hx : ∀ i, |(1 - (1 - q) • K).mulVec x i| ≤ c) (i : H) :
    q * |x i| ≤ c := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |x j|) ⟨i, Finset.mem_univ i⟩
  have hxi : |x i| ≤ |x i₀| := hi₀ i (Finset.mem_univ i)
  have hsum : |∑ j, K i₀ j * x j| ≤ |x i₀| := by
    calc |∑ j, K i₀ j * x j|
        ≤ ∑ j, |K i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, K i₀ j * |x j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg i₀ j)]
      _ ≤ ∑ j, K i₀ j * |x i₀| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hK.nonneg i₀ j)
      _ = (∑ j, K i₀ j) * |x i₀| := (Finset.sum_mul _ _ _).symm
      _ = |x i₀| := by rw [hK.row i₀, one_mul]
  have heq : x i₀ = (1 - (1 - q) • K).mulVec x i₀ + (1 - q) * ∑ j, K i₀ j * x j := by
    rw [mulVec_D_apply]
    ring
  have habs : |x i₀| ≤ c + (1 - q) * |x i₀| := by
    calc |x i₀|
        = |(1 - (1 - q) • K).mulVec x i₀ + (1 - q) * ∑ j, K i₀ j * x j| := by rw [heq]
      _ ≤ |(1 - (1 - q) • K).mulVec x i₀| + |(1 - q) * ∑ j, K i₀ j * x j| := abs_add_le _ _
      _ = |(1 - (1 - q) • K).mulVec x i₀| + (1 - q) * |∑ j, K i₀ j * x j| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq1)]
      _ ≤ c + (1 - q) * |x i₀| :=
          add_le_add (hx i₀) (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq1))
  have hm : q * |x i₀| ≤ c := by linarith
  nlinarith

theorem resolvent_det (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - (1 - q) • K).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hDx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hx0
  funext i
  have h1 : q * |x i| ≤ 0 := max_principle hK hq hq1 (fun j => by rw [hDx]; simp) i
  have h2 : |x i| ≤ 0 := by nlinarith
  exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg (x i)))

private lemma D_mul_inv (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - (1 - q) • K) * (1 - (1 - q) • K)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (resolvent_det hK hq hq1))

private lemma inv_mul_D (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - (1 - q) • K)⁻¹ * (1 - (1 - q) • K) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (resolvent_det hK hq hq1))

private lemma smul_mulVec_eq (c : ℝ) (M : Matrix H H ℝ) (v : H → ℝ) :
    (c • M).mulVec v = c • M.mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private lemma mulVec_smul_eq (M : Matrix H H ℝ) (c : ℝ) (v : H → ℝ) :
    M.mulVec (c • v) = c • M.mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma D_mulVec_resolvent (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    (f : H → ℝ) :
    (1 - (1 - q) • K).mulVec ((q • (1 - (1 - q) • K)⁻¹).mulVec f) = q • f := by
  rw [smul_mulVec_eq, mulVec_smul_eq, Matrix.mulVec_mulVec, D_mul_inv hK hq hq1,
    Matrix.one_mulVec]

/-- **The maximum principle.** -/
theorem resolvent_bound (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1) {f : H → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (i : H) : |(q • (1 - (1 - q) • K)⁻¹).mulVec f i| ≤ 1 := by
  have hD : ∀ j, |(1 - (1 - q) • K).mulVec ((q • (1 - (1 - q) • K)⁻¹).mulVec f) j| ≤ q := by
    intro j
    rw [D_mulVec_resolvent hK hq hq1 f, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq]
    nlinarith [hf j]
  have h1 := max_principle hK hq hq1 hD i
  nlinarith

private lemma dirichlet_form_eq (hK : IsDoublyStochastic K) (u : H → ℝ) :
    ∑ i, ∑ j, K i j * (u i - u j) ^ 2 =
      2 * (∑ i, u i ^ 2 - ∑ i, u i * ∑ j, K i j * u j) := by
  have hexp : ∀ i j, K i j * (u i - u j) ^ 2 =
      K i j * u i ^ 2 + K i j * u j ^ 2 - 2 * (u i * (K i j * u j)) := fun i j => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, K i j * u i ^ 2 = ∑ i, u i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hK.row i, one_mul]
  have h2 : ∑ i, ∑ j, K i j * u j ^ 2 = ∑ j, u j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hK.col j, one_mul]
  have h3 : ∑ i, ∑ j, 2 * (u i * (K i j * u j)) = 2 * ∑ i, u i * ∑ j, K i j * u j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2, h3]
  ring

private lemma dot_mulVec_le (hK : IsDoublyStochastic K) (z : H → ℝ) :
    ∑ i, z i * ∑ j, K i j * z j ≤ ∑ i, z i ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, K i j * (z i - z j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hK.nonneg i j) (sq_nonneg _)
  linarith [dirichlet_form_eq hK z]

/-- **The energy** (9.10). -/
theorem resolvent_energy (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1 / 2) {f : H → ℝ}
    (hf : ∀ i, |f i| ≤ 1) :
    let u := (q • (1 - (1 - q) • K)⁻¹).mulVec f
    ∑ i, ∑ j, K i j * (u i - u j) ^ 2 ≤ q * Fintype.card H := by
  intro u
  have hq1' : q ≤ 1 := by linarith
  have hDu : (1 - (1 - q) • K).mulVec u = q • f := D_mulVec_resolvent hK hq hq1' f
  have hterm : ∀ i, (1 - q) * (u i ^ 2 - u i * ∑ j, K i j * u j) ≤ q / 4 := by
    intro i
    have hui : u i - (1 - q) * ∑ j, K i j * u j = q * f i := by
      have hi := congr_fun hDu i
      rw [mulVec_D_apply] at hi
      simpa only [Pi.smul_apply, smul_eq_mul] using hi
    have hident : (1 - q) * (u i ^ 2 - u i * ∑ j, K i j * u j) = q * (u i * f i - u i ^ 2) := by
      linear_combination u i * hui
    have hfi := abs_le.mp (hf i)
    have hf2 : f i ^ 2 ≤ 1 := by nlinarith [hfi.1, hfi.2]
    have hsq : 0 ≤ (u i - f i / 2) ^ 2 := sq_nonneg _
    have hle : u i * f i - u i ^ 2 ≤ 1 / 4 := by nlinarith
    rw [hident]
    nlinarith
  have hsum : (1 - q) * (∑ i, u i ^ 2 - ∑ i, u i * ∑ j, K i j * u j) ≤
      (Fintype.card H : ℝ) * (q / 4) := by
    calc (1 - q) * (∑ i, u i ^ 2 - ∑ i, u i * ∑ j, K i j * u j)
        = ∑ i, (1 - q) * (u i ^ 2 - u i * ∑ j, K i j * u j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ _i : H, (q / 4) := Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card H : ℝ) * (q / 4) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE_nonneg : 0 ≤ ∑ i, ∑ j, K i j * (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hK.nonneg i j) (sq_nonneg _)
  have hE_bound : (1 - q) * (∑ i, ∑ j, K i j * (u i - u j) ^ 2) ≤
      (Fintype.card H : ℝ) * (q / 2) := by
    rw [dirichlet_form_eq hK u]
    linarith
  nlinarith

private lemma trace_eq_sum (A : Matrix H H ℝ) : A.trace = ∑ i, A i i := rfl

private lemma sum_ite_mem_const (S : Finset H) (c : ℝ) :
    ∑ i : H, (if i ∈ S then c else 0) = (S.card : ℝ) * c := by
  have h : ∑ i : H, (if i ∈ S then c else 0) = ∑ i ∈ S, (if i ∈ S then c else 0) :=
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])).symm
  rw [h]
  have h2 : ∑ i ∈ S, (if i ∈ S then c else 0) = ∑ _i ∈ S, c :=
    Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [h2, Finset.sum_const, nsmul_eq_mul]

private lemma closed_entry_zero (hK : IsDoublyStochastic K) {S : Finset H}
    (hcl : ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) {i j : H} (hi : i ∉ S) (hj : j ∈ S) :
    K i j = 0 := by
  have hcol : ∑ b ∈ S, ∑ a, K a b = (S.card : ℝ) := by
    simp_rw [hK.col]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrow : ∑ b ∈ S, ∑ a ∈ S, K a b = (S.card : ℝ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ a ∈ S, ∑ b ∈ S, K a b = 1 := by
      intro a haS
      rw [Finset.sum_subset (Finset.subset_univ S)]
      · exact hK.row a
      · intro b _ hbS
        by_contra hb0
        exact hbS (hcl a haS b hb0)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsplit : (∑ b ∈ S, ∑ a ∈ S, K a b) + (∑ b ∈ S, ∑ a ∈ Sᶜ, K a b) =
      ∑ b ∈ S, ∑ a, K a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_add_sum_compl S (fun a => K a b)
  have hzero : ∑ b ∈ S, ∑ a ∈ Sᶜ, K a b = 0 := by linarith
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    Finset.sum_nonneg fun a _ => hK.nonneg a b).mp hzero j hj
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hK.nonneg a j).mp houter i
    (Finset.mem_compl.mpr hi)

private lemma K_mulVec_ind (hK : IsDoublyStochastic K) {S : Finset H}
    (hcl : ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) :
    K.mulVec (fun i => if i ∈ S then (1 : ℝ) else 0) =
      fun i => if i ∈ S then (1 : ℝ) else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have h1 : ∀ j, K i j * (if j ∈ S then (1 : ℝ) else 0) = K i j := by
      intro j
      by_cases hj : j ∈ S
      · simp [hj]
      · have h0 : K i j = 0 := by
          by_contra hne
          exact hj (hcl i hi j hne)
        simp [hj, h0]
    simp_rw [h1]
    exact hK.row i
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hj, closed_entry_zero hK hcl hi hj]
    · simp [hj]

private lemma D_mulVec_ind (hK : IsDoublyStochastic K) {S : Finset H}
    (hcl : ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) :
    (1 - (1 - q) • K).mulVec (fun i => if i ∈ S then (1 : ℝ) else 0) =
      q • (fun i => if i ∈ S then (1 : ℝ) else 0) := by
  ext i
  rw [mulVec_D_apply]
  have hKeq : ∑ j, K i j * (if j ∈ S then (1 : ℝ) else 0) = if i ∈ S then 1 else 0 :=
    congr_fun (K_mulVec_ind hK hcl) i
  rw [hKeq, Pi.smul_apply, smul_eq_mul]
  ring

private lemma Dinv_mulVec_ind (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    {S : Finset H} (hcl : ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) :
    (1 - (1 - q) • K)⁻¹.mulVec (fun i => if i ∈ S then (1 : ℝ) else 0) =
      q⁻¹ • (fun i => if i ∈ S then (1 : ℝ) else 0) := by
  set v : H → ℝ := fun i => if i ∈ S then 1 else 0
  have hDv : (1 - (1 - q) • K).mulVec v = q • v := D_mulVec_ind hK hcl
  have h1 : (1 - (1 - q) • K)⁻¹.mulVec ((1 - (1 - q) • K).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, inv_mul_D hK hq hq1, Matrix.one_mulVec]
  rw [hDv, mulVec_smul_eq] at h1
  ext i
  have hi := congr_fun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [← inv_mul_cancel_left₀ (ne_of_gt hq) ((1 - (1 - q) • K)⁻¹.mulVec v i), hi]

private lemma Dinv_accretive (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    (v : H → ℝ) : 0 ≤ ∑ i, v i * ((1 - (1 - q) • K)⁻¹.mulVec v i) := by
  set z := (1 - (1 - q) • K)⁻¹.mulVec v
  have hv : (1 - (1 - q) • K).mulVec z = v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, D_mul_inv hK hq hq1, Matrix.one_mulVec]
  have hsum : ∑ i, v i * z i =
      ∑ i, z i ^ 2 - (1 - q) * ∑ i, z i * ∑ j, K i j * z j := by
    have h1 : ∀ i, v i * z i = z i ^ 2 - (1 - q) * (z i * ∑ j, K i j * z j) := by
      intro i
      rw [← hv, mulVec_D_apply]
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hle := dot_mulVec_le hK z
  have hsq : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  nlinarith

private def projMatrix (F : Finset (Finset H)) : Matrix H H ℝ :=
  Matrix.of fun i j => ∑ S ∈ F, if i ∈ S ∧ j ∈ S then (S.card : ℝ)⁻¹ else 0

private lemma projMatrix_symm (F : Finset (Finset H)) (i j : H) :
    projMatrix F i j = projMatrix F j i := by
  simp only [projMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

private lemma projMatrix_mem {F : Finset (Finset H)}
    (hdisj : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)
    {S : Finset H} (hS : S ∈ F) {i : H} (hi : i ∈ S) (j : H) :
    projMatrix F i j = if j ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  simp only [projMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single S]
  · by_cases hj : j ∈ S <;> simp [hi, hj]
  · intro T hT hTS
    have hiT : i ∉ T := Finset.disjoint_left.mp (hdisj S hS T hT hTS.symm) hi
    simp [hiT]
  · intro h; exact absurd hS h

private lemma projMatrix_not_mem {F : Finset (Finset H)}
    {i : H} (hi : ∀ S ∈ F, i ∉ S) (j : H) :
    projMatrix F i j = 0 := by
  simp only [projMatrix, Matrix.of_apply]
  exact Finset.sum_eq_zero fun S hS => by simp [hi S hS]

private lemma projMatrix_idem {F : Finset (Finset H)}
    (hne : ∀ S ∈ F, S.Nonempty)
    (hdisj : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) :
    projMatrix F * projMatrix F = projMatrix F := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hex : ∃ S ∈ F, i ∈ S
  · obtain ⟨S, hS, hi⟩ := hex
    have hcard : (S.card : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (hne S hS)))
    have hterm : ∀ k, projMatrix F i k * projMatrix F k j =
        if k ∈ S then (S.card : ℝ)⁻¹ * (if j ∈ S then (S.card : ℝ)⁻¹ else 0) else 0 := by
      intro k
      rw [projMatrix_mem hdisj hS hi k]
      by_cases hk : k ∈ S
      · rw [if_pos hk, if_pos hk, projMatrix_mem hdisj hS hk j]
      · rw [if_neg hk, if_neg hk, zero_mul]
    simp_rw [hterm]
    rw [sum_ite_mem_const, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul,
      projMatrix_mem hdisj hS hi j]
  · push_neg at hex
    rw [projMatrix_not_mem hex j]
    exact Finset.sum_eq_zero fun k _ => by rw [projMatrix_not_mem hex k, zero_mul]

private lemma projMatrix_trace {F : Finset (Finset H)} (hne : ∀ S ∈ F, S.Nonempty) :
    (projMatrix F).trace = (F.card : ℝ) := by
  rw [trace_eq_sum]
  simp only [projMatrix, Matrix.of_apply, and_self]
  rw [Finset.sum_comm]
  have hS1 : ∀ S ∈ F, ∑ i : H, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) = 1 := by
    intro S hS
    rw [sum_ite_mem_const]
    exact mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (hne S hS))))
  rw [Finset.sum_congr rfl hS1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma Dinv_mul_projMatrix (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    {F : Finset (Finset H)}
    (hdisj : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)
    (hcl : ∀ S ∈ F, ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) :
    (1 - (1 - q) • K)⁻¹ * projMatrix F = q⁻¹ • projMatrix F := by
  set Dinv := (1 - (1 - q) • K)⁻¹
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hex : ∃ S ∈ F, j ∈ S
  · obtain ⟨S, hS, hj⟩ := hex
    have hcol : (fun k => projMatrix F k j) =
        (S.card : ℝ)⁻¹ • (fun k => if k ∈ S then (1 : ℝ) else 0) := by
      ext k
      rw [projMatrix_symm F k j, projMatrix_mem hdisj hS hj k, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ S <;> simp [hk]
    have hmul : ∑ k, Dinv i k * projMatrix F k j =
        Dinv.mulVec (fun k => projMatrix F k j) i := rfl
    rw [hmul, hcol, mulVec_smul_eq, Pi.smul_apply, smul_eq_mul]
    have hind := congr_fun (Dinv_mulVec_ind hK hq hq1 (hcl S hS)) i
    change Dinv.mulVec (fun k => if k ∈ S then (1 : ℝ) else 0) i = _ at hind
    rw [hind, Pi.smul_apply, smul_eq_mul, projMatrix_symm F i j, projMatrix_mem hdisj hS hj i]
    by_cases hi : i ∈ S <;> simp [hi, mul_comm]
  · push_neg at hex
    rw [projMatrix_symm F i j, projMatrix_not_mem hex i, mul_zero]
    exact Finset.sum_eq_zero fun k _ => by
      rw [projMatrix_symm F k j, projMatrix_not_mem hex k, mul_zero]

private lemma trace_Dinv_mul_symm_idem_nonneg (hK : IsDoublyStochastic K)
    (hq : 0 < q) (hq1 : q ≤ 1) {Q : Matrix H H ℝ}
    (hQsym : ∀ i j, Q i j = Q j i) (hQidem : Q * Q = Q) :
    0 ≤ ((1 - (1 - q) • K)⁻¹ * Q).trace := by
  set Dinv := (1 - (1 - q) • K)⁻¹
  have hDQ_trace : (Dinv * Q).trace =
      ∑ k, ∑ i, Q i k * (Dinv.mulVec (fun j => Q j k) i) := by
    have h1 : Dinv * Q = Dinv * (Q * Q) := by rw [hQidem]
    rw [h1, trace_eq_sum]
    calc ∑ i, (Dinv * (Q * Q)) i i
        = ∑ i, ∑ j, Dinv i j * ∑ k, Q j k * Q k i := by
          simp only [Matrix.mul_apply]
      _ = ∑ i, ∑ j, ∑ k, Q i k * (Dinv i j * Q j k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hQsym k i]
          ring
      _ = ∑ i, ∑ k, ∑ j, Q i k * (Dinv i j * Q j k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, Q i k * (Dinv i j * Q j k) := Finset.sum_comm
      _ = ∑ k, ∑ i, Q i k * (Dinv.mulVec (fun j => Q j k) i) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          rfl
  rw [hDQ_trace]
  exact Finset.sum_nonneg fun k _ => Dinv_accretive hK hq hq1 (fun j => Q j k)

/-- **The number of closed classes.** A closed class is a nonempty set that the walk with the matrix
`K` does not leave. -/
theorem closed_class_count (hK : IsDoublyStochastic K) (hq : 0 < q) (hq1 : q ≤ 1)
    (F : Finset (Finset H)) (hne : ∀ S ∈ F, S.Nonempty)
    (hdisj : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)
    (hcl : ∀ S ∈ F, ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ S) :
    (F.card : ℝ) ≤ q * ((1 - (1 - q) • K)⁻¹).trace := by
  let Dinv : Matrix H H ℝ := (1 - (1 - q) • K)⁻¹
  let P : Matrix H H ℝ := projMatrix F
  let Q : Matrix H H ℝ := 1 - P
  have hQidem : Q * Q = Q := by
    dsimp only [Q, P]
    rw [mul_sub, mul_one, sub_mul, one_mul, projMatrix_idem hne hdisj, sub_self, sub_zero]
  have hQsym : ∀ i j, Q i j = Q j i := by
    intro i j
    simp only [Q, P, Matrix.sub_apply, Matrix.one_apply]
    rw [projMatrix_symm F i j]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hDQ_nonneg : 0 ≤ (Dinv * Q).trace :=
    trace_Dinv_mul_symm_idem_nonneg hK hq hq1 hQsym hQidem
  have htrace_split : Dinv.trace = (Dinv * P).trace + (Dinv * Q).trace := by
    have hsum : Dinv = Dinv * P + Dinv * Q := by
      rw [← mul_add]
      have hPQ : P + Q = 1 := by dsimp only [Q]; abel
      rw [hPQ, mul_one]
    calc Dinv.trace
        = (Dinv * P + Dinv * Q).trace := congrArg (fun M : Matrix H H ℝ => M.trace) hsum
      _ = ∑ i, (Dinv * P + Dinv * Q) i i := trace_eq_sum _
      _ = ∑ i, ((Dinv * P) i i + (Dinv * Q) i i) := by simp only [Matrix.add_apply]
      _ = (∑ i, (Dinv * P) i i) + (∑ i, (Dinv * Q) i i) := Finset.sum_add_distrib
      _ = (Dinv * P).trace + (Dinv * Q).trace := by rw [trace_eq_sum, trace_eq_sum]
  have hDP_trace : (Dinv * P).trace = q⁻¹ * (F.card : ℝ) := by
    rw [show Dinv * P = q⁻¹ • P from Dinv_mul_projMatrix hK hq hq1 hdisj hcl, trace_eq_sum]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← trace_eq_sum, projMatrix_trace hne]
  have hle : q⁻¹ * (F.card : ℝ) ≤ Dinv.trace := by linarith
  calc (F.card : ℝ)
      = q * (q⁻¹ * (F.card : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hq), one_mul]
    _ ≤ q * Dinv.trace := mul_le_mul_of_nonneg_left hle (le_of_lt hq)

end HeisenbergDyson.Blocks
