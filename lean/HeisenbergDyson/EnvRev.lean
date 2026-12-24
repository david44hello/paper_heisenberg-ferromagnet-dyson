-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Env
public import HeisenbergDyson.WeightedRoundEnergy

@[expose] public section

/-!
# Reversed pictures and quiet rounds

The reversed picture has the transposed transition matrices. In a quiet round every layer joins a
fixed pair with a small probability and no exchange is seen; then the square norm of a vector drops
by the weighted Dirichlet form, forward and backward in time.
-/

noncomputable section
open Filter Topology
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson.Env

variable {V : Type} [Fintype V]

/-- The first `n` layers in the opposite order. -/
def rev (E : Env V) (n : ℕ) : Env V where
  a l := E.a (n - 1 - l)
  b l := E.b (n - 1 - l)
  coin l := if l < n then E.coin (n - 1 - l) else false
  p l := if l < n then E.p (n - 1 - l) else 0
  H l := E.H (n - l)
  I := E.I
  ne l := E.ne _
  unit l := by
    split_ifs
    · exact E.unit _
    · exact ⟨le_rfl, zero_le_one⟩
  next l x := by
    by_cases hl : l < n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + (l + 1) := ⟨n - (l + 1), by omega⟩
      rw [ite_eq_left hl, show k + (l + 1) - (l + 1) = k by omega,
        show k + (l + 1) - l = k + 1 by omega, show k + (l + 1) - 1 - l = k by omega]
      change x ∈ E.H k ↔ E.move k x ∈ E.H (k + 1)
      rw [E.mem_next, E.move_move]
    · rw [ite_eq_right hl, show n - (l + 1) = 0 by omega, show n - l = 0 by omega]
      exact Iff.rfl

omit [Fintype V] in
/-- Whether a layer joins two holes is the same before and after the layer. -/
private lemma seen_next (E : Env V) (k : ℕ) :
    (E.a k ∉ E.H (k + 1) ∨ E.b k ∉ E.H (k + 1)) = (E.a k ∉ E.H k ∨ E.b k ∉ E.H k) := by
  rw [E.mem_next, E.mem_next]
  unfold move
  cases E.coin k
  · rfl
  · rw [ite_eq_left rfl, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact propext or_comm

theorem rev_K (E : Env V) {n l : ℕ} (hl : l < n) : (E.rev n).K l = (E.K (n - 1 - l))ᵀ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (l + 1) := ⟨n - (l + 1), by omega⟩
  unfold K
  rw [residualBetween_transpose]
  simp only [rev]
  rw [ite_eq_left hl, ite_eq_left hl, show k + (l + 1) - (l + 1) = k by omega,
    show k + (l + 1) - l = k + 1 by omega, show k + (l + 1) - 1 - l = k by omega, E.seen_next]

theorem rev_T (E : Env V) {n j m : ℕ} (h : j + m ≤ n) :
    (E.rev n).T j m = (E.T (n - j - m) m)ᵀ := by
  induction m with
  | zero => rw [T_zero, T_zero, Matrix.transpose_one]
  | succ m ih =>
    obtain ⟨s, rfl⟩ : ∃ s, n = s + (j + (m + 1)) := ⟨n - (j + (m + 1)), by omega⟩
    have h1 : E.T s 1 = E.K s := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, T_succ, T_zero, Matrix.mul_one, add_zero]
    rw [T_succ, ih (by omega), rev_K E (by omega), ← Matrix.transpose_mul,
      show s + (j + (m + 1)) - j - (m + 1) = s by omega,
      show s + (j + (m + 1)) - j - m = s + 1 by omega,
      show s + (j + (m + 1)) - 1 - (j + m) = s by omega, add_comm m 1, T_add, h1]

theorem rev_pos (E : Env V) {n j m : ℕ} (h : j + m ≤ n) :
    (E.rev n).pos j m = (E.pos (n - j - m) m)⁻¹ := by
  induction m with
  | zero => exact inv_one.symm
  | succ m ih =>
    obtain ⟨s, rfl⟩ : ∃ s, n = s + (j + (m + 1)) := ⟨n - (j + (m + 1)), by omega⟩
    have h1 : (E.rev (s + (j + (m + 1)))).move (j + m) = E.move s := by
      have h0 : s + (j + (m + 1)) - 1 - (j + m) = s := by omega
      have hc : (E.rev (s + (j + (m + 1)))).coin (j + m) = E.coin s := by
        simp only [rev]
        rw [ite_eq_left (by omega), h0]
      unfold move
      rw [hc]
      simp only [rev, h0]
    have h2 : E.pos s (m + 1) = E.pos (s + 1) m * E.move s := by
      ext x
      rw [add_comm m 1, pos_add]
      rfl
    have h3 : (E.move s)⁻¹ = E.move s := by
      rw [inv_eq_iff_mul_eq_one]
      ext x
      exact E.move_move s x
    change (E.rev _).move (j + m) * (E.rev _).pos j m = _
    rw [h1, ih (by omega), show s + (j + (m + 1)) - j - (m + 1) = s by omega,
      show s + (j + (m + 1)) - j - m = s + 1 by omega, h2, mul_inv_rev, h3]

/-- The Dirichlet form of the pairs `(a₀ i, b₀ i)`, `i < Q`, inside `H`, with the weights `w i`. -/
def form (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q : ℕ) (H : Set V) (v : V → ℝ) : ℝ :=
  ∑ i ∈ Finset.range Q, if a₀ i ∈ H ∧ b₀ i ∈ H then w i * (v (a₀ i) - v (b₀ i)) ^ 2 else 0

/-- The `Q` layers after the cut `j` join the pairs `(a₀ i, b₀ i)` at the rates `δ * w i / 2`, and no
exchange is seen. -/
def Quiet (E : Env V) (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q : ℕ) (δ : ℝ) (j : ℕ) : Prop :=
  ∀ i < Q, E.a (j + i) = a₀ i ∧ E.b (j + i) = b₀ i ∧ E.p (j + i) = δ * w i / 2 ∧
    E.coin (j + i) = false

theorem Quiet.holes {E : Env V} {a₀ b₀ : ℕ → V} {w : ℕ → ℝ} {Q : ℕ} {δ : ℝ} {j : ℕ}
    (h : E.Quiet a₀ b₀ w Q δ j) {i : ℕ} (hi : i ≤ Q) : E.H (j + i) = E.H j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    ext x
    rw [← add_assoc, E.mem_next, move, (h i (by omega)).2.2.2]
    rfl

/-- A layer of a quiet round is one step of the weighted sweep. -/
private lemma Quiet.K_eq {E : Env V} {a₀ b₀ : ℕ → V} {w : ℕ → ℝ} {Q : ℕ} {δ : ℝ} {j : ℕ}
    (h : E.Quiet a₀ b₀ w Q δ j) {i : ℕ} (hi : i < Q) :
    E.K (j + i) = residualMatrix (E.H j ∩ E.I) (a₀ i ∉ E.H j ∨ b₀ i ∉ E.H j) false (a₀ i) (b₀ i)
      (δ * w i / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  unfold K
  rw [add_assoc, h.holes hi.le, h.holes hi, residualBetween_same, h1, h2, h3, h4]

/-- The layers of a quiet round are the weighted sweep. -/
private lemma Quiet.sweep_eq {E : Env V} {a₀ b₀ : ℕ → V} {w : ℕ → ℝ} {Q : ℕ} {δ : ℝ} {j : ℕ}
    (h : E.Quiet a₀ b₀ w Q δ j) (v : V → ℝ) {i : ℕ} (hi : i ≤ Q) :
    E.T j i *ᵥ v = (Weighted.weightedSweep (E.H j) (E.H j ∩ E.I) a₀ b₀ w δ i
      (WithLp.toLp 2 v)).ofLp := by
  induction i with
  | zero => rw [T_zero, Matrix.one_mulVec]; rfl
  | succ i ih =>
    rw [T_succ, ← Matrix.mulVec_mulVec, ih (by omega), h.K_eq (by omega)]
    rfl

/-- The loss of square norm in a quiet round, forward in time. -/
private lemma quiet_energy_forward (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q : ℕ)
    (hab : ∀ i < Q, a₀ i ≠ b₀ i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → ∀ (E : Env V) (j : ℕ), E.Quiet a₀ b₀ w Q δ j →
      ∀ v : V → ℝ, (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
        ∑ x, (E.T j Q *ᵥ v) x ^ 2 ≤
          ∑ x, v x ^ 2 - δ * form a₀ b₀ w Q (E.H j) v + ε * δ * ∑ x, v x ^ 2 := by
  filter_upwards [Weighted.weightedSweep_energy a₀ b₀ w Q hab hε] with δ hδ h0 E j hq v hv
  have h := (abs_le.mp (hδ (E.H j) (E.H j ∩ E.I) (WithLp.toLp 2 v) hv)).2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← hq.sweep_eq v le_rfl,
    abs_of_pos h0] at h
  change _ - ∑ x, v x ^ 2 + δ * form a₀ b₀ w Q (E.H j) v ≤ ε * δ * ∑ x, v x ^ 2 at h
  linarith

omit [Fintype V] in
/-- The reversed picture of a quiet round is a quiet round with the reversed list of pairs. -/
lemma Quiet.rev {E : Env V} {a₀ b₀ : ℕ → V} {w : ℕ → ℝ} {Q : ℕ} {δ : ℝ} {j : ℕ}
    (h : E.Quiet a₀ b₀ w Q δ j) :
    (E.rev (j + Q)).Quiet (fun i => a₀ (Q - 1 - i)) (fun i => b₀ (Q - 1 - i))
      (fun i => w (Q - 1 - i)) Q δ 0 := by
  intro i hi
  have h1 := h (Q - 1 - i) (by omega)
  simp only [Env.rev, zero_add]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show j + Q - 1 - i = j + (Q - 1 - i) by omega]
  exact h1

omit [Fintype V] in
/-- The Dirichlet form does not depend on the order of the pairs. -/
private lemma form_reverse (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q : ℕ) (H : Set V) (v : V → ℝ) :
    form (fun i => a₀ (Q - 1 - i)) (fun i => b₀ (Q - 1 - i)) (fun i => w (Q - 1 - i)) Q H v =
      form a₀ b₀ w Q H v :=
  Finset.sum_range_reflect
    (fun i => if a₀ i ∈ H ∧ b₀ i ∈ H then w i * (v (a₀ i) - v (b₀ i)) ^ 2 else 0) Q

/-- **The loss of square norm in a quiet round**, in both directions of time. -/
theorem quiet_energy (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q : ℕ) (hab : ∀ i < Q, a₀ i ≠ b₀ i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → ∀ (E : Env V) (j : ℕ), E.Quiet a₀ b₀ w Q δ j →
      ∀ v : V → ℝ, (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
        (∑ x, (E.T j Q *ᵥ v) x ^ 2 ≤
          ∑ x, v x ^ 2 - δ * form a₀ b₀ w Q (E.H j) v + ε * δ * ∑ x, v x ^ 2) ∧
        (∑ x, ((E.T j Q)ᵀ *ᵥ v) x ^ 2 ≤
          ∑ x, v x ^ 2 - δ * form a₀ b₀ w Q (E.H j) v + ε * δ * ∑ x, v x ^ 2) := by
  filter_upwards [quiet_energy_forward a₀ b₀ w Q hab hε,
    quiet_energy_forward (fun i => a₀ (Q - 1 - i)) (fun i => b₀ (Q - 1 - i))
      (fun i => w (Q - 1 - i)) Q (fun i hi => hab _ (by omega)) hε] with δ h1 h2 h0 E j hq v hv
  refine ⟨h1 h0 E j hq v hv, ?_⟩
  have hH : (E.rev (j + Q)).H 0 = E.H j := hq.holes le_rfl
  have hT : (E.rev (j + Q)).T 0 Q = (E.T j Q)ᵀ := by
    rw [rev_T E (by omega), show j + Q - 0 - Q = j by omega]
  have h := h2 h0 (E.rev (j + Q)) 0 hq.rev v (by rw [hH]; exact hv)
  rwa [hH, hT, form_reverse] at h

end HeisenbergDyson.Env
