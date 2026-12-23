-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusFrame
public import OAI.MathematicalPhysics.Heisenberg.TwoEndedReturns

@[expose] public section

/-!
# The expected number of returns for a walk that is killed once in a period

If every slot meets an absorbing slot once in a period, with the probability `θ`, then the energy of a
full period is at least `θ / 2` times the square norm. This absorbs an error that is linear in the
norm.
-/

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open Matrix

namespace HeisenbergDyson.Torus
open OAI OAI.Heisenberg OAI.Heisenberg.Serial OAI.Heisenberg.Schedule OAI.Heisenberg.Hitting
  OAI.Heisenberg.MeshPair OAI.Heisenberg.Cycle OAI.Heisenberg.Exposure

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma mulVec_sq_sum_le (A : Matrix V V ℝ)
    (hA : Heisenberg.MatrixContraction.DoublySubstochastic A) (u : V → ℝ) :
    ∑ i, (A *ᵥ u) i ^ 2 ≤ ∑ j, u j ^ 2 := by
  rcases hA with ⟨hnonneg, hrow, hcol⟩
  have hpt : ∀ i, (A *ᵥ u) i ^ 2 ≤ ∑ j, A i j * u j ^ 2 := by
    intro i
    have h0 : 0 ≤ ∑ j : V, ∑ k : V, A i j * A i k * (u j - u k) ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hnonneg i j) (hnonneg i k)) (sq_nonneg _)
    have hexp : ∑ j : V, ∑ k : V, A i j * A i k * (u j - u k) ^ 2 =
        2 * (∑ j, A i j) * (∑ j, A i j * u j ^ 2) - 2 * (∑ j, A i j * u j) ^ 2 := by
      have h1 : ∀ j k : V, A i j * A i k * (u j - u k) ^ 2 =
          (A i j * u j ^ 2) * A i k + A i j * (A i k * u k ^ 2) -
            2 * ((A i j * u j) * (A i k * u k)) := fun j k => by ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hcs : (∑ j, A i j * u j) ^ 2 ≤ (∑ j, A i j) * (∑ j, A i j * u j ^ 2) := by linarith
    have hnn : 0 ≤ ∑ j, A i j * u j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg i j) (sq_nonneg _)
    have h1 : (∑ j, A i j) * (∑ j, A i j * u j ^ 2) ≤ 1 * (∑ j, A i j * u j ^ 2) :=
      mul_le_mul_of_nonneg_right (hrow i) hnn
    change (∑ j, A i j * u j) ^ 2 ≤ _
    linarith
  calc ∑ i, (A *ᵥ u) i ^ 2
      ≤ ∑ i, ∑ j, A i j * u j ^ 2 := Finset.sum_le_sum fun i _ => hpt i
    _ = ∑ j, ∑ i, A i j * u j ^ 2 := Finset.sum_comm
    _ = ∑ j, (∑ i, A i j) * u j ^ 2 := by simp only [← Finset.sum_mul]
    _ ≤ ∑ j, 1 * u j ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = ∑ j, u j ^ 2 := by simp

private lemma switch_layer_bound (N : ℕ) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (P : Set (Fin (N + 1) × V)) (I : Set V) (hP : ∀ z, z.2 ∉ I → z ∈ P)
    (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) (c : Fin (N + 1) → Bool)
    (j : Fin (N + 1)) (ei gi : V) (hei : ei ∈ I) (hgi : gi ∉ I)
    (haj : a j = ei) (hbj : b j = gi) (hpj : p j = θ) (v' v : V) :
    exposedStep (finRotate (N + 1)) a b c P I p j v' v ≤
      if v' = v ∧ v ∈ I then (if v = ei then 1 - θ else 1) else 0 := by
  let s := finRotate (N + 1)
  let τ : Fin (N + 1) → Equiv.Perm V := fun k => Equiv.swap (a k) (b k)
  let D := holeCut s τ c P j ∩ I
  let E := holeCut s τ c P (s j) ∩ I
  let rev := layerRevealed τ (MissingSet (layerHistory s τ c) P) j
  change residualBetween D E rev (c j) (a j) (b j) (p j) v' v ≤ _
  have hk_zero : ∀ σ : Equiv.Perm V, v ∉ D → killedBetween D E σ v' v = 0 := by
    intro σ hvD
    simp [killedBetween, hvD]
  have hres_zero : v ∉ D → residualBetween D E rev (c j) (a j) (b j) (p j) v' v = 0 := by
    intro hvD
    unfold residualBetween
    by_cases hr : rev
    · rw [if_pos hr]; exact hk_zero _ hvD
    · rw [if_neg hr]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hk_zero _ hvD, mul_zero,
        add_zero]
  by_cases hvI : v ∈ I
  · by_cases hve : v = ei
    · by_cases hvD : v ∈ D
      · have ha_not_miss : (j, a j) ∉ MissingSet (layerHistory s τ c) P := by
          have h1 : v ∈ holeCut s τ c P j := hvD.1
          simpa only [holeCut, Set.mem_setOf_eq, haj, hve] using h1
        have hb_pin : (j, b j) ∈ P := hP (j, b j) (by simpa only [hbj] using hgi)
        have hb_not_miss : (j, b j) ∉ MissingSet (layerHistory s τ c) P :=
          fun h => Set.disjoint_left.mp (missing_disjoint_pins _ P) h hb_pin
        have hab : a j ≠ b j := by
          rw [haj, hbj]; exact fun h => hgi (h ▸ hei)
        have hnotrev : ¬ rev := by
          change ¬ layerRevealed (fun k => Equiv.swap (a k) (b k))
            (MissingSet (layerHistory s τ c) P) j
          rw [layerRevealed_swap a b _ j hab]
          rintro (h | h)
          · exact ha_not_miss h
          · exact hb_not_miss h
        unfold residualBetween
        rw [if_neg hnotrev, hpj]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hswap0 : killedBetween D E (Equiv.swap (a j) (b j)) v' v = 0 := by
          unfold killedBetween
          rw [if_neg]
          rintro ⟨_, hv'E, hv'eq⟩
          have hswv : Equiv.swap (a j) (b j) v = gi := by
            rw [hve, ← haj, Equiv.swap_apply_left, hbj]
          exact hgi (hswv ▸ hv'eq ▸ hv'E.2)
        rw [hswap0, mul_zero, add_zero]
        by_cases hvv : v' = v
        · rw [if_pos ⟨hvv, hvI⟩, if_pos hve]
          have hk1 : killedBetween D E 1 v' v ≤ 1 := by
            unfold killedBetween; split_ifs <;> norm_num
          nlinarith
        · rw [if_neg (fun h => hvv h.1)]
          have hk0 : killedBetween D E 1 v' v = 0 := by
            unfold killedBetween
            rw [if_neg]
            rintro ⟨_, _, hv'eq⟩
            exact hvv hv'eq
          rw [hk0, mul_zero]
      · rw [hres_zero hvD]
        split_ifs <;> linarith
    · have hvne_a : v ≠ a j := by rw [haj]; exact hve
      have hvne_b : v ≠ b j := by rw [hbj]; exact fun h => hgi (h ▸ hvI)
      have hfix : Equiv.swap (a j) (b j) v = v :=
        Equiv.swap_apply_of_ne_of_ne hvne_a hvne_b
      have hk_le : ∀ σ : Equiv.Perm V, σ v = v →
          killedBetween D E σ v' v ≤ if v' = v then 1 else 0 := by
        intro σ hσ
        unfold killedBetween
        rw [hσ]
        by_cases hvv : v' = v
        · rw [if_pos hvv]; split_ifs <;> norm_num
        · rw [if_neg hvv, if_neg (fun h => hvv h.2.2)]
      have hgoal : residualBetween D E rev (c j) (a j) (b j) (p j) v' v ≤
          if v' = v then 1 else 0 := by
        unfold residualBetween
        by_cases hr : rev
        · rw [if_pos hr]
          exact hk_le _ (by cases c j <;> simp [hfix])
        · rw [if_neg hr, hpj]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have h1 := hk_le 1 rfl
          have h2 := hk_le (Equiv.swap (a j) (b j)) hfix
          have h1' := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - θ)
          have h2' := mul_le_mul_of_nonneg_left h2 hθ.1
          have hsum : (1 - θ) * (if v' = v then 1 else 0) + θ * (if v' = v then 1 else 0) =
              if v' = v then 1 else 0 := by ring
          linarith
      by_cases hvv : v' = v
      · rw [if_pos ⟨hvv, hvI⟩, if_neg hve]
        simpa only [if_pos hvv] using hgoal
      · rw [if_neg (fun h => hvv h.1)]
        simpa only [if_neg hvv] using hgoal
  · have hvD : v ∉ D := fun h => hvI h.2
    rw [hres_zero hvD, if_neg (fun h => hvI h.2)]

private lemma prefixMatrix_switch_bound
    (M : ℕ → Matrix V V ℝ) (I : Set V) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (e' : ℕ → V) (m : ℕ) (hm : 0 < m)
    (hnonneg : ∀ r < m, ∀ v' v, 0 ≤ M r v' v)
    (hle : ∀ r < m, ∀ v' v,
      M r v' v ≤ if v' = v ∧ v ∈ I then (if v = e' r then 1 - θ else 1) else 0) :
    ∀ v' v, 0 ≤ prefixMatrix M m v' v ∧
      prefixMatrix M m v' v ≤
        if v' = v ∧ v ∈ I then (if ∃ r < m, e' r = v then 1 - θ else 1) else 0 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro v' v
      simp only [prefixMatrix, Matrix.mul_one]
      refine ⟨hnonneg 0 (by omega) v' v, ?_⟩
      have hex : (∃ r < 1, e' r = v) ↔ v = e' 0 := by
        constructor
        · rintro ⟨r, hr, hrv⟩
          have hr0 : r = 0 := by omega
          subst hr0; exact hrv.symm
        · intro h; exact ⟨0, by omega, h.symm⟩
      simpa only [hex] using hle 0 (by omega) v' v
    | succ k' =>
      have hprev := ih (by omega) (fun r hr => hnonneg r (by omega)) (fun r hr => hle r (by omega))
      intro v' v
      have hmul : prefixMatrix M (k' + 2) v' v =
          ∑ w, M (k' + 1) v' w * prefixMatrix M (k' + 1) w v := by
        change (M (k' + 1) * prefixMatrix M (k' + 1)) v' v = _
        rw [Matrix.mul_apply]
      rw [hmul]
      refine ⟨Finset.sum_nonneg fun w _ =>
        mul_nonneg (hnonneg (k' + 1) (by omega) v' w) (hprev w v).1, ?_⟩
      by_cases hvv : v' = v ∧ v ∈ I
      · rcases hvv with ⟨rfl, hvI⟩
        have hterm : ∀ w, M (k' + 1) v' w * prefixMatrix M (k' + 1) w v' ≤
            if w = v' then (if v' = e' (k' + 1) then 1 - θ else 1) *
              (if ∃ r < k' + 1, e' r = v' then 1 - θ else 1) else 0 := by
          intro w
          have h1 := hle (k' + 1) (by omega) v' w
          have h2 := (hprev w v').2
          by_cases hwv : w = v'
          · rw [hwv] at h1 h2 ⊢
            have hcond : v' = v' ∧ v' ∈ I := ⟨rfl, hvI⟩
            rw [if_pos hcond] at h1 h2
            rw [if_pos (rfl : v' = v')]
            exact mul_le_mul h1 h2 (hprev v' v').1 (by split_ifs <;> linarith)
          · have h20 : prefixMatrix M (k' + 1) w v' = 0 :=
              le_antisymm (by simpa [hwv] using h2) (hprev w v').1
            simp [hwv, h20]
        calc ∑ w, M (k' + 1) v' w * prefixMatrix M (k' + 1) w v'
            ≤ ∑ w, if w = v' then (if v' = e' (k' + 1) then 1 - θ else 1) *
                (if ∃ r < k' + 1, e' r = v' then 1 - θ else 1) else 0 :=
              Finset.sum_le_sum fun w _ => hterm w
          _ = (if v' = e' (k' + 1) then 1 - θ else 1) *
                (if ∃ r < k' + 1, e' r = v' then 1 - θ else 1) := by simp
          _ ≤ if v' = v' ∧ v' ∈ I then (if ∃ r < k' + 1 + 1, e' r = v' then 1 - θ else 1) else 0 := by
              have hcond : v' = v' ∧ v' ∈ I := ⟨rfl, hvI⟩
              rw [if_pos hcond]
              by_cases hlast : v' = e' (k' + 1)
              · have hex : ∃ r < k' + 1 + 1, e' r = v' := ⟨k' + 1, by omega, hlast.symm⟩
                rw [if_pos hlast, if_pos hex]
                split_ifs <;> nlinarith
              · have hex : (∃ r < k' + 1 + 1, e' r = v') ↔ (∃ r < k' + 1, e' r = v') := by
                  constructor
                  · rintro ⟨r, hr, hrv⟩
                    by_cases hr' : r = k' + 1
                    · rw [hr'] at hrv; exact absurd hrv.symm hlast
                    · exact ⟨r, by omega, hrv⟩
                  · rintro ⟨r, hr, hrv⟩; exact ⟨r, by omega, hrv⟩
                by_cases hprev_ex : ∃ r < k' + 1, e' r = v'
                · rw [if_neg hlast, one_mul, if_pos hprev_ex, if_pos (hex.mpr hprev_ex)]
                · rw [if_neg hlast, one_mul, if_neg hprev_ex, if_neg (mt hex.mp hprev_ex)]
      · rw [if_neg hvv]
        have hzero : ∀ w, M (k' + 1) v' w * prefixMatrix M (k' + 1) w v = 0 := by
          intro w
          by_cases h1 : v' = w ∧ w ∈ I
          · have h2 : ¬ (w = v ∧ v ∈ I) := fun h => hvv ⟨h1.1.trans h.1, h.2⟩
            have hp0 : prefixMatrix M (k' + 1) w v = 0 :=
              le_antisymm (by simpa [h2] using (hprev w v).2) (hprev w v).1
            rw [hp0, mul_zero]
          · have hm0 : M (k' + 1) v' w = 0 :=
              le_antisymm (by simpa [h1] using hle (k' + 1) (by omega) v' w)
                (hnonneg (k' + 1) (by omega) v' w)
            rw [hm0, zero_mul]
        simp [hzero]

private lemma energy_ge_of_abs_bound (U : Matrix V V ℝ)
    (hU : ∀ i j, 0 ≤ U i j) (θ : ℝ) (f : V → ℝ)
    (hbound : ∑ i, |f i| * (U *ᵥ (fun j => |f j|)) i ≤ (1 - θ / 2) * ∑ i, |f i| ^ 2) :
    θ / 2 * ∑ j, f j ^ 2 ≤ energy U f := by
  have heq : energy U f = ∑ i, f i ^ 2 - ∑ i, f i * (U *ᵥ f) i := by
    simp only [energy, Matrix.mulVec, dotProduct, mul_sub, sq, Finset.sum_sub_distrib]
  have hsq : ∑ i, |f i| ^ 2 = ∑ i, f i ^ 2 := by
    simp only [sq_abs]
  have hle : ∑ i, f i * (U *ᵥ f) i ≤ ∑ i, |f i| * (U *ᵥ (fun j => |f j|)) i := by
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc f i * (U i j * f j)
        ≤ |f i * (U i j * f j)| := le_abs_self _
      _ = |f i| * (U i j * |f j|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hU i j)]
  rw [hsq] at hbound
  have h1 : (1 - θ / 2) * ∑ i, f i ^ 2 = ∑ i, f i ^ 2 - θ / 2 * ∑ i, f i ^ 2 := by ring
  linarith

private lemma prefixMatrix_caseA
    (M : ℕ → Matrix V V ℝ) (N n i₀ : ℕ) (I : Set V) (θ : ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hn : 0 < n) (hi₀ : i₀ + n ≤ N + 1)
    (hM : ∀ j < N + 1, Heisenberg.MatrixContraction.DoublySubstochastic (M j))
    (e : Fin n → V) (he : ∀ v ∈ I, ∃ i : Fin n, e i = v)
    (hsw : ∀ (r : ℕ) (hr : r < n) (v' v : V),
      M (i₀ + r) v' v ≤ if v' = v ∧ v ∈ I then (if v = e ⟨r, hr⟩ then 1 - θ else 1) else 0)
    (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ i, h i * (prefixMatrix M (N + 1) *ᵥ h) i ≤ (1 - θ / 2) * ∑ i, h i ^ 2 := by
  let Y := prefixMatrix M i₀
  let S := prefixMatrix (fun r => M (i₀ + r)) n
  let X := prefixMatrix (fun r => M (i₀ + n + r)) (N + 1 - (i₀ + n))
  have hsplit : prefixMatrix M (N + 1) = X * (S * Y) := by
    have hN : N + 1 = (i₀ + n) + (N + 1 - (i₀ + n)) := by omega
    conv_lhs => rw [hN]
    rw [prefix_add, prefix_add]
  have hY : Heisenberg.MatrixContraction.DoublySubstochastic Y :=
    prefix_substochastic M i₀ (fun j hj => hM j (by omega))
  have hX : Heisenberg.MatrixContraction.DoublySubstochastic X :=
    prefix_substochastic (fun r => M (i₀ + n + r)) (N + 1 - (i₀ + n))
      (fun j hj => hM (i₀ + n + j) (by omega))
  let e' : ℕ → V := fun r => if hr : r < n then e ⟨r, hr⟩ else e ⟨0, hn⟩
  have hS := prefixMatrix_switch_bound (fun r => M (i₀ + r)) I θ hθ e' n hn
    (fun r hr v' v => (hM (i₀ + r) (by omega)).nonneg v' v)
    (fun r hr v' v => by simpa only [e', dif_pos hr] using hsw r hr v' v)
  have hS_le : ∀ v' v, S v' v ≤ if v' = v ∧ v ∈ I then 1 - θ else 0 := by
    intro v' v
    have h1 := (hS v' v).2
    by_cases hv : v' = v ∧ v ∈ I
    · obtain ⟨i, hi⟩ := he v hv.2
      have hex : ∃ r < n, e' r = v := ⟨i.val, i.isLt, by simp [e', i.isLt, hi]⟩
      simpa [hv, hex] using h1
    · simpa [hv] using h1
  let u := Y *ᵥ h
  have hu : ∀ v, 0 ≤ u v := fun v =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hY.nonneg v k) (hh k)
  have hSu : ∀ v', (S *ᵥ u) v' ≤ (1 - θ) * u v' := by
    intro v'
    calc (S *ᵥ u) v' = ∑ v, S v' v * u v := rfl
      _ ≤ ∑ v, (if v' = v ∧ v ∈ I then 1 - θ else 0) * u v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hS_le v' v) (hu v)
      _ ≤ ∑ v, if v = v' then (1 - θ) * u v' else 0 := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hvv : v = v'
          · subst hvv
            by_cases hvI : v ∈ I
            · simp [hvI]
            · simp [hvI]; exact mul_nonneg (by linarith) (hu v)
          · have hvv' : v' ≠ v := Ne.symm hvv
            simp [hvv, hvv']
      _ = (1 - θ) * u v' := by simp
  let w := X *ᵥ u
  have hXSu : ∀ i, (prefixMatrix M (N + 1) *ᵥ h) i ≤ (1 - θ) * w i := by
    intro i
    rw [hsplit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc (X *ᵥ (S *ᵥ u)) i = ∑ j, X i j * (S *ᵥ u) j := rfl
      _ ≤ ∑ j, X i j * ((1 - θ) * u j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hSu j) (hX.nonneg i j)
      _ = (1 - θ) * w i := by
          simp only [w, Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
  have hw_norm : ∑ i, w i ^ 2 ≤ ∑ i, h i ^ 2 :=
    (mulVec_sq_sum_le X hX u).trans (mulVec_sq_sum_le Y hY h)
  have hhw : ∑ i, h i * w i ≤ ∑ i, h i ^ 2 := by
    have h1 : ∑ i, h i * w i ≤ ∑ i, (h i ^ 2 + w i ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (h i - w i)]
    have h2 : ∑ i, (h i ^ 2 + w i ^ 2) / 2 = (∑ i, h i ^ 2 + ∑ i, w i ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have hsum : ∑ i, h i * (prefixMatrix M (N + 1) *ᵥ h) i ≤ (1 - θ) * ∑ i, h i ^ 2 := by
    calc ∑ i, h i * (prefixMatrix M (N + 1) *ᵥ h) i
        ≤ ∑ i, h i * ((1 - θ) * w i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hXSu i) (hh i)
      _ = (1 - θ) * ∑ i, h i * w i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ (1 - θ) * ∑ i, h i ^ 2 :=
          mul_le_mul_of_nonneg_left hhw (by linarith)
  have hsq_nn : 0 ≤ ∑ i, h i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

private lemma prefixMatrix_caseB
    (M : ℕ → Matrix V V ℝ) (N n c' : ℕ) (I : Set V) (θ : ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hc0 : 0 < c') (hcn : c' < n) (hnN : n ≤ N + 1)
    (hM : ∀ j < N + 1, Heisenberg.MatrixContraction.DoublySubstochastic (M j))
    (e : Fin n → V) (he : ∀ v ∈ I, ∃ i : Fin n, e i = v)
    (hsw1 : ∀ (r : ℕ) (hr : r < n - c') (v' v : V),
      M r v' v ≤ if v' = v ∧ v ∈ I then (if v = e ⟨c' + r, by omega⟩ then 1 - θ else 1) else 0)
    (hsw2 : ∀ (r : ℕ) (hr : r < c') (v' v : V),
      M (N + 1 - c' + r) v' v ≤ if v' = v ∧ v ∈ I then (if v = e ⟨r, by omega⟩ then 1 - θ else 1) else 0)
    (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ i, h i * (prefixMatrix M (N + 1) *ᵥ h) i ≤ (1 - θ / 2) * ∑ i, h i ^ 2 := by
  let m₁ := n - c'
  let L := N + 1 - n
  let S₁ := prefixMatrix M m₁
  let X := prefixMatrix (fun r => M (m₁ + r)) L
  let S₂ := prefixMatrix (fun r => M (N + 1 - c' + r)) c'
  have hsplit : prefixMatrix M (N + 1) = S₂ * (X * S₁) := by
    have hN : N + 1 = (m₁ + L) + c' := by omega
    have hmL : m₁ + L = N + 1 - c' := by omega
    conv_lhs => rw [hN]
    rw [prefix_add, prefix_add]
    simp only [S₂, X, S₁, hmL]
  have hX : Heisenberg.MatrixContraction.DoublySubstochastic X :=
    prefix_substochastic (fun r => M (m₁ + r)) L (fun j hj => hM (m₁ + j) (by omega))
  let e'₁ : ℕ → V := fun r => if hr : r < m₁ then e ⟨c' + r, by omega⟩ else e ⟨0, by omega⟩
  let e'₂ : ℕ → V := fun r => if hr : r < c' then e ⟨r, by omega⟩ else e ⟨0, by omega⟩
  have hS₁ := prefixMatrix_switch_bound M I θ hθ e'₁ m₁ (by omega)
    (fun r hr v' v => (hM r (by omega)).nonneg v' v)
    (fun r hr v' v => by simpa only [e'₁, dif_pos hr] using hsw1 r hr v' v)
  have hS₂ := prefixMatrix_switch_bound (fun r => M (N + 1 - c' + r)) I θ hθ e'₂ c' hc0
    (fun r hr v' v => (hM (N + 1 - c' + r) (by omega)).nonneg v' v)
    (fun r hr v' v => by simpa only [e'₂, dif_pos hr] using hsw2 r hr v' v)
  let u := S₁ *ᵥ h
  let w := S₂ᵀ *ᵥ h
  let z := X *ᵥ u
  have hinner : ∑ i, h i * (prefixMatrix M (N + 1) *ᵥ h) i = ∑ k, w k * z k := by
    rw [hsplit]
    have h1 : ∀ i, ((S₂ * (X * S₁)) *ᵥ h) i = (S₂ *ᵥ z) i := by
      intro i; simp only [z, u, ← Matrix.mulVec_mulVec]
    simp_rw [h1]
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro i _
    ring
  have hAM : ∑ k, w k * z k ≤ (∑ k, w k ^ 2 + ∑ k, u k ^ 2) / 2 := by
    have h1 : ∑ k, w k * z k ≤ ∑ k, (w k ^ 2 + z k ^ 2) / 2 :=
      Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (w k - z k)]
    have h2 : ∑ k, (w k ^ 2 + z k ^ 2) / 2 = (∑ k, w k ^ 2 + ∑ k, z k ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h3 : ∑ k, z k ^ 2 ≤ ∑ k, u k ^ 2 := mulVec_sq_sum_le X hX u
    linarith
  let d₁ : V → ℝ := fun v => if ∃ r < m₁, e'₁ r = v then 1 - θ else 1
  let d₂ : V → ℝ := fun v => if ∃ r < c', e'₂ r = v then 1 - θ else 1
  have hd₁ : ∀ v, 0 ≤ d₁ v ∧ d₁ v ≤ 1 := fun v => by
    dsimp only [d₁]; split_ifs <;> constructor <;> linarith
  have hd₂ : ∀ v, 0 ≤ d₂ v ∧ d₂ v ≤ 1 := fun v => by
    dsimp only [d₂]; split_ifs <;> constructor <;> linarith
  have hu_nn : ∀ k, 0 ≤ u k := fun k =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hS₁ k v).1 (hh v)
  have hw_nn : ∀ k, 0 ≤ w k := fun k =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hS₂ v k).1 (hh v)
  have hu_le : ∀ k, u k ≤ if k ∈ I then d₁ k * h k else 0 := by
    intro k
    calc u k = ∑ v, S₁ k v * h v := rfl
      _ ≤ ∑ v, (if k = v ∧ v ∈ I then d₁ v else 0) * h v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hS₁ k v).2 (hh v)
      _ = ∑ v, if v = k then (if k ∈ I then d₁ k * h k else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hvk : v = k
          · subst hvk; by_cases hvI : v ∈ I <;> simp [hvI]
          · have hkv : k ≠ v := Ne.symm hvk; simp [hvk, hkv]
      _ = if k ∈ I then d₁ k * h k else 0 := by simp
  have hw_le : ∀ k, w k ≤ if k ∈ I then d₂ k * h k else 0 := by
    intro k
    calc w k = ∑ v, S₂ v k * h v := rfl
      _ ≤ ∑ v, (if v = k ∧ k ∈ I then d₂ k else 0) * h v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hS₂ v k).2 (hh v)
      _ = ∑ v, if v = k then (if k ∈ I then d₂ k * h k else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hvk : v = k
          · subst hvk; by_cases hvI : v ∈ I <;> simp [hvI]
          · simp [hvk]
      _ = if k ∈ I then d₂ k * h k else 0 := by simp
  have hpt : ∀ k, (w k ^ 2 + u k ^ 2) / 2 ≤ (1 - θ / 2) * h k ^ 2 := by
    intro k
    by_cases hkI : k ∈ I
    · have hu1 : u k ≤ d₁ k * h k := by simpa [hkI] using hu_le k
      have hw1 : w k ≤ d₂ k * h k := by simpa [hkI] using hw_le k
      have hu2 : u k ^ 2 ≤ d₁ k ^ 2 * h k ^ 2 := by
        have := mul_le_mul hu1 hu1 (hu_nn k) (mul_nonneg (hd₁ k).1 (hh k))
        nlinarith
      have hw2 : w k ^ 2 ≤ d₂ k ^ 2 * h k ^ 2 := by
        have := mul_le_mul hw1 hw1 (hw_nn k) (mul_nonneg (hd₂ k).1 (hh k))
        nlinarith
      obtain ⟨i, hi⟩ := he k hkI
      have hd_sum : (d₂ k ^ 2 + d₁ k ^ 2) / 2 ≤ 1 - θ / 2 := by
        by_cases hic : i.val < c'
        · have hd2eq : d₂ k = 1 - θ := by
            have hex : ∃ r < c', e'₂ r = k := ⟨i.val, hic, by simp [e'₂, hic, hi]⟩
            simp [d₂, hex]
          rw [hd2eq]
          have := (hd₁ k).1
          have := (hd₁ k).2
          nlinarith
        · have hd1eq : d₁ k = 1 - θ := by
            have hr : i.val - c' < m₁ := by omega
            have heq : (⟨c' + (i.val - c'), by omega⟩ : Fin n) = i := by
              apply Fin.ext; dsimp; omega
            have hex : ∃ r < m₁, e'₁ r = k := ⟨i.val - c', hr, by simp [e'₁, hr, heq, hi]⟩
            simp [d₁, hex]
          rw [hd1eq]
          have := (hd₂ k).1
          have := (hd₂ k).2
          nlinarith
      have hsq_nn : 0 ≤ h k ^ 2 := sq_nonneg _
      nlinarith
    · have hu0 : u k = 0 := le_antisymm (by simpa [hkI] using hu_le k) (hu_nn k)
      have hw0 : w k = 0 := le_antisymm (by simpa [hkI] using hw_le k) (hw_nn k)
      rw [hu0, hw0]
      have hsq_nn : 0 ≤ h k ^ 2 := sq_nonneg _
      nlinarith
  rw [hinner]
  calc ∑ k, w k * z k
      ≤ (∑ k, w k ^ 2 + ∑ k, u k ^ 2) / 2 := hAM
    _ = ∑ k, (w k ^ 2 + u k ^ 2) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ∑ k, (1 - θ / 2) * h k ^ 2 := Finset.sum_le_sum fun k _ => hpt k
    _ = (1 - θ / 2) * ∑ k, h k ^ 2 := by rw [Finset.mul_sum]

/-- **The energy of a full period** that contains a block of switches. -/
theorem switch_energy (N : ℕ) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (P : Set (Fin (N + 1) × V)) (I : Set V)
    (hP : ∀ z, z.2 ∉ I → z ∈ P) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) (hsw : Switches I N a b p θ)
    (t : Fin (N + 1)) (c : Fin (N + 1) → Bool) (f : V → ℝ)
    (hf : ∀ j, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t ∩ I →
      f j = 0) :
    θ / 2 * ∑ j, f j ^ 2 ≤
      energy (product (N + 1) fun i => exposedStep (finRotate (N + 1)) a b c P I p (run t i)) f := by
  obtain ⟨n, t₀, e, g, htn, huniq, heg, hlayer⟩ := hsw
  by_cases hn0 : n = 0
  · subst hn0
    have hf0 : ∀ j, f j = 0 := fun j => hf j fun h => by
      obtain ⟨i, -, -⟩ := huniq j h.2
      exact Fin.elim0 i
    simp [energy, hf0]
  · have hn : 0 < n := by omega
    let s := finRotate (N + 1)
    let M : ℕ → Matrix V V ℝ := fun j => exposedStep s a b c P I p (run t j)
    rw [← prefix_product M (N + 1)]
    have hM : ∀ j < N + 1, Heisenberg.MatrixContraction.DoublySubstochastic (M j) := fun j _ =>
      exposedStep_substochastic s a b c P I p hp _
    apply energy_ge_of_abs_bound (prefixMatrix M (N + 1))
      (prefix_substochastic M (N + 1) hM).nonneg θ f
    have ht := t.isLt
    have he : ∀ v ∈ I, ∃ i : Fin n, e i = v := fun v hv =>
      let ⟨i, hi, _⟩ := huniq v hv; ⟨i, hi⟩
    have hh : ∀ v, 0 ≤ |f v| := fun v => abs_nonneg _
    by_cases h1 : t.val ≤ t₀
    · apply prefixMatrix_caseA M N n (t₀ - t.val) I θ hθ hn (by omega) hM e he ?_ (fun j => |f j|) hh
      intro r hr v' v
      let j := run t (t₀ - t.val + r)
      have hj : j.val = t₀ + r := by
        simp only [j, run_val]
        rw [show t.val + (t₀ - t.val + r) = t₀ + r by omega, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨haj, hbj, hpj⟩ := hlayer ⟨r, hr⟩ j hj
      exact switch_layer_bound N a b p P I hP θ hθ c j (e ⟨r, hr⟩) (g ⟨r, hr⟩)
        (heg _).1 (heg _).2 haj hbj hpj v' v
    · by_cases h2 : t₀ + n ≤ t.val
      · apply prefixMatrix_caseA M N n (t₀ + (N + 1) - t.val) I θ hθ hn (by omega)
          hM e he ?_ (fun j => |f j|) hh
        intro r hr v' v
        let j := run t (t₀ + (N + 1) - t.val + r)
        have hj : j.val = t₀ + r := by
          simp only [j, run_val]
          rw [show t.val + (t₀ + (N + 1) - t.val + r) = (t₀ + r) + (N + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨haj, hbj, hpj⟩ := hlayer ⟨r, hr⟩ j hj
        exact switch_layer_bound N a b p P I hP θ hθ c j (e ⟨r, hr⟩) (g ⟨r, hr⟩)
          (heg _).1 (heg _).2 haj hbj hpj v' v
      · let c' := t.val - t₀
        apply prefixMatrix_caseB M N n c' I θ hθ (by omega) (by omega) (by omega)
          hM e he ?_ ?_ (fun j => |f j|) hh
        · intro r hr v' v
          let j := run t r
          have hj : j.val = t₀ + (c' + r) := by
            simp only [j, run_val]
            rw [show t.val + r = t₀ + (c' + r) by omega, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨haj, hbj, hpj⟩ := hlayer ⟨c' + r, by omega⟩ j hj
          exact switch_layer_bound N a b p P I hP θ hθ c j (e ⟨c' + r, by omega⟩)
            (g ⟨c' + r, by omega⟩) (heg _).1 (heg _).2 haj hbj hpj v' v
        · intro r hr v' v
          let j := run t (N + 1 - c' + r)
          have hj : j.val = t₀ + r := by
            simp only [j, run_val]
            rw [show t.val + (N + 1 - c' + r) = (t₀ + r) + (N + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨haj, hbj, hpj⟩ := hlayer ⟨r, by omega⟩ j hj
          exact switch_layer_bound N a b p P I hP θ hθ c j (e ⟨r, by omega⟩)
            (g ⟨r, by omega⟩) (heg _).1 (heg _).2 haj hbj hpj v' v

/-- **The number of returns.** Both half periods lose almost everything, up to an error `κ ‖f‖`, and
the full period has the energy `θ / 2 * ‖f‖ ^ 2`. -/
theorem killed_return (N q : ℕ) (a b : Fin (N + 1) → V) (p : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (P : Set (Fin (N + 1) × V)) (I : Set V)
    (hP : ∀ z, z.2 ∉ I → z ∈ P) (t : Fin (N + 1)) (T : Finset P) (J : Finset V)
    (himage : T.image Subtype.val = targetsAt N t J) (hJ : ∀ j ∈ J, j ∈ I)
    (u v : ℕ) (huv : u + v ≤ N + 1) (rF rB κ θ η : ℝ) (hκ : 0 ≤ κ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hsw : Switches I N a b p θ)
    (hF : ∀ f : (Fin (N + 1) → Bool) → EuclideanSpace ℝ V,
      (∀ c j, 0 ≤ (f c).ofLp j ∧ (f c).ofLp j ≤ 1) → (∀ c j, j ∈ J → (f c).ofLp j = 1) →
      (∀ c j, j ∉ holeCut (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c P t ∩ I →
        (f c).ofLp j = 0) →
      rF ≤ (∑ c, layerMass (finRotate (N + 1)) a b P p c *
        (‖f c‖ ^ 2 - ‖exposedSweep (finRotate (N + 1)) a b c P I p (run t) u (f c)‖ ^ 2)) +
        κ * Real.sqrt (∑ c, layerMass (finRotate (N + 1)) a b P p c * ‖f c‖ ^ 2))
    (hB : ∀ f : (Fin (N + 1) → Bool) → EuclideanSpace ℝ V,
      (∀ c j, 0 ≤ (f c).ofLp j ∧ (f c).ofLp j ≤ 1) → (∀ c j, j ∈ J → (f c).ofLp j = 1) →
      (∀ c j, j ∉ holeCut (finRotate (N + 1)).symm
        (fun i => Equiv.swap (a ((finRotate (N + 1)).symm i)) (b ((finRotate (N + 1)).symm i))) c P t ∩
          I → (f c).ofLp j = 0) →
      rB ≤ (∑ c, layerMass (finRotate (N + 1)).symm (a ∘ (finRotate (N + 1)).symm)
        (b ∘ (finRotate (N + 1)).symm) P (p ∘ (finRotate (N + 1)).symm) c *
        (‖f c‖ ^ 2 - ‖exposedSweep (finRotate (N + 1)).symm (a ∘ (finRotate (N + 1)).symm)
          (b ∘ (finRotate (N + 1)).symm) c P I (p ∘ (finRotate (N + 1)).symm)
          (fun j => reverseIndex q (run (reverseIndex q t) j)) v (f c)‖ ^ 2)) +
        κ * Real.sqrt (∑ c, layerMass (finRotate (N + 1)).symm (a ∘ (finRotate (N + 1)).symm)
          (b ∘ (finRotate (N + 1)).symm) P (p ∘ (finRotate (N + 1)).symm) c * ‖f c‖ ^ 2)) :
    (∑ c, layerMass (finRotate (N + 1)) a b P p c *
      returnCount (layerHistory (finRotate (N + 1)) (fun i => Equiv.swap (a i) (b i)) c) P T) ≤
        (J.card : ℝ) - (1 - η) * ((rF + rB) / 2) + κ ^ 2 / (2 * η * θ) := by
  let s := finRotate (N + 1)
  let D := fun c i => holeCut s (fun j => Equiv.swap (a j) (b j)) c P i ∩ I
  have hT : ∀ base j, j ∈ T → j.val.2 ∈ D base j.val.1 := by
    intro c j hj
    have ht : j.val ∈ targetsAt N t J := himage ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩
    have hh := (mem_targetsAt ..).mp ht
    refine ⟨?_, hJ _ hh.2⟩
    exact fun h => Set.disjoint_left.mp (missing_disjoint_pins _ P) h j.property
  have hQ : ∀ base, (MissingSet (layerHistory s (fun i => Equiv.swap (a i) (b i)) base) P)ᶜ ∩ Pᶜ ⊆
      {z | z.2 ∈ D base z.1} := by
    intro c z hz
    exact ⟨hz.1, by by_contra h; exact hz.2 (hP z h)⟩
  obtain ⟨A, hA, hAJ, hAs, hret⟩ := cut_return_energy_at N a b p hp P D t T J himage hT hQ
  let f := fun c => WithLp.toLp 2 (A c)
  have hf : ∀ c j, 0 ≤ (f c).ofLp j ∧ (f c).ofLp j ≤ 1 := hA
  have hfJ : ∀ c j, j ∈ J → (f c).ofLp j = 1 := hAJ
  have hfs : ∀ c j, j ∉ holeCut s (fun i => Equiv.swap (a i) (b i)) c P t ∩ I →
      (f c).ofLp j = 0 := hAs
  have hF' := hF f hf hfJ hfs
  have hB' := hB (fun c => f (c ∘ s)) (fun c j => hf _ _) (fun c j hj => hfJ _ _ hj) (by
    intro c j hj
    apply hfs
    have he := holeCut_reverse s a b (c ∘ s) P t
    have hc : (c ∘ s) ∘ s.symm = c := by funext i; simp
    rw [hc] at he
    exact fun h => hj (by rw [he]; exact h))
  have hbmean : (∑ c, layerMass s.symm (a ∘ s.symm) (b ∘ s.symm) P (p ∘ s.symm) c *
      (‖f (c ∘ s)‖ ^ 2 - ‖exposedSweep s.symm (a ∘ s.symm) (b ∘ s.symm) c P I (p ∘ s.symm)
        (fun j => reverseIndex q (run (reverseIndex q t) j)) v (f (c ∘ s))‖ ^ 2)) =
      ∑ c, layerMass s a b P p c *
      (‖f c‖ ^ 2 - ‖euclideanMap (prefixMatrix
        (fun j => (exposedStep s a b c P I p (run t (N + 1 - 1 - j))).transpose) v) (f c)‖ ^ 2) := by
    let e : (Fin (N + 1) → Bool) ≃ (Fin (N + 1) → Bool) := Equiv.arrowCongr s (Equiv.refl Bool)
    conv_lhs => rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro c _
    change layerMass s.symm (a ∘ s.symm) (b ∘ s.symm) P (p ∘ s.symm) (c ∘ s.symm) *
      (‖f ((c ∘ s.symm) ∘ s)‖ ^ 2 -
        ‖exposedSweep s.symm (a ∘ s.symm) (b ∘ s.symm) (c ∘ s.symm) P I (p ∘ s.symm)
          (fun j => reverseIndex q (run (reverseIndex q t) j)) v (f ((c ∘ s.symm) ∘ s))‖ ^ 2) = _
    have hc : (c ∘ s.symm) ∘ s = c := by funext i; simp
    rw [hc, layerMass_reverse, reversed_period_sweep q a b P p c I t v (by omega)]
  have hbnorm : (∑ c, layerMass s.symm (a ∘ s.symm) (b ∘ s.symm) P (p ∘ s.symm) c *
      ‖f (c ∘ s)‖ ^ 2) = ∑ c, layerMass s a b P p c * ‖f c‖ ^ 2 := by
    let e : (Fin (N + 1) → Bool) ≃ (Fin (N + 1) → Bool) := Equiv.arrowCongr s (Equiv.refl Bool)
    conv_lhs => rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro c _
    change layerMass s.symm (a ∘ s.symm) (b ∘ s.symm) P (p ∘ s.symm) (c ∘ s.symm) *
      ‖f ((c ∘ s.symm) ∘ s)‖ ^ 2 = _
    have hc : (c ∘ s.symm) ∘ s = c := by funext i; simp
    rw [hc, layerMass_reverse]
  rw [hbmean, hbnorm] at hB'
  let X := ∑ c, layerMass s a b P p c *
    energy (product (N + 1) (fun i => cutFactors N a b p P D c (run t i))) (A c)
  let m2 := ∑ c, layerMass s a b P p c * ‖f c‖ ^ 2
  let m := Real.sqrt m2
  have hm2 : 0 ≤ m2 :=
    Finset.sum_nonneg fun c _ => mul_nonneg (layerMass_nonneg s a b P p hp c) (sq_nonneg _)
  have hm0 : 0 ≤ m := Real.sqrt_nonneg m2
  have hm_sq : m ^ 2 = m2 := Real.sq_sqrt hm2
  have hloss : ((∑ c, layerMass s a b P p c *
      (‖f c‖ ^ 2 - ‖exposedSweep s a b c P I p (run t) u (f c)‖ ^ 2)) +
      (∑ c, layerMass s a b P p c * (‖f c‖ ^ 2 - ‖euclideanMap (prefixMatrix
        (fun j => (exposedStep s a b c P I p (run t (N + 1 - 1 - j))).transpose) v) (f c)‖ ^ 2))) /
        2 ≤ X := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_le_sum
    intro c _
    rw [← mul_add, mul_div_assoc, exposedSweep_prefix]
    have hK : ∀ j, j < N + 1 →
        Heisenberg.MatrixContraction.DoublySubstochastic (exposedStep s a b c P I p (run t j)) := by
      intro j _
      exact exposedStep_substochastic s a b c P I p hp _
    have ht := energy_two_prefixes (fun j => exposedStep s a b c P I p (run t j)) (N + 1) u v huv hK (f c)
    apply mul_le_mul_of_nonneg_left _ (layerMass_nonneg s a b P p hp c)
    rw [prefix_product (fun j => exposedStep s a b c P I p (run t j)) (N + 1)] at ht
    exact ht
  have hX1 : (rF + rB) / 2 - κ * m ≤ X := by
    have h1 : rF ≤ (∑ c, layerMass s a b P p c *
        (‖f c‖ ^ 2 - ‖exposedSweep s a b c P I p (run t) u (f c)‖ ^ 2)) + κ * m := hF'
    have h2 : rB ≤ (∑ c, layerMass s a b P p c * (‖f c‖ ^ 2 - ‖euclideanMap (prefixMatrix
        (fun j => (exposedStep s a b c P I p (run t (N + 1 - 1 - j))).transpose) v) (f c)‖ ^ 2)) +
        κ * m := hB'
    linarith
  have hX2 : θ / 2 * m2 ≤ X := by
    rw [show θ / 2 * m2 = ∑ c, layerMass s a b P p c * (θ / 2 * ‖f c‖ ^ 2) by
      simp only [m2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring]
    apply Finset.sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (layerMass_nonneg s a b P p hp c)
    have hnorm : ‖f c‖ ^ 2 = ∑ j, A c j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [f, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact switch_energy N a b p hp P I hP θ ⟨hθ.le, hθ1⟩ hsw t c (A c) (hAs c)
  have hquad : 0 ≤ η * θ / 2 * m ^ 2 - κ * m + κ ^ 2 / (2 * η * θ) := by
    have hd : 0 < 2 * η * θ := by positivity
    have h1 : (η * θ / 2 * m ^ 2 - κ * m + κ ^ 2 / (2 * η * θ)) * (2 * η * θ) =
        (η * θ * m - κ) ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hd.ne']
      ring
    have h2 : 0 ≤ (η * θ / 2 * m ^ 2 - κ * m + κ ^ 2 / (2 * η * θ)) * (2 * η * θ) := by
      rw [h1]; exact sq_nonneg _
    nlinarith
  have hX : (1 - η) * ((rF + rB) / 2) - κ ^ 2 / (2 * η * θ) ≤ X := by
    have h1 : (1 - η) * ((rF + rB) / 2 - κ * m) ≤ (1 - η) * X :=
      mul_le_mul_of_nonneg_left hX1 (by linarith)
    have h2 : η * (θ / 2 * m ^ 2) ≤ η * X := by
      rw [hm_sq]; exact mul_le_mul_of_nonneg_left hX2 hη.le
    have h3 : 0 ≤ η * κ * m := by positivity
    have hsum : (1 - η) * ((rF + rB) / 2 - κ * m) + η * (θ / 2 * m ^ 2) ≤ X := by
      have := add_le_add h1 h2
      have hXeq : (1 - η) * X + η * X = X := by ring
      linarith
    have hdiff : (1 - η) * ((rF + rB) / 2 - κ * m) + η * (θ / 2 * m ^ 2) -
        ((1 - η) * ((rF + rB) / 2) - κ ^ 2 / (2 * η * θ)) =
        η * κ * m + (η * θ / 2 * m ^ 2 - κ * m + κ ^ 2 / (2 * η * θ)) := by
      ring
    linarith
  linarith

end HeisenbergDyson.Torus
