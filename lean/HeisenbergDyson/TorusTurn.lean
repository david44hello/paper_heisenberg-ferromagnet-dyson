-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Lines
import HeisenbergDyson.MeshEnv
import HeisenbergDyson.TorusMarks
import HeisenbergDyson.ResolventBlocks

/-!
# One turn of the hole walk on the torus

The transition matrix of a full period is `1 - θ` times a doubly stochastic matrix on the holes at the
time `0`. The walk follows the line of its hole through the bond layers with a probability that is not
small, and the seam carries it to every possible slot.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure

section FieldBridge
namespace HeisenbergDyson.Field
open private exposed pin_not_exposed from HeisenbergDyson.FieldIdentity

private lemma not_mem_I_mem_meshEnv_H {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1))
    (base : Fin (N + 1) → Bool) (l : ℕ) {v : V} (hv : v ∉ I) :
    v ∈ (HeisenbergDyson.meshEnv a b hab p hp I t₀ (outer I) base).H l :=
  pin_not_exposed a b (outer I) base (x := (HeisenbergDyson.tick t₀ l, v)) hv

end HeisenbergDyson.Field
end FieldBridge

section GeneralHelpers
open HeisenbergDyson

private lemma holeCut_congr_tau {T V : Type*} (s : Equiv.Perm T) {τ₁ τ₂ : T → Equiv.Perm V}
    (h : ∀ t, τ₁ t = τ₂ t) (base : T → Bool) (P : Set (T × V)) (t : T) :
    holeCut s τ₁ base P t = holeCut s τ₂ base P t := by
  rw [funext h]

private lemma mul_add_mod {a b Q : ℕ} (hb : b < Q) : (a * Q + b) % Q = b := by
  rw [Nat.mul_comm a Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma mul_add_div {a b Q : ℕ} (hb : b < Q) : (a * Q + b) / Q = a := by
  rw [Nat.mul_comm a Q, Nat.mul_add_div (by omega : 0 < Q), Nat.div_eq_of_lt hb, add_zero]

private lemma tick_val {N : ℕ} (t₀ : Fin (N + 1)) (l : ℕ) :
    (tick t₀ l).val = (t₀.val + l) % (N + 1) := by
  induction l with
  | zero => simp [tick, Nat.mod_eq_of_lt t₀.isLt]
  | succ l ih =>
    rw [tick_succ, coe_finRotate, ← add_assoc, Nat.add_mod, ← ih]
    split_ifs with hlast
    · rw [hlast, Fin.val_last]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1), Nat.mod_self]
    · have h2 : (tick t₀ l).val ≠ N := fun h3 => hlast (Fin.ext h3)
      have h4 := (tick t₀ l).isLt
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1),
          Nat.mod_eq_of_lt (by omega : (tick t₀ l).val + 1 < N + 1)]

private lemma tick_zero_val {N : ℕ} {l : ℕ} (hl : l < N + 1) :
    (tick (0 : Fin (N + 1)) l).val = l := by
  rw [tick_val, Fin.val_zero, zero_add, Nat.mod_eq_of_lt hl]

private lemma tick_zero_eq {N : ℕ} {l : ℕ} (hl : l < N + 1) :
    tick (0 : Fin (N + 1)) l = ⟨l, hl⟩ :=
  Fin.ext (tick_zero_val hl)

private lemma tick_eq_run {N : ℕ} (t₀ : Fin (N + 1)) (l : ℕ) :
    tick t₀ l = Schedule.run t₀ l :=
  Fin.ext (by rw [tick_val, Schedule.run_val])

private lemma turnMatrix_eq_env_T {V : Type} [Fintype V] {N : ℕ}
    (a b : Fin (N + 1) → V) (hab : ∀ t, a t ≠ b t) (p : Fin (N + 1) → ℝ)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (I : Set V) (t₀ : Fin (N + 1))
    (base : Fin (N + 1) → Bool) :
    Field.turnMatrix a b p I t₀ base =
      (meshEnv a b hab p hp I t₀ (Field.outer I) base).T 0 (N + 1) := by
  unfold Field.turnMatrix Env.T
  congr 1
  funext l
  rw [zero_add, meshEnv_K, tick_eq_run]

private lemma sum_subtype_eq {V : Type*} [Fintype V] {p : V → Prop}
    {inst : Fintype {v : V // p v}} {f : V → ℝ}
    (hf : ∀ x, ¬ p x → f x = 0) :
    ∑ x ∈ @Finset.univ {v : V // p v} inst, f x.1 = ∑ x : V, f x := by
  calc
    ∑ x ∈ @Finset.univ {v : V // p v} inst, f x.1
        = ∑ x ∈ Finset.univ.filter p, f x := by
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, @Finset.mem_univ _ inst _, rfl⟩
          · intro x _; rfl
    _ = ∑ x : V, f x := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro x _ hx
          exact hf x (fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))

private structure Bal {V : Type} [Fintype V] (D D' : Set V) (M : Matrix V V ℝ) (s : ℝ) : Prop where
  nonneg : ∀ y x, 0 ≤ M y x
  supp : ∀ y x, M y x ≠ 0 → x ∈ D ∧ y ∈ D'
  col : ∀ x ∈ D, ∑ y, M y x = s
  row : ∀ y ∈ D', ∑ x, M y x = s

private lemma Bal.mul {V : Type} [Fintype V] {D₁ D₂ D₃ : Set V} {M₁ M₂ : Matrix V V ℝ}
    {s₁ s₂ : ℝ} (h1 : Bal D₁ D₂ M₁ s₁) (h2 : Bal D₂ D₃ M₂ s₂) :
    Bal D₁ D₃ (M₂ * M₁) (s₂ * s₁) where
  nonneg y x := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (h2.nonneg y z) (h1.nonneg z x)
  supp y x h := by
    by_contra hnot
    apply h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1z : M₁ z x = 0
    · simp [h1z]
    · by_cases h2z : M₂ y z = 0
      · simp [h2z]
      · exact (hnot ⟨(h1.supp z x h1z).1, (h2.supp y z h2z).2⟩).elim
  col x hx := by
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hz : ∀ z, ∑ y, M₂ y z * M₁ z x = s₂ * M₁ z x := by
      intro z
      rw [← Finset.sum_mul]
      by_cases hz2 : z ∈ D₂
      · rw [h2.col z hz2]
      · have h0 : M₁ z x = 0 := by
          by_contra hne; exact hz2 (h1.supp z x hne).2
        simp [h0]
    simp_rw [hz]
    rw [← Finset.mul_sum, h1.col x hx]
  row y hy := by
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hz : ∀ z, ∑ x, M₂ y z * M₁ z x = M₂ y z * s₁ := by
      intro z
      rw [← Finset.mul_sum]
      by_cases hz2 : z ∈ D₂
      · rw [h1.row z hz2]
      · have h0 : M₂ y z = 0 := by
          by_contra hne; exact hz2 (h2.supp y z hne).1
        simp [h0]
    simp_rw [hz]
    rw [← Finset.sum_mul, h2.row y hy]

private lemma Bal.convex {V : Type} [Fintype V] {D D' : Set V} {M₁ M₂ : Matrix V V ℝ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h1 : Bal D D' M₁ 1) (h2 : Bal D D' M₂ 1) :
    Bal D D' ((1 - p) • M₁ + p • M₂) 1 where
  nonneg y x := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (h1.nonneg y x)) (mul_nonneg hp0 (h2.nonneg y x))
  supp y x h := by
    by_contra hnot
    apply h
    have h10 : M₁ y x = 0 := by
      by_contra hne; exact hnot (h1.supp y x hne)
    have h20 : M₂ y x = 0 := by
      by_contra hne; exact hnot (h2.supp y x hne)
    simp [h10, h20]
  col x hx := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.col x hx, h2.col x hx]
    ring
  row y hy := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.row y hy, h2.row y hy]
    ring

private lemma bal_killedBetween {V : Type} [Fintype V] (D D' : Set V) (σ : Equiv.Perm V)
    (hσ : ∀ x, σ x ∈ D' ↔ x ∈ D) : Bal D D' (MeshPair.killedBetween D D' σ) 1 where
  nonneg y x := by
    unfold MeshPair.killedBetween
    split_ifs <;> norm_num
  supp y x h := by
    unfold MeshPair.killedBetween at h
    split_ifs at h with hm
    · exact ⟨hm.1, hm.2.1⟩
    · exact (h rfl).elim
  col x hx := by
    unfold MeshPair.killedBetween
    have hσx : σ x ∈ D' := (hσ x).mpr hx
    have hterm : ∀ y, (if x ∈ D ∧ y ∈ D' ∧ y = σ x then (1 : ℝ) else 0) =
        if y = σ x then 1 else 0 := by
      intro y
      by_cases hy : y = σ x
      · subst hy; simp [hx, hσx]
      · simp [hy]
    simp_rw [hterm]
    simp
  row y hy := by
    unfold MeshPair.killedBetween
    have hσy : σ.symm y ∈ D := (hσ (σ.symm y)).mp (by simpa using hy)
    have hterm : ∀ x, (if x ∈ D ∧ y ∈ D' ∧ y = σ x then (1 : ℝ) else 0) =
        if x = σ.symm y then 1 else 0 := by
      intro x
      by_cases hx : x = σ.symm y
      · subst hx; simp [hσy, hy]
      · have hne : y ≠ σ x := fun heq => hx (by rw [heq, Equiv.symm_apply_apply])
        simp [hx, hne]
    simp_rw [hterm]
    simp

private lemma swap_mem_iff {V : Type} {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (x : V) :
    Equiv.swap a b x ∈ S ↔ x ∈ S := by
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma move_mem_I {V : Type} [Fintype V] (E : Env V) (l : ℕ) {x : V}
    (ha : E.a l ∈ E.I) (hb : E.b l ∈ E.I) (hx : x ∈ E.I) : E.move l x ∈ E.I := by
  unfold Env.move
  cases E.coin l with
  | false => exact hx
  | true => exact (swap_mem_iff ha hb x).mpr hx

private lemma bal_K_real {V : Type} [Fintype V] (E : Env V) (l : ℕ)
    (ha : E.a l ∈ E.I) (hb : E.b l ∈ E.I) :
    Bal (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) (E.K l) 1 := by
  have hmoveI : ∀ x, E.move l x ∈ E.I ↔ x ∈ E.I := by
    intro x
    unfold Env.move
    cases E.coin l with
    | false => simp
    | true => exact swap_mem_iff ha hb x
  have hmove : ∀ x, E.move l x ∈ E.H (l + 1) ∩ E.I ↔ x ∈ E.H l ∩ E.I := by
    intro x
    simp only [Set.mem_inter_iff, E.mem_next, E.move_move, hmoveI]
  unfold Env.K MeshPair.residualBetween
  by_cases hrev : E.a l ∉ E.H l ∨ E.b l ∉ E.H l
  · rw [if_pos hrev]
    exact bal_killedBetween _ _ (E.move l) hmove
  · rw [if_neg hrev]
    push_neg at hrev
    have hswapH : ∀ x, Equiv.swap (E.a l) (E.b l) x ∈ E.H l ↔ x ∈ E.H l :=
      swap_mem_iff hrev.1 hrev.2
    have hHnext : ∀ x, x ∈ E.H (l + 1) ↔ x ∈ E.H l := by
      intro x
      rw [E.mem_next]
      unfold Env.move
      cases E.coin l with
      | false => simp
      | true => exact hswapH x
    have h1 : ∀ x, (1 : Equiv.Perm V) x ∈ E.H (l + 1) ∩ E.I ↔ x ∈ E.H l ∩ E.I := by
      intro x; simp [hHnext]
    have h2 : ∀ x, Equiv.swap (E.a l) (E.b l) x ∈ E.H (l + 1) ∩ E.I ↔ x ∈ E.H l ∩ E.I := by
      intro x; simp only [Set.mem_inter_iff, hHnext, hswapH, swap_mem_iff ha hb]
    exact Bal.convex (E.unit l).1 (E.unit l).2
      (bal_killedBetween _ _ 1 h1) (bal_killedBetween _ _ (Equiv.swap (E.a l) (E.b l)) h2)

private lemma bal_T {V : Type} [Fintype V] (E : Env V) {j n : ℕ} (hn : 1 ≤ n)
    (h : ∀ i < n, Bal (E.H (j + i) ∩ E.I) (E.H (j + i + 1) ∩ E.I) (E.K (j + i)) 1) :
    Bal (E.H j ∩ E.I) (E.H (j + n) ∩ E.I) (E.T j n) 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [Env.T_succ, Env.T_zero, mul_one, add_zero]
      simpa using h 0 (by omega)
    · rw [Env.T_succ]
      have h1 := ih hn' (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      simpa [one_mul, add_assoc] using Bal.mul h1 h2

private lemma switch_coin_false {V : Type} [Fintype V] (E : Env V) (l : ℕ)
    (hbH' : E.b l ∈ E.H (l + 1)) (haH : E.a l ∉ E.H l) : E.coin l = false := by
  cases hc : E.coin l with
  | false => rfl
  | true =>
    exfalso
    have h := (E.mem_next l (E.b l)).mp hbH'
    simp [Env.move, hc] at h
    exact haH h

private lemma switch_H_eq {V : Type} [Fintype V] (E : Env V) (l : ℕ)
    (hbH : E.b l ∈ E.H l) (hbH' : E.b l ∈ E.H (l + 1)) : E.H (l + 1) = E.H l := by
  ext x
  rw [E.mem_next]
  by_cases haH : E.a l ∈ E.H l
  · unfold Env.move
    cases E.coin l with
    | false => simp
    | true => exact swap_mem_iff haH hbH x
  · have hc := switch_coin_false E l hbH' haH
    simp [Env.move, hc]

private lemma switch_K_apply {V : Type} [Fintype V] (E : Env V) (l : ℕ)
    (hbI : E.b l ∉ E.I) (hbH : E.b l ∈ E.H l) (hbH' : E.b l ∈ E.H (l + 1)) (y x : V) :
    E.K l y x = if y = x ∧ x ∈ E.H l ∩ E.I then (if x = E.a l then 1 - E.p l else 1) else 0 := by
  have hH : E.H (l + 1) = E.H l := switch_H_eq E l hbH hbH'
  unfold Env.K MeshPair.residualBetween
  rw [hH]
  by_cases haH : E.a l ∈ E.H l
  · have hnotrev : ¬ (E.a l ∉ E.H l ∨ E.b l ∉ E.H l) := by simp [haH, hbH]
    rw [if_neg hnotrev]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, MeshPair.killedBetween,
      Equiv.Perm.one_apply]
    by_cases hxa : x = E.a l
    · subst hxa
      have hnb : E.b l ∉ E.H l ∩ E.I := fun h => hbI h.2
      by_cases hyx : y = E.a l
      · subst hyx
        by_cases hxD : E.a l ∈ E.H l ∩ E.I
        · simp [hxD, E.ne l]
        · simp [hxD]
      · by_cases hyb : y = E.b l
        · subst hyb; simp [hyx, hnb]
        · simp [hyx, hyb]
    · by_cases hxb : x = E.b l
      · subst hxb
        have hnb : E.b l ∉ E.H l ∩ E.I := fun h => hbI h.2
        simp [hnb]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        by_cases h : y = x ∧ x ∈ E.H l ∩ E.I
        · rcases h with ⟨rfl, hxD⟩
          simp [hxD, hxa]
        · have h' : ¬ (x ∈ E.H l ∩ E.I ∧ y ∈ E.H l ∩ E.I ∧ y = x) := by
            rintro ⟨hxD, _, rfl⟩; exact h ⟨rfl, hxD⟩
          simp only [Set.mem_inter_iff] at h h'
          simp [h, h']
  · have hrev : E.a l ∉ E.H l ∨ E.b l ∉ E.H l := Or.inl haH
    have hc : E.coin l = false := switch_coin_false E l hbH' haH
    rw [if_pos hrev, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, MeshPair.killedBetween, Equiv.Perm.one_apply]
    by_cases h : y = x ∧ x ∈ E.H l ∩ E.I
    · rcases h with ⟨rfl, hxD⟩
      have hxa : y ≠ E.a l := fun heq => haH (heq ▸ hxD.1)
      simp [hxD, hxa]
    · have h' : ¬ (x ∈ E.H l ∩ E.I ∧ y ∈ E.H l ∩ E.I ∧ y = x) := by
        rintro ⟨hxD, _, rfl⟩; exact h ⟨rfl, hxD⟩
      simp only [Set.mem_inter_iff] at h h'
      simp [h, h']

private lemma bal_K_switch_zero {V : Type} [Fintype V] (E : Env V) (l : ℕ)
    (hbI : E.b l ∉ E.I) (hbH : E.b l ∈ E.H l) (hbH' : E.b l ∈ E.H (l + 1)) (hp0 : E.p l = 0) :
    Bal (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) (E.K l) 1 := by
  have hH : E.H (l + 1) = E.H l := switch_H_eq E l hbH hbH'
  have hK : E.K l = MeshPair.killedBetween (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) 1 := by
    ext y x
    rw [switch_K_apply E l hbI hbH hbH', hp0, hH]
    unfold MeshPair.killedBetween
    simp only [Equiv.Perm.one_apply, sub_zero, ite_self]
    by_cases h : y = x ∧ x ∈ E.H l ∩ E.I
    · rcases h with ⟨rfl, hxD⟩; simp [hxD]
    · have h' : ¬ (x ∈ E.H l ∩ E.I ∧ y ∈ E.H l ∩ E.I ∧ y = x) := by
        rintro ⟨hxD, _, rfl⟩; exact h ⟨rfl, hxD⟩
      simp only [Set.mem_inter_iff] at h h'
      simp [h, h']
  rw [hK]
  exact bal_killedBetween _ _ 1 (by intro x; simp [hH])

private lemma switch_block_H {V : Type} [Fintype V] (E : Env V) (s₀ n : ℕ)
    (hb : ∀ i < n, E.b (s₀ + i) ∈ E.H (s₀ + i) ∧ E.b (s₀ + i) ∈ E.H (s₀ + i + 1)) :
    ∀ m ≤ n, E.H (s₀ + m) = E.H s₀ := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := switch_H_eq E (s₀ + m) (hb m (by omega)).1 (hb m (by omega)).2
    have h2 := ih (by omega)
    simpa [add_assoc] using h1.trans h2

private lemma switch_block_mul {V : Type} [Fintype V] (E : Env V) (s₀ n : ℕ)
    (e : Fin n → V) (he : Function.Injective e) (θ : ℝ)
    (ha : ∀ i : Fin n, E.a (s₀ + i.val) = e i)
    (hbI : ∀ i < n, E.b (s₀ + i) ∉ E.I)
    (hbH : ∀ i < n, E.b (s₀ + i) ∈ E.H (s₀ + i) ∧ E.b (s₀ + i) ∈ E.H (s₀ + i + 1))
    (hpθ : ∀ i < n, E.p (s₀ + i) = θ)
    (M : Matrix V V ℝ) (hM : ∀ y x, M y x ≠ 0 → y ∈ E.H s₀ ∩ E.I) :
    ∀ m ≤ n, ∀ y x,
      (E.T s₀ m * M) y x =
        (if ∃ i : Fin n, i.val < m ∧ y = e i then 1 - θ else 1) * M y x := by
  have hH := switch_block_H E s₀ n hbH
  intro m hm
  induction m with
  | zero =>
    intro y x
    rw [Env.T_zero, one_mul]
    simp
  | succ m ih =>
    intro y x
    rw [Env.T_succ, Matrix.mul_assoc, Matrix.mul_apply]
    have hHm : E.H (s₀ + m) = E.H s₀ := hH m (by omega)
    have hK : ∀ z, E.K (s₀ + m) y z =
        if y = z ∧ z ∈ E.H s₀ ∩ E.I then (if z = e ⟨m, hm⟩ then 1 - θ else 1) else 0 := by
      intro z
      rw [switch_K_apply E (s₀ + m) (hbI m (by omega)) (hbH m (by omega)).1 (hbH m (by omega)).2,
        hHm, ha ⟨m, hm⟩, hpθ m (by omega)]
    simp_rw [hK]
    have hsum : ∑ z, (if y = z ∧ z ∈ E.H s₀ ∩ E.I then
          (if z = e ⟨m, hm⟩ then 1 - θ else 1) else 0) * (E.T s₀ m * M) z x =
        if y ∈ E.H s₀ ∩ E.I then
          (if y = e ⟨m, hm⟩ then 1 - θ else 1) * (E.T s₀ m * M) y x else 0 := by
      have hterm : ∀ z, (if y = z ∧ z ∈ E.H s₀ ∩ E.I then
            (if z = e ⟨m, hm⟩ then 1 - θ else 1) else 0) * (E.T s₀ m * M) z x =
          if z = y then (if y ∈ E.H s₀ ∩ E.I then
            (if y = e ⟨m, hm⟩ then 1 - θ else 1) * (E.T s₀ m * M) y x else 0) else 0 := by
        intro z
        by_cases hzy : z = y
        · subst hzy
          by_cases hyD : z ∈ E.H s₀ ∩ E.I <;> simp [hyD]
        · have hyz : y ≠ z := Ne.symm hzy
          simp [hzy, hyz]
      simp_rw [hterm]
      simp
    rw [hsum, ih (by omega) y x]
    by_cases hyD : y ∈ E.H s₀ ∩ E.I
    · rw [if_pos hyD]
      by_cases hym : y = e ⟨m, hm⟩
      · have hnotlt : ¬ ∃ i : Fin n, i.val < m ∧ y = e i := by
          rintro ⟨i, hilt, hye⟩
          have : i.val = m := congrArg Fin.val (he (hye.symm.trans hym))
          omega
        have hex : ∃ i : Fin n, i.val < m + 1 ∧ y = e i :=
          ⟨⟨m, hm⟩, Nat.lt_succ_self m, hym⟩
        rw [if_pos hym, if_neg hnotlt, if_pos hex, one_mul]
      · have hiff : (∃ i : Fin n, i.val < m + 1 ∧ y = e i) ↔
            (∃ i : Fin n, i.val < m ∧ y = e i) := by
          constructor
          · rintro ⟨i, hilt, hye⟩
            refine ⟨i, ?_, hye⟩
            have hne : i.val ≠ m := fun heq => hym (hye.trans (congrArg e (Fin.ext heq)))
            omega
          · rintro ⟨i, hilt, hye⟩
            exact ⟨i, by omega, hye⟩
        rw [if_neg hym, one_mul]
        simp only [hiff]
    · have hMyx : M y x = 0 := by
        by_contra hne; exact hyD (hM y x hne)
      simp [hyD, hMyx]

private lemma switch_block_full {V : Type} [Fintype V] (E : Env V) (s₀ n : ℕ)
    (e : Fin n → V) (he : Function.Injective e) (hsurj : ∀ y ∈ E.I, ∃ i : Fin n, y = e i) (θ : ℝ)
    (ha : ∀ i : Fin n, E.a (s₀ + i.val) = e i)
    (hbI : ∀ i < n, E.b (s₀ + i) ∉ E.I)
    (hbH : ∀ i < n, E.b (s₀ + i) ∈ E.H (s₀ + i) ∧ E.b (s₀ + i) ∈ E.H (s₀ + i + 1))
    (hpθ : ∀ i < n, E.p (s₀ + i) = θ)
    (M : Matrix V V ℝ) (hM : ∀ y x, M y x ≠ 0 → y ∈ E.H s₀ ∩ E.I) (y x : V) :
    (E.T s₀ n * M) y x = (1 - θ) * M y x := by
  rw [switch_block_mul E s₀ n e he θ ha hbI hbH hpθ M hM n (le_refl n) y x]
  by_cases hyI : y ∈ E.I
  · obtain ⟨i, rfl⟩ := hsurj y hyI
    have hex : ∃ j : Fin n, j.val < n ∧ e i = e j := ⟨i, i.isLt, rfl⟩
    simp [hex]
  · have hMyx : M y x = 0 := by
      by_contra hne; exact hyI (hM y x hne).2
    simp [hMyx]

private lemma line_step_ne {V : Type} [Fintype V] (E : Env V) (x : V) (l : ℕ)
    (h : E.line x (l + 1) ≠ E.line x l) :
    E.Mixed l ∧ E.coin l = true ∧
      ((E.line x l = E.a l ∧ E.line x (l + 1) = E.b l) ∨
       (E.line x l = E.b l ∧ E.line x (l + 1) = E.a l)) := by
  by_cases hmix : E.Mixed l
  · cases hc : E.coin l with
    | false => simp [Env.line, Env.move, hmix, hc] at h
    | true =>
      refine ⟨hmix, rfl, ?_⟩
      simp only [Env.line, Env.move, hmix, hc, ↓reduceIte] at h ⊢
      by_cases ha : E.line x l = E.a l
      · left; exact ⟨ha, by rw [ha, Equiv.swap_apply_left]⟩
      · by_cases hb : E.line x l = E.b l
        · right; exact ⟨hb, by rw [hb, Equiv.swap_apply_right]⟩
        · exact (h (Equiv.swap_apply_of_ne_of_ne ha hb)).elim
  · simp [Env.line, hmix] at h

private lemma killedBetween_inv {V X : Type} [Fintype V] (f : V → X) (D D' : Set V)
    (σ : Equiv.Perm V) (hσ : ∀ v, f (σ v) = f v) {y x : V}
    (h : MeshPair.killedBetween D D' σ y x ≠ 0) : f y = f x ∧ y ∈ D' := by
  unfold MeshPair.killedBetween at h
  split_ifs at h with hm
  · exact ⟨by rw [hm.2.2, hσ], hm.2.1⟩
  · exact (h rfl).elim

private lemma K_keep_inv {V X : Type} [Fintype V] (E : Env V) (f : V → X) (l : ℕ)
    (hf : f (E.a l) = f (E.b l)) {y x : V} (h : E.K l y x ≠ 0) :
    f y = f x ∧ y ∈ E.H (l + 1) ∩ E.I := by
  have hswap : ∀ v, f (Equiv.swap (E.a l) (E.b l) v) = f v := by
    intro v
    by_cases ha : v = E.a l
    · rw [ha, Equiv.swap_apply_left, hf]
    · by_cases hb : v = E.b l
      · rw [hb, Equiv.swap_apply_right, hf]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hmove : ∀ v, f (E.move l v) = f v := by
    intro v
    unfold Env.move
    cases E.coin l with
    | false => rfl
    | true => exact hswap v
  unfold Env.K MeshPair.residualBetween at h
  by_cases hrev : E.a l ∉ E.H l ∨ E.b l ∉ E.H l
  · rw [if_pos hrev] at h
    exact killedBetween_inv f _ _ (E.move l) hmove h
  · rw [if_neg hrev] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    by_cases h1 : MeshPair.killedBetween (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I) 1 y x = 0
    · by_cases h2 : MeshPair.killedBetween (E.H l ∩ E.I) (E.H (l + 1) ∩ E.I)
          (Equiv.swap (E.a l) (E.b l)) y x = 0
      · simp [h1, h2] at h
      · exact killedBetween_inv f _ _ (Equiv.swap (E.a l) (E.b l)) hswap h2
    · exact killedBetween_inv f _ _ 1 (fun _ => rfl) h1

private lemma T_keep_inv {V X : Type} [Fintype V] (E : Env V) (f : V → X) (j₀ m : ℕ)
    (hf : ∀ t < m, f (E.a (j₀ + t)) = f (E.b (j₀ + t))) {y x : V}
    (hx : x ∈ E.H j₀ ∩ E.I) (h : E.T j₀ m y x ≠ 0) :
    f y = f x ∧ y ∈ E.H (j₀ + m) ∩ E.I := by
  induction m generalizing y with
  | zero =>
    rw [Env.T_zero, Matrix.one_apply] at h
    split_ifs at h with hyx
    · subst hyx
      exact ⟨rfl, by simpa using hx⟩
    · exact (h rfl).elim
  | succ m ih =>
    rw [Env.T_succ, Matrix.mul_apply] at h
    have hex : ∃ z, E.K (j₀ + m) y z * E.T j₀ m z x ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      exact h (Finset.sum_eq_zero fun z _ => hnot z)
    rcases hex with ⟨z, hz⟩
    have hK : E.K (j₀ + m) y z ≠ 0 := left_ne_zero_of_mul hz
    have hT : E.T j₀ m z x ≠ 0 := right_ne_zero_of_mul hz
    have h1 := ih (fun t ht => hf t (by omega)) hT
    have h2 := K_keep_inv E f (j₀ + m) (hf m (by omega)) hK
    exact ⟨h2.1.trans h1.1, by simpa [add_assoc] using h2.2⟩

end GeneralHelpers

namespace HeisenbergDyson.Torus.TorusRound

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ}
  {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)

theorem rate_unit (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (t : Fin (P.last r + 1)) : 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1 := by
  unfold rate
  split_ifs with h1 h2 h3
  · have hw0 := P.pattern.nonneg _ h1
    have hw1 := P.pattern.le_one _ h1
    exact ⟨by nlinarith, by nlinarith⟩
  · rcases (P.seam (t.val % P.Q - P.q) (by omega)).2.2.2 with h0 | ⟨hlo, hhi⟩
    · rw [h0]; norm_num
    · exact ⟨by linarith, by linarith⟩
  · exact hθ
  · norm_num

/-- The number of layers up to the end of the last bonds of the period. -/
def bonds : ℕ := (r - 1) * P.Q + P.q

/-- The holes at the time `0` on real slots. -/
abbrev Hole (base : Fin (P.last r + 1) → Bool) : Type :=
  {v : TSlots (k + 1) L B // v ∈ P.holes r base ∧ v ∈ realSlots (k + 1) L B}

variable [NeZero L] {δ θ : ℝ} (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1)
  (base : Fin (P.last r + 1) → Bool)

/-- The picture of the coins `base` from the time `0` on. -/
def env : Env (TSlots (k + 1) L B) :=
  meshEnv (P.ma r) (P.mb r) (fun _ => P.ne _) (P.rate r δ θ) hp (realSlots (k + 1) L B) 0
    (Field.outer (realSlots (k + 1) L B)) base

/-- The slot of the line of `i` after `l` layers. -/
def track (i : TSlots (k + 1) L B) (l : ℕ) : TSlots (k + 1) L B := (P.env r hp base).line i l

/-- The lines of the holes `i` and `j` meet in the bond layer `l`. -/
def Meet (i j : TSlots (k + 1) L B) (l : ℕ) : Prop :=
  l < P.bonds r ∧ l % P.Q < P.q ∧ (P.env r hp base).Contact i j l

/-- The seam can carry the end of the line of `i` to `j`. -/
def Carry (i j : TSlots (k + 1) L B) : Prop :=
  (P.env r hp base).T (P.bonds r) P.c j (P.track r hp base i (P.bonds r)) ≠ 0

/-- The transition matrix of one turn without the killing. The row is the start. -/
def step (δ θ : ℝ) (base : Fin (P.last r + 1) → Bool) : Matrix (P.Hole r base) (P.Hole r base) ℝ :=
  fun i j => (1 - θ)⁻¹ * Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0
    base j.1 i.1

/-- The energy of `u` at the hole `i`. -/
def energyAt (δ θ : ℝ) (base : Fin (P.last r + 1) → Bool) (u : P.Hole r base → ℝ)
    (i : P.Hole r base) : ℝ := ∑ j, P.step r δ θ base i j * (u i - u j) ^ 2

variable {r}

section TorusHelpers

private lemma Q_pos : 0 < P.Q := by
  unfold Q; have := P.q_pos; omega

private lemma last_succ (hr : 1 ≤ r) : P.last r + 1 = r * P.Q := by
  unfold last
  have hQ := Q_pos P
  have h1 : 1 ≤ r * P.Q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

private lemma bonds_add_c_add_n (hr : 1 ≤ r) : P.bonds r + P.c + P.n = P.last r + 1 := by
  rw [last_succ P hr]
  unfold bonds Q
  cases r with
  | zero => omega
  | succ r' => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega

private lemma env_H_zero : (P.env r hp base).H 0 = P.holes r base := by
  unfold env meshEnv holes
  dsimp only
  have ht : tick (0 : Fin (P.last r + 1)) 0 = 0 := by simp [tick]
  rw [ht]
  apply holeCut_congr_tau
  intro t
  apply Equiv.ext
  intro v
  by_cases h1 : v = P.ma r t
  · subst h1; simp only [Equiv.swap_apply_left]
  · by_cases h2 : v = P.mb r t
    · subst h2; simp only [Equiv.swap_apply_right]
    · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2]

private lemma env_H_period : (P.env r hp base).H (P.last r + 1) = (P.env r hp base).H 0 := by
  unfold env meshEnv
  dsimp only
  have h := tick_period (0 : Fin (P.last r + 1)) 0
  rw [zero_add] at h
  rw [h]

private lemma env_a {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).a l = P.a (l % P.Q) := by
  simp only [env, meshEnv, ma, tick_zero_val hl]

private lemma env_b {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).b l = P.b (l % P.Q) := by
  simp only [env, meshEnv, mb, tick_zero_val hl]

private lemma env_p {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).p l = P.rate r δ θ ⟨l, hl⟩ := by
  simp only [env, meshEnv, tick_zero_eq hl]

private lemma env_coin {l : ℕ} (hl : l < P.last r + 1) :
    (P.env r hp base).coin l = base ⟨l, hl⟩ := by
  simp only [env, meshEnv, tick_zero_eq hl]

private lemma not_real_mem_env_H (l : ℕ) {v : TSlots (k + 1) L B}
    (hv : v ∉ realSlots (k + 1) L B) : v ∈ (P.env r hp base).H l :=
  Field.not_mem_I_mem_meshEnv_H (P.ma r) (P.mb r) (fun _ => P.ne _) (P.rate r δ θ) hp
    (realSlots (k + 1) L B) 0 base l hv

private lemma env_H_after_seam (hr : 1 ≤ r) :
    (P.env r hp base).H (P.bonds r + P.c) = P.holes r base := by
  have hbH : ∀ i < P.n,
      (P.env r hp base).b (P.bonds r + P.c + i) ∈ (P.env r hp base).H (P.bonds r + P.c + i) ∧
      (P.env r hp base).b (P.bonds r + P.c + i) ∈ (P.env r hp base).H (P.bonds r + P.c + i + 1) := by
    intro i hi
    have hl : P.bonds r + P.c + i < P.last r + 1 := by
      have := bonds_add_c_add_n P hr; omega
    have hmod : (P.bonds r + P.c + i) % P.Q = P.q + P.c + i := by
      have heq : P.bonds r + P.c + i = (r - 1) * P.Q + (P.q + P.c + i) := by
        unfold bonds; omega
      rw [heq, mul_add_mod (by unfold Q; omega)]
    have hnotI : (P.env r hp base).b (P.bonds r + P.c + i) ∉ realSlots (k + 1) L B := by
      rw [env_b P hp base hl, hmod]
      have hb := (P.switch ⟨i, hi⟩).2
      dsimp only at hb
      rw [hb]
      rintro ⟨β, hβ⟩; cases hβ
    exact ⟨not_real_mem_env_H P hp base _ hnotI, not_real_mem_env_H P hp base _ hnotI⟩
  have h1 := switch_block_H (P.env r hp base) (P.bonds r + P.c) P.n hbH P.n (le_refl _)
  rw [bonds_add_c_add_n P hr, env_H_period P hp base, env_H_zero P hp base] at h1
  exact h1.symm

private lemma bal_before_switches (hr : 1 ≤ r) :
    Bal (P.holes r base ∩ realSlots (k + 1) L B) (P.holes r base ∩ realSlots (k + 1) L B)
      ((P.env r hp base).T 0 (P.bonds r + P.c)) 1 := by
  have h1 : 1 ≤ P.bonds r + P.c := by
    unfold bonds; have := P.q_pos; omega
  have hbal := bal_T (P.env r hp base) (j := 0) h1 (by
    intro l hl
    rw [zero_add]
    have hlN : l < P.last r + 1 := by
      have := bonds_add_c_add_n P hr; omega
    have hltQ : l % P.Q < P.Q := Nat.mod_lt l (Q_pos P)
    by_cases h1 : l % P.Q < P.q
    · apply bal_K_real
      · rw [env_a P hp base hlN]; exact (P.pattern.real _ h1).1
      · rw [env_b P hp base hlN]; exact (P.pattern.real _ h1).2
    · by_cases h2 : l % P.Q < P.q + P.c
      · have hqm : P.q + (l % P.Q - P.q) = l % P.Q := by omega
        have hs := P.seam (l % P.Q - P.q) (by omega)
        apply bal_K_real
        · rw [env_a P hp base hlN, ← hqm]; exact hs.2.1
        · rw [env_b P hp base hlN, ← hqm]; exact hs.2.2.1
      · have hidx : l % P.Q - P.q - P.c < P.n := by
          have hQ : P.Q = P.q + P.c + P.n := rfl
          omega
        have hqcm : P.q + P.c + (⟨l % P.Q - P.q - P.c, hidx⟩ : Fin P.n).val = l % P.Q := by
          dsimp only; omega
        have hbI : (P.env r hp base).b l ∉ (P.env r hp base).I := by
          change (P.env r hp base).b l ∉ realSlots (k + 1) L B
          rw [env_b P hp base hlN, ← hqcm, (P.switch ⟨l % P.Q - P.q - P.c, hidx⟩).2]
          rintro ⟨β, hβ⟩; cases hβ
        have hdiv : l / P.Q ≠ r - 1 := by
          intro hd
          have hdm := Nat.div_add_mod l P.Q
          rw [hd, Nat.mul_comm] at hdm
          unfold bonds at hl
          omega
        have hp0 : (P.env r hp base).p l = 0 := by
          rw [env_p P hp base hlN]
          unfold rate
          dsimp only
          rw [if_neg h1, if_neg hdiv]
        exact bal_K_switch_zero (P.env r hp base) l hbI
          (not_real_mem_env_H P hp base l hbI) (not_real_mem_env_H P hp base (l + 1) hbI) hp0)
  rw [zero_add, env_H_zero P hp base, env_H_after_seam P hp base hr] at hbal
  exact hbal

private lemma turn_eq_mul_before_switches (hr : 1 ≤ r) (y x : TSlots (k + 1) L B) :
    Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base y x =
      (1 - θ) * (P.env r hp base).T 0 (P.bonds r + P.c) y x := by
  rw [turnMatrix_eq_env_T (P.ma r) (P.mb r) (fun _ => P.ne _) (P.rate r δ θ) hp
    (realSlots (k + 1) L B) 0 base]
  change (P.env r hp base).T 0 (P.last r + 1) y x = _
  rw [← bonds_add_c_add_n P hr, Env.T_add, zero_add]
  let e : Fin P.n → TSlots (k + 1) L B := fun i => ((P.slot i).1, Sum.inl (P.slot i).2)
  have he : Function.Injective e := by
    intro i j hij
    apply P.slot.injective
    have h1 : (e i).1 = (e j).1 := congrArg Prod.fst hij
    have h2 : (e i).2 = (e j).2 := congrArg Prod.snd hij
    exact Prod.ext h1 (Sum.inl.inj h2)
  have hsurj : ∀ v ∈ (P.env r hp base).I, ∃ i : Fin P.n, v = e i := by
    rintro ⟨u, s⟩ ⟨β, hs⟩
    dsimp only at hs
    subst hs
    exact ⟨P.slot.symm (u, β), by simp [e]⟩
  have hinfo : ∀ i < P.n,
      let l := P.bonds r + P.c + i
      ∃ hl : l < P.last r + 1, l % P.Q = P.q + P.c + i ∧ l / P.Q = r - 1 := by
    intro i hi
    have hl : P.bonds r + P.c + i < P.last r + 1 := by
      have := bonds_add_c_add_n P hr; omega
    have heq : P.bonds r + P.c + i = (r - 1) * P.Q + (P.q + P.c + i) := by
      unfold bonds; omega
    have hlt : P.q + P.c + i < P.Q := by unfold Q; omega
    exact ⟨hl, by rw [heq, mul_add_mod hlt], by rw [heq, mul_add_div hlt]⟩
  have ha : ∀ i : Fin P.n, (P.env r hp base).a (P.bonds r + P.c + i.val) = e i := by
    intro i
    obtain ⟨hl, hmod, _⟩ := hinfo i.val i.isLt
    rw [env_a P hp base hl, hmod]
    exact (P.switch i).1
  have hbI : ∀ i < P.n, (P.env r hp base).b (P.bonds r + P.c + i) ∉ (P.env r hp base).I := by
    intro i hi
    obtain ⟨hl, hmod, _⟩ := hinfo i hi
    change (P.env r hp base).b _ ∉ realSlots (k + 1) L B
    rw [env_b P hp base hl, hmod]
    have hb := (P.switch ⟨i, hi⟩).2
    dsimp only at hb
    rw [hb]
    rintro ⟨β, hβ⟩; cases hβ
  have hbH : ∀ i < P.n,
      (P.env r hp base).b (P.bonds r + P.c + i) ∈ (P.env r hp base).H (P.bonds r + P.c + i) ∧
      (P.env r hp base).b (P.bonds r + P.c + i) ∈ (P.env r hp base).H (P.bonds r + P.c + i + 1) := by
    intro i hi
    exact ⟨not_real_mem_env_H P hp base _ (hbI i hi), not_real_mem_env_H P hp base _ (hbI i hi)⟩
  have hpθ : ∀ i < P.n, (P.env r hp base).p (P.bonds r + P.c + i) = θ := by
    intro i hi
    obtain ⟨hl, hmod, hdiv⟩ := hinfo i hi
    rw [env_p P hp base hl]
    unfold rate
    dsimp only
    rw [hmod, hdiv, if_neg (by omega), if_pos rfl, if_neg (by omega)]
  have hM : ∀ y' x', (P.env r hp base).T 0 (P.bonds r + P.c) y' x' ≠ 0 →
      y' ∈ (P.env r hp base).H (P.bonds r + P.c) ∩ (P.env r hp base).I := by
    intro y' x' hne
    rw [env_H_after_seam P hp base hr]
    exact ((bal_before_switches P hp base hr).supp y' x' hne).2
  exact switch_block_full (P.env r hp base) (P.bonds r + P.c) P.n e he hsurj θ ha hbI hbH hpθ _ hM y x

private lemma track_real (hr : 1 ≤ r) (i : P.Hole r base) {m : ℕ} (hm : m ≤ P.bonds r) :
    P.track r hp base i.1 m ∈ realSlots (k + 1) L B := by
  unfold track
  induction m with
  | zero => exact i.2.2
  | succ m ih =>
    have hmI : (P.env r hp base).line i.1 m ∈ realSlots (k + 1) L B := ih (by omega)
    have hlN : m < P.last r + 1 := by
      have := bonds_add_c_add_n P hr; omega
    simp only [Env.line]
    by_cases hmix : (P.env r hp base).Mixed m
    · rw [if_pos hmix]
      have hltQ : m % P.Q < P.Q := Nat.mod_lt m (Q_pos P)
      by_cases h1 : m % P.Q < P.q
      · have ha : (P.env r hp base).a m ∈ (P.env r hp base).I := by
          change (P.env r hp base).a m ∈ realSlots (k + 1) L B
          rw [env_a P hp base hlN]; exact (P.pattern.real _ h1).1
        have hb : (P.env r hp base).b m ∈ (P.env r hp base).I := by
          change (P.env r hp base).b m ∈ realSlots (k + 1) L B
          rw [env_b P hp base hlN]; exact (P.pattern.real _ h1).2
        exact move_mem_I (P.env r hp base) m ha hb hmI
      · by_cases h2 : m % P.Q < P.q + P.c
        · have hqm : P.q + (m % P.Q - P.q) = m % P.Q := by omega
          have hs := P.seam (m % P.Q - P.q) (by omega)
          have ha : (P.env r hp base).a m ∈ (P.env r hp base).I := by
            change (P.env r hp base).a m ∈ realSlots (k + 1) L B
            rw [env_a P hp base hlN, ← hqm]; exact hs.2.1
          have hb : (P.env r hp base).b m ∈ (P.env r hp base).I := by
            change (P.env r hp base).b m ∈ realSlots (k + 1) L B
            rw [env_b P hp base hlN, ← hqm]; exact hs.2.2.1
          exact move_mem_I (P.env r hp base) m ha hb hmI
        · have hidx : m % P.Q - P.q - P.c < P.n := by
            have hQ : P.Q = P.q + P.c + P.n := rfl
            omega
          have hqcm : P.q + P.c + (⟨m % P.Q - P.q - P.c, hidx⟩ : Fin P.n).val = m % P.Q := by
            dsimp only; omega
          have hbI : (P.env r hp base).b m ∉ realSlots (k + 1) L B := by
            rw [env_b P hp base hlN, ← hqcm, (P.switch ⟨m % P.Q - P.q - P.c, hidx⟩).2]
            rintro ⟨β, hβ⟩; cases hβ
          have hbH := not_real_mem_env_H P hp base m hbI
          have hbH' := not_real_mem_env_H P hp base (m + 1) hbI
          have haH : (P.env r hp base).a m ∉ (P.env r hp base).H m := by
            intro haH'
            exact hmix (iff_of_true haH' hbH)
          have hc := switch_coin_false (P.env r hp base) m hbH' haH
          simp [Env.move, hc, hmI]
    · rw [if_neg hmix]
      exact hmI

end TorusHelpers

/-- **One turn is doubly stochastic** on the holes. -/
theorem step_stochastic (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1) (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) :
    Blocks.IsDoublyStochastic (P.step r δ θ base) := by
  have hθne : 1 - θ ≠ 0 := by linarith
  have hM := bal_before_switches P hp base hr
  have hstep : ∀ i j : P.Hole r base,
      P.step r δ θ base i j = (P.env r hp base).T 0 (P.bonds r + P.c) j.1 i.1 := by
    intro i j
    unfold step
    rw [turn_eq_mul_before_switches P hp base hr j.1 i.1, ← mul_assoc, inv_mul_cancel₀ hθne, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [hstep]
    exact hM.nonneg j.1 i.1
  · intro i
    simp_rw [hstep]
    refine Eq.trans ?_ (hM.col i.1 i.2)
    exact sum_subtype_eq (f := fun y => (P.env r hp base).T 0 (P.bonds r + P.c) y i.1)
      (fun y hy => by by_contra hne; exact hy (hM.supp y i.1 hne).2)
  · intro j
    simp_rw [hstep]
    refine Eq.trans ?_ (hM.row j.1 j.2)
    exact sum_subtype_eq (f := fun x => (P.env r hp base).T 0 (P.bonds r + P.c) j.1 x)
      (fun x hx => by by_contra hne; exact hx (hM.supp j.1 x hne).1)

/-- The transition matrix of a full period lives on the holes. -/
theorem turn_eq (hr : 1 ≤ r) (hθ : 0 ≤ θ ∧ θ < 1)
    (hp : ∀ t, 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1) (v v' : TSlots (k + 1) L B) :
    Field.turnMatrix (P.ma r) (P.mb r) (P.rate r δ θ) (realSlots (k + 1) L B) 0 base v' v =
      if h : (v ∈ P.holes r base ∧ v ∈ realSlots (k + 1) L B) ∧
        (v' ∈ P.holes r base ∧ v' ∈ realSlots (k + 1) L B) then
        (1 - θ) * P.step r δ θ base ⟨v, h.1⟩ ⟨v', h.2⟩ else 0 := by
  have hθne : 1 - θ ≠ 0 := by linarith
  split_ifs with h
  · unfold step
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hθne, one_mul]
  · rw [turn_eq_mul_before_switches P hp base hr v' v]
    have hM := bal_before_switches P hp base hr
    have h0 : (P.env r hp base).T 0 (P.bonds r + P.c) v' v = 0 := by
      by_contra hne; exact h (hM.supp v' v hne)
    rw [h0, mul_zero]

/-- The line of a real hole stays on real slots, and only marks move it. -/
theorem track_move (hr : 1 ≤ r) (hs : P.Sane r δ θ base) (i : P.Hole r base) {l : ℕ}
    (hl : l < P.bonds r) : P.track r hp base i.1 l ∈ realSlots (k + 1) L B ∧
      P.track r hp base i.1 (l + 1) ∈ realSlots (k + 1) L B ∧
      (P.track r hp base i.1 (l + 1) ≠ P.track r hp base i.1 l →
        ∃ t : Fin (P.last r + 1), t.val = l ∧ P.Mark r base t ∧ P.At r t (P.track r hp base i.1 l).1 ∧
          P.At r t (P.track r hp base i.1 (l + 1)).1) := by
  refine ⟨track_real P hp base hr i (by omega), track_real P hp base hr i (by omega), ?_⟩
  intro hne
  have hlN : l < P.last r + 1 := by
    have := bonds_add_c_add_n P hr; omega
  let t : Fin (P.last r + 1) := ⟨l, hlN⟩
  obtain ⟨_, hcoin, hpos⟩ := line_step_ne (P.env r hp base) i.1 l hne
  have hbt : base t = true := by
    rw [env_coin P hp base hlN] at hcoin
    exact hcoin
  have hq : t.val % P.Q < P.q := by
    by_contra hge
    have hdiv : t.val / P.Q ≠ r - 1 := by
      intro hd
      have hdm := Nat.div_add_mod l P.Q
      dsimp only [t] at hge hd
      rw [hd, Nat.mul_comm] at hdm
      unfold bonds at hl
      omega
    have hrate : P.rate r δ θ t = 0 := by
      unfold rate
      rw [if_neg hge, if_neg hdiv]
    have hbf := hs.1 t hrate
    rw [hbt] at hbf
    cases hbf
  have ha : (P.env r hp base).a l = P.ma r t := by
    rw [env_a P hp base hlN]; rfl
  have hb : (P.env r hp base).b l = P.mb r t := by
    rw [env_b P hp base hlN]; rfl
  refine ⟨t, rfl, ⟨hq, hbt⟩, ?_, ?_⟩
  · unfold At track
    rcases hpos with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [← ha, ← h1]
    · right; rw [← hb, ← h1]
  · unfold At track
    rcases hpos with ⟨_, h2⟩ | ⟨_, h2⟩
    · right; rw [← hb, ← h2]
    · left; rw [← ha, ← h2]

/-- The seam keeps the site and leads to a hole. -/
theorem carry_site (hr : 1 ≤ r) (i : P.Hole r base) {j : TSlots (k + 1) L B}
    (h : P.Carry r hp base i.1 j) : j.1 = (P.track r hp base i.1 (P.bonds r)).1 ∧
      j ∈ P.holes r base ∧ j ∈ realSlots (k + 1) L B := by
  have hiH : i.1 ∈ (P.env r hp base).H 0 := by
    rw [env_H_zero P hp base]; exact i.2.1
  have hx : P.track r hp base i.1 (P.bonds r) ∈
      (P.env r hp base).H (P.bonds r) ∩ (P.env r hp base).I :=
    ⟨(P.env r hp base).line_mem hiH (P.bonds r), track_real P hp base hr i (le_refl _)⟩
  have hf : ∀ t < P.c,
      ((P.env r hp base).a (P.bonds r + t)).1 = ((P.env r hp base).b (P.bonds r + t)).1 := by
    intro t ht
    have hl : P.bonds r + t < P.last r + 1 := by
      have := bonds_add_c_add_n P hr; omega
    have hmod : (P.bonds r + t) % P.Q = P.q + t := by
      have heq : P.bonds r + t = (r - 1) * P.Q + (P.q + t) := by
        unfold bonds; omega
      rw [heq, mul_add_mod (by unfold Q; omega)]
    rw [env_a P hp base hl, env_b P hp base hl, hmod]
    exact (P.seam t ht).1
  obtain ⟨hsite, hjmem⟩ := T_keep_inv (P.env r hp base) Prod.fst (P.bonds r) P.c hf hx h
  rw [env_H_after_seam P hp base hr] at hjmem
  exact ⟨hsite, hjmem.1, hjmem.2⟩

end HeisenbergDyson.Torus.TorusRound
