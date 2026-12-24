-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# Moments of sums over the exposed strands of one slice

`O ω` is the random set of the exposed slots of one slice. At most three given slots all belong to it
with probability at most `lam` to their number. A slot is alone if no other slot of `O ω` lies within
distance `R` of it; then its factor `fac` is `η`, otherwise `1`.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Moments

variable {d : ℕ} {Ω V : Type} [Fintype Ω] [Fintype V]

/-- The factor `η` for a slot that is alone. -/
def fac (site : V → Fin d → ℤ) (O : Finset V) (R η : ℝ) (α : V) : ℝ :=
  if ∀ o ∈ O, o ≠ α → R < ‖site o - site α‖ then η else 1

/-- The pin bound for at most three slots. -/
def Sparse (μ : Ω → ℝ) (O : Ω → Finset V) (lam : ℝ) : Prop :=
  ∀ J : Finset V, J.card ≤ 3 → ∑ ω, μ ω * (if J ⊆ O ω then 1 else 0) ≤ lam ^ J.card

variable {μ : Ω → ℝ} {O : Ω → Finset V} {lam : ℝ}

private lemma sum_subset_eq_sum_ite (s : Finset V) (g : V → ℝ) :
    ∑ α ∈ s, g α = ∑ α, (if α ∈ s then (1 : ℝ) else 0) * g α := by
  symm
  calc
    ∑ α, (if α ∈ s then (1 : ℝ) else 0) * g α
      = ∑ α ∈ s, (if α ∈ s then (1 : ℝ) else 0) * g α := by
          symm
          refine Finset.sum_subset (Finset.subset_univ s) fun α _ hα => ?_
          simp [hα]
    _ = ∑ α ∈ s, g α := by
          refine Finset.sum_congr rfl fun α hα => ?_
          simp [hα]

private lemma sum_ite_mem_const (s : Finset V) (c : ℝ) :
    ∑ α, (if α ∈ s then c else 0) = (s.card : ℝ) * c := by
  calc
    ∑ α, (if α ∈ s then c else 0)
      = ∑ α ∈ s, (if α ∈ s then c else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ s) fun α _ hα => ?_
          simp [hα]
    _ = ∑ _α ∈ s, c := Finset.sum_congr rfl fun α hα => by simp [hα]
    _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_ite_eq_diag (α : V) (g : V → ℝ) :
    ∑ α', (if α = α' then g α' else 0) = g α := by
  calc
    ∑ α', (if α = α' then g α' else 0)
      = ∑ α' ∈ ({α} : Finset V), (if α = α' then g α' else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun α' _ hα' => ?_
          have hne : α ≠ α' := by
            simp only [Finset.mem_singleton] at hα'
            exact Ne.symm hα'
          simp [hne]
    _ = g α := by simp

private lemma one_le_sum_ite_of_mem (s O : Finset V) {o₀ : V}
    (ho₀s : o₀ ∈ s) (ho₀O : o₀ ∈ O) :
    (1 : ℝ) ≤ ∑ o ∈ s, (if o ∈ O then (1 : ℝ) else 0) := by
  have hnonneg : ∀ o ∈ s, (0 : ℝ) ≤ (if o ∈ O then (1 : ℝ) else 0) := by
    intro o _
    split_ifs <;> norm_num
  have hle : (if o₀ ∈ O then (1 : ℝ) else 0) ≤ ∑ o ∈ s, (if o ∈ O then (1 : ℝ) else 0) :=
    Finset.single_le_sum hnonneg ho₀s
  rwa [if_pos ho₀O] at hle

private lemma sparse_one (h : Sparse μ O lam) (α : V) :
    ∑ ω, μ ω * (if α ∈ O ω then (1 : ℝ) else 0) ≤ lam := by
  have hcard : ({α} : Finset V).card = 1 := Finset.card_singleton α
  have h1 := h {α} (by omega)
  rw [hcard, pow_one] at h1
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases ha : α ∈ O ω <;> simp [Finset.singleton_subset_iff, ha]

private lemma sparse_two (h : Sparse μ O lam) {α α' : V} (hne : α ≠ α') :
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α' ∈ O ω then (1 : ℝ) else 0)) ≤
      lam ^ 2 := by
  have hcard : ({α, α'} : Finset V).card = 2 := Finset.card_pair hne
  have h2 := h {α, α'} (by omega)
  rw [hcard] at h2
  refine le_trans (le_of_eq ?_) h2
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases ha : α ∈ O ω <;> by_cases hb : α' ∈ O ω <;>
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb]

private lemma sparse_three (h : Sparse μ O lam) {α α' o : V}
    (h12 : α ≠ α') (h13 : α ≠ o) (h23 : α' ≠ o) :
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
      (if α' ∈ O ω then (1 : ℝ) else 0) * (if o ∈ O ω then (1 : ℝ) else 0)) ≤ lam ^ 3 := by
  have hcard : ({α, α', o} : Finset V).card = 3 := by
    have hdisj : Disjoint ({α} : Finset V) {α', o} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_singleton] at hx1
      subst hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with h1 | h2
      · exact h12 h1
      · exact h13 h2
    have hunion : ({α, α', o} : Finset V) = {α} ∪ {α', o} := by
      ext x
      simp
      exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    have h12' : ({α, α', o} : Finset V).card = 1 + 2 := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_pair h23]
    omega
  have h3 := h {α, α', o} (by omega)
  rw [hcard] at h3
  refine le_trans (le_of_eq ?_) h3
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases ha : α ∈ O ω <;> by_cases hb : α' ∈ O ω <;> by_cases hc : o ∈ O ω <;>
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb, hc]

private lemma sparse_pair_le (h : Sparse μ O lam) (α α' : V) :
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α' ∈ O ω then (1 : ℝ) else 0)) ≤
      (if α = α' then lam else 0) + lam ^ 2 := by
  by_cases hEq : α = α'
  · subst hEq
    have h1 : ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
        (if α ∈ O ω then (1 : ℝ) else 0)) ≤ lam := by
      refine le_trans (le_of_eq ?_) (sparse_one h α)
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hmem : α ∈ O ω <;> simp [hmem]
    rw [if_pos rfl]
    linarith [sq_nonneg lam]
  · rw [if_neg hEq, zero_add]
    exact sparse_two h hEq

private def near (site : V → Fin d → ℤ) (R : ℝ) (α : V) : Finset V :=
  Finset.univ.filter fun o => o ≠ α ∧ ‖site o - site α‖ ≤ R

private lemma card_near_le (site : V → Fin d → ℤ) (R : ℝ) {K : ℕ}
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K) (α : V) :
    (near site R α).card ≤ K := by
  refine le_trans (Finset.card_le_card ?_) (hK α)
  intro o ho
  simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
  exact ho.2

private lemma mem_near_comm (site : V → Fin d → ℤ) (R : ℝ) (α α' : V) :
    α' ∈ near site R α ↔ α ∈ near site R α' := by
  simp only [near, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1.symm, by rwa [norm_sub_rev]⟩

private lemma fac_nonneg (site : V → Fin d → ℤ) (O : Finset V) (R η : ℝ) (hη : 0 ≤ η) (α : V) :
    0 ≤ fac site O R η α := by
  unfold fac
  split_ifs <;> linarith

private lemma fac_le_one (site : V → Fin d → ℤ) (O : Finset V) (R η : ℝ) (hη1 : η ≤ 1) (α : V) :
    fac site O R η α ≤ 1 := by
  unfold fac
  split_ifs <;> linarith

private lemma fac_le_eta_add_sum (site : V → Fin d → ℤ) (O : Finset V) (R η : ℝ) (hη : 0 ≤ η)
    (α : V) :
    fac site O R η α ≤ η + ∑ o ∈ near site R α, (if o ∈ O then (1 : ℝ) else 0) := by
  unfold fac
  split_ifs with h
  · have hnonneg : 0 ≤ ∑ o ∈ near site R α, (if o ∈ O then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  · push_neg at h
    rcases h with ⟨o₀, ho₀O, ho₀ne, ho₀R⟩
    have ho₀mem : o₀ ∈ near site R α := by
      simp [near, ho₀ne, ho₀R]
    have h1 : (1 : ℝ) ≤ ∑ o ∈ near site R α, (if o ∈ O then (1 : ℝ) else 0) :=
      one_le_sum_ite_of_mem (near site R α) O ho₀mem ho₀O
    linarith

private lemma fac_mul_fac_le (site : V → Fin d → ℤ) (O : Finset V) (R η : ℝ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (α α' : V) :
    fac site O R η α * fac site O R η α' ≤
      η ^ 2 + (∑ o ∈ near site R α, (if o ∈ O then (1 : ℝ) else 0)) +
        (∑ o ∈ near site R α', (if o ∈ O then (1 : ℝ) else 0)) := by
  have hs1 : 0 ≤ ∑ o ∈ near site R α, (if o ∈ O then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hs2 : 0 ≤ ∑ o ∈ near site R α', (if o ∈ O then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hf1 := fac_nonneg site O R η hη α
  have hf2 := fac_le_one site O R η hη1 α
  have hf3 := fac_nonneg site O R η hη α'
  have hf4 := fac_le_one site O R η hη1 α'
  have hprod : fac site O R η α * fac site O R η α' ≤ 1 := by nlinarith
  by_cases ha : ∀ o ∈ O, o ≠ α → R < ‖site o - site α‖
  · by_cases hb : ∀ o ∈ O, o ≠ α' → R < ‖site o - site α'‖
    · have : fac site O R η α * fac site O R η α' = η ^ 2 := by
        unfold fac
        rw [if_pos ha, if_pos hb]
        ring
      linarith
    · push_neg at hb
      rcases hb with ⟨o₀, ho₀O, ho₀ne, ho₀R⟩
      have ho₀mem : o₀ ∈ near site R α' := by
        simp [near, ho₀ne, ho₀R]
      have h1 : (1 : ℝ) ≤ ∑ o ∈ near site R α', (if o ∈ O then (1 : ℝ) else 0) :=
        one_le_sum_ite_of_mem (near site R α') O ho₀mem ho₀O
      nlinarith [sq_nonneg η]
  · push_neg at ha
    rcases ha with ⟨o₀, ho₀O, ho₀ne, ho₀R⟩
    have ho₀mem : o₀ ∈ near site R α := by
      simp [near, ho₀ne, ho₀R]
    have h1 : (1 : ℝ) ≤ ∑ o ∈ near site R α, (if o ∈ O then (1 : ℝ) else 0) :=
      one_le_sum_ite_of_mem (near site R α) O ho₀mem ho₀O
    nlinarith [sq_nonneg η]

private lemma sum_near_two (h : Sparse μ O lam) (site : V → Fin d → ℤ) {R : ℝ} {K : ℕ}
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K) (α : V) :
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
      ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0)) ≤ (K : ℝ) * lam ^ 2 := by
  calc
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
        ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0))
      = ∑ o ∈ near site R α,
          ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if o ∈ O ω then (1 : ℝ) else 0)) := by
          trans ∑ ω, ∑ o ∈ near site R α,
              μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if o ∈ O ω then (1 : ℝ) else 0))
          · refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [Finset.mul_sum]
          · exact Finset.sum_comm
    _ ≤ ∑ _o ∈ near site R α, lam ^ 2 := by
          refine Finset.sum_le_sum fun o ho => ?_
          have hne : α ≠ o := by
            simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at ho
            exact ho.1.symm
          exact sparse_two h hne
    _ = ((near site R α).card : ℝ) * lam ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * lam ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_near_le site R hK α)) (sq_nonneg lam)

private lemma sum_near_three (hlam : 0 ≤ lam) (h : Sparse μ O lam)
    (site : V → Fin d → ℤ) {R : ℝ} {K : ℕ}
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K)
    {α α' : V} (hfar : R < ‖site α' - site α‖) (hne : α ≠ α') :
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α' ∈ O ω then (1 : ℝ) else 0) *
      ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0)) ≤ (K : ℝ) * lam ^ 3 := by
  calc
    ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α' ∈ O ω then (1 : ℝ) else 0) *
        ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0))
      = ∑ o ∈ near site R α, ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
          (if α' ∈ O ω then (1 : ℝ) else 0) * (if o ∈ O ω then (1 : ℝ) else 0)) := by
          trans ∑ ω, ∑ o ∈ near site R α, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
              (if α' ∈ O ω then (1 : ℝ) else 0) * (if o ∈ O ω then (1 : ℝ) else 0))
          · refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [Finset.mul_sum]
          · exact Finset.sum_comm
    _ ≤ ∑ _o ∈ near site R α, lam ^ 3 := by
          refine Finset.sum_le_sum fun o ho => ?_
          simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at ho
          have h13 : α ≠ o := ho.1.symm
          have h23 : α' ≠ o := by
            intro heq
            subst heq
            linarith [ho.2]
          exact sparse_three h hne h13 h23
    _ = ((near site R α).card : ℝ) * lam ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * lam ^ 3 := by
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_near_le site R hK α)) (pow_nonneg hlam 3)

private lemma kern_le_one (hd : 2 ≤ d) (u v : Fin d → ℤ) : kern u v ≤ 1 := by
  unfold kern
  have h1 : (1 : ℝ) ≤ 1 + ‖u - v‖ := by linarith [norm_nonneg (u - v)]
  have h2 : 2 - (d : ℝ) ≤ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 h2

private lemma energy_pair_bound (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) (hlam : 0 ≤ lam)
    (h : Sparse μ O lam) (site : V → Fin d → ℤ) {R η : ℝ} {K : ℕ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K)
    (f : V → ℝ) (hf : ∀ α, 0 ≤ f α) (α α' : V) :
    (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α' ∈ O ω then (1 : ℝ) else 0) *
      (fac site (O ω) R η α * fac site (O ω) R η α'))) *
      (f α * f α' * kern (site α) (site α')) ≤
      (if α = α' then lam * f α ^ 2 else 0) +
      (if α' ∈ near site R α then lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) else 0) +
      (η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3) * (f α * f α' * kern (site α) (site α')) := by
  have hkpos : 0 ≤ kern (site α) (site α') := le_of_lt (kern_pos _ _)
  have hkle : kern (site α) (site α') ≤ 1 := kern_le_one hd _ _
  have hff : 0 ≤ f α * f α' := mul_nonneg (hf α) (hf α')
  have hffk : 0 ≤ f α * f α' * kern (site α) (site α') := mul_nonneg hff hkpos
  have hA : 0 ≤ if α = α' then lam * f α ^ 2 else 0 := by
    split_ifs
    · exact mul_nonneg hlam (sq_nonneg (f α))
    · exact le_rfl
  have hB : 0 ≤ if α' ∈ near site R α then lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) else 0 := by
    split_ifs
    · exact mul_nonneg (sq_nonneg lam) (by linarith [sq_nonneg (f α), sq_nonneg (f α')])
    · exact le_rfl
  have hC : 0 ≤ (η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3) *
      (f α * f α' * kern (site α) (site α')) := by
    refine mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg η) (sq_nonneg lam)) ?_) hffk
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K)) (pow_nonneg hlam 3)
  have hfac_prod : ∀ ω, fac site (O ω) R η α * fac site (O ω) R η α' ≤ 1 := fun ω => by
    have h1 := fac_nonneg site (O ω) R η hη α
    have h2 := fac_le_one site (O ω) R η hη1 α
    have h3 := fac_nonneg site (O ω) R η hη α'
    have h4 := fac_le_one site (O ω) R η hη1 α'
    nlinarith
  by_cases hEq : α = α'
  · subst hEq
    have hT : ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α ∈ O ω then (1 : ℝ) else 0) *
        (fac site (O ω) R η α * fac site (O ω) R η α)) ≤ lam := by
      refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (sparse_one h α)
      by_cases hm : α ∈ O ω
      · rw [if_pos hm]
        nlinarith [hμ ω, hfac_prod ω]
      · simp [hm]
    have h1 : (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α ∈ O ω then (1 : ℝ) else 0) *
        (fac site (O ω) R η α * fac site (O ω) R η α))) *
        (f α * f α * kern (site α) (site α)) ≤ lam * f α ^ 2 := by
      calc
        _ ≤ lam * (f α * f α * kern (site α) (site α)) := mul_le_mul_of_nonneg_right hT hffk
        _ ≤ lam * (f α * f α * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle hff) hlam
        _ = lam * f α ^ 2 := by ring
    rw [if_pos rfl]
    linarith
  · by_cases hnear : α' ∈ near site R α
    · have hT : ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) * (if α' ∈ O ω then (1 : ℝ) else 0) *
          (fac site (O ω) R η α * fac site (O ω) R η α')) ≤ lam ^ 2 := by
        refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (sparse_two h hEq)
        refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
        by_cases ha : α ∈ O ω <;> by_cases hb : α' ∈ O ω
        · rw [if_pos ha, if_pos hb]
          linarith [hfac_prod ω]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      have h1 : (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
          (if α' ∈ O ω then (1 : ℝ) else 0) *
          (fac site (O ω) R η α * fac site (O ω) R η α'))) *
          (f α * f α' * kern (site α) (site α')) ≤
          lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) := by
        calc
          _ ≤ lam ^ 2 * (f α * f α' * kern (site α) (site α')) :=
              mul_le_mul_of_nonneg_right hT hffk
          _ ≤ lam ^ 2 * (f α * f α' * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle hff) (sq_nonneg lam)
          _ ≤ lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam)
              nlinarith [sq_nonneg (f α - f α')]
      rw [if_pos hnear]
      linarith
    · have hfar : R < ‖site α' - site α‖ := by
        simp only [near, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnear
        exact hnear (Ne.symm hEq)
      have hT : ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
          (if α' ∈ O ω then (1 : ℝ) else 0) *
          (fac site (O ω) R η α * fac site (O ω) R η α')) ≤
          η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3 := by
        calc
          _ ≤ ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
              (if α' ∈ O ω then (1 : ℝ) else 0) *
              (η ^ 2 + (∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0)) +
                (∑ o ∈ near site R α', (if o ∈ O ω then (1 : ℝ) else 0)))) := by
                refine Finset.sum_le_sum fun ω _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
                refine mul_le_mul_of_nonneg_left (fac_mul_fac_le site (O ω) R η hη hη1 α α') ?_
                split_ifs <;> norm_num
          _ = η ^ 2 * (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
                (if α' ∈ O ω then (1 : ℝ) else 0))) +
              (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
                (if α' ∈ O ω then (1 : ℝ) else 0) *
                ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0))) +
              (∑ ω, μ ω * ((if α' ∈ O ω then (1 : ℝ) else 0) *
                (if α ∈ O ω then (1 : ℝ) else 0) *
                ∑ o ∈ near site R α', (if o ∈ O ω then (1 : ℝ) else 0))) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun ω _ => ?_
                ring
          _ ≤ η ^ 2 * lam ^ 2 + (K : ℝ) * lam ^ 3 + (K : ℝ) * lam ^ 3 := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_left (sparse_two h hEq) (sq_nonneg η)
                · exact sum_near_three hlam h site hK hfar hEq
                · exact sum_near_three hlam h site hK (by rwa [norm_sub_rev]) (Ne.symm hEq)
          _ = η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3 := by ring
      have h1 := mul_le_mul_of_nonneg_right hT hffk
      linarith

private lemma sum_near_diag_le (site : V → Fin d → ℤ) {R : ℝ} {K : ℕ}
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K)
    (f : V → ℝ) :
    ∑ α, ∑ α', (if α' ∈ near site R α then lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) else 0) ≤
      (K : ℝ) * lam ^ 2 * ∑ α, f α ^ 2 := by
  have hhalf : ∀ g : V → ℝ, (∀ α, 0 ≤ g α) →
      ∑ α, ∑ α', (if α' ∈ near site R α then g α else 0) ≤ (K : ℝ) * ∑ α, g α := by
    intro g hg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [sum_ite_mem_const]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_near_le site R hK α)) (hg α)
  have hsplit :
      ∑ α, ∑ α', (if α' ∈ near site R α then lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) else 0) =
        (∑ α, ∑ α', (if α' ∈ near site R α then lam ^ 2 * (f α ^ 2 / 2) else 0)) +
        (∑ α, ∑ α', (if α' ∈ near site R α then lam ^ 2 * (f α' ^ 2 / 2) else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have h1 := hhalf (fun α => lam ^ 2 * (f α ^ 2 / 2))
    (fun α => mul_nonneg (sq_nonneg lam) (div_nonneg (sq_nonneg (f α)) (by norm_num)))
  have h2 : ∑ α, ∑ α', (if α' ∈ near site R α then lam ^ 2 * (f α' ^ 2 / 2) else 0) =
      ∑ α', ∑ α, (if α ∈ near site R α' then lam ^ 2 * (f α' ^ 2 / 2) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun α _ => ?_
    by_cases hmem : α' ∈ near site R α
    · have hmem' : α ∈ near site R α' := (mem_near_comm site R α α').mp hmem
      simp [hmem, hmem']
    · have hmem' : α ∉ near site R α' := mt (mem_near_comm site R α α').mpr hmem
      simp [hmem, hmem']
  rw [h2]
  have h2' := hhalf (fun α' => lam ^ 2 * (f α' ^ 2 / 2))
    (fun α' => mul_nonneg (sq_nonneg lam) (div_nonneg (sq_nonneg (f α')) (by norm_num)))
  have hsum : (K : ℝ) * (∑ α, lam ^ 2 * (f α ^ 2 / 2)) +
      (K : ℝ) * (∑ α, lam ^ 2 * (f α ^ 2 / 2)) = (K : ℝ) * lam ^ 2 * ∑ α, f α ^ 2 := by
    have : ∑ α, lam ^ 2 * (f α ^ 2 / 2) = (lam ^ 2 / 2) * ∑ α, f α ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    rw [this]
    ring
  linarith

private lemma cauchy_schwarz_weighted (hμ : ∀ ω, 0 ≤ μ ω) (A B : Ω → ℝ) :
    (∑ ω, μ ω * (A ω * B ω)) ^ 2 ≤
      (∑ ω, μ ω * A ω ^ 2) * (∑ ω, μ ω * B ω ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => Real.sqrt (μ ω) * A ω) (fun ω => Real.sqrt (μ ω) * B ω)
  have h1 : ∑ ω, (Real.sqrt (μ ω) * A ω) * (Real.sqrt (μ ω) * B ω) =
      ∑ ω, μ ω * (A ω * B ω) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc
      (Real.sqrt (μ ω) * A ω) * (Real.sqrt (μ ω) * B ω)
        = (Real.sqrt (μ ω) * Real.sqrt (μ ω)) * (A ω * B ω) := by ring
      _ = μ ω * (A ω * B ω) := by rw [Real.mul_self_sqrt (hμ ω)]
  have h2 : ∑ ω, (Real.sqrt (μ ω) * A ω) ^ 2 = ∑ ω, μ ω * A ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμ ω)]
  have h3 : ∑ ω, (Real.sqrt (μ ω) * B ω) ^ 2 = ∑ ω, μ ω * B ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμ ω)]
  rwa [h1, h2, h3] at hcs

theorem first_moment (h : Sparse μ O lam) (f : V → ℝ) (hf : ∀ α, 0 ≤ f α) :
    ∑ ω, μ ω * ∑ α ∈ O ω, f α ≤ lam * ∑ α, f α := by
  calc
    ∑ ω, μ ω * ∑ α ∈ O ω, f α
      = ∑ ω, ∑ α, (μ ω * (if α ∈ O ω then (1 : ℝ) else 0)) * f α := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [sum_subset_eq_sum_ite, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          ring
    _ = ∑ α, (∑ ω, μ ω * (if α ∈ O ω then (1 : ℝ) else 0)) * f α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
    _ ≤ ∑ α, lam * f α := by
          refine Finset.sum_le_sum fun α _ => ?_
          exact mul_le_mul_of_nonneg_right (sparse_one h α) (hf α)
    _ = lam * ∑ α, f α := by
          rw [Finset.mul_sum]

/-- `K` bounds the number of slots within distance `R` of a slot. -/
theorem first_moment_fac (hμ : ∀ ω, 0 ≤ μ ω) (hlam : 0 ≤ lam) (h : Sparse μ O lam)
    (site : V → Fin d → ℤ) {R η : ℝ} {K : ℕ} (hη : 0 ≤ η)
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K)
    (f : V → ℝ) (hf : ∀ α, 0 ≤ f α) :
    ∑ ω, μ ω * ∑ α ∈ O ω, fac site (O ω) R η α * f α ≤ (η * lam + K * lam ^ 2) * ∑ α, f α := by
  calc
    ∑ ω, μ ω * ∑ α ∈ O ω, fac site (O ω) R η α * f α
      ≤ ∑ ω, μ ω * ∑ α, (if α ∈ O ω then (1 : ℝ) else 0) *
          (η + ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0)) * f α := by
          refine Finset.sum_le_sum fun ω _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
          rw [sum_subset_eq_sum_ite]
          refine Finset.sum_le_sum fun α _ => ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hf α)
          exact mul_le_mul_of_nonneg_left (fac_le_eta_add_sum site (O ω) R η hη α)
            (by split_ifs <;> norm_num)
    _ = ∑ α, (η * (∑ ω, μ ω * (if α ∈ O ω then (1 : ℝ) else 0)) +
          ∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
            ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0))) * f α := by
          trans ∑ ω, ∑ α, (η * (μ ω * (if α ∈ O ω then (1 : ℝ) else 0)) +
              μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
                ∑ o ∈ near site R α, (if o ∈ O ω then (1 : ℝ) else 0))) * f α
          · refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ∑ α, (η * lam + (K : ℝ) * lam ^ 2) * f α := by
          refine Finset.sum_le_sum fun α _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (hf α)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (sparse_one h α) hη)
            (sum_near_two h site hK α)
    _ = (η * lam + K * lam ^ 2) * ∑ α, f α := by
          rw [Finset.mul_sum]

theorem second_moment (hμ : ∀ ω, 0 ≤ μ ω) (hlam : 0 ≤ lam) (h : Sparse μ O lam) (f : V → ℝ)
    (hf : ∀ α, 0 ≤ f α) :
    ∑ ω, μ ω * (∑ α ∈ O ω, f α) ^ 2 ≤ lam * ∑ α, f α ^ 2 + lam ^ 2 * (∑ α, f α) ^ 2 := by
  calc
    ∑ ω, μ ω * (∑ α ∈ O ω, f α) ^ 2
      = ∑ α, ∑ α', (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
          (if α' ∈ O ω then (1 : ℝ) else 0))) * (f α * f α') := by
          trans ∑ ω, ∑ α, ∑ α', (μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
              (if α' ∈ O ω then (1 : ℝ) else 0))) * (f α * f α')
          · refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, sum_subset_eq_sum_ite, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α' _ => ?_
            ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [Finset.sum_mul]
    _ ≤ ∑ α, ∑ α', ((if α = α' then lam else 0) + lam ^ 2) * (f α * f α') := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun α' _ => ?_
          exact mul_le_mul_of_nonneg_right (sparse_pair_le h α α') (mul_nonneg (hf α) (hf α'))
    _ = lam * ∑ α, f α ^ 2 + lam ^ 2 * (∑ α, f α) ^ 2 := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            calc
              ∑ α', (if α = α' then lam else 0) * (f α * f α')
                = ∑ α', (if α = α' then lam * (f α * f α') else 0) := by
                    refine Finset.sum_congr rfl fun α' _ => ?_
                    split_ifs <;> ring
              _ = lam * (f α * f α) := sum_ite_eq_diag α (fun α' => lam * (f α * f α'))
              _ = lam * f α ^ 2 := by ring
          · calc
              ∑ α, ∑ α', lam ^ 2 * (f α * f α')
                = ∑ α, lam ^ 2 * ∑ α', f α * f α' := by
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.mul_sum]
              _ = lam ^ 2 * ∑ α, ∑ α', f α * f α' := by
                    symm
                    rw [Finset.mul_sum]
              _ = lam ^ 2 * ∑ α, f α * ∑ α', f α' := by
                    congr 1
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.mul_sum]
              _ = lam ^ 2 * ((∑ α, f α) * (∑ α', f α')) := by
                    rw [Finset.sum_mul]
              _ = lam ^ 2 * (∑ α, f α) ^ 2 := by ring

/-- **The energy of the net masses.** -/
theorem energy_moment (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) (hlam : 0 ≤ lam) (h : Sparse μ O lam)
    (site : V → Fin d → ℤ) {R η : ℝ} {K : ℕ} (hR : 0 ≤ R) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hK : ∀ α, (Finset.univ.filter fun o => ‖site o - site α‖ ≤ R).card ≤ K)
    (f : V → ℝ) (hf : ∀ α, 0 ≤ f α) :
    ∑ ω, μ ω * ∑ α ∈ O ω, ∑ α' ∈ O ω, (fac site (O ω) R η α * f α) *
        (fac site (O ω) R η α' * f α') * kern (site α) (site α') ≤
      (lam + K * lam ^ 2) * ∑ α, f α ^ 2 +
        (η ^ 2 * lam ^ 2 + 2 * K * lam ^ 3) * ∑ α, ∑ α', f α * f α' * kern (site α) (site α') := by
  have hlhs :
      ∑ ω, μ ω * ∑ α ∈ O ω, ∑ α' ∈ O ω, (fac site (O ω) R η α * f α) *
        (fac site (O ω) R η α' * f α') * kern (site α) (site α') =
      ∑ α, ∑ α', (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
        (if α' ∈ O ω then (1 : ℝ) else 0) *
        (fac site (O ω) R η α * fac site (O ω) R η α'))) *
        (f α * f α' * kern (site α) (site α')) := by
    trans ∑ ω, ∑ α, ∑ α', (μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
        (if α' ∈ O ω then (1 : ℝ) else 0) *
        (fac site (O ω) R η α * fac site (O ω) R η α'))) *
        (f α * f α' * kern (site α) (site α'))
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [sum_subset_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [sum_subset_eq_sum_ite, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [Finset.sum_mul]
  rw [hlhs]
  calc
    ∑ α, ∑ α', (∑ ω, μ ω * ((if α ∈ O ω then (1 : ℝ) else 0) *
        (if α' ∈ O ω then (1 : ℝ) else 0) *
        (fac site (O ω) R η α * fac site (O ω) R η α'))) *
        (f α * f α' * kern (site α) (site α'))
      ≤ ∑ α, ∑ α', ((if α = α' then lam * f α ^ 2 else 0) +
          (if α' ∈ near site R α then lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) else 0) +
          (η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3) *
            (f α * f α' * kern (site α) (site α'))) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun α' _ => ?_
          exact energy_pair_bound hd hμ hlam h site hη hη1 hK f hf α α'
    _ = (∑ α, ∑ α', (if α = α' then lam * f α ^ 2 else 0)) +
        (∑ α, ∑ α', (if α' ∈ near site R α then lam ^ 2 * ((f α ^ 2 + f α' ^ 2) / 2) else 0)) +
        (∑ α, ∑ α', (η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3) *
          (f α * f α' * kern (site α) (site α'))) := by
          simp_rw [Finset.sum_add_distrib]
    _ ≤ lam * ∑ α, f α ^ 2 + (K : ℝ) * lam ^ 2 * ∑ α, f α ^ 2 +
        (η ^ 2 * lam ^ 2 + 2 * (K : ℝ) * lam ^ 3) *
          ∑ α, ∑ α', f α * f α' * kern (site α) (site α') := by
          refine add_le_add (add_le_add (le_of_eq ?_) (sum_near_diag_le site hK f)) (le_of_eq ?_)
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            exact sum_ite_eq_diag α (fun _ => lam * f α ^ 2)
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
    _ = (lam + K * lam ^ 2) * ∑ α, f α ^ 2 +
        (η ^ 2 * lam ^ 2 + 2 * K * lam ^ 3) *
          ∑ α, ∑ α', f α * f α' * kern (site α) (site α') := by ring

/-- Minkowski's inequality for a sum over `n` slices. -/
theorem second_moment_sum (hμ : ∀ ω, 0 ≤ μ ω) (n : ℕ) (X : ℕ → Ω → ℝ) (hX : ∀ i ω, 0 ≤ X i ω)
    (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (hsq : ∀ i < n, ∑ ω, μ ω * X i ω ^ 2 ≤ s i ^ 2) :
    ∑ ω, μ ω * (∑ i ∈ Finset.range n, X i ω) ^ 2 ≤ (∑ i ∈ Finset.range n, s i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω
    let S : ℝ := ∑ i ∈ Finset.range n, s i
    have hA2 : ∑ ω, μ ω * A ω ^ 2 ≤ S ^ 2 :=
      ih (fun i hi => hsq i (Nat.lt_succ_of_lt hi))
    have hXn2 : ∑ ω, μ ω * X n ω ^ 2 ≤ s n ^ 2 :=
      hsq n (Nat.lt_succ_self n)
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hs i
    have hSsn : 0 ≤ S * s n := mul_nonneg hS (hs n)
    have hXn2_nn : 0 ≤ ∑ ω, μ ω * X n ω ^ 2 :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)
    have hcross_sq : (∑ ω, μ ω * (A ω * X n ω)) ^ 2 ≤ (S * s n) ^ 2 := by
      calc
        (∑ ω, μ ω * (A ω * X n ω)) ^ 2
          ≤ (∑ ω, μ ω * A ω ^ 2) * (∑ ω, μ ω * X n ω ^ 2) :=
              cauchy_schwarz_weighted hμ A (X n)
        _ ≤ S ^ 2 * s n ^ 2 :=
              mul_le_mul hA2 hXn2 hXn2_nn (sq_nonneg S)
        _ = (S * s n) ^ 2 := by ring
    have hcross : ∑ ω, μ ω * (A ω * X n ω) ≤ S * s n := by
      by_contra hlt
      push_neg at hlt
      nlinarith
    have hexp : ∑ ω, μ ω * (∑ i ∈ Finset.range (n + 1), X i ω) ^ 2 =
        (∑ ω, μ ω * A ω ^ 2) + 2 * (∑ ω, μ ω * (A ω * X n ω)) +
          (∑ ω, μ ω * X n ω ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [A, Finset.sum_range_succ]
      ring
    have hSexp : (∑ i ∈ Finset.range (n + 1), s i) ^ 2 =
        S ^ 2 + 2 * (S * s n) + s n ^ 2 := by
      simp only [S, Finset.sum_range_succ]
      ring
    rw [hexp, hSexp]
    linarith

end HeisenbergDyson.Moments
