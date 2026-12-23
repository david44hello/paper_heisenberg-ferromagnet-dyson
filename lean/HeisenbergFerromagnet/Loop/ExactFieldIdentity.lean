-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ## 1. Bernoulli Avoidance Identity & Step 1 Fubini (eqs. (2.13)–(2.14)) -/

/-- Exact Bernoulli avoidance probability: summing `bernoulliPinProb z F` over subsets `F`
disjoint from `S` equals `z ^ S.card`. -/
private lemma sum_bernoulliPinProb_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (z : ℝ) (S : Finset α) :
    ∑ F : Finset α, (if Disjoint F S then bernoulliPinProb z F else 0) = z ^ S.card := by
  have hdisj : ∀ F : Finset α, Disjoint F S ↔ F ⊆ Sᶜ := fun F => by
    rw [Finset.disjoint_left, Finset.subset_iff]
    simp [Finset.mem_compl]
  have hsum_eq : ∑ F : Finset α, (if Disjoint F S then bernoulliPinProb z F else 0) =
      ∑ F ∈ Sᶜ.powerset, bernoulliPinProb z F := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, hdisj]
  rw [hsum_eq]
  have hcard_compl : Fintype.card α = Sᶜ.card + S.card := by
    have := Finset.card_compl_add_card S
    omega
  have hterm : ∀ F ∈ Sᶜ.powerset,
      bernoulliPinProb z F = z ^ S.card * ((1 - z) ^ F.card * z ^ (Sᶜ.card - F.card)) := by
    intro F hF
    have hFle : F.card ≤ Sᶜ.card := Finset.card_le_card (Finset.mem_powerset.mp hF)
    unfold bernoulliPinProb
    have hexp : Fintype.card α - F.card = S.card + (Sᶜ.card - F.card) := by omega
    rw [hexp, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom : ∑ F ∈ Sᶜ.powerset, (1 - z) ^ F.card * z ^ (Sᶜ.card - F.card) =
      ((1 - z) + z) ^ Sᶜ.card := by
    rw [add_pow, Finset.sum_powerset]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ Sᶜ.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_powersetCard.mp hF).2]]
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [hbinom]
  simp

private lemma step1_bernoulli_fubini
    {V : Type*} [Fintype V] [DecidableEq V] (i : V) (D : Finset V) (z : ℝ)
    (_hi : i ∉ D) (_hz0 : 0 ≤ z) (_hz1 : z ≤ 1)
    (cyc : V → Finset V) (_hcyc_self : ∀ x, x ∈ cyc x) (_hcyc_eq : ∀ x y, y ∈ cyc x → cyc y = cyc x) :
    let colorings : Finset (V → Bool) :=
      Finset.univ.filter fun σ =>
        (∀ x y, y ∈ cyc x → σ y = σ x) ∧ (∀ x ∈ D, σ x = true)
    let downCount (σ : V → Bool) : ℕ :=
      (Finset.univ.filter fun x => σ x = false).card
    let W_up : ℝ := ∑ σ ∈ colorings.filter (fun σ => σ i = true), z ^ (downCount σ)
    let W_down : ℝ := ∑ σ ∈ colorings.filter (fun σ => σ i = false), z ^ (downCount σ)
    let Z_P (F : Finset {x : V // x ≠ i}) : ℝ :=
      ((colorings.filter fun σ => σ i = true ∧ ∀ x ∈ F, σ x.1 = true).card : ℝ)
    let freeDown (F : Finset {x : V // x ≠ i}) : ℝ :=
      ((colorings.filter fun σ => σ i = false ∧ ∀ x ∈ F, σ x.1 = true).card : ℝ)
    W_up = ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * Z_P F ∧
    W_down = z * ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * freeDown F := by
  intro colorings downCount W_up W_down Z_P freeDown
  let downOther (σ : V → Bool) : Finset {x : V // x ≠ i} :=
    Finset.univ.filter fun x => σ x.1 = false
  have hdisj_iff : ∀ (σ : V → Bool) (F : Finset {x : V // x ≠ i}),
      Disjoint F (downOther σ) ↔ ∀ x ∈ F, σ x.1 = true := fun σ F => by
    rw [Finset.disjoint_left]
    constructor
    · intro h x hx
      have hnot := h hx
      simp only [downOther, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases hσ : σ x.1 <;> simp [hσ] at hnot ⊢
    · intro h x hx hmem
      simp only [downOther, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have := h x hx
      rw [this] at hmem
      exact Bool.noConfusion hmem
  have hcard_up : ∀ σ : V → Bool, σ i = true → (downOther σ).card = downCount σ := fun σ hσi => by
    unfold downOther downCount
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hne : x ≠ i := fun h => by subst h; rw [hσi] at hx; exact Bool.noConfusion hx
      exact ⟨⟨x, hne⟩, by simp [hx], rfl⟩
  have hcard_down : ∀ σ : V → Bool, σ i = false → (downOther σ).card + 1 = downCount σ := fun σ hσi => by
    have heq : (Finset.univ.filter fun x : V => σ x = false) =
        insert i ((downOther σ).image Subtype.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, downOther]
      constructor
      · intro hx
        by_cases hxi : x = i
        · exact Or.inl hxi
        · exact Or.inr ⟨⟨x, hxi⟩, hx, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hσi
        · exact hy
    have hnot : i ∉ (downOther σ).image Subtype.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro y _ hy
      exact y.2 hy
    unfold downCount
    rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Subtype.val_injective]
  constructor
  · have hrhs : ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * Z_P F =
        ∑ σ ∈ colorings.filter (fun σ => σ i = true),
          ∑ F : Finset {x : V // x ≠ i},
            if Disjoint F (downOther σ) then bernoulliPinProb z F else 0 := by
      have h1 : ∀ F : Finset {x : V // x ≠ i},
          bernoulliPinProb z F * Z_P F =
            ∑ σ ∈ colorings.filter (fun σ => σ i = true),
              if Disjoint F (downOther σ) then bernoulliPinProb z F else 0 := fun F => by
        simp only [Z_P]
        have hflt : (colorings.filter fun σ => σ i = true ∧ ∀ x ∈ F, σ x.1 = true) =
            (colorings.filter fun σ => σ i = true).filter (fun σ => Disjoint F (downOther σ)) := by
          ext σ; simp only [Finset.mem_filter, hdisj_iff]; tauto
        rw [hflt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [sum_bernoulliPinProb_disjoint, hcard_up σ (Finset.mem_filter.mp hσ).2]
  · have hrhs : z * ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * freeDown F =
        ∑ σ ∈ colorings.filter (fun σ => σ i = false),
          z * ∑ F : Finset {x : V // x ≠ i},
            if Disjoint F (downOther σ) then bernoulliPinProb z F else 0 := by
      have h1 : ∀ F : Finset {x : V // x ≠ i},
          bernoulliPinProb z F * freeDown F =
            ∑ σ ∈ colorings.filter (fun σ => σ i = false),
              if Disjoint F (downOther σ) then bernoulliPinProb z F else 0 := fun F => by
        simp only [freeDown]
        have hflt : (colorings.filter fun σ => σ i = false ∧ ∀ x ∈ F, σ x.1 = true) =
            (colorings.filter fun σ => σ i = false).filter (fun σ => Disjoint F (downOther σ)) := by
          ext σ; simp only [Finset.mem_filter, hdisj_iff]; tauto
        rw [hflt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [sum_bernoulliPinProb_disjoint, ← pow_succ', hcard_down σ (Finset.mem_filter.mp hσ).2]

/-! ## 2. Step 3 Pointwise Nilpotent/Cycle Determinant Identity & Exterior-Moment Bridge -/

private lemma det_one_sub_nilpotent {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix H H ℝ) {N : ℕ} (hM : M ^ N = 0) :
    ((1 : Matrix H H ℝ) - M).det = 1 := by
  -- Work in `Matrix H H ℝ[X]`: `(1 - X • M) * (∑_{k < N} X^k • M^k) = 1`
  let Mc : Matrix H H (Polynomial ℝ) := Matrix.of (fun i j => Polynomial.C (M i j))
  let A : Matrix H H (Polynomial ℝ) := 1 - (Polynomial.X : Polynomial ℝ) • Mc
  let B : Matrix H H (Polynomial ℝ) := ∑ k ∈ Finset.range N, ((Polynomial.X : Polynomial ℝ) ^ k) • (Mc ^ k)
  have hMc_pow : ∀ k : ℕ, Mc ^ k = Matrix.of (fun i j => Polynomial.C ((M ^ k) i j)) := fun k => by
    induction k with
    | zero =>
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [Mc, Matrix.mul_apply, map_sum, map_mul]
  have hAB : A * B = 1 := by
    have h1 : A * B =
        (∑ k ∈ Finset.range N, ((Polynomial.X : Polynomial ℝ) ^ k) • (Mc ^ k)) -
        (∑ k ∈ Finset.range N, ((Polynomial.X : Polynomial ℝ) ^ (k + 1)) • (Mc ^ (k + 1))) := by
      simp only [A, B, sub_mul, one_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, pow_succ', pow_succ']
      congr 1
      ring
    rw [h1]
    have htele : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ((Polynomial.X : Polynomial ℝ) ^ k) • (Mc ^ k)) -
        (∑ k ∈ Finset.range n, ((Polynomial.X : Polynomial ℝ) ^ (k + 1)) • (Mc ^ (k + 1))) =
        (1 : Matrix H H (Polynomial ℝ)) - ((Polynomial.X : Polynomial ℝ) ^ n) • (Mc ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        calc (∑ k ∈ Finset.range m, (Polynomial.X : Polynomial ℝ) ^ k • Mc ^ k) +
                (Polynomial.X : Polynomial ℝ) ^ m • Mc ^ m -
              ((∑ k ∈ Finset.range m, (Polynomial.X : Polynomial ℝ) ^ (k + 1) • Mc ^ (k + 1)) +
                (Polynomial.X : Polynomial ℝ) ^ (m + 1) • Mc ^ (m + 1))
            = ((∑ k ∈ Finset.range m, (Polynomial.X : Polynomial ℝ) ^ k • Mc ^ k) -
                (∑ k ∈ Finset.range m, (Polynomial.X : Polynomial ℝ) ^ (k + 1) • Mc ^ (k + 1))) +
              (Polynomial.X : Polynomial ℝ) ^ m • Mc ^ m -
              (Polynomial.X : Polynomial ℝ) ^ (m + 1) • Mc ^ (m + 1) := by abel
          _ = (1 - (Polynomial.X : Polynomial ℝ) ^ m • Mc ^ m) +
                (Polynomial.X : Polynomial ℝ) ^ m • Mc ^ m -
                (Polynomial.X : Polynomial ℝ) ^ (m + 1) • Mc ^ (m + 1) := by rw [ih]
          _ = 1 - (Polynomial.X : Polynomial ℝ) ^ (m + 1) • Mc ^ (m + 1) := by abel
    rw [htele N, hMc_pow N, hM]
    ext i j; simp
  have hdet_mul : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdeg0 : A.det.natDegree = 0 := by
    have hne : A.det ≠ 0 := fun h => by rw [h, zero_mul] at hdet_mul; exact zero_ne_one hdet_mul
    have hneB : B.det ≠ 0 := fun h => by rw [h, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
    have hsum := Polynomial.natDegree_mul hne hneB
    rw [hdet_mul, Polynomial.natDegree_one] at hsum
    omega
  have heval_eq : A.det.eval 1 = A.det.eval 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    simp
  have heval_hom : ∀ t : ℝ, A.det.eval t = ((1 : Matrix H H ℝ) - t • M).det := fun t => by
    change (Polynomial.evalRingHom t) A.det = ((1 : Matrix H H ℝ) - t • M).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Mc, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_sub,
      Polynomial.coe_evalRingHom]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have h1 := heval_hom 1
  simp only [one_smul] at h1
  rw [← h1, heval_eq, heval_hom 0]
  simp

private lemma perm_kill_det_indicator
    {H : Type*} [Fintype H] [DecidableEq H] (π : Equiv.Perm H) (K : Finset H) :
    ((1 : Matrix H H ℝ) -
      diagKill K * Matrix.of (fun x y : H => if x = π y then (1 : ℝ) else 0)).det =
      if (∀ x : H, ∃ m : ℕ, π^[m] x ∈ K) then 1 else 0 := by
  set P : Matrix H H ℝ := Matrix.of (fun x y : H => if x = π y then (1 : ℝ) else 0)
  set M : Matrix H H ℝ := diagKill K * P
  have hM_entry : ∀ x y : H, M x y = if x ∉ K ∧ x = π y then 1 else 0 := fun x y => by
    simp only [M, diagKill, Matrix.diagonal_mul, P, Matrix.of_apply]
    by_cases hx : x ∈ K <;> by_cases hxy : x = π y <;> simp [hx, hxy]
  split_ifs with hall
  · -- Every cycle hits `K`: prove `M ^ (Fintype.card H + 1) = 0`
    have hpow_entry : ∀ (m : ℕ) (x y : H),
        (M ^ m) x y = if x = π^[m] y ∧ ∀ r : ℕ, 1 ≤ r → r ≤ m → π^[r] y ∉ K then 1 else 0 := by
      intro m
      induction m with
      | zero =>
        intro x y
        rw [pow_zero, Matrix.one_apply]
        have hvac : ∀ r : ℕ, 1 ≤ r → r ≤ 0 → π^[r] y ∉ K := fun r h1 h0 => by omega
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨h1, hvac⟩ h2
        · exact absurd h2.1 h1
        · rfl
      | succ m ih =>
        intro x y
        rw [pow_succ', Matrix.mul_apply]
        have hsum : ∑ z : H, M x z * (M ^ m) z y =
            M x (π^[m] y) * (M ^ m) (π^[m] y) y := by
          refine Finset.sum_eq_single (π^[m] y) (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)
          rw [ih z y]
          simp [hz]
        rw [hsum, hM_entry, ih]
        have hstep : π (π^[m] y) = π^[m + 1] y := (Function.iterate_succ_apply' π m y).symm
        rw [hstep]
        by_cases hx : x = π^[m + 1] y
        · subst hx
          by_cases hlast : π^[m + 1] y ∈ K
          · have hnotall : ¬ ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → π^[r] y ∉ K :=
              fun h => h (m + 1) (by omega) le_rfl hlast
            simp only [hlast, not_true_eq_false, false_and, ↓reduceIte, zero_mul, hnotall,
              and_false]
          · by_cases hm : ∀ r : ℕ, 1 ≤ r → r ≤ m → π^[r] y ∉ K
            · have hall' : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → π^[r] y ∉ K := fun r hr1 hr2 => by
                rcases eq_or_lt_of_le hr2 with rfl | hlt
                · exact hlast
                · exact hm r hr1 (Nat.lt_succ_iff.mp hlt)
              simp only [hlast, not_false_eq_true, and_self, eq_true hm, eq_true hall',
                ↓reduceIte, mul_one]
            · have hnotall : ¬ ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → π^[r] y ∉ K :=
                fun h => hm fun r hr1 hr2 => h r hr1 (le_trans hr2 (Nat.le_succ m))
              simp only [hlast, not_false_eq_true, and_self, true_and, eq_false hm, eq_false hnotall,
                ↓reduceIte, mul_zero]
        · simp only [hx, and_false, false_and, ↓reduceIte, zero_mul]
    -- Show every `y : H` visits `K` at some `r` with `1 ≤ r ≤ Fintype.card H`
    have hhit_pos : ∀ y : H, ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card H ∧ π^[r] y ∈ K := by
      intro y
      -- Consider `y₁ = π y`; by `hall`, `∃ m, π^[m] y₁ ∈ K`, take minimal such `m`
      have hex : ∃ m : ℕ, π^[m] (π y) ∈ K := hall (π y)
      let m := Nat.find hex
      have hm_mem : π^[m] (π y) ∈ K := Nat.find_spec hex
      have hm_min : ∀ k < m, π^[k] (π y) ∉ K := fun k hk => Nat.find_min hex hk
      -- By pigeonhole, `m < Fintype.card H` (all `π^[k] (π y)` for `k ≤ m` are distinct!)
      have hlt : m < Fintype.card H := by
        by_contra hge
        push Not at hge
        let f : Fin (Fintype.card H + 1) → H := fun k => π^[k.1] (π y)
        have hnotinj : ¬ Function.Injective f := fun hinj => by
          have := Fintype.card_le_of_injective f hinj
          simp at this
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨a, b, hab, hne⟩ := hnotinj
        -- WLOG `a.1 < b.1`
        wlog hlt_ab : a.1 < b.1 generalizing a b
        · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) (fun h => hne (Fin.ext h.symm)))
        -- `π^[b - a] (π y) = π y` since `π` is injective!
        have hper : π^[b.1 - a.1] (π y) = π y := by
          have hiter : π^[a.1] (π^[b.1 - a.1] (π y)) = π^[a.1] (π y) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt_ab.le]
            exact hab.symm
          exact (π.injective.iterate a.1) hiter
        -- Reduce `m` by `p = b.1 - a.1 > 0` (since `a.1 < b.1 ≤ Fintype.card H ≤ m`, `p ≤ m`)
        set p := b.1 - a.1
        have hp_pos : 0 < p := by omega
        have hp_le : p ≤ m := by omega
        have hred : π^[m - p] (π y) = π^[m] (π y) := by
          calc π^[m - p] (π y) = π^[m - p] (π^[p] (π y)) := by rw [hper]
            _ = π^[(m - p) + p] (π y) := (Function.iterate_add_apply π (m - p) p (π y)).symm
            _ = π^[m] (π y) := by rw [Nat.sub_add_cancel hp_le]
        have hlt_m : m - p < m := by omega
        exact hm_min (m - p) hlt_m (hred ▸ hm_mem)
      refine ⟨m + 1, by omega, by omega, ?_⟩
      rwa [Function.iterate_succ_apply]
    have hnilp : M ^ Fintype.card H = 0 := by
      ext x y
      rw [hpow_entry]
      obtain ⟨r, hr1, hr2, hrK⟩ := hhit_pos y
      have hnot : ¬ ∀ r' : ℕ, 1 ≤ r' → r' ≤ Fintype.card H → π^[r'] y ∉ K := fun h =>
        h r hr1 hr2 hrK
      simp [hnot]
    exact det_one_sub_nilpotent M hnilp
  · -- Some `x₀` never hits `K`: construct a nonzero fixed vector of `M`
    push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    let v : H → ℝ := fun x => if ∃ m : ℕ, π^[m] x₀ = x then 1 else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congr_fun h0 x₀
      have hex : ∃ m : ℕ, π^[m] x₀ = x₀ := ⟨0, rfl⟩
      simp [v, hex] at this
    have hMv : M.mulVec v = v := by
      funext x
      simp only [Matrix.mulVec, dotProduct]
      have hsum : ∑ y : H, M x y * v y = M x (π.symm x) * v (π.symm x) := by
        refine Finset.sum_eq_single (π.symm x) (fun y _ hy => ?_)
          (fun h => absurd (Finset.mem_univ _) h)
        rw [hM_entry]
        have hne : x ≠ π y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      rw [hsum, hM_entry, Equiv.apply_symm_apply]
      by_cases hxO : ∃ m : ℕ, π^[m] x₀ = x
      · obtain ⟨m, rfl⟩ := hxO
        have hxnotK : π^[m] x₀ ∉ K := hx₀ m
        have hprevO : ∃ k : ℕ, π^[k] x₀ = π.symm (π^[m] x₀) := by
          cases m with
          | zero =>
            -- Since `π` is a permutation on finite `H`, `π.symm x₀ = π^[orderOf π - 1] x₀`
            have hord : 0 < orderOf π := orderOf_pos π
            refine ⟨orderOf π - 1, ?_⟩
            apply π.injective
            rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' π (orderOf π - 1) x₀,
              Nat.succ_eq_add_one, Nat.sub_add_cancel hord]
            have h1 : π ^ orderOf π = 1 := pow_orderOf_eq_one π
            have hiter : ∀ k : ℕ, π^[k] x₀ = (π ^ k) x₀ := fun k => by
              induction k with
              | zero => rfl
              | succ k ih => rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]
            rw [hiter, h1]
            rfl
          | succ m =>
            refine ⟨m, ?_⟩
            rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
        simp [v, hxnotK, hprevO, show ∃ k : ℕ, π^[k] x₀ = π^[m] x₀ from ⟨m, rfl⟩]
      · have hprev_not : ¬ ∃ k : ℕ, π^[k] x₀ = π.symm x := by
          rintro ⟨k, hk⟩
          apply hxO
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply', hk, Equiv.apply_symm_apply]
        simp [v, hxO, hprev_not]
    have hker : ((1 : Matrix H H ℝ) - M).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv, sub_self]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩

/-- Principal-minor expansion of `det(I - diag(d) * A)`:
`det(I - diag(d) * A) = ∑_{S ⊆ H} (-1)^|S| (∏_{x ∈ S} d x) det(A_{S,S})`. -/
private lemma det_one_sub_diagonal_mul
    {H : Type*} [Fintype H] [DecidableEq H] (d : H → ℝ) (A : Matrix H H ℝ) :
    ((1 : Matrix H H ℝ) - Matrix.diagonal d * A).det =
      ∑ S : Finset H, (-1 : ℝ) ^ S.card * (∏ x ∈ S, d x) *
        (A.submatrix (fun x : S => x.1) (fun x : S => x.1)).det := by
  rw [Matrix.det_apply]
  -- Expand `∏ x, ((if x = σ x then 1 else 0) + (-d x * A (σ x) x))` via `Finset.prod_add`
  -- Note `Matrix.det_apply` uses `∏ i, M (σ i) i`! Let's write `M := 1 - diag(d) * A`
  -- Better: expand `((1 - diag(d) * A)ᵀ).det` or use `M i (σ i)` via `Matrix.det_apply'`!
  have hterm : ∀ σ : Equiv.Perm H,
      ∏ i : H, ((1 : Matrix H H ℝ) - Matrix.diagonal d * A) (σ i) i =
        ∑ S : Finset H,
          (∏ i ∈ S, (-d (σ i) * A (σ i) i)) *
          (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : ℝ) else 0) := fun σ => by
    have hpt : ∀ i : H,
        ((1 : Matrix H H ℝ) - Matrix.diagonal d * A) (σ i) i =
          (-d (σ i) * A (σ i) i) + (if σ i = i then (1 : ℝ) else 0) := fun i => by
      change (1 : Matrix H H ℝ) (σ i) i - (Matrix.diagonal d * A) (σ i) i = _
      rw [Matrix.one_apply, Matrix.diagonal_mul]
      ring
    simp_rw [hpt]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => rfl
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  -- Only permutations `σ` fixing `Sᶜ` survive!
  have hsurv : ∀ σ : Equiv.Perm H,
      (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : ℝ) else 0) =
        if (∀ i ∉ S, σ i = i) then 1 else 0 := fun σ => by
    split_ifs with hfix
    · exact Finset.prod_eq_one fun i hi => by
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        split_ifs with h
        · rfl
        · exact absurd (hfix i hnot) h
    · push Not at hfix
      obtain ⟨i, hi, hne⟩ := hfix
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩) ?_
      split_ifs with h
      · exact absurd h hne
      · rfl
  simp_rw [hsurv]
  -- Biject `{σ : Perm H | ∀ i ∉ S, σ i = i}` with `Equiv.Perm S` preserving `sign` and `∏_{i ∈ S} d (σ i) = ∏_{i ∈ S} d i`
  let extend : Equiv.Perm S → Equiv.Perm H := fun τ =>
    Equiv.Perm.ofSubtype τ
  have hextend_apply_mem : ∀ (τ : Equiv.Perm S) (x : S), extend τ x.1 = (τ x).1 :=
    fun τ x => Equiv.Perm.ofSubtype_apply_of_mem τ x.2
  have hextend_apply_notMem : ∀ (τ : Equiv.Perm S) {x : H}, x ∉ S → extend τ x = x :=
    fun τ _ hx => Equiv.Perm.ofSubtype_apply_of_not_mem τ hx
  have hsign : ∀ τ : Equiv.Perm S, Equiv.Perm.sign (extend τ) = Equiv.Perm.sign τ :=
    fun τ => Equiv.Perm.sign_ofSubtype τ
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm H => ∀ i ∉ S, σ i = i),
      (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) * 1) =
      ∑ τ : Equiv.Perm S,
        (Equiv.Perm.sign τ : ℝ) * ∏ x : S, (-d (τ x).1 * A (τ x).1 x.1) := by
    symm
    refine Finset.sum_bij (fun τ _ => extend τ) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      exact hextend_apply_notMem τ hi
    · intro τ₁ _ τ₂ _ heq
      ext x
      have := Equiv.congr_fun heq x.1
      rwa [hextend_apply_mem, hextend_apply_mem] at this
    · intro σ hσ
      have hfix : ∀ i ∉ S, σ i = i := (Finset.mem_filter.mp hσ).2
      have hmem_iff : ∀ x : H, σ x ∈ S ↔ x ∈ S := fun x => by
        constructor
        · intro h; by_contra hx; rw [hfix x hx] at h; exact hx h
        · intro hx; by_contra hσx
          have := hfix (σ x) hσx
          have hx_eq : σ x = x := σ.injective this
          rw [hx_eq] at hσx; exact hσx hx
      let τ : Equiv.Perm S := σ.subtypePerm hmem_iff
      refine ⟨τ, Finset.mem_univ τ, ?_⟩
      ext x
      by_cases hx : x ∈ S
      · exact hextend_apply_mem τ ⟨x, hx⟩
      · rw [hextend_apply_notMem τ hx, hfix x hx]
    · intro τ _
      rw [mul_one, hsign τ]
      congr 1
      rw [← Finset.prod_coe_sort S (fun i => -d (extend τ i) * A (extend τ i) i)]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [hextend_apply_mem τ x]
  have hclean : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm H => ∀ i ∉ S, σ i = i),
      (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) *
        if ∀ i ∉ S, σ i = i then 1 else 0) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm H => ∀ i ∉ S, σ i = i),
        (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) * 1) :=
    Finset.sum_congr rfl fun σ hσ => by
      have hf : ∀ i ∉ S, σ i = i := (Finset.mem_filter.mp hσ).2
      exact congrArg (fun t => (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) * t))
        (ite_eq_left_iff.mpr fun h => absurd hf h)
  have hclean2 : ∑ σ : Equiv.Perm H,
      (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) *
        if ∀ i ∉ S, σ i = i then 1 else 0) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm H => ∀ i ∉ S, σ i = i),
        (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) * 1) := by
    rw [← hclean, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
  rw [show (∑ σ : Equiv.Perm H,
      Equiv.Perm.sign σ • ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) *
        if ∀ i ∉ S, σ i = i then 1 else 0)) =
      ∑ σ : Equiv.Perm H,
      (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, (-d (σ i) * A (σ i) i)) *
        if ∀ i ∉ S, σ i = i then 1 else 0) by
    refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]]
  rw [hclean2, hbij, Matrix.det_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod_split : ∏ x : S, (-d (τ x).1 * A (τ x).1 x.1) =
      (-1 : ℝ) ^ S.card * (∏ x ∈ S, d x) * ∏ x : S, A (τ x).1 x.1 := by
    have h1 : ∀ x : S, -d (τ x).1 * A (τ x).1 x.1 = (-1 : ℝ) * d (τ x).1 * A (τ x).1 x.1 :=
      fun _ => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    congr 2
    rw [Equiv.prod_comp τ (fun x : S => d x.1), Finset.prod_coe_sort]
  rw [hprod_split, Units.smul_def, zsmul_eq_mul]
  simp only [Matrix.submatrix_apply]
  ring

private lemma exterior_moment_det_bridge
    {H Ω : Type*} [Fintype H] [DecidableEq H] [Fintype Ω]
    (p : Ω → ℝ) (M : Ω → Matrix H H ℝ) (U : Matrix H H ℝ) (J : Finset H)
    (_hp : ∑ ω, p ω = 1)
    (hmom : ∀ S : Finset H,
      ∑ ω, p ω * ((M ω).submatrix (fun x : S => x.1) (fun x : S => x.1)).det =
        (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det) :
    ∑ ω, p ω * ((1 : Matrix H H ℝ) - diagKill J * M ω).det =
      ((1 : Matrix H H ℝ) - diagKill J * U).det := by
  let d : H → ℝ := fun x => if x ∈ J then 0 else 1
  have hdiag : diagKill J = Matrix.diagonal d := rfl
  rw [hdiag]
  simp_rw [det_one_sub_diagonal_mul d]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hpull : ∑ ω, p ω * ((-1 : ℝ) ^ S.card * (∏ x ∈ S, d x) *
        ((M ω).submatrix (fun x : S => x.1) (fun x : S => x.1)).det) =
      (-1 : ℝ) ^ S.card * (∏ x ∈ S, d x) *
        ∑ ω, p ω * ((M ω).submatrix (fun x : S => x.1) (fun x : S => x.1)).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hpull, hmom S]

/-! ## 3. Step 4 Row-Multilinearity, Neumann Inverse & Schur Complement (`0 < z < 1`) -/

private lemma submatrix_doublySubstochastic_pow_bounds
    {B : Type*} [Fintype B] [DecidableEq B] (U : Matrix (Option B) (Option B) ℝ)
    (hU : IsDoublySubstochastic U) :
    let U_BB : Matrix B B ℝ := U.submatrix some some
    (∀ m : ℕ, ∀ x y : B, 0 ≤ (U_BB ^ m) x y) ∧
    (∀ m : ℕ, ∀ x : B, ∑ y : B, (U_BB ^ m) x y ≤ 1) ∧
    (∀ m : ℕ, ∀ y : B, ∑ x : B, (U_BB ^ m) x y ≤ 1) := by
  intro U_BB
  have hnn1 : ∀ x y : B, 0 ≤ U_BB x y := fun x y => hU.1 (some x) (some y)
  have hrow1 : ∀ x : B, ∑ y : B, U_BB x y ≤ 1 := fun x => by
    have hfull := hU.2.2 (some x)
    rw [Fintype.sum_option] at hfull
    change ∑ y : B, U (some x) (some y) ≤ 1
    linarith [hU.1 (some x) none]
  have hcol1 : ∀ y : B, ∑ x : B, U_BB x y ≤ 1 := fun y => by
    have hfull := hU.2.1 (some y)
    rw [Fintype.sum_option] at hfull
    change ∑ x : B, U (some x) (some y) ≤ 1
    linarith [hU.1 none (some y)]
  have hall : ∀ m : ℕ,
      (∀ x y : B, 0 ≤ (U_BB ^ m) x y) ∧
      (∀ x : B, ∑ y : B, (U_BB ^ m) x y ≤ 1) ∧
      (∀ y : B, ∑ x : B, (U_BB ^ m) x y ≤ 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
      · simp [Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
      · simp [Matrix.one_apply]
    | succ m ih =>
      obtain ⟨ih_nn, ih_row, ih_col⟩ := ih
      refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (ih_nn x z) (hnn1 z y)
      · calc ∑ y : B, (U_BB ^ (m + 1)) x y
            = ∑ z : B, (U_BB ^ m) x z * ∑ y : B, U_BB z y := by
              simp_rw [pow_succ, Matrix.mul_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
          _ ≤ ∑ z : B, (U_BB ^ m) x z * 1 :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hrow1 z) (ih_nn x z)
          _ ≤ 1 := by simpa using ih_row x
      · calc ∑ x : B, (U_BB ^ (m + 1)) x y
            = ∑ z : B, (∑ x : B, (U_BB ^ m) x z) * U_BB z y := by
              simp_rw [pow_succ, Matrix.mul_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
          _ ≤ ∑ z : B, 1 * U_BB z y :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ih_col z) (hnn1 z y)
          _ ≤ 1 := by simpa using hcol1 y
  exact ⟨fun m => (hall m).1, fun m => (hall m).2.1, fun m => (hall m).2.2⟩

private lemma neumann_inverse_and_det_pos
    {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix (Option B) (Option B) ℝ) (hU : IsDoublySubstochastic U)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    let U_BB : Matrix B B ℝ := U.submatrix some some
    0 < ((1 : Matrix B B ℝ) - z • U_BB).det ∧
    IsUnit ((1 : Matrix B B ℝ) - z • U_BB).det ∧
    HasSum (fun m : ℕ => z ^ m • U_BB ^ m) ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ := by
  intro U_BB
  obtain ⟨hnn, hrow, _⟩ := submatrix_doublySubstochastic_pow_bounds U hU
  have hentry_le : ∀ (m : ℕ) (x y : B), (U_BB ^ m) x y ≤ 1 := fun m x y =>
    (Finset.single_le_sum (fun y' _ => hnn m x y') (Finset.mem_univ y)).trans (hrow m x)
  have hhasSum_of : ∀ (t : ℝ), 0 ≤ t → t < 1 →
      ∃ S : Matrix B B ℝ,
        HasSum (fun m : ℕ => t ^ m • U_BB ^ m) S ∧
        ((1 : Matrix B B ℝ) - t • U_BB) * S = 1 := fun t ht0 ht1 => by
    let S : Matrix B B ℝ := Matrix.of fun x y => ∑' m : ℕ, t ^ m * (U_BB ^ m) x y
    have hsum_xy : ∀ x y : B, HasSum (fun m : ℕ => t ^ m * (U_BB ^ m) x y) (S x y) := fun x y => by
      have hsumm : Summable (fun m : ℕ => t ^ m * (U_BB ^ m) x y) :=
        Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg ht0 m) (hnn m x y))
          (fun m => mul_le_of_le_one_right (pow_nonneg ht0 m) (hentry_le m x y))
          (summable_geometric_of_lt_one ht0 ht1)
      exact hsumm.hasSum
    have hsum_mat : HasSum (fun m : ℕ => t ^ m • U_BB ^ m) S := by
      rw [HasSum]
      show Tendsto (fun s : Finset ℕ => ∑ m ∈ s, t ^ m • U_BB ^ m) atTop (nhds S)
      have hiff : ∀ (g : Finset ℕ → Matrix B B ℝ) (L : Matrix B B ℝ),
          (∀ x y : B, Tendsto (fun s => g s x y) atTop (nhds (L x y))) →
          Tendsto g atTop (nhds L) := fun g L h => by
        have hpi : Tendsto (fun s (x : B) (y : B) => g s x y) atTop (nhds fun x y => L x y) :=
          tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => h x y
        exact hpi
      refine hiff _ _ fun x y => ?_
      have hxy := hsum_xy x y
      rw [HasSum] at hxy
      have hsum_eq : (fun s : Finset ℕ => (∑ m ∈ s, t ^ m • U_BB ^ m) x y) =
          fun s : Finset ℕ => ∑ m ∈ s, t ^ m * (U_BB ^ m) x y := by
        funext s; simp [Matrix.sum_apply]
      rw [hsum_eq]
      exact hxy
    have hmul : ((1 : Matrix B B ℝ) - t • U_BB) * S = 1 := by
      have hlim1 : Tendsto (fun N : ℕ =>
          ((1 : Matrix B B ℝ) - t • U_BB) * ∑ m ∈ Finset.range N, t ^ m • U_BB ^ m)
          atTop (nhds (((1 : Matrix B B ℝ) - t • U_BB) * S)) :=
        (continuous_const.mul continuous_id).tendsto S |>.comp hsum_mat.tendsto_sum_nat
      have hpart : ∀ N : ℕ,
          ((1 : Matrix B B ℝ) - t • U_BB) * ∑ m ∈ Finset.range N, t ^ m • U_BB ^ m =
            1 - t ^ N • U_BB ^ N := fun N => by
        rw [sub_mul, one_mul, Matrix.mul_sum]
        have hstep_m : ∀ k : ℕ, (t • U_BB) * (t ^ k • U_BB ^ k) = t ^ (k + 1) • U_BB ^ (k + 1) :=
          fun k => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ', pow_succ']
        simp_rw [hstep_m]
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          calc (∑ k ∈ Finset.range m, t ^ k • U_BB ^ k) + t ^ m • U_BB ^ m -
                ((∑ k ∈ Finset.range m, t ^ (k + 1) • U_BB ^ (k + 1)) +
                  t ^ (m + 1) • U_BB ^ (m + 1))
              = ((∑ k ∈ Finset.range m, t ^ k • U_BB ^ k) -
                  (∑ k ∈ Finset.range m, t ^ (k + 1) • U_BB ^ (k + 1))) +
                t ^ m • U_BB ^ m - t ^ (m + 1) • U_BB ^ (m + 1) := by abel
            _ = (1 - t ^ m • U_BB ^ m) + t ^ m • U_BB ^ m - t ^ (m + 1) • U_BB ^ (m + 1) := by
                rw [ih]
            _ = 1 - t ^ (m + 1) • U_BB ^ (m + 1) := by abel
      have hlim2 : Tendsto (fun N : ℕ => (1 : Matrix B B ℝ) - t ^ N • U_BB ^ N)
          atTop (nhds 1) := by
        have hpi : Tendsto (fun N : ℕ => fun (x y : B) =>
              ((1 : Matrix B B ℝ) - t ^ N • U_BB ^ N) x y)
            atTop (nhds fun x y : B => (1 : Matrix B B ℝ) x y) := by
          refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
          have hzero : Tendsto (fun N : ℕ => t ^ N * (U_BB ^ N) x y) atTop (nhds 0) := by
            refine squeeze_zero (fun N => mul_nonneg (pow_nonneg ht0 N) (hnn N x y))
              (fun N => mul_le_of_le_one_right (pow_nonneg ht0 N) (hentry_le N x y))
              (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1)
          simpa [Matrix.sub_apply] using (tendsto_const_nhds.sub hzero)
        exact hpi
      simp_rw [hpart] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    exact ⟨S, hsum_mat, hmul⟩
  obtain ⟨S, hsum_S, hmul_S⟩ := hhasSum_of z hz0 hz1
  have hisUnit : IsUnit ((1 : Matrix B B ℝ) - z • U_BB).det := by
    refine isUnit_iff_exists_inv.mpr ⟨S.det, ?_⟩
    rw [← Matrix.det_mul, hmul_S, Matrix.det_one]
  have hinv_eq : ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ = S :=
    Matrix.inv_eq_right_inv hmul_S
  have hdet_pos : 0 < ((1 : Matrix B B ℝ) - z • U_BB).det := by
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn (fun t : ℝ => ((1 : Matrix B B ℝ) - t • U_BB).det) (Set.Icc 0 z) := by
      have hc : Continuous (fun t : ℝ => ((1 : Matrix B B ℝ) - t • U_BB).det) :=
        Continuous.matrix_det (continuous_const.sub (continuous_id.smul continuous_const))
      exact hc.continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (((1 : Matrix B B ℝ) - z • U_BB).det)
        (((1 : Matrix B B ℝ) - (0 : ℝ) • U_BB).det) := by
      simp only [zero_smul, sub_zero, Matrix.det_one]
      exact ⟨hle, zero_le_one⟩
    obtain ⟨t, ht_icc, ht_zero⟩ := intermediate_value_Icc' hz0 hcont h0_mem
    dsimp only at ht_zero
    obtain ⟨St, _, hmul_t⟩ := hhasSum_of t ht_icc.1 (lt_of_le_of_lt ht_icc.2 hz1)
    have hprod : ((1 : Matrix B B ℝ) - t • U_BB).det * St.det = 1 := by
      rw [← Matrix.det_mul, hmul_t, Matrix.det_one]
    rw [ht_zero, zero_mul] at hprod
    exact zero_ne_one hprod
  exact ⟨hdet_pos, hisUnit, hinv_eq ▸ hsum_S⟩

/-- Exact row-multilinearity + Schur complement for `0 < z < 1`, plus `q_z` bounds, monotonicity,
and monotone limit as `z ↑ 1`. -/
private lemma step4_row_multilinearity_schur
    {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix (Option B) (Option B) ℝ) (hU : IsDoublySubstochastic U) :
    (∀ z : ℝ, 0 < z → z < 1 →
      let U_BB : Matrix B B ℝ := U.submatrix some some
      0 < ((1 : Matrix B B ℝ) - z • U_BB).det ∧
      IsUnit ((1 : Matrix B B ℝ) - z • U_BB).det ∧
      HasSum (fun m : ℕ => z ^ m • U_BB ^ m) ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ ∧
      (∑ F : Finset B, bernoulliPinProb z F *
        ((1 : Matrix (Option B) (Option B) ℝ) -
          diagKill (insert none (F.image some)) * U).det =
        ((1 : Matrix B B ℝ) - z • U_BB).det) ∧
      (z * ∑ F : Finset B, bernoulliPinProb z F *
        (((1 : Matrix (Option B) (Option B) ℝ) -
            diagKill (insert none (F.image some)) * U).det -
         ((1 : Matrix (Option B) (Option B) ℝ) -
            diagKill (F.image some) * U).det) =
        ((1 : Matrix B B ℝ) - z • U_BB).det * schurReturn U z) ∧
      0 ≤ schurReturn U z ∧ schurReturn U z ≤ z) ∧
    MonotoneOn (schurReturn U) (Set.Ico 0 1) ∧
    (∃ q₁ : ℝ, 0 ≤ q₁ ∧ q₁ ≤ 1 ∧ Tendsto (schurReturn U) (𝓝[<] 1) (nhds q₁)) := by
  let U_BB : Matrix B B ℝ := U.submatrix some some
  let U_iB : B → ℝ := fun b => U none (some b)
  let U_Bi : B → ℝ := fun b => U (some b) none
  -- Helper: Bernoulli average of `det(I - diagKill J(F) * U)` using `det_one_sub_diagonal_mul`
  have havg_P : ∀ z : ℝ,
      ∑ F : Finset B, bernoulliPinProb z F *
        ((1 : Matrix (Option B) (Option B) ℝ) -
          diagKill (insert none (F.image some)) * U).det =
      ((1 : Matrix B B ℝ) - z • U_BB).det := fun z => by
    have hdiag_P : ∀ F : Finset B,
        diagKill (insert none (F.image some)) =
          Matrix.diagonal (fun x : Option B => match x with | none => (0 : ℝ) | some b => if b ∈ F then 0 else 1) := by
      intro F; ext x y; cases x <;> simp [diagKill, Matrix.diagonal]
    simp_rw [hdiag_P, det_one_sub_diagonal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Compare against `det_one_sub_diagonal_mul (fun _ : B => z) U_BB`
    have htarget : ((1 : Matrix B B ℝ) - z • U_BB).det =
        ∑ T : Finset B, (-1 : ℝ) ^ T.card * (z ^ T.card) *
          (U_BB.submatrix (fun x : T => x.1) (fun x : T => x.1)).det := by
      have hsmul : z • U_BB = Matrix.diagonal (fun _ : B => z) * U_BB := by
        ext x y; simp [Matrix.diagonal_mul]
      rw [hsmul, det_one_sub_diagonal_mul]
      refine Finset.sum_congr rfl fun T _ => by simp
    rw [htarget]
    -- Split `S : Finset (Option B)` by whether `none ∈ S`
    have hsplit : ∑ S : Finset (Option B),
        ∑ F : Finset B, bernoulliPinProb z F *
          ((-1 : ℝ) ^ S.card *
            (∏ x ∈ S, match x with | none => (0 : ℝ) | some b => if b ∈ F then 0 else 1) *
            (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Option B) => none ∉ S),
          ∑ F : Finset B, bernoulliPinProb z F *
            ((-1 : ℝ) ^ S.card *
              (∏ x ∈ S, match x with | none => (0 : ℝ) | some b => if b ∈ F then 0 else 1) *
              (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hnone : none ∈ S
      · simp only [hnone, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun F _ => ?_
        have hprod0 : (∏ x ∈ S, match x with | none => (0 : ℝ) | some b => if b ∈ F then 0 else 1) = 0 :=
          Finset.prod_eq_zero hnone rfl
        simp [hprod0]
      · simp [hnone]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun T _ => T.image some)
      (fun T _ => by simp)
      (fun T₁ _ T₂ _ h => Finset.image_injective (Option.some_injective B) h)
      (fun S hS => by
        have hnone : none ∉ S := (Finset.mem_filter.mp hS).2
        refine ⟨S.preimage some (Option.some_injective B).injOn, Finset.mem_univ _, ?_⟩
        ext x; cases x with
        | none => simp [hnone]
        | some b => simp)
      (fun T _ => ?_)
    have hcard_img : (T.image some).card = T.card :=
      Finset.card_image_of_injective T (Option.some_injective B)
    have hdet_img : (U.submatrix (fun x : T.image some => x.1) (fun x : T.image some => x.1)).det =
        (U_BB.submatrix (fun x : T => x.1) (fun x : T => x.1)).det := by
      have hsome_of : ∀ y : T.image some, y.1.isSome = true := fun y => by
        rcases Finset.mem_image.mp y.2 with ⟨b, _, hbe⟩
        rw [← hbe]; rfl
      let e : T ≃ T.image some :=
        { toFun := fun x => ⟨some x.1, Finset.mem_image_of_mem some x.2⟩
          invFun := fun y => ⟨Option.get y.1 (hsome_of y), by
            rcases Finset.mem_image.mp y.2 with ⟨b, hb, hbe⟩
            have heq_b : Option.get y.1 (hsome_of y) = b :=
              Option.some_injective B ((Option.some_get (hsome_of y)).trans hbe.symm)
            rwa [heq_b]⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun y => Subtype.ext (Option.some_get (hsome_of y)) }
      rw [← Matrix.det_reindex_self e.symm]
      rfl
    rw [hcard_img, hdet_img]
    have hprod_F : ∀ F : Finset B,
        (∏ x ∈ T.image some, match x with | none => (0 : ℝ) | some b => if b ∈ F then 0 else 1) =
          if Disjoint F T then 1 else 0 := fun F => by
      rw [Finset.prod_image (fun _ _ _ _ h => Option.some_injective B h)]
      by_cases hd : Disjoint F T
      · simp only [hd, ↓reduceIte]
        exact Finset.prod_eq_one fun b hb => by
          have : b ∉ F := Finset.disjoint_right.mp hd hb
          simp [this]
      · simp only [hd, ↓reduceIte]
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨b, hbF, hbT⟩ := hd
        exact Finset.prod_eq_zero hbT (by simp [hbF])
    simp_rw [hprod_F]
    have hpull : ∑ F : Finset B, bernoulliPinProb z F *
          ((-1 : ℝ) ^ T.card * (if Disjoint F T then 1 else 0) *
            (U_BB.submatrix (fun x : T => x.1) (fun x : T => x.1)).det) =
        (-1 : ℝ) ^ T.card *
          (∑ F : Finset B, if Disjoint F T then bernoulliPinProb z F else 0) *
          (U_BB.submatrix (fun x : T => x.1) (fun x : T => x.1)).det := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
    rw [hpull, sum_bernoulliPinProb_disjoint]
  have havg_E : ∀ z : ℝ,
      ∑ F : Finset B, bernoulliPinProb z F *
        ((1 : Matrix (Option B) (Option B) ℝ) - diagKill (F.image some) * U).det =
      ((1 : Matrix (Option B) (Option B) ℝ) -
        Matrix.diagonal (fun x : Option B => match x with | none => (1 : ℝ) | some _ => z) * U).det := fun z => by
    have hdiag_E : ∀ F : Finset B,
        diagKill (F.image some) =
          Matrix.diagonal (fun x : Option B => match x with | none => (1 : ℝ) | some b => if b ∈ F then 0 else 1) := by
      intro F; ext x y; cases x <;> simp [diagKill, Matrix.diagonal]
    simp_rw [hdiag_E, det_one_sub_diagonal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    let T : Finset B := S.preimage some (Option.some_injective B).injOn
    have hprod_F : ∀ F : Finset B,
        (∏ x ∈ S, match x with | none => (1 : ℝ) | some b => if b ∈ F then 0 else 1) =
          if Disjoint F T then 1 else 0 := fun F => by
      by_cases hd : Disjoint F T
      · simp only [hd, ↓reduceIte]
        refine Finset.prod_eq_one fun x hx => ?_
        cases x with
        | none => rfl
        | some b =>
          have hbT : b ∈ T := Finset.mem_preimage.mpr hx
          have : b ∉ F := Finset.disjoint_right.mp hd hbT
          simp [this]
      · simp only [hd, ↓reduceIte]
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨b, hbF, hbT⟩ := hd
        exact Finset.prod_eq_zero (Finset.mem_preimage.mp hbT) (by simp [hbF])
    have hprod_z : (∏ x ∈ S, match x with | none => (1 : ℝ) | some _ => z) = z ^ T.card := by
      have hsplit_S : S = (if none ∈ S then {none} else ∅) ∪ T.image some := by
        ext x; cases x with
        | none => by_cases h : none ∈ S <;> simp [h]
        | some b => by_cases h : none ∈ S <;> simp [T, h]
      have hdisj_S : Disjoint (if none ∈ S then ({none} : Finset (Option B)) else ∅) (T.image some) := by
        by_cases h : none ∈ S <;> simp [h]
      conv_lhs => rw [hsplit_S, Finset.prod_union hdisj_S]
      have h1 : (∏ x ∈ (if none ∈ S then ({none} : Finset (Option B)) else ∅),
          match x with | none => (1 : ℝ) | some _ => z) = 1 := by
        by_cases h : none ∈ S <;> simp [h]
      rw [h1, one_mul, Finset.prod_image (fun _ _ _ _ h => Option.some_injective B h),
        Finset.prod_const]
    simp_rw [hprod_F]
    rw [hprod_z]
    have hpull : ∑ F : Finset B, bernoulliPinProb z F *
          ((-1 : ℝ) ^ S.card * (if Disjoint F T then 1 else 0) *
            (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det) =
        (-1 : ℝ) ^ S.card *
          (∑ F : Finset B, if Disjoint F T then bernoulliPinProb z F else 0) *
          (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
    rw [hpull, sum_bernoulliPinProb_disjoint]
  -- Exact Schur complement of `I - diag(1, z I_B) U` for `0 < z < 1`
  have hschur_det : ∀ z : ℝ, 0 < z → z < 1 →
      ((1 : Matrix (Option B) (Option B) ℝ) -
        Matrix.diagonal (fun x : Option B => match x with | none => (1 : ℝ) | some _ => z) * U).det =
      ((1 : Matrix B B ℝ) - z • U_BB).det *
        (1 - U none none - z * dotProduct U_iB (((1 : Matrix B B ℝ) - z • U_BB)⁻¹.mulVec U_Bi)) := by
    intro z hz0 hz1
    have hinv_u := (neumann_inverse_and_det_pos U hU hz0.le hz1).2.1
    -- Reindex `Option B` as `Unit ⊕ B` and use `Matrix.det_fromBlocks₂₂`!
    let e : Option B ≃ Unit ⊕ B :=
      { toFun := fun x => match x with | none => Sum.inl () | some b => Sum.inr b
        invFun := fun y => match y with | Sum.inl () => none | Sum.inr b => some b
        left_inv := fun x => by cases x <;> rfl
        right_inv := fun y => by rcases y with ⟨⟩ | b <;> rfl }
    let M : Matrix (Option B) (Option B) ℝ :=
      1 - Matrix.diagonal (fun x : Option B => match x with | none => (1 : ℝ) | some _ => z) * U
    have hblk : Matrix.reindex e e M =
        Matrix.fromBlocks
          (Matrix.of fun (_ _ : Unit) => 1 - U none none)
          (Matrix.of fun (_ : Unit) (b : B) => -U none (some b))
          (Matrix.of fun (b : B) (_ : Unit) => -(z * U (some b) none))
          ((1 : Matrix B B ℝ) - z • U_BB) := by
      ext x y
      rcases x with ⟨⟩ | bx <;> rcases y with ⟨⟩ | by_ <;>
        simp [M, e, U_BB, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
          Matrix.one_apply, Matrix.diagonal_mul]
    have hdet_eq : M.det = (Matrix.reindex e e M).det := (Matrix.det_reindex_self e M).symm
    rw [hdet_eq, hblk]
    have hunit_inv : ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ * ((1 : Matrix B B ℝ) - z • U_BB) = 1 :=
      Matrix.nonsing_inv_mul _ hinv_u
    -- Prove directly via block LDU: `[[1, B * D⁻¹], [0, 1]] * [[A - B D⁻¹ C, 0], [C, D]] = [[A, B], [C, D]]`!
    let A1 : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1 - U none none
    let B1 : Matrix Unit B ℝ := Matrix.of fun _ b => -U none (some b)
    let C1 : Matrix B Unit ℝ := Matrix.of fun b _ => -(z * U (some b) none)
    let D1 : Matrix B B ℝ := (1 : Matrix B B ℝ) - z • U_BB
    have hLDU : Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (B1 * D1⁻¹) 0 (1 : Matrix B B ℝ) *
        Matrix.fromBlocks (A1 - B1 * D1⁻¹ * C1) 0 C1 D1 =
        Matrix.fromBlocks A1 B1 C1 D1 := by
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · simp only [Matrix.one_mul]
        abel
      · simp only [Matrix.mul_zero, zero_add, Matrix.mul_assoc]
        dsimp only [D1]
        rw [hunit_inv, Matrix.mul_one]
      · simp only [Matrix.zero_mul, zero_add, Matrix.one_mul]
      · simp only [Matrix.zero_mul, zero_add, Matrix.one_mul]
    rw [← hLDU, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_comm]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, A1, B1, C1, Matrix.of_apply, Matrix.mul_apply, dotProduct,
      Matrix.mulVec]
    have hsum_eq : ∑ x : B, (∑ i : B, -U none (some i) * D1⁻¹ i x) * -(z * U (some x) none) =
        z * ∑ i : B, U_iB i * ∑ x : B, D1⁻¹ i x * U_Bi x := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by simp only [U_iB, U_Bi]; ring
    rw [hsum_eq]
  -- Series formula & bounds for `schurReturn U z` on `[0, 1)`
  have hschur_series : ∀ z : ℝ, 0 ≤ z → z < 1 →
      HasSum (fun m : ℕ => z ^ (m + 2) * dotProduct U_iB ((U_BB ^ m).mulVec U_Bi))
        (schurReturn U z - z * U none none) := fun z hz0 hz1 => by
    by_cases hz : z = 0
    · subst hz
      simp [schurReturn, hasSum_zero]
    · have hsum_mat := (neumann_inverse_and_det_pos U hU hz0 hz1).2.2
      have hterm : ∀ m : ℕ,
          z ^ (m + 2) * dotProduct U_iB ((U_BB ^ m).mulVec U_Bi) =
            z ^ 2 * dotProduct U_iB ((z ^ m • U_BB ^ m).mulVec U_Bi) := fun m => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, pow_add]; ring
      simp_rw [hterm]
      have hsub : schurReturn U z - z * U none none =
          z ^ 2 * dotProduct U_iB (((1 : Matrix B B ℝ) - z • U_BB)⁻¹.mulVec U_Bi) := by
        simp [schurReturn, hz, U_iB, U_Bi, U_BB]
      rw [hsub]
      apply HasSum.mul_left
      -- Apply the continuous linear map `M ↦ dotProduct U_iB (M.mulVec U_Bi)` to `hsum_mat`
      let L : Matrix B B ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => dotProduct U_iB (M.mulVec U_Bi)
            map_add' := fun M₁ M₂ => by rw [Matrix.add_mulVec, dotProduct_add]
            map_smul' := fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }
      exact L.hasSum hsum_mat
  obtain ⟨hnn_pow, _, _⟩ := submatrix_doublySubstochastic_pow_bounds U hU
  have hp_nonneg : ∀ m : ℕ, 0 ≤ dotProduct U_iB ((U_BB ^ m).mulVec U_Bi) := fun m =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hU.1 none (some b))
      (Finset.sum_nonneg fun c _ => mul_nonneg (hnn_pow m b c) (hU.1 (some c) none))
  have hp_sum_le : ∀ N : ℕ,
      U none none + ∑ m ∈ Finset.range N, dotProduct U_iB ((U_BB ^ m).mulVec U_Bi) ≤ 1 := by
    let a : ℕ → ℝ := fun m => ∑ b : B, ((U_BB ^ m).mulVec U_Bi) b
    have ha0 : U none none + a 0 ≤ 1 := by
      have hcol := hU.2.1 none
      rw [Fintype.sum_option] at hcol
      simpa [a, U_Bi] using hcol
    have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        mul_nonneg (hnn_pow m b c) (hU.1 (some c) none)
    have hstep : ∀ m : ℕ, dotProduct U_iB ((U_BB ^ m).mulVec U_Bi) + a (m + 1) ≤ a m := fun m => by
      have hcol_b : ∀ b : B, U_iB b + ∑ b' : B, U_BB b' b ≤ 1 := fun b => by
        have hcol := hU.2.1 (some b)
        rw [Fintype.sum_option] at hcol
        exact hcol
      have ha_succ : a (m + 1) = ∑ b : B, (∑ b' : B, U_BB b' b) * ((U_BB ^ m).mulVec U_Bi) b := by
        dsimp only [a]
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      rw [ha_succ, dotProduct, ← Finset.sum_add_distrib]
      calc ∑ b : B, (U_iB b * ((U_BB ^ m).mulVec U_Bi) b +
              (∑ b' : B, U_BB b' b) * ((U_BB ^ m).mulVec U_Bi) b)
          = ∑ b : B, (U_iB b + ∑ b' : B, U_BB b' b) * ((U_BB ^ m).mulVec U_Bi) b :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ b : B, 1 * ((U_BB ^ m).mulVec U_Bi) b :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hcol_b b)
              (Finset.sum_nonneg fun c _ => mul_nonneg (hnn_pow m b c) (hU.1 (some c) none))
        _ = a m := by simp [a]
    intro N
    have htele : (∑ m ∈ Finset.range N, dotProduct U_iB ((U_BB ^ m).mulVec U_Bi)) + a N ≤ a 0 := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep m]
    linarith [ha_nn N]
  have hq_bounds : ∀ z : ℝ, 0 ≤ z → z < 1 → 0 ≤ schurReturn U z ∧ schurReturn U z ≤ z := by
    intro z hz0 hz1
    have hser := hschur_series z hz0 hz1
    have hnonneg : 0 ≤ schurReturn U z - z * U none none := by
      rw [← hser.tsum_eq]
      exact tsum_nonneg fun m => mul_nonneg (pow_nonneg hz0 _) (hp_nonneg m)
    constructor
    · linarith [mul_nonneg hz0 (hU.1 none none)]
    · have hle : schurReturn U z - z * U none none ≤ z * (1 - U none none) := by
        rw [← hser.tsum_eq]
        refine hser.summable.tsum_le_of_sum_range_le fun N => ?_
        have hpart : ∑ m ∈ Finset.range N, z ^ (m + 2) * dotProduct U_iB ((U_BB ^ m).mulVec U_Bi) ≤
            z * ∑ m ∈ Finset.range N, dotProduct U_iB ((U_BB ^ m).mulVec U_Bi) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          have hpow : z ^ (m + 2) ≤ z := by
            calc z ^ (m + 2) = z * z ^ (m + 1) := by rw [pow_succ']
              _ ≤ z * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz0 hz1.le) hz0
              _ = z := mul_one z
          exact mul_le_mul_of_nonneg_right hpow (hp_nonneg m)
        linarith [mul_le_mul_of_nonneg_left (hp_sum_le N) hz0]
      linarith
  have hmono : MonotoneOn (schurReturn U) (Set.Ico 0 1) := by
    intro z₁ hz₁ z₂ hz₂ hle
    have hser1 := hschur_series z₁ hz₁.1 hz₁.2
    have hser2 := hschur_series z₂ hz₂.1 hz₂.2
    have hts_le : schurReturn U z₁ - z₁ * U none none ≤ schurReturn U z₂ - z₂ * U none none := by
      rw [← hser1.tsum_eq, ← hser2.tsum_eq]
      refine Summable.tsum_le_tsum (fun m => ?_) hser1.summable hser2.summable
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₁.1 hle _) (hp_nonneg m)
    have h1 : z₁ * U none none ≤ z₂ * U none none :=
      mul_le_mul_of_nonneg_right hle (hU.1 none none)
    linarith
  have hpart1 : ∀ z : ℝ, 0 < z → z < 1 →
      0 < ((1 : Matrix B B ℝ) - z • U_BB).det ∧
      IsUnit ((1 : Matrix B B ℝ) - z • U_BB).det ∧
      HasSum (fun m : ℕ => z ^ m • U_BB ^ m) ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ ∧
      (∑ F : Finset B, bernoulliPinProb z F *
        ((1 : Matrix (Option B) (Option B) ℝ) -
          diagKill (insert none (F.image some)) * U).det =
        ((1 : Matrix B B ℝ) - z • U_BB).det) ∧
      (z * ∑ F : Finset B, bernoulliPinProb z F *
        (((1 : Matrix (Option B) (Option B) ℝ) -
            diagKill (insert none (F.image some)) * U).det -
         ((1 : Matrix (Option B) (Option B) ℝ) -
            diagKill (F.image some) * U).det) =
        ((1 : Matrix B B ℝ) - z • U_BB).det * schurReturn U z) ∧
      0 ≤ schurReturn U z ∧ schurReturn U z ≤ z := fun z hz0 hz1 => by
    obtain ⟨hd, hu, hs⟩ := neumann_inverse_and_det_pos U hU hz0.le hz1
    have hP := havg_P z
    have hE := havg_E z
    have hS := hschur_det z hz0 hz1
    have hdiff_id : z * ∑ F : Finset B, bernoulliPinProb z F *
          (((1 : Matrix (Option B) (Option B) ℝ) -
              diagKill (insert none (F.image some)) * U).det -
           ((1 : Matrix (Option B) (Option B) ℝ) -
              diagKill (F.image some) * U).det) =
        ((1 : Matrix B B ℝ) - z • U_BB).det * schurReturn U z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hP, hE, hS]
      simp only [schurReturn, hz0.ne', ↓reduceIte, U_iB, U_Bi, U_BB]
      ring
    exact ⟨hd, hu, hs, hP, hdiff_id, (hq_bounds z hz0.le hz1).1, (hq_bounds z hz0.le hz1).2⟩
  -- Monotone limit as `z ↑ 1`
  have hlim : ∃ q₁ : ℝ, 0 ≤ q₁ ∧ q₁ ≤ 1 ∧ Tendsto (schurReturn U) (𝓝[<] 1) (nhds q₁) := by
    let S_img : Set ℝ := schurReturn U '' Set.Ico 0 1
    have hne : S_img.Nonempty := ⟨schurReturn U 0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
    have hbdd : BddAbove S_img := ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      exact (hq_bounds z hz.1 hz.2).2.trans hz.2.le⟩
    set q₁ : ℝ := sSup S_img
    have hq₁_nn : 0 ≤ q₁ := le_trans (hq_bounds 0 le_rfl zero_lt_one).1
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩)
    have hq₁_le1 : q₁ ≤ 1 := csSup_le hne (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hq_bounds z hz.1 hz.2).2.trans hz.2.le)
    refine ⟨q₁, hq₁_nn, hq₁_le1, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt : q₁ - ε < q₁ := by linarith
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    have hmem : Set.Ioo z₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hz₀.2
    filter_upwards [hmem] with z hz
    have hz_ico : z ∈ Set.Ico (0 : ℝ) 1 := ⟨hz₀.1.trans hz.1.le, hz.2⟩
    have h1 : schurReturn U z₀ ≤ schurReturn U z := hmono hz₀ hz_ico hz.1.le
    have h2 : schurReturn U z ≤ q₁ := le_csSup hbdd ⟨z, hz_ico, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨hpart1, hmono, hlim⟩

/-! ## 4. Finite-Pin Exposure Mixture Identity & Corollary 2.3 -/

private lemma finite_exposure_mixture_identity
    {V : Type*} [Fintype V] [DecidableEq V] (i : V)
    {Branch : Type*} [Fintype Branch] (E : FiniteExposureData V i Branch) :
    let ν (a : Branch) : ℝ :=
      (E.baseWeight a * E.z ^ (E.A_exp a).card *
        ((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det) / E.W_up
    let r_z : ℝ := ∑ a : Branch, ν a * schurReturn (E.U a) E.z
    (∀ a, 0 ≤ ν a) ∧
    (∑ a, ν a = 1) ∧
    E.W_down / E.W_up = r_z ∧
    0 ≤ r_z ∧
    E.W_down / (E.W_up + E.W_down) = r_z / (1 + r_z) := by
  intro ν r_z
  -- For each branch `a`, split `F : Finset {x // x ≠ i}` disjoint from `A_exp a` into `F_B : Finset B_a`
  have hsplit_branch : ∀ (a : Branch) (g : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i} → ℝ),
      ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb E.z F *
        (if Disjoint (E.A_exp a) (F.image Subtype.val) then
          g (Finset.univ.filter fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
              (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F)
         else 0) =
      E.z ^ (E.A_exp a).card *
        ∑ F_B : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i}, bernoulliPinProb E.z F_B * g F_B := by
    intro a g
    let A' : Finset {x : V // x ≠ i} := Finset.univ.filter fun x => x.1 ∈ E.A_exp a
    have hA'_card : A'.card = (E.A_exp a).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, fun h => E.hA_no_i a (h ▸ hy)⟩, by simp [A', hy], rfl⟩)
    have hdisj_iff : ∀ F : Finset {x : V // x ≠ i},
        Disjoint (E.A_exp a) (F.image Subtype.val) ↔ Disjoint F A' := fun F => by
      simp only [Finset.disjoint_left, Finset.mem_image, A', Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro h x hx hxA; exact h hxA ⟨x, hx, rfl⟩
      · rintro h y hy ⟨x, hx, rfl⟩; exact h hx hy
    have hcard_split : Fintype.card {x : V // x ≠ i} =
        (E.A_exp a).card + Fintype.card {x : V // x ∉ E.A_exp a ∧ x ≠ i} := by
      have hc : Fintype.card {x : V // x ∉ E.A_exp a ∧ x ≠ i} = A'ᶜ.card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun b _ => (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}))
          (fun b _ => by simp [A', b.2.1])
          (fun _ _ _ _ h => Subtype.ext (congr_arg (Subtype.val : {x : V // x ≠ i} → V) h))
          (fun x hx => by
            have hnot : x.1 ∉ E.A_exp a := by simpa [A'] using hx
            exact ⟨⟨x.1, hnot, x.2⟩, Finset.mem_univ _, rfl⟩)
      have := Finset.card_compl_add_card A'
      omega
    -- Biject `{F | Disjoint F A'}` with `Finset {x // x ∉ A_exp a ∧ x ≠ i}`
    have hrew_if : ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb E.z F *
          (if Disjoint (E.A_exp a) (F.image Subtype.val) then
            g (Finset.univ.filter fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
                (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F)
           else 0) =
        ∑ F ∈ Finset.univ.filter (fun F : Finset {x : V // x ≠ i} => Disjoint F A'),
          bernoulliPinProb E.z F *
            g (Finset.univ.filter fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
                (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hd : Disjoint F A'
      · simp [hd, (hdisj_iff F).mpr hd]
      · simp [hd, mt (hdisj_iff F).mp hd]
    rw [hrew_if, Finset.mul_sum]
    symm
    let embed : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i} → Finset {x : V // x ≠ i} :=
      fun F_B => F_B.image fun b => ⟨b.1, b.2.2⟩
    have hembed_inj : Function.Injective (fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
        (⟨b.1, b.2.2⟩ : {x : V // x ≠ i})) := fun _ _ h =>
      Subtype.ext (congr_arg (Subtype.val : {x : V // x ≠ i} → V) h)
    refine Finset.sum_bij (fun F_B _ => embed F_B) ?_ ?_ ?_ ?_
    · intro F_B _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left, embed,
        Finset.mem_image, A']
      rintro x ⟨b, _, rfl⟩ hxA
      exact b.2.1 hxA
    · intro F₁ _ F₂ _ h
      exact Finset.image_injective hembed_inj h
    · intro F hF
      have hdisj : Disjoint F A' := (Finset.mem_filter.mp hF).2
      let F_B : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i} :=
        Finset.univ.filter fun b => (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F
      refine ⟨F_B, Finset.mem_univ _, ?_⟩
      ext x
      simp only [embed, F_B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro hx
        have hnotA : x.1 ∉ E.A_exp a := fun h =>
          Finset.disjoint_left.mp hdisj hx (by simp [A', h])
        exact ⟨⟨x.1, hnotA, x.2⟩, hx, rfl⟩
    · intro F_B _
      have hfilt : (Finset.univ.filter fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
          (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ embed F_B) = F_B := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, embed, Finset.mem_image]
        constructor
        · rintro ⟨b', hb', h⟩; exact (hembed_inj h) ▸ hb'
        · intro hb; exact ⟨b, hb, rfl⟩
      rw [hfilt]
      have hcard_eq : (embed F_B).card = F_B.card := Finset.card_image_of_injective F_B hembed_inj
      have hcard_le : F_B.card ≤ Fintype.card {x : V // x ∉ E.A_exp a ∧ x ≠ i} := Finset.card_le_univ F_B
      unfold bernoulliPinProb
      rw [hcard_eq]
      have hexp : Fintype.card {x : V // x ≠ i} - F_B.card =
          (E.A_exp a).card + (Fintype.card {x : V // x ∉ E.A_exp a ∧ x ≠ i} - F_B.card) := by omega
      rw [hexp, pow_add]
      ring
  have hW_up_sum : E.W_up = ∑ a : Branch,
      E.baseWeight a * E.z ^ (E.A_exp a).card *
        ((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det := by
    rw [E.hW_up_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let g_up : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i} → ℝ := fun F_B =>
      ((1 : Matrix _ _ ℝ) - diagKill (insert none (F_B.image some)) * E.U a).det
    trans (E.baseWeight a * ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb E.z F *
          (if Disjoint (E.A_exp a) (F.image Subtype.val) then
            g_up (Finset.univ.filter fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
              (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F)
           else 0))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hd : Disjoint (E.A_exp a) (F.image Subtype.val)
      · simp only [hd, ↓reduceIte, g_up]
        rw [mul_left_comm]
        refine congrArg (fun d => E.baseWeight a * (bernoulliPinProb E.z F * d)) ?_
        refine congrArg Matrix.det ?_
        ext u v
        simp only [Matrix.sub_apply, Matrix.one_apply, diagKill, Matrix.diagonal_mul,
          Nat.cast_one, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image]
        cases eq_or_ne u v with | inl h => subst h; cases u <;> simp | inr h => cases u <;> simp [h]
      · simp only [hd, ↓reduceIte, mul_zero]
    · rw [hsplit_branch a g_up]
      dsimp only [g_up]
      rw [((step4_row_multilinearity_schur (E.U a) (E.hU_sub a)).1 E.z E.hz_pos E.hz_lt).2.2.2.1]
      ring
  have hW_down_sum : E.W_down = ∑ a : Branch,
      E.baseWeight a * E.z ^ (E.A_exp a).card *
        ((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det *
        schurReturn (E.U a) E.z := by
    rw [E.hW_down_eq, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let g_dn : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i} → ℝ := fun F_B =>
      ((1 : Matrix _ _ ℝ) - diagKill (insert none (F_B.image some)) * E.U a).det -
      ((1 : Matrix _ _ ℝ) - diagKill (F_B.image some) * E.U a).det
    trans (E.baseWeight a * E.z * ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb E.z F *
          (if Disjoint (E.A_exp a) (F.image Subtype.val) then
            g_dn (Finset.univ.filter fun b : {x : V // x ∉ E.A_exp a ∧ x ≠ i} =>
              (⟨b.1, b.2.2⟩ : {x : V // x ≠ i}) ∈ F)
           else 0))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hd : Disjoint (E.A_exp a) (F.image Subtype.val)
      · simp only [hd, ↓reduceIte, g_dn]
        have hring : ∀ x y : ℝ,
            E.z * (bernoulliPinProb E.z F * (E.baseWeight a * (x - y))) =
            E.baseWeight a * E.z * (bernoulliPinProb E.z F * (x - y)) := fun _ _ => by ring
        rw [hring]
        refine congrArg₂ (fun d₁ d₂ =>
          E.baseWeight a * E.z * (bernoulliPinProb E.z F * (d₁ - d₂))) ?_ ?_
        · refine congrArg Matrix.det ?_
          ext u v
          simp only [Matrix.sub_apply, Matrix.one_apply, diagKill, Matrix.diagonal_mul,
            Nat.cast_one, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image]
          cases eq_or_ne u v with | inl h => subst h; cases u <;> simp | inr h => cases u <;> simp [h]
        · refine congrArg Matrix.det ?_
          ext u v
          simp only [Matrix.sub_apply, Matrix.one_apply, diagKill, Matrix.diagonal_mul,
            Nat.cast_one, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image]
          cases eq_or_ne u v with | inl h => subst h; cases u <;> simp | inr h => cases u <;> simp [h]
      · simp only [hd, ↓reduceIte, mul_zero]
    · rw [hsplit_branch a g_dn]
      dsimp only [g_dn]
      have h4 := ((step4_row_multilinearity_schur (E.U a) (E.hU_sub a)).1 E.z E.hz_pos E.hz_lt).2.2.2.2.1
      calc E.baseWeight a * E.z * (E.z ^ (E.A_exp a).card *
            ∑ F_B : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i}, bernoulliPinProb E.z F_B *
              (((1 : Matrix _ _ ℝ) - diagKill (insert none (F_B.image some)) * E.U a).det -
               ((1 : Matrix _ _ ℝ) - diagKill (F_B.image some) * E.U a).det))
          = E.baseWeight a * E.z ^ (E.A_exp a).card *
            (E.z * ∑ F_B : Finset {x : V // x ∉ E.A_exp a ∧ x ≠ i}, bernoulliPinProb E.z F_B *
              (((1 : Matrix _ _ ℝ) - diagKill (insert none (F_B.image some)) * E.U a).det -
               ((1 : Matrix _ _ ℝ) - diagKill (F_B.image some) * E.U a).det)) := by ring
        _ = E.baseWeight a * E.z ^ (E.A_exp a).card *
            (((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det *
              schurReturn (E.U a) E.z) := by rw [h4]
        _ = E.baseWeight a * E.z ^ (E.A_exp a).card *
            ((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det *
            schurReturn (E.U a) E.z := by ring
  have hν_nn : ∀ a, 0 ≤ ν a := fun a => by
    have hdet := ((step4_row_multilinearity_schur (E.U a) (E.hU_sub a)).1 E.z E.hz_pos E.hz_lt).1
    exact div_nonneg (mul_nonneg (mul_nonneg (E.hweight_nonneg a) (pow_nonneg E.hz_pos.le _)) hdet.le)
      E.hW_pos.le
  have hν_sum : ∑ a, ν a = 1 := by
    simp only [ν, ← Finset.sum_div, ← hW_up_sum]
    exact div_self E.hW_pos.ne'
  have hr_eq : E.W_down / E.W_up = r_z := by
    rw [hW_down_sum]
    simp only [r_z, ν, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hr_nn : 0 ≤ r_z := Finset.sum_nonneg fun a _ =>
    mul_nonneg (hν_nn a)
      ((step4_row_multilinearity_schur (E.U a) (E.hU_sub a)).1 E.z E.hz_pos E.hz_lt).2.2.2.2.2.1
  have hd_eq : E.W_down / (E.W_up + E.W_down) = r_z / (1 + r_z) := by
    rw [← hr_eq]
    have hW_ne : E.W_up ≠ 0 := E.hW_pos.ne'
    have hden_ne : E.W_up + E.W_down ≠ 0 := by
      have hWd_nn : 0 ≤ E.W_down := by
        have := mul_nonneg hr_nn E.hW_pos.le
        rw [← hr_eq, div_mul_cancel₀ _ hW_ne] at this
        exact this
      linarith [E.hW_pos]
    field_simp [hW_ne, hden_ne]
  exact ⟨hν_nn, hν_sum, hr_eq, hr_nn, hd_eq⟩

theorem t02_exact_field_identity_bernoulli_schur :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (i : V) (D : Finset V)
      (z : ℝ), i ∉ D → 0 ≤ z → z ≤ 1 →
      ∀ (cyc : V → Finset V),
        (∀ x, x ∈ cyc x) →
        (∀ x y, y ∈ cyc x → cyc y = cyc x) →
        let colorings : Finset (V → Bool) :=
          Finset.univ.filter fun σ =>
            (∀ x y, y ∈ cyc x → σ y = σ x) ∧ (∀ x ∈ D, σ x = true)
        let downCount (σ : V → Bool) : ℕ :=
          (Finset.univ.filter fun x => σ x = false).card
        let W_up : ℝ := ∑ σ ∈ colorings.filter (fun σ => σ i = true), z ^ (downCount σ)
        let W_down : ℝ := ∑ σ ∈ colorings.filter (fun σ => σ i = false), z ^ (downCount σ)
        let Z_P (F : Finset {x : V // x ≠ i}) : ℝ :=
          ((colorings.filter fun σ =>
            σ i = true ∧ ∀ x ∈ F, σ x.1 = true).card : ℝ)
        let freeDown (F : Finset {x : V // x ≠ i}) : ℝ :=
          ((colorings.filter fun σ =>
            σ i = false ∧ ∀ x ∈ F, σ x.1 = true).card : ℝ)
        W_up = ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * Z_P F ∧
        W_down = z * ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * freeDown F) ∧
    (∀ (H : Type) [Fintype H] [DecidableEq H] (π : Equiv.Perm H) (K : Finset H),
      ((1 : Matrix H H ℝ) -
        diagKill K * Matrix.of (fun x y : H => if x = π y then (1 : ℝ) else 0)).det =
        if (∀ x : H, ∃ m : ℕ, π^[m] x ∈ K) then 1 else 0) ∧
    (∀ (H : Type) [Fintype H] [DecidableEq H] (Ω : Type) [Fintype Ω]
      (p : Ω → ℝ) (M : Ω → Matrix H H ℝ) (U : Matrix H H ℝ) (J : Finset H),
      (∑ ω, p ω = 1) →
      (∀ (S : Finset H),
        ∑ ω, p ω * ((M ω).submatrix (fun x : S => x.1) (fun x : S => x.1)).det =
          (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det) →
      ∑ ω, p ω * ((1 : Matrix H H ℝ) - diagKill J * M ω).det =
        ((1 : Matrix H H ℝ) - diagKill J * U).det) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B]
      (U : Matrix (Option B) (Option B) ℝ),
      IsDoublySubstochastic U →
      (∀ z : ℝ, 0 < z → z < 1 →
        let U_BB : Matrix B B ℝ := U.submatrix some some
        0 < ((1 : Matrix B B ℝ) - z • U_BB).det ∧
        IsUnit ((1 : Matrix B B ℝ) - z • U_BB).det ∧
        HasSum (fun m : ℕ => z ^ m • U_BB ^ m) ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ ∧
        (∑ F : Finset B, bernoulliPinProb z F *
          ((1 : Matrix (Option B) (Option B) ℝ) -
            diagKill (insert none (F.image some)) * U).det =
          ((1 : Matrix B B ℝ) - z • U_BB).det) ∧
        (z * ∑ F : Finset B, bernoulliPinProb z F *
          (((1 : Matrix (Option B) (Option B) ℝ) -
              diagKill (insert none (F.image some)) * U).det -
           ((1 : Matrix (Option B) (Option B) ℝ) -
              diagKill (F.image some) * U).det) =
          ((1 : Matrix B B ℝ) - z • U_BB).det * schurReturn U z) ∧
        0 ≤ schurReturn U z ∧ schurReturn U z ≤ z) ∧
      MonotoneOn (schurReturn U) (Set.Ico 0 1) ∧
      (∃ q₁ : ℝ, 0 ≤ q₁ ∧ q₁ ≤ 1 ∧ Tendsto (schurReturn U) (𝓝[<] 1) (nhds q₁))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (i : V)
      (Branch : Type) [Fintype Branch] (E : FiniteExposureData V i Branch),
      let ν (a : Branch) : ℝ :=
        (E.baseWeight a * E.z ^ (E.A_exp a).card *
          ((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det) / E.W_up
      let r_z : ℝ := ∑ a : Branch, ν a * schurReturn (E.U a) E.z
      (∀ a, 0 ≤ ν a) ∧
      (∑ a, ν a = 1) ∧
      E.W_down / E.W_up = r_z ∧
      0 ≤ r_z ∧
      E.W_down / (E.W_up + E.W_down) = r_z / (1 + r_z)) ∧
    (∀ (ι : Type) [Fintype ι] (Ω : Type) [MeasurableSpace Ω]
      (w : ι → ℝ) (μ : ι → Measure Ω) (Φ : Ω → ℝ) (ε : ℝ),
      (∀ F, 0 ≤ w F) → (∑ F, w F = 1) →
      (∀ F, ∫ a, Φ a ∂(μ F) ≤ ε) →
      ∑ F, w F * ∫ a, Φ a ∂(μ F) ≤ ε) :=
  ⟨fun _ _ _ i D z hi hz0 hz1 cyc h1 h2 => step1_bernoulli_fubini i D z hi hz0 hz1 cyc h1 h2,
   fun _ _ _ π K => perm_kill_det_indicator π K,
   fun _ _ _ _ _ p M U J hp hmom => exterior_moment_det_bridge p M U J hp hmom,
   fun _ _ _ U hU => step4_row_multilinearity_schur U hU,
   fun _ _ _ i _ _ E => finite_exposure_mixture_identity i E,
   fun _ _ _ _ w μ Φ ε hw hsum hle => by
     calc ∑ F, w F * ∫ a, Φ a ∂(μ F)
         ≤ ∑ F, w F * ε := Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (hle F) (hw F)
       _ = (∑ F, w F) * ε := (Finset.sum_mul _ _ _).symm
       _ = ε := by rw [hsum, one_mul]⟩

end HeisenbergFerromagnet
