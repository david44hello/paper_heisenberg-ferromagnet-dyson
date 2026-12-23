-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import OAI.MathematicalPhysics.Heisenberg.RoutedNetworks

/-!
# A Poincaré inequality on a box with small holes

If all clusters of removed sites near a box are much smaller than the box, then every site of the box
has a nearby site that is not removed, and the values of a function at these sites fluctuate by at most
the energy over the edges between sites that are not removed.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg OAI.Heisenberg.Geometry OAI.Heisenberg.LatticeComponents

namespace HeisenbergDyson.Holes

/-- The box with the corners `lo` and `hi`, enlarged by `r`. -/
def box {d : ℕ} (lo hi : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (lo j - r) (hi j + r)

private lemma mem_box_iff {d : ℕ} (lo hi : Fin d → ℤ) (r : ℕ) (u : Fin d → ℤ) :
    u ∈ box lo hi r ↔ ∀ j, lo j - r ≤ u j ∧ u j ≤ hi j + r := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma mem_box_zero_iff {d : ℕ} (lo hi : Fin d → ℤ) (u : Fin d → ℤ) :
    u ∈ box lo hi 0 ↔ ∀ j, lo j ≤ u j ∧ u j ≤ hi j := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma box_zero_nonempty {d : ℕ} (lo hi : Fin d → ℤ) (hlo : ∀ j, lo j ≤ hi j) :
    (box lo hi 0).Nonempty :=
  ⟨lo, (mem_box_zero_iff lo hi lo).mpr fun j => ⟨le_rfl, hlo j⟩⟩

private def mean {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ s, f x) / (s.card : ℝ)

private def variance {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ s, (f x - mean s f) ^ 2

private lemma sum_sub_mean {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∑ x ∈ s, (f x - mean s f) = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hs.card_pos)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean]
  field_simp <;> ring

private lemma two_mul_card_mul_variance {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    2 * (s.card : ℝ) * variance s f = ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 := by
  have h0 : ∑ x ∈ s, (f x - mean s f) = 0 := sum_sub_mean s hs f
  have h1 : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, (((f x - mean s f) ^ 2 - 2 * (f x - mean s f) * (f y - mean s f)) +
        (f y - mean s f) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcross : ∑ x ∈ s, ∑ y ∈ s, 2 * (f x - mean s f) * (f y - mean s f) = 0 := by
    calc ∑ x ∈ s, ∑ y ∈ s, 2 * (f x - mean s f) * (f y - mean s f)
        = ∑ x ∈ s, (2 * (f x - mean s f)) * ∑ y ∈ s, (f y - mean s f) := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum s _ _).symm
      _ = 0 := by simp [h0]
  have hfirst : ∑ x ∈ s, (s.card : ℝ) * (f x - mean s f) ^ 2 = (s.card : ℝ) * variance s f := by
    rw [variance, Finset.mul_sum]
  rw [hcross, hfirst]
  change 2 * (s.card : ℝ) * variance s f =
    (s.card : ℝ) * variance s f - 0 + (s.card : ℝ) * variance s f
  ring

private lemma sum_sq_sub_eq_variance_add {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) :
    ∑ x ∈ s, (f x - c) ^ 2 = variance s f + (s.card : ℝ) * (mean s f - c) ^ 2 := by
  have h0 : ∑ x ∈ s, (f x - mean s f) = 0 := sum_sub_mean s hs f
  have h1 : ∑ x ∈ s, (f x - c) ^ 2 =
      ∑ x ∈ s, ((f x - mean s f) ^ 2 + 2 * (mean s f - c) * (f x - mean s f) +
        (mean s f - c) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, h0, mul_zero, add_zero, variance]

private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have h := sum_sq_sub_eq_variance_add s hs f 0
    have hv : 0 ≤ variance s f := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hs.card_pos)
    have hcard0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
    simp only [sub_zero] at h
    have h1 : (s.card : ℝ) * (mean s f) ^ 2 ≤ ∑ x ∈ s, f x ^ 2 := by linarith
    have h2 : (s.card : ℝ) * ((s.card : ℝ) * (mean s f) ^ 2) ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hcard0
    have h3 : (s.card : ℝ) * ((s.card : ℝ) * (mean s f) ^ 2) = (∑ x ∈ s, f x) ^ 2 := by
      unfold mean
      field_simp <;> ring
    linarith

private lemma mean_map {α β : Type*} (s : Finset α) (f : α ↪ β) (g : β → ℝ) :
    mean (s.map f) g = mean s (fun x => g (f x)) := by
  simp [mean, Finset.sum_map, Finset.card_map]

private lemma variance_map {α β : Type*} (s : Finset α) (f : α ↪ β) (g : β → ℝ) :
    variance (s.map f) g = variance s (fun x => g (f x)) := by
  simp [variance, mean_map, Finset.sum_map]

private lemma variance_product_le {α β : Type*} (s : Finset α) (t : Finset β)
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → β → ℝ) :
    variance (s ×ˢ t) (fun p => f p.1 p.2) ≤
      (∑ a ∈ s, variance t (fun b => f a b)) + (∑ b ∈ t, variance s (fun a => f a b)) := by
  let m : ℝ := mean (s ×ˢ t) (fun p => f p.1 p.2)
  let mA : α → ℝ := fun a => mean t (fun b => f a b)
  have hmA : mean s mA = m := by
    simp only [mean, mA, m, Finset.sum_product, Finset.card_product, Nat.cast_mul]
    rw [← Finset.sum_div, div_div, mul_comm (t.card : ℝ) (s.card : ℝ)]
  have hdecomp : variance (s ×ˢ t) (fun p => f p.1 p.2) =
      (∑ a ∈ s, variance t (fun b => f a b)) + (t.card : ℝ) * variance s mA := by
    rw [variance, Finset.sum_product]
    have hinner : ∀ a ∈ s, ∑ b ∈ t, (f a b - m) ^ 2 =
        variance t (fun b => f a b) + (t.card : ℝ) * (mA a - m) ^ 2 :=
      fun a _ => sum_sq_sub_eq_variance_add t ht (fun b => f a b) m
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [variance, hmA]
  have hpair : ∀ a ∈ s, ∀ a' ∈ s,
      (t.card : ℝ) * (mA a - mA a') ^ 2 ≤ ∑ b ∈ t, (f a b - f a' b) ^ 2 := by
    intro a _ a' _
    have hdiff : mA a - mA a' = (∑ b ∈ t, (f a b - f a' b)) / (t.card : ℝ) := by
      simp only [mA, mean]
      rw [← sub_div, ← Finset.sum_sub_distrib]
    have hcs := sq_sum_le_card_mul_sum_sq' t (fun b => f a b - f a' b)
    have ht0 : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
    have htne : (t.card : ℝ) ≠ 0 := ht0.ne'
    have hmul : (t.card : ℝ) * ((t.card : ℝ) * (mA a - mA a') ^ 2) =
        (∑ b ∈ t, (f a b - f a' b)) ^ 2 := by
      rw [hdiff]
      field_simp <;> ring
    exact le_of_mul_le_mul_left (hmul.trans_le hcs) ht0
  have hsum_pair :
      2 * (s.card : ℝ) * ((t.card : ℝ) * variance s mA) ≤
      2 * (s.card : ℝ) * ∑ b ∈ t, variance s (fun a => f a b) := by
    calc 2 * (s.card : ℝ) * ((t.card : ℝ) * variance s mA)
        = (t.card : ℝ) * (2 * (s.card : ℝ) * variance s mA) := by ring
      _ = (t.card : ℝ) * ∑ a ∈ s, ∑ a' ∈ s, (mA a - mA a') ^ 2 := by
            rw [two_mul_card_mul_variance s hs mA]
      _ = ∑ a ∈ s, ∑ a' ∈ s, (t.card : ℝ) * (mA a - mA a') ^ 2 := by
            simp_rw [Finset.mul_sum]
      _ ≤ ∑ a ∈ s, ∑ a' ∈ s, ∑ b ∈ t, (f a b - f a' b) ^ 2 :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => hpair a ha a' ha'
      _ = ∑ a ∈ s, ∑ b ∈ t, ∑ a' ∈ s, (f a b - f a' b) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b ∈ t, ∑ a ∈ s, ∑ a' ∈ s, (f a b - f a' b) ^ 2 := Finset.sum_comm
      _ = ∑ b ∈ t, 2 * (s.card : ℝ) * variance s (fun a => f a b) := by
            refine Finset.sum_congr rfl fun b _ => (two_mul_card_mul_variance s hs _).symm
      _ = 2 * (s.card : ℝ) * ∑ b ∈ t, variance s (fun a => f a b) := by
            rw [Finset.mul_sum]
  have h2s : (0 : ℝ) < 2 * (s.card : ℝ) := by
    have : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    linarith
  have hvarA : (t.card : ℝ) * variance s mA ≤ ∑ b ∈ t, variance s (fun a => f a b) :=
    le_of_mul_le_mul_left hsum_pair h2s
  linarith

private lemma sum_Ico_diff_nat (h : ℤ → ℝ) (x : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico x (x + (n : ℤ)), (h (k + 1) - h k) = h (x + (n : ℤ)) - h x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico x (x + ((n + 1 : ℕ) : ℤ)) =
        insert (x + (n : ℤ)) (Finset.Ico x (x + (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hnotmem : x + (n : ℤ) ∉ Finset.Ico x (x + (n : ℤ)) := by
      simp only [Finset.mem_Ico]
      omega
    have hEq : x + ((n + 1 : ℕ) : ℤ) = x + (n : ℤ) + 1 := by push_cast; ring
    rw [hsplit, Finset.sum_insert hnotmem, ih, hEq]
    ring

private lemma sum_Ico_diff (h : ℤ → ℝ) {x y : ℤ} (hxy : x ≤ y) :
    ∑ k ∈ Finset.Ico x y, (h (k + 1) - h k) = h y - h x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + (n : ℤ) := ⟨(y - x).toNat, by omega⟩
  exact sum_Ico_diff_nat h x n

private lemma card_Ico_add_nat (x : ℤ) (n : ℕ) : (Finset.Ico x (x + (n : ℤ))).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico x (x + ((n + 1 : ℕ) : ℤ)) =
        insert (x + (n : ℤ)) (Finset.Ico x (x + (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hnotmem : x + (n : ℤ) ∉ Finset.Ico x (x + (n : ℤ)) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit]
    simp [hnotmem, ih]
    rw [show x + (n : ℤ) + 1 - x = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    simp

private lemma poincare_1d (a b : ℤ) (L : ℕ) (hab : a ≤ b) (hL : b - a ≤ (L : ℤ)) (h : ℤ → ℝ) :
    variance (Finset.Icc a b) h ≤
      (((L : ℝ) + 1) * (L : ℝ)) *
        ∑ k ∈ Finset.Icc a b, if k < b then (h k - h (k + 1)) ^ 2 else 0 := by
  let I := Finset.Icc a b
  have hI : I.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  let E : ℝ := ∑ k ∈ Finset.Ico a b, (h (k + 1) - h k) ^ 2
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hIco_card : (Finset.Ico a b).card ≤ L := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + (n : ℤ) := ⟨(b - a).toNat, by omega⟩
    rw [card_Ico_add_nat]
    omega
  have hI_card : I.card ≤ L + 1 := by
    have hsub : I = insert b (Finset.Ico a b) := by
      ext k; simp only [I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    calc I.card = (insert b (Finset.Ico a b)).card := by rw [hsub]
      _ ≤ (Finset.Ico a b).card + 1 := Finset.card_insert_le _ _
      _ ≤ L + 1 := by omega
  have hpair_le : ∀ x ∈ I, ∀ y ∈ I, (h x - h y) ^ 2 ≤ (L : ℝ) * E := by
    intro x hx y hy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    have hordered : ∀ u v : ℤ, a ≤ u → u ≤ v → v ≤ b → (h u - h v) ^ 2 ≤ (L : ℝ) * E := by
      intro u v hau huv hvb
      have hsub : Finset.Ico u v ⊆ Finset.Ico a b := by
        intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      have hcs := sq_sum_le_card_mul_sum_sq' (Finset.Ico u v) (fun k => h (k + 1) - h k)
      rw [sum_Ico_diff h huv] at hcs
      have hc : ((Finset.Ico u v).card : ℝ) ≤ (L : ℝ) :=
        Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub) hIco_card)
      have hs : ∑ k ∈ Finset.Ico u v, (h (k + 1) - h k) ^ 2 ≤ E :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg _
      rw [show (h u - h v) ^ 2 = (h v - h u) ^ 2 by ring]
      exact le_trans hcs (mul_le_mul hc hs (Finset.sum_nonneg fun k _ => sq_nonneg _) (Nat.cast_nonneg _))
    rcases le_total x y with hxy | hyx
    · exact hordered x y hx'.1 hxy hy'.2
    · rw [show (h x - h y) ^ 2 = (h y - h x) ^ 2 by ring]
      exact hordered y x hy'.1 hyx hx'.2
  have hdouble : 2 * (I.card : ℝ) * variance I h ≤
      (I.card : ℝ) * ((I.card : ℝ) * ((L : ℝ) * E)) := by
    rw [two_mul_card_mul_variance I hI h]
    calc ∑ x ∈ I, ∑ y ∈ I, (h x - h y) ^ 2
        ≤ ∑ _x ∈ I, ∑ _y ∈ I, ((L : ℝ) * E) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair_le x hx y hy
      _ = (I.card : ℝ) * ((I.card : ℝ) * ((L : ℝ) * E)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
  have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have h2v : 2 * variance I h ≤ (I.card : ℝ) * ((L : ℝ) * E) := by
    refine le_of_mul_le_mul_left ?_ hIpos
    rw [show (I.card : ℝ) * (2 * variance I h) = 2 * (I.card : ℝ) * variance I h by ring]
    exact hdouble
  have hv0 : 0 ≤ variance I h := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hI_card_real : (I.card : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hI_card
  have hsum_eq : E = ∑ k ∈ I, if k < b then (h k - h (k + 1)) ^ 2 else 0 := by
    symm
    rw [← Finset.sum_filter]
    have hfilt : I.filter (· < b) = Finset.Ico a b := by
      ext k; simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [← hsum_eq]
  have hLE0 : 0 ≤ (L : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) hE0
  calc variance I h
      ≤ 2 * variance I h := by linarith
    _ ≤ (I.card : ℝ) * ((L : ℝ) * E) := h2v
    _ ≤ ((L : ℝ) + 1) * ((L : ℝ) * E) := mul_le_mul_of_nonneg_right hI_card_real hLE0
    _ = (((L : ℝ) + 1) * (L : ℝ)) * E := by ring

private def fcons {d : ℕ} (a : ℤ) (x : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.cons a x

private lemma fcons_zero {d : ℕ} (a : ℤ) (x : Fin d → ℤ) :
    fcons a x 0 = a := by
  simp [fcons]

private lemma fcons_succ {d : ℕ} (a : ℤ) (x : Fin d → ℤ) (j : Fin d) :
    fcons a x j.succ = x j := by
  simp [fcons]

private lemma cons_update_zero {d : ℕ} (a b : ℤ) (x : Fin d → ℤ) :
    fcons b x = Function.update (fcons a x) 0 b := by
  funext i
  refine Fin.cases (by simp [Function.update_apply, fcons_zero])
    (fun j => by simp [Function.update_apply, fcons_succ, Fin.succ_ne_zero]) i

private lemma cons_update_succ {d : ℕ} (a : ℤ) (x : Fin d → ℤ) (j : Fin d) (b : ℤ) :
    fcons a (Function.update x j b) = Function.update (fcons a x) j.succ b := by
  funext i
  refine Fin.cases (by simp [Function.update_apply, fcons_zero, (Fin.succ_ne_zero j).symm])
    (fun k => ?_) i
  by_cases h : k = j
  · subst h; simp [Function.update_apply, fcons_succ]
  · simp [Function.update_apply, fcons_succ, h, Fin.succ_inj]

private lemma box_poincare (d : ℕ) (lo hi : Fin d → ℤ) (L : ℕ)
    (hlo : ∀ j, lo j ≤ hi j ∧ hi j - lo j ≤ (L : ℤ)) (G : (Fin d → ℤ) → ℝ) :
    variance (box lo hi 0) G ≤
      (((L : ℝ) + 1) * (L : ℝ)) *
        ∑ u ∈ box lo hi 0, ∑ j : Fin d,
          if u j < hi j then (G u - G (Function.update u j (u j + 1))) ^ 2 else 0 := by
  induction d with
  | zero =>
    have hne : (box lo hi 0).Nonempty := box_zero_nonempty lo hi fun j => (hlo j).1
    have h2 := two_mul_card_mul_variance (box lo hi 0) hne G
    have hzero : ∑ u ∈ box lo hi 0, ∑ v ∈ box lo hi 0, (G u - G v) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have huv : u = v := funext fun j => Fin.elim0 j
      simp [huv]
    rw [hzero] at h2
    have hcard : (0 : ℝ) < ((box lo hi 0).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hv : variance (box lo hi 0) G = 0 := by nlinarith
    rw [hv]
    simp
  | succ d ih =>
    let lo' : Fin d → ℤ := fun j => lo j.succ
    let hi' : Fin d → ℤ := fun j => hi j.succ
    let I₀ : Finset ℤ := Finset.Icc (lo 0) (hi 0)
    let B' : Finset (Fin d → ℤ) := box lo' hi' 0
    have hI₀ : I₀.Nonempty := ⟨lo 0, Finset.mem_Icc.mpr ⟨le_rfl, (hlo 0).1⟩⟩
    have hB' : B'.Nonempty := box_zero_nonempty lo' hi' fun j => (hlo j.succ).1
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => fcons p.1 p.2
        invFun := fun u => (u 0, fun j => u j.succ)
        left_inv := fun ⟨a, x⟩ => Prod.ext (by simp [fcons_zero]) (by funext j; simp [fcons_succ])
        right_inv := fun u => by
          funext i
          refine Fin.cases (by simp [fcons_zero]) (fun j => by simp [fcons_succ]) i }
    have hmap : (I₀ ×ˢ B').map e.toEmbedding = box lo hi 0 := by
      ext u
      simp only [Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply, mem_box_zero_iff]
      constructor
      · rintro ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa [e, fcons_zero, I₀, Finset.mem_Icc] using ha
        · intro j
          simpa [e, fcons_succ, B', lo', hi'] using (mem_box_zero_iff lo' hi' x).mp hx j
      · intro hu
        refine ⟨(u 0, fun j => u j.succ), ⟨?_, ?_⟩, e.right_inv u⟩
        · exact Finset.mem_Icc.mpr (hu 0)
        · exact (mem_box_zero_iff lo' hi' _).mpr fun j => hu j.succ
    have hvar_eq : variance (box lo hi 0) G = variance (I₀ ×ˢ B') (fun p => G (fcons p.1 p.2)) := by
      rw [← hmap, variance_map]
      rfl
    have hprod := variance_product_le I₀ B' hI₀ hB' (fun a x => G (fcons a x))
    let S1 : ℝ := ∑ a ∈ I₀, ∑ x ∈ B', ∑ j : Fin d,
      if x j < hi j.succ then
        (G (fcons a x) - G (Function.update (fcons a x) j.succ (fcons a x j.succ + 1))) ^ 2
      else 0
    let S2 : ℝ := ∑ a ∈ I₀, ∑ x ∈ B',
      if a < hi 0 then
        (G (fcons a x) - G (Function.update (fcons a x) 0 (fcons a x 0 + 1))) ^ 2
      else 0
    have hterm1 : ∑ a ∈ I₀, variance B' (fun x => G (fcons a x)) ≤
        (((L : ℝ) + 1) * (L : ℝ)) * S1 := by
      simp only [S1]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hih := ih lo' hi' (fun j => hlo j.succ) (fun x => G (fcons a x))
      refine le_trans hih (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hi', fcons_succ, cons_update_succ]
    have hterm2 : ∑ x ∈ B', variance I₀ (fun a => G (fcons a x)) ≤
        (((L : ℝ) + 1) * (L : ℝ)) * S2 := by
      simp only [S2]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1d := poincare_1d (lo 0) (hi 0) L (hlo 0).1 (hlo 0).2 (fun a => G (fcons a x))
      refine le_trans h1d (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fcons_zero, ← cons_update_zero a (a + 1) x]
    have hcombine : S2 + S1 =
        ∑ u ∈ box lo hi 0, ∑ j : Fin (d + 1),
          if u j < hi j then (G u - G (Function.update u j (u j + 1))) ^ 2 else 0 := by
      simp only [S1, S2]
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ a ∈ I₀,
          (∑ x ∈ B', if a < hi 0 then
              (G (fcons a x) - G (Function.update (fcons a x) 0 (fcons a x 0 + 1))) ^ 2
            else 0) +
          (∑ x ∈ B', ∑ j : Fin d, if x j < hi j.succ then
              (G (fcons a x) - G (Function.update (fcons a x) j.succ (fcons a x j.succ + 1))) ^ 2
            else 0) =
          ∑ x ∈ B', ∑ j : Fin (d + 1),
            if fcons a x j < hi j then
              (G (fcons a x) - G (Function.update (fcons a x) j (fcons a x j + 1))) ^ 2
            else 0 := by
        intro a _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [fcons_zero, fcons_succ]
      rw [Finset.sum_congr rfl hinner, ← hmap, Finset.sum_map, Finset.sum_product]
      rfl
    calc variance (box lo hi 0) G
        = variance (I₀ ×ˢ B') (fun p => G (fcons p.1 p.2)) := hvar_eq
      _ ≤ (∑ a ∈ I₀, variance B' (fun x => G (fcons a x))) +
            (∑ x ∈ B', variance I₀ (fun a => G (fcons a x))) := hprod
      _ ≤ (((L : ℝ) + 1) * (L : ℝ)) * S1 + (((L : ℝ) + 1) * (L : ℝ)) * S2 :=
            add_le_add hterm1 hterm2
      _ = (((L : ℝ) + 1) * (L : ℝ)) * (S2 + S1) := by ring
      _ = (((L : ℝ) + 1) * (L : ℝ)) *
            ∑ u ∈ box lo hi 0, ∑ j : Fin (d + 1),
              if u j < hi j then (G u - G (Function.update u j (u j + 1))) ^ 2 else 0 := by
            rw [hcombine]

private def walkEnergy {d : ℕ} {U : Set (Fin d → ℤ)} (g : (Fin d → ℤ) → ℝ) :
    ∀ {a b : Fin d → ℤ}, (latticeGraph U).Walk a b → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ q => (g a - g b) ^ 2 + walkEnergy g q

private lemma walkEnergy_nonneg {d : ℕ} {U : Set (Fin d → ℤ)} (g : (Fin d → ℤ) → ℝ)
    {a b : Fin d → ℤ} (p : (latticeGraph U).Walk a b) : 0 ≤ walkEnergy g p := by
  induction p with
  | nil => simp [walkEnergy]
  | cons _ _ ih => exact add_nonneg (sq_nonneg _) ih

private lemma walk_diff_sq_le {d : ℕ} {U : Set (Fin d → ℤ)} (g : (Fin d → ℤ) → ℝ)
    {a b : Fin d → ℤ} (p : (latticeGraph U).Walk a b) :
    (g a - g b) ^ 2 ≤ (p.length : ℝ) * walkEnergy g p := by
  induction p with
  | nil => simp [walkEnergy]
  | @cons a b c _ q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkEnergy]
    have hE : 0 ≤ walkEnergy g q := walkEnergy_nonneg g q
    rcases Nat.eq_zero_or_pos q.length with hq0 | hqpos
    · have hq0' : (q.length : ℝ) = 0 := by exact_mod_cast hq0
      rw [hq0'] at ih ⊢
      have hbc : g b - g c = 0 := by nlinarith [sq_nonneg (g b - g c)]
      have hac : g a - g c = g a - g b := by linarith
      rw [hac]
      linarith
    · have hn : (0 : ℝ) < (q.length : ℝ) := Nat.cast_pos.mpr hqpos
      have hid : (q.length : ℝ) *
          (((q.length : ℝ) + 1) * ((g a - g b) ^ 2 + walkEnergy g q) - (g a - g c) ^ 2) =
          ((q.length : ℝ) * (g a - g b) - (g b - g c)) ^ 2 +
            ((q.length : ℝ) + 1) * ((q.length : ℝ) * walkEnergy g q - (g b - g c) ^ 2) := by
        ring
      have hnn : 0 ≤ (q.length : ℝ) *
          (((q.length : ℝ) + 1) * ((g a - g b) ^ 2 + walkEnergy g q) - (g a - g c) ^ 2) := by
        rw [hid]
        nlinarith [sq_nonneg ((q.length : ℝ) * (g a - g b) - (g b - g c))]
      by_contra hlt
      push_neg at hlt
      have hneg : (q.length : ℝ) *
          (((q.length : ℝ) + 1) * ((g a - g b) ^ 2 + walkEnergy g q) - (g a - g c) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hn (by linarith)
      linarith

private lemma walk_start_mem_support {d : ℕ} {U : Set (Fin d → ℤ)} {a b : Fin d → ℤ}
    (p : (latticeGraph U).Walk a b) : a ∈ p.support := by
  cases p with
  | nil => simp [SimpleGraph.Walk.support_nil]
  | cons _ _ => simp [SimpleGraph.Walk.support_cons]

private lemma walk_length_le_card {d : ℕ} {U : Set (Fin d → ℤ)} {a b : Fin d → ℤ}
    (p : (latticeGraph U).Walk a b) (hp : p.IsPath)
    (S : Finset (Fin d → ℤ)) (hS : ∀ z ∈ p.support, z ∈ S) :
    p.length ≤ S.card := by
  induction p generalizing S with
  | nil => exact Nat.zero_le _
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
    have hq : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact hp.2
    have haS : a ∈ S := hS a (by simp [SimpleGraph.Walk.support_cons])
    have hS' : ∀ z ∈ q.support, z ∈ S.erase a := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun hza => hp.1 (hza ▸ hz), hS z (by simp [SimpleGraph.Walk.support_cons, hz])⟩
    have hqlen := ih hq (S.erase a) hS'
    have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma walkEnergy_le_sum {d : ℕ} {U : Set (Fin d → ℤ)} (g : (Fin d → ℤ) → ℝ)
    (B : Finset (Fin d → ℤ)) {a b : Fin d → ℤ} (p : (latticeGraph U).Walk a b)
    (hp : p.IsPath) (S : Finset (Fin d → ℤ))
    (hS : ∀ z ∈ p.support, z ∈ S) (hB : ∀ z ∈ p.support, z ∈ B) :
    walkEnergy g p ≤
      ∑ x ∈ S, ∑ y ∈ B, if Step x y ∧ x ∈ U ∧ y ∈ U then (g x - g y) ^ 2 else 0 := by
  induction p generalizing S with
  | nil =>
    simp only [walkEnergy]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
    have hq : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact hp.2
    have haS : a ∈ S := hS a (by simp [SimpleGraph.Walk.support_cons])
    have hbB : b ∈ B := hB b (by simp [SimpleGraph.Walk.support_cons, walk_start_mem_support q])
    have hS' : ∀ z ∈ q.support, z ∈ S.erase a := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun hza => hp.1 (hza ▸ hz), hS z (by simp [SimpleGraph.Walk.support_cons, hz])⟩
    have hB' : ∀ z ∈ q.support, z ∈ B := fun z hz =>
      hB z (by simp [SimpleGraph.Walk.support_cons, hz])
    have hrest := ih hq (S.erase a) hS' hB'
    have hhead : (g a - g b) ^ 2 ≤
        ∑ y ∈ B, if Step a y ∧ a ∈ U ∧ y ∈ U then (g a - g y) ^ 2 else 0 := by
      have hadj : Step a b ∧ a ∈ U ∧ b ∈ U := h
      have hterm : (if Step a b ∧ a ∈ U ∧ b ∈ U then (g a - g b) ^ 2 else 0) = (g a - g b) ^ 2 :=
        if_pos hadj
      have hnonneg : ∀ y ∈ B,
          0 ≤ (if Step a y ∧ a ∈ U ∧ y ∈ U then (g a - g y) ^ 2 else 0) :=
        fun y _ => by split_ifs; exact sq_nonneg _; exact le_rfl
      rw [← hterm]
      exact Finset.single_le_sum hnonneg hbB
    have hsplit : (∑ y ∈ B, if Step a y ∧ a ∈ U ∧ y ∈ U then (g a - g y) ^ 2 else 0) +
        (∑ x ∈ S.erase a, ∑ y ∈ B, if Step x y ∧ x ∈ U ∧ y ∈ U then (g x - g y) ^ 2 else 0) =
        ∑ x ∈ S, ∑ y ∈ B, if Step x y ∧ x ∈ U ∧ y ∈ U then (g x - g y) ^ 2 else 0 := by
      have h1 : (∑ x ∈ insert a (S.erase a),
          ∑ y ∈ B, if Step x y ∧ x ∈ U ∧ y ∈ U then (g x - g y) ^ 2 else 0) =
          (∑ y ∈ B, if Step a y ∧ a ∈ U ∧ y ∈ U then (g a - g y) ^ 2 else 0) +
          (∑ x ∈ S.erase a, ∑ y ∈ B, if Step x y ∧ x ∈ U ∧ y ∈ U then (g x - g y) ^ 2 else 0) :=
        Finset.sum_insert (by simp)
      rw [Finset.insert_erase haS] at h1
      exact h1.symm
    simp only [walkEnergy]
    linarith

/-- **Poincaré inequality on a box with holes.** The clusters of the set `Z` near the box have the size
`R ^ (1 / (100 d))` at most. -/
theorem hole_poincare (d : ℕ) (hd : 2 ≤ d) :
    ∃ K ≥ 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ lo hi : Fin d → ℤ,
      (∀ j, lo j ≤ hi j ∧ hi j - lo j ≤ 4 * R) → ∀ Z : Set (Fin d → ℤ), Z ⊆ box lo hi R →
      (∀ z ∈ Z, ∀ w ∈ Component Z z, dist z w ≤ (R : ℝ) ^ ((1 : ℝ) / (100 * d))) →
      ∃ ψ : (Fin d → ℤ) → Fin d → ℤ, (∀ u, ψ u ∉ Z) ∧
        (∀ u ∈ box lo hi 0, dist u (ψ u) ≤ K * (R : ℝ) ^ ((1 : ℝ) / (100 * d))) ∧
        ∀ g : (Fin d → ℤ) → ℝ, ∃ c : ℝ,
          ∑ u ∈ box lo hi 0, (g (ψ u) - c) ^ 2 ≤ K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) *
            ∑ x ∈ box lo hi R, ∑ y ∈ box lo hi R,
              if Step x y ∧ x ∉ Z ∧ y ∉ Z then (g x - g y) ^ 2 else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let ν : ℝ := (1 : ℝ) / (100 * (d : ℝ))
  have hν0 : 0 ≤ ν := by positivity
  have hν1 : ν < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨D, hD1, hroute⟩ := HullRouting.radial_routing hd ν 1 hν0 hν1 (by norm_num)
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨T, hT1, hT⟩ := RoutingDecay.eventually_half (C := 8 * D) hν1
  let K : ℝ := max (8 * D) (20 * (d : ℝ) * (40 * D) ^ (2 * d))
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), max 1 (Nat.ceil T), ?_⟩
  intro R hR lo hi hlo Z hZbox hcomp
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hRT : T ≤ (R : ℝ) :=
    le_trans (Nat.le_ceil T) (by exact_mod_cast le_trans (le_max_right _ _) hR)
  have hZfin : Z.Finite := (box lo hi R).finite_toSet.subset hZbox
  let j₀ : Fin d := ⟨0, by omega⟩
  let y : Fin d → ℤ := fun j => if j = j₀ then lo j - 3 * (R : ℤ) else lo j
  have hcomp' : ∀ z ∈ Z, ∀ w ∈ Component Z z, dist z w ≤ 1 * (1 + dist z y) ^ ν := by
    intro z hz w hw
    have hnotball : z ∉ Ball (R : ℤ) y := by
      intro hball
      have hj := hball j₀
      have hzj := ((mem_box_iff lo hi R z).mp (Finset.mem_coe.mp (hZbox hz)) j₀).1
      have hy0 : y j₀ = lo j₀ - 3 * (R : ℤ) := if_pos rfl
      rw [hy0] at hj
      have hR1z : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR1
      have habs : z j₀ - (lo j₀ - 3 * (R : ℤ)) ≤ |z j₀ - (lo j₀ - 3 * (R : ℤ))| := le_abs_self _
      omega
    have hdist_gt : (R : ℝ) < dist z y := by
      rw [dist_comm]
      by_contra hle
      push_neg at hle
      exact hnotball ((dist_le_iff_mem_ball (r := R) y z).mp hle)
    rw [one_mul]
    exact le_trans (hcomp z hz w hw)
      (Real.rpow_le_rpow (by positivity) (by linarith) hν0)
  obtain ⟨ψ, hψZ, _hψfin, hψstep⟩ := hroute Z hZfin y hcomp'
  let ρ : ℝ := 8 * D * (R : ℝ) ^ ν
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_le_R : ρ ≤ (R : ℝ) := by
    have hhalf := hT (R : ℝ) hRT
    linarith
  have hRν_ge_one : 1 ≤ (R : ℝ) ^ ν := Real.one_le_rpow hR1_real hν0
  have h1_le_ρ : 1 ≤ ρ := by nlinarith
  have hdist_bound : ∀ u ∈ box lo hi 0, D * (1 + dist u y) ^ ν ≤ ρ := by
    intro u hu
    have huball : u ∈ Ball ((7 * R : ℕ) : ℤ) y := by
      intro j
      have huj := (mem_box_zero_iff lo hi u).mp hu j
      have hloj := hlo j
      have hyj : y j = if j = j₀ then lo j - 3 * (R : ℤ) else lo j := rfl
      rw [hyj]
      split_ifs <;> (rw [abs_le]; push_cast; omega)
    have hduy : dist u y ≤ 7 * (R : ℝ) := by
      rw [dist_comm]
      have h := (dist_le_iff_mem_ball (r := 7 * R) y u).mpr huball
      push_cast at h
      exact h
    have h1 : (1 + dist u y) ^ ν ≤ (8 * (R : ℝ)) ^ ν :=
      Real.rpow_le_rpow (by linarith [dist_nonneg (x := u) (y := y)]) (by linarith) hν0
    have h2 : (8 * (R : ℝ)) ^ ν = (8 : ℝ) ^ ν * (R : ℝ) ^ ν :=
      Real.mul_rpow (by norm_num) (by positivity)
    have h3 : (8 : ℝ) ^ ν ≤ 8 := by
      calc (8 : ℝ) ^ ν ≤ (8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hν1)
        _ = 8 := Real.rpow_one 8
    have hRν0 : 0 ≤ (R : ℝ) ^ ν := by positivity
    calc D * (1 + dist u y) ^ ν
        ≤ D * (8 * (R : ℝ)) ^ ν := mul_le_mul_of_nonneg_left h1 hD0
      _ = D * ((8 : ℝ) ^ ν * (R : ℝ) ^ ν) := by rw [h2]
      _ ≤ D * (8 * (R : ℝ) ^ ν) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hRν0) hD0
      _ = ρ := by ring
  refine ⟨ψ, hψZ, ?_, ?_⟩
  · intro u hu
    let v : Fin d → ℤ := Function.update u j₀ (u j₀ + 1)
    have huv : Step u v := ⟨j₀, Or.inl (by simp [v]), fun k hk => by simp [v, hk]⟩
    obtain ⟨p, _, hpdist⟩ := hψstep u v huv
    have h1 : dist u (ψ u) ≤ ρ :=
      le_trans (hpdist (ψ u) (walk_start_mem_support p)) (hdist_bound u hu)
    have hK8 : 8 * D ≤ K := le_max_left _ _
    exact le_trans h1 (mul_le_mul_of_nonneg_right hK8 (by positivity))
  · intro g
    let r : ℕ := Nat.ceil ρ
    have hρ_le_r : ρ ≤ (r : ℝ) := Nat.le_ceil ρ
    have hr_le_R : r ≤ R := Nat.ceil_le.mpr hρ_le_R
    have hr_lt : (r : ℝ) < ρ + 1 := Nat.ceil_lt_add_one hρ_nonneg
    let E : (Fin d → ℤ) → ℝ := fun x =>
      ∑ y ∈ box lo hi R, if Step x y ∧ x ∉ Z ∧ y ∉ Z then (g x - g y) ^ 2 else 0
    have hE_nonneg : ∀ x, 0 ≤ E x := fun x =>
      Finset.sum_nonneg fun y _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    have hball_sub : ∀ u ∈ box lo hi 0, ballFinset d r u ⊆ box lo hi R := by
      intro u hu z hz
      have hzball : z ∈ Ball (r : ℤ) u := (mem_ballFinset d r u z).mp hz
      refine (mem_box_iff lo hi R z).mpr fun j => ?_
      have huj := (mem_box_zero_iff lo hi u).mp hu j
      have hzj := abs_le.mp (hzball j)
      have hrRz : (r : ℤ) ≤ (R : ℤ) := by exact_mod_cast hr_le_R
      omega
    have hedge : ∀ u ∈ box lo hi 0, ∀ v : Fin d → ℤ, Step u v →
        (g (ψ u) - g (ψ v)) ^ 2 ≤ (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x := by
      intro u hu v huv
      obtain ⟨p, hpath, hpdist⟩ := hψstep u v huv
      have hpsub : ∀ z ∈ p.support, z ∈ ballFinset d r u := by
        intro z hz
        rw [mem_ballFinset]
        exact (dist_le_iff_mem_ball u z).mp
          (le_trans (hpdist z hz) (le_trans (hdist_bound u hu) hρ_le_r))
      have hpbox : ∀ z ∈ p.support, z ∈ box lo hi R := fun z hz => hball_sub u hu (hpsub z hz)
      have h1 := walk_diff_sq_le g p
      have h2 : (p.length : ℝ) ≤ ((ballFinset d r u).card : ℝ) :=
        Nat.cast_le.mpr (walk_length_le_card p hpath (ballFinset d r u) hpsub)
      have h3 := walkEnergy_le_sum g (box lo hi R) p hpath (ballFinset d r u) hpsub hpbox
      have h3' : walkEnergy g p ≤ ∑ x ∈ ballFinset d r u, E x := by
        refine le_trans h3 (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : Step x y ∧ x ∉ Z ∧ y ∉ Z <;> simp [hxy]
      have hcard : ((ballFinset d r u).card : ℝ) = (2 * (r : ℝ) + 1) ^ d := by
        rw [ballFinset_card]; push_cast; rfl
      calc (g (ψ u) - g (ψ v)) ^ 2
          ≤ (p.length : ℝ) * walkEnergy g p := h1
        _ ≤ ((ballFinset d r u).card : ℝ) * walkEnergy g p :=
              mul_le_mul_of_nonneg_right h2 (walkEnergy_nonneg g p)
        _ ≤ ((ballFinset d r u).card : ℝ) * ∑ x ∈ ballFinset d r u, E x :=
              mul_le_mul_of_nonneg_left h3' (Nat.cast_nonneg _)
        _ = (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x := by rw [hcard]
    have hstep_sum :
        ∑ u ∈ box lo hi 0, ∑ j : Fin d,
          (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0) ≤
        (d : ℝ) * (2 * (r : ℝ) + 1) ^ d * ∑ u ∈ box lo hi 0, ∑ x ∈ ballFinset d r u, E x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hterm : ∀ j : Fin d,
          (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0) ≤
          (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x := by
        intro j
        split_ifs
        · exact hedge u hu _ ⟨j, Or.inl (by simp), fun k hk => by simp [hk]⟩
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hE_nonneg x)
      calc ∑ j : Fin d,
              (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0)
          ≤ ∑ _j : Fin d, ((2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x) :=
              Finset.sum_le_sum fun j _ => hterm j
        _ = (d : ℝ) * (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ ballFinset d r u, E x := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    have hdouble :
        ∑ u ∈ box lo hi 0, ∑ x ∈ ballFinset d r u, E x ≤
        (2 * (r : ℝ) + 1) ^ d * ∑ x ∈ box lo hi R, E x := by
      have hrewrite : ∑ u ∈ box lo hi 0, ∑ x ∈ ballFinset d r u, E x =
          ∑ u ∈ box lo hi 0, ∑ x ∈ box lo hi R, if x ∈ ballFinset d r u then E x else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_filter]
        have hfilt : (box lo hi R).filter (· ∈ ballFinset d r u) = ballFinset d r u := by
          ext x
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hx => hball_sub u hu hx
        rw [hfilt]
      rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (box lo hi 0).filter (fun u => x ∈ ballFinset d r u) ⊆ ballFinset d r x := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [mem_ballFinset] at hu ⊢
        exact ball_symm hu.2
      have hcard : (((box lo hi 0).filter (fun u => x ∈ ballFinset d r u)).card : ℝ) ≤
          (2 * (r : ℝ) + 1) ^ d := by
        calc (((box lo hi 0).filter (fun u => x ∈ ballFinset d r u)).card : ℝ)
            ≤ ((ballFinset d r x).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ = (2 * (r : ℝ) + 1) ^ d := by rw [ballFinset_card]; push_cast; rfl
      exact mul_le_mul_of_nonneg_right hcard (hE_nonneg x)
    have h2r : 2 * (r : ℝ) + 1 ≤ 40 * D * (R : ℝ) ^ ν := by
      have h1 : 2 * (r : ℝ) + 1 ≤ 5 * ρ := by linarith
      have h2 : 5 * ρ = 40 * D * (R : ℝ) ^ ν := by
        change 5 * (8 * D * (R : ℝ) ^ ν) = 40 * D * (R : ℝ) ^ ν
        ring
      linarith
    have hpow_2d : (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d ≤
        (40 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 20) := by
      have h1 : (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d = (2 * (r : ℝ) + 1) ^ (2 * d) := by
        rw [two_mul d, pow_add]
      have h2 : (2 * (r : ℝ) + 1) ^ (2 * d) ≤ (40 * D * (R : ℝ) ^ ν) ^ (2 * d) :=
        pow_le_pow_left₀ (by positivity) h2r (2 * d)
      have h3 : (40 * D * (R : ℝ) ^ ν) ^ (2 * d) =
          (40 * D) ^ (2 * d) * ((R : ℝ) ^ ν) ^ (2 * d) := mul_pow _ _ _
      have h4 : ((R : ℝ) ^ ν) ^ (2 * d) = (R : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [← Real.rpow_natCast ((R : ℝ) ^ ν) (2 * d), ← Real.rpow_mul (Nat.cast_nonneg R)]
        congr 1
        have h100d : (100 : ℝ) * (d : ℝ) ≠ 0 := by positivity
        rw [show ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) by push_cast; rfl]
        change (1 : ℝ) / (100 * (d : ℝ)) * (2 * (d : ℝ)) = (1 : ℝ) / 50
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff h100d (by norm_num)]
        ring
      have h5 : (R : ℝ) ^ ((1 : ℝ) / 50) ≤ (R : ℝ) ^ ((1 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hR1_real (by norm_num)
      calc (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d
          = (2 * (r : ℝ) + 1) ^ (2 * d) := h1
        _ ≤ (40 * D * (R : ℝ) ^ ν) ^ (2 * d) := h2
        _ = (40 * D) ^ (2 * d) * ((R : ℝ) ^ ν) ^ (2 * d) := h3
        _ = (40 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 50) := by rw [h4]
        _ ≤ (40 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
    have hRexp : (R : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 20) = (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
      rw [Real.rpow_add hRpos, ← Real.rpow_natCast (R : ℝ) 2, Nat.cast_ofNat]
    have hcoeff : (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
        ((d : ℝ) * (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d) ≤
        K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
      have h4R : (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) ≤ 20 * (R : ℝ) ^ 2 := by
        have hdiff : 20 * (R : ℝ) ^ 2 - (4 * (R : ℝ) + 1) * (4 * (R : ℝ)) =
            4 * (R : ℝ) * ((R : ℝ) - 1) := by ring
        have hnn : 0 ≤ 4 * (R : ℝ) * ((R : ℝ) - 1) := by
          have : 0 ≤ (R : ℝ) - 1 := sub_nonneg.mpr hR1_real
          positivity
        push_cast
        linarith
      have hK_ge : 20 * (d : ℝ) * (40 * D) ^ (2 * d) ≤ K := le_max_right _ _
      have h1 : (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
          ((d : ℝ) * ((2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d)) ≤
          (20 * (R : ℝ) ^ 2) * ((d : ℝ) * ((40 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 20))) := by
        refine mul_le_mul h4R ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow_2d (by positivity)
      have h2 : (20 * (R : ℝ) ^ 2) * ((d : ℝ) * ((40 * D) ^ (2 * d) * (R : ℝ) ^ ((1 : ℝ) / 20))) =
          (20 * (d : ℝ) * (40 * D) ^ (2 * d)) * (R : ℝ) ^ (2 + (1 : ℝ) / 20) := by
        rw [← hRexp]; ring
      calc (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
            ((d : ℝ) * (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d)
          = (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
            ((d : ℝ) * ((2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d)) := by ring
        _ ≤ (20 * (d : ℝ) * (40 * D) ^ (2 * d)) * (R : ℝ) ^ (2 + (1 : ℝ) / 20) :=
              h1.trans_eq h2
        _ ≤ K * (R : ℝ) ^ (2 + (1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right hK_ge (by positivity)
    refine ⟨mean (box lo hi 0) (fun u => g (ψ u)), ?_⟩
    have hpoinc := box_poincare d lo hi (4 * R)
      (fun j => ⟨(hlo j).1, by have h := (hlo j).2; push_cast at h ⊢; exact h⟩)
      (fun u => g (ψ u))
    have hS0 : 0 ≤ ∑ x ∈ box lo hi R, E x := Finset.sum_nonneg fun x _ => hE_nonneg x
    calc ∑ u ∈ box lo hi 0, (g (ψ u) - mean (box lo hi 0) (fun u => g (ψ u))) ^ 2
        = variance (box lo hi 0) (fun u => g (ψ u)) := rfl
      _ ≤ (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
            ∑ u ∈ box lo hi 0, ∑ j : Fin d,
              (if u j < hi j then (g (ψ u) - g (ψ (Function.update u j (u j + 1)))) ^ 2 else 0) :=
            hpoinc
      _ ≤ (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
            ((d : ℝ) * (2 * (r : ℝ) + 1) ^ d * ∑ u ∈ box lo hi 0, ∑ x ∈ ballFinset d r u, E x) :=
            mul_le_mul_of_nonneg_left hstep_sum (by positivity)
      _ ≤ (((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
            ((d : ℝ) * (2 * (r : ℝ) + 1) ^ d * ((2 * (r : ℝ) + 1) ^ d * ∑ x ∈ box lo hi R, E x)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hdouble (by positivity)
      _ = ((((4 * R : ℕ) : ℝ) + 1) * ((4 * R : ℕ) : ℝ) *
            ((d : ℝ) * (2 * (r : ℝ) + 1) ^ d * (2 * (r : ℝ) + 1) ^ d)) *
            ∑ x ∈ box lo hi R, E x := by ring
      _ ≤ (K * (R : ℝ) ^ (2 + (1 : ℝ) / 20)) * ∑ x ∈ box lo hi R, E x :=
            mul_le_mul_of_nonneg_right hcoeff hS0

end HeisenbergDyson.Holes
