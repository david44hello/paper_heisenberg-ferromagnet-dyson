-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The inequality of Golden and Thompson

The proof by repeated squaring follows the public Lean proof in google-deepmind/formal-papers-2023,
arxiv/2308.07014, MatrixConcentration.lean (Apache 2.0).
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson

/-! ### 1. Frobenius Cauchy–Schwarz and traces of `Xᴴ * X` -/

private lemma re_star_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  have hre_eq : (star z * z).re = z.re * z.re + z.im * z.im := by
    simp [Complex.mul_re, Complex.star_def]
  have him : (star z * z).im = 0 := by
    simp [Complex.mul_im, Complex.star_def]
    ring
  have hre : 0 ≤ (star z * z).re := by
    rw [hre_eq]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have heq : star z * z = ((star z * z).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [him]; simp
  have hnorm : ‖star z * z‖ = (star z * z).re := by
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  rw [← hnorm, norm_mul, norm_star, sq]

private lemma re_mul_self_add_im_mul_self (z : ℂ) :
    z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
  have h : (star z * z).re = z.re * z.re + z.im * z.im := by
    simp [Complex.mul_re, Complex.star_def]
  rw [← h, re_star_mul]

private lemma trace_mul_conjTranspose_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (A * Aᴴ).trace.re = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, re_mul_self_add_im_mul_self]

private lemma trace_conjTranspose_mul_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    (Bᴴ * B).trace.re = ∑ i : ι, ∑ j : ι, ‖B j i‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, re_mul_self_add_im_mul_self]

private lemma trace_mul_conjTranspose_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : (A * Aᴴ).trace.im = 0 := by
  simp [Matrix.trace, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring

private lemma trace_conjTranspose_mul_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : (Bᴴ * B).trace.im = 0 := by
  simp [Matrix.trace, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring

private lemma trace_mul_conjTranspose_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : 0 ≤ (A * Aᴴ).trace.re := by
  rw [trace_mul_conjTranspose_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma trace_conjTranspose_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : 0 ≤ (Bᴴ * B).trace.re := by
  rw [trace_conjTranspose_mul_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma complex_norm_eq_re_of_im_zero {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  conv_lhs => rw [hz]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

private lemma sq_norm_trace_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    ‖(A * B).trace‖ ^ 2 ≤ (A * Aᴴ).trace.re * (Bᴴ * B).trace.re := by
  rw [trace_mul_conjTranspose_re, trace_conjTranspose_mul_re]
  have htr : (A * B).trace = ∑ p : ι × ι, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply]
  have hA : ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 = ∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2 :=
    (Fintype.sum_prod_type fun p : ι × ι ↦ ‖A p.1 p.2‖ ^ 2).symm
  have hB : ∑ i : ι, ∑ j : ι, ‖B j i‖ ^ 2 = ∑ p : ι × ι, ‖B p.2 p.1‖ ^ 2 :=
    (Fintype.sum_prod_type fun p : ι × ι ↦ ‖B p.2 p.1‖ ^ 2).symm
  rw [htr, hA, hB]
  have h1 : ‖∑ p : ι × ι, A p.1 p.2 * B p.2 p.1‖ ≤
      ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    calc ‖∑ p : ι × ι, A p.1 p.2 * B p.2 p.1‖
        ≤ ∑ p : ι × ι, ‖A p.1 p.2 * B p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by simp only [norm_mul]
  have h2 : ‖∑ p : ι × ι, A p.1 p.2 * B p.2 p.1‖ ^ 2 ≤
      (∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : ι × ι ↦ ‖A p.1 p.2‖) (fun p : ι × ι ↦ ‖B p.2 p.1‖))

private lemma conjTranspose_mul_pow_eq_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (m : ℕ) :
    ∃ X : Matrix ι ι ℂ, (Mᴴ * M) ^ m = Xᴴ * X := by
  have hH : (Mᴴ * M)ᴴ = Mᴴ * M := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hHpow : ∀ k : ℕ, ((Mᴴ * M) ^ k)ᴴ = (Mᴴ * M) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((Mᴴ * M) ^ (k + 1))ᴴ
          = (Mᴴ * M * (Mᴴ * M) ^ k)ᴴ := by rw [pow_succ']
        _ = ((Mᴴ * M) ^ k)ᴴ * (Mᴴ * M)ᴴ := Matrix.conjTranspose_mul _ _
        _ = (Mᴴ * M) ^ k * (Mᴴ * M) := by rw [ih, hH]
        _ = (Mᴴ * M) ^ (k + 1) := (pow_succ _ _).symm
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨(Mᴴ * M) ^ k, ?_⟩
    rw [hHpow k, ← pow_add]
  · refine ⟨M * (Mᴴ * M) ^ k, ?_⟩
    rw [Matrix.conjTranspose_mul, hHpow k, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M,
      ← pow_succ', ← pow_add]
    congr 1
    omega

private lemma trace_conjTranspose_mul_pow_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (m : ℕ) : 0 ≤ ((Mᴴ * M) ^ m).trace.re := by
  obtain ⟨X, hX⟩ := conjTranspose_mul_pow_eq_conjTranspose_mul M m
  rw [hX]
  exact trace_conjTranspose_mul_re_nonneg X

private lemma norm_trace_conjTranspose_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (m : ℕ) :
    ‖((Mᴴ * M) ^ m).trace‖ = ((Mᴴ * M) ^ m).trace.re := by
  obtain ⟨X, hX⟩ := conjTranspose_mul_pow_eq_conjTranspose_mul M m
  rw [hX]
  exact complex_norm_eq_re_of_im_zero (trace_conjTranspose_mul_im X)
    (trace_conjTranspose_mul_re_nonneg X)

private lemma mul_pow_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (k : ℕ) :
    Q * (P * Q) ^ k = (Q * P) ^ k * Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Q * (P * Q) ^ (k + 1)
        = Q * ((P * Q) ^ k * (P * Q)) := by rw [pow_succ]
      _ = (Q * (P * Q) ^ k) * (P * Q) := by rw [Matrix.mul_assoc]
      _ = ((Q * P) ^ k * Q) * (P * Q) := by rw [ih]
      _ = (Q * P) ^ k * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = (Q * P) ^ (k + 1) * Q := by rw [← pow_succ]

private lemma trace_mul_pow_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (m : ℕ) :
    ((P * Q) ^ m).trace = ((Q * P) ^ m).trace := by
  cases m with
  | zero => simp
  | succ k =>
    rw [pow_succ', Matrix.mul_assoc, mul_pow_shift, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-! ### 2. Elementary word-doubling proof of Weyl's power-trace inequality -/

private def letter {ι : Type*} (M : Matrix ι ι ℂ) (b : Bool) : Matrix ι ι ℂ :=
  if b then Mᴴ else M

private lemma conjTranspose_letter {ι : Type*} (M : Matrix ι ι ℂ) (b : Bool) :
    (letter M b)ᴴ = letter M (!b) := by
  cases b <;> simp [letter]

private def evalList {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    List Bool → Matrix ι ι ℂ
  | [] => 1
  | b :: bs => letter M b * evalList M bs

private lemma evalList_append {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (l₁ l₂ : List Bool) :
    evalList M (l₁ ++ l₂) = evalList M l₁ * evalList M l₂ := by
  induction l₁ with
  | nil => simp [evalList]
  | cons b bs ih => simp [evalList, ih, Matrix.mul_assoc]

private lemma conjTranspose_evalList {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (l : List Bool) :
    (evalList M l)ᴴ = evalList M (l.reverse.map (!·)) := by
  induction l with
  | nil => simp [evalList]
  | cons b bs ih =>
    simp only [evalList, Matrix.conjTranspose_mul, ih, conjTranspose_letter,
      List.reverse_cons, List.map_append, List.map_cons, List.map_nil, evalList_append]
    simp [evalList]

private def evalWord {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) {n : ℕ}
    (w : Fin n → Bool) : Matrix ι ι ℂ :=
  evalList M (List.ofFn w)

private lemma evalWord_const_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (n : ℕ) :
    evalWord M (fun _ : Fin n ↦ false) = M ^ n := by
  induction n with
  | zero => simp [evalWord, evalList]
  | succ n ih =>
    rw [evalWord, List.ofFn_succ, evalList, ← evalWord, ih, pow_succ']
    simp [letter]

private lemma evalWord_alternating {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b₁ b₂ : Bool) :
    ∀ (m : ℕ) (w : Fin (2 * m) → Bool),
      (∀ i : Fin (2 * m), w i = if i.val % 2 = 0 then b₁ else b₂) →
      evalWord M w = (letter M b₁ * letter M b₂) ^ m
  | 0, _, _ => by simp [evalWord, evalList]
  | m + 1, w, hw => by
    have h0 : w ⟨0, by omega⟩ = b₁ := by simpa using hw ⟨0, by omega⟩
    have h1 : w ⟨1, by omega⟩ = b₂ := by simpa using hw ⟨1, by omega⟩
    have htail : ∀ i : Fin (2 * m),
        w ⟨i.val + 2, by omega⟩ = if i.val % 2 = 0 then b₁ else b₂ := by
      intro i
      have hi := hw ⟨i.val + 2, by omega⟩
      simpa [Nat.add_mod] using hi
    have hlist : List.ofFn w =
        b₁ :: b₂ :: List.ofFn (fun i : Fin (2 * m) ↦ w ⟨i.val + 2, by omega⟩) := by
      refine List.ext_getElem (by simp only [List.length_ofFn, List.length_cons]; omega)
        fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_ofFn] at hi₁
      match i with
      | 0 => simp only [List.getElem_ofFn, List.getElem_cons_zero]; exact h0
      | 1 => simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]; exact h1
      | j + 2 => simp
    rw [evalWord, hlist, evalList, evalList, ← evalWord,
      evalWord_alternating M b₁ b₂ m _ htail, ← Matrix.mul_assoc, ← pow_succ']

private def firstHalf {m : ℕ} (w : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun i ↦ w ⟨i.val, by omega⟩

private def secondHalf {m : ℕ} (w : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun i ↦ w ⟨m + i.val, by omega⟩

private def leftDouble {m : ℕ} (u : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun i ↦ if h : i.val < m then u ⟨i.val, h⟩ else !(u ⟨2 * m - 1 - i.val, by omega⟩)

private def rightDouble {m : ℕ} (v : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun i ↦ if h : i.val < m then !(v ⟨m - 1 - i.val, by omega⟩) else v ⟨i.val - m, by omega⟩

private def rot {n : ℕ} (hn : 0 < n) (r : ℕ) (w : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ w ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩

private lemma ofFn_eq_halves {m : ℕ} (w : Fin (2 * m) → Bool) :
    List.ofFn w = List.ofFn (firstHalf w) ++ List.ofFn (secondHalf w) := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]; omega)
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with h
  · rfl
  · simp only [secondHalf]
    congr 1
    ext
    dsimp
    omega

private lemma ofFn_leftDouble {m : ℕ} (u : Fin m → Bool) :
    List.ofFn (leftDouble u) = List.ofFn u ++ (List.ofFn u).reverse.map (!·) := by
  refine List.ext_getElem
    (by simp only [List.length_ofFn, List.length_append, List.length_map, List.length_reverse]; omega)
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn,
    List.getElem_map, List.getElem_reverse, leftDouble]
  split_ifs with h
  · rfl
  · congr 2
    ext
    dsimp
    omega

private lemma ofFn_rightDouble {m : ℕ} (v : Fin m → Bool) :
    List.ofFn (rightDouble v) = (List.ofFn v).reverse.map (!·) ++ List.ofFn v := by
  refine List.ext_getElem
    (by simp only [List.length_ofFn, List.length_append, List.length_map, List.length_reverse]; omega)
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_append, List.length_map, List.length_reverse,
    List.length_ofFn, List.getElem_map, List.getElem_reverse, rightDouble]

private lemma ofFn_rot {n : ℕ} (hn : 0 < n) (r : ℕ) (w : Fin n → Bool) :
    List.ofFn (rot hn r w) = (List.ofFn w).drop (r % n) ++ (List.ofFn w).take (r % n) := by
  have hk : r % n < n := Nat.mod_lt _ hn
  refine List.ext_getElem
    (by simp only [List.length_ofFn, List.length_append, List.length_drop, List.length_take]; omega)
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn, List.getElem_append, List.length_drop, List.length_ofFn,
    List.getElem_drop, List.getElem_take, rot]
  split_ifs with h
  · congr 1
    ext
    dsimp
    have hmod : (i + r) % n = (i + r % n) % n := by
      rw [Nat.add_mod i r n, Nat.add_mod i (r % n) n, Nat.mod_mod]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
    omega
  · congr 1
    ext
    dsimp
    have hmod : (i + r) % n = (i + r % n) % n := by
      rw [Nat.add_mod i r n, Nat.add_mod i (r % n) n, Nat.mod_mod]
    rw [hmod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma trace_evalWord_rot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {n : ℕ} (hn : 0 < n) (r : ℕ) (w : Fin n → Bool) :
    (evalWord M (rot hn r w)).trace = (evalWord M w).trace := by
  rw [evalWord, ofFn_rot, evalList_append, Matrix.trace_mul_comm, ← evalList_append,
    List.take_append_drop, ← evalWord]

private def alt {m : ℕ} (hm : 0 < m) (w : Fin (2 * m) → Bool) : ℕ :=
  ∑ i : Fin (2 * m),
    if w i ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0

private def internalAlt {m : ℕ} (u : Fin m → Bool) : ℕ :=
  ∑ i : Fin (m - 1), if u ⟨i.val, by omega⟩ ≠ u ⟨i.val + 1, by omega⟩ then 1 else 0

private lemma alt_le {m : ℕ} (hm : 0 < m) (w : Fin (2 * m) → Bool) :
    alt hm w ≤ 2 * m := by
  calc alt hm w ≤ ∑ _ : Fin (2 * m), 1 :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = 2 * m := by simp

private def rotEquiv {n : ℕ} (hn : 0 < n) (r : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + (n - r % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp
    have h1 : r % n < n := Nat.mod_lt _ hn
    have h2 : n * (r / n) + r % n = r := Nat.div_add_mod r n
    have h4 : n * (r / n + 1) = n * (r / n) + n := Nat.mul_succ n (r / n)
    have h3 : ((i.val + r) % n + (n - r % n)) % n = (i.val + r + (n - r % n)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h3, show i.val + r + (n - r % n) = i.val + n * (r / n + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp
    have h1 : r % n < n := Nat.mod_lt _ hn
    have h2 : n * (r / n) + r % n = r := Nat.div_add_mod r n
    have h4 : n * (r / n + 1) = n * (r / n) + n := Nat.mul_succ n (r / n)
    have h3 : ((i.val + (n - r % n)) % n + r) % n = (i.val + (n - r % n) + r) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h3, show i.val + (n - r % n) + r = i.val + n * (r / n + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

private lemma alt_rot {m : ℕ} (hm : 0 < m) (r : ℕ) (w : Fin (2 * m) → Bool) :
    alt hm (rot (by omega) r w) = alt hm w := by
  have h2m : 0 < 2 * m := by omega
  unfold alt
  refine Fintype.sum_equiv (rotEquiv h2m r) _ _ fun i ↦ ?_
  have hidx : ((i.val + 1) % (2 * m) + r) % (2 * m) = ((i.val + r) % (2 * m) + 1) % (2 * m) := by
    have h1 : ((i.val + 1) % (2 * m) + r) % (2 * m) = (i.val + 1 + r) % (2 * m) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : ((i.val + r) % (2 * m) + 1) % (2 * m) = (i.val + r + 1) % (2 * m) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, h2]
    congr 1
    omega
  have h1 : rot h2m r w i = w (rotEquiv h2m r i) := rfl
  have h2 : rot h2m r w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ h2m⟩ =
      w ⟨((rotEquiv h2m r i).val + 1) % (2 * m), Nat.mod_lt _ h2m⟩ := by
    change w ⟨((i.val + 1) % (2 * m) + r) % (2 * m), Nat.mod_lt _ h2m⟩ =
      w ⟨((i.val + r) % (2 * m) + 1) % (2 * m), Nat.mod_lt _ h2m⟩
    congr 1
    exact Fin.ext hidx
  have hcond :
      (rot h2m r w i ≠ rot h2m r w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ h2m⟩) ↔
      (w (rotEquiv h2m r i) ≠
        w ⟨((rotEquiv h2m r i).val + 1) % (2 * m), Nat.mod_lt _ h2m⟩) := by
    rw [h1, h2]
  by_cases h : w (rotEquiv h2m r i) ≠
      w ⟨((rotEquiv h2m r i).val + 1) % (2 * m), Nat.mod_lt _ h2m⟩
  · rw [if_pos (hcond.mpr h), if_pos h]
  · rw [if_neg (fun h' ↦ h (hcond.mp h')), if_neg h]

private lemma alt_eq_sum_halves {m : ℕ} (hm : 0 < m) (w : Fin (2 * m) → Bool) :
    alt hm w =
      internalAlt (firstHalf w) + internalAlt (secondHalf w) +
      (if w ⟨m - 1, by omega⟩ ≠ w ⟨m, by omega⟩ then 1 else 0) +
      (if w ⟨2 * m - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) := by
  unfold alt internalAlt firstHalf secondHalf
  have h1 : (∑ i : Fin (2 * m),
      if w i ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
      (∑ i : Fin (m + m),
      if w ⟨i.val, by omega⟩ ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) := by
    refine Fintype.sum_equiv (finCongr (two_mul m)) _ _ fun i ↦ ?_
    simp
  rw [h1, Fin.sum_univ_add]
  have hfirst : (∑ i : Fin m,
      if w ⟨i.val, by omega⟩ ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
      (∑ i : Fin (m - 1), if w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ then 1 else 0) +
      (if w ⟨m - 1, by omega⟩ ≠ w ⟨m, by omega⟩ then 1 else 0) := by
    have hm' : m = (m - 1) + 1 := by omega
    have hcast : (∑ i : Fin m,
        if w ⟨i.val, by omega⟩ ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
        (∑ i : Fin ((m - 1) + 1),
        if w ⟨i.val, by omega⟩ ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) := by
      refine Fintype.sum_equiv (finCongr hm') _ _ fun i ↦ ?_
      simp
    rw [hcast, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmod : (i.val + 1) % (2 * m) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_castSucc, hmod]
    · have hmod : (m - 1 + 1) % (2 * m) = m := by
        rw [show m - 1 + 1 = m by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_last, hmod]
  have hsecond : (∑ i : Fin m,
      if w ⟨(Fin.natAdd m i).val, by omega⟩ ≠
          w ⟨((Fin.natAdd m i).val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
      (∑ i : Fin (m - 1), if w ⟨m + i.val, by omega⟩ ≠ w ⟨m + (i.val + 1), by omega⟩ then 1 else 0) +
      (if w ⟨2 * m - 1, by omega⟩ ≠ w ⟨0, by omega⟩ then 1 else 0) := by
    have hm' : m = (m - 1) + 1 := by omega
    have hcast : (∑ i : Fin m,
        if w ⟨(Fin.natAdd m i).val, by omega⟩ ≠
            w ⟨((Fin.natAdd m i).val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) =
        (∑ i : Fin ((m - 1) + 1),
        if w ⟨m + i.val, by omega⟩ ≠
            w ⟨(m + i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) := by
      refine Fintype.sum_equiv (finCongr hm') _ _ fun i ↦ ?_
      have hc : (Fin.natAdd m i).val = m + i.val := by rw [Fin.val_natAdd]
      have hf : (finCongr hm' i).val = i.val := by simp
      simp only [hc, hf]
    rw [hcast, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmod : (m + i.val + 1) % (2 * m) = m + (i.val + 1) := by
        rw [show m + i.val + 1 = m + (i.val + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_castSucc, hmod]
    · have h1' : m + (m - 1) = 2 * m - 1 := by omega
      have hmod : (2 * m - 1 + 1) % (2 * m) = 0 := by
        rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
      simp only [Fin.val_last, h1', hmod]
  simp only [Fin.val_castAdd]
  rw [hfirst, hsecond]
  omega

private lemma internalAlt_rev_not {m : ℕ} (u : Fin m → Bool) :
    internalAlt (fun i : Fin m ↦ !(u ⟨m - 1 - i.val, by omega⟩)) = internalAlt u := by
  unfold internalAlt
  let e : Fin (m - 1) ≃ Fin (m - 1) :=
    { toFun := fun i ↦ ⟨m - 2 - i.val, by omega⟩
      invFun := fun i ↦ ⟨m - 2 - i.val, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hidx1 : (⟨m - 1 - i.val, by omega⟩ : Fin m) = ⟨m - 2 - i.val + 1, by omega⟩ := by
    ext; dsimp; omega
  have hidx2 : (⟨m - 1 - (i.val + 1), by omega⟩ : Fin m) = ⟨m - 2 - i.val, by omega⟩ := by
    ext; dsimp; omega
  simp only [hidx1, hidx2]
  have hiff : ((!u ⟨m - 2 - i.val + 1, by omega⟩) ≠ !u ⟨m - 2 - i.val, by omega⟩) ↔
      (u ⟨m - 2 - i.val, by omega⟩ ≠ u ⟨m - 2 - i.val + 1, by omega⟩) := by
    cases u ⟨m - 2 - i.val, by omega⟩ <;> cases u ⟨m - 2 - i.val + 1, by omega⟩ <;> simp
  split_ifs <;> tauto

private lemma alt_leftDouble {m : ℕ} (hm : 0 < m) (u : Fin m → Bool) :
    alt hm (leftDouble u) = 2 * internalAlt u + 2 := by
  rw [alt_eq_sum_halves hm (leftDouble u)]
  have h1 : firstHalf (leftDouble u) = u := by
    ext i
    simp only [firstHalf, leftDouble]
    rw [dif_pos i.isLt]
  have h2 : secondHalf (leftDouble u) = fun i : Fin m ↦ !(u ⟨m - 1 - i.val, by omega⟩) := by
    ext i
    simp only [secondHalf, leftDouble]
    rw [dif_neg (by omega)]
    congr 2
    ext
    dsimp
    omega
  have hb1 : leftDouble u ⟨m - 1, by omega⟩ ≠ leftDouble u ⟨m, by omega⟩ := by
    simp only [leftDouble]
    rw [dif_pos (by omega), dif_neg (by omega)]
    have heq : (⟨2 * m - 1 - m, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
    rw [heq]
    cases u ⟨m - 1, by omega⟩ <;> simp
  have hb2 : leftDouble u ⟨2 * m - 1, by omega⟩ ≠ leftDouble u ⟨0, by omega⟩ := by
    simp only [leftDouble]
    rw [dif_neg (by omega), dif_pos (by omega)]
    have heq : (⟨2 * m - 1 - (2 * m - 1), by omega⟩ : Fin m) = ⟨0, by omega⟩ := by
      ext; dsimp; omega
    rw [heq]
    cases u ⟨0, by omega⟩ <;> simp
  rw [h1, h2, internalAlt_rev_not, if_pos hb1, if_pos hb2]
  omega

private lemma alt_rightDouble {m : ℕ} (hm : 0 < m) (v : Fin m → Bool) :
    alt hm (rightDouble v) = 2 * internalAlt v + 2 := by
  rw [alt_eq_sum_halves hm (rightDouble v)]
  have h1 : firstHalf (rightDouble v) = fun i : Fin m ↦ !(v ⟨m - 1 - i.val, by omega⟩) := by
    ext i
    simp only [firstHalf, rightDouble]
    rw [dif_pos i.isLt]
  have h2 : secondHalf (rightDouble v) = v := by
    ext i
    simp only [secondHalf, rightDouble]
    rw [dif_neg (by omega)]
    congr 1
    ext
    dsimp
    omega
  have hb1 : rightDouble v ⟨m - 1, by omega⟩ ≠ rightDouble v ⟨m, by omega⟩ := by
    simp only [rightDouble]
    rw [dif_pos (by omega), dif_neg (by omega)]
    have heq1 : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, by omega⟩ := by ext; dsimp; omega
    have heq2 : (⟨m - m, by omega⟩ : Fin m) = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [heq1, heq2]
    cases v ⟨0, by omega⟩ <;> simp
  have hb2 : rightDouble v ⟨2 * m - 1, by omega⟩ ≠ rightDouble v ⟨0, by omega⟩ := by
    simp only [rightDouble]
    rw [dif_neg (by omega), dif_pos (by omega)]
    have heq1 : (⟨2 * m - 1 - m, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
    have heq2 : (⟨m - 1 - 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      Fin.ext (Nat.sub_zero (m - 1))
    rw [heq1, heq2]
    cases v ⟨m - 1, by omega⟩ <;> simp
  rw [h1, h2, internalAlt_rev_not, if_pos hb1, if_pos hb2]
  omega

private lemma alt_eq_two_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {m : ℕ} (hm : 0 < m) (w : Fin (2 * m) → Bool)
    (halt : alt hm w = 2 * m) :
    (evalWord M w).trace = ((Mᴴ * M) ^ m).trace := by
  have hall : ∀ i : Fin (2 * m),
      w i ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hlt : alt hm w < ∑ _ : Fin (2 * m), 1 := by
      refine Finset.sum_lt_sum (fun i _ ↦ by split_ifs <;> omega) ⟨i₀, Finset.mem_univ _, ?_⟩
      simp [hi₀]
    simp at hlt
    omega
  have hpat : ∀ k : ℕ, ∀ hk : k < 2 * m,
      w ⟨k, hk⟩ = if k % 2 = 0 then w ⟨0, by omega⟩ else !(w ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hne := hall ⟨k, by omega⟩
      have hmod : (k + 1) % (2 * m) = k + 1 := Nat.mod_eq_of_lt hk
      have hne' : w ⟨k, by omega⟩ ≠ w ⟨k + 1, hk⟩ := by
        simpa only [hmod] using hne
      by_cases he : k % 2 = 0
      · have ho : ¬ ((k + 1) % 2 = 0) := by omega
        rw [if_pos he] at hprev
        rw [if_neg ho]
        rw [hprev] at hne'
        cases h0 : w ⟨0, by omega⟩ <;> cases h1 : w ⟨k + 1, hk⟩ <;> simp_all
      · have he' : (k + 1) % 2 = 0 := by omega
        rw [if_neg he] at hprev
        rw [if_pos he']
        rw [hprev] at hne'
        cases h0 : w ⟨0, by omega⟩ <;> cases h1 : w ⟨k + 1, hk⟩ <;> simp_all
  cases h0 : w ⟨0, by omega⟩
  · have hw : ∀ i : Fin (2 * m), w i = if i.val % 2 = 0 then false else true := by
      intro i
      simpa [h0] using hpat i.val i.isLt
    have hletter : letter M false * letter M true = M * Mᴴ := by simp [letter]
    rw [evalWord_alternating M false true m w hw, hletter]
    exact trace_mul_pow_comm M Mᴴ m
  · have hw : ∀ i : Fin (2 * m), w i = if i.val % 2 = 0 then true else false := by
      intro i
      simpa [h0] using hpat i.val i.isLt
    have hletter : letter M true * letter M false = Mᴴ * M := by simp [letter]
    rw [evalWord_alternating M true false m w hw, hletter]

lemma norm_trace_pow_two_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {m : ℕ} (hm : 0 < m) :
    ‖(M ^ (2 * m)).trace‖ ≤ ((Mᴴ * M) ^ m).trace.re := by
  let f : (Fin (2 * m) → Bool) → ℝ := fun w ↦ ‖(evalWord M w).trace‖
  obtain ⟨w₀, _, hw₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (2 * m) → Bool)) f
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
  set S := f w₀
  have hS_nonneg : 0 ≤ S := norm_nonneg _
  have hle_S : ∀ w : Fin (2 * m) → Bool, f w ≤ S := fun w ↦ hw₀_max w (Finset.mem_univ w)
  have hM_le_S : ‖(M ^ (2 * m)).trace‖ ≤ S := by
    simpa [f, evalWord_const_false] using hle_S (fun _ ↦ false)
  by_cases hS0 : S = 0
  · exact hM_le_S.trans (hS0.le.trans (trace_conjTranspose_mul_pow_re_nonneg M m))
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
  let maxSet : Finset (Fin (2 * m) → Bool) := Finset.univ.filter fun w ↦ f w = S
  have hw₀_mem : w₀ ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨w, hw_mem, hw_alt_max⟩ := Finset.exists_max_image maxSet (alt hm) ⟨w₀, hw₀_mem⟩
  have hw_eq : f w = S := (Finset.mem_filter.mp hw_mem).2
  have halt_eq : alt hm w = 2 * m := by
    by_contra hne
    have hlt : alt hm w < 2 * m := lt_of_le_of_ne (alt_le hm w) hne
    have hex : ∃ i₀ : Fin (2 * m),
        w i₀ = w ⟨(i₀.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
      by_contra hall
      push_neg at hall
      have hfull : alt hm w = 2 * m := by
        unfold alt
        have h1 : ∀ i : Fin (2 * m),
            (if w i ≠ w ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0) = 1 :=
          fun i ↦ if_pos (hall i)
        simp [h1]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    set w' := rot (by omega : 0 < 2 * m) (i₀.val + m + 1) w
    have hfw' : f w' = S := by
      dsimp only [f, w']
      rw [trace_evalWord_rot]
      exact hw_eq
    have halt_w' : alt hm w' = alt hm w := alt_rot hm (i₀.val + m + 1) w
    have hbdry : w' ⟨m - 1, by omega⟩ = w' ⟨m, by omega⟩ := by
      dsimp only [w', rot]
      have hidx1 : (m - 1 + (i₀.val + m + 1)) % (2 * m) = i₀.val := by
        rw [show m - 1 + (i₀.val + m + 1) = i₀.val + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
      have hidx2 : (m + (i₀.val + m + 1)) % (2 * m) = (i₀.val + 1) % (2 * m) := by
        rw [show m + (i₀.val + m + 1) = (i₀.val + 1) + 2 * m by omega,
          Nat.add_mod_right]
      have hfin1 :
          (⟨(m - 1 + (i₀.val + m + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = i₀ := by
        ext; exact hidx1
      have hfin2 :
          (⟨(m + (i₀.val + m + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨(i₀.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        ext; exact hidx2
      rw [hfin1, hfin2]
      exact hi₀
    set u := firstHalf w' with hu
    set v := secondHalf w' with hv
    set wL := leftDouble u
    set wR := rightDouble v
    have hU : evalWord M wL = evalWord M u * (evalWord M u)ᴴ := by
      rw [evalWord, ofFn_leftDouble, evalList_append, ← conjTranspose_evalList, ← evalWord]
    have hV : evalWord M wR = (evalWord M v)ᴴ * evalWord M v := by
      rw [evalWord, ofFn_rightDouble, evalList_append, ← conjTranspose_evalList, ← evalWord]
    have hUV : evalWord M w' = evalWord M u * evalWord M v := by
      rw [evalWord, ofFn_eq_halves, evalList_append, ← evalWord, ← evalWord]
    have hL_norm : f wL = (evalWord M u * (evalWord M u)ᴴ).trace.re := by
      dsimp only [f]
      rw [hU]
      exact complex_norm_eq_re_of_im_zero (trace_mul_conjTranspose_im _)
        (trace_mul_conjTranspose_re_nonneg _)
    have hR_norm : f wR = ((evalWord M v)ᴴ * evalWord M v).trace.re := by
      dsimp only [f]
      rw [hV]
      exact complex_norm_eq_re_of_im_zero (trace_conjTranspose_mul_im _)
        (trace_conjTranspose_mul_re_nonneg _)
    have hcs : S ^ 2 ≤ f wL * f wR := by
      rw [← hfw', hL_norm, hR_norm]
      dsimp only [f]
      rw [hUV]
      exact sq_norm_trace_mul_le (evalWord M u) (evalWord M v)
    have hfL_le : f wL ≤ S := hle_S wL
    have hfR_le : f wR ≤ S := hle_S wR
    have hfL_nn : 0 ≤ f wL := norm_nonneg _
    have hfR_nn : 0 ≤ f wR := norm_nonneg _
    have hfL_eq : f wL = S := by nlinarith
    have hfR_eq : f wR = S := by nlinarith
    have hwL_mem : wL ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfL_eq⟩
    have hwR_mem : wR ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfR_eq⟩
    have haltL_le : alt hm wL ≤ alt hm w := hw_alt_max wL hwL_mem
    have haltR_le : alt hm wR ≤ alt hm w := hw_alt_max wR hwR_mem
    have halt_w'_le : alt hm w' ≤ internalAlt u + internalAlt v + 1 := by
      have hsum := alt_eq_sum_halves hm w'
      rw [← hu, ← hv, if_neg (not_not.mpr hbdry)] at hsum
      split_ifs at hsum <;> omega
    have haltL_eq : alt hm wL = 2 * internalAlt u + 2 := alt_leftDouble hm u
    have haltR_eq : alt hm wR = 2 * internalAlt v + 2 := alt_rightDouble hm v
    omega
  have hSw : S = ((Mᴴ * M) ^ m).trace.re := by
    rw [← hw_eq]
    dsimp only [f]
    rw [alt_eq_two_mul_trace M hm w halt_eq]
    exact norm_trace_conjTranspose_mul_pow M m
  exact hM_le_S.trans hSw.le

/-! ### 3. Lie–Trotter product formula and dyadic Golden–Thompson -/

section LieTrotter

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

private lemma matrix_linftyOpNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.one_apply_ne' hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  exact_mod_cast hle

private lemma norm_entry_le_linftyOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ l : ι, ‖M i l‖₊ :=
    Finset.single_le_sum (f := fun l : ι ↦ ‖M i l‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  have h2 : (∑ l : ι, ‖M i l‖₊) ≤ Finset.univ.sup fun r : ι ↦ ∑ l : ι, ‖M r l‖₊ :=
    Finset.le_sup (f := fun r : ι ↦ ∑ l : ι, ‖M r l‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

private lemma norm_pow_le_of_one_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    {X : A} {M : ℝ} (hM0 : 0 ≤ M) (hX : ‖X‖ ≤ M) (m : ℕ) :
    ‖X ^ m‖ ≤ M ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih =>
      rw [pow_succ', pow_succ']
      exact (norm_mul_le X (X ^ m)).trans (mul_le_mul hX ih (norm_nonneg _) hM0)

private lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    {X Y : A} {M : ℝ} (hM1 : 1 ≤ M) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (m : ℕ) :
    ‖X ^ m - Y ^ m‖ ≤ (m : ℝ) * M ^ m * ‖X - Y‖ := by
  have hM0 : 0 ≤ M := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
      have hdecomp : X ^ (m + 1) - Y ^ (m + 1) =
          X * (X ^ m - Y ^ m) + (X - Y) * Y ^ m := by
        rw [pow_succ', pow_succ']
        calc X * X ^ m - Y * Y ^ m
            = X * X ^ m - X * Y ^ m + (X * Y ^ m - Y * Y ^ m) := by abel
          _ = X * (X ^ m - Y ^ m) + (X - Y) * Y ^ m := by rw [mul_sub, sub_mul]
      have h1' : ‖X * (X ^ m - Y ^ m)‖ ≤ M * ((m : ℝ) * M ^ m * ‖X - Y‖) :=
        (norm_mul_le _ _).trans (mul_le_mul hX ih (norm_nonneg _) hM0)
      have h2' : ‖(X - Y) * Y ^ m‖ ≤ ‖X - Y‖ * M ^ m :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le_of_one_le h1 hM0 hY m) (norm_nonneg _))
      have hMm : M ^ m ≤ M ^ (m + 1) := by
        rw [pow_succ']
        exact le_mul_of_one_le_left (pow_nonneg hM0 m) hM1
      calc ‖X ^ (m + 1) - Y ^ (m + 1)‖
          ≤ ‖X * (X ^ m - Y ^ m)‖ + ‖(X - Y) * Y ^ m‖ := hdecomp ▸ norm_add_le _ _
        _ ≤ M * ((m : ℝ) * M ^ m * ‖X - Y‖) + ‖X - Y‖ * M ^ m := add_le_add h1' h2'
        _ ≤ (m : ℝ) * M ^ (m + 1) * ‖X - Y‖ + M ^ (m + 1) * ‖X - Y‖ := by
            have heq : M * ((m : ℝ) * M ^ m * ‖X - Y‖) = (m : ℝ) * M ^ (m + 1) * ‖X - Y‖ := by
              rw [pow_succ']; ring
            have hle2 : ‖X - Y‖ * M ^ m ≤ M ^ (m + 1) * ‖X - Y‖ := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hMm (norm_nonneg _)
            linarith
        _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖X - Y‖ := by push_cast; ring

private lemma exp_eq_tsum_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) :
    NormedSpace.exp U = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • U ^ n := by
  have hrat_eq : ∀ n : ℕ, ((n.factorial : ℚ)⁻¹ : ℚ) • U ^ n = (n.factorial : ℝ)⁻¹ • U ^ n := by
    intro n
    rw [← algebraMap_smul ℝ ((n.factorial : ℚ)⁻¹ : ℚ) (U ^ n)]
    simp
  first
  | exact congr_fun (NormedSpace.exp_eq_tsum ℝ) U
  | exact NormedSpace.exp_eq_tsum ℝ U
  | (rw [congr_fun NormedSpace.exp_eq_tsum U]; simp only [hrat_eq])
  | (rw [NormedSpace.exp_eq_tsum U]; simp only [hrat_eq])
  | (rw [NormedSpace.exp_eq_tsum]; simp only [hrat_eq])
  | rw [NormedSpace.exp_eq_tsum]

private lemma summable_pow_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * x)
  rw [← summable_nat_add_iff N]
  have hbound : ∀ n : ℕ,
      x ^ (n + N) / ((n + N).factorial : ℝ) ≤
        (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : (0 : ℝ) < ((n + 1 + N : ℕ) : ℝ) := by positivity
      have hstep : x / ((n + 1 + N : ℕ) : ℝ) ≤ 1 / 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2x : 2 * x ≤ ((n + 1 + N : ℕ) : ℝ) := by
          push_cast
          linarith
        have hle : x * ((n + 1 + N : ℕ) : ℝ)⁻¹ ≤
            (((n + 1 + N : ℕ) : ℝ) / 2) * ((n + 1 + N : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
        have hcancel : (((n + 1 + N : ℕ) : ℝ) / 2) * ((n + 1 + N : ℕ) : ℝ)⁻¹ = 1 / 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hpos.ne']
        rw [div_eq_mul_inv]
        exact hle.trans_eq hcancel
      have hfac : ((n + 1 + N).factorial : ℝ) =
          ((n + 1 + N : ℕ) : ℝ) * ((n + N).factorial : ℝ) := by
        have h1 : n + 1 + N = (n + N) + 1 := by omega
        rw [h1, Nat.factorial_succ]
        push_cast
        ring
      have heq : x ^ (n + 1 + N) / ((n + 1 + N).factorial : ℝ) =
          (x ^ (n + N) / ((n + N).factorial : ℝ)) * (x / ((n + 1 + N : ℕ) : ℝ)) := by
        have h1 : n + 1 + N = (n + N) + 1 := by omega
        rw [hfac, h1, pow_succ, div_mul_div_comm, mul_comm ((n + N).factorial : ℝ)]
      rw [heq, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hstep (by positivity) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound ?_
  exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).summable.mul_left _

private lemma hasSum_exp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • U ^ n) (NormedSpace.exp U) := by
  have hdom : ∀ n : ℕ, ‖(n.factorial : ℝ)⁻¹ • U ^ n‖ ≤ ‖U‖ ^ n / (n.factorial : ℝ) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_pow_le_of_one_le matrix_linftyOpNorm_one_le (norm_nonneg U) le_rfl n)
      (by positivity)
  have hs : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • U ^ n) :=
    Summable.of_norm_bounded (summable_pow_div_factorial (norm_nonneg U)) hdom
  rw [exp_eq_tsum_real U]
  exact hs.hasSum

private lemma norm_exp_sub_one_sub_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : ‖U‖ ≤ 1 / 2) :
    ‖NormedSpace.exp U - (1 + U)‖ ≤ 2 * ‖U‖ ^ 2 := by
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • U ^ n) (NormedSpace.exp U) :=
    hasSum_exp_real U
  have hshift :
      HasSum (fun n : ℕ ↦ ((n + 2).factorial : ℝ)⁻¹ • U ^ (n + 2))
        (NormedSpace.exp U - (1 + U)) := by
    have h := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ] using h
  have hdom : ∀ n : ℕ,
      ‖((n + 2).factorial : ℝ)⁻¹ • U ^ (n + 2)‖ ≤
        ‖U‖ ^ 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ‖U ^ (n + 2)‖ ≤ ‖U‖ ^ (n + 2) :=
      norm_pow_le_of_one_le matrix_linftyOpNorm_one_le (norm_nonneg U) le_rfl (n + 2)
    have hfac_ge : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + 2))
    have hinv : ((n + 2).factorial : ℝ)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ zero_lt_one hfac_ge
    have hUn : ‖U‖ ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (norm_nonneg U) hU n
    calc ((n + 2).factorial : ℝ)⁻¹ * ‖U ^ (n + 2)‖
        ≤ 1 * ‖U‖ ^ (n + 2) :=
          mul_le_mul hinv hpow (norm_nonneg _) zero_le_one
      _ = ‖U‖ ^ 2 * ‖U‖ ^ n := by rw [one_mul, pow_add, mul_comm]
      _ ≤ ‖U‖ ^ 2 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hUn (sq_nonneg _)
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (2 : ℝ) := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [hval] at h
  have hreal : HasSum (fun n : ℕ ↦ ‖U‖ ^ 2 * (1 / 2 : ℝ) ^ n) (‖U‖ ^ 2 * 2) :=
    hgeom.mul_left (‖U‖ ^ 2)
  have hsnorm : Summable (fun n : ℕ ↦ ‖((n + 2).factorial : ℝ)⁻¹ • U ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hreal.summable
  rw [← hshift.tsum_eq]
  calc ‖∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • U ^ (n + 2)‖
      ≤ ∑' n : ℕ, ‖((n + 2).factorial : ℝ)⁻¹ • U ^ (n + 2)‖ := norm_tsum_le_tsum_norm hsnorm
    _ ≤ ∑' n : ℕ, ‖U‖ ^ 2 * (1 / 2 : ℝ) ^ n :=
        hsnorm.tsum_le_tsum hdom hreal.summable
    _ = ‖U‖ ^ 2 * 2 := hreal.tsum_eq
    _ = 2 * ‖U‖ ^ 2 := mul_comm _ _

private lemma norm_exp_le_exp_two_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : ‖W‖ ≤ 1 / 2) :
    ‖NormedSpace.exp W‖ ≤ Real.exp (2 * ‖W‖) := by
  have hrem : ‖NormedSpace.exp W - (1 + W)‖ ≤ 2 * ‖W‖ ^ 2 :=
    norm_exp_sub_one_sub_le_two hW
  have hdecomp : NormedSpace.exp W = (1 + W) + (NormedSpace.exp W - (1 + W)) := by abel
  have h1W : ‖(1 : Matrix ι ι ℂ) + W‖ ≤ 1 + ‖W‖ :=
    (norm_add_le _ _).trans (add_le_add matrix_linftyOpNorm_one_le le_rfl)
  have h2sq : 2 * ‖W‖ ^ 2 ≤ ‖W‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg W) (by linarith)
  have hle1 : ‖NormedSpace.exp W‖ ≤ 2 * ‖W‖ + 1 := by
    have htri : ‖NormedSpace.exp W‖ ≤ ‖(1 : Matrix ι ι ℂ) + W‖ +
        ‖NormedSpace.exp W - (1 + W)‖ := by
      conv_lhs => rw [hdecomp]
      exact norm_add_le _ _
    linarith
  exact hle1.trans (Real.add_one_le_exp (2 * ‖W‖))

private lemma norm_exp_mul_exp_sub_exp_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C r K t : ℝ} (hC : 0 ≤ C) (hK1 : 1 ≤ K) (ht0 : 0 ≤ t) (hKt_r : K * t ≤ r) (hKt_1 : K * t ≤ 1)
    (hexp : ∀ U : Matrix ι ι ℂ, ‖U‖ ≤ r → ‖NormedSpace.exp U - (1 + U)‖ ≤ C * ‖U‖ ^ 2)
    {A B : Matrix ι ι ℂ} (hKA : ‖A‖ ≤ K) (hKB : ‖B‖ ≤ K) (hKAB : ‖A + B‖ ≤ K) :
    ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • A + t • B)‖ ≤
      (K ^ 2 + 2 * (1 + K) * (C * K ^ 2) + (C * K ^ 2) ^ 2 + C * K ^ 2) * t ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have ht1 : t ≤ 1 := (le_mul_of_one_le_left ht0 hK1).trans hKt_1
  have hU : ‖t • A‖ ≤ K * t := by
    rw [norm_smul, Real.norm_of_nonneg ht0, mul_comm]
    exact mul_le_mul_of_nonneg_right hKA ht0
  have hV : ‖t • B‖ ≤ K * t := by
    rw [norm_smul, Real.norm_of_nonneg ht0, mul_comm]
    exact mul_le_mul_of_nonneg_right hKB ht0
  have hUV : ‖t • A + t • B‖ ≤ K * t := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg ht0, mul_comm]
    exact mul_le_mul_of_nonneg_right hKAB ht0
  have hquad : ∀ W : Matrix ι ι ℂ, ‖W‖ ≤ K * t →
      ‖NormedSpace.exp W - (1 + W)‖ ≤ C * K ^ 2 * t ^ 2 := fun W hW ↦ by
    refine (hexp W (hW.trans hKt_r)).trans ?_
    have hsq : ‖W‖ ^ 2 ≤ (K * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
    calc C * ‖W‖ ^ 2 ≤ C * (K * t) ^ 2 := mul_le_mul_of_nonneg_left hsq hC
      _ = C * K ^ 2 * t ^ 2 := by ring
  have hR₁ := hquad (t • A) hU
  have hR₂ := hquad (t • B) hV
  have hR₃ := hquad (t • A + t • B) hUV
  have h1U : ‖(1 : Matrix ι ι ℂ) + t • A‖ ≤ 1 + K := by
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := matrix_linftyOpNorm_one_le
    have h2 := norm_add_le (1 : Matrix ι ι ℂ) (t • A)
    have h3 : K * t ≤ K := mul_le_of_le_one_right hK0 ht1
    linarith
  have h1V : ‖(1 : Matrix ι ι ℂ) + t • B‖ ≤ 1 + K := by
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := matrix_linftyOpNorm_one_le
    have h2 := norm_add_le (1 : Matrix ι ι ℂ) (t • B)
    have h3 : K * t ≤ K := mul_le_of_le_one_right hK0 ht1
    linarith
  have hdiff_eq :
      NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • A + t • B) =
        (t • A) * (t • B) + (1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B)) +
        (NormedSpace.exp (t • A) - (1 + t • A)) * (1 + t • B) +
        (NormedSpace.exp (t • A) - (1 + t • A)) * (NormedSpace.exp (t • B) - (1 + t • B)) -
        (NormedSpace.exp (t • A + t • B) - (1 + (t • A + t • B))) := by
    set U := t • A
    set V := t • B
    set R₁ := NormedSpace.exp U - (1 + U)
    set R₂ := NormedSpace.exp V - (1 + V)
    set R₃ := NormedSpace.exp (U + V) - (1 + (U + V))
    have h1 : NormedSpace.exp U = 1 + U + R₁ := by simp [R₁]
    have h2 : NormedSpace.exp V = 1 + V + R₂ := by simp [R₂]
    have h3 : NormedSpace.exp (U + V) = 1 + (U + V) + R₃ := by simp [R₃]
    rw [h1, h2, h3]
    simp only [add_mul, mul_add, one_mul, mul_one]
    abel
  rw [hdiff_eq]
  have t1 : ‖(t • A) * (t • B)‖ ≤ K ^ 2 * t ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖t • A‖ * ‖t • B‖ ≤ (K * t) * (K * t) :=
          mul_le_mul hU hV (norm_nonneg _) (by positivity)
      _ = K ^ 2 * t ^ 2 := by ring
  have t2 : ‖(1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B))‖ ≤
      (1 + K) * (C * K ^ 2) * t ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ (1 + K) * (C * K ^ 2 * t ^ 2) :=
          mul_le_mul h1U hR₂ (norm_nonneg _) (by positivity)
      _ = (1 + K) * (C * K ^ 2) * t ^ 2 := by ring
  have t3 : ‖(NormedSpace.exp (t • A) - (1 + t • A)) * (1 + t • B)‖ ≤
      (1 + K) * (C * K ^ 2) * t ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ (C * K ^ 2 * t ^ 2) * (1 + K) :=
          mul_le_mul hR₁ h1V (norm_nonneg _) (by positivity)
      _ = (1 + K) * (C * K ^ 2) * t ^ 2 := by ring
  have t4 : ‖(NormedSpace.exp (t • A) - (1 + t • A)) *
        (NormedSpace.exp (t • B) - (1 + t • B))‖ ≤ (C * K ^ 2) ^ 2 * t ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    have ht2_1 : t ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ ht1 ht0 ht1
    have ht4 : t ^ 2 * t ^ 2 ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) ht2_1
    calc _ ≤ (C * K ^ 2 * t ^ 2) * (C * K ^ 2 * t ^ 2) :=
          mul_le_mul hR₁ hR₂ (norm_nonneg _) (by positivity)
      _ = (C * K ^ 2) ^ 2 * (t ^ 2 * t ^ 2) := by ring
      _ ≤ (C * K ^ 2) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left ht4 (sq_nonneg _)
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ : Matrix ι ι ℂ,
      ‖x₁ + x₂ + x₃ + x₄ - x₅‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := fun x₁ x₂ x₃ x₄ x₅ ↦ by
    have h1 := norm_sub_le (x₁ + x₂ + x₃ + x₄) x₅
    have h2 := norm_add_le (x₁ + x₂ + x₃) x₄
    have h3 := norm_add_le (x₁ + x₂) x₃
    have h4 := norm_add_le x₁ x₂
    linarith
  calc _ ≤ ‖(t • A) * (t • B)‖ +
            ‖(1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B))‖ +
            ‖(NormedSpace.exp (t • A) - (1 + t • A)) * (1 + t • B)‖ +
            ‖(NormedSpace.exp (t • A) - (1 + t • A)) *
              (NormedSpace.exp (t • B) - (1 + t • B))‖ +
            ‖NormedSpace.exp (t • A + t • B) - (1 + (t • A + t • B))‖ := htri _ _ _ _ _
    _ ≤ K ^ 2 * t ^ 2 + (1 + K) * (C * K ^ 2) * t ^ 2 + (1 + K) * (C * K ^ 2) * t ^ 2 +
          (C * K ^ 2) ^ 2 * t ^ 2 + C * K ^ 2 * t ^ 2 :=
        add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) hR₃
    _ = (K ^ 2 + 2 * (1 + K) * (C * K ^ 2) + (C * K ^ 2) ^ 2 + C * K ^ 2) * t ^ 2 := by ring

/-- Matrix Lie–Trotter product formula for real parts of traces along powers of `2`. -/
lemma tendsto_re_trace_exp_div_mul_exp_div_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Tendsto (fun k : ℕ ↦
      (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re)
      atTop (𝓝 ((NormedSpace.exp (A + B)).trace).re) := by
  set K := max (‖A‖ + ‖B‖) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := by linarith
  have hKA : ‖A‖ ≤ K := (le_add_of_nonneg_right (norm_nonneg B)).trans (le_max_left _ _)
  have hKB : ‖B‖ ≤ K := (le_add_of_nonneg_left (norm_nonneg A)).trans (le_max_left _ _)
  have hKAB : ‖A + B‖ ≤ K := (norm_add_le A B).trans (le_max_left _ _)
  set Cstep : ℝ := K ^ 2 + 2 * (1 + K) * (2 * K ^ 2) + (2 * K ^ 2) ^ 2 + 2 * K ^ 2
  set Ctot : ℝ := Cstep * Real.exp (2 * K)
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖(NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k) -
        NormedSpace.exp (A + B)‖ ≤ Ctot * ((2 : ℝ) ^ k)⁻¹ := by
    have hlarge : ∀ᶠ k : ℕ in atTop, K * ((2 : ℝ) ^ k)⁻¹ ≤ (1 / 2 : ℝ) := by
      have htend : Tendsto (fun k : ℕ ↦ K * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (K * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
      rw [mul_zero] at htend
      exact htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hlarge] with k hk
    set t : ℝ := ((2 : ℝ) ^ k)⁻¹
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have hKt_r : K * t ≤ 1 / 2 := hk
    have hKt_1 : K * t ≤ 1 := by linarith
    have hU : ‖t • A‖ ≤ K * t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_right hKA ht0
    have hV : ‖t • B‖ ≤ K * t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_right hKB ht0
    have hUV : ‖t • A + t • B‖ ≤ K * t := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_right hKAB ht0
    have hstep_diff :
        ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
          NormedSpace.exp (t • A + t • B)‖ ≤ Cstep * t ^ 2 :=
      norm_exp_mul_exp_sub_exp_add_le (by norm_num : (0 : ℝ) ≤ 2) hK1 ht0 hKt_r hKt_1
        (fun _ h ↦ norm_exp_sub_one_sub_le_two h) hKA hKB hKAB
    have hY_pow : (NormedSpace.exp (t • A + t • B)) ^ (2 ^ k) = NormedSpace.exp (A + B) := by
      rw [← smul_add, ← Matrix.exp_nsmul (2 ^ k), ← Nat.cast_smul_eq_nsmul ℝ (2 ^ k), smul_smul]
      have hmul1 : ((2 ^ k : ℕ) : ℝ) * t = 1 := by
        dsimp only [t]; push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hmul1, one_smul]
    have hX_le : ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B)‖ ≤ Real.exp (2 * K * t) := by
      calc ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B)‖
          ≤ ‖NormedSpace.exp (t • A)‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
        _ ≤ Real.exp (2 * ‖t • A‖) * Real.exp (2 * ‖t • B‖) :=
            mul_le_mul (norm_exp_le_exp_two_mul_norm (hU.trans hKt_r))
              (norm_exp_le_exp_two_mul_norm (hV.trans hKt_r))
              (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * ‖t • A‖ + 2 * ‖t • B‖) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (2 * K * t) := Real.exp_le_exp.mpr (by
            have hsumAB : ‖t • A‖ + ‖t • B‖ ≤ K * t := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, ← mul_add, mul_comm]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
            linarith)
    have hY_le : ‖NormedSpace.exp (t • A + t • B)‖ ≤ Real.exp (2 * K * t) := by
      refine (norm_exp_le_exp_two_mul_norm (hUV.trans hKt_r)).trans (Real.exp_le_exp.mpr ?_)
      linarith
    have hM1 : 1 ≤ Real.exp (2 * K * t) := Real.one_le_exp (by positivity)
    have hM_pow : (Real.exp (2 * K * t)) ^ (2 ^ k) = Real.exp (2 * K) := by
      dsimp only [t]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc (2 : ℝ) ^ k * (2 * K * ((2 : ℝ) ^ k)⁻¹)
          = 2 * K * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) := by ring
        _ = 2 * K := by rw [mul_inv_cancel₀ hpos, mul_one]
    rw [← hY_pow]
    refine (norm_pow_sub_pow_le matrix_linftyOpNorm_one_le hM1 hX_le hY_le (2 ^ k)).trans ?_
    rw [hM_pow]
    calc ((2 ^ k : ℕ) : ℝ) * Real.exp (2 * K) *
            ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
              NormedSpace.exp (t • A + t • B)‖
        ≤ ((2 ^ k : ℕ) : ℝ) * Real.exp (2 * K) * (Cstep * t ^ 2) :=
          mul_le_mul_of_nonneg_left hstep_diff (by positivity)
      _ = Ctot * t := by
          dsimp only [Ctot, t]
          push_cast
          have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
          calc (2 : ℝ) ^ k * Real.exp (2 * K) * (Cstep * (((2 : ℝ) ^ k)⁻¹) ^ 2)
              = Cstep * Real.exp (2 * K) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) := by
                ring
            _ = Cstep * Real.exp (2 * K) * ((2 : ℝ) ^ k)⁻¹ := by
                rw [mul_inv_cancel₀ hpos, mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htr_bound : ∀ᶠ k : ℕ in atTop,
      ‖((((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re -
        ((NormedSpace.exp (A + B)).trace).re)‖ ≤
        (Fintype.card ι : ℝ) * Ctot * ((2 : ℝ) ^ k)⁻¹ := by
    filter_upwards [hbound] with k hk
    set D := (NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
        NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k) - NormedSpace.exp (A + B)
    have hsub : (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re -
        ((NormedSpace.exp (A + B)).trace).re = (D.trace).re := by
      rw [← Complex.sub_re, ← Matrix.trace_sub]
    rw [hsub, Real.norm_eq_abs]
    calc |(D.trace).re| ≤ ‖D.trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : ι, ‖D i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, ‖D‖ := Finset.sum_le_sum fun i _ ↦ norm_entry_le_linftyOpNorm D i i
      _ = (Fintype.card ι : ℝ) * ‖D‖ := by simp
      _ ≤ (Fintype.card ι : ℝ) * (Ctot * ((2 : ℝ) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) * Ctot * ((2 : ℝ) ^ k)⁻¹ := by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) htr_bound ?_
  have htend : Tendsto (fun k : ℕ ↦ ((Fintype.card ι : ℝ) * Ctot) * ((2 : ℝ) ^ k)⁻¹)
      atTop (𝓝 (((Fintype.card ι : ℝ) * Ctot) * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using htend

private lemma isHermitian_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (NormedSpace.exp A).IsHermitian := by
  rw [Matrix.IsHermitian]
  have h := Matrix.exp_conjTranspose A
  rw [hA.eq] at h
  first | exact h | exact h.symm

private lemma weyl_exp_trace_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {m : ℕ} (hm : 0 < m) :
    (((NormedSpace.exp A * NormedSpace.exp B) ^ (2 * m)).trace).re ≤
      (((NormedSpace.exp A ^ 2 * NormedSpace.exp B ^ 2) ^ m).trace).re := by
  set X := NormedSpace.exp A
  set Y := NormedSpace.exp B
  have hX : Xᴴ = X := (isHermitian_exp hA).eq
  have hY : Yᴴ = Y := (isHermitian_exp hB).eq
  have h1 : (((X * Y) ^ (2 * m)).trace).re ≤ ‖((X * Y) ^ (2 * m)).trace‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h2 : ‖((X * Y) ^ (2 * m)).trace‖ ≤ (((X * Y)ᴴ * (X * Y)) ^ m).trace.re :=
    norm_trace_pow_two_mul_le (X * Y) hm
  have h3 : (((X * Y)ᴴ * (X * Y)) ^ m).trace = ((X ^ 2 * Y ^ 2) ^ m).trace := by
    have hmul : (X * Y)ᴴ * (X * Y) = Y * (X ^ 2 * Y) := by
      simp only [Matrix.conjTranspose_mul, hX, hY, sq, Matrix.mul_assoc]
    have hmul2 : X ^ 2 * Y * Y = X ^ 2 * Y ^ 2 := by
      simp only [sq, Matrix.mul_assoc]
    rw [hmul, trace_mul_pow_comm Y (X ^ 2 * Y) m, hmul2]
  rw [← h3]
  exact h1.trans h2

private lemma golden_thompson_dyadic {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∀ {A B : Matrix ι ι ℂ}, A.IsHermitian → B.IsHermitian →
      (((NormedSpace.exp A * NormedSpace.exp B) ^ (2 ^ k)).trace).re ≤
        ((NormedSpace.exp ((2 ^ k : ℝ) • A) * NormedSpace.exp ((2 ^ k : ℝ) • B)).trace).re := by
  induction k with
  | zero => intro A B _ _; simp
  | succ k ih =>
      intro A B hA hB
      have hpow_eq : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [hpow_eq]
      refine (weyl_exp_trace_pow_le hA hB (by positivity : 0 < 2 ^ k)).trans ?_
      have hsqA : (NormedSpace.exp A) ^ 2 = NormedSpace.exp ((2 : ℝ) • A) := by
        rw [← Matrix.exp_nsmul 2 A, ← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
      have hsqB : (NormedSpace.exp B) ^ 2 = NormedSpace.exp ((2 : ℝ) • B) := by
        rw [← Matrix.exp_nsmul 2 B, ← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
      rw [hsqA, hsqB]
      have h2A : ((2 : ℝ) • A).IsHermitian := hA.smul (IsSelfAdjoint.all (2 : ℝ))
      have h2B : ((2 : ℝ) • B).IsHermitian := hB.smul (IsSelfAdjoint.all (2 : ℝ))
      refine (ih h2A h2B).trans_eq ?_
      rw [smul_smul, smul_smul, pow_succ]

end LieTrotter

/-- **The inequality of Golden and Thompson** for Hermitian matrices. -/
theorem golden_thompson {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (NormedSpace.exp (A + B)).trace.re ≤
      (NormedSpace.exp A * NormedSpace.exp B).trace.re := by
  have hle : ∀ k : ℕ,
      (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re ≤
        ((NormedSpace.exp A * NormedSpace.exp B).trace).re := by
    intro k
    have hAk : (((2 : ℝ) ^ k)⁻¹ • A).IsHermitian := hA.smul (IsSelfAdjoint.all _)
    have hBk : (((2 : ℝ) ^ k)⁻¹ • B).IsHermitian := hB.smul (IsSelfAdjoint.all _)
    have h := golden_thompson_dyadic k hAk hBk
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, one_smul] at h
    exact h
  exact le_of_tendsto (tendsto_re_trace_exp_div_mul_exp_div_pow_two A B)
    (Filter.Eventually.of_forall hle)

end HeisenbergDyson
