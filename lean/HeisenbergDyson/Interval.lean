-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Dual
public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# The deviation over an interval and over one block

The dual estimate, tested with the deviation itself, bounds its square norm. For one block the square
norm and the pairing with a slowly varying function are bounded directly, by the total variations and
the net masses of the strands.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg OAI.Heisenberg.Exposure OAI.Heisenberg.MeshPair OAI.Heisenberg.MeshEnergy
  OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

variable {V : Type} [Fintype V]

lemma sqn_add_le (f g : V → ℝ) : sqn (f + g) ≤ 2 * sqn f + 2 * sqn g := by
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x - g x)]

lemma sqn_le_l1_sq (f : V → ℝ) : sqn f ≤ (∑ x, |f x|) ^ 2 := by
  unfold sqn
  calc ∑ x, f x ^ 2 = ∑ x, |f x| * |f x| :=
        Finset.sum_congr rfl fun x _ => by rw [← sq, sq_abs]
    _ ≤ ∑ x, |f x| * ∑ y, |f y| := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => |f y|)
          (fun y _ => abs_nonneg _) (Finset.mem_univ x)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sq]

lemma sqn_le_sup_mul_l1 {f : V → ℝ} {s : ℝ} (hs : ∀ x, |f x| ≤ s) : sqn f ≤ s * ∑ x, |f x| := by
  unfold sqn
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)

/-- **Masses with few overlaps.** Each `mass α` lies near `α` up to the mass `tail α`, and at most `D₀`
of the points `α` are near one point. -/
theorem sqn_masses {ι : Type} (O : Finset ι) (near : ι → V → Prop) (mass : ι → V → ℝ)
    (TV tail : ι → ℝ) {D₀ : ℕ} (hD : ∀ x, (O.filter fun α => near α x).card ≤ D₀)
    (hTV : ∀ α ∈ O, ∑ x, |mass α x| ≤ TV α)
    (htail : ∀ α ∈ O, (∑ x, if near α x then 0 else |mass α x|) ≤ tail α) :
    sqn (fun x => ∑ α ∈ O, mass α x) ≤
      2 * (D₀ * ∑ α ∈ O, TV α ^ 2) + 2 * (∑ α ∈ O, tail α) ^ 2 := by
  have hsplit : (fun x => ∑ α ∈ O, mass α x) =
      (fun x => ∑ α ∈ O, if near α x then mass α x else 0) +
        fun x => ∑ α ∈ O, if near α x then 0 else mass α x := by
    funext x
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
  rw [hsplit]
  refine (sqn_add_le _ _).trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc sqn (fun x => ∑ α ∈ O, if near α x then mass α x else 0)
        ≤ ∑ x, D₀ * ∑ α ∈ O, |mass α x| ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          beta_reduce
          rw [← Finset.sum_filter]
          refine (sq_sum_le_card_mul_sum_sq).trans ?_
          apply mul_le_mul (by exact_mod_cast hD x) _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
          simp only [sq_abs]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      _ = D₀ * ∑ α ∈ O, ∑ x, |mass α x| ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Finset.sum_le_sum
          intro α hα
          have h1 : ∑ x, |mass α x| ^ 2 ≤ (∑ x, |mass α x|) ^ 2 := by
            have := sqn_le_l1_sq (mass α)
            unfold sqn at this
            simpa only [sq_abs] using this
          exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hTV α hα) 2)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sqn_le_l1_sq _).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ 2)
    calc ∑ x, |∑ α ∈ O, if near α x then 0 else mass α x|
        ≤ ∑ x, ∑ α ∈ O, if near α x then 0 else |mass α x| := by
          apply Finset.sum_le_sum
          intro x _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
      _ = ∑ α ∈ O, ∑ x, if near α x then 0 else |mass α x| := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum htail

/-- **One mass against a slowly varying function.** `b` differs from `b₀` by at most `g` near the
mass. -/
theorem mass_against (near : V → Prop) (mass b : V → ℝ) {b₀ g TV net tail : ℝ}
    (hb : ∀ x, |b x| ≤ 1) (hb₀ : |b₀| ≤ 1) (hg0 : 0 ≤ g) (hg : ∀ x, near x → |b x - b₀| ≤ g)
    (hTV : ∑ x, |mass x| ≤ TV) (hnet : |∑ x, mass x| ≤ net)
    (htail : (∑ x, if near x then 0 else |mass x|) ≤ tail) :
    |∑ x, mass x * b x| ≤ net * |b₀| + g * TV + 2 * tail := by
  have h1 : ∑ x, mass x * b x = (∑ x, mass x) * b₀ + ∑ x, mass x * (b x - b₀) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : |∑ x, mass x * (b x - b₀)| ≤ g * TV + 2 * tail := by
    calc |∑ x, mass x * (b x - b₀)|
        ≤ ∑ x, (g * |mass x| + 2 * if near x then 0 else |mass x|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul]
          have h0 := abs_nonneg (mass x)
          split_ifs with h
          · nlinarith [hg x h]
          · have h3 : |b x - b₀| ≤ 2 := (abs_sub _ _).trans (by linarith [hb x])
            nlinarith
      _ = g * ∑ x, |mass x| + 2 * ∑ x, (if near x then 0 else |mass x|) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hTV hg0)
          (mul_le_mul_of_nonneg_left htail (by norm_num))
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_right hnet (abs_nonneg b₀)
  linarith

namespace Env

variable (E : Env V) (φ : ℕ → V → ℝ)

/-- The deviation of a profile with values in `[0, 1]` has values in `[-1, 1]`. -/
lemma dev_abs_le (hφ : ∀ l x, 0 ≤ φ l x ∧ φ l x ≤ 1) (j n : ℕ) (x : V) : |E.dev φ j n x| ≤ 1 := by
  have hcut (l : ℕ) (y : V) : 0 ≤ E.cut l (φ l) y ∧ E.cut l (φ l) y ≤ 1 := by
    unfold cut
    split_ifs
    exacts [hφ l y, ⟨le_rfl, zero_le_one⟩]
  have h1 : 0 ≤ (E.T j n *ᵥ E.cut j (φ j)) x := Finset.sum_nonneg fun y _ =>
    mul_nonneg ((E.T_sub j n).nonneg x y) (hcut j y).1
  have h2 : (E.T j n *ᵥ E.cut j (φ j)) x ≤ 1 := by
    have := sup_mulVec (E.T_sub j n) zero_le_one (f := E.cut j (φ j))
      (fun y => by rw [abs_of_nonneg (hcut j y).1]; exact (hcut j y).2) x
    rwa [abs_of_nonneg h1] at this
  have h3 := hcut (j + n) x
  unfold dev
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith

lemma dev_support (hφ : ∀ l x, x ∉ E.I → φ l x = 0) (j n : ℕ) {x : V}
    (hx : x ∉ E.H (j + n) ∩ E.I) : E.dev φ j n x = 0 := by
  have h1 : (E.T j n *ᵥ E.cut j (φ j)) x = 0 :=
    E.T_support j n (f := E.cut j (φ j)) (fun y hy => if_neg hy) hx
  have h2 : E.cut (j + n) (φ (j + n)) x = 0 := if_neg hx
  unfold dev
  rw [Pi.sub_apply, h1, h2, sub_self]

/-- **The square norm of the deviation over `k + 1` blocks.** The first `k` blocks are read in the
good rounds of the block that follows each of them; the last block is `last`. -/
theorem sqn_dev_le (hφI : ∀ l x, x ∉ E.I → φ l x = 0) (hφ : ∀ l x, 0 ≤ φ l x ∧ φ l x ≤ 1)
    (a₀ b₀ : ℕ → V) (w : ℕ → ℝ) (Q n k c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hεk : ε * δ * (k * n) ≤ 1) (hw : ∀ i < Q, 0 ≤ w i)
    (henergy : ∀ j, E.Quiet a₀ b₀ w Q δ j → ∀ v : V → ℝ, (∀ x, x ∉ E.H j ∩ E.I → v x = 0) →
      sqn ((E.T j Q)ᵀ *ᵥ v) ≤ sqn v - δ * form a₀ b₀ w Q (E.H j) v + ε * δ * sqn v)
    (G : ℕ → Finset ℕ) (hG : ∀ i < k, ∀ r ∈ G i, (i + 1) * n ≤ r ∧ r < (i + 2) * n ∧
      E.Quiet a₀ b₀ w Q δ (c + r * Q))
    {g : ℝ} (hg : 0 < g) (hcard : ∀ i < k, g ≤ (G i).card) (F err : ℕ → ℝ) (hF : ∀ i < k, 0 ≤ F i)
    (hpair : ∀ i < k, ∀ r ∈ G i, ∀ Y : V → ℝ, (∀ x, |Y x| ≤ 1) →
      (∀ x, x ∉ E.H (c + (r + 1) * Q) ∩ E.I → Y x = 0) → ∃ e : ℝ, 0 ≤ e ∧
        |∑ x, (E.T (c + (i + 1) * (n * Q)) ((r + 1) * Q - (i + 1) * (n * Q)) *ᵥ
          E.dev φ (c + i * (n * Q)) (n * Q)) x * Y x| ≤ e + err i ∧
        e ^ 2 ≤ F i * form a₀ b₀ w Q (E.H (c + (r + 1) * Q)) Y)
    {last : ℝ} (hlast : sqn (E.dev φ (c + k * (n * Q)) (n * Q)) ≤ last) :
    sqn (E.dev φ c ((k + 1) * (n * Q))) ≤
      4 * ((∑ i ∈ Finset.range k, F i) / (δ * g)) + 4 * ∑ i ∈ Finset.range k, err i + 2 * last := by
  set u : V → ℝ := E.T (c + k * (n * Q)) (n * Q) *ᵥ E.dev φ c (k * (n * Q)) with hu
  have hsplit : E.dev φ c ((k + 1) * (n * Q)) = u + E.dev φ (c + k * (n * Q)) (n * Q) := by
    rw [add_mul, one_mul, dev_add]
  have huabs (x : V) : |u x| ≤ 1 :=
    sup_mulVec (E.T_sub _ _) zero_le_one (E.dev_abs_le φ hφ c _) x
  have husupp : ∀ x, x ∉ E.H (c + (k + 1) * (n * Q)) ∩ E.I → u x = 0 := by
    intro x hx
    apply E.T_support _ _ (fun y hy => E.dev_support φ hφI c _ hy)
    rwa [show c + k * (n * Q) + n * Q = c + (k + 1) * (n * Q) by ring]
  obtain ⟨e, he0, he1, he2⟩ := E.dual_blocks φ a₀ b₀ w Q n k c hδ hε hw henergy u huabs husupp G hG
    hg hcard F err hF hpair
  set S := ∑ i ∈ Finset.range k, F i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi => hF i (Finset.mem_range.mp hi)
  have hsqu : ∑ x, u x * u x = sqn u := Finset.sum_congr rfl fun x _ => (sq _).symm
  rw [hsqu, abs_of_nonneg (sqn_nonneg u)] at he1
  have hB : e ^ 2 ≤ S / (δ * g) * (2 * sqn u) := by
    refine he2.trans ?_
    rw [div_div, ← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (mul_pos hδ hg).le
    apply mul_le_mul_of_nonneg_left _ hS0
    have h1 := sqn_nonneg (E.back (c + n * Q) (k * (n * Q)) u)
    have h2 := mul_le_mul_of_nonneg_right hεk (sqn_nonneg u)
    linarith
  have hmain : sqn u ≤ 2 * (S / (δ * g)) + 2 * ∑ i ∈ Finset.range k, err i := by
    have h0 := sqn_nonneg u
    have hA : 0 ≤ S / (δ * g) := div_nonneg hS0 (mul_pos hδ hg).le
    -- `e ≤ A + sqn u / 2`
    have h1 : e ≤ S / (δ * g) + sqn u / 2 := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      nlinarith [sq_nonneg (S / (δ * g) - sqn u / 2)]
    linarith
  rw [hsplit]
  refine (sqn_add_le _ _).trans ?_
  linarith

end Env

end HeisenbergDyson
