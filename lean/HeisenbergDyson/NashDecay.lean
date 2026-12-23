-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# The Nash inequality from the charge bound, and the decay it gives

The charge bound, applied to a subprobability `v` against itself, gives
`c * ‖v‖₂ ^ (2 + 4 / d) ≤ form v`. A sequence that drops by `κ * x ^ (1 + 2 / d)` at `m` places is at
most of the order `(κ * m) ^ (- d / 2)`.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson

variable {d : ℕ}

private lemma nash_fiber_sum_le {V W : Type} [Fintype V] [DecidableEq W]
    (site : V → W) (ℓ : ℕ)
    (hmult : ∀ w, (Finset.univ.filter fun i => site i = w).card ≤ ℓ)
    (f : W → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ i, f (site i)) ≤ (ℓ : ℝ) * ∑ w ∈ Finset.univ.image site, f w := by
  classical
  let t : Finset W := Finset.univ.image site
  have hmem : ∀ i : V, site i ∈ t := by
    intro i
    exact Finset.mem_image_of_mem site (Finset.mem_univ i)
  have hgroup :
      (∑ i, f (site i)) =
        ∑ w ∈ t, ((Finset.univ.filter fun i => site i = w).card : ℝ) * f w := by
    have h := Finset.sum_fiberwise_eq_sum_filter'
      (Finset.univ : Finset V) t site f
    simpa only [hmem, Finset.filter_true, Finset.sum_const, nsmul_eq_mul] using h.symm
  calc
    (∑ i, f (site i)) =
        ∑ w ∈ t, ((Finset.univ.filter fun i => site i = w).card : ℝ) * f w :=
      hgroup
    _ ≤ ∑ w ∈ t, (ℓ : ℝ) * f w := by
      apply Finset.sum_le_sum
      intro w _
      have hw : ((Finset.univ.filter fun i => site i = w).card : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast hmult w
      exact mul_le_mul_of_nonneg_right hw (hf w)
    _ = (ℓ : ℝ) * ∑ w ∈ Finset.univ.image site, f w := by
      change (∑ w ∈ t, (ℓ : ℝ) * f w) = (ℓ : ℝ) * ∑ w ∈ t, f w
      rw [Finset.mul_sum]

private lemma decay_rpow_antitone {a b p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hp : p ≤ 0) :
    b ^ p ≤ a ^ p := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right (Real.log_le_log ha hab) hp)

private def nash_box (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

private lemma nash_mem_box_iff (w : Fin d → ℤ) (n : ℕ) :
    w ∈ nash_box n ↔ ‖w‖ ≤ (n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [nash_box, Fintype.mem_piFinset, Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  constructor
  · intro h i
    constructor
    · exact_mod_cast (h i).1
    · exact_mod_cast (h i).2
  · intro h i
    constructor
    · exact_mod_cast (h i).1
    · exact_mod_cast (h i).2

private lemma nash_box_mono {n m : ℕ} (h : n ≤ m) :
    nash_box (d := d) n ⊆ nash_box m := by
  intro w hw
  apply (nash_mem_box_iff w m).mpr
  exact ((nash_mem_box_iff w n).mp hw).trans (by exact_mod_cast h)

private lemma nash_box_shell_card (k : ℕ) :
    (nash_box (d := d) (k + 1) \ nash_box k).card ≤
      2 * d * 3 ^ (d - 1) * (k + 1) ^ (d - 1) := by
  have hmono : nash_box (d := d) k ⊆ nash_box (k + 1) :=
    nash_box_mono (Nat.le_succ k)
  have hcard :
      (nash_box (d := d) (k + 1) \ nash_box k).card ≤
        2 * d * (2 * k + 3) ^ (d - 1) := by
    rw [Finset.card_sdiff_of_subset hmono]
    simp only [nash_box, Fintype.card_piFinset, Int.card_Icc,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    grind [abs_pow_sub_pow_le (α := ℤ) (2 * k + 3) (2 * k + 1) d]
  calc
    _ ≤ 2 * d * (2 * k + 3) ^ (d - 1) := hcard
    _ ≤ 2 * d * (3 * (k + 1)) ^ (d - 1) := by
      gcongr <;> omega
    _ = 2 * d * 3 ^ (d - 1) * (k + 1) ^ (d - 1) := by
      rw [mul_pow]
      ring

private lemma nash_shell_power (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    a ^ (d - 1) * a ^ (2 - (d : ℝ)) = a := by
  have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_add ha]
  have he : ((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ)) = 1 := by
    rw [hdcast]
    ring
  rw [he, Real.rpow_one]

private lemma nash_box_shell_sum (hd : 3 ≤ d) (k : ℕ) :
    (∑ w ∈ nash_box (d := d) (k + 1) \ nash_box k,
      (1 + ‖w‖) ^ (2 - (d : ℝ))) ≤
        ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) * ((k : ℝ) + 1) := by
  have hexp : 2 - (d : ℝ) ≤ 0 := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpoint : ∀ w ∈ nash_box (d := d) (k + 1) \ nash_box k,
      (1 + ‖w‖) ^ (2 - (d : ℝ)) ≤
        ((k : ℝ) + 1) ^ (2 - (d : ℝ)) := by
    intro w hw
    have hnot : ¬ ‖w‖ ≤ (k : ℝ) := by
      intro hh
      exact (Finset.mem_sdiff.mp hw).2 ((nash_mem_box_iff w k).mpr hh)
    have hk : (k : ℝ) < ‖w‖ := lt_of_not_ge hnot
    exact decay_rpow_antitone (by positivity) (by linarith) hexp
  have hcard :
      ((nash_box (d := d) (k + 1) \ nash_box k).card : ℝ) ≤
        ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (d - 1) := by
    exact_mod_cast (nash_box_shell_card (d := d) k)
  calc
    _ ≤ ∑ _w ∈ nash_box (d := d) (k + 1) \ nash_box k,
        ((k : ℝ) + 1) ^ (2 - (d : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = ((nash_box (d := d) (k + 1) \ nash_box k).card : ℝ) *
        ((k : ℝ) + 1) ^ (2 - (d : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) *
        ((k : ℝ) + 1) ^ (d - 1)) * ((k : ℝ) + 1) ^ (2 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
    _ = ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) * ((k : ℝ) + 1) := by
      rw [mul_assoc, nash_shell_power (show 1 ≤ d by omega) (by positivity)]

private lemma nash_box_sum (hd : 3 ≤ d) (n : ℕ) :
    (∑ w ∈ nash_box (d := d) n, (1 + ‖w‖) ^ (2 - (d : ℝ))) ≤
      (((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by
  let A : ℝ := ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  change (∑ w ∈ nash_box (d := d) n, (1 + ‖w‖) ^ (2 - (d : ℝ))) ≤
    (A + 1) * ((n : ℝ) + 1) ^ 2
  induction n with
  | zero =>
      have hz : nash_box (d := d) 0 = {0} := by
        ext w
        simp [nash_box, funext_iff]
      simpa only [hz, Finset.sum_singleton, norm_zero, add_zero, Real.one_rpow,
        Nat.cast_zero, zero_add, one_pow, mul_one] using
        (show (1 : ℝ) ≤ A + 1 by linarith)
  | succ n ih =>
      have hmono : nash_box (d := d) n ⊆ nash_box (n + 1) :=
        nash_box_mono (Nat.le_succ n)
      have hdisj : Disjoint (nash_box (d := d) n)
          (nash_box (n + 1) \ nash_box n) := by
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        exact (Finset.mem_sdiff.mp hw').2 hw
      have hunion : nash_box (d := d) (n + 1) =
          nash_box n ∪ (nash_box (n + 1) \ nash_box n) := by
        ext w
        have hw := @hmono w
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      calc
        _ = (∑ w ∈ nash_box (d := d) n, (1 + ‖w‖) ^ (2 - (d : ℝ))) +
            (∑ w ∈ nash_box (d := d) (n + 1) \ nash_box n,
              (1 + ‖w‖) ^ (2 - (d : ℝ))) := by
          conv_lhs => rw [hunion, Finset.sum_union hdisj]
        _ ≤ (A + 1) * ((n : ℝ) + 1) ^ 2 + A * ((n : ℝ) + 1) :=
          add_le_add ih (nash_box_shell_sum hd n)
        _ ≤ (A + 1) * ((n : ℝ) + 1) ^ 2 + (A + 1) * ((n : ℝ) + 1) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (A + 1) * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) := by ring
        _ ≤ (A + 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The remaining lattice estimate, with translation and slot multiplicities removed. -/
private lemma nash_lattice_near (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Finset (Fin d → ℤ)) (s : ℝ), 1 ≤ s →
      (∑ w ∈ t, if ‖w‖ ≤ s then (1 + ‖w‖) ^ (2 - (d : ℝ)) else 0) ≤
        C * s ^ 2 := by
  classical
  let C : ℝ := ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨9 * C, by positivity, ?_⟩
  intro t s hs
  have hs0 : 0 ≤ s := by linarith
  let n : ℕ := ⌈s⌉₊
  have hsn : s ≤ (n : ℝ) := Nat.le_ceil s
  have hn : (n : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0
  have hthree : (n : ℝ) + 1 ≤ 3 * s := by linarith
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ (3 * s) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hthree)
      (show 0 ≤ 3 * s + ((n : ℝ) + 1) by positivity)
    nlinarith only [hh]
  let q : Finset (Fin d → ℤ) := t.filter fun w => ‖w‖ ≤ s
  have hsub : q ⊆ nash_box n := by
    intro w hw
    apply (nash_mem_box_iff w n).mpr
    exact (Finset.mem_filter.mp hw).2.trans hsn
  calc
    _ = ∑ w ∈ q, (1 + ‖w‖) ^ (2 - (d : ℝ)) := by
      simp only [q, Finset.sum_filter]
    _ ≤ ∑ w ∈ nash_box n, (1 + ‖w‖) ^ (2 - (d : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro w _ _
      exact Real.rpow_nonneg (by positivity) _
    _ ≤ C * ((n : ℝ) + 1) ^ 2 := nash_box_sum hd n
    _ ≤ C * (3 * s) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
    _ = (9 * C) * s ^ 2 := by ring

/-- The sum of the kernel over the slots at distance at most `s`, with at most `ℓ` slots at a site. -/
theorem kern_sum_near (hd : 3 ≤ d) (ℓ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V]
    (site : V → Fin d → ℤ), (∀ u, (Finset.univ.filter fun i => site i = u).card ≤ ℓ) →
      ∀ (u : Fin d → ℤ) (s : ℝ), 1 ≤ s →
        (∑ i, if ‖site i - u‖ ≤ s then kern (site i) u else 0) ≤ C * s ^ 2 := by
  obtain ⟨C, hC, hnear⟩ := nash_lattice_near hd
  refine ⟨((ℓ : ℝ) + 1) * C, by positivity, ?_⟩
  intro V inst site hmult u s hs
  let z : V → Fin d → ℤ := fun i => site i - u
  let F : (Fin d → ℤ) → ℝ := fun w =>
    if ‖w‖ ≤ s then (1 + ‖w‖) ^ (2 - (d : ℝ)) else 0
  have hmultz : ∀ w, (Finset.univ.filter fun i => z i = w).card ≤ ℓ := by
    intro w
    have hfilter :
        (Finset.univ.filter fun i => z i = w) =
          Finset.univ.filter fun i => site i = w + u := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [z]
      exact sub_eq_iff_eq_add
    rw [hfilter]
    exact hmult (w + u)
  have hF : ∀ w, 0 ≤ F w := by
    intro w
    dsimp only [F]
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hlat :
      (∑ w ∈ Finset.univ.image z, F w) ≤ C * s ^ 2 :=
    hnear (Finset.univ.image z) s hs
  change (∑ i, F (z i)) ≤ (((ℓ : ℝ) + 1) * C) * s ^ 2
  calc
    (∑ i, F (z i)) ≤ (ℓ : ℝ) * ∑ w ∈ Finset.univ.image z, F w :=
      nash_fiber_sum_le z ℓ hmultz F hF
    _ ≤ (ℓ : ℝ) * (C * s ^ 2) :=
      mul_le_mul_of_nonneg_left hlat (Nat.cast_nonneg ℓ)
    _ ≤ ((ℓ : ℝ) + 1) * (C * s ^ 2) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · exact mul_nonneg hC.le (sq_nonneg s)
    _ = (((ℓ : ℝ) + 1) * C) * s ^ 2 := by ring

private lemma nash_subprob_squares {V : Type} [Fintype V]
    (v : V → ℝ) (hv : ∀ i, 0 ≤ v i) (hmass : ∑ i, v i ≤ 1) :
    (∀ i, v i ^ 2 ≤ v i) ∧ (∑ i, v i ^ 2) ≤ 1 := by
  have hsq : ∀ i, v i ^ 2 ≤ v i := by
    intro i
    have hi : v i ≤ ∑ j, v j :=
      Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
    have hi1 : v i ≤ 1 := hi.trans hmass
    nlinarith only [mul_nonneg (hv i) (sub_nonneg.mpr hi1)]
  exact ⟨hsq, (Finset.sum_le_sum (fun i _ => hsq i)).trans hmass⟩

private lemma nash_schur {V : Type} [Fintype V]
    (A : V → V → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hsym : ∀ i j, A i j = A j i)
    (B : ℝ) (hrow : ∀ i, ∑ j, A i j ≤ B) (v : V → ℝ) :
    (∑ i, ∑ j, v i * v j * A i j) ≤ B * ∑ i, v i ^ 2 := by
  have hquad :
      (∑ i, ∑ j, v i * v j * A i j) ≤
        ((∑ i, ∑ j, v i ^ 2 * A i j) +
          (∑ i, ∑ j, v j ^ 2 * A i j)) / 2 := by
    calc
      _ ≤ ∑ i, ∑ j, (v i ^ 2 * A i j + v j ^ 2 * A i j) / 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        nlinarith only [mul_nonneg (sq_nonneg (v i - v j)) (hA i j)]
      _ = _ := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have hswap :
      (∑ i, ∑ j, v j ^ 2 * A i j) =
        ∑ i, ∑ j, v i ^ 2 * A i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  have hrows :
      (∑ i, ∑ j, v i ^ 2 * A i j) ≤ B * ∑ i, v i ^ 2 := by
    calc
      _ = ∑ i, v i ^ 2 * (∑ j, A i j) := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ i, v i ^ 2 * B := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (v i))
      _ = B * ∑ i, v i ^ 2 := by
        rw [← Finset.sum_mul]
        ring
  rw [hswap] at hquad
  linarith only [hquad, hrows]

private lemma nash_kernel_energy {V : Type} [Fintype V]
    (hd : 3 ≤ d) (site : V → Fin d → ℤ) (C s : ℝ) (hs : 1 ≤ s)
    (hrow : ∀ u : Fin d → ℤ,
      (∑ i, if ‖site i - u‖ ≤ s then kern (site i) u else 0) ≤ C * s ^ 2)
    (v : V → ℝ) (hv : ∀ i, 0 ≤ v i) (hmass : ∑ i, v i ≤ 1) :
    (∑ i, ∑ j, v i * v j * kern (site i) (site j)) ≤
      C * s ^ 2 * (∑ i, v i ^ 2) + s ^ (2 - (d : ℝ)) := by
  let A : V → V → ℝ := fun i j =>
    if ‖site i - site j‖ ≤ s then kern (site i) (site j) else 0
  let F : ℝ := s ^ (2 - (d : ℝ))
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    dsimp only [A]
    split_ifs
    · exact (kern_pos _ _).le
    · exact le_rfl
  have hsym : ∀ i j, A i j = A j i := by
    intro i j
    dsimp only [A]
    rw [norm_sub_rev (site i) (site j), kern_comm (site i) (site j)]
  have hArow : ∀ i, ∑ j, A i j ≤ C * s ^ 2 := by
    intro i
    calc
      ∑ j, A i j = ∑ j, A j i :=
        Finset.sum_congr rfl (fun j _ => hsym i j)
      _ ≤ C * s ^ 2 := hrow (site i)
  have hnear := nash_schur A hA hsym (C * s ^ 2) hArow v
  have hF : 0 ≤ F := by
    exact Real.rpow_nonneg (by linarith) _
  have hpoint : ∀ i j, kern (site i) (site j) ≤ A i j + F := by
    intro i j
    by_cases hij : ‖site i - site j‖ ≤ s
    · dsimp only [A]
      rw [if_pos hij]
      exact le_add_of_nonneg_right hF
    · have hdist : s ≤ 1 + ‖site i - site j‖ := by
        have hh : s < ‖site i - site j‖ := lt_of_not_ge hij
        linarith
      have hexp : 2 - (d : ℝ) ≤ 0 := by
        have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hb := decay_rpow_antitone (show 0 < s by linarith) hdist hexp
      dsimp only [A]
      rw [if_neg hij, zero_add]
      exact hb
  have hprod :
      (∑ i, ∑ j, v i * v j * F) = F * (∑ i, v i) ^ 2 := by
    simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsplit :
      (∑ i, ∑ j, v i * v j * kern (site i) (site j)) ≤
        (∑ i, ∑ j, v i * v j * A i j) + F * (∑ i, v i) ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ j, (v i * v j * A i j + v i * v j * F) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa only [mul_add] using
          mul_le_mul_of_nonneg_left (hpoint i j) (mul_nonneg (hv i) (hv j))
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [hprod]
  have hmass0 : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
  have hmass2 : (∑ i, v i) ^ 2 ≤ 1 := by
    nlinarith only [hmass, mul_nonneg hmass0 (sub_nonneg.mpr hmass)]
  have htail : F * (∑ i, v i) ^ 2 ≤ F := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass2 hF
  exact hsplit.trans (add_le_add hnear htail)

private lemma nash_scale (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ s : ℝ, 1 ≤ s ∧
      s ^ 2 * x = x ^ (1 - 2 / (d : ℝ)) ∧
      s ^ (2 - (d : ℝ)) = x ^ (1 - 2 / (d : ℝ)) := by
  have hdpos : 0 < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  let s : ℝ := Real.exp (-Real.log x / (d : ℝ))
  have hlog : Real.log x ≤ 0 := by
    have hh := Real.log_le_sub_one_of_pos hx
    linarith only [hh, hx1]
  have hs : 1 ≤ s := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (-Real.log x / (d : ℝ)) :=
        Real.exp_le_exp.mpr (div_nonneg (neg_nonneg.mpr hlog) hdpos.le)
  refine ⟨s, hs, ?_, ?_⟩
  · calc
      s ^ 2 * x =
          Real.exp (-Real.log x / (d : ℝ) + -Real.log x / (d : ℝ)) *
            Real.exp (Real.log x) := by
              simp only [s, pow_two, Real.exp_add, Real.exp_log hx]
      _ = Real.exp (Real.log x * (1 - 2 / (d : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = x ^ (1 - 2 / (d : ℝ)) := by
        rw [Real.rpow_def_of_pos hx]
  · dsimp only [s]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      Real.rpow_def_of_pos hx]
    congr 1
    field_simp [ne_of_gt hdpos] <;> ring

private lemma nash_charge_test {V : Type} [Fintype V]
    (site : V → Fin d → ℤ) (I free : Set V) (form : (V → ℝ) → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hform : ∀ Y, 0 ≤ form Y)
    (hcharge : ChargeBound site I free form K)
    (v : V → ℝ) (τ : ℝ) (hv : ∀ i, 0 ≤ v i) (hmass : ∑ i, v i ≤ 1)
    (hvI : ∀ i, i ∉ I → v i = 0)
    (hoff : (∑ i, if i ∈ free then 0 else v i) ≤ τ)
    (hτ : 2 * τ ≤ ∑ i, v i ^ 2) :
    ((∑ i, v i ^ 2) / 2) ^ 2 ≤
      K * form v * (∑ i, ∑ j, v i * v j * kern (site i) (site j)) := by
  let q : V → ℝ := fun i => if i ∈ free then v i else 0
  let x : ℝ := ∑ i, v i ^ 2
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    dsimp only [q]
    split_ifs
    · exact hv i
    · exact le_rfl
  have hqv : ∀ i, q i ≤ v i := by
    intro i
    dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact hv i
  have hsupport : ∀ i, q i ≠ 0 → i ∈ free := by
    intro i hi
    by_contra h
    apply hi
    simp [q, h]
  have hsq := (nash_subprob_squares v hv hmass).1
  have hsplit :
      x ≤ (∑ i, q i * v i) + (∑ i, if i ∈ free then 0 else v i) := by
    dsimp only [x]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ free
    · simp [q, hi, pow_two]
    · simpa [q, hi] using hsq i
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hpair0 : 0 ≤ ∑ i, q i * v i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hv i))
  have hhalf : x / 2 ≤ ∑ i, q i * v i := by
    change 2 * τ ≤ x at hτ
    linarith only [hsplit, hoff, hτ]
  have hpair : (x / 2) ^ 2 ≤ (∑ i, q i * v i) ^ 2 := by
    have hplus : 0 ≤ (∑ i, q i * v i) + x / 2 :=
      add_nonneg hpair0 (div_nonneg hx0 (by norm_num))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) hplus]
  have henergy :
      (∑ i, ∑ j, |q i| * |q j| * kern (site i) (site j)) ≤
        ∑ i, ∑ j, v i * v j * kern (site i) (site j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [abs_of_nonneg (hq i), abs_of_nonneg (hq j)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hqv i) (hqv j) (hq j) (hv i)) (kern_pos _ _).le
  have hcb := hcharge q v hsupport hvI
  exact (hpair.trans hcb).trans
    (mul_le_mul_of_nonneg_left henergy (mul_nonneg hK (hform v)))

private lemma nash_cancel {x K C F : ℝ} (hx : 0 < x) (hK : 0 < K) (hC : 0 < C)
    (hbound : (x / 2) ^ 2 ≤ K * F * ((C + 1) * x ^ (1 - 2 / (d : ℝ)))) :
    (1 / (4 * K * (C + 1))) * x ^ (1 + 2 / (d : ℝ)) ≤ F := by
  have hpow :
      x ^ (1 + 2 / (d : ℝ)) * x ^ (1 - 2 / (d : ℝ)) = x ^ 2 := by
    calc
      _ = x ^ ((1 + 2 / (d : ℝ)) + (1 - 2 / (d : ℝ))) := by
        rw [← Real.rpow_add hx]
      _ = x ^ ((1 : ℝ) + 1) := by
        congr 1
        ring
      _ = x * x := by
        rw [Real.rpow_add hx]
        simp only [Real.rpow_one]
      _ = x ^ 2 := by ring
  have hxp : 0 < x ^ (1 - 2 / (d : ℝ)) := Real.rpow_pos_of_pos hx _
  have hmain : x ^ (1 + 2 / (d : ℝ)) ≤ F * (4 * K * (C + 1)) := by
    have hscaled :
        x ^ (1 + 2 / (d : ℝ)) * x ^ (1 - 2 / (d : ℝ)) ≤
          (F * (4 * K * (C + 1))) * x ^ (1 - 2 / (d : ℝ)) := by
      rw [hpow]
      nlinarith only [hbound]
    exact le_of_mul_le_mul_right hscaled hxp
  have hden : 0 < 4 * K * (C + 1) := by positivity
  calc
    (1 / (4 * K * (C + 1))) * x ^ (1 + 2 / (d : ℝ)) =
        x ^ (1 + 2 / (d : ℝ)) / (4 * K * (C + 1)) := by ring
    _ ≤ F := (div_le_iff₀ hden).mpr hmain

/-- **Nash inequality** for a subprobability that is concentrated on the free slots up to `τ`. -/
theorem nash_of_charges (hd : 3 ≤ d) (ℓ : ℕ) {K : ℝ} (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (site : V → Fin d → ℤ) (I free : Set V) (form : (V → ℝ) → ℝ),
      (∀ Y, 0 ≤ form Y) → (∀ u, (Finset.univ.filter fun i => site i = u).card ≤ ℓ) →
      ChargeBound site I free form K → ∀ (v : V → ℝ) (τ : ℝ), (∀ i, 0 ≤ v i) → ∑ i, v i ≤ 1 →
        (∀ i, i ∉ I → v i = 0) → (∑ i, if i ∈ free then 0 else v i) ≤ τ → 2 * τ ≤ ∑ i, v i ^ 2 →
          c * (∑ i, v i ^ 2) ^ (1 + 2 / (d : ℝ)) ≤ form v := by
  obtain ⟨C, hC, hnear⟩ := kern_sum_near hd ℓ
  refine ⟨1 / (4 * K * (C + 1)), by positivity, ?_⟩
  intro V inst site I free form hform hmult hcharge v τ hv hmass hvI hoff hτ
  let x : ℝ := ∑ i, v i ^ 2
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  by_cases hx : x = 0
  · have hp : (0 : ℝ) < 1 + 2 / (d : ℝ) := by positivity
    change (1 / (4 * K * (C + 1))) * x ^ (1 + 2 / (d : ℝ)) ≤ form v
    rw [hx, Real.zero_rpow (ne_of_gt hp), mul_zero]
    exact hform v
  · have hxpos : 0 < x :=
      (lt_or_eq_of_le hx0).resolve_right (Ne.symm hx)
    have hx1 : x ≤ 1 := (nash_subprob_squares v hv hmass).2
    obtain ⟨s, hs, hscale1, hscale2⟩ :=
      nash_scale (show 1 ≤ d by omega) hxpos hx1
    have hrow : ∀ u : Fin d → ℤ,
        (∑ i, if ‖site i - u‖ ≤ s then kern (site i) u else 0) ≤ C * s ^ 2 := by
      intro u
      exact hnear V site hmult u s hs
    have he :
        (∑ i, ∑ j, v i * v j * kern (site i) (site j)) ≤
          (C + 1) * x ^ (1 - 2 / (d : ℝ)) := by
      calc
        _ ≤ C * s ^ 2 * x + s ^ (2 - (d : ℝ)) :=
          nash_kernel_energy hd site C s hs hrow v hv hmass
        _ = C * (s ^ 2 * x) + s ^ (2 - (d : ℝ)) := by ring
        _ = (C + 1) * x ^ (1 - 2 / (d : ℝ)) := by
          rw [hscale1, hscale2]
          ring
    have hb :
        (x / 2) ^ 2 ≤ K * form v * ((C + 1) * x ^ (1 - 2 / (d : ℝ))) := by
      exact
        (nash_charge_test site I free form hK.le hform hcharge
          v τ hv hmass hvI hoff hτ).trans
          (mul_le_mul_of_nonneg_left he (mul_nonneg hK.le (hform v)))
    exact nash_cancel hxpos hK hC hb

private lemma decay_power_step {a b κ p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p)
    (hdrop : b ≤ a - κ * a ^ (1 + p)) :
    a ^ (-p) + p * κ ≤ b ^ (-p) := by
  have hfactor : b ≤ a * (1 - κ * a ^ p) := by
    calc
      b ≤ a - κ * a ^ (1 + p) := hdrop
      _ = a * (1 - κ * a ^ p) := by
        rw [Real.rpow_add ha, Real.rpow_one]
        ring
  have hfacpos : 0 < 1 - κ * a ^ p := by
    exact (mul_pos_iff_of_pos_left ha).mp (lt_of_lt_of_le hb hfactor)
  have hlog :
      p * (κ * a ^ p) ≤ Real.log (1 - κ * a ^ p) * (-p) := by
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hfacpos) hp
    nlinarith only [hh]
  have hbern :
      1 + p * (κ * a ^ p) ≤ (1 - κ * a ^ p) ^ (-p) := by
    rw [Real.rpow_def_of_pos hfacpos]
    calc
      1 + p * (κ * a ^ p) ≤ Real.exp (p * (κ * a ^ p)) := by
        simpa [add_comm] using Real.add_one_le_exp (p * (κ * a ^ p))
      _ ≤ Real.exp (Real.log (1 - κ * a ^ p) * (-p)) :=
        Real.exp_le_exp.mpr hlog
  have hcancel : a ^ (-p) * a ^ p = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  calc
    a ^ (-p) + p * κ
        = a ^ (-p) + p * κ * (a ^ (-p) * a ^ p) := by
          rw [hcancel, mul_one]
    _ = a ^ (-p) * (1 + p * (κ * a ^ p)) := by ring
    _ ≤ a ^ (-p) * (1 - κ * a ^ p) ^ (-p) :=
      mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg ha.le _)
    _ = (a * (1 - κ * a ^ p)) ^ (-p) := by
      rw [Real.mul_rpow ha.le hfacpos.le]
    _ ≤ b ^ (-p) :=
      decay_rpow_antitone hb hfactor (neg_nonpos.mpr hp)

private lemma decay_count_bound {p κ θ : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (hanti : ∀ n, x (n + 1) ≤ x n)
    (G : Set ℕ)
    (hG : ∀ n ∈ G, θ ≤ x n → x (n + 1) ≤ x n - κ * x n ^ (1 + p)) :
    ∀ n, θ < x n →
      p * κ * (((Finset.range n).filter (· ∈ G)).card : ℝ) ≤ x n ^ (-p) := by
  intro n
  induction n with
  | zero =>
      intro _
      simpa using (Real.rpow_nonneg (hx 0) (-p))
  | succ n ih =>
      intro hn
      have hn' : θ < x n := lt_of_lt_of_le hn (hanti n)
      have hxn : 0 < x n := lt_of_le_of_lt hθ hn'
      have hxn1 : 0 < x (n + 1) := lt_of_le_of_lt hθ hn
      have hi := ih hn'
      by_cases hmem : n ∈ G
      · have hc :
            ((Finset.range (n + 1)).filter (· ∈ G)).card =
              ((Finset.range n).filter (· ∈ G)).card + 1 := by
          simp [Finset.range_add_one, Finset.filter_insert, hmem]
        have hs := decay_power_step hxn hxn1 hp (hG n hmem hn'.le)
        calc
          p * κ * (((Finset.range (n + 1)).filter (· ∈ G)).card : ℝ)
              = p * κ * (((Finset.range n).filter (· ∈ G)).card : ℝ) +
                  p * κ := by
                    rw [hc, Nat.cast_add, Nat.cast_one]
                    ring
          _ ≤ x n ^ (-p) + p * κ := by
            linarith only [hi]
          _ ≤ x (n + 1) ^ (-p) := hs
      · have hc :
            ((Finset.range (n + 1)).filter (· ∈ G)).card =
              ((Finset.range n).filter (· ∈ G)).card := by
          simp [Finset.range_add_one, Finset.filter_insert, hmem]
        rw [hc]
        exact hi.trans
          (decay_rpow_antitone hxn1 (hanti n) (neg_nonpos.mpr hp))

/-- **Decay of a sequence** with a drop at the places of `G`, as long as it is at least `θ`. -/
theorem decay_sequence (hd : 1 ≤ d) {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 ≤ θ) (x : ℕ → ℝ)
    (hx : ∀ n, 0 ≤ x n) (hanti : ∀ n, x (n + 1) ≤ x n) (G : Set ℕ)
    (hG : ∀ n ∈ G, θ ≤ x n → x (n + 1) ≤ x n - κ * x n ^ (1 + 2 / (d : ℝ))) (n : ℕ)
    (hpos : 0 < ((Finset.range n).filter (· ∈ G)).card) :
    x n ≤ max θ ((2 / (d : ℝ) * κ * ((Finset.range n).filter (· ∈ G)).card) ^ (-((d : ℝ) / 2))) := by
  have hdpos : 0 < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hp : 0 < 2 / (d : ℝ) := div_pos (by norm_num) hdpos
  by_cases hn : x n ≤ θ
  · exact hn.trans (le_max_left _ _)
  · have hn' : θ < x n := lt_of_not_ge hn
    have hxn : 0 < x n := lt_of_le_of_lt hθ hn'
    have hb := decay_count_bound hp.le hθ x hx hanti G hG n hn'
    have hmpos :
        0 < 2 / (d : ℝ) * κ *
          (((Finset.range n).filter (· ∈ G)).card : ℝ) := by
      exact mul_pos (mul_pos hp hκ) (by exact_mod_cast hpos)
    have hexp :
        (-(2 / (d : ℝ))) * (-((d : ℝ) / 2)) = 1 := by
      field_simp [ne_of_gt hdpos] <;> ring
    have hpow := decay_rpow_antitone hmpos hb
      (show -((d : ℝ) / 2) ≤ 0 from
        neg_nonpos.mpr (div_nonneg hdpos.le (by norm_num)))
    rw [← Real.rpow_mul hxn.le, hexp, Real.rpow_one] at hpow
    exact hpow.trans (le_max_right _ _)

end HeisenbergDyson
