-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# A walk in a changing environment does not go far

Mass on a finite set is carried by `n` substochastic matrices. The matrix `l` can move mass only
between the two points `a l` and `b l`. A free layer moves it with a small probability, a forced
layer may move all of it. If a point meets few free layers in each round and few forced layers near
the start, then the mass that ever leaves a ball is exponentially small. Layers that join two points
at the same distance do not matter.
-/

noncomputable section
open scoped Classical BigOperators Matrix

namespace HeisenbergDyson.WalkTail

variable {V : Type} [Fintype V]

/-- The product of the matrices of the first `n` layers. -/
def prod (K : ℕ → Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | n + 1 => K n * prod K n

private lemma sum_eq_two_terms (f : V → ℝ) (y z : V) (hyz : y ≠ z)
    (hf : ∀ x, x ≠ y → x ≠ z → f x = 0) :
    (∑ x, f x) = f y + f z := by
  classical
  calc
    (∑ x, f x) = ({y, z} : Finset V).sum f := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      apply hf x
      · intro h
        apply hx
        simp [h]
      · intro h
        apply hx
        simp [h]
    _ = f y + f z := by simp [hyz]

private lemma exp_two_sub_one_le_eight :
    Real.exp 2 - 1 ≤ 8 := by
  have h₁ : Real.exp 1 < (2.72 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have h₂ : 0 < (2.72 : ℝ) - Real.exp 1 := by linarith
  have h₃ : 0 < (2.72 : ℝ) + Real.exp 1 := by positivity
  have h₄ := mul_pos h₂ h₃
  have he : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    convert Real.exp_add (1 : ℝ) 1 using 1 <;> norm_num
  nlinarith

private lemma pair_exp_bound (F S : Prop) (r s u v U c d p κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : s - r ≤ 1) (hjoin : v - u ≤ 1 / 8)
    (hdrop : u ≤ U) (hcnt : d ≤ c)
    (hstill : S → s = r ∧ v = u)
    (hforced : F → d + 1 ≤ c)
    (hfree : ¬ F → ¬ S → κ ≤ p)
    (huse : ¬ F → ¬ S → u + p ≤ U) :
    (1 - κ) * Real.exp (r + 8 * u + 2 * d) +
        κ * Real.exp (s + 8 * v + 2 * d) ≤
      Real.exp (r + 8 * U + 2 * c) := by
  classical
  have hbase :
      Real.exp (r + 8 * u + 2 * d) ≤ Real.exp (r + 8 * U + 2 * c) :=
    Real.exp_le_exp.mpr (by linarith only [hdrop, hcnt])
  by_cases hS : S
  · obtain ⟨hsr, hvu⟩ := hstill hS
    rw [hsr, hvu]
    calc
      (1 - κ) * Real.exp (r + 8 * u + 2 * d) +
          κ * Real.exp (r + 8 * u + 2 * d) =
          Real.exp (r + 8 * u + 2 * d) := by ring
      _ ≤ Real.exp (r + 8 * U + 2 * c) := hbase
  · by_cases hF : F
    · have hc := hforced hF
      have hA :
          Real.exp (r + 8 * u + 2 * d) ≤
            Real.exp (r + 8 * u + 2 * d + 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hB :
          Real.exp (s + 8 * v + 2 * d) ≤
            Real.exp (r + 8 * u + 2 * d + 2) :=
        Real.exp_le_exp.mpr (by linarith only [hstep, hjoin])
      calc
        (1 - κ) * Real.exp (r + 8 * u + 2 * d) +
            κ * Real.exp (s + 8 * v + 2 * d) ≤
            (1 - κ) * Real.exp (r + 8 * u + 2 * d + 2) +
              κ * Real.exp (r + 8 * u + 2 * d + 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hκ1))
            (mul_le_mul_of_nonneg_left hB hκ0)
        _ = Real.exp (r + 8 * u + 2 * d + 2) := by ring
        _ ≤ Real.exp (r + 8 * U + 2 * c) :=
          Real.exp_le_exp.mpr (by linarith only [hdrop, hc])
    · have hk := hfree hF hS
      have hu := huse hF hS
      have hB :
          Real.exp (s + 8 * v + 2 * d) ≤
            Real.exp (r + 8 * u + 2 * d) * Real.exp 2 := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [hstep, hjoin]
      have hfactor : 1 + κ * (Real.exp 2 - 1) ≤ 1 + 8 * p := by
        have hh :=
          mul_le_mul_of_nonneg_left exp_two_sub_one_le_eight hκ0
        nlinarith only [hh, hk]
      have hexp : 1 + 8 * p ≤ Real.exp (8 * p) := by
        linarith only [Real.add_one_le_exp (8 * p)]
      calc
        (1 - κ) * Real.exp (r + 8 * u + 2 * d) +
            κ * Real.exp (s + 8 * v + 2 * d) ≤
            (1 - κ) * Real.exp (r + 8 * u + 2 * d) +
              κ * (Real.exp (r + 8 * u + 2 * d) * Real.exp 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hκ0)
        _ = Real.exp (r + 8 * u + 2 * d) *
            (1 + κ * (Real.exp 2 - 1)) := by ring
        _ ≤ Real.exp (r + 8 * u + 2 * d) * (1 + 8 * p) :=
          mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
        _ ≤ Real.exp (r + 8 * u + 2 * d) * Real.exp (8 * p) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
        _ = Real.exp (r + 8 * u + 2 * d + 8 * p) :=
          (Real.exp_add _ _).symm
        _ ≤ Real.exp (r + 8 * U + 2 * c) :=
          Real.exp_le_exp.mpr (by linarith only [hu, hcnt])

private lemma prod_nonneg (K : ℕ → Matrix V V ℝ)
    (hK0 : ∀ l x y, 0 ≤ K l x y) (m : ℕ) (x y : V) :
    0 ≤ prod K m x y := by
  classical
  induction m generalizing x y with
  | zero =>
      by_cases h : x = y <;> simp [prod, Matrix.one_apply, h]
  | succ m ih =>
      change 0 ≤ (K m * prod K m) x y
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg
        (fun z _ => mul_nonneg (hK0 m x z) (ih z y))

private lemma iterate_potential (K : ℕ → Matrix V V ℝ)
    (Φ : ℕ → V → ℝ) (B : ℝ) (n : ℕ) (x₀ : V)
    (hK0 : ∀ l x y, 0 ≤ K l x y)
    (hstep : ∀ l < n, ∀ y,
      (∑ x, K l x y * Φ (l + 1) x) +
          (1 - ∑ x, K l x y) * B ≤ Φ l y) :
    (∑ x, prod K n x x₀ * (Φ n x - B)) ≤ Φ 0 x₀ - B := by
  classical
  have hcenter (l : ℕ) (hl : l < n) (y : V) :
      (∑ x, K l x y * (Φ (l + 1) x - B)) ≤ Φ l y - B := by
    have h := hstep l hl y
    have heq :
        (∑ x, K l x y * (Φ (l + 1) x - B)) =
          (∑ x, K l x y * Φ (l + 1) x) - (∑ x, K l x y) * B := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [heq]
    nlinarith only [h]
  have hiter (m : ℕ) :
      m ≤ n →
        (∑ x, prod K m x x₀ * (Φ m x - B)) ≤ Φ 0 x₀ - B := by
    induction m with
    | zero =>
        intro _
        simp [prod, Matrix.one_apply]
    | succ m ih =>
        intro hm
        calc
          (∑ x, prod K (m + 1) x x₀ * (Φ (m + 1) x - B)) =
              ∑ y, prod K m y x₀ *
                (∑ x, K m x y * (Φ (m + 1) x - B)) := by
            simp only [prod, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y _
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ ≤ ∑ y, prod K m y x₀ * (Φ m y - B) := by
            apply Finset.sum_le_sum
            intro y _
            exact mul_le_mul_of_nonneg_left
              (hcenter m (by omega) y) (prod_nonneg K hK0 m y x₀)
          _ ≤ Φ 0 x₀ - B := ih (by omega)
  exact hiter n le_rfl

set_option maxHeartbeats 800000

/-- **The exit bound.** `ρ` is a distance from the start `x₀`. Inside the ball `ρ < M` no mass is
lost, a layer that is not forced moves mass with a probability at most `p l`, and at most `m₀` layers
that touch the ball are forced. `load i x` bounds the free rate that a point still meets: it drops by
`p i` in a layer that touches the point, and it changes by at most `1 / 8` between two points that are
joined. A still layer joins two points with the same distance and the same load. Then the mass outside the ball at the end, together with the lost mass, is at most
`exp (2 * m₀ + 8 * Lmax - M)`. -/
theorem exit_bound (n : ℕ) (K : ℕ → Matrix V V ℝ) (a b : ℕ → V) (p : ℕ → ℝ)
    (forced still : ℕ → Prop) (ρ : V → ℝ) (M : ℝ) (m₀ : ℕ) (load : ℕ → V → ℝ) (Lmax : ℝ) (x₀ : V)
    (hK0 : ∀ l x y, 0 ≤ K l x y) (hKcol : ∀ l y, ∑ x, K l x y ≤ 1)
    (hsupp : ∀ l x y, K l x y ≠ 0 → x = y ∨ (x = a l ∧ y = b l) ∨ (x = b l ∧ y = a l))
    (hcons : ∀ l < n, ∀ y, ρ y < M → ∑ x, K l x y = 1)
    (hfree : ∀ l < n, ¬ forced l → ¬ still l → a l ≠ b l → K l (a l) (b l) ≤ p l ∧ K l (b l) (a l) ≤ p l)
    (hp : ∀ l, 0 ≤ p l)
    (hstep : ∀ l, |ρ (a l) - ρ (b l)| ≤ 1)
    (hstill : ∀ l < n, still l → ρ (a l) = ρ (b l) ∧ load (l + 1) (a l) = load (l + 1) (b l))
    (hforced : ((Finset.range n).filter fun l => forced l ∧ (ρ (a l) < M ∨ ρ (b l) < M)).card ≤ m₀)
    (hload0 : ∀ l x, 0 ≤ load l x) (hloadmax : ∀ x, load 0 x ≤ Lmax)
    (hloaddrop : ∀ l < n, ∀ x, load (l + 1) x ≤ load l x)
    (hloaduse : ∀ l < n, a l ≠ b l → ¬ forced l → ¬ still l →
      load (l + 1) (a l) + p l ≤ load l (a l) ∧ load (l + 1) (b l) + p l ≤ load l (b l))
    (hloadjoin : ∀ l < n, |load (l + 1) (a l) - load (l + 1) (b l)| ≤ 1 / 8)
    (hx₀ : ρ x₀ ≤ 0) (hM : 0 ≤ M) :
    (∑ x, if M ≤ ρ x then prod K n x x₀ else 0) + (1 - ∑ x, prod K n x x₀) ≤
      Real.exp (2 * m₀ + 8 * Lmax - M) := by
  classical
  let P : ℕ → Prop := fun l =>
    forced l ∧ (ρ (a l) < M ∨ ρ (b l) < M)
  let C : ℕ → ℕ := fun l =>
    ((Finset.range n).filter fun i => l ≤ i ∧ P i).card
  have hCzero : C 0 ≤ m₀ := by
    simpa [C, P] using hforced
  have hCmono (l : ℕ) : C (l + 1) ≤ C l := by
    dsimp only [C]
    apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hin, hli, hPi⟩
    exact Finset.mem_filter.mpr ⟨hin, by omega, hPi⟩
  have hCmonoR (l : ℕ) : (C (l + 1) : ℝ) ≤ (C l : ℝ) := by
    exact_mod_cast hCmono l
  have hCforce (l : ℕ) (hl : l < n) (hf : forced l)
      (ht : ρ (a l) < M ∨ ρ (b l) < M) :
      C (l + 1) + 1 ≤ C l := by
    let T : Finset ℕ :=
      (Finset.range n).filter fun i => l + 1 ≤ i ∧ P i
    have hnot : l ∉ T := by
      intro hi
      have hli : l + 1 ≤ l := (Finset.mem_filter.mp hi).2.1
      omega
    have hsub :
        insert l T ⊆ (Finset.range n).filter fun i => l ≤ i ∧ P i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hl, le_rfl, hf, ht⟩
      · rcases Finset.mem_filter.mp hi with ⟨hin, hli, hPi⟩
        exact Finset.mem_filter.mpr ⟨hin, by omega, hPi⟩
    have hh := Finset.card_le_card hsub
    have hcard : (insert l T).card = T.card + 1 := by
      simp [hnot]
    rw [hcard] at hh
    exact hh

  let Φ : ℕ → V → ℝ := fun l x =>
    min (Real.exp M) (Real.exp (ρ x + 8 * load l x + 2 * (C l : ℝ)))
  have hΦcap (l : ℕ) (x : V) : Φ l x ≤ Real.exp M :=
    min_le_left _ _
  have hΦexp (l : ℕ) (x : V) :
      Φ l x ≤ Real.exp (ρ x + 8 * load l x + 2 * (C l : ℝ)) :=
    min_le_right _ _
  have hΦnonneg (l : ℕ) (x : V) : 0 ≤ Φ l x :=
    le_min (Real.exp_pos _).le (Real.exp_pos _).le

  have hone (l : ℕ) (hl : l < n) (y : V) :
      (∑ x, K l x y * Φ (l + 1) x) +
          (1 - ∑ x, K l x y) * Real.exp M ≤ Φ l y := by
    by_cases hcap : M ≤ ρ y + 8 * load l y + 2 * (C l : ℝ)
    · have htop : Φ l y = Real.exp M :=
        min_eq_left (Real.exp_le_exp.mpr hcap)
      rw [htop]
      calc
        (∑ x, K l x y * Φ (l + 1) x) +
            (1 - ∑ x, K l x y) * Real.exp M ≤
            (∑ x, K l x y * Real.exp M) +
              (1 - ∑ x, K l x y) * Real.exp M := by
          apply add_le_add _ le_rfl
          exact Finset.sum_le_sum
            (fun x _ => mul_le_mul_of_nonneg_left
              (hΦcap (l + 1) x) (hK0 l x y))
        _ = Real.exp M := by
          rw [← Finset.sum_mul]
          ring
    · have hsmall : ρ y + 8 * load l y + 2 * (C l : ℝ) < M :=
        lt_of_not_ge hcap
      have hc : 0 ≤ (C l : ℝ) := by positivity
      have hy : ρ y < M := by
        have hu := hload0 l y
        linarith only [hsmall, hc, hu]
      have hcol := hcons l hl y hy
      have hbottom :
          Φ l y = Real.exp (ρ y + 8 * load l y + 2 * (C l : ℝ)) :=
        min_eq_right (Real.exp_le_exp.mpr hsmall.le)
      rw [hcol, sub_self, zero_mul, add_zero, hbottom]
      calc
        (∑ x, K l x y * Φ (l + 1) x) ≤
            ∑ x, K l x y *
              Real.exp (ρ x + 8 * load (l + 1) x + 2 * (C (l + 1) : ℝ)) :=
          Finset.sum_le_sum
            (fun x _ => mul_le_mul_of_nonneg_left
              (hΦexp (l + 1) x) (hK0 l x y))
        _ ≤ Real.exp (ρ y + 8 * load l y + 2 * (C l : ℝ)) := by
          have hdiag (hd : ∀ x, K l x y ≠ 0 → x = y) :
              (∑ x, K l x y *
                Real.exp (ρ x + 8 * load (l + 1) x +
                  2 * (C (l + 1) : ℝ))) ≤
                Real.exp (ρ y + 8 * load l y + 2 * (C l : ℝ)) := by
            have hz (x : V) (hxy : x ≠ y) : K l x y = 0 := by
              by_contra hh
              exact hxy (hd x hh)
            have hsumk : (∑ x, K l x y) = K l y y := by
              apply Finset.sum_eq_single y
              · intro x _ hxy
                exact hz x hxy
              · simp
            have hky : K l y y = 1 := hsumk.symm.trans hcol
            calc
              (∑ x, K l x y *
                  Real.exp (ρ x + 8 * load (l + 1) x +
                    2 * (C (l + 1) : ℝ))) =
                  K l y y * Real.exp (ρ y + 8 * load (l + 1) y +
                    2 * (C (l + 1) : ℝ)) := by
                apply Finset.sum_eq_single y
                · intro x _ hxy
                  rw [hz x hxy, zero_mul]
                · simp
              _ = Real.exp (ρ y + 8 * load (l + 1) y +
                    2 * (C (l + 1) : ℝ)) := by rw [hky, one_mul]
              _ ≤ Real.exp (ρ y + 8 * load l y + 2 * (C l : ℝ)) := by
                apply Real.exp_le_exp.mpr
                linarith only [hloaddrop l hl y, hCmonoR l]

          have hpair (z : V) (hyz : y ≠ z)
              (hs : ∀ x, K l x y ≠ 0 → x = y ∨ x = z)
              (hr : ρ z - ρ y ≤ 1)
              (hu : load (l + 1) z - load (l + 1) y ≤ 1 / 8)
              (hst : still l →
                ρ z = ρ y ∧ load (l + 1) z = load (l + 1) y)
              (hfo : forced l → (C (l + 1) : ℝ) + 1 ≤ (C l : ℝ))
              (hfr : ¬ forced l → ¬ still l → K l z y ≤ p l)
              (hus : ¬ forced l → ¬ still l →
                load (l + 1) y + p l ≤ load l y) :
              (∑ x, K l x y *
                Real.exp (ρ x + 8 * load (l + 1) x +
                  2 * (C (l + 1) : ℝ))) ≤
                Real.exp (ρ y + 8 * load l y + 2 * (C l : ℝ)) := by
            have hz (x : V) (hxy : x ≠ y) (hxz : x ≠ z) :
                K l x y = 0 := by
              by_contra hh
              exact (hs x hh).elim hxy hxz
            have hsplit :
                (∑ x, K l x y) = K l y y + K l z y :=
              sum_eq_two_terms (fun x => K l x y) y z hyz hz
            have hky : K l y y = 1 - K l z y := by
              linarith only [hsplit, hcol]
            have hk1 : K l z y ≤ 1 := by
              linarith only [hsplit, hcol, hK0 l y y]
            rw [sum_eq_two_terms
              (fun x => K l x y *
                Real.exp (ρ x + 8 * load (l + 1) x +
                  2 * (C (l + 1) : ℝ))) y z hyz
              (by
                intro x hxy hxz
                rw [hz x hxy hxz, zero_mul]), hky]
            exact pair_exp_bound (forced l) (still l)
              (ρ y) (ρ z) (load (l + 1) y) (load (l + 1) z)
              (load l y) (C l : ℝ) (C (l + 1) : ℝ) (p l) (K l z y)
              (hK0 l z y) hk1 hr hu (hloaddrop l hl y) (hCmonoR l)
              hst hfo hfr hus

          by_cases hab : a l = b l
          · apply hdiag
            intro x hx
            rcases hsupp l x y hx with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
            · exact h
            · exact hxa.trans (hab.trans hyb.symm)
            · exact hxb.trans (hab.symm.trans hya.symm)
          · by_cases hya : y = a l
            · subst y
              apply hpair (b l) hab
              · intro x hx
                rcases hsupp l x (a l) hx with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact Or.inl h
                · exact Or.inl h
                · exact Or.inr h
              · have hh := (abs_le.mp (hstep l)).1
                linarith only [hh]
              · have hh := (abs_le.mp (hloadjoin l hl)).1
                linarith only [hh]
              · intro hs
                obtain ⟨hr, hu⟩ := hstill l hl hs
                exact ⟨hr.symm, hu.symm⟩
              · intro hf
                exact_mod_cast hCforce l hl hf (Or.inl hy)
              · intro hf hs
                exact (hfree l hl hf hs hab).2
              · intro hf hs
                exact (hloaduse l hl hab hf hs).1
            · by_cases hyb : y = b l
              · subst y
                apply hpair (a l) (Ne.symm hab)
                · intro x hx
                  rcases hsupp l x (b l) hx with h | ⟨h, _⟩ | ⟨h, _⟩
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact Or.inl h
                · exact (abs_le.mp (hstep l)).2
                · exact (abs_le.mp (hloadjoin l hl)).2
                · intro hs
                  exact hstill l hl hs
                · intro hf
                  exact_mod_cast hCforce l hl hf (Or.inr hy)
                · intro hf hs
                  exact (hfree l hl hf hs hab).1
                · intro hf hs
                  exact (hloaduse l hl hab hf hs).2
              · apply hdiag
                intro x hx
                rcases hsupp l x y hx with h | ⟨_, hyb'⟩ | ⟨_, hya'⟩
                · exact h
                · exact (hyb hyb').elim
                · exact (hya hya').elim

  have hi := iterate_potential K Φ (Real.exp M) n x₀ hK0 hone
  have hout :
      Real.exp M * (∑ x, if M ≤ ρ x then prod K n x x₀ else 0) ≤
        ∑ x, prod K n x x₀ * Φ n x := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hρ : M ≤ ρ x
    · rw [if_pos hρ]
      have hφ : Φ n x = Real.exp M := by
        apply min_eq_left
        apply Real.exp_le_exp.mpr
        have hc : 0 ≤ (C n : ℝ) := by positivity
        linarith only [hρ, hc, hload0 n x]
      rw [hφ]
      exact le_of_eq (mul_comm _ _)
    · rw [if_neg hρ, mul_zero]
      exact mul_nonneg (prod_nonneg K hK0 n x x₀) (hΦnonneg n x)

  have hexpand :
      (∑ x, prod K n x x₀ * (Φ n x - Real.exp M)) =
        (∑ x, prod K n x x₀ * Φ n x) -
          (∑ x, prod K n x x₀) * Real.exp M := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hexpand] at hi
  have htotal :
      Real.exp M *
          ((∑ x, if M ≤ ρ x then prod K n x x₀ else 0) +
            (1 - ∑ x, prod K n x x₀)) ≤ Φ 0 x₀ := by
    nlinarith only [hi, hout]
  have hstart : Φ 0 x₀ ≤ Real.exp (2 * (m₀ : ℝ) + 8 * Lmax) := by
    apply (hΦexp 0 x₀).trans
    apply Real.exp_le_exp.mpr
    have hc : (C 0 : ℝ) ≤ (m₀ : ℝ) := by
      exact_mod_cast hCzero
    linarith only [hc, hx₀, hloadmax x₀]
  have hbound :
      Real.exp M *
          ((∑ x, if M ≤ ρ x then prod K n x x₀ else 0) +
            (1 - ∑ x, prod K n x x₀)) ≤
        Real.exp M * Real.exp (2 * m₀ + 8 * Lmax - M) := by
    calc
      Real.exp M *
          ((∑ x, if M ≤ ρ x then prod K n x x₀ else 0) +
            (1 - ∑ x, prod K n x x₀)) ≤
          Real.exp (2 * (m₀ : ℝ) + 8 * Lmax) := htotal.trans hstart
      _ = Real.exp M * Real.exp (2 * m₀ + 8 * Lmax - M) := by
        rw [← Real.exp_add]
        congr 1
        ring
  exact le_of_mul_le_mul_left hbound (Real.exp_pos M)

end HeisenbergDyson.WalkTail
