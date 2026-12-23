-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import HeisenbergFerromagnet.Core.Basic
public import HeisenbergFerromagnet.Spherical.SinhSincAndDuhamel

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-! ### Part 1: Unit-disk zero-free complex polynomial log-derivative bound -/

lemma poly_complex_factor_list :
    ∀ (n : ℕ) (P : Polynomial ℂ), P.natDegree = n → P ≠ 0 →
      ∃ (c : ℂ) (L : List ℂ),
        c ≠ 0 ∧ L.length = n ∧ (∀ a ∈ L, P.IsRoot a) ∧
          P = Polynomial.C c * (L.map fun a => Polynomial.X - Polynomial.C a).prod := by
  intro n
  induction n with
  | zero =>
    intro P hdeg hP0
    have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP0
      rw [hPeq, hc, map_zero]
    refine ⟨P.coeff 0, [], hc0, rfl, by simp, ?_⟩
    rw [hPeq]; simp
  | succ n ih =>
    intro P hdeg hP0
    have hdeg_pos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP0, hdeg]
      exact_mod_cast Nat.succ_pos n
    rcases Complex.exists_root hdeg_pos with ⟨a, ha⟩
    have hdvd : (Polynomial.X - Polynomial.C a) ∣ P := Polynomial.dvd_iff_isRoot.mpr ha
    rcases hdvd with ⟨Q, hPQ⟩
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hPQ
      exact hP0 hPQ
    have hX_ne : (Polynomial.X - Polynomial.C a : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero a
    have hdegQ : Q.natDegree = n := by
      have h1 : P.natDegree = (Polynomial.X - Polynomial.C a).natDegree + Q.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul hX_ne hQ0]
      rw [Polynomial.natDegree_X_sub_C, hdeg] at h1
      omega
    rcases ih Q hdegQ hQ0 with ⟨c, L', hc0, hlen, hroots, hQeq⟩
    refine ⟨c, a :: L', hc0, by simp [hlen], ?_, ?_⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact ha
      · rw [Polynomial.IsRoot, hPQ, Polynomial.eval_mul, hroots b hb', mul_zero]
    · rw [hPQ, hQeq, List.map_cons, List.prod_cons]
      ring

lemma poly_list_deriv_div_eval (L : List ℂ) (z : ℂ) (hz : ∀ a ∈ L, z - a ≠ 0) :
    ((L.map fun a => Polynomial.X - Polynomial.C a).prod).eval z ≠ 0 ∧
    ((L.map fun a => Polynomial.X - Polynomial.C a).prod).derivative.eval z /
      ((L.map fun a => Polynomial.X - Polynomial.C a).prod).eval z =
      (L.map fun a => (z - a)⁻¹).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : z - a ≠ 0 := hz a (List.mem_cons_self ..)
    have hL : ∀ b ∈ L, z - b ≠ 0 := fun b hb => hz b (List.mem_cons_of_mem a hb)
    rcases ih hL with ⟨heval_ne, hdiv⟩
    set Q := (L.map fun b => Polynomial.X - Polynomial.C b).prod
    have hprod_eval : ((Polynomial.X - Polynomial.C a) * Q).eval z ≠ 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_ne_zero ha heval_ne
    refine ⟨by simpa [Q] using hprod_eval, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    change (Q.eval z + (z - a) * Q.derivative.eval z) / ((z - a) * Q.eval z) =
      (z - a)⁻¹ + (L.map fun b => (z - b)⁻¹).sum
    rw [← hdiv]
    field_simp [ha, heval_ne]

lemma t06_part1_poly_logderiv (ℓ V : ℕ) (P : Polynomial ℂ) (z : ℂ)
    (hV : 0 < V) (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ ℓ * V)
    (hroots : ∀ w : ℂ, P.IsRoot w → 1 ≤ ‖w‖) (hz : ‖z‖ < 1) :
    P.eval z ≠ 0 ∧
    ‖P.derivative.eval z / ((V : ℂ) * P.eval z)‖ ≤ (ℓ : ℝ) / (1 - ‖z‖) := by
  have heval_ne : P.eval z ≠ 0 := by
    intro h0
    have h1 := hroots z h0
    linarith
  refine ⟨heval_ne, ?_⟩
  rcases poly_complex_factor_list P.natDegree P rfl hP0 with ⟨c, L, hc0, hlen, hLroots, hPeq⟩
  have hz_sub : ∀ a ∈ L, z - a ≠ 0 := fun a ha => by
    have h1 := hroots a (hLroots a ha)
    intro h0
    have hza : z = a := sub_eq_zero.mp h0
    rw [hza] at hz
    linarith
  rcases poly_list_deriv_div_eval L z hz_sub with ⟨hQ_ne, hQ_div⟩
  set Q := (L.map fun a => Polynomial.X - Polynomial.C a).prod
  have hP_div : P.derivative.eval z / P.eval z = (L.map fun a => (z - a)⁻¹).sum := by
    rw [hPeq, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_div_mul_left _ _ hc0]
    exact hQ_div
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have hsum_bd : ‖(L.map fun a => (z - a)⁻¹).sum‖ ≤ (L.length : ℝ) / (1 - ‖z‖) := by
    have haux : ∀ (M : List ℂ), (∀ a ∈ M, 1 ≤ ‖a‖) →
        ‖(M.map fun a => (z - a)⁻¹).sum‖ ≤ (M.length : ℝ) / (1 - ‖z‖) := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons a M ih =>
        intro hM
        have ha : 1 ≤ ‖a‖ := hM a (List.mem_cons_self ..)
        have hM' : ∀ b ∈ M, 1 ≤ ‖b‖ := fun b hb => hM b (List.mem_cons_of_mem a hb)
        have hza : 1 - ‖z‖ ≤ ‖z - a‖ := by
          have htri := norm_sub_norm_le a z
          rw [norm_sub_rev] at htri
          linarith
        have hinv : ‖(z - a)⁻¹‖ ≤ 1 / (1 - ‖z‖) := by
          rw [norm_inv, one_div]
          exact inv_anti₀ h1z_pos hza
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖(z - a)⁻¹ + (M.map fun b => (z - b)⁻¹).sum‖
            ≤ ‖(z - a)⁻¹‖ + ‖(M.map fun b => (z - b)⁻¹).sum‖ := norm_add_le _ _
          _ ≤ 1 / (1 - ‖z‖) + (M.length : ℝ) / (1 - ‖z‖) := add_le_add hinv (ih hM')
          _ = ((M.length : ℝ) + 1) / (1 - ‖z‖) := by ring
    exact haux L fun a ha => hroots a (hLroots a ha)
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hrew : P.derivative.eval z / ((V : ℂ) * P.eval z) =
      ((V : ℂ)⁻¹) * (P.derivative.eval z / P.eval z) := by
    rw [div_mul_eq_div_div, inv_mul_eq_div, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hrew, hP_div, norm_mul, norm_inv, Complex.norm_natCast]
  have hlen_le : (L.length : ℝ) ≤ (ℓ : ℝ) * (V : ℝ) := by
    rw [hlen]; exact_mod_cast hdeg
  calc (V : ℝ)⁻¹ * ‖(L.map fun a => (z - a)⁻¹).sum‖
      ≤ (V : ℝ)⁻¹ * ((L.length : ℝ) / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ ≤ (V : ℝ)⁻¹ * ((ℓ : ℝ) * (V : ℝ) / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlen_le h1z_pos.le) (by positivity)
    _ = (ℓ : ℝ) / (1 - ‖z‖) := by field_simp [hV_pos.ne', h1z_pos.ne']

/-! ### Part 2: Torus plane-wave eigenfunction & Riemann-sum convergence -/

lemma support_nonempty_cc {d : ℕ} (C : FiniteRangeCoupling d) : C.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hgen := C.hJ_gen
  rw [h, Finset.coe_empty, AddSubgroup.closure_empty] at hgen
  have hd_pos : 0 < d := by have := C.hd; omega
  let e : Fin d → ℤ := fun _ => 1
  have he : e ∈ (⊥ : AddSubgroup (Fin d → ℤ)) := by rw [hgen]; trivial
  rw [AddSubgroup.mem_bot] at he
  have h1 := congr_fun he ⟨0, hd_pos⟩
  simp [e] at h1

lemma range_pos_cc {d : ℕ} (C : FiniteRangeCoupling d) : 0 < C.range := by
  rcases support_nonempty_cc C with ⟨v, hv⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hpos : 0 < C.J v := (C.hJ_support v).mp hv
    rw [h0, C.hJ_zero] at hpos
    exact lt_irrefl 0 hpos
  have hex : ∃ j : Fin d, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  rcases hex with ⟨j, hj⟩
  have hj_pos : 0 < (v j).natAbs := Int.natAbs_pos.mpr hj
  have hle1 : (v j).natAbs ≤ Finset.univ.sup fun i => (v i).natAbs :=
    Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ j)
  have hle2 : (Finset.univ.sup fun i => (v i).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun w => Finset.univ.sup fun i => (w i).natAbs) hv
  omega

lemma t06_part2a_plane_wave {d : ℕ} (C : FiniteRangeCoupling d) (L : ℕ)
    (hL : 2 * C.range < L) (k : Fin d → Fin L) :
    oneMagnonOp C L (torusPlaneWave L k) =
      fun x =>
        (C.dispersion (fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) : ℂ) *
          torusPlaneWave L k x := by
  have hL_pos : 0 < L := by have := range_pos_cc C; omega
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  let θ : Fin d → ℝ := fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)
  -- Shift property of torusPlaneWave under x ↦ x + v
  have hshift : ∀ (x : TorusSite d L) (v : Fin d → ℤ),
      torusPlaneWave L k (fun j => x j + (v j : ZMod L)) =
        Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ)) *
          torusPlaneWave L k x := fun x v => by
    unfold torusPlaneWave
    rw [← Complex.exp_add]
    have hdiff_int : ∀ j : Fin d,
        ∃ m : ℤ, ((x j + (v j : ZMod L)).val : ℤ) - ((x j).val : ℤ) - v j = (L : ℤ) * m := fun j => by
      have hzmod : ((((x j + (v j : ZMod L)).val : ℤ) - ((x j).val : ℤ) - v j : ℤ) : ZMod L) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hzmod
    choose m hm using hdiff_int
    have hsum_eq :
        Complex.I * ∑ j : Fin d, ((θ j * ((x j + (v j : ZMod L)).val : ℝ) : ℝ) : ℂ) =
          (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ) +
            Complex.I * ∑ j : Fin d, ((θ j * ((x j).val : ℝ) : ℝ) : ℂ)) +
          (((∑ j : Fin d, ((k j : ℕ) : ℤ) * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      have hterm : ∀ j : Fin d,
          Complex.I * ((θ j * ((x j + (v j : ZMod L)).val : ℝ) : ℝ) : ℂ) =
            Complex.I * ((θ j * (v j : ℝ) : ℝ) : ℂ) +
            Complex.I * ((θ j * ((x j).val : ℝ) : ℝ) : ℂ) +
            ((((k j : ℕ) : ℤ) * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := fun j => by
        have hval : ((x j + (v j : ZMod L)).val : ℝ) =
            ((x j).val : ℝ) + (v j : ℝ) + (L : ℝ) * (m j : ℝ) := by
          have h1 : ((x j + (v j : ZMod L)).val : ℤ) = ((x j).val : ℤ) + v j + (L : ℤ) * m j := by
            linarith [hm j]
          exact_mod_cast h1
        rw [hval]
        have hmul : θ j * ((L : ℝ) * (m j : ℝ)) = 2 * Real.pi * ((k j : ℕ) : ℝ) * (m j : ℝ) := by
          dsimp [θ]; field_simp [hL_ne]
        have hsplit : θ j * (((x j).val : ℝ) + (v j : ℝ) + (L : ℝ) * (m j : ℝ)) =
            θ j * (v j : ℝ) + θ j * ((x j).val : ℝ) + 2 * Real.pi * ((k j : ℕ) : ℝ) * (m j : ℝ) := by
          linarith [hmul]
        rw [hsplit]
        push_cast
        ring
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Int.cast_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm j
    have hL_cast : ∀ j : Fin d,
        ((2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) * ((x j + (v j : ZMod L)).val : ℝ) : ℂ) =
          ((θ j * ((x j + (v j : ZMod L)).val : ℝ) : ℝ) : ℂ) := fun j => by
      dsimp [θ]; push_cast; rfl
    have hR_cast : ∀ j : Fin d,
        ((2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) * ((x j).val : ℝ) : ℂ) =
          ((θ j * ((x j).val : ℝ) : ℝ) : ℂ) := fun j => by
      dsimp [θ]; push_cast; rfl
    simp_rw [hL_cast, hR_cast]
    rw [hsum_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Evaluate oneMagnonOp using symmetry v ↦ -v
  funext x
  unfold oneMagnonOp
  have hfact : ∑ v ∈ C.support,
      (C.J v : ℂ) * (torusPlaneWave L k x - torusPlaneWave L k (fun j => x j + (v j : ZMod L))) =
      (∑ v ∈ C.support,
        (C.J v : ℂ) * (1 - Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ)))) *
        torusPlaneWave L k x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hshift x v]; ring
  rw [hfact, ← mul_assoc]
  congr 1
  unfold FiniteRangeCoupling.dispersion
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  have hrhs_cast : ∑ x ∈ C.support,
      ((C.J x * (1 - Real.cos (∑ j : Fin d, θ j * (x j : ℝ))) : ℝ) : ℂ) =
      ∑ x ∈ C.support,
        (C.J x : ℂ) * (1 - ((Real.cos (∑ j : Fin d, θ j * (x j : ℝ)) : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hrhs_cast]
  -- Show ∑ v ∈ C.support, J v * (1 - exp(I * θ·v)) = ∑ v ∈ C.support, J v * (1 - cos(θ·v))
  have hneg_mem : ∀ v ∈ C.support, -v ∈ C.support := fun v hv => by
    rw [C.hJ_support, C.hJ_symm]; exact (C.hJ_support v).mp hv
  have hsum_neg :
      ∑ v ∈ C.support,
        (C.J v : ℂ) * (1 - Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ))) =
      ∑ v ∈ C.support,
        (C.J v : ℂ) * (1 - Complex.exp (-(Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ)))) := by
    refine Finset.sum_bij (fun v _ => -v) hneg_mem (fun _ _ _ _ h => neg_inj.mp h)
      (fun v hv => ⟨-v, hneg_mem v hv, neg_neg v⟩) fun v _ => ?_
    rw [C.hJ_symm]
    congr 2
    have hdot : ∑ j : Fin d, ((θ j * ((-v) j : ℝ) : ℝ) : ℂ) =
        -∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.neg_apply]
    rw [hdot]; ring_nf
  have h2 : (2 : ℂ) * ∑ v ∈ C.support,
      (C.J v : ℂ) * (1 - Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ))) =
      (2 : ℂ) * ∑ v ∈ C.support,
        (C.J v : ℂ) * (1 - ((Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ)) := by
    calc (2 : ℂ) * ∑ v ∈ C.support,
            (C.J v : ℂ) * (1 - Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ)))
        = (∑ v ∈ C.support,
            (C.J v : ℂ) * (1 - Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ)))) +
          (∑ v ∈ C.support,
            (C.J v : ℂ) * (1 - Complex.exp (-(Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ))))) := by
          conv_lhs => rw [two_mul]
          rw [← hsum_neg]
      _ = ∑ v ∈ C.support,
            (C.J v : ℂ) * ((1 - Complex.exp (Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ))) +
              (1 - Complex.exp (-(Complex.I * ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ))))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v ∈ C.support,
            (2 : ℂ) * ((C.J v : ℂ) * (1 - ((Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ))) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          set φ : ℝ := ∑ j : Fin d, θ j * (v j : ℝ)
          have hφ_cast : ∑ j : Fin d, ((θ j * (v j : ℝ) : ℝ) : ℂ) = (φ : ℂ) := by
            dsimp [φ]; push_cast; rfl
          rw [hφ_cast, Complex.ofReal_cos, Complex.cos]
          have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
          have h2 : -((φ : ℂ) * Complex.I) = -(φ : ℂ) * Complex.I := by ring
          rw [h1, h2]
          ring
      _ = (2 : ℂ) * ∑ v ∈ C.support,
            (C.J v : ℂ) * (1 - ((Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ)) := by
          rw [← Finset.mul_sum]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

lemma dispersion_periodic {d : ℕ} (C : FiniteRangeCoupling d) (θ : Fin d → ℝ) (m : Fin d → ℤ) :
    C.dispersion (fun j => θ j + (m j : ℝ) * (2 * Real.pi)) = C.dispersion θ := by
  unfold FiniteRangeCoupling.dispersion
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2
  have hsum : ∑ j : Fin d, (θ j + (m j : ℝ) * (2 * Real.pi)) * (v j : ℝ) =
      (∑ j : Fin d, θ j * (v j : ℝ)) + ((∑ j : Fin d, m j * v j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum, Real.cos_add_int_mul_two_pi]

lemma integral_brillouin_eq_box_Ico {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) :
    ∫ k in brillouinZone d, Real.exp (-β * C.dispersion k) =
      ∫ k in Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) (2 * Real.pi)),
        Real.exp (-β * C.dispersion k) := by
  let F : (Fin d → ℝ) → ℝ := fun k => Real.exp (-β * C.dispersion k)
  have hF_cont : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    unfold FiniteRangeCoupling.dispersion
    exact continuous_const.mul (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_const.sub
        (Real.continuous_cos.comp (continuous_finsetSum _ fun j _ =>
          (continuous_apply j).mul continuous_const))))
  -- Step 1: brillouinZone d =ᵐ [-π, π)^d
  let boxNeg : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Ico (-Real.pi) Real.pi
  let boxPos : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) (2 * Real.pi)
  have hsub_neg : boxNeg ⊆ brillouinZone d :=
    Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self
  have hvol_eq : volume boxNeg = volume (brillouinZone d) := by
    dsimp [boxNeg, brillouinZone]
    rw [volume_pi, Measure.pi_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [Real.volume_Ico, Real.volume_Icc]
  have hvol_fin : volume (brillouinZone d) ≠ ⊤ := by
    dsimp [brillouinZone]
    rw [volume_pi, Measure.pi_pi]
    refine ENNReal.prod_ne_top fun _ _ => ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hae_neg : (boxNeg : Set (Fin d → ℝ)) =ᵐ[volume] brillouinZone d := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub_neg, measure_empty], ?_⟩
    rw [measure_sdiff hsub_neg (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
      (by rw [hvol_eq]; exact hvol_fin), hvol_eq, tsub_self]
  rw [← setIntegral_congr_set hae_neg]
  -- Step 2: Partition boxNeg and boxPos into 2^d orthants A_s and B_s related by translation + v_s!
  let A : (Fin d → Bool) → Set (Fin d → ℝ) := fun s =>
    Set.pi Set.univ fun j => if s j then Set.Ico 0 Real.pi else Set.Ico (-Real.pi) 0
  let B : (Fin d → Bool) → Set (Fin d → ℝ) := fun s =>
    Set.pi Set.univ fun j => if s j then Set.Ico 0 Real.pi else Set.Ico Real.pi (2 * Real.pi)
  let shift : (Fin d → Bool) → (Fin d → ℝ) := fun s j => if s j then 0 else 2 * Real.pi
  have hA_meas : ∀ s, MeasurableSet (A s) := fun s =>
    MeasurableSet.univ_pi fun j => by split_ifs <;> exact measurableSet_Ico
  have hB_meas : ∀ s, MeasurableSet (B s) := fun s =>
    MeasurableSet.univ_pi fun j => by split_ifs <;> exact measurableSet_Ico
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Bool)) A := by
    intro s _ t _ hst
    rw [Function.onFun, Set.disjoint_left]
    intro x hxs hxt
    apply hst; funext j
    have hsj := hxs j (Set.mem_univ j)
    have htj := hxt j (Set.mem_univ j)
    cases h1 : s j <;> cases h2 : t j <;> simp [h1, h2] at hsj htj ⊢ <;> linarith
  have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Bool)) B := by
    intro s _ t _ hst
    rw [Function.onFun, Set.disjoint_left]
    intro x hxs hxt
    apply hst; funext j
    have hsj := hxs j (Set.mem_univ j)
    have htj := hxt j (Set.mem_univ j)
    cases h1 : s j <;> cases h2 : t j <;> simp [h1, h2] at hsj htj ⊢ <;> linarith
  have hA_union : (⋃ s ∈ (Finset.univ : Finset (Fin d → Bool)), A s) = boxNeg := by
    ext x
    simp only [Set.mem_iUnion₂, Finset.mem_univ, exists_true_left, A, boxNeg, Set.mem_univ_pi]
    constructor
    · rintro ⟨s, hs⟩ j
      have hj := hs j
      cases h1 : s j <;> simp [h1] at hj <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · intro hx
      refine ⟨fun j => decide (0 ≤ x j), fun j => ?_⟩
      by_cases h0 : 0 ≤ x j
      · simp [h0, (hx j).2]
      · push Not at h0
        simp [not_le.mpr h0, (hx j).1, h0]
  have hB_union : (⋃ s ∈ (Finset.univ : Finset (Fin d → Bool)), B s) = boxPos := by
    ext x
    simp only [Set.mem_iUnion₂, Finset.mem_univ, exists_true_left, B, boxPos, Set.mem_univ_pi]
    constructor
    · rintro ⟨s, hs⟩ j
      have hj := hs j
      cases h1 : s j <;> simp [h1] at hj <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · intro hx
      refine ⟨fun j => decide (x j < Real.pi), fun j => ?_⟩
      by_cases h0 : x j < Real.pi
      · simp [h0, (hx j).1]
      · push Not at h0
        simp [not_lt.mpr h0, h0, (hx j).2]
  have hint_A : ∀ s ∈ (Finset.univ : Finset (Fin d → Bool)), IntegrableOn F (A s) volume := fun s _ => by
    refine (hF_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ =>
      isCompact_Icc (a := -Real.pi) (b := Real.pi))).mono_set ?_
    intro x hx j _
    have hj := hx j (Set.mem_univ j)
    cases h1 : s j <;> simp [h1] at hj <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hint_B : ∀ s ∈ (Finset.univ : Finset (Fin d → Bool)), IntegrableOn F (B s) volume := fun s _ => by
    refine (hF_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ =>
      isCompact_Icc (a := 0) (b := 2 * Real.pi))).mono_set ?_
    intro x hx j _
    have hj := hx j (Set.mem_univ j)
    cases h1 : s j <;> simp [h1] at hj <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  change ∫ x in boxNeg, F x = ∫ x in boxPos, F x
  rw [← hA_union, ← hB_union,
    integral_biUnion_finset _ (fun s _ => hA_meas s) hA_disj hint_A,
    integral_biUnion_finset _ (fun s _ => hB_meas s) hB_disj hint_B]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- Show ∫ x in A s, F x = ∫ x in B s, F x using translation x ↦ x + shift s
  have hpre : (fun x => x + shift s) ⁻¹' (B s) = A s := by
    ext x
    simp only [Set.mem_preimage, A, B, Set.mem_univ_pi, Pi.add_apply, shift]
    refine forall_congr' fun j => ?_
    cases s j <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hF_shift : ∀ x, F (x + shift s) = F x := fun x => by
    dsimp [F]
    have hdisp : C.dispersion (x + shift s) = C.dispersion x := by
      have hrew : x + shift s = fun j => x j + ((if s j then (0 : ℤ) else 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        funext j; dsimp [shift]; split_ifs <;> simp
      rw [hrew]
      exact dispersion_periodic C x (fun j => if s j then 0 else 1)
    rw [hdisp]
  have htrans := integral_add_right_eq_self (μ := volume) (fun x => (B s).indicator F x) (shift s)
  rw [integral_indicator (hB_meas s)] at htrans
  have hind : (fun x => (B s).indicator F (x + shift s)) = (A s).indicator F := by
    ext x
    by_cases hx : x ∈ A s
    · have hxb : x + shift s ∈ B s := by rwa [← hpre] at hx
      rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hx, hF_shift x]
    · have hxb : x + shift s ∉ B s := by rwa [← hpre] at hx
      rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hx]
  rw [hind, integral_indicator (hA_meas s)] at htrans
  exact htrans

lemma t06_part2b_riemann_sum {d : ℕ} (C : FiniteRangeCoupling d) (β : ℝ) (_hβ : 0 < β) :
    Tendsto
      (fun L : ℕ =>
        ((L : ℝ) ^ d)⁻¹ *
          ∑ k : Fin d → Fin L,
            Real.exp (-β * C.dispersion (fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ))))
      atTop (nhds (C.heatKernelOrigin β)) := by
  let F : (Fin d → ℝ) → ℝ := fun k => Real.exp (-β * C.dispersion k)
  have hF_cont : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    unfold FiniteRangeCoupling.dispersion
    exact continuous_const.mul (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_const.sub
        (Real.continuous_cos.comp (continuous_finsetSum _ fun j _ =>
          (continuous_apply j).mul continuous_const))))
  let boxCl : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (2 * Real.pi)
  let boxOp : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) (2 * Real.pi)
  have hbox_compact : IsCompact boxCl := isCompact_univ_pi fun _ => isCompact_Icc
  have hF_unif : UniformContinuousOn F boxCl :=
    hbox_compact.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hF_unif
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hF_unif (ε / 2) (half_pos hε) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨Nat.floor (2 * Real.pi / δ) + 1, fun L hL => ?_⟩
  have hL_pos : 0 < L := by omega
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hstep_lt : 2 * Real.pi / (L : ℝ) < δ := by
    have h1 : 2 * Real.pi / δ < (L : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * Real.pi / δ)
      have hle : ((Nat.floor (2 * Real.pi / δ) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      push_cast at hle
      linarith
    rw [div_lt_iff₀ hL_real_pos]
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Partition boxOp into L^d subcubes Q k
  let θL : (Fin d → Fin L) → (Fin d → ℝ) := fun k j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)
  let Q : (Fin d → Fin L) → Set (Fin d → ℝ) := fun k =>
    Set.pi Set.univ fun j =>
      Set.Ico (2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ))
        (2 * Real.pi * (((k j : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ))
  have hQ_meas : ∀ k, MeasurableSet (Q k) := fun _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Fin L)) Q := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne; funext j
    have h1 := hx1 j (Set.mem_univ j)
    have h2 := hx2 j (Set.mem_univ j)
    simp only [Set.mem_Ico] at h1 h2
    have hlt1 : ((k₁ j : ℕ) : ℝ) < ((k₂ j : ℕ) + 1 : ℝ) := by
      have : 2 * Real.pi * ((k₁ j : ℕ) : ℝ) / (L : ℝ) <
          2 * Real.pi * (((k₂ j : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) := lt_of_le_of_lt h1.1 h2.2
      rw [div_lt_div_iff_of_pos_right hL_real_pos] at this
      have hpi : 0 < 2 * Real.pi := by positivity
      have := lt_of_mul_lt_mul_left this hpi.le
      exact_mod_cast this
    have hlt2 : ((k₂ j : ℕ) : ℝ) < ((k₁ j : ℕ) + 1 : ℝ) := by
      have : 2 * Real.pi * ((k₂ j : ℕ) : ℝ) / (L : ℝ) <
          2 * Real.pi * (((k₁ j : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) := lt_of_le_of_lt h2.1 h1.2
      rw [div_lt_div_iff_of_pos_right hL_real_pos] at this
      have hpi : 0 < 2 * Real.pi := by positivity
      have := lt_of_mul_lt_mul_left this hpi.le
      exact_mod_cast this
    have h1n : (k₁ j : ℕ) < (k₂ j : ℕ) + 1 := by exact_mod_cast hlt1
    have h2n : (k₂ j : ℕ) < (k₁ j : ℕ) + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  have hQ_union : (⋃ k ∈ (Finset.univ : Finset (Fin d → Fin L)), Q k) = boxOp := by
    ext x
    simp only [Set.mem_iUnion₂, Finset.mem_univ, exists_true_left, Q, boxOp, Set.mem_univ_pi, Set.mem_Ico]
    constructor
    · rintro ⟨k, hk⟩ j
      have h1 := hk j
      have hk_le : (((k j : ℕ) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (k j).isLt
      constructor
      · exact le_trans (by positivity) h1.1
      · refine lt_of_lt_of_le h1.2 ?_
        rw [div_le_iff₀ hL_real_pos]
        exact mul_le_mul_of_nonneg_left hk_le (by positivity)
    · intro hx
      have hcoord : ∀ j : Fin d, ∃ m : Fin L,
          2 * Real.pi * ((m : ℕ) : ℝ) / (L : ℝ) ≤ x j ∧
          x j < 2 * Real.pi * (((m : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) := fun j => by
        let t : ℝ := x j * (L : ℝ) / (2 * Real.pi)
        have ht_nn : 0 ≤ t := by dsimp [t]; have := (hx j).1; positivity
        have ht_lt : t < (L : ℝ) := by
          dsimp [t]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [(hx j).2, hL_real_pos]
        have hm_lt : Nat.floor t < L := by
          have : ((Nat.floor t : ℕ) : ℝ) < (L : ℝ) := lt_of_le_of_lt (Nat.floor_le ht_nn) ht_lt
          exact_mod_cast this
        refine ⟨⟨Nat.floor t, hm_lt⟩, ?_, ?_⟩
        · have hle := Nat.floor_le ht_nn
          dsimp [t] at hle
          rw [div_le_iff₀ hL_real_pos]
          have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hle
          linarith
        · have hlt := Nat.lt_floor_add_one t
          dsimp [t] at hlt
          rw [lt_div_iff₀ hL_real_pos]
          have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hlt
          push_cast
          linarith
      choose k hk using hcoord
      exact ⟨k, hk⟩
  have hQ_vol : ∀ k : Fin d → Fin L, (volume (Q k)).toReal = (2 * Real.pi / (L : ℝ)) ^ d := fun k => by
    dsimp [Q]
    rw [volume_pi, Measure.pi_pi]
    have hterm : ∀ j : Fin d,
        volume (Set.Ico (2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ))
          (2 * Real.pi * (((k j : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ))) =
          ENNReal.ofReal (2 * Real.pi / (L : ℝ)) := fun j => by
      rw [Real.volume_Ico]
      congr 1; push_cast; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hQ_sub : ∀ k, Q k ⊆ boxCl := fun k x hx j _ => by
    have h1 : x ∈ boxOp := by rw [← hQ_union]; exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hx⟩
    exact Set.Ico_subset_Icc_self (h1 j (Set.mem_univ j))
  have hθ_mem : ∀ k, θL k ∈ boxCl := fun k j _ => by
    dsimp [θL]
    have hk_le : ((k j : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (k j).isLt.le
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hL_real_pos]
    exact mul_le_mul_of_nonneg_left hk_le (by positivity)
  have hQ_osc : ∀ k, ∀ x ∈ Q k, |F x - F (θL k)| ≤ ε / 2 := fun k x hx => by
    have hdist : dist x (θL k) < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro j
      have hj := hx j (Set.mem_univ j)
      simp only [Set.mem_Ico] at hj
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
      have hdiff : 2 * Real.pi * (((k j : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) - θL k j =
          2 * Real.pi / (L : ℝ) := by dsimp [θL]; push_cast; ring
      linarith
    have hlt := hδ x (hQ_sub k hx) (θL k) (hθ_mem k) hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le
  -- Compute heatKernelOrigin β as (2π)^(-d) * ∑ k, ∫ x in Q k, F x
  have hhk_eq : C.heatKernelOrigin β =
      ((2 * Real.pi) ^ d)⁻¹ * ∑ k : Fin d → Fin L, ∫ x in Q k, F x := by
    unfold FiniteRangeCoupling.heatKernelOrigin
    rw [integral_brillouin_eq_box_Ico C β]
    change (2 * Real.pi) ^ (-(d : ℝ)) * ∫ x in boxOp, F x = _
    have hpow : (2 * Real.pi) ^ (-(d : ℝ)) = ((2 * Real.pi) ^ d)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hpow, ← hQ_union,
      integral_biUnion_finset _ (fun k _ => hQ_meas k) hQ_disj
        (fun k _ => (hF_cont.continuousOn.integrableOn_compact hbox_compact).mono_set (hQ_sub k))]
  -- Express Riemann sum as (2π)^(-d) * ∑ k, ∫ x in Q k, F (θL k)
  have hsum_eq : ((L : ℝ) ^ d)⁻¹ * ∑ k : Fin d → Fin L, F (θL k) =
      ((2 * Real.pi) ^ d)⁻¹ * ∑ k : Fin d → Fin L, ∫ _ in Q k, F (θL k) := by
    have hterm : ∀ k : Fin d → Fin L,
        ∫ _ in Q k, F (θL k) = (2 * Real.pi / (L : ℝ)) ^ d * F (θL k) := fun k => by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol k]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [div_pow]
    have hpi_ne : (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d (by positivity)
    field_simp [hpi_ne, pow_ne_zero d hL_real_pos.ne']
  rw [Real.dist_eq, hhk_eq, hsum_eq, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹)]
  have hsum_diff : |∑ k : Fin d → Fin L, ((∫ _ in Q k, F (θL k)) - ∫ x in Q k, F x)| ≤
      (2 * Real.pi) ^ d * (ε / 2) := by
    have h1 : |∑ k : Fin d → Fin L, ((∫ _ in Q k, F (θL k)) - ∫ x in Q k, F x)| ≤
        ∑ k : Fin d → Fin L, |(∫ _ in Q k, F (θL k)) - ∫ x in Q k, F x| :=
      Finset.abs_sum_le_sum_abs _ _
    refine h1.trans ?_
    have hterm_bd : ∀ k : Fin d → Fin L,
        |(∫ _ in Q k, F (θL k)) - ∫ x in Q k, F x| ≤ (2 * Real.pi / (L : ℝ)) ^ d * (ε / 2) := fun k => by
      have hint_F : IntegrableOn F (Q k) volume :=
        (hF_cont.continuousOn.integrableOn_compact hbox_compact).mono_set (hQ_sub k)
      have hint_c : IntegrableOn (fun _ => F (θL k)) (Q k) volume := by
        refine integrableOn_const (hs := ?_)
        have hvol : volume (Q k) < ⊤ := by
          dsimp [Q]; rw [volume_pi, Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
        exact hvol.ne
      rw [← integral_sub hint_c hint_F]
      have hnorm : |∫ x in Q k, (F (θL k) - F x)| ≤ ∫ x in Q k, |F (θL k) - F x| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Q k)) (fun x => F (θL k) - F x)
      refine hnorm.trans ?_
      have hmono : ∫ x in Q k, |F (θL k) - F x| ≤ ∫ _ in Q k, (ε / 2) := by
        refine setIntegral_mono_on (hint_c.sub hint_F).abs ?_ (hQ_meas k) fun x hx => ?_
        · refine integrableOn_const (hs := ?_)
          have hvol : volume (Q k) < ⊤ := by
            dsimp [Q]; rw [volume_pi, Measure.pi_pi]
            exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
          exact hvol.ne
        · rw [abs_sub_comm]; exact hQ_osc k x hx
      refine hmono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol k]
    refine (Finset.sum_le_sum fun k _ => hterm_bd k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, div_pow]
    field_simp [pow_ne_zero d hL_real_pos.ne']
  calc ((2 * Real.pi) ^ d)⁻¹ * |∑ k : Fin d → Fin L, ((∫ _ in Q k, F (θL k)) - ∫ x in Q k, F x)|
      ≤ ((2 * Real.pi) ^ d)⁻¹ * ((2 * Real.pi) ^ d * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_diff (by positivity)
    _ = ε / 2 := by field_simp [pow_ne_zero d (by positivity : (0 : ℝ) < 2 * Real.pi).ne']
    _ < ε := half_lt_self hε

/-! ### Part 3: Pure Cauchy–Chebyshev derivative & quadratic-fugacity upgrade -/

lemma circleIntegrable_finset_sum_cc {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegrable_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma circleIntegral_finset_sum_cc {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, CircleIntegrable (f i) c R :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := circleIntegrable_finset_sum_cc s hfs
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, circleIntegral.integral_add hfa hsum_int, ih hfs, Finset.sum_insert ha]

/-- Cauchy integral Taylor remainder bound: on `‖w - c‖ ≤ r`, the degree-`N` Taylor polynomial of
`f` holomorphic on `closedBall c (2 r)` bounded by `M` on `sphere c (2 r)` has error `≤ M * (1/2)^N`. -/
lemma complex_taylor_remainder_le {f : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (_hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c (2 * r)))
    (hbd : ∀ ζ ∈ Metric.sphere c (2 * r), ‖f ζ‖ ≤ M)
    (N : ℕ) {w : ℂ} (hw : ‖w - c‖ ≤ r) :
    ‖f w - ∑ k ∈ Finset.range (N + 1),
      (iteratedDeriv k f c / (Nat.factorial k : ℂ)) * (w - c) ^ k‖ ≤
      M * (1 / 2 : ℝ) ^ N := by
  have h2r : 0 < 2 * r := by linarith
  have hw_ball : w ∈ Metric.ball c (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hci_w : (∮ ζ in C(c, 2 * r), (ζ - w)⁻¹ * f ζ) = (2 * Real.pi * Complex.I) * f w := by
    simpa [smul_eq_mul] using hf.circleIntegral_sub_inv_smul hw_ball
  have hci_k : ∀ k : ℕ,
      (∮ ζ in C(c, 2 * r), ((w - c) ^ k / (ζ - c) ^ (k + 1)) * f ζ) =
        (2 * Real.pi * Complex.I) * ((iteratedDeriv k f c / (Nat.factorial k : ℂ)) * (w - c) ^ k) :=
    fun k => by
      have h1 := hf.circleIntegral_one_div_sub_center_pow_smul h2r k
      have hrew : (fun ζ : ℂ => ((w - c) ^ k / (ζ - c) ^ (k + 1)) * f ζ) =
          fun ζ => (w - c) ^ k * ((1 / (ζ - c) ^ (k + 1)) • f ζ) := by
        ext ζ; simp [smul_eq_mul]; ring
      rw [hrew, circleIntegral.integral_const_mul, h1, smul_eq_mul]
      ring
  have hcont_f : ContinuousOn f (Metric.sphere c (2 * r)) :=
    hf.continuousOn.mono Metric.sphere_subset_closedBall
  have hint_w : CircleIntegrable (fun ζ : ℂ => (ζ - w)⁻¹ * f ζ) c (2 * r) := by
    refine ContinuousOn.circleIntegrable h2r.le ?_
    refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ => ?_).mul hcont_f
    have hnorm : ‖ζ - c‖ = 2 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    intro h0
    have hzw : ζ = w := sub_eq_zero.mp h0
    rw [hzw] at hnorm; linarith
  have hint_k : ∀ k ∈ Finset.range (N + 1),
      CircleIntegrable (fun ζ : ℂ => ((w - c) ^ k / (ζ - c) ^ (k + 1)) * f ζ) c (2 * r) :=
    fun k _ => by
      refine ContinuousOn.circleIntegrable h2r.le ?_
      refine (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow (k + 1))
        fun ζ hζ => ?_).mul hcont_f
      have hnorm : ‖ζ - c‖ = 2 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      exact pow_ne_zero (k + 1) (fun h0 => by
        have h0' : ζ - c = 0 := h0
        rw [h0', norm_zero] at hnorm; linarith)
  have hint_sum := circleIntegrable_finset_sum_cc (Finset.range (N + 1)) hint_k
  have hdiff_ci :
      (2 * Real.pi * Complex.I) * (f w - ∑ k ∈ Finset.range (N + 1),
          (iteratedDeriv k f c / (Nat.factorial k : ℂ)) * (w - c) ^ k) =
        ∮ ζ in C(c, 2 * r),
          (((w - c) / (ζ - c)) ^ (N + 1) * (ζ - w)⁻¹) * f ζ := by
    rw [mul_sub, Finset.mul_sum, ← hci_w]
    have hsum_eq : (∑ k ∈ Finset.range (N + 1),
        (2 * Real.pi * Complex.I) * ((iteratedDeriv k f c / (Nat.factorial k : ℂ)) * (w - c) ^ k)) =
        ∮ ζ in C(c, 2 * r), ∑ k ∈ Finset.range (N + 1), ((w - c) ^ k / (ζ - c) ^ (k + 1)) * f ζ := by
      rw [circleIntegral_finset_sum_cc (Finset.range (N + 1)) hint_k]
      exact Finset.sum_congr rfl fun k _ => (hci_k k).symm
    rw [hsum_eq, ← circleIntegral.integral_sub hint_w hint_sum]
    refine circleIntegral.integral_congr h2r.le fun ζ hζ => ?_
    have hnorm : ‖ζ - c‖ = 2 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hζc : ζ - c ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hζw : ζ - w ≠ 0 := by
      intro h0; have : ζ = w := sub_eq_zero.mp h0; rw [this] at hnorm; linarith
    rw [← Finset.sum_mul, ← sub_mul]
    congr 1
    -- Geometric sum identity: (ζ - w)⁻¹ - ∑_{k=0}^N (w - c)^k / (ζ - c)^(k+1) = ((w - c) / (ζ - c))^(N+1) * (ζ - w)⁻¹
    set u : ℂ := (w - c) / (ζ - c)
    have h1u : 1 - u = (ζ - w) / (ζ - c) := by dsimp [u]; field_simp [hζc]; ring
    have hu_ne1 : u ≠ 1 := by
      intro h1
      have : (ζ - w) / (ζ - c) = 0 := by rw [← h1u, h1, sub_self]
      exact hζw ((div_eq_zero_iff.mp this).resolve_right hζc)
    have hgeom : (∑ k ∈ Finset.range (N + 1), u ^ k) * (1 - u) = 1 - u ^ (N + 1) := by
      have h1 := geom_sum_mul u (N + 1)
      linear_combination -h1
    have hsum_rew : ∑ k ∈ Finset.range (N + 1), (w - c) ^ k / (ζ - c) ^ (k + 1) =
        (∑ k ∈ Finset.range (N + 1), u ^ k) / (ζ - c) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [u]; rw [div_pow, div_div, pow_succ]
    rw [hsum_rew]
    have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu_ne1.symm
    have hsum_val : ∑ k ∈ Finset.range (N + 1), u ^ k = (1 - u ^ (N + 1)) / (1 - u) :=
      eq_div_of_mul_eq h1u_ne hgeom
    rw [hsum_val, h1u]
    field_simp [hζc, hζw]
    ring
  have hnorm_ci :
      ‖∮ ζ in C(c, 2 * r), (((w - c) / (ζ - c)) ^ (N + 1) * (ζ - w)⁻¹) * f ζ‖ ≤
        2 * Real.pi * (2 * r) * (((1 / 2 : ℝ) ^ (N + 1) / r) * M) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const h2r.le fun ζ hζ => ?_
    have hnorm : ‖ζ - c‖ = 2 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hζw_ge : r ≤ ‖ζ - w‖ := by
      have htri : ‖ζ - c‖ ≤ ‖ζ - w‖ + ‖w - c‖ := by
        have : ζ - c = (ζ - w) + (w - c) := by ring
        rw [this]; exact norm_add_le _ _
      linarith
    have hu_le : ‖(w - c) / (ζ - c)‖ ≤ 1 / 2 := by
      rw [norm_div, hnorm]
      rw [div_le_div_iff₀ h2r (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hinv_le : ‖(ζ - w)⁻¹‖ ≤ 1 / r := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hr hζw_ge
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖(w - c) / (ζ - c)‖ ^ (N + 1) * ‖(ζ - w)⁻¹‖ ≤ (1 / 2 : ℝ) ^ (N + 1) / r := by
      calc ‖(w - c) / (ζ - c)‖ ^ (N + 1) * ‖(ζ - w)⁻¹‖
          ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / r) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu_le (N + 1)) hinv_le (norm_nonneg _)
              (by positivity)
        _ = (1 / 2 : ℝ) ^ (N + 1) / r := by ring
    exact mul_le_mul h1 (hbd ζ hζ) (norm_nonneg _) (by positivity)
  rw [← hdiff_ci, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_ci
  have hpi : 0 < 2 * Real.pi := by positivity
  have hrhs_eq : 2 * Real.pi * (2 * r) * (((1 / 2 : ℝ) ^ (N + 1) / r) * M) =
      2 * Real.pi * (M * (1 / 2 : ℝ) ^ N) := by
    rw [pow_succ]; field_simp [hr.ne']
  rw [hrhs_eq] at hnorm_ci
  exact le_of_mul_le_mul_left hnorm_ci hpi

/-- `(1 + cos θ)^k` is a real cosine polynomial of degree `≤ k`. -/
lemma one_add_cos_pow_eq_cos_sum (k : ℕ) :
    ∃ b : Fin (k + 1) → ℝ, ∀ θ : ℝ,
      (1 + Real.cos θ) ^ k = ∑ j : Fin (k + 1), b j * Real.cos ((j : ℕ) * θ) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun θ => ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨b, hb⟩
    let coeff : Fin (k + 2) → ℝ := fun j =>
      ∑ i : Fin (k + 1), b i *
        ((if i.1 = j.1 then (1 : ℝ) else 0) +
         (if i.1 = 0 then (if j.1 = 1 then (1 : ℝ) else 0)
          else (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) +
               (if i.1 - 1 = j.1 then (1 / 2 : ℝ) else 0)))
    refine ⟨coeff, fun θ => ?_⟩
    rw [pow_succ', hb θ, Finset.mul_sum]
    have hstep : ∀ i : Fin (k + 1),
        (1 + Real.cos θ) * (b i * Real.cos ((i : ℕ) * θ)) =
          ∑ j : Fin (k + 2),
            (b i * ((if i.1 = j.1 then (1 : ℝ) else 0) +
              (if i.1 = 0 then (if j.1 = 1 then (1 : ℝ) else 0)
               else (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) +
                    (if i.1 - 1 = j.1 then (1 / 2 : ℝ) else 0)))) *
              Real.cos ((j : ℕ) * θ) := fun i => by
      have hterm_id : ∀ a : ℕ, a < k + 2 →
          (∑ j : Fin (k + 2), (if a = j.1 then (1 : ℝ) else 0) * Real.cos ((j : ℕ) * θ)) =
            Real.cos ((a : ℝ) * θ) := fun a ha => by
        have hrew : (fun j : Fin (k + 2) => (if a = j.1 then (1 : ℝ) else 0) * Real.cos ((j : ℕ) * θ)) =
            fun (j : Fin (k + 2)) => if j = ⟨a, ha⟩ then Real.cos ((j : ℕ) * θ) else 0 := by
          ext j
          by_cases h : j = ⟨a, ha⟩
          · subst h; simp
          · have hne : a ≠ j.1 := fun he => h (Fin.ext he.symm)
            simp [h, hne]
        rw [hrew, Finset.sum_ite_eq']
        simp
      have hterm_half : ∀ a : ℕ, a < k + 2 →
          (∑ j : Fin (k + 2), (if a = j.1 then (1 / 2 : ℝ) else 0) * Real.cos ((j : ℕ) * θ)) =
            (1 / 2 : ℝ) * Real.cos ((a : ℝ) * θ) := fun a ha => by
        have hrew : (fun j : Fin (k + 2) => (if a = j.1 then (1 / 2 : ℝ) else 0) * Real.cos ((j : ℕ) * θ)) =
            fun (j : Fin (k + 2)) => (1 / 2 : ℝ) * ((if a = j.1 then (1 : ℝ) else 0) * Real.cos ((j : ℕ) * θ)) := by
          ext j; split_ifs <;> ring
        rw [hrew, ← Finset.mul_sum, hterm_id a ha]
      by_cases hi0 : i.1 = 0
      · have hrew : (fun j : Fin (k + 2) =>
            (b i * ((if i.1 = j.1 then (1 : ℝ) else 0) +
              (if i.1 = 0 then (if j.1 = 1 then (1 : ℝ) else 0)
               else (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) +
                    (if i.1 - 1 = j.1 then (1 / 2 : ℝ) else 0)))) * Real.cos ((j : ℕ) * θ)) =
            fun (j : Fin (k + 2)) => b i * ((if 0 = j.1 then (1 : ℝ) else 0) * Real.cos ((j : ℕ) * θ) +
              (if 1 = j.1 then (1 : ℝ) else 0) * Real.cos ((j : ℕ) * θ)) := by
          ext j; simp only [hi0, ↓reduceIte, eq_comm (a := j.1) (b := 1)]; ring
        rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib,
          hterm_id 0 (by omega), hterm_id 1 (by omega), hi0]
        simp; ring
      · have hi1 : 1 ≤ i.1 := by omega
        have hrew : (fun j : Fin (k + 2) =>
            (b i * ((if i.1 = j.1 then (1 : ℝ) else 0) +
              (if i.1 = 0 then (if j.1 = 1 then (1 : ℝ) else 0)
               else (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) +
                    (if i.1 - 1 = j.1 then (1 / 2 : ℝ) else 0)))) * Real.cos ((j : ℕ) * θ)) =
            fun (j : Fin (k + 2)) => b i * ((if i.1 = j.1 then (1 : ℝ) else 0) * Real.cos ((j : ℕ) * θ) +
              ((if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) * Real.cos ((j : ℕ) * θ) +
               (if i.1 - 1 = j.1 then (1 / 2 : ℝ) else 0) * Real.cos ((j : ℕ) * θ))) := by
          ext j; simp only [hi0, ↓reduceIte]; ring
        rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hterm_id i.1 (by omega), hterm_half (i.1 + 1) (by omega), hterm_half (i.1 - 1) (by omega)]
        have htrig : Real.cos θ * Real.cos ((i.1 : ℝ) * θ) =
            (1 / 2 : ℝ) * Real.cos (((i.1 + 1 : ℕ) : ℝ) * θ) +
              (1 / 2 : ℝ) * Real.cos (((i.1 - 1 : ℕ) : ℝ) * θ) := by
          have h1 : (((i.1 + 1 : ℕ) : ℝ) * θ) = (i.1 : ℝ) * θ + θ := by push_cast; ring
          have h2 : (((i.1 - 1 : ℕ) : ℝ) * θ) = (i.1 : ℝ) * θ - θ := by
            rw [Nat.cast_sub hi1]; push_cast; ring
          rw [h1, h2, Real.cos_add, Real.cos_sub]
          ring
        rw [mul_left_comm (1 + Real.cos θ), add_mul, one_mul, htrig]
    calc ∑ i : Fin (k + 1), (1 + Real.cos θ) * (b i * Real.cos ((i : ℕ) * θ))
        = ∑ i : Fin (k + 1), ∑ j : Fin (k + 2),
            (b i * ((if i.1 = j.1 then (1 : ℝ) else 0) +
              (if i.1 = 0 then (if j.1 = 1 then (1 : ℝ) else 0)
               else (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) +
                    (if i.1 - 1 = j.1 then (1 / 2 : ℝ) else 0)))) *
              Real.cos ((j : ℕ) * θ) := Finset.sum_congr rfl fun i _ => hstep i
      _ = ∑ j : Fin (k + 2), coeff j * Real.cos ((j : ℕ) * θ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [coeff]; rw [Finset.sum_mul]

/-- Orthogonality of `cos(j θ)` on `[0, π]`. -/
lemma integral_cos_mul_cos_pi (j k : ℕ) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if j = k then Real.pi / 2 else 0 := by
  have hint_cos_int : ∀ m : ℤ, m ≠ 0 →
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := fun m hm => by
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ :=
      fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * t))
            (Real.cos ((m : ℝ) * θ) * (m : ℝ)) θ :=
          (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
        have h3 := h2.div_const (m : ℝ)
        rwa [mul_div_cancel_right₀ _ hmR] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]
  have hprod_id : ∀ θ : ℝ,
      Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
        (1 / 2 : ℝ) * Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) +
        (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) := fun θ => by
    have h1 : ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) = (j : ℝ) * θ + (k : ℝ) * θ := by
      push_cast; ring
    have h2 : ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) = (j : ℝ) * θ - (k : ℝ) * θ := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hprod_id]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    hint_cos_int ((j : ℤ) + (k : ℤ)) (by omega), mul_zero, zero_add]
  by_cases hjk : j = k
  · subst hjk
    simp [sub_self, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · simp only [hjk, ↓reduceIte]
    rw [hint_cos_int ((j : ℤ) - (k : ℤ)) (by omega), mul_zero]

/-- Chebyshev-Markov bound at `-1` for a polynomial `p(x) = ∑_{k=0}^N a_k (1 + x)^k`:
if `‖p(x)‖ ≤ M` for `x ∈ [-1, 1]` and `N ≥ 1`, then `‖a_1‖ ≤ 2 * M * N ^ 3`. -/
lemma poly_markov_at_neg_one (N : ℕ) (hN : 1 ≤ N) (a : Fin (N + 1) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ‖∑ k : Fin (N + 1), a k * ((1 + x : ℝ) : ℂ) ^ (k : ℕ)‖ ≤ M) :
    ‖a ⟨1, by omega⟩‖ ≤ 2 * M * (N : ℝ) ^ 3 := by
  -- Express p(cos θ) = ∑ j : Fin (N + 1), c j * cos(j θ)
  have hrep : ∃ c : Fin (N + 1) → ℂ, ∀ θ : ℝ,
      (∑ k : Fin (N + 1), a k * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k : ℕ)) =
        ∑ j : Fin (N + 1), c j * ((Real.cos ((j : ℕ) * θ) : ℝ) : ℂ) := by
    choose b hb using one_add_cos_pow_eq_cos_sum
    let c : Fin (N + 1) → ℂ := fun j =>
      ∑ k : Fin (N + 1), if h : j.1 < k.1 + 1 then a k * (b k.1 ⟨j.1, h⟩ : ℂ) else 0
    refine ⟨c, fun θ => ?_⟩
    have h1 : ∀ k : Fin (N + 1),
        a k * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k : ℕ) =
          ∑ j : Fin (N + 1),
            (if h : j.1 < k.1 + 1 then a k * (b k.1 ⟨j.1, h⟩ : ℂ) else 0) *
              ((Real.cos ((j : ℕ) * θ) : ℝ) : ℂ) := fun k => by
      rw [← Complex.ofReal_pow, hb k.1 θ, Complex.ofReal_sum, Finset.mul_sum]
      -- Reindex Fin (k.1 + 1) into Fin (N + 1)
      have h2 : ∑ j : Fin (k.1 + 1), a k * ((b k.1 j * Real.cos ((j : ℕ) * θ) : ℝ) : ℂ) =
          ∑ j : Fin (N + 1),
            if h : j.1 < k.1 + 1 then
              a k * ((b k.1 ⟨j.1, h⟩ * Real.cos ((j : ℕ) * θ) : ℝ) : ℂ)
            else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin (N + 1) => j.1 < k.1 + 1) Finset.univ)
          (fun j _ hj => by
            have hnot : ¬ (j.1 < k.1 + 1) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            simp [hnot])]
        refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          fun j hj => ?_
        simp [(Finset.mem_filter.mp hj).2]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> push_cast <;> ring
    calc ∑ k : Fin (N + 1), a k * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k : ℕ)
        = ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
            (if h : j.1 < k.1 + 1 then a k * (b k.1 ⟨j.1, h⟩ : ℂ) else 0) *
              ((Real.cos ((j : ℕ) * θ) : ℝ) : ℂ) := Finset.sum_congr rfl fun k _ => h1 k
      _ = ∑ j : Fin (N + 1), c j * ((Real.cos ((j : ℕ) * θ) : ℝ) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [c]; rw [Finset.sum_mul]
  rcases hrep with ⟨c, hc⟩
  -- Step 1: Bound ‖c k‖ ≤ 2 M for all k with 1 ≤ k.1 via orthogonality on [0, π]
  have hc_bd : ∀ k : Fin (N + 1), 1 ≤ k.1 → ‖c k‖ ≤ 2 * M := fun k hk => by
    let g : ℝ → ℂ := fun θ => ∑ i : Fin (N + 1), a i * ((1 + Real.cos θ : ℝ) : ℂ) ^ (i : ℕ)
    have hint_g : (∫ θ in (0 : ℝ)..Real.pi, g θ * ((Real.cos ((k : ℕ) * θ) : ℝ) : ℂ)) =
        c k * ((Real.pi / 2 : ℝ) : ℂ) := by
      have hrew : (fun θ : ℝ => g θ * ((Real.cos ((k : ℕ) * θ) : ℝ) : ℂ)) =
          fun θ => ∑ j : Fin (N + 1),
            c j * (((Real.cos ((j : ℕ) * θ) * Real.cos ((k : ℕ) * θ) : ℝ) : ℂ)) := by
        ext θ; dsimp [g]; rw [hc θ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
      rw [hrew, intervalIntegral.integral_finsetSum]
      · have hterm : ∀ j : Fin (N + 1),
            (∫ θ in (0 : ℝ)..Real.pi,
              c j * (((Real.cos ((j : ℕ) * θ) * Real.cos ((k : ℕ) * θ) : ℝ) : ℂ))) =
              if j = k then c k * ((Real.pi / 2 : ℝ) : ℂ) else 0 := fun j => by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
            integral_cos_mul_cos_pi j.1 k.1 hk]
          by_cases hjk : j = k
          · subst hjk; simp
          · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            simp [hjk, hne]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · intro j _
        exact (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
           (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    have hnorm_int : ‖∫ θ in (0 : ℝ)..Real.pi, g θ * ((Real.cos ((k : ℕ) * θ) : ℝ) : ℂ)‖ ≤
        M * Real.pi := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
        (f := fun θ => g θ * ((Real.cos ((k : ℕ) * θ) : ℝ) : ℂ)) (C := M) fun θ _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hcos : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
          calc ‖g θ‖ * |Real.cos ((k : ℕ) * θ)|
              ≤ M * 1 := mul_le_mul (hbd (Real.cos θ) hcos) (Real.abs_cos_le_one _)
                (abs_nonneg _) hM
            _ = M := mul_one M
      simpa [sub_zero, abs_of_pos Real.pi_pos] using h1
    rw [hint_g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm_int
    have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
    have hmul : ‖c k‖ * (Real.pi / 2) ≤ (2 * M) * (Real.pi / 2) := by linarith
    exact le_of_mul_le_mul_right hmul hpi
  -- Step 2: Second derivative at θ = π gives a 1 = ∑ j, c j * (-j^2 * cos(j π))!
  let g : ℝ → ℂ := fun θ => ∑ k : Fin (N + 1), a k * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k : ℕ)
  -- Compute deriv g and deriv (deriv g) from the (1 + cos θ)^k formula
  have hg_d1 : ∀ θ : ℝ, HasDerivAt g
      (∑ k : Fin (N + 1), a k * ((k : ℕ) : ℂ) * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k.1 - 1) *
        ((-Real.sin θ : ℝ) : ℂ)) θ := fun θ => by
    have hterm : ∀ k : Fin (N + 1),
        HasDerivAt (fun t : ℝ => a k * ((1 + Real.cos t : ℝ) : ℂ) ^ (k : ℕ))
          (a k * ((k : ℕ) : ℂ) * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k.1 - 1) *
            ((-Real.sin θ : ℝ) : ℂ)) θ := fun k => by
      have hbase : HasDerivAt (fun t : ℝ => ((1 + Real.cos t : ℝ) : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ := by
        have hr : HasDerivAt (fun t : ℝ => 1 + Real.cos t) (-Real.sin θ) θ := by
          have h0 := (hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ)
          rwa [zero_add] at h0
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hr
      have hpow := hbase.fun_pow k.1
      have hmul := hpow.const_mul (a k)
      convert hmul using 1
      ring
    exact HasDerivAt.fun_sum fun k _ => hterm k
  have hg_d2_pi : HasDerivAt (deriv g) (a ⟨1, by omega⟩) Real.pi := by
    have hder_eq : deriv g = fun θ =>
        ∑ k : Fin (N + 1), a k * ((k : ℕ) : ℂ) * ((1 + Real.cos θ : ℝ) : ℂ) ^ (k.1 - 1) *
          ((-Real.sin θ : ℝ) : ℂ) := funext fun θ => (hg_d1 θ).deriv
    rw [hder_eq]
    have hterm : ∀ k : Fin (N + 1),
        HasDerivAt (fun t : ℝ => a k * ((k : ℕ) : ℂ) * ((1 + Real.cos t : ℝ) : ℂ) ^ (k.1 - 1) *
            ((-Real.sin t : ℝ) : ℂ))
          (if k.1 = 1 then a k else 0) Real.pi := fun k => by
      have hsin : HasDerivAt (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ)) ((-Real.cos Real.pi : ℝ) : ℂ) Real.pi := by
        have hr : HasDerivAt (fun t : ℝ => -Real.sin t) (-Real.cos Real.pi) Real.pi :=
          (Real.hasDerivAt_sin Real.pi).neg
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Real.pi hr
      have hbase : HasDerivAt (fun t : ℝ => ((1 + Real.cos t : ℝ) : ℂ)) ((-Real.sin Real.pi : ℝ) : ℂ) Real.pi := by
        have hr : HasDerivAt (fun t : ℝ => 1 + Real.cos t) (-Real.sin Real.pi) Real.pi := by
          have h0 := (hasDerivAt_const Real.pi (1 : ℝ)).add (Real.hasDerivAt_cos Real.pi)
          rwa [zero_add] at h0
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Real.pi hr
      have hleft := (hbase.fun_pow (k.1 - 1)).const_mul (a k * ((k : ℕ) : ℂ))
      have hprod := hleft.mul hsin
      convert hprod using 1
      simp only [Real.sin_pi, Real.cos_pi, neg_zero, neg_neg, Complex.ofReal_zero,
        Complex.ofReal_one, mul_zero, zero_add]
      by_cases hk1 : k.1 = 1
      · simp [hk1]
      · simp only [hk1, ↓reduceIte]
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · have hpos : k.1 - 1 ≠ 0 := by omega
          rw [show (1 + (-1 : ℝ)) = 0 by ring, Complex.ofReal_zero, zero_pow hpos]
          ring
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
    have hsum_val : (∑ k : Fin (N + 1), if k.1 = 1 then a k else 0) = a ⟨1, by omega⟩ := by
      have hrew : (fun k : Fin (N + 1) => if k.1 = 1 then a k else 0) =
          fun k => if k = ⟨1, by omega⟩ then a k else 0 := by
        ext k
        by_cases h : k = ⟨1, by omega⟩
        · subst h; simp
        · have hne : k.1 ≠ 1 := fun he => h (Fin.ext he)
          simp [h, hne]
      rw [hrew, Finset.sum_ite_eq']
      simp
    rwa [hsum_val] at hsum
  -- Compute deriv (deriv g) at π from the cosine expansion ∑ j, c j * cos(j θ)
  have hcos_d1 : ∀ θ : ℝ, HasDerivAt g
      (∑ j : Fin (N + 1), c j * ((-(j : ℝ) * Real.sin ((j : ℕ) * θ) : ℝ) : ℂ)) θ := fun θ => by
    have hgeq : g = fun t => ∑ j : Fin (N + 1), c j * ((Real.cos ((j : ℕ) * t) : ℝ) : ℂ) :=
      funext hc
    rw [hgeq]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hr : HasDerivAt (fun t : ℝ => Real.cos ((j : ℕ) * t))
        (-(j : ℝ) * Real.sin ((j : ℕ) * θ)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => ((j : ℕ) : ℝ) * t) (j : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((j : ℕ) : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.cos ((j : ℕ) * t))
          (-Real.sin ((j : ℕ) * θ) * (j : ℝ)) θ :=
        (Real.hasDerivAt_cos ((j : ℕ) * θ)).comp θ h1
      rwa [show -Real.sin ((j : ℕ) * θ) * (j : ℝ) = -(j : ℝ) * Real.sin ((j : ℕ) * θ) by ring] at h2
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hr).const_mul (c j)
  have hcos_d2_pi : HasDerivAt (deriv g)
      (∑ j : Fin (N + 1), c j * ((-(j : ℝ) ^ 2 * Real.cos ((j : ℕ) * Real.pi) : ℝ) : ℂ)) Real.pi := by
    have hder_eq : deriv g = fun θ =>
        ∑ j : Fin (N + 1), c j * ((-(j : ℝ) * Real.sin ((j : ℕ) * θ) : ℝ) : ℂ) :=
      funext fun θ => (hcos_d1 θ).deriv
    rw [hder_eq]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hr : HasDerivAt (fun t : ℝ => -(j : ℝ) * Real.sin ((j : ℕ) * t))
        (-(j : ℝ) ^ 2 * Real.cos ((j : ℕ) * Real.pi)) Real.pi := by
      have h1 : HasDerivAt (fun t : ℝ => ((j : ℕ) : ℝ) * t) (j : ℝ) Real.pi := by
        simpa using (hasDerivAt_id Real.pi).const_mul ((j : ℕ) : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => -(j : ℝ) * Real.sin ((j : ℕ) * t))
          (-(j : ℝ) * (Real.cos ((j : ℕ) * Real.pi) * (j : ℝ))) Real.pi :=
        ((Real.hasDerivAt_sin ((j : ℕ) * Real.pi)).comp Real.pi h1).const_mul (-(j : ℝ))
      rwa [show -(j : ℝ) * (Real.cos ((j : ℕ) * Real.pi) * (j : ℝ)) =
        -(j : ℝ) ^ 2 * Real.cos ((j : ℕ) * Real.pi) by ring] at h2
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Real.pi hr).const_mul (c j)
  have ha1_eq : a ⟨1, by omega⟩ =
      ∑ j : Fin (N + 1), c j * ((-(j : ℝ) ^ 2 * Real.cos ((j : ℕ) * Real.pi) : ℝ) : ℂ) :=
    hg_d2_pi.unique hcos_d2_pi
  rw [ha1_eq]
  calc ‖∑ j : Fin (N + 1), c j * ((-(j : ℝ) ^ 2 * Real.cos ((j : ℕ) * Real.pi) : ℝ) : ℂ)‖
      ≤ ∑ j : Fin (N + 1), ‖c j * ((-(j : ℝ) ^ 2 * Real.cos ((j : ℕ) * Real.pi) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin (N + 1), (if j.1 = 0 then (0 : ℝ) else 2 * M * (N : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg _)]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          have hj_ge1 : 1 ≤ j.1 := by omega
          have hj_leN : (j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
          have h1 : ‖c j‖ ≤ 2 * M := hc_bd j hj_ge1
          have h2 : (j.1 : ℝ) ^ 2 * |Real.cos ((j : ℕ) * Real.pi)| ≤ (N : ℝ) ^ 2 := by
            calc (j.1 : ℝ) ^ 2 * |Real.cos ((j : ℕ) * Real.pi)|
                ≤ (j.1 : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)
              _ = (j.1 : ℝ) ^ 2 := mul_one _
              _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hj_leN 2
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * M * (N : ℝ) ^ 3 := by
        have hrew : (fun j : Fin (N + 1) => if j.1 = 0 then (0 : ℝ) else 2 * M * (N : ℝ) ^ 2) =
            fun j => if j = 0 then (0 : ℝ) else 2 * M * (N : ℝ) ^ 2 := by
          ext j
          by_cases h : j = 0
          · subst h; simp
          · have hne : j.1 ≠ 0 := fun he => h (Fin.ext he)
            simp [h, hne]
        rw [hrew, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun j : Fin (N + 1) => ¬ j = 0).card = N := by
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          omega
        rw [hcard]; ring

/-- Part 3a: Derivative bound on `[0, 1)` via Cauchy Taylor remainder + Chebyshev–Markov. -/
lemma t06_part3_deriv_bound (M₀ : ℝ) (hM₀ : 0 < M₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (ε : ℝ) (ℱ : ℂ → ℂ),
        0 < ε → ε ≤ 1 →
        DifferentiableOn ℂ ℱ (Metric.ball 0 1) →
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ℱ w‖ ≤ M₀ / (1 - ‖w‖)) →
        (∀ u : ℝ, 0 ≤ u → u < 1 → ‖ℱ (u : ℂ)‖ ≤ ε) →
        ∀ z : ℝ, 0 ≤ z → z < 1 →
          ‖deriv ℱ (z : ℂ)‖ ≤
            C₁ * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by
  let L₀ : ℝ := max 0 (Real.log (2 * M₀))
  let K : ℝ := (1 / Real.log 2) * (L₀ + 1) + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := by dsimp [K, L₀]; positivity
  refine ⟨32 * K ^ 3, by positivity, fun ε ℱ hε_pos hε_le hdiff hbd_disk hbd_real z hz0 hz1 => ?_⟩
  have h1z_pos : 0 < 1 - z := by linarith
  have h1z_le1 : 1 - z ≤ 1 := by linarith
  have hε1z_le1 : ε * (1 - z) ≤ 1 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (1 / (ε * (1 - z))) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr hε1z_le1)
  let r : ℝ := (1 - z) / 4
  have hr_pos : 0 < r := by dsimp [r]; linarith
  -- Choose N ≥ 1 so that (2 M₀ / (1 - z)) * (1/2)^N ≤ ε
  let t_val : ℝ := Real.log (max 1 (2 * M₀ / (ε * (1 - z)))) / Real.log 2
  let N : ℕ := Nat.ceil t_val + 1
  have hN_ge1 : 1 ≤ N := by dsimp [N]; omega
  -- Bound (1/2)^N ≤ ε * (1 - z) / (2 * M₀)
  have hhalf_N : (M₀ / (2 * r)) * (1 / 2 : ℝ) ^ N ≤ ε := by
    have ht_nn : 0 ≤ t_val := by
      dsimp [t_val]
      exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2_pos.le
    have hN_ge : t_val ≤ (N : ℝ) := by
      dsimp [N]; push_cast
      linarith [Nat.le_ceil t_val]
    have h2N : max 1 (2 * M₀ / (ε * (1 - z))) ≤ (2 : ℝ) ^ N := by
      have hexp : Real.log (max 1 (2 * M₀ / (ε * (1 - z)))) ≤ (N : ℝ) * Real.log 2 := by
        have h1 := (div_le_iff₀ hlog2_pos).mp hN_ge
        exact h1
      have hpos_m : 0 < max 1 (2 * M₀ / (ε * (1 - z))) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc max 1 (2 * M₀ / (ε * (1 - z)))
          = Real.exp (Real.log (max 1 (2 * M₀ / (ε * (1 - z))))) := (Real.exp_log hpos_m).symm
        _ ≤ Real.exp ((N : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
        _ = (2 : ℝ) ^ N := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have h2N_ge : 2 * M₀ / (ε * (1 - z)) ≤ (2 : ℝ) ^ N := le_trans (le_max_right _ _) h2N
    have hM2r : M₀ / (2 * r) = 2 * M₀ / (1 - z) := by dsimp [r]; field_simp [h1z_pos.ne']; ring
    rw [hM2r, one_div_pow]
    have h1 : (2 * M₀ / (1 - z)) / (2 : ℝ) ^ N ≤ ε := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      have h2 := (div_le_iff₀ (by positivity : 0 < ε * (1 - z))).mp h2N_ge
      rw [div_le_iff₀ h1z_pos]
      nlinarith
    simpa [div_eq_mul_inv] using h1
  -- Bound (N : ℝ) ≤ K * (1 + log(1 / (ε * (1 - z))))
  have hN_le : (N : ℝ) ≤ K * (1 + Real.log (1 / (ε * (1 - z)))) := by
    have hlog_max : Real.log (max 1 (2 * M₀ / (ε * (1 - z)))) ≤
        L₀ + Real.log (1 / (ε * (1 - z))) := by
      rcases le_total 1 (2 * M₀ / (ε * (1 - z))) with h1 | h1
      · rw [max_eq_right h1,
          show 2 * M₀ / (ε * (1 - z)) = (2 * M₀) * (1 / (ε * (1 - z))) by ring,
          Real.log_mul (by positivity) (by positivity)]
        linarith [le_max_right (0 : ℝ) (Real.log (2 * M₀))]
      · rw [max_eq_left h1, Real.log_one]
        have : 0 ≤ L₀ := le_max_left _ _
        linarith
    have ht_le : t_val ≤ (1 / Real.log 2) * (L₀ + Real.log (1 / (ε * (1 - z)))) := by
      dsimp [t_val]
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_left hlog_max (by positivity)
    have hceil : (N : ℝ) ≤ t_val + 2 := by
      dsimp [N]; push_cast
      have h1 : (Nat.ceil t_val : ℝ) < t_val + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2_pos.le)
      linarith
    have hL0_nn : 0 ≤ L₀ := le_max_left _ _
    have hstep : (1 / Real.log 2) * (L₀ + Real.log (1 / (ε * (1 - z)))) + 2 ≤
        K * (1 + Real.log (1 / (ε * (1 - z)))) := by
      dsimp [K]
      have h1 : 0 ≤ (1 / Real.log 2) * L₀ * Real.log (1 / (ε * (1 - z))) := by positivity
      have h2 : 0 ≤ (1 / Real.log 2) := by positivity
      nlinarith
    linarith
  -- Apply complex_taylor_remainder_le on closedBall (z : ℂ) (2 * r) ⊆ ball 0 1
  have hball_sub : Metric.closedBall (z : ℂ) (2 * r) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero] at hw ⊢
    have hz_norm : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz0]
    calc ‖w‖ = ‖(w - (z : ℂ)) + (z : ℂ)‖ := by ring_nf
      _ ≤ ‖w - (z : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * r + z := by linarith
      _ < 1 := by dsimp [r]; linarith
  have hbd_sph : ∀ ζ ∈ Metric.sphere (z : ℂ) (2 * r), ‖ℱ ζ‖ ≤ M₀ / (2 * r) := fun ζ hζ => by
    have hmem := hball_sub (Metric.sphere_subset_closedBall hζ)
    have hnorm : ‖ζ - (z : ℂ)‖ = 2 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hζ_le : ‖ζ‖ ≤ z + 2 * r := by
      have hz_norm : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz0]
      calc ‖ζ‖ = ‖(ζ - (z : ℂ)) + (z : ℂ)‖ := by ring_nf
        _ ≤ ‖ζ - (z : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
        _ = 2 * r + z := by rw [hnorm, hz_norm]
        _ = z + 2 * r := by ring
    have h1ζ : 2 * r ≤ 1 - ‖ζ‖ := by dsimp [r] at hζ_le ⊢; linarith
    refine (hbd_disk ζ hmem).trans ?_
    exact div_le_div_of_nonneg_left hM₀.le (by positivity) h1ζ
  -- Define rescaled Taylor polynomial a k = (iteratedDeriv k ℱ z / k!) * (r / 2)^k
  let a : Fin (N + 1) → ℂ := fun k =>
    (iteratedDeriv k.1 ℱ (z : ℂ) / (Nat.factorial k.1 : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ k.1
  have ha_bd : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ‖∑ k : Fin (N + 1), a k * ((1 + x : ℝ) : ℂ) ^ (k : ℕ)‖ ≤ 2 * ε := fun x hx => by
    let u : ℝ := z + (r / 2) * (1 + x)
    have hu0 : 0 ≤ u := by dsimp [u]; nlinarith [hx.1, hr_pos]
    have hu1 : u < 1 := by dsimp [u, r]; nlinarith [hx.2, h1z_pos]
    have hu_close : ‖(u : ℂ) - (z : ℂ)‖ ≤ r := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff : u - z = (r / 2) * (1 + x) := by dsimp [u]; ring
      rw [hdiff, abs_of_nonneg (by nlinarith [hx.1, hr_pos])]
      nlinarith [hx.2, hr_pos]
    have hrem := complex_taylor_remainder_le hr_pos (by positivity)
      (hdiff.mono hball_sub) hbd_sph N hu_close
    have hsum_eq :
        ∑ k : Fin (N + 1), a k * ((1 + x : ℝ) : ℂ) ^ (k : ℕ) =
          ∑ k ∈ Finset.range (N + 1),
            (iteratedDeriv k ℱ (z : ℂ) / (Nat.factorial k : ℂ)) * ((u : ℂ) - (z : ℂ)) ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [a]
      have huz : (u : ℂ) - (z : ℂ) = ((r / 2 : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) := by
        dsimp [u]; push_cast; ring
      rw [huz, mul_pow]; ring
    rw [hsum_eq]
    have htri := norm_sub_norm_le (ℱ (u : ℂ))
      (∑ k ∈ Finset.range (N + 1),
        (iteratedDeriv k ℱ (z : ℂ) / (Nat.factorial k : ℂ)) * ((u : ℂ) - (z : ℂ)) ^ k)
    have htri2 : ‖∑ k ∈ Finset.range (N + 1),
        (iteratedDeriv k ℱ (z : ℂ) / (Nat.factorial k : ℂ)) * ((u : ℂ) - (z : ℂ)) ^ k‖ ≤
        ‖ℱ (u : ℂ)‖ + ‖ℱ (u : ℂ) - ∑ k ∈ Finset.range (N + 1),
          (iteratedDeriv k ℱ (z : ℂ) / (Nat.factorial k : ℂ)) * ((u : ℂ) - (z : ℂ)) ^ k‖ := by
      have := norm_sub_le (ℱ (u : ℂ)) (ℱ (u : ℂ) - ∑ k ∈ Finset.range (N + 1),
        (iteratedDeriv k ℱ (z : ℂ) / (Nat.factorial k : ℂ)) * ((u : ℂ) - (z : ℂ)) ^ k)
      simpa using this
    linarith [hbd_real u hu0 hu1, hrem, hhalf_N]
  have hmarkov := poly_markov_at_neg_one N hN_ge1 a (2 * ε) (by positivity) ha_bd
  have ha1_norm : ‖a ⟨1, by omega⟩‖ = (r / 2) * ‖deriv ℱ (z : ℂ)‖ := by
    have hval1 : (⟨1, by omega⟩ : Fin (N + 1)).1 = 1 := rfl
    change ‖(iteratedDeriv 1 ℱ (z : ℂ) / (Nat.factorial 1 : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ 1‖ = _
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    ring
  rw [ha1_norm] at hmarkov
  have hder_N : ‖deriv ℱ (z : ℂ)‖ ≤ 32 * (ε / (1 - z)) * (N : ℝ) ^ 3 := by
    have hr2 : r / 2 = (1 - z) / 8 := by dsimp [r]; ring
    rw [hr2] at hmarkov
    have h1 : (1 - z) * ‖deriv ℱ (z : ℂ)‖ ≤ 32 * ε * (N : ℝ) ^ 3 := by linarith
    have h2 : ‖deriv ℱ (z : ℂ)‖ ≤ (32 * ε * (N : ℝ) ^ 3) / (1 - z) :=
      (le_div_iff₀ h1z_pos).mpr (by linarith)
    calc ‖deriv ℱ (z : ℂ)‖ ≤ (32 * ε * (N : ℝ) ^ 3) / (1 - z) := h2
      _ = 32 * (ε / (1 - z)) * (N : ℝ) ^ 3 := by ring
  calc ‖deriv ℱ (z : ℂ)‖
      ≤ 32 * (ε / (1 - z)) * (N : ℝ) ^ 3 := hder_N
    _ ≤ 32 * (ε / (1 - z)) * (K * (1 + Real.log (1 / (ε * (1 - z))))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 3) (by positivity)
    _ = (32 * K ^ 3) * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by ring

/-- Part 3 full statement: derivative bound + quadratic fugacity upgrade for `ℰ(w) = w ℱ(w)`. -/
lemma t06_part3_cauchy_chebyshev (M₀ : ℝ) (hM₀ : 0 < M₀) :
    ∃ C_cc : ℝ, 0 < C_cc ∧
      ∀ (ε : ℝ) (ℱ : ℂ → ℂ),
        0 < ε → ε ≤ 1 →
        DifferentiableOn ℂ ℱ (Metric.ball 0 1) →
        ℱ 0 = 0 →
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ℱ w‖ ≤ M₀ / (1 - ‖w‖)) →
        (∀ u : ℝ, 0 ≤ u → u < 1 → ‖ℱ (u : ℂ)‖ ≤ ε) →
        ∀ z : ℝ, 0 ≤ z → z < 1 →
          let ℰ : ℂ → ℂ := fun w => w * ℱ w
          ‖deriv ℱ (z : ℂ)‖ ≤
            C_cc * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 ∧
          ‖ℰ (z : ℂ)‖ ≤
            C_cc * z ^ 2 * ε * (1 + Real.log (1 / ε)) ^ 3 ∧
          ‖deriv ℰ (z : ℂ)‖ ≤
            C_cc * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by
  rcases t06_part3_deriv_bound M₀ hM₀ with ⟨C₁, hC₁_pos, hder⟩
  -- For u ∈ [0, 1/2], 1 - u ≥ 1/2, so 1 + log(1/(ε(1-u))) ≤ (1 + log 2) * (1 + log(1/ε))!
  let C₂ : ℝ := 2 * C₁ * (1 + Real.log 2) ^ 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  let C_cc : ℝ := C₁ + max 2 C₂
  have hC_cc_pos : 0 < C_cc := by
    dsimp [C_cc]; have : (2 : ℝ) ≤ max 2 C₂ := le_max_left _ _; linarith
  refine ⟨C_cc, hC_cc_pos, fun ε ℱ hε_pos hε_le hdiff hF0 hbd_disk hbd_real z hz0 hz1 => ?_⟩
  have h1z_pos : 0 < 1 - z := by linarith
  have h1z_le1 : 1 - z ≤ 1 := by linarith
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le)
  have hlogεz_ge : Real.log (1 / ε) ≤ Real.log (1 / (ε * (1 - z))) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  have hlogεz_nn : 0 ≤ Real.log (1 / (ε * (1 - z))) := le_trans hlogε_nn hlogεz_ge
  have h1log_ge1 : 1 ≤ (1 + Real.log (1 / ε)) ^ 3 := one_le_pow₀ (by linarith)
  have h1logz_ge1 : 1 ≤ (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := one_le_pow₀ (by linarith)
  -- Bound 1: ‖deriv ℱ z‖
  have hB1_C1 : ‖deriv ℱ (z : ℂ)‖ ≤
      C₁ * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 :=
    hder ε ℱ hε_pos hε_le hdiff hbd_disk hbd_real z hz0 hz1
  have hB1 : ‖deriv ℱ (z : ℂ)‖ ≤
      C_cc * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by
    refine hB1_C1.trans ?_
    have hC1_le : C₁ ≤ C_cc := by dsimp [C_cc]; linarith [le_max_left (2 : ℝ) C₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le (by positivity)) (by positivity)
  -- Key linear-in-z bound on ‖ℱ z‖ for all z ∈ [0, 1):
  --   if z ≥ 1/2: ‖ℱ z‖ ≤ ε ≤ 2 * z * ε ≤ max 2 C₂ * z * ε * (1 + log(1/ε))^3
  --   if z < 1/2: MVT on [0, z] using hder gives ‖ℱ z‖ ≤ C₂ * z * ε * (1 + log(1/ε))^3
  have hF_lin : ‖ℱ (z : ℂ)‖ ≤ max 2 C₂ * z * ε * (1 + Real.log (1 / ε)) ^ 3 := by
    by_cases hz_half : 1 / 2 ≤ z
    · have h1 := hbd_real z hz0 hz1
      calc ‖ℱ (z : ℂ)‖ ≤ ε := h1
        _ ≤ 2 * z * ε := by nlinarith
        _ ≤ 2 * z * ε * (1 + Real.log (1 / ε)) ^ 3 :=
            le_mul_of_one_le_right (by positivity) h1log_ge1
        _ ≤ max 2 C₂ * z * ε * (1 + Real.log (1 / ε)) ^ 3 := by
            gcongr; exact le_max_left _ _
    · push Not at hz_half
      -- Apply MVT to t ↦ ℱ (t : ℂ) on [0, z]
      have hdiff_real : ∀ u ∈ Set.Icc (0 : ℝ) z,
          HasDerivAt (fun t : ℝ => ℱ (t : ℂ)) (deriv ℱ (u : ℂ)) u := fun u hu => by
        have hu_ball : (u : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]
          linarith [hu.2]
        exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hu_ball)).hasDerivAt.comp_ofReal
      have hder_bd_Icc : ∀ u ∈ Set.Icc (0 : ℝ) z,
          ‖deriv ℱ (u : ℂ)‖ ≤ C₂ * ε * (1 + Real.log (1 / ε)) ^ 3 := fun u hu => by
        have hu1 : u < 1 := by linarith [hu.2]
        have h1u : 1 / 2 ≤ 1 - u := by linarith [hu.2]
        have h1 := hder ε ℱ hε_pos hε_le hdiff hbd_disk hbd_real u hu.1 hu1
        have hε_div : ε / (1 - u) ≤ 2 * ε := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
        have hlog_u : 1 + Real.log (1 / (ε * (1 - u))) ≤ (1 + Real.log 2) * (1 + Real.log (1 / ε)) := by
          have hle : 1 / (ε * (1 - u)) ≤ 2 * (1 / ε) := by
            rw [show 2 * (1 / ε) = 2 / ε by ring, div_le_div_iff₀ (by positivity) hε_pos]
            nlinarith
          have hlog_le : Real.log (1 / (ε * (1 - u))) ≤ Real.log 2 + Real.log (1 / ε) := by
            calc Real.log (1 / (ε * (1 - u)))
                ≤ Real.log (2 * (1 / ε)) := Real.log_le_log (by positivity) hle
              _ = Real.log 2 + Real.log (1 / ε) := Real.log_mul (by norm_num) (by positivity)
          nlinarith
        have hlog_u_nn : 0 ≤ 1 + Real.log (1 / (ε * (1 - u))) := by
          have : 0 ≤ Real.log (1 / (ε * (1 - u))) :=
            Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith [hu.1, hu.2]))
          linarith
        calc ‖deriv ℱ (u : ℂ)‖
            ≤ C₁ * (ε / (1 - u)) * (1 + Real.log (1 / (ε * (1 - u)))) ^ 3 := h1
          _ ≤ C₁ * (2 * ε) * ((1 + Real.log 2) * (1 + Real.log (1 / ε))) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hε_div hC₁_pos.le)
                (pow_le_pow_left₀ hlog_u_nn hlog_u 3) (pow_nonneg hlog_u_nn 3) (by positivity)
          _ = C₂ * ε * (1 + Real.log (1 / ε)) ^ 3 := by dsimp [C₂]; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ => ℱ (t : ℂ)) (f' := fun u : ℝ => deriv ℱ (u : ℂ))
        (s := Set.Icc 0 z) (C := C₂ * ε * (1 + Real.log (1 / ε)) ^ 3)
        (fun u hu => (hdiff_real u hu).hasDerivWithinAt) hder_bd_Icc
        (convex_Icc 0 z) ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩
      simp only [Complex.ofReal_zero, hF0, sub_zero, Real.norm_of_nonneg hz0] at hmvt
      calc ‖ℱ (z : ℂ)‖
          ≤ C₂ * ε * (1 + Real.log (1 / ε)) ^ 3 * z := hmvt
        _ = C₂ * z * ε * (1 + Real.log (1 / ε)) ^ 3 := by ring
        _ ≤ max 2 C₂ * z * ε * (1 + Real.log (1 / ε)) ^ 3 := by
            gcongr; exact le_max_right _ _
  -- Bound 2: ‖ℰ z‖ = z * ‖ℱ z‖
  have hB2 : ‖(z : ℂ) * ℱ (z : ℂ)‖ ≤ C_cc * z ^ 2 * ε * (1 + Real.log (1 / ε)) ^ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz0]
    calc z * ‖ℱ (z : ℂ)‖
        ≤ z * (max 2 C₂ * z * ε * (1 + Real.log (1 / ε)) ^ 3) :=
          mul_le_mul_of_nonneg_left hF_lin hz0
      _ = max 2 C₂ * z ^ 2 * ε * (1 + Real.log (1 / ε)) ^ 3 := by ring
      _ ≤ C_cc * z ^ 2 * ε * (1 + Real.log (1 / ε)) ^ 3 := by
          gcongr; dsimp [C_cc]; linarith
  -- Bound 3: ‖deriv ℰ z‖ = ‖ℱ z + z * deriv ℱ z‖
  have hB3 : ‖deriv (fun w : ℂ => w * ℱ w) (z : ℂ)‖ ≤
      C_cc * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by
    have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz0]
      exact hz1
    have hFz_diff : HasDerivAt ℱ (deriv ℱ (z : ℂ)) (z : ℂ) :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hE_deriv : HasDerivAt (fun w : ℂ => w * ℱ w) (1 * ℱ (z : ℂ) + (z : ℂ) * deriv ℱ (z : ℂ)) (z : ℂ) :=
      (hasDerivAt_id (z : ℂ)).mul hFz_diff
    rw [hE_deriv.deriv, one_mul]
    have ht1 : ‖ℱ (z : ℂ)‖ ≤
        max 2 C₂ * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by
      have hdiv_ge : z * ε ≤ z * ε / (1 - z) :=
        le_div_iff₀ h1z_pos |>.mpr (by nlinarith [mul_nonneg hz0 hε_pos.le])
      have hlog_pow : (1 + Real.log (1 / ε)) ^ 3 ≤ (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      calc ‖ℱ (z : ℂ)‖
          ≤ max 2 C₂ * (z * ε) * (1 + Real.log (1 / ε)) ^ 3 := by linarith
        _ ≤ max 2 C₂ * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv_ge (by positivity)) hlog_pow (by positivity)
              (by positivity)
    have ht2 : ‖(z : ℂ) * deriv ℱ (z : ℂ)‖ ≤
        C₁ * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz0]
      calc z * ‖deriv ℱ (z : ℂ)‖
          ≤ z * (C₁ * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3) :=
            mul_le_mul_of_nonneg_left hB1_C1 hz0
        _ = C₁ * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by ring
    calc ‖ℱ (z : ℂ) + (z : ℂ) * deriv ℱ (z : ℂ)‖
        ≤ ‖ℱ (z : ℂ)‖ + ‖(z : ℂ) * deriv ℱ (z : ℂ)‖ := norm_add_le _ _
      _ ≤ max 2 C₂ * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 +
          C₁ * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := add_le_add ht1 ht2
      _ = C_cc * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 := by dsimp [C_cc]; ring
  exact ⟨hB1, hB2, hB3⟩

/-! ### Main Target 06 Theorem (Exact Frozen Signature) -/

theorem t06_lee_yang_cauchy_chebyshev_and_quadratic_fugacity :
    (∀ (ℓ V : ℕ) (P : Polynomial ℂ) (z : ℂ),
      0 < V → P ≠ 0 → P.natDegree ≤ ℓ * V →
      (∀ w : ℂ, P.IsRoot w → 1 ≤ ‖w‖) → ‖z‖ < 1 →
      P.eval z ≠ 0 ∧
      ‖P.derivative.eval z / ((V : ℂ) * P.eval z)‖ ≤ (ℓ : ℝ) / (1 - ‖z‖)) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d),
      (∀ (L : ℕ), 2 * C.range < L → ∀ (k : Fin d → Fin L),
        oneMagnonOp C L (torusPlaneWave L k) =
          fun x =>
            (C.dispersion (fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) : ℂ) *
              torusPlaneWave L k x) ∧
      (∀ β : ℝ, 0 < β →
        Tendsto
          (fun L : ℕ =>
            ((L : ℝ) ^ d)⁻¹ *
              ∑ k : Fin d → Fin L,
                Real.exp (-β * C.dispersion (fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ))))
          atTop (nhds (C.heatKernelOrigin β)))) ∧
    (∀ M₀ : ℝ, 0 < M₀ →
      ∃ C_cc : ℝ, 0 < C_cc ∧
        ∀ (ε : ℝ) (ℱ : ℂ → ℂ),
          0 < ε → ε ≤ 1 →
          DifferentiableOn ℂ ℱ (Metric.ball 0 1) →
          ℱ 0 = 0 →
          (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ℱ w‖ ≤ M₀ / (1 - ‖w‖)) →
          (∀ u : ℝ, 0 ≤ u → u < 1 → ‖ℱ (u : ℂ)‖ ≤ ε) →
          ∀ z : ℝ, 0 ≤ z → z < 1 →
            let ℰ : ℂ → ℂ := fun w => w * ℱ w
            ‖deriv ℱ (z : ℂ)‖ ≤
              C_cc * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 ∧
            ‖ℰ (z : ℂ)‖ ≤
              C_cc * z ^ 2 * ε * (1 + Real.log (1 / ε)) ^ 3 ∧
            ‖deriv ℰ (z : ℂ)‖ ≤
              C_cc * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3) :=
  ⟨t06_part1_poly_logderiv,
   fun _ C => ⟨t06_part2a_plane_wave C, t06_part2b_riemann_sum C⟩,
   t06_part3_cauchy_chebyshev⟩

end HeisenbergFerromagnet
