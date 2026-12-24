-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Kernel

@[expose] public section

/-!
# The sources of one block against a test function

The sources of a block consist of a mass `mass α` near each exposed strand `α` and a diffuse mass `r`.
On a slice with the charge bound and with a bound for the oscillation of `Y` near the strands, the
pairing with a test function `Y` costs the Dirichlet form of `Y` times the squares of the masses, the
energy of the net masses and the energy of the diffuse part.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson

variable {d : ℕ} {V : Type} [Fintype V]

/-- The kernel at two points that are moved by at most `D` each. -/
theorem kern_move (hd : 2 ≤ d) {u v u' v' : Fin d → ℤ} {D : ℝ} (hu : ‖u' - u‖ ≤ D)
    (hv : ‖v' - v‖ ≤ D) : kern u' v' ≤ (1 + 2 * D) ^ ((d : ℝ) - 2) * kern u v := by
  simp only [kern]
  have hD : 0 ≤ D := le_trans (norm_nonneg _) hu
  have htri : ‖u - v‖ ≤ ‖u' - v'‖ + 2 * D := by
    have heq : u - v = (u - u') + ((u' - v') + (v' - v)) := by abel
    have h1 : ‖u - u'‖ = ‖u' - u‖ := norm_sub_rev u u'
    have h2 : ‖u - v‖ ≤ ‖u - u'‖ + ‖(u' - v') + (v' - v)‖ := by
      rw [heq]; exact norm_add_le _ _
    have h3 : ‖(u' - v') + (v' - v)‖ ≤ ‖u' - v'‖ + ‖v' - v‖ := norm_add_le _ _
    linarith
  have hA_nn : 0 ≤ ‖u' - v'‖ := norm_nonneg _
  have hB_nn : 0 ≤ ‖u - v‖ := norm_nonneg _
  have he_eq : (2 : ℝ) - (d : ℝ) = -((d : ℝ) - 2) := by ring
  rw [he_eq]
  set A : ℝ := 1 + ‖u' - v'‖
  set B : ℝ := 1 + ‖u - v‖
  set c : ℝ := 1 + 2 * D
  set e : ℝ := (d : ℝ) - 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hBA : B ≤ c * A := by dsimp [A, B, c]; nlinarith
  have hpow : B ^ e ≤ c ^ e * A ^ e := by
    calc B ^ e ≤ (c * A) ^ e := Real.rpow_le_rpow (le_of_lt hB) hBA he
      _ = c ^ e * A ^ e := Real.mul_rpow (le_of_lt hc) (le_of_lt hA)
  rw [Real.rpow_neg (le_of_lt hA), Real.rpow_neg (le_of_lt hB)]
  have hAe : 0 < A ^ e := Real.rpow_pos_of_pos hA e
  have hBe : 0 < B ^ e := Real.rpow_pos_of_pos hB e
  have h1 : (A ^ e)⁻¹ * (A ^ e * B ^ e) = B ^ e := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hAe), one_mul]
  have h2 : c ^ e * (B ^ e)⁻¹ * (A ^ e * B ^ e) = c ^ e * A ^ e := by
    calc c ^ e * (B ^ e)⁻¹ * (A ^ e * B ^ e)
        = c ^ e * A ^ e * ((B ^ e)⁻¹ * B ^ e) := by ring
      _ = c ^ e * A ^ e * 1 := by rw [inv_mul_cancel₀ (ne_of_gt hBe)]
      _ = c ^ e * A ^ e := by ring
  exact le_of_mul_le_mul_right (by rw [h1, h2]; exact hpow) (mul_pos hAe hBe)

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have h1 : ∀ i j, (f i * g j - f j * g i) ^ 2 =
        f i ^ 2 * g j ^ 2 + g i ^ 2 * f j ^ 2 - (2 * (f i * g i)) * (f j * g j) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma pairing_decomp (site : V → Fin d → ℤ) (free : Set V) (O : Finset V) (M : ℝ)
    (near : V → V) (mass : V → V → ℝ) (r Y : V → ℝ) :
    ∑ x, (∑ α ∈ O, mass α x + r x) * Y x =
      (∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
      (∑ α ∈ O, (∑ x, mass α x) * Y (near α)) +
      (∑ x, (if x ∈ free then r x else 0) * Y x) +
      (∑ α ∈ O, ∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0) +
      (∑ x, if x ∈ free then 0 else r x * Y x) := by
  have h1 : ∑ x, (∑ α ∈ O, mass α x + r x) * Y x =
      (∑ α ∈ O, ∑ x, mass α x * Y x) + ∑ x, r x * Y x := by
    calc ∑ x, (∑ α ∈ O, mass α x + r x) * Y x
        = ∑ x, ((∑ α ∈ O, mass α x) * Y x + r x * Y x) :=
          Finset.sum_congr rfl fun x _ => add_mul _ _ _
      _ = (∑ x, (∑ α ∈ O, mass α x) * Y x) + ∑ x, r x * Y x := Finset.sum_add_distrib
      _ = (∑ x, ∑ α ∈ O, mass α x * Y x) + ∑ x, r x * Y x := by
          congr 1; exact Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
      _ = (∑ α ∈ O, ∑ x, mass α x * Y x) + ∑ x, r x * Y x := by
          rw [Finset.sum_comm]
  have h2 : ∀ α, ∑ x, mass α x * Y x =
      (∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
      (∑ x, mass α x) * Y (near α) +
      (∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0) := by
    intro α
    rw [Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hM : ‖site x - site α‖ ≤ M
    · have hnot : ¬ M < ‖site x - site α‖ := not_lt.mpr hM
      rw [if_pos hM, if_neg hnot]; ring
    · have hlt : M < ‖site x - site α‖ := lt_of_not_ge hM
      rw [if_neg hM, if_pos hlt]; ring
  have h3 : ∑ α ∈ O, ∑ x, mass α x * Y x =
      (∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
      (∑ α ∈ O, (∑ x, mass α x) * Y (near α)) +
      (∑ α ∈ O, ∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0) := by
    calc ∑ α ∈ O, ∑ x, mass α x * Y x
        = ∑ α ∈ O, ((∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
            (∑ x, mass α x) * Y (near α) +
            (∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0)) :=
          Finset.sum_congr rfl fun α _ => h2 α
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h4 : ∑ x, r x * Y x =
      (∑ x, (if x ∈ free then r x else 0) * Y x) + (∑ x, if x ∈ free then 0 else r x * Y x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ free <;> simp [hx]
  rw [h1, h3, h4]
  ring

private lemma far_part_bound (site : V → Fin d → ℤ) (O : Finset V) (M : ℝ) (near : V → V)
    (mass : V → V → ℝ) (tail : V → ℝ)
    (htail : ∀ α ∈ O, (∑ x, if M < ‖site x - site α‖ then |mass α x| else 0) ≤ tail α)
    (Y : V → ℝ) (hY : ∀ i, |Y i| ≤ 1) :
    |∑ α ∈ O, ∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0| ≤
      ∑ α ∈ O, 2 * tail α := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun α hα => ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hstep : ∑ x, |if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0| ≤
      ∑ x, 2 * (if M < ‖site x - site α‖ then |mass α x| else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hlt : M < ‖site x - site α‖
    · rw [if_pos hlt, if_pos hlt, abs_mul]
      have hdiff : |Y x - Y (near α)| ≤ 2 := by
        have hx := abs_le.mp (hY x)
        have hn := abs_le.mp (hY (near α))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (mass α x)]
    · rw [if_neg hlt, if_neg hlt, abs_zero, mul_zero]
  refine le_trans hstep ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (htail α hα) (by norm_num)

private lemma off_free_bound (free : Set V) (r : V → ℝ) {rt : ℝ}
    (hrt : (∑ x, if x ∈ free then 0 else |r x|) ≤ rt)
    (Y : V → ℝ) (hY : ∀ i, |Y i| ≤ 1) :
    |∑ x, if x ∈ free then 0 else r x * Y x| ≤ rt := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) hrt
  by_cases hx : x ∈ free
  · rw [if_pos hx, if_pos hx, abs_zero]
  · rw [if_neg hx, if_neg hx, abs_mul]
    have hy := hY x
    nlinarith [abs_nonneg (r x)]

private lemma near_part_bound (site : V → Fin d → ℤ) (I free : Set V) (form : (V → ℝ) → ℝ)
    {KP : ℝ} (O : Finset V) {M D : ℝ} (hDM : D ≤ M)
    (hosc : ∀ s t : V → V, (∀ α ∈ O, s α ∈ free ∧ t α ∈ free ∧ ‖site (s α) - site α‖ ≤ M ∧
      ‖site (t α) - site α‖ ≤ M) → ∀ Y : V → ℝ, (∀ i, i ∉ I → Y i = 0) →
        ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤ KP * form Y)
    (near : V → V) (hnear : ∀ α ∈ O, near α ∈ free ∧ ‖site (near α) - site α‖ ≤ D)
    (mass : V → V → ℝ) (TV : V → ℝ)
    (hfree : ∀ α ∈ O, ∀ x, mass α x ≠ 0 → ‖site x - site α‖ ≤ M → x ∈ free)
    (hTV : ∀ α ∈ O, ∑ x, |mass α x| ≤ TV α)
    (Y : V → ℝ) (hYI : ∀ i, i ∉ I → Y i = 0) :
    ∃ E1 : ℝ, 0 ≤ E1 ∧
      |∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0| ≤ E1 ∧
      E1 ^ 2 ≤ form Y * (KP * ∑ α ∈ O, TV α ^ 2) := by
  let nearSet : V → Finset V := fun α =>
    Finset.univ.filter (fun x => mass α x ≠ 0 ∧ ‖site x - site α‖ ≤ M)
  let s : V → V := fun α =>
    if h : (nearSet α).Nonempty then
      (Finset.exists_max_image (nearSet α) (fun x => |Y x - Y (near α)|) h).choose
    else near α
  have hs_mem : ∀ α ∈ O, s α ∈ free ∧ ‖site (s α) - site α‖ ≤ M := by
    intro α hα
    by_cases h : (nearSet α).Nonempty
    · have hspec :=
        (Finset.exists_max_image (nearSet α) (fun x => |Y x - Y (near α)|) h).choose_spec
      have hchoose : s α =
          (Finset.exists_max_image (nearSet α) (fun x => |Y x - Y (near α)|) h).choose :=
        dif_pos h
      rw [hchoose]
      have hmem := hspec.1
      dsimp only [nearSet] at hmem
      rw [Finset.mem_filter] at hmem
      exact ⟨hfree α hα _ hmem.2.1 hmem.2.2, hmem.2.2⟩
    · have hchoose : s α = near α := dif_neg h
      rw [hchoose]
      exact ⟨(hnear α hα).1, le_trans (hnear α hα).2 hDM⟩
  have hs_max : ∀ α x, mass α x ≠ 0 → ‖site x - site α‖ ≤ M →
      |Y x - Y (near α)| ≤ |Y (s α) - Y (near α)| := by
    intro α x hmx hM
    have hxmem : x ∈ nearSet α := by
      dsimp only [nearSet]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, hmx, hM⟩
    have h : (nearSet α).Nonempty := ⟨x, hxmem⟩
    have hchoose : s α =
        (Finset.exists_max_image (nearSet α) (fun x => |Y x - Y (near α)|) h).choose :=
      dif_pos h
    rw [hchoose]
    exact (Finset.exists_max_image (nearSet α) (fun x => |Y x - Y (near α)|) h).choose_spec.2
      x hxmem
  let E1 : ℝ := ∑ α ∈ O, TV α * |Y (s α) - Y (near α)|
  have hTV_nn : ∀ α ∈ O, 0 ≤ TV α := fun α hα =>
    le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hTV α hα)
  have hE1_nn : 0 ≤ E1 :=
    Finset.sum_nonneg fun α hα => mul_nonneg (hTV_nn α hα) (abs_nonneg _)
  have hE1_le :
      |∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0| ≤ E1 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun α hα => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hinner : ∑ x, |if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0| ≤
        ∑ x, |mass α x| * |Y (s α) - Y (near α)| := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hM : ‖site x - site α‖ ≤ M
      · rw [if_pos hM, abs_mul]
        by_cases hmx : mass α x = 0
        · rw [hmx, abs_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hs_max α x hmx hM) (abs_nonneg _)
      · rw [if_neg hM, abs_zero]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    refine le_trans hinner ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hTV α hα) (abs_nonneg _)
  have hosc_app : ∑ α ∈ O, (Y (s α) - Y (near α)) ^ 2 ≤ KP * form Y := by
    refine hosc s near ?_ Y hYI
    intro α hα
    exact ⟨(hs_mem α hα).1, (hnear α hα).1, (hs_mem α hα).2, le_trans (hnear α hα).2 hDM⟩
  have hE1_sq : E1 ^ 2 ≤ form Y * (KP * ∑ α ∈ O, TV α ^ 2) := by
    calc E1 ^ 2
        ≤ (∑ α ∈ O, TV α ^ 2) * (∑ α ∈ O, |Y (s α) - Y (near α)| ^ 2) :=
          finset_cauchy_schwarz O TV (fun α => |Y (s α) - Y (near α)|)
      _ = (∑ α ∈ O, TV α ^ 2) * (∑ α ∈ O, (Y (s α) - Y (near α)) ^ 2) := by
          simp_rw [sq_abs]
      _ ≤ (∑ α ∈ O, TV α ^ 2) * (KP * form Y) :=
          mul_le_mul_of_nonneg_left hosc_app (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = form Y * (KP * ∑ α ∈ O, TV α ^ 2) := by ring
  exact ⟨E1, hE1_nn, hE1_le, hE1_sq⟩

private lemma net_part_bound (hd : 2 ≤ d) (site : V → Fin d → ℤ) (I free : Set V)
    (form : (V → ℝ) → ℝ) (hform : ∀ Y, 0 ≤ form Y) {KC : ℝ} (hKC : 0 ≤ KC)
    (hC : ChargeBound site I free form KC) (O : Finset V) {D : ℝ}
    (near : V → V) (hnear : ∀ α ∈ O, near α ∈ free ∧ ‖site (near α) - site α‖ ≤ D)
    (mass : V → V → ℝ) (net : V → ℝ)
    (hnet : ∀ α ∈ O, |∑ x, mass α x| ≤ net α)
    (Y : V → ℝ) (hYI : ∀ i, i ∉ I → Y i = 0) :
    |∑ α ∈ O, (∑ x, mass α x) * Y (near α)| ^ 2 ≤
      form Y * (KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
        ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α')) := by
  let q : V → ℝ := fun α => ∑ x, mass α x
  let Q : V → ℝ := fun v => ∑ α ∈ O.filter (fun α => near α = v), q α
  have hsumQ : ∑ v, Q v * Y v = ∑ α ∈ O, q α * Y (near α) := by
    calc ∑ v, Q v * Y v
        = ∑ v, ∑ α ∈ O.filter (fun α => near α = v), q α * Y v :=
          Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      _ = ∑ v, ∑ α ∈ O.filter (fun α => near α = v), q α * Y (near α) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun α hα => ?_
          rw [(Finset.mem_filter.mp hα).2]
      _ = ∑ α ∈ O, q α * Y (near α) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hQfree : ∀ v, Q v ≠ 0 → v ∈ free := by
    intro v hv
    by_contra hvf
    apply hv
    dsimp only [Q]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [Finset.mem_filter] at hα
    rw [← hα.2] at hvf
    exact absurd (hnear α hα.1).1 hvf
  have hcharge : |∑ α ∈ O, q α * Y (near α)| ^ 2 ≤
      KC * form Y * ∑ v, ∑ v', |Q v| * |Q v'| * kern (site v) (site v') := by
    rw [sq_abs, ← hsumQ]
    exact hC Q Y hQfree hYI
  have hQabs : ∀ v, |Q v| ≤ ∑ α ∈ O.filter (fun α => near α = v), |q α| :=
    fun v => Finset.abs_sum_le_sum_abs _ _
  have hstep1 : ∑ v, ∑ v', |Q v| * |Q v'| * kern (site v) (site v') ≤
      ∑ v, ∑ v', (∑ α ∈ O.filter (fun α => near α = v), |q α|) *
        (∑ α' ∈ O.filter (fun α' => near α' = v'), |q α'|) * kern (site v) (site v') := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (kern_pos _ _))
    exact mul_le_mul (hQabs v) (hQabs v') (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcollapse :
      ∑ v, ∑ v', (∑ α ∈ O.filter (fun α => near α = v), |q α|) *
        (∑ α' ∈ O.filter (fun α' => near α' = v'), |q α'|) * kern (site v) (site v') =
      ∑ α ∈ O, ∑ α' ∈ O, |q α| * |q α'| * kern (site (near α)) (site (near α')) := by
    have hinner : ∀ v v',
        (∑ α ∈ O.filter (fun α => near α = v), |q α|) *
          (∑ α' ∈ O.filter (fun α' => near α' = v'), |q α'|) * kern (site v) (site v') =
        ∑ α ∈ O.filter (fun α => near α = v), ∑ α' ∈ O.filter (fun α' => near α' = v'),
          |q α| * |q α'| * kern (site (near α)) (site (near α')) := by
      intro v v'
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α' hα' => ?_
      rw [(Finset.mem_filter.mp hα).2, (Finset.mem_filter.mp hα').2]
    calc ∑ v, ∑ v', (∑ α ∈ O.filter (fun α => near α = v), |q α|) *
            (∑ α' ∈ O.filter (fun α' => near α' = v'), |q α'|) * kern (site v) (site v')
        = ∑ v, ∑ v', ∑ α ∈ O.filter (fun α => near α = v),
            ∑ α' ∈ O.filter (fun α' => near α' = v'),
              |q α| * |q α'| * kern (site (near α)) (site (near α')) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => hinner v v'
      _ = ∑ v, ∑ α ∈ O.filter (fun α => near α = v),
            ∑ v', ∑ α' ∈ O.filter (fun α' => near α' = v'),
              |q α| * |q α'| * kern (site (near α)) (site (near α')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v, ∑ α ∈ O.filter (fun α => near α = v),
            ∑ α' ∈ O, |q α| * |q α'| * kern (site (near α)) (site (near α')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ α ∈ O, ∑ α' ∈ O, |q α| * |q α'| * kern (site (near α)) (site (near α')) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hstep2 : ∑ α ∈ O, ∑ α' ∈ O, |q α| * |q α'| * kern (site (near α)) (site (near α')) ≤
      (1 + 2 * D) ^ ((d : ℝ) - 2) *
        ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α' hα' => ?_
    have hnetα : 0 ≤ net α := le_trans (abs_nonneg _) (hnet α hα)
    have hnetα' : 0 ≤ net α' := le_trans (abs_nonneg _) (hnet α' hα')
    have hkm : kern (site (near α)) (site (near α')) ≤
        (1 + 2 * D) ^ ((d : ℝ) - 2) * kern (site α) (site α') :=
      kern_move hd (hnear α hα).2 (hnear α' hα').2
    have hmul_q : |q α| * |q α'| ≤ net α * net α' :=
      mul_le_mul (hnet α hα) (hnet α' hα') (abs_nonneg _) hnetα
    calc |q α| * |q α'| * kern (site (near α)) (site (near α'))
        ≤ net α * net α' * ((1 + 2 * D) ^ ((d : ℝ) - 2) * kern (site α) (site α')) :=
          mul_le_mul hmul_q hkm (le_of_lt (kern_pos _ _)) (mul_nonneg hnetα hnetα')
      _ = (1 + 2 * D) ^ ((d : ℝ) - 2) * (net α * net α' * kern (site α) (site α')) := by ring
  calc |∑ α ∈ O, q α * Y (near α)| ^ 2
      ≤ KC * form Y * ∑ v, ∑ v', |Q v| * |Q v'| * kern (site v) (site v') := hcharge
    _ ≤ KC * form Y * ((1 + 2 * D) ^ ((d : ℝ) - 2) *
          ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α')) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKC (hform Y))
        exact le_trans hstep1 (by rw [hcollapse]; exact hstep2)
    _ = form Y * (KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
          ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α')) := by ring

private lemma diffuse_part_bound (site : V → Fin d → ℤ) (I free : Set V)
    (form : (V → ℝ) → ℝ) (hform : ∀ Y, 0 ≤ form Y) {KC : ℝ} (hKC : 0 ≤ KC)
    (hC : ChargeBound site I free form KC)
    (r : V → ℝ) {r₁ rk : ℝ} (hr₁ : ∑ x, |r x| ≤ r₁)
    (hrk : ∀ x, (∑ x', (if x' ∈ free then |r x'| else 0) * kern (site x) (site x')) ≤ rk)
    (hrk0 : 0 ≤ rk)
    (Y : V → ℝ) (hYI : ∀ i, i ∉ I → Y i = 0) :
    |∑ x, (if x ∈ free then r x else 0) * Y x| ^ 2 ≤ form Y * (KC * (r₁ * rk)) := by
  let r' : V → ℝ := fun x => if x ∈ free then r x else 0
  have hr'free : ∀ x, r' x ≠ 0 → x ∈ free := by
    intro x hx
    by_contra hxf
    apply hx
    exact if_neg hxf
  have hr'abs : ∀ x, |r' x| = if x ∈ free then |r x| else 0 := by
    intro x
    dsimp only [r']
    by_cases hx : x ∈ free
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, abs_zero]
  have hcharge : |∑ x, r' x * Y x| ^ 2 ≤
      KC * form Y * ∑ x, ∑ x', |r' x| * |r' x'| * kern (site x) (site x') := by
    rw [sq_abs]
    exact hC r' Y hr'free hYI
  have hsum : ∑ x, ∑ x', |r' x| * |r' x'| * kern (site x) (site x') ≤ r₁ * rk := by
    calc ∑ x, ∑ x', |r' x| * |r' x'| * kern (site x) (site x')
        = ∑ x, ∑ x', |r' x| * ((if x' ∈ free then |r x'| else 0) * kern (site x) (site x')) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [hr'abs x', mul_assoc]
      _ = ∑ x, |r' x| * ∑ x', (if x' ∈ free then |r x'| else 0) * kern (site x) (site x') :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x, |r' x| * rk :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrk x) (abs_nonneg _)
      _ = (∑ x, |r' x|) * rk := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ x, |r x|) * rk := by
          refine mul_le_mul_of_nonneg_right ?_ hrk0
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hr'abs x]
          by_cases hx : x ∈ free
          · rw [if_pos hx]
          · rw [if_neg hx]; exact abs_nonneg _
      _ ≤ r₁ * rk := mul_le_mul_of_nonneg_right hr₁ hrk0
  calc |∑ x, r' x * Y x| ^ 2
      ≤ KC * form Y * ∑ x, ∑ x', |r' x| * |r' x'| * kern (site x) (site x') := hcharge
    _ ≤ KC * form Y * (r₁ * rk) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hKC (hform Y))
    _ = form Y * (KC * (r₁ * rk)) := by ring

private lemma block_pairing_nonneg (hd : 2 ≤ d) (site : V → Fin d → ℤ) (I free : Set V)
    (form : (V → ℝ) → ℝ) (hform : ∀ Y, 0 ≤ form Y) {KC KP : ℝ} (hKC : 0 ≤ KC) (hKP : 0 ≤ KP)
    (hC : ChargeBound site I free form KC) (O : Finset V) {M D : ℝ} (hDM : D ≤ M)
    (hosc : ∀ s t : V → V, (∀ α ∈ O, s α ∈ free ∧ t α ∈ free ∧ ‖site (s α) - site α‖ ≤ M ∧
      ‖site (t α) - site α‖ ≤ M) → ∀ Y : V → ℝ, (∀ i, i ∉ I → Y i = 0) →
        ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤ KP * form Y)
    (near : V → V) (hnear : ∀ α ∈ O, near α ∈ free ∧ ‖site (near α) - site α‖ ≤ D)
    (mass : V → V → ℝ) (TV net tail : V → ℝ)
    (hfree : ∀ α ∈ O, ∀ x, mass α x ≠ 0 → ‖site x - site α‖ ≤ M → x ∈ free)
    (hTV : ∀ α ∈ O, ∑ x, |mass α x| ≤ TV α)
    (htail : ∀ α ∈ O, (∑ x, if M < ‖site x - site α‖ then |mass α x| else 0) ≤ tail α)
    (hnet : ∀ α ∈ O, |∑ x, mass α x| ≤ net α)
    (r : V → ℝ) {r₁ rk rt : ℝ} (hr₁ : ∑ x, |r x| ≤ r₁)
    (hrk : ∀ x, (∑ x', (if x' ∈ free then |r x'| else 0) * kern (site x) (site x')) ≤ rk)
    (hrk0 : 0 ≤ rk)
    (hrt : (∑ x, if x ∈ free then 0 else |r x|) ≤ rt)
    (Y : V → ℝ) (hY : ∀ i, |Y i| ≤ 1) (hYI : ∀ i, i ∉ I → Y i = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (∑ α ∈ O, mass α x + r x) * Y x| ≤ e + ∑ α ∈ O, 2 * tail α + rt ∧
      e ^ 2 ≤ 3 * form Y * (KP * ∑ α ∈ O, TV α ^ 2 + KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
        ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') + KC * (r₁ * rk)) := by
  obtain ⟨E1, hE1_nn, hE1_le, hE1_sq⟩ :=
    near_part_bound site I free form O hDM hosc near hnear mass TV hfree hTV Y hYI
  set E2 : ℝ := |∑ α ∈ O, (∑ x, mass α x) * Y (near α)|
  set E3 : ℝ := |∑ x, (if x ∈ free then r x else 0) * Y x|
  have hE2_nn : 0 ≤ E2 := abs_nonneg _
  have hE3_nn : 0 ≤ E3 := abs_nonneg _
  have hE2_sq : E2 ^ 2 ≤ form Y * (KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
      ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α')) :=
    net_part_bound hd site I free form hform hKC hC O near hnear mass net hnet Y hYI
  have hE3_sq : E3 ^ 2 ≤ form Y * (KC * (r₁ * rk)) :=
    diffuse_part_bound site I free form hform hKC hC r hr₁ hrk hrk0 Y hYI
  have hfar := far_part_bound site O M near mass tail htail Y hY
  have hoff := off_free_bound free r hrt Y hY
  refine ⟨E1 + E2 + E3, by linarith, ?_, ?_⟩
  · have hdecomp := pairing_decomp site free O M near mass r Y
    rw [hdecomp]
    have htri1 := abs_add_le
      ((∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
        (∑ α ∈ O, (∑ x, mass α x) * Y (near α)) +
        (∑ x, (if x ∈ free then r x else 0) * Y x) +
        (∑ α ∈ O, ∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0))
      (∑ x, if x ∈ free then 0 else r x * Y x)
    have htri2 := abs_add_le
      ((∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
        (∑ α ∈ O, (∑ x, mass α x) * Y (near α)) +
        (∑ x, (if x ∈ free then r x else 0) * Y x))
      (∑ α ∈ O, ∑ x, if M < ‖site x - site α‖ then mass α x * (Y x - Y (near α)) else 0)
    have htri3 := abs_add_le
      ((∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0) +
        (∑ α ∈ O, (∑ x, mass α x) * Y (near α)))
      (∑ x, (if x ∈ free then r x else 0) * Y x)
    have htri4 := abs_add_le
      (∑ α ∈ O, ∑ x, if ‖site x - site α‖ ≤ M then mass α x * (Y x - Y (near α)) else 0)
      (∑ α ∈ O, (∑ x, mass α x) * Y (near α))
    dsimp only [E2, E3]
    linarith
  · have h3sq : (E1 + E2 + E3) ^ 2 ≤ 3 * (E1 ^ 2 + E2 ^ 2 + E3 ^ 2) := by
      nlinarith [sq_nonneg (E1 - E2), sq_nonneg (E2 - E3), sq_nonneg (E3 - E1)]
    have hsum_sq : E1 ^ 2 + E2 ^ 2 + E3 ^ 2 ≤
        form Y * (KP * ∑ α ∈ O, TV α ^ 2 + KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
          ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') + KC * (r₁ * rk)) := by
      have hadd : E1 ^ 2 + E2 ^ 2 + E3 ^ 2 ≤
          form Y * (KP * ∑ α ∈ O, TV α ^ 2) +
          form Y * (KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
            ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α')) +
          form Y * (KC * (r₁ * rk)) := by linarith
      calc E1 ^ 2 + E2 ^ 2 + E3 ^ 2
          ≤ form Y * (KP * ∑ α ∈ O, TV α ^ 2) +
            form Y * (KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
              ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α')) +
            form Y * (KC * (r₁ * rk)) := hadd
        _ = form Y * (KP * ∑ α ∈ O, TV α ^ 2 + KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
              ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') + KC * (r₁ * rk)) := by
            ring
    calc (E1 + E2 + E3) ^ 2
        ≤ 3 * (E1 ^ 2 + E2 ^ 2 + E3 ^ 2) := h3sq
      _ ≤ 3 * (form Y * (KP * ∑ α ∈ O, TV α ^ 2 + KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
            ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') + KC * (r₁ * rk))) := by
          linarith
      _ = 3 * form Y * (KP * ∑ α ∈ O, TV α ^ 2 + KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
            ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') + KC * (r₁ * rk)) := by
          ring

/-- **The pairing of one block.** The masses `mass α` lie near the strands `α`, `r` is the diffuse
rest. -/
theorem block_pairing [Nonempty V] (hd : 2 ≤ d) (site : V → Fin d → ℤ) (I free : Set V)
    (form : (V → ℝ) → ℝ) (hform : ∀ Y, 0 ≤ form Y) {KC KP : ℝ} (hKC : 0 ≤ KC) (hKP : 0 ≤ KP)
    (hC : ChargeBound site I free form KC) (O : Finset V) {M D : ℝ} (hDM : D ≤ M)
    (hosc : ∀ s t : V → V, (∀ α ∈ O, s α ∈ free ∧ t α ∈ free ∧ ‖site (s α) - site α‖ ≤ M ∧
      ‖site (t α) - site α‖ ≤ M) → ∀ Y : V → ℝ, (∀ i, i ∉ I → Y i = 0) →
        ∑ α ∈ O, (Y (s α) - Y (t α)) ^ 2 ≤ KP * form Y)
    (near : V → V) (hnear : ∀ α ∈ O, near α ∈ free ∧ ‖site (near α) - site α‖ ≤ D)
    (mass : V → V → ℝ) (TV net tail : V → ℝ)
    (hfree : ∀ α ∈ O, ∀ x, mass α x ≠ 0 → ‖site x - site α‖ ≤ M → x ∈ free)
    (hTV : ∀ α ∈ O, ∑ x, |mass α x| ≤ TV α)
    (htail : ∀ α ∈ O, (∑ x, if M < ‖site x - site α‖ then |mass α x| else 0) ≤ tail α)
    (hnet : ∀ α ∈ O, |∑ x, mass α x| ≤ net α)
    (r : V → ℝ) {r₁ rk rt : ℝ} (hr₁ : ∑ x, |r x| ≤ r₁)
    (hrk : ∀ x, (∑ x', (if x' ∈ free then |r x'| else 0) * kern (site x) (site x')) ≤ rk)
    (hrt : (∑ x, if x ∈ free then 0 else |r x|) ≤ rt)
    (Y : V → ℝ) (hY : ∀ i, |Y i| ≤ 1) (hYI : ∀ i, i ∉ I → Y i = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (∑ α ∈ O, mass α x + r x) * Y x| ≤ e + ∑ α ∈ O, 2 * tail α + rt ∧
      e ^ 2 ≤ 3 * form Y * (KP * ∑ α ∈ O, TV α ^ 2 + KC * (1 + 2 * D) ^ ((d : ℝ) - 2) *
        ∑ α ∈ O, ∑ α' ∈ O, net α * net α' * kern (site α) (site α') + KC * (r₁ * rk)) := by
  have hrk0 : 0 ≤ rk := by
    refine le_trans (Finset.sum_nonneg fun x' _ => mul_nonneg ?_ (kern_pos _ _).le)
      (hrk (Classical.arbitrary V))
    split_ifs
    exacts [abs_nonneg _, le_rfl]
  exact block_pairing_nonneg hd site I free form hform hKC hKP hC O hDM hosc near hnear mass TV net
    tail hfree hTV htail hnet r hr₁ hrk hrk0 hrt Y hY hYI

end HeisenbergDyson
