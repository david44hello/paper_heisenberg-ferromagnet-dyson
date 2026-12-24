-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Mesh
public import HeisenbergDyson.BlockFacts

@[expose] public section

/-!
# Facts on the time mesh

The picture of the mesh runs through equal rounds, it is periodic, its reversed picture runs through
the reversed rounds, and its period matrix is the one of the field identity.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

/-! ### Shifted pictures -/

section Shift
variable {V : Type} [Fintype V] (E : Env V)

private lemma Env.shift_K (j l : ℕ) : (E.shift j).K l = E.K (j + l) := by
  simp [Env.K, Env.shift, Nat.add_assoc]

theorem Env.shift_T (j i n : ℕ) : (E.shift j).T i n = E.T (j + i) n := by
  induction n with
  | zero => rw [Env.T_zero, Env.T_zero]
  | succ n ih => rw [Env.T_succ, Env.T_succ, ih, E.shift_K, Nat.add_assoc]

theorem Env.shift_pos (j i n : ℕ) : (E.shift j).pos i n = E.pos (j + i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Env.pos, ih]
    congr 1
    change E.move (j + (i + n)) = E.move (j + i + n)
    rw [Nat.add_assoc]

theorem Env.shift_dev (φ : ℕ → V → ℝ) (j i n : ℕ) :
    (E.shift j).dev φ i n = E.dev (fun l => φ (l - j)) (j + i) n := by
  have hcut : ∀ l f, (E.shift j).cut l f = E.cut (j + l) f := fun _ _ => rfl
  simp only [Env.dev, E.shift_T, hcut, Nat.add_assoc, Nat.add_sub_cancel_left]

end Shift

private lemma Env.ext' {V : Type} {E₁ E₂ : Env V}
    (ha : E₁.a = E₂.a) (hb : E₁.b = E₂.b) (hcoin : E₁.coin = E₂.coin)
    (hp : E₁.p = E₂.p) (hH : E₁.H = E₂.H) (hI : E₁.I = E₂.I) : E₁ = E₂ := by
  cases E₁
  cases E₂
  simp only at ha hb hcoin hp hH hI
  subst ha; subst hb; subst hcoin; subst hp; subst hH; subst hI
  rfl

private lemma tick_zero_val (n l : ℕ) : (tick (0 : Fin (n + 1)) l).val = l % (n + 1) := by
  induction l with
  | zero => simp [tick]
  | succ l ih =>
    rw [tick_succ]
    change (finRotate (n + 1) (tick (0 : Fin (n + 1)) l) : ℕ) = (l + 1) % (n + 1)
    rw [coe_finRotate]
    split_ifs with h
    · have hval : l % (n + 1) = n := by rw [← ih, h]; rfl
      have hmul : l + 1 = (n + 1) * (l / (n + 1) + 1) := by
        calc l + 1 = (n + 1) * (l / (n + 1)) + l % (n + 1) + 1 :=
              congrArg (· + 1) (Nat.div_add_mod l (n + 1)).symm
          _ = (n + 1) * (l / (n + 1)) + n + 1 := by rw [hval]
          _ = (n + 1) * (l / (n + 1) + 1) := by ring
      rw [hmul, Nat.mul_mod_right]
    · have hne : l % (n + 1) ≠ n := by
        intro heq
        exact h (Fin.ext (by rw [ih, heq]; rfl))
      have hlt : l % (n + 1) < n + 1 := Nat.mod_lt l (Nat.succ_pos n)
      have hadd : l + 1 = (n + 1) * (l / (n + 1)) + (l % (n + 1) + 1) := by
        calc l + 1 = (n + 1) * (l / (n + 1)) + l % (n + 1) + 1 :=
              congrArg (· + 1) (Nat.div_add_mod l (n + 1)).symm
          _ = (n + 1) * (l / (n + 1)) + (l % (n + 1) + 1) := Nat.add_assoc _ _ _
      rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact congrArg (· + 1) ih

private lemma swap_inv {V : Type} (x y : V) : (Equiv.swap x y)⁻¹ = Equiv.swap x y :=
  Equiv.symm_swap x y

private lemma prodSwaps_succ_shift {V : Type} (u v : ℕ → V) (coin : ℕ → Bool) (n : ℕ) :
    prodSwaps u v coin (n + 1) =
      prodSwaps (fun i => u (i + 1)) (fun i => v (i + 1)) (fun i => coin (i + 1)) n *
        (if coin 0 then Equiv.swap (u 0) (v 0) else 1) := by
  induction n with
  | zero => simp [prodSwaps]
  | succ n ih =>
    rw [prodSwaps, ih, prodSwaps, mul_assoc]

private lemma prodSwaps_rev {V : Type} (u v : ℕ → V) (coin : ℕ → Bool) (n : ℕ) :
    prodSwaps (fun i => u (n - 1 - i)) (fun i => v (n - 1 - i)) (fun i => coin (n - 1 - i)) n =
      (prodSwaps u v coin n)⁻¹ := by
  induction n with
  | zero => simp [prodSwaps]
  | succ n ih =>
    rw [prodSwaps_succ_shift]
    have hidx : ∀ i : ℕ, n + 1 - 1 - (i + 1) = n - 1 - i := fun i => by omega
    have h0 : n + 1 - 1 - 0 = n := by omega
    simp only [hidx, h0]
    rw [ih, prodSwaps, mul_inv_rev]
    refine congrArg ((prodSwaps u v coin n)⁻¹ * ·) ?_
    by_cases hc : coin n = true
    · simp only [if_pos hc, swap_inv]
    · simp only [if_neg hc, inv_one]

private lemma prodSwaps_congr {V : Type} {u v : ℕ → V} {c₁ c₂ : ℕ → Bool} {n : ℕ}
    (hc : ∀ i < n, c₁ i = c₂ i) : prodSwaps u v c₁ n = prodSwaps u v c₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodSwaps, hc n (Nat.lt_succ_self n), ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))]

private def finRevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  left_inv i := Fin.ext (by dsimp; have := i.isLt; omega)
  right_inv i := Fin.ext (by dsimp; have := i.isLt; omega)

private lemma rev_mod_iff {R r : ℕ} (hR : 0 < R) (hr : r < 2 * R) :
    (2 * R - 1 - r) % R = R - 1 ↔ r % R = 0 := by
  by_cases h1 : r < R
  · have hm1 : r % R = r := Nat.mod_eq_of_lt h1
    have h2 : 2 * R - 1 - r = R + (R - 1 - r) := by omega
    have hm2 : (2 * R - 1 - r) % R = R - 1 - r := by
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2]
    omega
  · have h2 : r = R + (r - R) := by omega
    have hm1 : r % R = r - R := by
      calc r % R = (R + (r - R)) % R := congrArg (· % R) h2
        _ = (r - R) % R := Nat.add_mod_left R (r - R)
        _ = r - R := Nat.mod_eq_of_lt (by omega)
    have hm2 : (2 * R - 1 - r) % R = 2 * R - 1 - r := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]
    omega

/-! ### One round -/

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
  {a b : ℕ → Slots (B := B) Λ} {w σ : ℕ → ℝ} {Q m₀ : ℕ}

private lemma coupling_support_nonempty (C : FiniteRangeCoupling d) : C.support.Nonempty := by
  by_contra h
  have hempty : (C.support : Set (Fin d → ℤ)) = ∅ := by
    ext v
    simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
    exact fun hv => h ⟨v, hv⟩
  have hbot : (⊤ : AddSubgroup (Fin d → ℤ)) = ⊥ := by
    rw [← C.hJ_gen, hempty]
    simp
  have h1 : (fun _ : Fin d => (1 : ℤ)) ∈ (⊥ : AddSubgroup (Fin d → ℤ)) := by
    rw [← hbot]
    exact AddSubgroup.mem_top _
  rw [AddSubgroup.mem_bot] at h1
  have h0 : (1 : ℤ) = 0 := congrFun h1 ⟨0, by have := C.hd; omega⟩
  omega

private lemma coupling_J_pos (C : FiniteRangeCoupling d) {v : Fin d → ℤ} (hv : v ∈ C.support) :
    0 < C.J v :=
  (C.hJ_support v).mp hv

private lemma coupling_zero_not_mem (C : FiniteRangeCoupling d) : (0 : Fin d → ℤ) ∉ C.support := by
  intro h
  have hpos : 0 < C.J 0 := (C.hJ_support 0).mp h
  linarith [C.hJ_zero]

private lemma coupling_sum_le_wSite (C : FiniteRangeCoupling d) :
    ∑ v ∈ C.support, C.J v ≤ C.wSite :=
  le_rfl

private lemma coupling_norm_le_range (C : FiniteRangeCoupling d) {v : Fin d → ℤ}
    (hv : v ∈ C.support) : ‖v‖ ≤ (C.range : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  have h1 : (v j).natAbs ≤ Finset.univ.sup (fun i => (v i).natAbs) :=
    Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun i => (v i).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun u : Fin d → ℤ => Finset.univ.sup fun i => (u i).natAbs) hv
  have hnat : (v j).natAbs ≤ C.range := h1.trans h2
  have hle_z : -(C.range : ℤ) ≤ v j ∧ v j ≤ (C.range : ℤ) := by omega
  simp only [Int.norm_eq_abs, Int.cast_abs]
  exact abs_le.mpr ⟨by exact_mod_cast hle_z.1, by exact_mod_cast hle_z.2⟩

private lemma coupling_wSite_pos (C : FiniteRangeCoupling d) : 0 < C.wSite := by
  obtain ⟨v, hv⟩ := coupling_support_nonempty C
  have h1 : 0 < C.J v := coupling_J_pos C hv
  have h2 : C.J v ≤ ∑ u ∈ C.support, C.J u :=
    Finset.single_le_sum (fun u hu => (coupling_J_pos C hu).le) hv
  linarith [coupling_sum_le_wSite C]

private lemma coupling_J_le_wSite (C : FiniteRangeCoupling d) {v : Fin d → ℤ}
    (hv : v ∈ C.support) : C.J v ≤ C.wSite :=
  (Finset.single_le_sum (fun u hu => (coupling_J_pos C hu).le) hv).trans (coupling_sum_le_wSite C)

/-- The weights of the bonds have a positive minimum, which depends on the coupling only. -/
theorem weight_covers (C : FiniteRangeCoupling d) : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧
    ∀ (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ)) (a b : ℕ → Slots (B := B) Λ) (w σ : ℕ → ℝ)
      (Q m₀ : ℕ), Round C a b w σ Q m₀ → CoversBonds C Λ a b w Q w₀ := by
  have hne : C.support.Nonempty := coupling_support_nonempty C
  have hwSite : 0 < C.wSite := coupling_wSite_pos C
  obtain ⟨v₀, hv₀, hmin⟩ := C.support.exists_min_image C.J hne
  refine ⟨C.J v₀ / C.wSite, div_pos (coupling_J_pos C hv₀) hwSite,
    (div_le_one hwSite).mpr (coupling_J_le_wSite C hv₀), ?_⟩
  intro B _ Λ a b w σ Q m₀ hR
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases hR.kind i hi with ⟨hv, hw, _⟩ | ⟨_, hw, _, _⟩
    · rw [hw]
      exact div_nonneg (coupling_J_pos C hv).le hwSite.le
    · rw [hw]
  · intro j j' hjj'
    obtain ⟨i, ⟨hi, hpair⟩, _⟩ := hR.once j j' hjj'
    refine ⟨i, hi, ?_, hpair⟩
    rcases hR.kind i hi with ⟨hv, hw, _⟩ | ⟨heq, _, _, _⟩
    · rw [hw]
      exact div_le_div_of_nonneg_right (hmin _ hv) hwSite.le
    · exfalso
      have hsub : j'.1.val - j.1.val = 0 := by
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb, heq, sub_self]
        · rw [← ha, ← hb, heq, sub_self]
      rw [hsub] at hjj'
      exact coupling_zero_not_mem C hjj'

/-- The reversed round. -/
theorem Round.rev (h : Round C a b w σ Q m₀) :
    Round C (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i)) (fun i => w (Q - 1 - i))
      (fun i => σ (Q - 1 - i)) Q m₀ := by
  refine
    { pos := h.pos
      ne := fun i => h.ne _
      kind := fun i hi => h.kind (Q - 1 - i) (by omega)
      once := ?_
      few := ?_
      seam := ?_ }
  · intro j j' hv
    obtain ⟨i₀, ⟨hi₀, hpair⟩, huniq⟩ := h.once j j' hv
    refine ⟨Q - 1 - i₀, ⟨by omega, ?_⟩, ?_⟩
    · rwa [show Q - 1 - (Q - 1 - i₀) = i₀ by omega]
    · intro k ⟨hk, hpk⟩
      have heq : Q - 1 - k = i₀ := huniq (Q - 1 - k) ⟨by omega, hpk⟩
      omega
  · intro u
    have hle : ((Finset.range Q).filter fun i =>
        (a (Q - 1 - i)).1 = u ∧ (b (Q - 1 - i)).1 = u).card ≤
        ((Finset.range Q).filter fun i => (a i).1 = u ∧ (b i).1 = u).card := by
      refine Finset.card_le_card_of_injOn (fun i => Q - 1 - i) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
        exact ⟨by omega, hi.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        dsimp at heq
        omega
    exact hle.trans (h.few u)
  · intro F
    let e : (Fin Q → Bool) ≃ (Fin Q → Bool) :=
      { toFun := fun c i => c (finRevEquiv Q i)
        invFun := fun c i => c (finRevEquiv Q i)
        left_inv := fun c => funext fun i => congrArg c ((finRevEquiv Q).left_inv i)
        right_inv := fun c => funext fun i => congrArg c ((finRevEquiv Q).right_inv i) }
    have hsum : ∑ coin : Fin Q → Bool,
          (∏ i, if coin i then σ (Q - 1 - (i : ℕ)) else 1 - σ (Q - 1 - (i : ℕ))) *
            F (prodSwaps (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i)) (extendCoins coin) Q) =
        ∑ coin : Fin Q → Bool, (∏ i, if coin i then σ i else 1 - σ i) *
          F (prodSwaps a b (extendCoins coin) Q)⁻¹ := by
      refine (Fintype.sum_equiv e _ _ fun coin => ?_).symm
      congr 1
      · refine (Fintype.prod_equiv (finRevEquiv Q) _ _ fun i => ?_).symm
        rfl
      · congr 1
        have hcongr : prodSwaps (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i))
              (extendCoins (e coin)) Q =
            prodSwaps (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i))
              (fun i => extendCoins coin (Q - 1 - i)) Q := by
          refine prodSwaps_congr fun i hi => ?_
          have hi' : Q - 1 - i < Q := by omega
          simp only [extendCoins, hi, hi', dite_true, e, finRevEquiv, Equiv.coe_fn_mk]
        rw [hcongr, prodSwaps_rev]
    rw [hsum, h.seam (fun π => F π⁻¹)]
    congr 1
    refine Finset.sum_bij (fun π _ => π⁻¹) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro x
      have h1 := hπ (π⁻¹ x)
      simpa using h1.symm
    · intro π₁ _ π₂ _ heq
      exact inv_injective heq
    · intro π hπ
      refine ⟨π⁻¹, ?_, inv_inv π⟩
      simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro x
      have h1 := hπ (π⁻¹ x)
      simpa using h1.symm
    · intro _ _
      rfl

/-- The reversed picture of two periods runs through the reversed rounds; the seam comes first. -/
theorem Follows.rev {E : Env (Slots (B := B) Λ)} {R : ℕ} {δ : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (h : Follows E a b w σ Q R (R - 1) (2 * R) δ) :
    Follows (E.rev (2 * R * Q)) (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i))
      (fun i => w (Q - 1 - i)) (fun i => σ (Q - 1 - i)) Q R 0 (2 * R) δ := by
  intro r hr i hi
  set r' := 2 * R - 1 - r
  set i' := Q - 1 - i
  have hr' : r' < 2 * R := by omega
  have hi' : i' < Q := by omega
  have h1 : r' + r + 1 = 2 * R := by omega
  have h2 : i' + i + 1 = Q := by omega
  have hsum : r' * Q + i' + (r * Q + i) + 1 = 2 * R * Q := by
    calc r' * Q + i' + (r * Q + i) + 1
      _ = (r' + r) * Q + (i' + i + 1) := by ring
      _ = (r' + r) * Q + Q := by rw [h2]
      _ = (r' + r + 1) * Q := by ring
      _ = 2 * R * Q := by rw [h1]
  have hlt : r * Q + i < 2 * R * Q := by omega
  have hidx : 2 * R * Q - 1 - (r * Q + i) = r' * Q + i' := by omega
  obtain ⟨ha, hb, hp⟩ := h r' hr' i' hi'
  refine ⟨?_, ?_, ?_⟩
  · simpa [Env.rev, hidx] using ha
  · simpa [Env.rev, hidx] using hb
  · simp only [Env.rev, hlt, ite_true, hidx, hp]
    congr 1
    exact if_congr (rev_mod_iff hR hr) rfl rfl

/-- The rates of the layers that lead away from one site add up to at most `δ * |B| ^ 2`. -/
theorem Follows.tame {E : Env (Slots (B := B) Λ)} {R s N : ℕ} {δ : ℝ} (hr : Round C a b w σ Q m₀)
    (h : Follows E a b w σ Q R s N δ) (hl : ∀ l, ∃ i < Q, E.a l = a i ∧ E.b l = b i)
    (hδ : 0 ≤ δ) : Tame E st C.range Q N (δ * (Fintype.card B : ℝ) ^ 2) := by
  have hwSite : 0 < C.wSite := coupling_wSite_pos C
  refine ⟨?_, ?_⟩
  · intro l
    obtain ⟨i, hi, ha, hb⟩ := hl l
    rw [ha, hb]
    rcases hr.kind i hi with ⟨hv, _, _⟩ | ⟨heq, _, _, _⟩
    · rw [norm_sub_rev]
      exact coupling_norm_le_range C hv
    · have : st (a i) - st (b i) = 0 := by simp [st, heq]
      rw [this, norm_zero]
      exact Nat.cast_nonneg _
  · intro r hrN u
    have hbond : ∀ i < Q, st (a i) ≠ st (b i) →
        (b i).1.val - (a i).1.val ∈ C.support ∧
          w i = C.J ((b i).1.val - (a i).1.val) / C.wSite ∧ σ i = 0 := by
      intro i hi hne
      rcases hr.kind i hi with h1 | ⟨heq, _, _, _⟩
      · exact h1
      · exact (hne (congrArg Subtype.val heq)).elim
    have hrew : (∑ i ∈ Finset.range Q,
          if (st (E.a (r * Q + i)) = u ∨ st (E.b (r * Q + i)) = u) ∧
            st (E.a (r * Q + i)) ≠ st (E.b (r * Q + i)) then E.p (r * Q + i) else 0) =
        (δ / 2) * ∑ i ∈ Finset.range Q,
          if (st (a i) = u ∨ st (b i) = u) ∧ st (a i) ≠ st (b i) then w i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiQ : i < Q := Finset.mem_range.mp hi
      obtain ⟨ha, hb, hp⟩ := h r hrN i hiQ
      rw [ha, hb, hp]
      by_cases hcond : (st (a i) = u ∨ st (b i) = u) ∧ st (a i) ≠ st (b i)
      · obtain ⟨_, _, hσ⟩ := hbond i hiQ hcond.2
        rw [if_pos hcond, if_pos hcond, hσ, ite_self, add_zero]
        ring
      · rw [if_neg hcond, if_neg hcond, mul_zero]
    rw [hrew]
    set S₁ := (Finset.range Q).filter fun i => st (a i) = u ∧ st (a i) ≠ st (b i)
    set S₂ := (Finset.range Q).filter fun i => st (b i) = u ∧ st (a i) ≠ st (b i)
    have hsplit : (∑ i ∈ Finset.range Q,
          if (st (a i) = u ∨ st (b i) = u) ∧ st (a i) ≠ st (b i) then w i else 0) ≤
        (∑ i ∈ S₁, w i) + (∑ i ∈ S₂, w i) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiQ : i < Q := Finset.mem_range.mp hi
      by_cases hne : st (a i) ≠ st (b i)
      · obtain ⟨hv, hw, _⟩ := hbond i hiQ hne
        have hwi : 0 ≤ w i := by rw [hw]; exact div_nonneg (coupling_J_pos C hv).le hwSite.le
        by_cases ha : st (a i) = u <;> by_cases hb : st (b i) = u <;> simp [ha, hb, hne, hwi]
      · simp [hne]
    let f : ℕ → (B × B) × (Fin d → ℤ) := fun i => (((a i).2, (b i).2), st (b i) - st (a i))
    let g : (B × B) × (Fin d → ℤ) → ℝ := fun p => C.J p.2 / C.wSite
    let T : Finset ((B × B) × (Fin d → ℤ)) := (Finset.univ : Finset (B × B)) ×ˢ C.support
    have hT : ∑ p ∈ T, g p ≤ (Fintype.card B : ℝ) ^ 2 := by
      rw [Finset.sum_product]
      simp only [g, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        nsmul_eq_mul, Nat.cast_mul]
      have hdiv : (∑ v ∈ C.support, C.J v) / C.wSite ≤ 1 :=
        (div_le_one hwSite).mpr (coupling_sum_le_wSite C)
      rw [mul_div_assoc]
      calc ((Fintype.card B : ℝ) * (Fintype.card B : ℝ)) * ((∑ v ∈ C.support, C.J v) / C.wSite)
        _ ≤ ((Fintype.card B : ℝ) * (Fintype.card B : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (Fintype.card B : ℝ) ^ 2 := by ring
    have hbound : ∀ S : Finset ℕ, (∀ i ∈ S, i < Q ∧ st (a i) ≠ st (b i)) →
        Set.InjOn f S → ∑ i ∈ S, w i ≤ (Fintype.card B : ℝ) ^ 2 := by
      intro S hS hinj
      have h1 : ∑ i ∈ S, w i = ∑ i ∈ S, g (f i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact (hbond i (hS i hi).1 (hS i hi).2).2.1
      rw [h1, ← Finset.sum_image hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans hT
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hbond i (hS i hi).1 (hS i hi).2).1⟩
      · intro p hp _
        exact div_nonneg (coupling_J_pos C (Finset.mem_product.mp hp).2).le hwSite.le
    have hS₁ : ∑ i ∈ S₁, w i ≤ (Fintype.card B : ℝ) ^ 2 := by
      refine hbound S₁
        (fun i hi => by simp only [S₁, Finset.mem_filter, Finset.mem_range] at hi; exact ⟨hi.1, hi.2.2⟩) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have ha2 : (a i₁).2 = (a i₂).2 := congrArg (fun p => p.1.1) heq
      have hb2 : (b i₁).2 = (b i₂).2 := congrArg (fun p => p.1.2) heq
      have hsub : st (b i₁) - st (a i₁) = st (b i₂) - st (a i₂) := congrArg Prod.snd heq
      have ha1 : (a i₁).1 = (a i₂).1 := Subtype.ext (hi₁.2.1.trans hi₂.2.1.symm)
      have haeq : a i₁ = a i₂ := Prod.ext ha1 ha2
      have hbv : st (b i₁) = st (b i₂) := by
        rw [← sub_add_cancel (st (b i₁)) (st (a i₁)), hsub, hi₁.2.1, ← hi₂.2.1, sub_add_cancel]
      have hbeq : b i₁ = b i₂ := Prod.ext (Subtype.ext hbv) hb2
      obtain ⟨_, _, huniq⟩ := hr.once (a i₁) (b i₁) (hbond i₁ hi₁.1 hi₁.2.2).1
      exact (huniq i₁ ⟨hi₁.1, Or.inl ⟨rfl, rfl⟩⟩).trans
        (huniq i₂ ⟨hi₂.1, Or.inl ⟨haeq.symm, hbeq.symm⟩⟩).symm
    have hS₂ : ∑ i ∈ S₂, w i ≤ (Fintype.card B : ℝ) ^ 2 := by
      refine hbound S₂
        (fun i hi => by simp only [S₂, Finset.mem_filter, Finset.mem_range] at hi; exact ⟨hi.1, hi.2.2⟩) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have ha2 : (a i₁).2 = (a i₂).2 := congrArg (fun p => p.1.1) heq
      have hb2 : (b i₁).2 = (b i₂).2 := congrArg (fun p => p.1.2) heq
      have hsub : st (b i₁) - st (a i₁) = st (b i₂) - st (a i₂) := congrArg Prod.snd heq
      have hb1 : (b i₁).1 = (b i₂).1 := Subtype.ext (hi₁.2.1.trans hi₂.2.1.symm)
      have hbeq : b i₁ = b i₂ := Prod.ext hb1 hb2
      have hav : st (a i₁) = st (a i₂) := by
        rw [← sub_sub_cancel (st (b i₁)) (st (a i₁)), hsub, hi₁.2.1, ← hi₂.2.1, sub_sub_cancel]
      have haeq : a i₁ = a i₂ := Prod.ext (Subtype.ext hav) ha2
      obtain ⟨_, _, huniq⟩ := hr.once (a i₁) (b i₁) (hbond i₁ hi₁.1 hi₁.2.2).1
      exact (huniq i₁ ⟨hi₁.1, Or.inl ⟨rfl, rfl⟩⟩).trans
        (huniq i₂ ⟨hi₂.1, Or.inl ⟨haeq.symm, hbeq.symm⟩⟩).symm
    calc (δ / 2) * ∑ i ∈ Finset.range Q,
          (if (st (a i) = u ∨ st (b i) = u) ∧ st (a i) ≠ st (b i) then w i else 0)
      _ ≤ (δ / 2) * (2 * (Fintype.card B : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = δ * (Fintype.card B : ℝ) ^ 2 := by ring

/-! ### The picture of the mesh -/

namespace Pattern
variable (P : Pattern C B Λ m₀) {R : ℕ} {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (D : Finset (Fin d → ℤ))
  (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (base : Fin (P.last R + 1) → Bool)

theorem last_succ (hR : 0 < R) : P.last R + 1 = R * P.Q := by
  exact Nat.sub_add_cancel (Nat.mul_pos hR P.round.pos)

theorem env_listed (l : ℕ) : ∃ j < P.Q, (P.env R δ hδ D i F base).a l = P.a j ∧
    (P.env R δ hδ D i F base).b l = P.b j := by
  exact ⟨(tick (0 : Fin (P.last R + 1)) l).val % P.Q, Nat.mod_lt _ P.round.pos, rfl, rfl⟩

theorem env_follows (hR : 0 < R) (N : ℕ) :
    Follows (P.env R δ hδ D i F base) P.a P.b P.w P.σ P.Q R (R - 1) N δ := by
  intro r _ j hj
  set t := tick (0 : Fin (P.last R + 1)) (r * P.Q + j)
  have htval : t.val = (r % R) * P.Q + j := by
    rw [tick_zero_val, P.last_succ hR]
    have hdiv := Nat.div_add_mod r R
    have hrem : r % R < R := Nat.mod_lt r hR
    have hlt : (r % R) * P.Q + j < R * P.Q := by
      calc (r % R) * P.Q + j
        _ < (r % R) * P.Q + P.Q := Nat.add_lt_add_left hj _
        _ = (r % R + 1) * P.Q := by ring
        _ ≤ R * P.Q := Nat.mul_le_mul_right P.Q hrem
    have hsplit : r * P.Q + j = (R * P.Q) * (r / R) + ((r % R) * P.Q + j) := by
      calc r * P.Q + j
        _ = (R * (r / R) + r % R) * P.Q + j := by rw [hdiv]
        _ = (R * P.Q) * (r / R) + ((r % R) * P.Q + j) := by ring
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmod : t.val % P.Q = j := by
    rw [htval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hdivQ : t.val / P.Q = r % R := by
    rw [htval, Nat.mul_comm, Nat.mul_add_div P.round.pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · change P.a (t.val % P.Q) = P.a j
    rw [hmod]
  · change P.b (t.val % P.Q) = P.b j
    rw [hmod]
  · change δ * P.w (t.val % P.Q) / 2 +
        (if t.val / P.Q = R - 1 then P.σ (t.val % P.Q) else 0) = _
    rw [hmod, hdivQ]

/-- The picture is periodic. -/
theorem env_shift (hR : 0 < R) :
    (P.env R δ hδ D i F base).shift (R * P.Q) = P.env R δ hδ D i F base := by
  have hRQ : R * P.Q = P.last R + 1 := (P.last_succ hR).symm
  have htick : ∀ l, tick (0 : Fin (P.last R + 1)) (R * P.Q + l) = tick 0 l := by
    intro l
    rw [hRQ, Nat.add_comm (P.last R + 1) l, tick_period]
  refine Env.ext' ?_ ?_ ?_ ?_ ?_ rfl
  · funext l; dsimp only [Pattern.env, Env.shift, meshEnv]; rw [htick]
  · funext l; dsimp only [Pattern.env, Env.shift, meshEnv]; rw [htick]
  · funext l; dsimp only [Pattern.env, Env.shift, meshEnv]; rw [htick]
  · funext l; dsimp only [Pattern.env, Env.shift, meshEnv]; rw [htick]
  · funext l; dsimp only [Pattern.env, Env.shift, meshEnv]; rw [htick]

theorem env_T (hR : 0 < R) : (P.env R δ hδ D i F base).T 0 (R * P.Q) =
    Field.periodMatrix (P.ma R) (P.mb R) (P.rate R δ) (inside B Λ D) 0 i F base := by
  rw [← P.last_succ hR]
  exact (periodMatrix_eq (P.ma R) (P.mb R) (fun _ => P.round.ne _) (P.rate R δ)
    (P.rate_unit R hδ) (inside B Λ D) 0 base i F).symm

include hδ in
theorem prob_nonneg : 0 ≤ P.prob R δ D i F base :=
  Exposure.layerMass_nonneg (finRotate (P.last R + 1)) (P.ma R) (P.mb R)
    (Field.pins (inside B Λ D) 0 i F) (P.rate R δ) (P.rate_unit R hδ) base

include hδ in
theorem prob_sum : ∑ base, P.prob R δ D i F base = 1 := by
  have h := Exposure.layerMass_sum (finRotate (P.last R + 1)) (P.ma R) (P.mb R)
    (Field.pins (inside B Λ D) 0 i F) (P.rate R δ) (P.rate_unit R hδ)
  rw [← h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have huniv : ∀ (i₁ i₂ : Fintype (Fin (P.last R + 1) → Bool)),
      @Finset.univ (Fin (P.last R + 1) → Bool) i₁ =
        @Finset.univ (Fin (P.last R + 1) → Bool) i₂ := fun i₁ i₂ => by
    ext x
    exact ⟨fun _ => @Finset.mem_univ (Fin (P.last R + 1) → Bool) i₂ x,
      fun _ => @Finset.mem_univ (Fin (P.last R + 1) → Bool) i₁ x⟩
  exact huniv _ _

end Pattern

/-- The mesh is a scheme of rounds in the sense of the pin bounds. -/
theorem Pattern.scheme {k : ℕ} {C : FiniteRangeCoupling (k + 1)} {B : Type} [Fintype B]
    {Λ : Finset (Fin (k + 1) → ℤ)} {m₀ : ℕ} (P : Pattern C B Λ m₀) {R : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ ≤ 2) {D : Finset (Fin (k + 1) → ℤ)} (hD : D ⊆ Λ)
    (hframe : ∀ z ∈ D, ∀ u ∈ C.support, z + u ∈ Λ) {w₀ r : ℝ}
    (hw₀ : CoversBonds C Λ P.a P.b P.w P.Q w₀) (hpos : 0 < w₀) (hroom : 2 * (⌊r / δ⌋₊ + 1) ≤ R) :
    Range.BondPattern C Λ P.a P.b P.w P.q w₀ ∧
      Range.Scheme C Λ D P.q P.a P.b P.w r δ (P.last R) P.Q (P.ma R) (P.mb R) (P.rate R δ) := by
  have hR : 0 < R := by omega
  have hbond : ∀ j < P.q, (P.b j).1.val - (P.a j).1.val ∈ C.support := by
    intro j hj
    have hjQ : j < P.Q := lt_of_lt_of_le hj P.le
    have hne : (P.a j).1 ≠ (P.b j).1 := (P.first j hjQ).mp hj
    rcases P.round.kind j hjQ with ⟨hv, _, _⟩ | ⟨heq, _, _, _⟩
    · exact hv
    · exact (hne heq).elim
  refine ⟨⟨⟨?_, ?_⟩, ?_, hbond, ?_⟩,
    ⟨P.round.pos, P.le, ?_, ?_, ?_, P.rate_unit R hδ, ?_, hD, hframe, ?_⟩⟩
  · intro i hi
    exact hw₀.nonneg i (lt_of_lt_of_le hi P.le)
  · intro j j' hv
    obtain ⟨i, hiQ, hwi, hpair⟩ := hw₀.cover j j' hv
    refine ⟨i, ?_, hwi, hpair⟩
    rw [P.first i hiQ]
    intro heq
    rcases P.round.kind i hiQ with ⟨hsup, _, _⟩ | ⟨_, hw0, _, _⟩
    · rw [heq, sub_self] at hsup
      exact coupling_zero_not_mem C hsup
    · linarith
  · intro j hj
    exact (P.w_unit (lt_of_lt_of_le hj P.le)).2
  · intro x
    set S₁ := (Finset.range P.q).filter fun j => P.a j = x
    set S₂ := (Finset.range P.q).filter fun j => P.b j = x
    have hsub : ((Finset.range P.q).filter fun j => P.a j = x ∨ P.b j = x) ⊆ S₁ ∪ S₂ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union, S₁, S₂] at hj ⊢
      rcases hj.2 with h1 | h2
      · exact Or.inl ⟨hj.1, h1⟩
      · exact Or.inr ⟨hj.1, h2⟩
    have hS₁ : S₁.card ≤ C.support.card * Fintype.card B := by
      have hcard : (C.support ×ˢ (Finset.univ : Finset B)).card = C.support.card * Fintype.card B := by
        rw [Finset.card_product, Finset.card_univ]
      rw [← hcard]
      refine Finset.card_le_card_of_injOn
        (fun j => ((P.b j).1.val - (P.a j).1.val, (P.b j).2)) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hbond j hj.1, Finset.mem_univ _⟩)
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨hdiff, hb2⟩
        have haeq : P.a j₁ = P.a j₂ := hj₁.2.trans hj₂.2.symm
        have hbv : (P.b j₁).1.val = (P.b j₂).1.val := by
          rw [← sub_add_cancel (P.b j₁).1.val (P.a j₁).1.val, hdiff, haeq, sub_add_cancel]
        have hbeq : P.b j₁ = P.b j₂ := Prod.ext (Subtype.ext hbv) hb2
        obtain ⟨_, _, huniq⟩ := P.round.once (P.a j₁) (P.b j₁) (hbond j₁ hj₁.1)
        exact (huniq j₁ ⟨lt_of_lt_of_le hj₁.1 P.le, Or.inl ⟨rfl, rfl⟩⟩).trans
          (huniq j₂ ⟨lt_of_lt_of_le hj₂.1 P.le, Or.inl ⟨haeq.symm, hbeq.symm⟩⟩).symm
    have hS₂ : S₂.card ≤ C.support.card * Fintype.card B := by
      have hcard : (C.support ×ˢ (Finset.univ : Finset B)).card = C.support.card * Fintype.card B := by
        rw [Finset.card_product, Finset.card_univ]
      rw [← hcard]
      refine Finset.card_le_card_of_injOn
        (fun j => ((P.b j).1.val - (P.a j).1.val, (P.a j).2)) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hbond j hj.1, Finset.mem_univ _⟩)
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨hdiff, ha2⟩
        have hbeq : P.b j₁ = P.b j₂ := hj₁.2.trans hj₂.2.symm
        have hav : (P.a j₁).1.val = (P.a j₂).1.val := by
          rw [← sub_sub_cancel (P.b j₁).1.val (P.a j₁).1.val, hdiff, hbeq, sub_sub_cancel]
        have haeq : P.a j₁ = P.a j₂ := Prod.ext (Subtype.ext hav) ha2
        obtain ⟨_, _, huniq⟩ := P.round.once (P.a j₁) (P.b j₁) (hbond j₁ hj₁.1)
        exact (huniq j₁ ⟨lt_of_lt_of_le hj₁.1 P.le, Or.inl ⟨rfl, rfl⟩⟩).trans
          (huniq j₂ ⟨lt_of_lt_of_le hj₂.1 P.le, Or.inl ⟨haeq.symm, hbeq.symm⟩⟩).symm
    calc ((Finset.range P.q).filter fun j => P.a j = x ∨ P.b j = x).card
      _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ C.support.card * Fintype.card B + C.support.card * Fintype.card B := Nat.add_le_add hS₁ hS₂
      _ = 2 * C.support.card * Fintype.card B := by ring
  · rw [P.last_succ hR]
    exact dvd_mul_left P.Q R
  · intro _ _
    exact ⟨rfl, rfl⟩
  · intro j hj
    have hiQ : j.val % P.Q < P.Q := Nat.mod_lt _ P.round.pos
    have hnot : ¬ j.val % P.Q < P.q := by omega
    have h1 : ¬ (P.a (j.val % P.Q)).1 ≠ (P.b (j.val % P.Q)).1 := by
      rwa [← P.first _ hiQ]
    exact congrArg Subtype.val (not_not.mp h1)
  · intro j hj
    have hiQ : j.val % P.Q < P.Q := lt_of_lt_of_le hj P.le
    have hne : (P.a (j.val % P.Q)).1 ≠ (P.b (j.val % P.Q)).1 := (P.first _ hiQ).mp hj
    rcases P.round.kind _ hiQ with ⟨_, _, hσ⟩ | ⟨heq, _, _, _⟩
    · simp [Pattern.rate, hσ]
    · exact (hne heq).elim
  · rw [P.last_succ hR]
    exact Nat.mul_le_mul_right P.Q hroom

end HeisenbergDyson
