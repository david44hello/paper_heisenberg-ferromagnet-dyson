-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import HeisenbergDyson.Mesh
import HeisenbergDyson.Seam

/-!
# Every volume has a round of the time mesh
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

variable {d : ℕ}

private lemma zero_not_mem_support (C : FiniteRangeCoupling d) :
    (0 : Fin d → ℤ) ∉ C.support := by
  rw [C.hJ_support, C.hJ_zero]
  exact lt_irrefl 0

private lemma swap_congr_dec {V : Type} {d₁ d₂ : DecidableEq V} (x y : V) :
    @Equiv.swap V d₁ x y = @Equiv.swap V d₂ x y := by
  have h : d₁ = d₂ := funext fun a => funext fun b => Subsingleton.elim _ _
  subst h
  rfl

private def finSuccEquiv (α : Type) (n : ℕ) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p i := if h : i.val < n then p.2 ⟨i.val, h⟩ else p.1
  invFun c := (c (Fin.last n), fun i => c i.castSucc)
  left_inv p := by
    apply Prod.ext
    · simp [Fin.last]
    · funext i
      simp [Fin.castSucc]
  right_inv c := by
    funext i
    dsimp
    split_ifs with h
    · rfl
    · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hi]

private lemma prodSwaps_congr {V : Type} (a b : ℕ → V) {c₁ c₂ : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, c₁ i = c₂ i) :
    prodSwaps a b c₁ n = prodSwaps a b c₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodSwaps]
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private lemma seam_swapProd_eq {ℓ : ℕ} (c : ℕ) (u v : ℕ → Fin ℓ) (coin : ℕ → Bool) :
    Seam.swapProd c u v coin = prodSwaps u v coin c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [Seam.swapProd, prodSwaps, ih]
    congr 1
    split_ifs
    · exact swap_congr_dec _ _
    · rfl

private def swapExpect {V : Type} (a b : ℕ → V) (σ : ℕ → ℝ) :
    ℕ → (Equiv.Perm V → ℝ) → ℝ
  | 0, F => F 1
  | n + 1, F =>
      (1 - σ n) * swapExpect a b σ n F +
      σ n * swapExpect a b σ n (fun π => F (Equiv.swap (a n) (b n) * π))

private lemma swapExpect_eq_sum {V : Type} (a b : ℕ → V) (σ : ℕ → ℝ) (n : ℕ)
    (F : Equiv.Perm V → ℝ) :
    swapExpect a b σ n F =
      ∑ coin : Fin n → Bool, (∏ i : Fin n, if coin i then σ i else 1 - σ i) *
        F (prodSwaps a b (extendCoins coin) n) := by
  induction n generalizing F with
  | zero =>
    rw [Fintype.sum_eq_single (fun i : Fin 0 => i.elim0)
      (fun c hc => (hc (funext fun i => i.elim0)).elim)]
    simp [swapExpect, prodSwaps]
  | succ n ih =>
    rw [← (finSuccEquiv Bool n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Eq.trans ?_ (add_comm _ _)
    simp only [swapExpect, ih]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro coin _
      have hprod : (∏ i : Fin (n + 1),
          if finSuccEquiv Bool n (false, coin) i then σ i else 1 - σ i) =
          (∏ i : Fin n, if coin i then σ i else 1 - σ i) * (1 - σ n) := by
        rw [Fin.prod_univ_castSucc]
        simp [finSuccEquiv, Fin.castSucc, Fin.last]
      have hsw : prodSwaps a b (extendCoins (finSuccEquiv Bool n (false, coin))) (n + 1) =
          prodSwaps a b (extendCoins coin) n := by
        simp only [prodSwaps]
        have hlast : extendCoins (finSuccEquiv Bool n (false, coin)) n = false := by
          simp [extendCoins, finSuccEquiv]
        rw [hlast]
        simp only [Bool.false_eq_true, ite_false, one_mul]
        apply prodSwaps_congr
        intro i hi
        simp [extendCoins, finSuccEquiv, hi, Nat.lt_succ_of_lt hi]
      rw [hprod, hsw]
      ring
    · apply Finset.sum_congr rfl
      intro coin _
      have hprod : (∏ i : Fin (n + 1),
          if finSuccEquiv Bool n (true, coin) i then σ i else 1 - σ i) =
          (∏ i : Fin n, if coin i then σ i else 1 - σ i) * σ n := by
        rw [Fin.prod_univ_castSucc]
        simp [finSuccEquiv, Fin.castSucc, Fin.last]
      have hsw : prodSwaps a b (extendCoins (finSuccEquiv Bool n (true, coin))) (n + 1) =
          Equiv.swap (a n) (b n) * prodSwaps a b (extendCoins coin) n := by
        simp only [prodSwaps]
        have hlast : extendCoins (finSuccEquiv Bool n (true, coin)) n = true := by
          simp [extendCoins, finSuccEquiv]
        rw [hlast]
        simp only [ite_true]
        congr 1
        apply prodSwaps_congr
        intro i hi
        simp [extendCoins, finSuccEquiv, hi, Nat.lt_succ_of_lt hi]
      rw [hprod, hsw]
      ring

private lemma swapExpect_add {V : Type} (a b : ℕ → V) (σ : ℕ → ℝ) (n m : ℕ)
    (F : Equiv.Perm V → ℝ) :
    swapExpect a b σ (n + m) F =
      swapExpect (fun i => a (n + i)) (fun i => b (n + i)) (fun i => σ (n + i)) m
        (fun τ => swapExpect a b σ n (fun π => F (τ * π))) := by
  induction m generalizing F with
  | zero =>
    simp [swapExpect]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [swapExpect]
    rw [ih F, ih (fun π => F (Equiv.swap (a (n + m)) (b (n + m)) * π))]
    simp_rw [← mul_assoc]

private lemma swapExpect_congr {V : Type} {a₁ b₁ a₂ b₂ : ℕ → V} {σ₁ σ₂ : ℕ → ℝ} {n : ℕ}
    (ha : ∀ i < n, a₁ i = a₂ i) (hb : ∀ i < n, b₁ i = b₂ i) (hσ : ∀ i < n, σ₁ i = σ₂ i)
    (F : Equiv.Perm V → ℝ) :
    swapExpect a₁ b₁ σ₁ n F = swapExpect a₂ b₂ σ₂ n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [swapExpect]
    rw [ha n (Nat.lt_succ_self n), hb n (Nat.lt_succ_self n), hσ n (Nat.lt_succ_self n)]
    rw [ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))
      (fun i hi => hσ i (Nat.lt_succ_of_lt hi))]
    rw [ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))
      (fun i hi => hσ i (Nat.lt_succ_of_lt hi))]

private lemma swapExpect_zero_prob {V : Type} (a b : ℕ → V) (σ : ℕ → ℝ) (n : ℕ)
    (hσ : ∀ i < n, σ i = 0) (F : Equiv.Perm V → ℝ) :
    swapExpect a b σ n F = F 1 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [swapExpect, hσ n (Nat.lt_succ_self n), sub_zero, one_mul, zero_mul, add_zero]
    exact ih (fun i hi => hσ i (Nat.lt_succ_of_lt hi)) F

private lemma swapExpect_map {U V : Type} (φ : Equiv.Perm U →* Equiv.Perm V)
    (u v : ℕ → U) (a b : ℕ → V) (σ : ℕ → ℝ) (n : ℕ)
    (hswap : ∀ i < n, φ (Equiv.swap (u i) (v i)) = Equiv.swap (a i) (b i))
    (F : Equiv.Perm V → ℝ) :
    swapExpect a b σ n F = swapExpect u v σ n (fun π => F (φ π)) := by
  induction n generalizing F with
  | zero =>
    simp [swapExpect]
  | succ n ih =>
    simp only [swapExpect]
    have hprev : ∀ i < n, φ (Equiv.swap (u i) (v i)) = Equiv.swap (a i) (b i) :=
      fun i hi => hswap i (Nat.lt_succ_of_lt hi)
    rw [ih hprev F, ih hprev (fun π => F (Equiv.swap (a n) (b n) * π))]
    rw [← hswap n (Nat.lt_succ_self n)]
    simp_rw [← map_mul φ]

private def sitePermFun {α β : Type} (x : α) (π : Equiv.Perm β) : Equiv.Perm (α × β) where
  toFun p := if p.1 = x then (p.1, π p.2) else p
  invFun p := if p.1 = x then (p.1, π⁻¹ p.2) else p
  left_inv p := by
    rcases p with ⟨y, b⟩
    by_cases h : y = x <;> simp [h]
  right_inv p := by
    rcases p with ⟨y, b⟩
    by_cases h : y = x <;> simp [h]

private def sitePermHom {α β : Type} (x : α) : Equiv.Perm β →* Equiv.Perm (α × β) where
  toFun := sitePermFun x
  map_one' := by
    apply Equiv.ext
    rintro ⟨y, b⟩
    by_cases h : y = x <;> simp [sitePermFun, h]
  map_mul' π₁ π₂ := by
    apply Equiv.ext
    rintro ⟨y, b⟩
    by_cases h : y = x <;> simp [sitePermFun, Equiv.Perm.mul_apply, h]

private lemma sitePermHom_apply {α β : Type} (x : α) (π : Equiv.Perm β) (p : α × β) :
    sitePermHom x π p = if p.1 = x then (p.1, π p.2) else p := rfl

private lemma sitePermHom_swap {α β : Type} (x : α) (b₁ b₂ : β) :
    sitePermHom x (Equiv.swap b₁ b₂) = Equiv.swap (x, b₁) (x, b₂) := by
  apply Equiv.ext
  rintro ⟨y, b⟩
  rw [sitePermHom_apply]
  by_cases h : y = x
  · subst h
    by_cases hb1 : b = b₁
    · subst hb1; simp
    · by_cases hb2 : b = b₂
      · subst hb2; simp
      · have h1 : (y, b) ≠ (y, b₁) := fun he => hb1 (Prod.mk.inj he).2
        have h2 : (y, b) ≠ (y, b₂) := fun he => hb2 (Prod.mk.inj he).2
        simp [Equiv.swap_apply_of_ne_of_ne, hb1, hb2, h1, h2]
  · have h1 : (y, b) ≠ (x, b₁) := fun he => h (Prod.mk.inj he).1
    have h2 : (y, b) ≠ (x, b₂) := fun he => h (Prod.mk.inj he).1
    simp [h, Equiv.swap_apply_of_ne_of_ne, h1, h2]

private def conjPerm {α β : Type} (e : α ≃ β) : Equiv.Perm α →* Equiv.Perm β where
  toFun π := (e.symm.trans π).trans e
  map_one' := by
    apply Equiv.ext; intro b; simp
  map_mul' π₁ π₂ := by
    apply Equiv.ext; intro b; simp [Equiv.Perm.mul_apply]

private lemma conjPerm_apply {α β : Type} (e : α ≃ β) (π : Equiv.Perm α) (b : β) :
    conjPerm e π b = e (π (e.symm b)) := rfl

private lemma conjPerm_swap {α β : Type} (e : α ≃ β) (x y : α) :
    conjPerm e (Equiv.swap x y) = Equiv.swap (e x) (e y) := by
  apply Equiv.ext
  intro b
  rw [conjPerm_apply]
  by_cases h1 : b = e x
  · subst h1; simp
  · by_cases h2 : b = e y
    · subst h2; simp
    · have h1' : e.symm b ≠ x := fun h => h1 (by rw [← h, e.apply_symm_apply])
      have h2' : e.symm b ≠ y := fun h => h2 (by rw [← h, e.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2,
        e.apply_symm_apply]

private def prodBlocks {U V : Type} [Group U] [Group V] (φ : ℕ → U →* V) :
    (t : ℕ) → (Fin t → U) → V
  | 0, _ => 1
  | t + 1, f => φ t (f (Fin.last t)) * prodBlocks φ t (fun i => f i.castSucc)

private lemma prodBlocks_apply {α β : Type} {n₁ ℓ : ℕ} (eα : Fin n₁ ≃ α) (eβ : β ≃ Fin ℓ)
    (t : ℕ) (ht : t ≤ n₁) (f : Fin t → Equiv.Perm (Fin ℓ)) (x : α) (b : β) :
    prodBlocks (fun s => if hs : s < n₁ then (sitePermHom (eα ⟨s, hs⟩)).comp (conjPerm eβ.symm) else 1)
      t f (x, b) =
      if h : (eα.symm x).val < t then (x, eβ.symm (f ⟨(eα.symm x).val, h⟩ (eβ b)))
      else (x, b) := by
  induction t with
  | zero =>
    simp [prodBlocks]
  | succ t ih =>
    simp only [prodBlocks, Equiv.Perm.mul_apply]
    rw [ih (Nat.le_of_succ_le ht) (fun i => f i.castSucc)]
    have htn : t < n₁ := ht
    rw [dif_pos htn, MonoidHom.comp_apply, sitePermHom_apply]
    by_cases hlt : (eα.symm x).val < t
    · have hne : x ≠ eα ⟨t, htn⟩ := by
        intro hx
        have h1 : eα.symm x = ⟨t, htn⟩ := by rw [hx, eα.symm_apply_apply]
        have h2 : (eα.symm x).val = t := congrArg Fin.val h1
        omega
      have hlt' : (eα.symm x).val < t + 1 := Nat.lt_succ_of_lt hlt
      rw [dif_pos hlt, dif_pos hlt', if_neg hne]
      rfl
    · rw [dif_neg hlt]
      by_cases heq : (eα.symm x).val = t
      · have hxeq : x = eα ⟨t, htn⟩ := by
          have h1 : eα.symm x = ⟨t, htn⟩ := Fin.ext heq
          rw [← h1, eα.apply_symm_apply]
        have hlt' : (eα.symm x).val < t + 1 := by omega
        rw [dif_pos hlt', if_pos hxeq, conjPerm_apply]
        have hfin : (⟨(eα.symm x).val, hlt'⟩ : Fin (t + 1)) = Fin.last t := Fin.ext heq
        rw [hfin]
        simp
      · have hne : x ≠ eα ⟨t, htn⟩ := by
          intro hx
          have h1 : eα.symm x = ⟨t, htn⟩ := by rw [hx, eα.symm_apply_apply]
          exact heq (congrArg Fin.val h1)
        have hnlt' : ¬ (eα.symm x).val < t + 1 := by omega
        rw [dif_neg hnlt', if_neg hne]

private lemma prodBlocks_apply_full {α β : Type} {n₁ ℓ : ℕ} (eα : Fin n₁ ≃ α) (eβ : β ≃ Fin ℓ)
    (f : Fin n₁ → Equiv.Perm (Fin ℓ)) (x : α) (b : β) :
    prodBlocks (fun s => if hs : s < n₁ then (sitePermHom (eα ⟨s, hs⟩)).comp (conjPerm eβ.symm) else 1)
      n₁ f (x, b) = (x, eβ.symm (f (eα.symm x) (eβ b))) := by
  rw [prodBlocks_apply eα eβ n₁ le_rfl f x b, dif_pos (eα.symm x).isLt]

private lemma swapExpect_sites {α β : Type} {n₁ ℓ c q : ℕ}
    (eα : Fin n₁ ≃ α) (eβ : β ≃ Fin ℓ)
    (a b : ℕ → α × β) (σ : ℕ → ℝ)
    (u v : ℕ → Fin ℓ) (p : ℕ → ℝ)
    (hunif : ∀ F : Equiv.Perm (Fin ℓ) → ℝ,
      ∑ coin : Fin c → Bool, (∏ i : Fin c, if coin i then p i else 1 - p i) *
        F (Seam.swapProd c u v (Seam.extendCoin coin)) =
          (ℓ.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin ℓ), F π)
    (hbond : ∀ i < q, σ i = 0)
    (hseam_a : ∀ (s : ℕ) (hs : s < n₁) (r : ℕ), r < c →
      a (q + (s * c + r)) = (eα ⟨s, hs⟩, eβ.symm (u r)))
    (hseam_b : ∀ (s : ℕ) (hs : s < n₁) (r : ℕ), r < c →
      b (q + (s * c + r)) = (eα ⟨s, hs⟩, eβ.symm (v r)))
    (hseam_σ : ∀ (s : ℕ), s < n₁ → ∀ (r : ℕ), r < c →
      σ (q + (s * c + r)) = p r)
    (t : ℕ) (ht : t ≤ n₁) (F : Equiv.Perm (α × β) → ℝ) :
    swapExpect a b σ (q + t * c) F =
      ((ℓ.factorial : ℝ) ^ t)⁻¹ *
        ∑ f : Fin t → Equiv.Perm (Fin ℓ),
          F (prodBlocks
            (fun s => if hs : s < n₁ then (sitePermHom (eα ⟨s, hs⟩)).comp (conjPerm eβ.symm) else 1)
            t f) := by
  induction t generalizing F with
  | zero =>
    simp only [Nat.zero_mul, add_zero, pow_zero, inv_one, one_mul]
    rw [swapExpect_zero_prob a b σ q hbond]
    rw [Fintype.sum_eq_single (fun i : Fin 0 => i.elim0)
      (fun g hg => (hg (funext fun i => i.elim0)).elim)]
    rfl
  | succ t ih =>
    have htn : t < n₁ := ht
    have hidx : q + (t + 1) * c = (q + t * c) + c := by ring
    rw [hidx, swapExpect_add]
    set φ : ℕ → Equiv.Perm (Fin ℓ) →* Equiv.Perm (α × β) :=
      fun s => if hs : s < n₁ then (sitePermHom (eα ⟨s, hs⟩)).comp (conjPerm eβ.symm) else 1
    have hσ_eq : ∀ r < c, σ (q + t * c + r) = p r := by
      intro r hr
      rw [Nat.add_assoc]
      exact hseam_σ t htn r hr
    rw [swapExpect_congr (fun _ _ => rfl) (fun _ _ => rfl) hσ_eq]
    rw [swapExpect_map (φ t) u v _ _ p c (by
      intro r hr
      have ha : a (q + t * c + r) = (eα ⟨t, htn⟩, eβ.symm (u r)) := by
        rw [Nat.add_assoc]; exact hseam_a t htn r hr
      have hb : b (q + t * c + r) = (eα ⟨t, htn⟩, eβ.symm (v r)) := by
        rw [Nat.add_assoc]; exact hseam_b t htn r hr
      rw [ha, hb]
      simp only [φ, dif_pos htn, MonoidHom.comp_apply, conjPerm_swap, sitePermHom_swap]
      exact swap_congr_dec _ _)]
    rw [swapExpect_eq_sum]
    have hunif' := hunif (fun π => swapExpect a b σ (q + t * c) (fun ρ => F (φ t π * ρ)))
    have hsum_eq :
        ∑ coin : Fin c → Bool, (∏ i : Fin c, if coin i then p i else 1 - p i) *
          swapExpect a b σ (q + t * c) (fun ρ => F (φ t (prodSwaps u v (extendCoins coin) c) * ρ)) =
        (ℓ.factorial : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin ℓ), swapExpect a b σ (q + t * c) (fun ρ => F (φ t π * ρ)) := by
      rw [← hunif']
      apply Finset.sum_congr rfl
      intro coin _
      rw [seam_swapProd_eq]
      rfl
    rw [hsum_eq]
    simp_rw [ih (Nat.le_of_succ_le ht)]
    have hpow : (ℓ.factorial : ℝ)⁻¹ * ((ℓ.factorial : ℝ) ^ t)⁻¹ = ((ℓ.factorial : ℝ) ^ (t + 1))⁻¹ := by
      rw [pow_succ, mul_inv_rev]
    rw [← Finset.mul_sum, ← mul_assoc, hpow]
    congr 1
    rw [← (finSuccEquiv (Equiv.Perm (Fin ℓ)) t).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    simp only [prodBlocks]
    have h1 : finSuccEquiv (Equiv.Perm (Fin ℓ)) t (π, f) (Fin.last t) = π := by
      simp [finSuccEquiv, Fin.last]
    have h2 : (fun i : Fin t => finSuccEquiv (Equiv.Perm (Fin ℓ)) t (π, f) i.castSucc) = f := by
      funext i
      simp [finSuccEquiv, Fin.castSucc]
    rw [h1, h2]

private def onsiteSlice {α β : Type} (π : Equiv.Perm (α × β))
    (hπ : ∀ p : α × β, (π p).1 = p.1) (x : α) : Equiv.Perm β where
  toFun b := (π (x, b)).2
  invFun b := (π⁻¹ (x, b)).2
  left_inv b := by
    dsimp only
    have h1 : (π (x, b)).1 = x := hπ (x, b)
    have h2 : (x, (π (x, b)).2) = π (x, b) := Prod.ext h1.symm rfl
    rw [h2]; simp
  right_inv b := by
    dsimp only
    have h1 : (π⁻¹ (x, b)).1 = x := by
      have h := hπ (π⁻¹ (x, b))
      simpa using h.symm
    have h2 : (x, (π⁻¹ (x, b)).2) = π⁻¹ (x, b) := Prod.ext h1.symm rfl
    rw [h2]; simp

private lemma onsiteSlice_apply {α β : Type} (π : Equiv.Perm (α × β))
    (hπ : ∀ p : α × β, (π p).1 = p.1) (x : α) (b : β) :
    onsiteSlice π hπ x b = (π (x, b)).2 := rfl

private def onsiteEquiv {B : Type} [Fintype B] (Λ : Finset (Fin d → ℤ))
    {n₁ ℓ : ℕ} (eΛ : Fin n₁ ≃ ↥Λ) (eB : B ≃ Fin ℓ) :
    (Fin n₁ → Equiv.Perm (Fin ℓ)) ≃ {π : Equiv.Perm (Slots (B := B) Λ) // π ∈ onsitePerms B Λ} where
  toFun f :=
    ⟨prodBlocks
      (fun s => if hs : s < n₁ then (sitePermHom (eΛ ⟨s, hs⟩)).comp (conjPerm eB.symm) else 1)
      n₁ f, by
      simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨x, b⟩
      rw [prodBlocks_apply_full]⟩
  invFun π :=
    fun s => conjPerm eB (onsiteSlice π.1 (by
      have h := π.2
      simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h) (eΛ s))
  left_inv f := by
    funext s
    apply Equiv.ext
    intro k
    simp only [conjPerm_apply, onsiteSlice_apply]
    rw [prodBlocks_apply_full]
    simp
  right_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨x, b⟩
    rw [prodBlocks_apply_full]
    simp only [conjPerm_apply, onsiteSlice_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hπ := π.2
    simp only [onsitePerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact Prod.ext (hπ (x, b)).symm rfl

private def orientPair {B : Type} {Λ : Finset (Fin d → ℤ)} (C : FiniteRangeCoupling d)
    (p : Slots (B := B) Λ × Slots (B := B) Λ) : Slots (B := B) Λ × Slots (B := B) Λ :=
  if p.2.1.val - p.1.1.val ∈ C.support then p else (p.2, p.1)

private lemma orientPair_mem {B : Type} {Λ : Finset (Fin d → ℤ)} (C : FiniteRangeCoupling d)
    {p : Slots (B := B) Λ × Slots (B := B) Λ}
    (hp : p.2.1.val - p.1.1.val ∈ C.support ∨ p.1.1.val - p.2.1.val ∈ C.support) :
    (orientPair C p).2.1.val - (orientPair C p).1.1.val ∈ C.support := by
  unfold orientPair
  split_ifs with h
  · exact h
  · exact hp.resolve_left h

private lemma orientPair_eq_iff {B : Type} {Λ : Finset (Fin d → ℤ)} (C : FiniteRangeCoupling d)
    (p : Slots (B := B) Λ × Slots (B := B) Λ) (j j' : Slots (B := B) Λ) :
    ((orientPair C p).1 = j ∧ (orientPair C p).2 = j' ∨
      (orientPair C p).1 = j' ∧ (orientPair C p).2 = j) ↔
    (p = (j, j') ∨ p = (j', j)) := by
  rcases p with ⟨p1, p2⟩
  unfold orientPair
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq] <;> tauto

private lemma div_lt_of_sub_lt {i q n₁ c : ℕ} (hq : ¬ i < q) (hQ : i < q + n₁ * c) :
    (i - q) / c < n₁ := by
  by_contra h
  have hle : n₁ ≤ (i - q) / c := Nat.le_of_not_lt h
  have hmul : n₁ * c ≤ c * ((i - q) / c) := by
    rw [mul_comm c]
    exact Nat.mul_le_mul_right c hle
  have hdm := Nat.div_add_mod (i - q) c
  omega

private lemma mul_add_div_eq {s c r : ℕ} (hr : r < c) : (s * c + r) / c = s := by
  have hdm := Nat.div_add_mod (s * c + r) c
  have hmod : (s * c + r) % c < c := Nat.mod_lt _ (by omega)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ((s * c + r) / c + 1) * c ≤ s * c := Nat.mul_le_mul_right c hlt
    rw [Nat.add_mul, Nat.one_mul, mul_comm ((s * c + r) / c) c] at h1
    omega
  · have h1 : (s + 1) * c ≤ (s * c + r) / c * c := Nat.mul_le_mul_right c hgt
    rw [Nat.add_mul, Nat.one_mul, mul_comm ((s * c + r) / c) c] at h1
    omega

private lemma mul_add_mod_eq {s c r : ℕ} (hr : r < c) : (s * c + r) % c = r := by
  have hdm := Nat.div_add_mod (s * c + r) c
  rw [mul_add_div_eq hr, mul_comm c s] at hdm
  omega

/-- For every volume that contains a bond there is a list of layers for one round. The number of
layers at one site has a bound that depends on the number of slots of a site only. -/
theorem exists_pattern (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] :
    ∃ m₀ : ℕ, ∀ Λ : Finset (Fin d → ℤ), (∃ x ∈ Λ, ∃ v ∈ C.support, x + v ∈ Λ) →
      Nonempty (Pattern C B Λ m₀) := by
  let ℓ : ℕ := Fintype.card B
  have hℓ : 0 < ℓ := Fintype.card_pos
  let eB : B ≃ Fin ℓ := Fintype.equivFin B
  obtain ⟨c, u, v, p, huv, hp, hunif⟩ := Seam.uniform_swaps ℓ hℓ
  refine ⟨c, fun Λ hbond => ?_⟩
  let n₁ : ℕ := Λ.card
  let eΛ : Fin n₁ ≃ ↥Λ := Λ.equivFin.symm
  let ord : Slots (B := B) Λ ≃ Fin (Fintype.card (Slots (B := B) Λ)) :=
    Fintype.equivFin (Slots (B := B) Λ)
  let X : Finset (Slots (B := B) Λ × Slots (B := B) Λ) :=
    Finset.univ.filter fun pair =>
      ord pair.1 < ord pair.2 ∧
        (pair.2.1.val - pair.1.1.val ∈ C.support ∨ pair.1.1.val - pair.2.1.val ∈ C.support)
  let q : ℕ := X.card
  let eX : Fin q ≃ ↥X := X.equivFin.symm
  have h0 : (0 : Fin d → ℤ) ∉ C.support := zero_not_mem_support C
  have hq_pos : 0 < q := by
    obtain ⟨x, hx, d₀, hd₀, hxd⟩ := hbond
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let j₁ : Slots (B := B) Λ := (⟨x, hx⟩, b₀)
    let j₂ : Slots (B := B) Λ := (⟨x + d₀, hxd⟩, b₀)
    have hdiff : j₂.1.val - j₁.1.val ∈ C.support := by
      simpa [j₁, j₂, add_sub_cancel_left] using hd₀
    have hne : j₁ ≠ j₂ := by
      intro heq
      have hsub : j₂.1.val - j₁.1.val = 0 := by rw [heq, sub_self]
      exact h0 (hsub ▸ hdiff)
    have hord_ne : ord j₁ ≠ ord j₂ := fun h => hne (ord.injective h)
    rcases lt_or_gt_of_ne hord_ne with hlt | hgt
    · exact Finset.card_pos.mpr ⟨(j₁, j₂), by
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, Or.inl hdiff⟩⟩
    · exact Finset.card_pos.mpr ⟨(j₂, j₁), by
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hgt, Or.inr hdiff⟩⟩
  let Q : ℕ := q + n₁ * c
  let defPair : Slots (B := B) Λ × Slots (B := B) Λ := orientPair C (eX ⟨0, hq_pos⟩).val
  have hX_mem : ∀ k : Fin q,
      (orientPair C (eX k).val).2.1.val - (orientPair C (eX k).val).1.1.val ∈ C.support := by
    intro k
    have hk := (eX k).property
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact orientPair_mem C hk.2
  let a : ℕ → Slots (B := B) Λ := fun i =>
    if hq : i < q then (orientPair C (eX ⟨i, hq⟩).val).1
    else if hQ : i < Q then
      (eΛ ⟨(i - q) / c, div_lt_of_sub_lt hq hQ⟩, eB.symm (u ((i - q) % c)))
    else defPair.1
  let b : ℕ → Slots (B := B) Λ := fun i =>
    if hq : i < q then (orientPair C (eX ⟨i, hq⟩).val).2
    else if hQ : i < Q then
      (eΛ ⟨(i - q) / c, div_lt_of_sub_lt hq hQ⟩, eB.symm (v ((i - q) % c)))
    else defPair.2
  let w : ℕ → ℝ := fun i =>
    if i < q then C.J ((b i).1.val - (a i).1.val) / C.wSite else 0
  let σ : ℕ → ℝ := fun i =>
    if i < q then 0
    else if i < Q then p ((i - q) % c)
    else 0
  have hbond_supp : ∀ (i : ℕ) (hi : i < q), (b i).1.val - (a i).1.val ∈ C.support := by
    intro i hi
    simp only [a, b, dif_pos hi]
    exact hX_mem ⟨i, hi⟩
  have hbond_site_ne : ∀ (i : ℕ), i < q → (a i).1 ≠ (b i).1 := by
    intro i hi heq
    have hs := hbond_supp i hi
    rw [heq, sub_self] at hs
    exact h0 hs
  have hseam_site_eq : ∀ (i : ℕ), ¬ i < q → i < Q → (a i).1 = (b i).1 := by
    intro i hq hQ
    simp only [a, b, dif_neg hq, dif_pos hQ]
  have hseam_lt : ∀ (s : ℕ), s < n₁ → ∀ (r : ℕ), r < c → q + (s * c + r) < Q := by
    intro s hs r hr
    have h1 : (s + 1) * c ≤ n₁ * c := Nat.mul_le_mul_right c hs
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [Q]
    omega
  have hseam_a : ∀ (s : ℕ) (hs : s < n₁) (r : ℕ), r < c →
      a (q + (s * c + r)) = (eΛ ⟨s, hs⟩, eB.symm (u r)) := by
    intro s hs r hr
    have hq' : ¬ q + (s * c + r) < q := by omega
    have hQ' : q + (s * c + r) < Q := hseam_lt s hs r hr
    simp only [a, dif_neg hq', dif_pos hQ']
    refine Prod.ext (congrArg eΛ (Fin.ext ?_)) (congrArg (fun k => eB.symm (u k)) ?_)
    · dsimp only; rw [Nat.add_sub_cancel_left]; exact mul_add_div_eq hr
    · rw [Nat.add_sub_cancel_left]; exact mul_add_mod_eq hr
  have hseam_b : ∀ (s : ℕ) (hs : s < n₁) (r : ℕ), r < c →
      b (q + (s * c + r)) = (eΛ ⟨s, hs⟩, eB.symm (v r)) := by
    intro s hs r hr
    have hq' : ¬ q + (s * c + r) < q := by omega
    have hQ' : q + (s * c + r) < Q := hseam_lt s hs r hr
    simp only [b, dif_neg hq', dif_pos hQ']
    refine Prod.ext (congrArg eΛ (Fin.ext ?_)) (congrArg (fun k => eB.symm (v k)) ?_)
    · dsimp only; rw [Nat.add_sub_cancel_left]; exact mul_add_div_eq hr
    · rw [Nat.add_sub_cancel_left]; exact mul_add_mod_eq hr
  have hseam_σ : ∀ (s : ℕ), s < n₁ → ∀ (r : ℕ), r < c →
      σ (q + (s * c + r)) = p r := by
    intro s hs r hr
    have hq' : ¬ q + (s * c + r) < q := by omega
    have hQ' : q + (s * c + r) < Q := hseam_lt s hs r hr
    simp only [σ, if_neg hq', if_pos hQ', Nat.add_sub_cancel_left, mul_add_mod_eq hr]
  refine ⟨{
    a := a
    b := b
    w := w
    σ := σ
    q := q
    Q := Q
    round := {
      pos := by dsimp only [Q]; omega
      ne := by
        intro i
        by_cases hq : i < q
        · intro heq
          exact hbond_site_ne i hq (congrArg Prod.fst heq)
        · by_cases hQ : i < Q
          · have hc : 0 < c := by
              by_contra hc0
              have hc0' : c = 0 := by omega
              dsimp only [Q] at hQ
              rw [hc0', Nat.mul_zero, add_zero] at hQ
              exact hq hQ
            simp only [a, b, dif_neg hq, dif_pos hQ]
            intro heq
            have h2 := congrArg Prod.snd heq
            exact huv ((i - q) % c) (Nat.mod_lt _ hc) (eB.symm.injective h2)
          · simp only [a, b, dif_neg hq, dif_neg hQ]
            intro heq
            have hdef := hX_mem ⟨0, hq_pos⟩
            have h1 : defPair.1.1 = defPair.2.1 := congrArg Prod.fst heq
            have h2 : defPair.2.1.val - defPair.1.1.val = 0 := by rw [h1, sub_self]
            exact h0 (h2 ▸ hdef)
      kind := by
        intro i hiQ
        by_cases hq : i < q
        · left
          refine ⟨hbond_supp i hq, ?_, ?_⟩
          · simp [w, hq]
          · simp [σ, hq]
        · right
          refine ⟨hseam_site_eq i hq hiQ, ?_, ?_⟩
          · simp [w, hq]
          · simp only [σ, if_neg hq, if_pos hiQ]
            exact hp _
      once := by
        intro j j' hjj'
        have hne_site : j.1 ≠ j'.1 := by
          intro heq
          rw [heq, sub_self] at hjj'
          exact h0 hjj'
        have hne : j ≠ j' := fun heq => hne_site (congrArg Prod.fst heq)
        have hord_ne : ord j ≠ ord j' := fun h => hne (ord.injective h)
        let pair0 : Slots (B := B) Λ × Slots (B := B) Λ :=
          if ord j < ord j' then (j, j') else (j', j)
        have hpair0_mem : pair0 ∈ X := by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, pair0]
          split_ifs with hlt
          · exact ⟨hlt, Or.inl hjj'⟩
          · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hord_ne.symm, Or.inr hjj'⟩
        let i0 : ℕ := (eX.symm ⟨pair0, hpair0_mem⟩).val
        have hi0_lt_q : i0 < q := (eX.symm ⟨pair0, hpair0_mem⟩).isLt
        refine ⟨i0, ⟨Nat.lt_of_lt_of_le hi0_lt_q (Nat.le_add_right q (n₁ * c)), ?_⟩, ?_⟩
        · simp only [a, b, dif_pos hi0_lt_q]
          have hval : (eX ⟨i0, hi0_lt_q⟩).val = pair0 := by
            have hfin : (⟨i0, hi0_lt_q⟩ : Fin q) = eX.symm ⟨pair0, hpair0_mem⟩ := Fin.ext rfl
            rw [hfin, eX.apply_symm_apply]
          rw [hval, orientPair_eq_iff]
          dsimp only [pair0]
          split_ifs <;> simp
        · intro i ⟨hiQ, hor⟩
          have hiq : i < q := by
            by_contra hnq
            have hsite := hseam_site_eq i hnq hiQ
            rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [ha, hb] at hsite; exact hne_site hsite
            · rw [ha, hb] at hsite; exact hne_site hsite.symm
          simp only [a, b, dif_pos hiq] at hor
          rw [orientPair_eq_iff] at hor
          have hmem := (eX ⟨i, hiq⟩).property
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have heq_pair : (eX ⟨i, hiq⟩).val = pair0 := by
            dsimp only [pair0]
            rcases hor with h1 | h2
            · rw [h1] at hmem
              rw [if_pos hmem.1, h1]
            · rw [h2] at hmem
              rw [if_neg (lt_asymm hmem.1), h2]
          have hsub : eX ⟨i, hiq⟩ = ⟨pair0, hpair0_mem⟩ := Subtype.ext heq_pair
          have hfin : (⟨i, hiq⟩ : Fin q) = eX.symm ⟨pair0, hpair0_mem⟩ :=
            eX.injective (by rw [hsub, eX.apply_symm_apply])
          exact congrArg Fin.val hfin
      few := by
        intro u₀
        let s : Fin n₁ := eΛ.symm u₀
        have hsub : ((Finset.range Q).filter fun i => (a i).1 = u₀ ∧ (b i).1 = u₀) ⊆
            (Finset.range c).image (fun r => q + (s.val * c + r)) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          obtain ⟨hiQ, hai, hbi⟩ := hi
          have hnq : ¬ i < q := by
            intro hiq
            exact hbond_site_ne i hiq (hai.trans hbi.symm)
          have hc : 0 < c := by
            by_contra hc0
            have hc0' : c = 0 := by omega
            dsimp only [Q] at hiQ
            rw [hc0', Nat.mul_zero, add_zero] at hiQ
            exact hnq hiQ
          have hdiv : (i - q) / c = s.val := by
            simp only [a, dif_neg hnq, dif_pos hiQ] at hai
            have hfin : (⟨(i - q) / c, div_lt_of_sub_lt hnq hiQ⟩ : Fin n₁) = s := by
              apply eΛ.injective
              rw [hai]
              simp [s]
            exact congrArg Fin.val hfin
          refine Finset.mem_image.mpr ⟨(i - q) % c, Finset.mem_range.mpr (Nat.mod_lt _ hc), ?_⟩
          have hdm := Nat.div_add_mod (i - q) c
          rw [hdiv, mul_comm c s.val] at hdm
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq (Finset.card_range c)))
      seam := by
        intro F
        rw [← swapExpect_eq_sum]
        have hsites := swapExpect_sites eΛ eB a b σ u v p hunif
          (fun i hi => by simp [σ, hi]) hseam_a hseam_b hseam_σ n₁ le_rfl F
        dsimp only [Q]
        rw [hsites]
        have hcard : (onsitePerms B Λ).card = ℓ.factorial ^ n₁ := by
          rw [← Fintype.card_coe, ← Fintype.card_congr (onsiteEquiv Λ eΛ eB),
            Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
        have hsum : ∑ f : Fin n₁ → Equiv.Perm (Fin ℓ),
            F (prodBlocks
              (fun s => if hs : s < n₁ then (sitePermHom (eΛ ⟨s, hs⟩)).comp (conjPerm eB.symm) else 1)
              n₁ f) =
            ∑ π ∈ onsitePerms B Λ, F π := by
          rw [← Finset.sum_coe_sort (onsitePerms B Λ) F]
          exact Fintype.sum_equiv (onsiteEquiv Λ eΛ eB) _ (fun π => F π.1) (fun _ => rfl)
        rw [hcard, Nat.cast_pow, hsum]
    }
    q_pos := hq_pos
    le := Nat.le_add_right q (n₁ * c)
    first := by
      intro i hiQ
      constructor
      · exact hbond_site_ne i
      · intro hne
        by_contra hnq
        exact hne (hseam_site_eq i hnq hiQ)
  }⟩

end HeisenbergDyson
