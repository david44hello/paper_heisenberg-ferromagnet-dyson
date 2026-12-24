-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusMesh

@[expose] public section

/-!
# Marks on the torus

A mark is a chosen exchange over a bond. Three things can disturb the comparison of neighboring holes near
a site: a ball with too many sites without a hole, a long chain of marks that is monotone in time, and two
marks, or a mark and the end of the period, that are close to each other in time. The probability of the
last two at many separated sites is a product.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Torus.TorusRound

variable {k : ℕ} {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ}
  {c₀ w₀ : ℝ} (P : TorusRound C L B m₀ c₀ w₀) (r : ℕ)

/-- The probability of the coins `base` on the mesh with `r` rounds. -/
def mass (δ θ : ℝ) (base : Fin (P.last r + 1) → Bool) : ℝ :=
  layerMass (finRotate (P.last r + 1)) (P.ma r) (P.mb r) (Field.outer (realSlots (k + 1) L B))
    (P.rate r δ θ) base

/-- The slots at the time `0` whose strand meets a stationary partner. -/
def holes (base : Fin (P.last r + 1) → Bool) : Set (TSlots (k + 1) L B) :=
  holeCut (finRotate (P.last r + 1)) (fun t => Equiv.swap (P.ma r t) (P.mb r t)) base
    (Field.outer (realSlots (k + 1) L B)) 0

/-- A chosen exchange over a bond. -/
def Mark (base : Fin (P.last r + 1) → Bool) (t : Fin (P.last r + 1)) : Prop :=
  t.val % P.Q < P.q ∧ base t = true

/-- The layer `t` acts on the site `x`. -/
def At (t : Fin (P.last r + 1)) (x : TorusSite (k + 1) L) : Prop :=
  (P.ma r t).1 = x ∨ (P.mb r t).1 = x

/-- The round of the layer `t`. -/
def round (t : Fin (P.last r + 1)) : ℕ := t.val / P.Q

/-- The ball of radius `M` around `x` has at least `2 d` sites without a hole. -/
def Thin (base : Fin (P.last r + 1) → Bool) (M : ℕ) (x : TorusSite (k + 1) L) : Prop :=
  ∃ A : Finset (TorusSite (k + 1) L), A.card = 2 * (k + 1) ∧
    ∀ w ∈ A, dist (pos w) (pos x) ≤ M ∧ ¬ Free (P.holes r base) w

/-- `J` marks in the order of time, or in the reversed order, the first one at `x` and each one with a
common site with the next one. -/
def Chain (base : Fin (P.last r + 1) → Bool) (J : ℕ) (x : TorusSite (k + 1) L) : Prop :=
  ∃ t : Fin J → Fin (P.last r + 1), (StrictMono t ∨ StrictAnti t) ∧ (∀ i, P.Mark r base (t i)) ∧
    (∀ h : 0 < J, P.At r (t ⟨0, h⟩) x) ∧
    ∀ (i : ℕ) (h : i + 1 < J), ∃ w, P.At r (t ⟨i, by omega⟩) w ∧ P.At r (t ⟨i + 1, h⟩) w

/-- A mark at `x` in the first or the last `h` rounds, or less than `h` rounds from another mark at
distance at most `D`. -/
def Flag (base : Fin (P.last r + 1) → Bool) (D h : ℕ) (x : TorusSite (k + 1) L) : Prop :=
  ∃ t, P.Mark r base t ∧ P.At r t x ∧ (P.round r t < h ∨ r ≤ P.round r t + h ∨
    ∃ t', t' ≠ t ∧ P.Mark r base t' ∧ (∃ w, dist (pos w) (pos x) ≤ D ∧ P.At r t' w) ∧
      P.round r t < P.round r t' + h ∧ P.round r t' < P.round r t + h)

/-- One of the three disturbances near `x`. -/
def BadNear (base : Fin (P.last r + 1) → Bool) (M J D h : ℕ) (x : TorusSite (k + 1) L) : Prop :=
  ∃ y, dist (pos y) (pos x) ≤ D ∧ (P.Thin r base M y ∨ P.Chain r base J y ∨ P.Flag r base D h y)

/-- No coin has the probability zero, and a round has at most one mark. -/
def Sane (δ θ : ℝ) (base : Fin (P.last r + 1) → Bool) : Prop :=
  (∀ t, P.rate r δ θ t = 0 → base t = false) ∧
    ∀ t t', P.Mark r base t → P.Mark r base t' → P.round r t = P.round r t' → t = t'

section Helpers

private lemma sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 : (∑ x ∈ s ∪ t, f x) + ∑ x ∈ s ∩ t, f x = (∑ x ∈ s, f x) + ∑ x ∈ t, f x :=
    Finset.sum_union_inter
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (g : ι → Finset α)
    (f : α → ℝ) (hf : ∀ i ∈ s, ∀ x ∈ g i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ i ∈ s, ∑ x ∈ g i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ g a ∪ s.biUnion g, f x ≤
        (∑ x ∈ g a, f x) + ∑ x ∈ s.biUnion g, f x :=
      sum_union_le _ _ _ fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have h2 := ih fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx
    linarith

private lemma sum_image_le {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) (f : β → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f (g x)) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    have h1 : 0 ≤ f (g a) := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    by_cases hga : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hga]
      linarith
    · rw [Finset.sum_insert hga]
      linarith

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      hfs hga

private lemma family_bound_aux {T ι : Type*} [DecidableEq T] [Fintype (T → Bool)]
    (μ : (T → Bool) → ℝ) (hμ : ∀ c, 0 ≤ μ c)
    (u : T → ℝ)
    (hdom : ∀ A : Finset T,
      (∑ c : T → Bool, μ c * (if ∀ t ∈ A, c t = true then (1 : ℝ) else 0)) ≤ ∏ t ∈ A, u t)
    (F : Finset ι) (W : ι → Finset (Finset T))
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ A ∈ W x, ∀ A' ∈ W y, Disjoint A A') :
    ∀ A₀ : Finset T, (∀ x ∈ F, ∀ A ∈ W x, Disjoint A₀ A) →
      (∑ c : T → Bool, μ c * (if (∀ t ∈ A₀, c t = true) ∧
          (∀ x ∈ F, ∃ A ∈ W x, ∀ t ∈ A, c t = true) then (1 : ℝ) else 0)) ≤
        (∏ t ∈ A₀, u t) * ∏ x ∈ F, ∑ A ∈ W x, ∏ t ∈ A, u t := by
  induction F using Finset.induction_on with
  | empty =>
    intro A₀ _
    calc
      ∑ c : T → Bool, μ c * (if (∀ t ∈ A₀, c t = true) ∧
          (∀ x ∈ (∅ : Finset ι), ∃ A ∈ W x, ∀ t ∈ A, c t = true) then (1 : ℝ) else 0)
          = ∑ c : T → Bool, μ c * (if ∀ t ∈ A₀, c t = true then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases h : ∀ t ∈ A₀, c t = true
            · simp [h]
            · simp [h]
      _ ≤ ∏ t ∈ A₀, u t := hdom A₀
      _ = (∏ t ∈ A₀, u t) * ∏ x ∈ (∅ : Finset ι), ∑ A ∈ W x, ∏ t ∈ A, u t := by simp
  | insert a s ha ih =>
    intro A₀ hA₀
    have hdisj_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ A ∈ W x, ∀ A' ∈ W y, Disjoint A A' :=
      fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hpt : ∀ c : T → Bool,
        (if (∀ t ∈ A₀, c t = true) ∧ (∀ x ∈ insert a s, ∃ A ∈ W x, ∀ t ∈ A, c t = true)
          then (1 : ℝ) else 0) ≤
        ∑ A ∈ W a, if (∀ t ∈ A₀ ∪ A, c t = true) ∧ (∀ x ∈ s, ∃ A' ∈ W x, ∀ t ∈ A', c t = true)
          then (1 : ℝ) else 0 := by
      intro c
      by_cases hc : (∀ t ∈ A₀, c t = true) ∧ (∀ x ∈ insert a s, ∃ A ∈ W x, ∀ t ∈ A, c t = true)
      · rw [if_pos hc]
        obtain ⟨h0, h1⟩ := hc
        obtain ⟨A, hA, hAc⟩ := h1 a (Finset.mem_insert_self a s)
        have hcond : (∀ t ∈ A₀ ∪ A, c t = true) ∧ (∀ x ∈ s, ∃ A' ∈ W x, ∀ t ∈ A', c t = true) := by
          refine ⟨fun t ht => ?_, fun x hx => h1 x (Finset.mem_insert_of_mem hx)⟩
          rcases Finset.mem_union.mp ht with ht | ht
          · exact h0 t ht
          · exact hAc t ht
        have hle := Finset.single_le_sum
          (f := fun A => if (∀ t ∈ A₀ ∪ A, c t = true) ∧
              (∀ x ∈ s, ∃ A' ∈ W x, ∀ t ∈ A', c t = true) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hA
        rw [if_pos hcond] at hle
        exact hle
      · rw [if_neg hc]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc
      ∑ c : T → Bool, μ c * (if (∀ t ∈ A₀, c t = true) ∧
          (∀ x ∈ insert a s, ∃ A ∈ W x, ∀ t ∈ A, c t = true) then (1 : ℝ) else 0)
          ≤ ∑ c : T → Bool, μ c * ∑ A ∈ W a, if (∀ t ∈ A₀ ∪ A, c t = true) ∧
              (∀ x ∈ s, ∃ A' ∈ W x, ∀ t ∈ A', c t = true) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (hμ c)
      _ = ∑ c : T → Bool, ∑ A ∈ W a, μ c * (if (∀ t ∈ A₀ ∪ A, c t = true) ∧
            (∀ x ∈ s, ∃ A' ∈ W x, ∀ t ∈ A', c t = true) then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.mul_sum]
      _ = ∑ A ∈ W a, ∑ c : T → Bool, μ c * (if (∀ t ∈ A₀ ∪ A, c t = true) ∧
            (∀ x ∈ s, ∃ A' ∈ W x, ∀ t ∈ A', c t = true) then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ A ∈ W a, (∏ t ∈ A₀ ∪ A, u t) * ∏ x ∈ s, ∑ A' ∈ W x, ∏ t ∈ A', u t := by
            apply Finset.sum_le_sum
            intro A hA
            apply ih hdisj_s (A₀ ∪ A)
            intro x hx A' hA'
            rw [Finset.disjoint_union_left]
            exact ⟨hA₀ x (Finset.mem_insert_of_mem hx) A' hA',
              hdisj a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
                (fun h => ha (h ▸ hx)) A hA A' hA'⟩
      _ = ∑ A ∈ W a, ((∏ t ∈ A₀, u t) * ∏ t ∈ A, u t) * ∏ x ∈ s, ∑ A' ∈ W x, ∏ t ∈ A', u t := by
            apply Finset.sum_congr rfl
            intro A hA
            rw [Finset.prod_union (hA₀ a (Finset.mem_insert_self a s) A hA)]
      _ = (∏ t ∈ A₀, u t) * ∏ x ∈ insert a s, ∑ A ∈ W x, ∏ t ∈ A, u t := by
            rw [Finset.prod_insert ha, ← Finset.sum_mul, ← Finset.mul_sum]
            ring

private lemma family_bound {T ι : Type*} [DecidableEq T] [Fintype (T → Bool)]
    (μ : (T → Bool) → ℝ) (hμ : ∀ c, 0 ≤ μ c)
    (u : T → ℝ)
    (hdom : ∀ A : Finset T,
      (∑ c : T → Bool, μ c * (if ∀ t ∈ A, c t = true then (1 : ℝ) else 0)) ≤ ∏ t ∈ A, u t)
    (F : Finset ι) (W : ι → Finset (Finset T))
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ A ∈ W x, ∀ A' ∈ W y, Disjoint A A')
    (ind : (T → Bool) → ℝ)
    (hind_le : ∀ c, ind c ≤ 1)
    (hind_zero : ∀ c, (¬ ∀ x ∈ F, ∃ A ∈ W x, ∀ t ∈ A, c t = true) → ind c ≤ 0) :
    (∑ c : T → Bool, μ c * ind c) ≤
      ∏ x ∈ F, ∑ A ∈ W x, ∏ t ∈ A, u t := by
  calc
    ∑ c : T → Bool, μ c * ind c
        ≤ ∑ c : T → Bool, μ c * (if (∀ t ∈ (∅ : Finset T), c t = true) ∧
            (∀ x ∈ F, ∃ A ∈ W x, ∀ t ∈ A, c t = true) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro c _
          apply mul_le_mul_of_nonneg_left _ (hμ c)
          by_cases h : ∀ x ∈ F, ∃ A ∈ W x, ∀ t ∈ A, c t = true
          · rw [if_pos ⟨by simp, h⟩]
            exact hind_le c
          · rw [if_neg (fun hc => h hc.2)]
            exact hind_zero c h
    _ ≤ (∏ t ∈ (∅ : Finset T), u t) * ∏ x ∈ F, ∑ A ∈ W x, ∏ t ∈ A, u t :=
          family_bound_aux μ hμ u hdom F W hdisj ∅ (by simp)
    _ = ∏ x ∈ F, ∑ A ∈ W x, ∏ t ∈ A, u t := by simp

private lemma union_bound {T : Type*} [DecidableEq T] [Fintype (T → Bool)]
    (μ : (T → Bool) → ℝ) (hμ : ∀ c, 0 ≤ μ c)
    (u : T → ℝ)
    (hdom : ∀ A : Finset T,
      (∑ c : T → Bool, μ c * (if ∀ t ∈ A, c t = true then (1 : ℝ) else 0)) ≤ ∏ t ∈ A, u t)
    (W : Finset (Finset T))
    (ind : (T → Bool) → ℝ)
    (hind_le : ∀ c, ind c ≤ 1)
    (hind_zero : ∀ c, (¬ ∃ A ∈ W, ∀ t ∈ A, c t = true) → ind c ≤ 0) :
    (∑ c : T → Bool, μ c * ind c) ≤
      ∑ A ∈ W, ∏ t ∈ A, u t := by
  have h := family_bound μ hμ u hdom ({()} : Finset Unit) (fun _ => W) (by simp) ind hind_le
    (fun c hc => hind_zero c fun ⟨A, hA, hAc⟩ => hc fun _ _ => ⟨A, hA, hAc⟩)
  rw [Finset.prod_singleton] at h
  exact h

private lemma sum_Ico_choose_le (ρ m J : ℕ) :
    ∑ ρ' ∈ Finset.Ico ρ (ρ + m), ((ρ + m) - ρ' + J).choose J ≤ (m + (J + 1)).choose (J + 1) := by
  induction m generalizing ρ with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico ρ (ρ + (m + 1)) = insert ρ (Finset.Ico (ρ + 1) (ρ + (m + 1))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : ρ + (m + 1) - ρ + J = m + (J + 1) := by omega
    have h2 : ρ + (m + 1) = (ρ + 1) + m := by omega
    rw [h1, h2]
    have h3 := ih (ρ + 1)
    have h4 : (m + 1) + (J + 1) = (m + (J + 1)) + 1 := by omega
    rw [h4, Nat.choose_succ_succ]
    exact Nat.add_le_add_left h3 _

private lemma sum_range_choose_le (m J : ℕ) :
    ∑ ρ' ∈ Finset.range m, (ρ' + 1 + J).choose J ≤ (m + (J + 1)).choose (J + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : m + 1 + J = m + (J + 1) := by omega
    have h2 : (m + 1) + (J + 1) = (m + (J + 1)) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm ((m + (J + 1)).choose J)]
    exact Nat.add_le_add_right ih _

private lemma succ_mul_choose_eq' (n m : ℕ) :
    (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have h0 : Nat.choose 1 (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 : (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) := ih m
      have h2 : (n + 1) * n.choose (m + 1) = (n + 1).choose (m + 2) * (m + 2) := ih (m + 1)
      have hc1 : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
        Nat.choose_succ_succ n m
      have hc2 : (n + 2).choose (m + 2) = (n + 1).choose (m + 1) + (n + 1).choose (m + 2) :=
        Nat.choose_succ_succ (n + 1) (m + 1)
      calc
        (n + 2) * (n + 1).choose (m + 1)
            = (n + 1) * (n + 1).choose (m + 1) + (n + 1).choose (m + 1) := by ring
        _ = (n + 1) * (n.choose m + n.choose (m + 1)) + (n + 1).choose (m + 1) := by rw [hc1]
        _ = (n + 1) * n.choose m + (n + 1) * n.choose (m + 1) + (n + 1).choose (m + 1) := by ring
        _ = (n + 1).choose (m + 1) * (m + 1) + (n + 1).choose (m + 2) * (m + 2) +
              (n + 1).choose (m + 1) := by rw [h1, h2]
        _ = ((n + 1).choose (m + 1) + (n + 1).choose (m + 2)) * (m + 2) := by ring
        _ = (n + 2).choose (m + 2) * (m + 2) := by rw [hc2]

private lemma choose_mul_factorial_le_pow (n m : ℕ) :
    n.choose m * m.factorial ≤ n ^ m := by
  induction n generalizing m with
  | zero => cases m <;> simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      calc
        (n + 1).choose (m + 1) * (m + 1).factorial
            = (n + 1).choose (m + 1) * ((m + 1) * m.factorial) := by rw [Nat.factorial_succ]
        _ = ((n + 1).choose (m + 1) * (m + 1)) * m.factorial := by ring
        _ = ((n + 1) * n.choose m) * m.factorial := by rw [← succ_mul_choose_eq']
        _ = (n + 1) * (n.choose m * m.factorial) := by ring
        _ ≤ (n + 1) * n ^ m := Nat.mul_le_mul_left (n + 1) (ih m)
        _ ≤ (n + 1) * (n + 1) ^ m :=
            Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) m)
        _ = (n + 1) ^ (m + 1) := by rw [pow_succ']

private lemma choose_le_pow_div_real (n m : ℕ) :
    (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  exact_mod_cast choose_mul_factorial_le_pow n m

private lemma norm_le_range {u : Fin (k + 1) → ℤ} (hu : u ∈ C.support) :
    ‖u‖ ≤ (C.range : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  have h1 : (u j).natAbs ≤ C.range :=
    le_trans (Finset.le_sup (f := fun j : Fin (k + 1) => (u j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun v => Finset.univ.sup fun j => (v j).natAbs) hu)
  have h2 : ‖u j‖ = ((u j).natAbs : ℝ) := by
    rw [Int.norm_eq_abs]
    cases u j with
    | ofNat n => simp
    | negSucc n =>
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      rfl
  rw [h2]
  exact_mod_cast h1

private def siteBall [NeZero L] (D : ℕ) (x : TorusSite (k + 1) L) :
    Finset (TorusSite (k + 1) L) :=
  Finset.univ.filter fun y => dist (pos y) (pos x) ≤ (D : ℝ)

private lemma card_siteBall_le [NeZero L] {D : ℕ} (hD : 1 ≤ D) (x : TorusSite (k + 1) L) :
    ((siteBall D x).card : ℝ) ≤ (3 * (D : ℝ)) ^ (k + 1) := by
  let box : Finset (Fin (k + 1) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(D : ℤ)) (D : ℤ)
  have hsub : siteBall D x ⊆ box.image (move x) := by
    intro y hy
    simp only [siteBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨z, hzy, hzn⟩ := exists_move x y
    rw [Finset.mem_image]
    refine ⟨z, ?_, hzy⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hj : |(z j : ℝ)| ≤ (D : ℝ) := by
      rw [← Int.norm_eq_abs]
      exact le_trans (norm_le_pi_norm z j) (hzn.symm ▸ hy)
    have hj' := abs_le.mp hj
    exact ⟨by exact_mod_cast hj'.1, by exact_mod_cast hj'.2⟩
  have hIcc : (Finset.Icc (-(D : ℤ)) (D : ℤ)).card = 2 * D + 1 := by
    rw [Int.card_Icc]
    omega
  have hbox : box.card = (2 * D + 1) ^ (k + 1) := by
    simp [box, Fintype.card_piFinset, hIcc]
  have hcard : (siteBall D x).card ≤ (3 * D) ^ (k + 1) := by
    calc
      (siteBall D x).card ≤ (box.image (move x)).card := Finset.card_le_card hsub
      _ ≤ box.card := Finset.card_image_le
      _ = (2 * D + 1) ^ (k + 1) := hbox
      _ ≤ (3 * D) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  have hcardR : ((siteBall D x).card : ℝ) ≤ ((3 * D : ℕ) : ℝ) ^ (k + 1) := by
    exact_mod_cast hcard
  simpa [Nat.cast_mul] using hcardR

private lemma Q_pos : 0 < P.Q := by
  unfold Q
  have := P.q_pos
  omega

private lemma last_add_one_of_pos (hr : 0 < r) : P.last r + 1 = r * P.Q := by
  unfold last
  have hpos : 1 ≤ r * P.Q := Nat.mul_pos hr P.Q_pos
  omega

private lemma eq_zero_of_r_zero (t : Fin (P.last 0 + 1)) :
    t = ⟨0, Nat.succ_pos _⟩ := by
  apply Fin.ext
  have ht : t.val < P.last 0 + 1 := t.isLt
  have hl : P.last 0 = 0 := by simp [last]
  change t.val = 0
  omega

private lemma round_lt (hr : 0 < r) (t : Fin (P.last r + 1)) : P.round r t < r := by
  unfold round
  have ht : t.val < r * P.Q := by
    rw [← P.last_add_one_of_pos r hr]
    exact t.isLt
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private lemma rate_unit (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (t : Fin (P.last r + 1)) :
    0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1 := by
  unfold rate
  split_ifs with h1 h2 h3
  · have hw0 := P.pattern.nonneg (t.val % P.Q) h1
    have hw1 := P.pattern.le_one (t.val % P.Q) h1
    constructor <;> nlinarith
  · have hlt : t.val % P.Q - P.q < P.c := by omega
    rcases (P.seam (t.val % P.Q - P.q) hlt).2.2.2 with h0 | ⟨hs1, hs2⟩
    · rw [h0]; norm_num
    · constructor <;> linarith
  · exact ⟨hθ, hθ1⟩
  · norm_num

private lemma mass_nonneg (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (base : Fin (P.last r + 1) → Bool) :
    0 ≤ P.mass r δ θ base :=
  layerMass_nonneg _ _ _ _ _ (P.rate_unit r hc₀ hδ hδ2 hθ hθ1) base

private lemma mass_sum (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ base, P.mass r δ θ base = 1 := by
  have h := layerMass_sum (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
    (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ)
    (P.rate_unit r hc₀ hδ hδ2 hθ hθ1)
  rw [← h]
  exact Finset.sum_congr (by ext c; simp) (fun _ _ => rfl)

private lemma mass_factorial_bound [NeZero L] (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (A : Finset (Fin (P.last r + 1))) :
    (∑ base, P.mass r δ θ base * (if ∀ t ∈ A, base t = true then (1 : ℝ) else 0)) ≤
      ∏ t ∈ A, 2 * P.rate r δ θ t := by
  have h := layer_factorial_bound (finRotate (P.last r + 1)) (P.ma r) (P.mb r)
    (Field.outer (realSlots (k + 1) L B)) (P.rate r δ θ)
    (P.rate_unit r hc₀ hδ hδ2 hθ hθ1) A
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr (by ext c; simp)
  intro base _
  unfold mass
  by_cases hA : ∀ t ∈ A, base t = true
  · simp [hA]
  · simp [hA]

private lemma two_mul_rate_bond {δ θ : ℝ} (hδ : 0 ≤ δ) {t : Fin (P.last r + 1)}
    (ht : t.val % P.Q < P.q) :
    0 ≤ 2 * P.rate r δ θ t ∧ 2 * P.rate r δ θ t ≤ δ := by
  have hr : 2 * P.rate r δ θ t = δ * P.w (t.val % P.Q) := by
    unfold rate
    rw [if_pos ht]
    ring
  rw [hr]
  have hw0 := P.pattern.nonneg (t.val % P.Q) ht
  have hw1 := P.pattern.le_one (t.val % P.Q) ht
  exact ⟨mul_nonneg hδ hw0, mul_le_of_le_one_right hδ hw1⟩

private lemma bond_dist_le [NeZero L] {t : Fin (P.last r + 1)} (ht : t.val % P.Q < P.q) :
    dist (pos (P.ma r t).1) (pos (P.mb r t).1) ≤ (C.range : ℝ) := by
  obtain ⟨u, hu, hub⟩ := P.pattern.bond (t.val % P.Q) ht
  change (P.mb r t).1 = move (P.ma r t).1 u at hub
  calc
    dist (pos (P.ma r t).1) (pos (P.mb r t).1)
        = dist (pos (move (P.ma r t).1 0)) (pos (move (P.ma r t).1 u)) := by
          rw [move_zero, hub]
    _ ≤ ‖(0 : Fin (k + 1) → ℤ) - u‖ := dist_move_le (P.ma r t).1 0 u
    _ = ‖u‖ := by rw [zero_sub, norm_neg]
    _ ≤ (C.range : ℝ) := norm_le_range hu

private lemma at_dist_le [NeZero L] {t : Fin (P.last r + 1)} (ht : t.val % P.Q < P.q)
    {x y : TorusSite (k + 1) L} (hx : P.At r t x) (hy : P.At r t y) :
    dist (pos x) (pos y) ≤ (C.range : ℝ) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact P.bond_dist_le r ht
  · rw [dist_comm]; exact P.bond_dist_le r ht
  · simp

variable (C B) in
private def degBound : ℕ := 2 * C.support.card * Fintype.card B * Fintype.card B

private lemma card_bond_indices_le (y : TorusSite (k + 1) L) :
    ((Finset.range P.q).filter fun j => (P.a j).1 = y ∨ (P.b j).1 = y).card ≤ degBound C B := by
  have hsub : ((Finset.range P.q).filter fun j => (P.a j).1 = y ∨ (P.b j).1 = y) ⊆
      Finset.univ.biUnion fun b : B =>
        (Finset.range P.q).filter fun j => P.a j = (y, Sum.inl b) ∨ P.b j = (y, Sum.inl b) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_biUnion]
    rcases hj.2 with ha | hb
    · obtain ⟨b, hba⟩ := (P.pattern.real j hj.1).1
      refine ⟨b, Finset.mem_univ b, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.1, Or.inl (Prod.ext ha hba)⟩
    · obtain ⟨b, hbb⟩ := (P.pattern.real j hj.1).2
      refine ⟨b, Finset.mem_univ b, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.1, Or.inr (Prod.ext hb hbb)⟩
  calc
    ((Finset.range P.q).filter fun j => (P.a j).1 = y ∨ (P.b j).1 = y).card
        ≤ (Finset.univ.biUnion fun b : B =>
            (Finset.range P.q).filter fun j =>
              P.a j = (y, Sum.inl b) ∨ P.b j = (y, Sum.inl b)).card := Finset.card_le_card hsub
    _ ≤ ∑ b : B, ((Finset.range P.q).filter fun j =>
            P.a j = (y, Sum.inl b) ∨ P.b j = (y, Sum.inl b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : B, 2 * C.support.card * Fintype.card B :=
          Finset.sum_le_sum fun b _ => P.pattern.degree (y, Sum.inl b)
    _ = degBound C B := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          unfold degBound
          ring

private def roundBondAt (ρ : ℕ) (y : TorusSite (k + 1) L) : Finset (Fin (P.last r + 1)) :=
  Finset.univ.filter fun t => t.val % P.Q < P.q ∧ P.round r t = ρ ∧ P.At r t y

private def bondAt (y : TorusSite (k + 1) L) : Finset (Fin (P.last r + 1)) :=
  Finset.univ.filter fun t => t.val % P.Q < P.q ∧ P.At r t y

private lemma sum_roundBondAt_le (ρ : ℕ) (y : TorusSite (k + 1) L) {δ θ : ℝ} (hδ : 0 ≤ δ) :
    ∑ t ∈ P.roundBondAt r ρ y, 2 * P.rate r δ θ t ≤ (degBound C B : ℝ) * δ := by
  have hcard : (P.roundBondAt r ρ y).card ≤ degBound C B := by
    refine le_trans ?_ (P.card_bond_indices_le y)
    refine Finset.card_le_card_of_injOn (fun t : Fin (P.last r + 1) => t.val % P.Q) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨ht.1, ht.2.2⟩
    · intro t₁ ht₁ t₂ ht₂ hmod
      simp only [Finset.mem_coe, roundBondAt, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht₁ ht₂
      apply Fin.ext
      have hdiv : t₁.val / P.Q = t₂.val / P.Q := ht₁.2.1.trans ht₂.2.1.symm
      have hmod' : t₁.val % P.Q = t₂.val % P.Q := hmod
      rw [← Nat.div_add_mod t₁.val P.Q, ← Nat.div_add_mod t₂.val P.Q, hdiv, hmod']
  calc
    ∑ t ∈ P.roundBondAt r ρ y, 2 * P.rate r δ θ t
        ≤ ∑ _t ∈ P.roundBondAt r ρ y, δ := by
          apply Finset.sum_le_sum
          intro t ht
          simp only [roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact (P.two_mul_rate_bond r hδ ht.1).2
    _ = ((P.roundBondAt r ρ y).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (degBound C B : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ

private lemma sum_bondAt_rounds_le (Rset : Finset ℕ) (y : TorusSite (k + 1) L)
    {δ θ : ℝ} (hδ : 0 ≤ δ) :
    ∑ t ∈ (P.bondAt r y).filter (fun t => P.round r t ∈ Rset), 2 * P.rate r δ θ t ≤
      (Rset.card : ℝ) * ((degBound C B : ℝ) * δ) := by
  have heq : (P.bondAt r y).filter (fun t => P.round r t ∈ Rset) =
      Rset.biUnion fun ρ => P.roundBondAt r ρ y := by
    ext t
    simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and, Finset.mem_biUnion,
      roundBondAt]
    constructor
    · intro ⟨⟨hb, ha⟩, hR⟩
      exact ⟨P.round r t, hR, hb, rfl, ha⟩
    · rintro ⟨ρ, hR, hb, rfl, ha⟩
      exact ⟨⟨hb, ha⟩, hR⟩
  have hdisj : (Rset : Set ℕ).PairwiseDisjoint fun ρ => P.roundBondAt r ρ y := by
    intro ρ₁ _ ρ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hne (ht1.2.1.symm.trans ht2.2.1)
  rw [heq, Finset.sum_biUnion hdisj]
  calc
    ∑ ρ ∈ Rset, ∑ t ∈ P.roundBondAt r ρ y, 2 * P.rate r δ θ t
        ≤ ∑ _ρ ∈ Rset, (degBound C B : ℝ) * δ :=
          Finset.sum_le_sum fun ρ _ => P.sum_roundBondAt_le r ρ y hδ
    _ = (Rset.card : ℝ) * ((degBound C B : ℝ) * δ) := by rw [Finset.sum_const, nsmul_eq_mul]

private def flagSingle (h : ℕ) (x : TorusSite (k + 1) L) : Finset (Fin (P.last r + 1)) :=
  (P.bondAt r x).filter fun t => P.round r t < h ∨ r ≤ P.round r t + h

private def flagPairs (D h : ℕ) (x : TorusSite (k + 1) L) :
    Finset (Fin (P.last r + 1) × Fin (P.last r + 1)) :=
  (P.bondAt r x ×ˢ Finset.univ).filter fun p =>
    p.2 ≠ p.1 ∧ p.2.val % P.Q < P.q ∧
      (∃ w, dist (pos w) (pos x) ≤ (D : ℝ) ∧ P.At r p.2 w) ∧
      P.round r p.1 < P.round r p.2 + h ∧ P.round r p.2 < P.round r p.1 + h

private def flagSingleSets (h : ℕ) (x : TorusSite (k + 1) L) :
    Finset (Finset (Fin (P.last r + 1))) :=
  (P.flagSingle r h x).image fun t => ({t} : Finset (Fin (P.last r + 1)))

private def flagPairSets (D h : ℕ) (x : TorusSite (k + 1) L) :
    Finset (Finset (Fin (P.last r + 1))) :=
  (P.flagPairs r D h x).image fun p => ({p.1, p.2} : Finset (Fin (P.last r + 1)))

private def flagWitnesses (D h : ℕ) (x : TorusSite (k + 1) L) :
    Finset (Finset (Fin (P.last r + 1))) :=
  P.flagSingleSets r h x ∪ P.flagPairSets r D h x

variable (C B) in
private def flagConst : ℝ :=
  2 * (degBound C B : ℝ) + 1 + 2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2

private lemma flag_imp_exists_witness {base : Fin (P.last r + 1) → Bool} {D h : ℕ}
    {x : TorusSite (k + 1) L} (hf : P.Flag r base D h x) :
    ∃ A ∈ P.flagWitnesses r D h x, ∀ t ∈ A, base t = true := by
  obtain ⟨t, htM, htx, hcase⟩ := hf
  rcases hcase with h1 | h2 | ⟨t', hne, ht'M, hw, hr1, hr2⟩
  · refine ⟨{t}, ?_, fun s hs => by rw [Finset.mem_singleton.mp hs]; exact htM.2⟩
    unfold flagWitnesses flagSingleSets
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    exact ⟨t, by simp [flagSingle, bondAt, htM.1, htx, h1], rfl⟩
  · refine ⟨{t}, ?_, fun s hs => by rw [Finset.mem_singleton.mp hs]; exact htM.2⟩
    unfold flagWitnesses flagSingleSets
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    exact ⟨t, by simp [flagSingle, bondAt, htM.1, htx, h2], rfl⟩
  · refine ⟨{t, t'}, ?_, fun s hs => ?_⟩
    · unfold flagWitnesses flagPairSets
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      exact ⟨(t, t'), by simp [flagPairs, bondAt, htM.1, htx, hne, ht'M.1, hw, hr1, hr2], rfl⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact htM.2
      · rw [Finset.mem_singleton.mp hs]; exact ht'M.2

private lemma mem_flagWitnesses_near {D h : ℕ} {x : TorusSite (k + 1) L}
    {A : Finset (Fin (P.last r + 1))} (hA : A ∈ P.flagWitnesses r D h x)
    {s : Fin (P.last r + 1)} (hs : s ∈ A) :
    s.val % P.Q < P.q ∧ ∃ w, P.At r s w ∧ dist (pos w) (pos x) ≤ (D : ℝ) := by
  unfold flagWitnesses at hA
  rcases Finset.mem_union.mp hA with h1 | h2
  · unfold flagSingleSets at h1
    rw [Finset.mem_image] at h1
    obtain ⟨t, ht, rfl⟩ := h1
    rw [Finset.mem_singleton.mp hs]
    simp only [flagSingle, bondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨ht.1.1, x, ht.1.2, by simp⟩
  · unfold flagPairSets at h2
    rw [Finset.mem_image] at h2
    obtain ⟨p, hp, rfl⟩ := h2
    simp only [flagPairs, bondAt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, and_true] at hp
    obtain ⟨⟨h1b, h1a⟩, _, h2b, ⟨w, hwx, hpw⟩, _, _⟩ := hp
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨h1b, x, h1a, by simp⟩
    · rw [Finset.mem_singleton.mp hs]
      exact ⟨h2b, w, hpw, hwx⟩

private lemma flagSingle_weight_le {h : ℕ} {δ θ τ : ℝ} (hδ : 0 ≤ δ) (hδτ : δ ≤ τ)
    (hhτ : (h : ℝ) * δ ≤ τ) (x : TorusSite (k + 1) L) :
    ∑ t ∈ P.flagSingle r h x, 2 * P.rate r δ θ t ≤ (2 * (degBound C B : ℝ) + 1) * τ := by
  have hτ : 0 ≤ τ := le_trans hδ hδτ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · let t0 : Fin (P.last 0 + 1) := ⟨0, Nat.succ_pos _⟩
    have ht0 : t0.val % P.Q < P.q := by simp [t0, P.q_pos]
    have hsub : P.flagSingle 0 h x ⊆ {t0} := fun t _ =>
      Finset.mem_singleton.mpr (P.eq_zero_of_r_zero t)
    calc
      ∑ t ∈ P.flagSingle 0 h x, 2 * P.rate 0 δ θ t
          ≤ ∑ t ∈ ({t0} : Finset _), 2 * P.rate 0 δ θ t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ => by
              rw [Finset.mem_singleton.mp hs]
              exact (P.two_mul_rate_bond 0 hδ ht0).1
      _ = 2 * P.rate 0 δ θ t0 := Finset.sum_singleton _ _
      _ ≤ δ := (P.two_mul_rate_bond 0 hδ ht0).2
      _ ≤ τ := hδτ
      _ ≤ (2 * (degBound C B : ℝ) + 1) * τ := by
            have : (0 : ℝ) ≤ (degBound C B : ℝ) := Nat.cast_nonneg _
            nlinarith
  · let Rset : Finset ℕ := Finset.range h ∪ Finset.Ico (r - h) r
    have hsub : P.flagSingle r h x ⊆ (P.bondAt r x).filter fun t => P.round r t ∈ Rset := by
      intro t ht
      simp only [flagSingle, Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      have hlt := P.round_lt r hr t
      simp only [Rset, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hcard : Rset.card ≤ 2 * h := by
      calc
        Rset.card ≤ (Finset.range h).card + (Finset.Ico (r - h) r).card := Finset.card_union_le _ _
        _ = h + (r - (r - h)) := by simp
        _ ≤ 2 * h := by omega
    calc
      ∑ t ∈ P.flagSingle r h x, 2 * P.rate r δ θ t
          ≤ ∑ t ∈ (P.bondAt r x).filter (fun t => P.round r t ∈ Rset), 2 * P.rate r δ θ t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => by
              simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht
              exact (P.two_mul_rate_bond r hδ ht.1.1).1
      _ ≤ (Rset.card : ℝ) * ((degBound C B : ℝ) * δ) := P.sum_bondAt_rounds_le r Rset x hδ
      _ ≤ (2 * (h : ℝ)) * ((degBound C B : ℝ) * δ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hcard
      _ = 2 * (degBound C B : ℝ) * ((h : ℝ) * δ) := by ring
      _ ≤ 2 * (degBound C B : ℝ) * τ := mul_le_mul_of_nonneg_left hhτ (by positivity)
      _ ≤ (2 * (degBound C B : ℝ) + 1) * τ := by linarith

private lemma flagPairs_weight_le [NeZero L] {D h : ℕ} {δ θ τ : ℝ} (hδ : 0 ≤ δ) (hD : 1 ≤ D)
    (hδτ : δ ≤ τ) (hhτ : (h : ℝ) * δ ≤ τ) (x : TorusSite (k + 1) L) :
    ∑ p ∈ P.flagPairs r D h x, (2 * P.rate r δ θ p.1) * (2 * P.rate r δ θ p.2) ≤
      2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ)) * τ := by
  have hτ : 0 ≤ τ := le_trans hδ hδτ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : P.flagPairs 0 D h x = ∅ := by
      ext p
      simp only [flagPairs, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro hp
      exact hp.2.1 ((P.eq_zero_of_r_zero p.2).trans (P.eq_zero_of_r_zero p.1).symm)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hrew : ∑ p ∈ P.flagPairs r D h x, (2 * P.rate r δ θ p.1) * (2 * P.rate r δ θ p.2) =
        ∑ t₁ ∈ P.bondAt r x, (2 * P.rate r δ θ t₁) *
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ => t₂ ≠ t₁ ∧ t₂.val % P.Q < P.q ∧
              (∃ w, dist (pos w) (pos x) ≤ (D : ℝ) ∧ P.At r t₂ w) ∧
              P.round r t₁ < P.round r t₂ + h ∧ P.round r t₂ < P.round r t₁ + h),
            2 * P.rate r δ θ t₂ := by
      unfold flagPairs
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro t₁ _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t₂ _
      split_ifs <;> ring
    have hinner : ∀ t₁ : Fin (P.last r + 1),
        ∑ t₂ ∈ Finset.univ.filter (fun t₂ => t₂ ≠ t₁ ∧ t₂.val % P.Q < P.q ∧
            (∃ w, dist (pos w) (pos x) ≤ (D : ℝ) ∧ P.At r t₂ w) ∧
            P.round r t₁ < P.round r t₂ + h ∧ P.round r t₂ < P.round r t₁ + h),
          2 * P.rate r δ θ t₂ ≤
        (3 * (D : ℝ)) ^ (k + 1) * (2 * (degBound C B : ℝ) * τ) := by
      intro t₁
      let I : Finset ℕ := Finset.Ico (P.round r t₁ + 1 - h) (P.round r t₁ + h)
      have hsub : Finset.univ.filter (fun t₂ => t₂ ≠ t₁ ∧ t₂.val % P.Q < P.q ∧
            (∃ w, dist (pos w) (pos x) ≤ (D : ℝ) ∧ P.At r t₂ w) ∧
            P.round r t₁ < P.round r t₂ + h ∧ P.round r t₂ < P.round r t₁ + h) ⊆
          (siteBall D x).biUnion fun w => (P.bondAt r w).filter fun t₂ => P.round r t₂ ∈ I := by
        intro t₂ ht₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
        obtain ⟨_, hb, ⟨w, hwx, htw⟩, hr1, hr2⟩ := ht₂
        rw [Finset.mem_biUnion]
        refine ⟨w, by simp [siteBall, hwx], ?_⟩
        simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and, I, Finset.mem_Ico]
        exact ⟨⟨hb, htw⟩, by omega⟩
      have hIcard : I.card ≤ 2 * h := by
        simp only [I, Nat.card_Ico]
        omega
      calc
        ∑ t₂ ∈ Finset.univ.filter (fun t₂ => t₂ ≠ t₁ ∧ t₂.val % P.Q < P.q ∧
              (∃ w, dist (pos w) (pos x) ≤ (D : ℝ) ∧ P.At r t₂ w) ∧
              P.round r t₁ < P.round r t₂ + h ∧ P.round r t₂ < P.round r t₁ + h),
            2 * P.rate r δ θ t₂
            ≤ ∑ t₂ ∈ (siteBall D x).biUnion (fun w => (P.bondAt r w).filter fun t₂ =>
                P.round r t₂ ∈ I), 2 * P.rate r δ θ t₂ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro t₂ ht₂ _
              rw [Finset.mem_biUnion] at ht₂
              obtain ⟨w, _, htw⟩ := ht₂
              simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at htw
              exact (P.two_mul_rate_bond r hδ htw.1.1).1
        _ ≤ ∑ w ∈ siteBall D x, ∑ t₂ ∈ (P.bondAt r w).filter (fun t₂ => P.round r t₂ ∈ I),
              2 * P.rate r δ θ t₂ := by
              apply sum_biUnion_le
              intro w _ t₂ ht₂
              simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht₂
              exact (P.two_mul_rate_bond r hδ ht₂.1.1).1
        _ ≤ ∑ _w ∈ siteBall D x, (2 * (degBound C B : ℝ) * τ) := by
              apply Finset.sum_le_sum
              intro w _
              calc
                ∑ t₂ ∈ (P.bondAt r w).filter (fun t₂ => P.round r t₂ ∈ I), 2 * P.rate r δ θ t₂
                    ≤ (I.card : ℝ) * ((degBound C B : ℝ) * δ) := P.sum_bondAt_rounds_le r I w hδ
                _ ≤ (2 * (h : ℝ)) * ((degBound C B : ℝ) * δ) := by
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      exact_mod_cast hIcard
                _ = 2 * (degBound C B : ℝ) * ((h : ℝ) * δ) := by ring
                _ ≤ 2 * (degBound C B : ℝ) * τ := mul_le_mul_of_nonneg_left hhτ (by positivity)
        _ = ((siteBall D x).card : ℝ) * (2 * (degBound C B : ℝ) * τ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (D : ℝ)) ^ (k + 1) * (2 * (degBound C B : ℝ) * τ) :=
              mul_le_mul_of_nonneg_right (card_siteBall_le hD x) (by positivity)
    have houter : ∑ t₁ ∈ P.bondAt r x, 2 * P.rate r δ θ t₁ ≤
        (r : ℝ) * ((degBound C B : ℝ) * δ) := by
      have hfilt : P.bondAt r x = (P.bondAt r x).filter fun t => P.round r t ∈ Finset.range r := by
        ext t
        simp [Finset.mem_filter, Finset.mem_range, P.round_lt r hr t]
      rw [hfilt]
      simpa using P.sum_bondAt_rounds_le r (Finset.range r) x hδ
    rw [hrew]
    calc
      ∑ t₁ ∈ P.bondAt r x, (2 * P.rate r δ θ t₁) *
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ => t₂ ≠ t₁ ∧ t₂.val % P.Q < P.q ∧
              (∃ w, dist (pos w) (pos x) ≤ (D : ℝ) ∧ P.At r t₂ w) ∧
              P.round r t₁ < P.round r t₂ + h ∧ P.round r t₂ < P.round r t₁ + h),
            2 * P.rate r δ θ t₂
          ≤ ∑ t₁ ∈ P.bondAt r x, (2 * P.rate r δ θ t₁) *
              ((3 * (D : ℝ)) ^ (k + 1) * (2 * (degBound C B : ℝ) * τ)) := by
            apply Finset.sum_le_sum
            intro t₁ ht₁
            simp only [bondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
            exact mul_le_mul_of_nonneg_left (hinner t₁) (P.two_mul_rate_bond r hδ ht₁.1).1
      _ = (∑ t₁ ∈ P.bondAt r x, 2 * P.rate r δ θ t₁) *
            ((3 * (D : ℝ)) ^ (k + 1) * (2 * (degBound C B : ℝ) * τ)) := by rw [← Finset.sum_mul]
      _ ≤ ((r : ℝ) * ((degBound C B : ℝ) * δ)) *
            ((3 * (D : ℝ)) ^ (k + 1) * (2 * (degBound C B : ℝ) * τ)) :=
            mul_le_mul_of_nonneg_right houter (by positivity)
      _ = 2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ)) * τ := by
            rw [mul_pow]; ring

private lemma flagWitnesses_weight_le [NeZero L] {D h : ℕ} {δ θ τ : ℝ}
    (hδ : 0 ≤ δ) (hD : 1 ≤ D) (hδτ : δ ≤ τ) (hhτ : (h : ℝ) * δ ≤ τ)
    (x : TorusSite (k + 1) L) :
    ∑ A ∈ P.flagWitnesses r D h x, ∏ t ∈ A, 2 * P.rate r δ θ t ≤
      flagConst C B * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ) + 1) * τ := by
  have hτ : 0 ≤ τ := le_trans hδ hδτ
  have h1 : ∑ A ∈ P.flagSingleSets r h x, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
      (2 * (degBound C B : ℝ) + 1) * τ := by
    unfold flagSingleSets
    calc
      ∑ A ∈ (P.flagSingle r h x).image fun t => ({t} : Finset (Fin (P.last r + 1))),
          ∏ s ∈ A, 2 * P.rate r δ θ s
          ≤ ∑ t ∈ P.flagSingle r h x, ∏ s ∈ ({t} : Finset (Fin (P.last r + 1))),
              2 * P.rate r δ θ s := by
            apply sum_image_le
            intro t ht
            simp only [flagSingle, bondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [Finset.prod_singleton]
            exact (P.two_mul_rate_bond r hδ ht.1.1).1
      _ = ∑ t ∈ P.flagSingle r h x, 2 * P.rate r δ θ t := by
            apply Finset.sum_congr rfl
            intro t _; exact Finset.prod_singleton _ _
      _ ≤ (2 * (degBound C B : ℝ) + 1) * τ := P.flagSingle_weight_le r hδ hδτ hhτ x
  have h2 : ∑ A ∈ P.flagPairSets r D h x, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
      2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ)) * τ := by
    unfold flagPairSets
    calc
      ∑ A ∈ (P.flagPairs r D h x).image fun p => ({p.1, p.2} : Finset (Fin (P.last r + 1))),
          ∏ s ∈ A, 2 * P.rate r δ θ s
          ≤ ∑ p ∈ P.flagPairs r D h x, ∏ s ∈ ({p.1, p.2} : Finset (Fin (P.last r + 1))),
              2 * P.rate r δ θ s := by
            apply sum_image_le
            intro p hp
            simp only [flagPairs, bondAt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and, and_true] at hp
            rw [Finset.prod_pair (Ne.symm hp.2.1)]
            exact mul_nonneg (P.two_mul_rate_bond r hδ hp.1.1).1
              (P.two_mul_rate_bond r hδ hp.2.2.1).1
      _ = ∑ p ∈ P.flagPairs r D h x, (2 * P.rate r δ θ p.1) * (2 * P.rate r δ θ p.2) := by
            apply Finset.sum_congr rfl
            intro p hp
            simp only [flagPairs, Finset.mem_filter] at hp
            exact Finset.prod_pair (Ne.symm hp.2.1)
      _ ≤ 2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ)) * τ :=
            P.flagPairs_weight_le r hδ hD hδτ hhτ x
  have hunion : ∑ A ∈ P.flagWitnesses r D h x, ∏ t ∈ A, 2 * P.rate r δ θ t ≤
      (∑ A ∈ P.flagSingleSets r h x, ∏ t ∈ A, 2 * P.rate r δ θ t) +
        ∑ A ∈ P.flagPairSets r D h x, ∏ t ∈ A, 2 * P.rate r δ θ t := by
    unfold flagWitnesses
    apply sum_union_le
    intro A hA
    have hA1 : A ∈ P.flagSingleSets r h x := (Finset.mem_inter.mp hA).1
    unfold flagSingleSets at hA1
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hA1
    rw [Finset.prod_singleton]
    simp only [flagSingle, bondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact (P.two_mul_rate_bond r hδ ht.1.1).1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast hD)
  have hA : (2 * (degBound C B : ℝ) + 1) * τ ≤
      (2 * (degBound C B : ℝ) + 1) * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ) + 1) * τ := by
    have hDR : (1 : ℝ) ≤ (D : ℝ) ^ (k + 1) * (δ * (r : ℝ) + 1) := by
      have : (0 : ℝ) ≤ δ * (r : ℝ) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hDR (show (0 : ℝ) ≤ 2 * (degBound C B : ℝ) + 1 by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul hτ
    linarith
  have hB : 2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ)) * τ ≤
      2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * (δ * (r : ℝ) + 1) * τ := by
    have hnn : 0 ≤ 2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 * (D : ℝ) ^ (k + 1) * τ := by
      positivity
    nlinarith
  unfold flagConst
  linarith

private def fwdChainSets :
    ℕ → TorusSite (k + 1) L → ℕ → Finset (Finset (Fin (P.last r + 1)))
  | 0, _, _ => {∅}
  | J + 1, y, ρ =>
    ((P.bondAt r y).filter fun t => ρ ≤ P.round r t).biUnion fun t =>
      ((fwdChainSets J (P.ma r t).1 (P.round r t) ∪
        fwdChainSets J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t)

private def bwdChainSets :
    ℕ → TorusSite (k + 1) L → ℕ → Finset (Finset (Fin (P.last r + 1)))
  | 0, _, _ => {∅}
  | J + 1, y, ρ =>
    ((P.bondAt r y).filter fun t => P.round r t ≤ ρ).biUnion fun t =>
      ((bwdChainSets J (P.ma r t).1 (P.round r t) ∪
        bwdChainSets J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t)

private lemma mem_fwdChainSets_bond (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ) {A : Finset (Fin (P.last r + 1))},
      A ∈ P.fwdChainSets r J y ρ → ∀ s ∈ A, s.val % P.Q < P.q := by
  induction J with
  | zero =>
    intro y ρ A hA s hs
    simp [fwdChainSets] at hA
    subst hA
    simp at hs
  | succ J ih =>
    intro y ρ A hA s hs
    simp only [fwdChainSets] at hA
    rw [Finset.mem_biUnion] at hA
    obtain ⟨t, ht, hA⟩ := hA
    rw [Finset.mem_image] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht hA'
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ht.1.1
    · rcases Finset.mem_union.mp hA'.1 with h1 | h2
      · exact ih _ _ h1 s hs
      · exact ih _ _ h2 s hs

private lemma mem_bwdChainSets_bond (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ) {A : Finset (Fin (P.last r + 1))},
      A ∈ P.bwdChainSets r J y ρ → ∀ s ∈ A, s.val % P.Q < P.q := by
  induction J with
  | zero =>
    intro y ρ A hA s hs
    simp [bwdChainSets] at hA
    subst hA
    simp at hs
  | succ J ih =>
    intro y ρ A hA s hs
    simp only [bwdChainSets] at hA
    rw [Finset.mem_biUnion] at hA
    obtain ⟨t, ht, hA⟩ := hA
    rw [Finset.mem_image] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht hA'
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ht.1.1
    · rcases Finset.mem_union.mp hA'.1 with h1 | h2
      · exact ih _ _ h1 s hs
      · exact ih _ _ h2 s hs

private lemma mem_fwdChainSets_near [NeZero L] (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ) {A : Finset (Fin (P.last r + 1))},
      A ∈ P.fwdChainSets r J y ρ → ∀ s ∈ A,
        s.val % P.Q < P.q ∧ ∃ w, P.At r s w ∧ dist (pos w) (pos y) ≤ (J : ℝ) * (C.range : ℝ) := by
  induction J with
  | zero =>
    intro y ρ A hA s hs
    simp [fwdChainSets] at hA
    subst hA
    simp at hs
  | succ J ih =>
    intro y ρ A hA s hs
    simp only [fwdChainSets] at hA
    rw [Finset.mem_biUnion] at hA
    obtain ⟨t, ht, hA⟩ := hA
    rw [Finset.mem_image] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht hA'
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨ht.1.1, y, ht.1.2, by rw [dist_self]; positivity⟩
    · rcases Finset.mem_union.mp hA'.1 with h1 | h2
      · obtain ⟨hsb, w, hsw, hwy⟩ := ih (P.ma r t).1 (P.round r t) h1 s hs
        have hty : dist (pos (P.ma r t).1) (pos y) ≤ (C.range : ℝ) :=
          P.at_dist_le r ht.1.1 (Or.inl rfl) ht.1.2
        refine ⟨hsb, w, hsw, ?_⟩
        calc
          dist (pos w) (pos y) ≤ dist (pos w) (pos (P.ma r t).1) + dist (pos (P.ma r t).1) (pos y) :=
            dist_triangle _ _ _
          _ ≤ (J : ℝ) * (C.range : ℝ) + (C.range : ℝ) := add_le_add hwy hty
          _ = ((J + 1 : ℕ) : ℝ) * (C.range : ℝ) := by push_cast; ring
      · obtain ⟨hsb, w, hsw, hwy⟩ := ih (P.mb r t).1 (P.round r t) h2 s hs
        have hty : dist (pos (P.mb r t).1) (pos y) ≤ (C.range : ℝ) :=
          P.at_dist_le r ht.1.1 (Or.inr rfl) ht.1.2
        refine ⟨hsb, w, hsw, ?_⟩
        calc
          dist (pos w) (pos y) ≤ dist (pos w) (pos (P.mb r t).1) + dist (pos (P.mb r t).1) (pos y) :=
            dist_triangle _ _ _
          _ ≤ (J : ℝ) * (C.range : ℝ) + (C.range : ℝ) := add_le_add hwy hty
          _ = ((J + 1 : ℕ) : ℝ) * (C.range : ℝ) := by push_cast; ring

private lemma mem_bwdChainSets_near [NeZero L] (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ) {A : Finset (Fin (P.last r + 1))},
      A ∈ P.bwdChainSets r J y ρ → ∀ s ∈ A,
        s.val % P.Q < P.q ∧ ∃ w, P.At r s w ∧ dist (pos w) (pos y) ≤ (J : ℝ) * (C.range : ℝ) := by
  induction J with
  | zero =>
    intro y ρ A hA s hs
    simp [bwdChainSets] at hA
    subst hA
    simp at hs
  | succ J ih =>
    intro y ρ A hA s hs
    simp only [bwdChainSets] at hA
    rw [Finset.mem_biUnion] at hA
    obtain ⟨t, ht, hA⟩ := hA
    rw [Finset.mem_image] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht hA'
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨ht.1.1, y, ht.1.2, by rw [dist_self]; positivity⟩
    · rcases Finset.mem_union.mp hA'.1 with h1 | h2
      · obtain ⟨hsb, w, hsw, hwy⟩ := ih (P.ma r t).1 (P.round r t) h1 s hs
        have hty : dist (pos (P.ma r t).1) (pos y) ≤ (C.range : ℝ) :=
          P.at_dist_le r ht.1.1 (Or.inl rfl) ht.1.2
        refine ⟨hsb, w, hsw, ?_⟩
        calc
          dist (pos w) (pos y) ≤ dist (pos w) (pos (P.ma r t).1) + dist (pos (P.ma r t).1) (pos y) :=
            dist_triangle _ _ _
          _ ≤ (J : ℝ) * (C.range : ℝ) + (C.range : ℝ) := add_le_add hwy hty
          _ = ((J + 1 : ℕ) : ℝ) * (C.range : ℝ) := by push_cast; ring
      · obtain ⟨hsb, w, hsw, hwy⟩ := ih (P.mb r t).1 (P.round r t) h2 s hs
        have hty : dist (pos (P.mb r t).1) (pos y) ≤ (C.range : ℝ) :=
          P.at_dist_le r ht.1.1 (Or.inr rfl) ht.1.2
        refine ⟨hsb, w, hsw, ?_⟩
        calc
          dist (pos w) (pos y) ≤ dist (pos w) (pos (P.mb r t).1) + dist (pos (P.mb r t).1) (pos y) :=
            dist_triangle _ _ _
          _ ≤ (J : ℝ) * (C.range : ℝ) + (C.range : ℝ) := add_le_add hwy hty
          _ = ((J + 1 : ℕ) : ℝ) * (C.range : ℝ) := by push_cast; ring

private lemma image_mem_fwdChainSets (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ) (t : Fin J → Fin (P.last r + 1)),
      StrictMono t →
      (∀ i, (t i).val % P.Q < P.q) →
      (∀ i, ρ ≤ P.round r (t i)) →
      (∀ h : 0 < J, P.At r (t ⟨0, h⟩) y) →
      (∀ (i : ℕ) (h : i + 1 < J), ∃ w, P.At r (t ⟨i, by omega⟩) w ∧ P.At r (t ⟨i + 1, h⟩) w) →
      Finset.univ.image t ∈ P.fwdChainSets r J y ρ := by
  induction J with
  | zero =>
    intro y ρ t _ _ _ _ _
    simp [fwdChainSets]
  | succ J ih =>
    intro y ρ t hmono hbond hρ hy hstep
    let t₀ := t ⟨0, Nat.succ_pos J⟩
    let t' : Fin J → Fin (P.last r + 1) := fun i => t i.succ
    have himg : Finset.univ.image t = insert t₀ (Finset.univ.image t') := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl (congrArg t (Fin.ext (by simp)))
        | succ j => exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨0, Nat.succ_pos J⟩, rfl⟩
        · exact ⟨j.succ, rfl⟩
    have hnotmem : t₀ ∉ Finset.univ.image t' := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have hlt : t₀ < t' i := hmono (Fin.lt_def.mpr (Nat.succ_pos i.val))
      rw [hi] at hlt
      exact lt_irrefl _ hlt
    have hw : ∃ w, (w = (P.ma r t₀).1 ∨ w = (P.mb r t₀).1) ∧ (∀ h : 0 < J, P.At r (t' ⟨0, h⟩) w) := by
      by_cases hJ : 0 < J
      · obtain ⟨w, hw0, hw1⟩ := hstep 0 (by omega)
        exact ⟨w, hw0.imp Eq.symm Eq.symm, fun _ => hw1⟩
      · exact ⟨(P.ma r t₀).1, Or.inl rfl, fun h => absurd h hJ⟩
    obtain ⟨w, hwt, hwy⟩ := hw
    have hih : Finset.univ.image t' ∈ P.fwdChainSets r J w (P.round r t₀) := by
      apply ih w (P.round r t₀) t'
      · intro i j hij
        exact hmono (Fin.lt_def.mpr (by
          change i.val + 1 < j.val + 1
          have := Fin.lt_def.mp hij
          omega))
      · intro i; exact hbond i.succ
      · intro i
        have hlt : t₀ < t i.succ := hmono (Fin.lt_def.mpr (Nat.succ_pos i.val))
        exact Nat.div_le_div_right (le_of_lt (Fin.lt_def.mp hlt))
      · exact hwy
      · intro i hi
        exact hstep (i + 1) (by omega)
    rw [himg]
    simp only [fwdChainSets]
    rw [Finset.mem_biUnion]
    refine ⟨t₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and]
      exact ⟨⟨hbond ⟨0, Nat.succ_pos J⟩, hy (Nat.succ_pos J)⟩, hρ ⟨0, Nat.succ_pos J⟩⟩
    · rw [Finset.mem_image]
      refine ⟨Finset.univ.image t', ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hnotmem⟩
      rcases hwt with rfl | rfl
      · exact Finset.mem_union_left _ hih
      · exact Finset.mem_union_right _ hih

private lemma image_mem_bwdChainSets (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ) (t : Fin J → Fin (P.last r + 1)),
      StrictAnti t →
      (∀ i, (t i).val % P.Q < P.q) →
      (∀ i, P.round r (t i) ≤ ρ) →
      (∀ h : 0 < J, P.At r (t ⟨0, h⟩) y) →
      (∀ (i : ℕ) (h : i + 1 < J), ∃ w, P.At r (t ⟨i, by omega⟩) w ∧ P.At r (t ⟨i + 1, h⟩) w) →
      Finset.univ.image t ∈ P.bwdChainSets r J y ρ := by
  induction J with
  | zero =>
    intro y ρ t _ _ _ _ _
    simp [bwdChainSets]
  | succ J ih =>
    intro y ρ t hanti hbond hρ hy hstep
    let t₀ := t ⟨0, Nat.succ_pos J⟩
    let t' : Fin J → Fin (P.last r + 1) := fun i => t i.succ
    have himg : Finset.univ.image t = insert t₀ (Finset.univ.image t') := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl (congrArg t (Fin.ext (by simp)))
        | succ j => exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨0, Nat.succ_pos J⟩, rfl⟩
        · exact ⟨j.succ, rfl⟩
    have hnotmem : t₀ ∉ Finset.univ.image t' := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have hlt : t' i < t₀ := hanti (Fin.lt_def.mpr (Nat.succ_pos i.val))
      rw [hi] at hlt
      exact lt_irrefl _ hlt
    have hw : ∃ w, (w = (P.ma r t₀).1 ∨ w = (P.mb r t₀).1) ∧ (∀ h : 0 < J, P.At r (t' ⟨0, h⟩) w) := by
      by_cases hJ : 0 < J
      · obtain ⟨w, hw0, hw1⟩ := hstep 0 (by omega)
        exact ⟨w, hw0.imp Eq.symm Eq.symm, fun _ => hw1⟩
      · exact ⟨(P.ma r t₀).1, Or.inl rfl, fun h => absurd h hJ⟩
    obtain ⟨w, hwt, hwy⟩ := hw
    have hih : Finset.univ.image t' ∈ P.bwdChainSets r J w (P.round r t₀) := by
      apply ih w (P.round r t₀) t'
      · intro i j hij
        exact hanti (Fin.lt_def.mpr (by
          change i.val + 1 < j.val + 1
          have := Fin.lt_def.mp hij
          omega))
      · intro i; exact hbond i.succ
      · intro i
        have hlt : t i.succ < t₀ := hanti (Fin.lt_def.mpr (Nat.succ_pos i.val))
        exact Nat.div_le_div_right (le_of_lt (Fin.lt_def.mp hlt))
      · exact hwy
      · intro i hi
        exact hstep (i + 1) (by omega)
    rw [himg]
    simp only [bwdChainSets]
    rw [Finset.mem_biUnion]
    refine ⟨t₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and]
      exact ⟨⟨hbond ⟨0, Nat.succ_pos J⟩, hy (Nat.succ_pos J)⟩, hρ ⟨0, Nat.succ_pos J⟩⟩
    · rw [Finset.mem_image]
      refine ⟨Finset.univ.image t', ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hnotmem⟩
      rcases hwt with rfl | rfl
      · exact Finset.mem_union_left _ hih
      · exact Finset.mem_union_right _ hih

private lemma fwdChainSets_weight_le (hr : 0 < r) {δ θ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ), ρ ≤ r →
      ∑ A ∈ P.fwdChainSets r J y ρ, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (2 * (degBound C B : ℝ) * δ) ^ J * (((r - ρ + J).choose J : ℕ) : ℝ) := by
  induction J with
  | zero =>
    intro y ρ _
    simp [fwdChainSets]
  | succ J ih =>
    intro y ρ hρ
    simp only [fwdChainSets]
    have hstep1 :
        ∑ A ∈ ((P.bondAt r y).filter fun t => ρ ≤ P.round r t).biUnion (fun t =>
            ((P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
              P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t)),
          ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        ∑ t ∈ (P.bondAt r y).filter fun t => ρ ≤ P.round r t,
          ∑ A ∈ ((P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
            P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t),
            ∏ s ∈ A, 2 * P.rate r δ θ s := by
      apply sum_biUnion_le
      intro t ht A hA
      rw [Finset.mem_image] at hA
      obtain ⟨A', hA', rfl⟩ := hA
      simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht hA'
      apply Finset.prod_nonneg
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact (P.two_mul_rate_bond r hδ ht.1.1).1
      · rcases Finset.mem_union.mp hA'.1 with h1 | h2
        · exact (P.two_mul_rate_bond r hδ (P.mem_fwdChainSets_bond r J _ _ h1 s hs)).1
        · exact (P.two_mul_rate_bond r hδ (P.mem_fwdChainSets_bond r J _ _ h2 s hs)).1
    have hstep2 : ∀ t ∈ (P.bondAt r y).filter fun t => ρ ≤ P.round r t,
        ∑ A ∈ ((P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
          P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t),
          ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
          (((r - P.round r t + J).choose J : ℕ) : ℝ))) := by
      intro t ht
      simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht
      have hrt : 0 ≤ 2 * P.rate r δ θ t := (P.two_mul_rate_bond r hδ ht.1.1).1
      have hprod : ∀ y' A, A ∈ P.fwdChainSets r J y' (P.round r t) →
          0 ≤ ∏ s ∈ A, 2 * P.rate r δ θ s := fun y' A hA =>
        Finset.prod_nonneg fun s hs =>
          (P.two_mul_rate_bond r hδ (P.mem_fwdChainSets_bond r J y' (P.round r t) hA s hs)).1
      calc
        ∑ A ∈ ((P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
            P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t),
            ∏ s ∈ A, 2 * P.rate r δ θ s
            ≤ ∑ A ∈ (P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
                P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A,
                ∏ s ∈ insert t A, 2 * P.rate r δ θ s := by
              apply sum_image_le
              intro A hA
              rw [Finset.mem_filter] at hA
              rw [Finset.prod_insert hA.2]
              apply mul_nonneg hrt
              rcases Finset.mem_union.mp hA.1 with h1 | h2
              · exact hprod _ _ h1
              · exact hprod _ _ h2
        _ = (2 * P.rate r δ θ t) *
            ∑ A ∈ (P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
              P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A,
              ∏ s ∈ A, 2 * P.rate r δ θ s := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro A hA
              rw [Finset.prod_insert (Finset.mem_filter.mp hA).2]
        _ ≤ (2 * P.rate r δ θ t) *
            ∑ A ∈ P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
              P.fwdChainSets r J (P.mb r t).1 (P.round r t),
              ∏ s ∈ A, 2 * P.rate r δ θ s := by
              apply mul_le_mul_of_nonneg_left _ hrt
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro A hA _
              rcases Finset.mem_union.mp hA with h1 | h2
              · exact hprod _ _ h1
              · exact hprod _ _ h2
        _ ≤ (2 * P.rate r δ θ t) *
            ((∑ A ∈ P.fwdChainSets r J (P.ma r t).1 (P.round r t), ∏ s ∈ A, 2 * P.rate r δ θ s) +
             (∑ A ∈ P.fwdChainSets r J (P.mb r t).1 (P.round r t), ∏ s ∈ A, 2 * P.rate r δ θ s)) := by
              apply mul_le_mul_of_nonneg_left _ hrt
              apply sum_union_le
              intro A hA
              exact hprod _ _ (Finset.mem_inter.mp hA).1
        _ ≤ (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
              (((r - P.round r t + J).choose J : ℕ) : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ hrt
              have hle : P.round r t ≤ r := le_of_lt (P.round_lt r hr t)
              have h1 := ih (P.ma r t).1 (P.round r t) hle
              have h2 := ih (P.mb r t).1 (P.round r t) hle
              linarith
    have hpart : ((P.bondAt r y).filter fun t => ρ ≤ P.round r t) =
        (Finset.Ico ρ r).biUnion fun ρ' => P.roundBondAt r ρ' y := by
      ext t
      simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Ico, roundBondAt]
      constructor
      · intro ⟨⟨hb, ha⟩, hge⟩
        exact ⟨P.round r t, ⟨hge, P.round_lt r hr t⟩, hb, rfl, ha⟩
      · rintro ⟨ρ', ⟨hge, _⟩, hb, rfl, ha⟩
        exact ⟨⟨hb, ha⟩, hge⟩
    have hdisj : ((Finset.Ico ρ r : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun ρ' => P.roundBondAt r ρ' y) := by
      intro ρ₁ _ ρ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      exact hne (ht1.2.1.symm.trans ht2.2.1)
    calc
      ∑ A ∈ ((P.bondAt r y).filter fun t => ρ ≤ P.round r t).biUnion (fun t =>
          ((P.fwdChainSets r J (P.ma r t).1 (P.round r t) ∪
            P.fwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t)),
          ∏ s ∈ A, 2 * P.rate r δ θ s
          ≤ ∑ t ∈ (P.bondAt r y).filter fun t => ρ ≤ P.round r t,
              (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
                (((r - P.round r t + J).choose J : ℕ) : ℝ))) :=
            le_trans hstep1 (Finset.sum_le_sum hstep2)
      _ = ∑ ρ' ∈ Finset.Ico ρ r, ∑ t ∈ P.roundBondAt r ρ' y,
            (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
              (((r - P.round r t + J).choose J : ℕ) : ℝ))) := by
            rw [hpart, Finset.sum_biUnion hdisj]
      _ = ∑ ρ' ∈ Finset.Ico ρ r,
            (∑ t ∈ P.roundBondAt r ρ' y, 2 * P.rate r δ θ t) *
              (2 * ((2 * (degBound C B : ℝ) * δ) ^ J * (((r - ρ' + J).choose J : ℕ) : ℝ))) := by
            apply Finset.sum_congr rfl
            intro ρ' _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro t ht
            simp only [roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [ht.2.1]
      _ ≤ ∑ ρ' ∈ Finset.Ico ρ r,
            ((degBound C B : ℝ) * δ) *
              (2 * ((2 * (degBound C B : ℝ) * δ) ^ J * (((r - ρ' + J).choose J : ℕ) : ℝ))) := by
            apply Finset.sum_le_sum
            intro ρ' _
            apply mul_le_mul_of_nonneg_right (P.sum_roundBondAt_le r ρ' y hδ)
            positivity
      _ = (2 * (degBound C B : ℝ) * δ) ^ (J + 1) *
            ((∑ ρ' ∈ Finset.Ico ρ r, (r - ρ' + J).choose J : ℕ) : ℝ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ρ' _
            rw [pow_succ]
            ring
      _ ≤ (2 * (degBound C B : ℝ) * δ) ^ (J + 1) *
            (((r - ρ + (J + 1)).choose (J + 1) : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast (by
              have hsum := sum_Ico_choose_le ρ (r - ρ) J
              rwa [Nat.add_sub_of_le hρ] at hsum)

private lemma bwdChainSets_weight_le {δ θ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) :
    ∀ (y : TorusSite (k + 1) L) (ρ : ℕ),
      ∑ A ∈ P.bwdChainSets r J y ρ, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (2 * (degBound C B : ℝ) * δ) ^ J * (((ρ + 1 + J).choose J : ℕ) : ℝ) := by
  induction J with
  | zero =>
    intro y ρ
    simp [bwdChainSets]
  | succ J ih =>
    intro y ρ
    simp only [bwdChainSets]
    have hstep1 :
        ∑ A ∈ ((P.bondAt r y).filter fun t => P.round r t ≤ ρ).biUnion (fun t =>
            ((P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
              P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t)),
          ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        ∑ t ∈ (P.bondAt r y).filter fun t => P.round r t ≤ ρ,
          ∑ A ∈ ((P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
            P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t),
            ∏ s ∈ A, 2 * P.rate r δ θ s := by
      apply sum_biUnion_le
      intro t ht A hA
      rw [Finset.mem_image] at hA
      obtain ⟨A', hA', rfl⟩ := hA
      simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht hA'
      apply Finset.prod_nonneg
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact (P.two_mul_rate_bond r hδ ht.1.1).1
      · rcases Finset.mem_union.mp hA'.1 with h1 | h2
        · exact (P.two_mul_rate_bond r hδ (P.mem_bwdChainSets_bond r J _ _ h1 s hs)).1
        · exact (P.two_mul_rate_bond r hδ (P.mem_bwdChainSets_bond r J _ _ h2 s hs)).1
    have hstep2 : ∀ t ∈ (P.bondAt r y).filter fun t => P.round r t ≤ ρ,
        ∑ A ∈ ((P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
          P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t),
          ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
          (((P.round r t + 1 + J).choose J : ℕ) : ℝ))) := by
      intro t ht
      simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and] at ht
      have hrt : 0 ≤ 2 * P.rate r δ θ t := (P.two_mul_rate_bond r hδ ht.1.1).1
      have hprod : ∀ y' A, A ∈ P.bwdChainSets r J y' (P.round r t) →
          0 ≤ ∏ s ∈ A, 2 * P.rate r δ θ s := fun y' A hA =>
        Finset.prod_nonneg fun s hs =>
          (P.two_mul_rate_bond r hδ (P.mem_bwdChainSets_bond r J y' (P.round r t) hA s hs)).1
      calc
        ∑ A ∈ ((P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
            P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t),
            ∏ s ∈ A, 2 * P.rate r δ θ s
            ≤ ∑ A ∈ (P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
                P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A,
                ∏ s ∈ insert t A, 2 * P.rate r δ θ s := by
              apply sum_image_le
              intro A hA
              rw [Finset.mem_filter] at hA
              rw [Finset.prod_insert hA.2]
              apply mul_nonneg hrt
              rcases Finset.mem_union.mp hA.1 with h1 | h2
              · exact hprod _ _ h1
              · exact hprod _ _ h2
        _ = (2 * P.rate r δ θ t) *
            ∑ A ∈ (P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
              P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A,
              ∏ s ∈ A, 2 * P.rate r δ θ s := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro A hA
              rw [Finset.prod_insert (Finset.mem_filter.mp hA).2]
        _ ≤ (2 * P.rate r δ θ t) *
            ∑ A ∈ P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
              P.bwdChainSets r J (P.mb r t).1 (P.round r t),
              ∏ s ∈ A, 2 * P.rate r δ θ s := by
              apply mul_le_mul_of_nonneg_left _ hrt
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro A hA _
              rcases Finset.mem_union.mp hA with h1 | h2
              · exact hprod _ _ h1
              · exact hprod _ _ h2
        _ ≤ (2 * P.rate r δ θ t) *
            ((∑ A ∈ P.bwdChainSets r J (P.ma r t).1 (P.round r t), ∏ s ∈ A, 2 * P.rate r δ θ s) +
             (∑ A ∈ P.bwdChainSets r J (P.mb r t).1 (P.round r t), ∏ s ∈ A, 2 * P.rate r δ θ s)) := by
              apply mul_le_mul_of_nonneg_left _ hrt
              apply sum_union_le
              intro A hA
              exact hprod _ _ (Finset.mem_inter.mp hA).1
        _ ≤ (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
              (((P.round r t + 1 + J).choose J : ℕ) : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ hrt
              have h1 := ih (P.ma r t).1 (P.round r t)
              have h2 := ih (P.mb r t).1 (P.round r t)
              linarith
    have hpart : ((P.bondAt r y).filter fun t => P.round r t ≤ ρ) =
        (Finset.range (ρ + 1)).biUnion fun ρ' => P.roundBondAt r ρ' y := by
      ext t
      simp only [Finset.mem_filter, bondAt, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, roundBondAt]
      constructor
      · intro ⟨⟨hb, ha⟩, hle⟩
        exact ⟨P.round r t, by omega, hb, rfl, ha⟩
      · rintro ⟨ρ', hlt, hb, rfl, ha⟩
        exact ⟨⟨hb, ha⟩, by omega⟩
    have hdisj : ((Finset.range (ρ + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun ρ' => P.roundBondAt r ρ' y) := by
      intro ρ₁ _ ρ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      exact hne (ht1.2.1.symm.trans ht2.2.1)
    calc
      ∑ A ∈ ((P.bondAt r y).filter fun t => P.round r t ≤ ρ).biUnion (fun t =>
          ((P.bwdChainSets r J (P.ma r t).1 (P.round r t) ∪
            P.bwdChainSets r J (P.mb r t).1 (P.round r t)).filter fun A => t ∉ A).image (insert t)),
          ∏ s ∈ A, 2 * P.rate r δ θ s
          ≤ ∑ t ∈ (P.bondAt r y).filter fun t => P.round r t ≤ ρ,
              (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
                (((P.round r t + 1 + J).choose J : ℕ) : ℝ))) :=
            le_trans hstep1 (Finset.sum_le_sum hstep2)
      _ = ∑ ρ' ∈ Finset.range (ρ + 1), ∑ t ∈ P.roundBondAt r ρ' y,
            (2 * P.rate r δ θ t) * (2 * ((2 * (degBound C B : ℝ) * δ) ^ J *
              (((P.round r t + 1 + J).choose J : ℕ) : ℝ))) := by
            rw [hpart, Finset.sum_biUnion hdisj]
      _ = ∑ ρ' ∈ Finset.range (ρ + 1),
            (∑ t ∈ P.roundBondAt r ρ' y, 2 * P.rate r δ θ t) *
              (2 * ((2 * (degBound C B : ℝ) * δ) ^ J * (((ρ' + 1 + J).choose J : ℕ) : ℝ))) := by
            apply Finset.sum_congr rfl
            intro ρ' _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro t ht
            simp only [roundBondAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            rw [ht.2.1]
      _ ≤ ∑ ρ' ∈ Finset.range (ρ + 1),
            ((degBound C B : ℝ) * δ) *
              (2 * ((2 * (degBound C B : ℝ) * δ) ^ J * (((ρ' + 1 + J).choose J : ℕ) : ℝ))) := by
            apply Finset.sum_le_sum
            intro ρ' _
            apply mul_le_mul_of_nonneg_right (P.sum_roundBondAt_le r ρ' y hδ)
            positivity
      _ = (2 * (degBound C B : ℝ) * δ) ^ (J + 1) *
            ((∑ ρ' ∈ Finset.range (ρ + 1), (ρ' + 1 + J).choose J : ℕ) : ℝ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ρ' _
            rw [pow_succ]
            ring
      _ ≤ (2 * (degBound C B : ℝ) * δ) ^ (J + 1) *
            (((ρ + 1 + (J + 1)).choose (J + 1) : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast sum_range_choose_le (ρ + 1) J

private lemma marks_family_zero_J (hc₀ : 0 ≤ c₀) {K : ℝ} (hK1 : 1 ≤ K)
    {D : ℕ} {δ θ τ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hD : 1 ≤ D) (hδτ : δ ≤ τ) (F : Finset (TorusSite (k + 1) L))
    (ind : (Fin (P.last r + 1) → Bool) → ℝ) (hind : ∀ base, ind base ≤ 1) :
    (∑ base, P.mass r δ θ base * ind base) ≤
      (K * (D : ℝ) ^ (k + 1) * ((K * (δ * (r + (0 : ℕ)))) ^ 0 / ((0 : ℕ).factorial : ℝ) +
        (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ)) ^ F.card := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have hτ : 0 ≤ τ := le_trans hδ0 hδτ
  have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast hD)
  have hM1 : 1 ≤ K * (D : ℝ) ^ (k + 1) *
      ((K * (δ * (r + (0 : ℕ)))) ^ 0 / ((0 : ℕ).factorial : ℝ) +
        (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hnn : 0 ≤ (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ := by positivity
    have hKD : 1 ≤ K * (D : ℝ) ^ (k + 1) := by nlinarith
    nlinarith
  calc
    ∑ base, P.mass r δ θ base * ind base
        ≤ ∑ base, P.mass r δ θ base :=
          Finset.sum_le_sum fun base _ => by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (hind base) (P.mass_nonneg r hc₀ hδ0 hδ2 hθ hθ1 base)
    _ = 1 := P.mass_sum r hc₀ hδ0 hδ2 hθ hθ1
    _ ≤ _ := one_le_pow₀ hM1

private lemma marks_family_zero_r [NeZero L] (hc₀ : 0 ≤ c₀) {K : ℝ} (hK1 : 1 ≤ K)
    (hKR : 2 * (C.range : ℝ) ≤ K) {J D h : ℕ} (hJ : 0 < J) {δ θ τ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hD : 1 ≤ D) (hδτ : δ ≤ τ) (F : Finset (TorusSite (k + 1) L))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * (D : ℝ) + K * (J + 1) < dist (pos x) (pos y))
    (ind : (Fin (P.last 0 + 1) → Bool) → ℝ)
    (hind_le : ∀ base, ind base ≤ 1)
    (hind_zero : ∀ base,
      (¬ ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ D ∧
        (P.Chain 0 base J y ∨ P.Flag 0 base D h y)) → ind base ≤ 0) :
    (∑ base, P.mass 0 δ θ base * ind base) ≤
      (K * (D : ℝ) ^ (k + 1) * ((K * (δ * ((0 : ℕ) + J))) ^ J / (J.factorial : ℝ) +
        (D : ℝ) ^ (k + 1) * (δ * (0 : ℕ) + 1) * τ)) ^ F.card := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have hτ : 0 ≤ τ := le_trans hδ0 hδτ
  have hK0 : 0 ≤ K := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast hD)
  let M : ℝ := K * (D : ℝ) ^ (k + 1) * ((K * (δ * ((0 : ℕ) + J))) ^ J / (J.factorial : ℝ) +
      (D : ℝ) ^ (k + 1) * (δ * (0 : ℕ) + 1) * τ)
  change (∑ base, P.mass 0 δ θ base * ind base) ≤ M ^ F.card
  have hMτ : τ ≤ M := by
    have hterm1 : 0 ≤ (K * (δ * ((0 : ℕ) + J))) ^ J / (J.factorial : ℝ) := by positivity
    have hterm2 : τ ≤ (D : ℝ) ^ (k + 1) * (δ * (0 : ℕ) + 1) * τ := by
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
      nlinarith
    have hsum : τ ≤ (K * (δ * ((0 : ℕ) + J))) ^ J / (J.factorial : ℝ) +
        (D : ℝ) ^ (k + 1) * (δ * (0 : ℕ) + 1) * τ := by
      have hadd := add_le_add hterm1 hterm2
      rwa [zero_add] at hadd
    have hKD : 1 ≤ K * (D : ℝ) ^ (k + 1) := by nlinarith
    calc
      τ = 1 * τ := (one_mul τ).symm
      _ ≤ (K * (D : ℝ) ^ (k + 1)) * ((K * (δ * ((0 : ℕ) + J))) ^ J / (J.factorial : ℝ) +
            (D : ℝ) ^ (k + 1) * (δ * (0 : ℕ) + 1) * τ) :=
          mul_le_mul hKD hsum hτ (le_trans zero_le_one hKD)
  have hM0 : 0 ≤ M := le_trans hτ hMτ
  let t0 : Fin (P.last 0 + 1) := ⟨0, Nat.succ_pos _⟩
  have ht0_bond : t0.val % P.Q < P.q := by simp [t0, P.q_pos]
  have hev_at : ∀ base y, P.Chain 0 base J y ∨ P.Flag 0 base D h y →
      base t0 = true ∧ P.At 0 t0 y := by
    intro base y hy
    rcases hy with ⟨t, _, htM, hty, _⟩ | ⟨t, htM, hty, _⟩
    · have ht : t ⟨0, hJ⟩ = t0 := P.eq_zero_of_r_zero (t ⟨0, hJ⟩)
      exact ⟨ht ▸ (htM ⟨0, hJ⟩).2, ht ▸ hty hJ⟩
    · have ht : t = t0 := P.eq_zero_of_r_zero t
      exact ⟨ht ▸ htM.2, ht ▸ hty⟩
  rcases Nat.lt_trichotomy F.card 1 with hF0 | hF1 | hF2
  · have hF : F = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hF
    simp only [Finset.card_empty, pow_zero]
    calc
      ∑ base, P.mass 0 δ θ base * ind base
          ≤ ∑ base, P.mass 0 δ θ base :=
            Finset.sum_le_sum fun base _ => by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (hind_le base) (P.mass_nonneg 0 hc₀ hδ0 hδ2 hθ hθ1 base)
      _ = 1 := P.mass_sum 0 hc₀ hδ0 hδ2 hθ hθ1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hF1
    simp only [Finset.card_singleton, pow_one]
    calc
      ∑ base, P.mass 0 δ θ base * ind base
          ≤ ∑ base, P.mass 0 δ θ base * (if ∀ s ∈ ({t0} : Finset _), base s = true
              then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro base _
            apply mul_le_mul_of_nonneg_left _ (P.mass_nonneg 0 hc₀ hδ0 hδ2 hθ hθ1 base)
            by_cases hb : ∀ s ∈ ({t0} : Finset _), base s = true
            · rw [if_pos hb]
              exact hind_le base
            · rw [if_neg hb]
              apply hind_zero base
              intro hcond
              obtain ⟨y, _, hy⟩ := hcond x (Finset.mem_singleton_self x)
              have hb0 := (hev_at base y hy).1
              exact hb fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb0
      _ ≤ ∏ s ∈ ({t0} : Finset _), 2 * P.rate 0 δ θ s :=
            P.mass_factorial_bound 0 hc₀ hδ0 hδ2 hθ hθ1 {t0}
      _ = 2 * P.rate 0 δ θ t0 := Finset.prod_singleton _ _
      _ ≤ δ := (P.two_mul_rate_bond 0 hδ0 ht0_bond).2
      _ ≤ τ := hδτ
      _ ≤ M := hMτ
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hF2
    have hzero : ∀ base, ¬ (∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ D ∧
        (P.Chain 0 base J y ∨ P.Flag 0 base D h y)) := by
      intro base hcond
      obtain ⟨y₁, hy₁x, hy₁⟩ := hcond x₁ hx₁
      obtain ⟨y₂, hy₂x, hy₂⟩ := hcond x₂ hx₂
      have h12 : dist (pos y₁) (pos y₂) ≤ (C.range : ℝ) :=
        P.at_dist_le 0 ht0_bond (hev_at base y₁ hy₁).2 (hev_at base y₂ hy₂).2
      have hdist : dist (pos x₁) (pos x₂) ≤ 4 * (D : ℝ) + K * (J + 1) := by
        have htri : dist (pos x₁) (pos x₂) ≤
            dist (pos x₁) (pos y₁) + dist (pos y₁) (pos y₂) + dist (pos y₂) (pos x₂) := by
          linarith [dist_triangle (pos x₁) (pos y₂) (pos x₂),
            dist_triangle (pos x₁) (pos y₁) (pos y₂)]
        rw [dist_comm (pos x₁) (pos y₁)] at htri
        have hCR : (C.range : ℝ) ≤ K * (J + 1) := by
          have hCR0 : (0 : ℝ) ≤ (C.range : ℝ) := Nat.cast_nonneg _
          have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
          have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
          nlinarith
        have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
        linarith
      linarith [hsep x₁ hx₁ x₂ hx₂ hne]
    calc
      ∑ base, P.mass 0 δ θ base * ind base
          ≤ ∑ _base, (0 : ℝ) :=
            Finset.sum_le_sum fun base _ => by
              simpa only [mul_zero] using
                mul_le_mul_of_nonneg_left (hind_zero base (hzero base))
                  (P.mass_nonneg 0 hc₀ hδ0 hδ2 hθ hθ1 base)
      _ = 0 := by simp
      _ ≤ M ^ F.card := pow_nonneg hM0 F.card

private def marksWitnesses [NeZero L] (J D h : ℕ) (x : TorusSite (k + 1) L) :
    Finset (Finset (Fin (P.last r + 1))) :=
  (siteBall D x).biUnion fun y =>
    (P.fwdChainSets r J y 0 ∪ P.bwdChainSets r J y (r - 1)) ∪ P.flagWitnesses r D h y

private lemma mem_marksWitnesses_near [NeZero L] {J D h : ℕ} {x : TorusSite (k + 1) L}
    {A : Finset (Fin (P.last r + 1))} (hA : A ∈ P.marksWitnesses r J D h x)
    {s : Fin (P.last r + 1)} (hs : s ∈ A) :
    s.val % P.Q < P.q ∧ ∃ w, P.At r s w ∧
      dist (pos w) (pos x) ≤ 2 * (D : ℝ) + (J : ℝ) * (C.range : ℝ) := by
  simp only [marksWitnesses, Finset.mem_biUnion, siteBall, Finset.mem_filter, Finset.mem_univ,
    true_and] at hA
  obtain ⟨y, hyx, hAy⟩ := hA
  rcases Finset.mem_union.mp hAy with hch | hfl
  · rcases Finset.mem_union.mp hch with hf | hb
    · obtain ⟨hsb, w, hsw, hwy⟩ := P.mem_fwdChainSets_near r J y 0 hf s hs
      refine ⟨hsb, w, hsw, ?_⟩
      have htri := dist_triangle (pos w) (pos y) (pos x)
      have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      linarith
    · obtain ⟨hsb, w, hsw, hwy⟩ := P.mem_bwdChainSets_near r J y (r - 1) hb s hs
      refine ⟨hsb, w, hsw, ?_⟩
      have htri := dist_triangle (pos w) (pos y) (pos x)
      have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      linarith
  · obtain ⟨hsb, w, hsw, hwy⟩ := P.mem_flagWitnesses_near r hfl hs
    refine ⟨hsb, w, hsw, ?_⟩
    have htri := dist_triangle (pos w) (pos y) (pos x)
    have hJR : (0 : ℝ) ≤ (J : ℝ) * (C.range : ℝ) := by positivity
    linarith

private lemma marksWitnesses_disjoint [NeZero L] {K : ℝ} (hKR : 2 * (C.range : ℝ) ≤ K)
    {J D h : ℕ} {x₁ x₂ : TorusSite (k + 1) L}
    (hsep : 4 * (D : ℝ) + K * (J + 1) < dist (pos x₁) (pos x₂))
    {A₁ A₂ : Finset (Fin (P.last r + 1))}
    (hA₁ : A₁ ∈ P.marksWitnesses r J D h x₁) (hA₂ : A₂ ∈ P.marksWitnesses r J D h x₂) :
    Disjoint A₁ A₂ := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  obtain ⟨hsb, w₁, hw₁, hwx₁⟩ := P.mem_marksWitnesses_near r hA₁ hs₁
  obtain ⟨_, w₂, hw₂, hwx₂⟩ := P.mem_marksWitnesses_near r hA₂ hs₂
  have hw₁₂ : dist (pos w₁) (pos w₂) ≤ (C.range : ℝ) := P.at_dist_le r hsb hw₁ hw₂
  have htri : dist (pos x₁) (pos x₂) ≤
      dist (pos x₁) (pos w₁) + dist (pos w₁) (pos w₂) + dist (pos w₂) (pos x₂) := by
    linarith [dist_triangle (pos x₁) (pos w₂) (pos x₂),
      dist_triangle (pos x₁) (pos w₁) (pos w₂)]
  rw [dist_comm (pos x₁) (pos w₁)] at htri
  have hCR0 : (0 : ℝ) ≤ (C.range : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  have hKmul : (2 * (C.range : ℝ)) * ((J : ℝ) + 1) ≤ K * ((J : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hKR hJ0
  have hdist : dist (pos x₁) (pos x₂) ≤ 4 * (D : ℝ) + K * (J + 1) := by nlinarith
  linarith

private lemma marks_imp_exists_witness [NeZero L] (hr : 0 < r) {J D h : ℕ}
    {base : Fin (P.last r + 1) → Bool} {x : TorusSite (k + 1) L}
    (hx : ∃ y, dist (pos y) (pos x) ≤ D ∧ (P.Chain r base J y ∨ P.Flag r base D h y)) :
    ∃ A ∈ P.marksWitnesses r J D h x, ∀ s ∈ A, base s = true := by
  obtain ⟨y, hyx, hy⟩ := hx
  have hyB : y ∈ siteBall D x := by simp [siteBall, hyx]
  rcases hy with ⟨t, hmon, htM, hty, hstep⟩ | hfl
  · refine ⟨Finset.univ.image t, ?_, fun s hs => ?_⟩
    · simp only [marksWitnesses, Finset.mem_biUnion]
      refine ⟨y, hyB, Finset.mem_union_left _ ?_⟩
      rcases hmon with hmono | hanti
      · exact Finset.mem_union_left _
          (P.image_mem_fwdChainSets r J y 0 t hmono (fun i => (htM i).1)
            (fun _ => Nat.zero_le _) hty hstep)
      · exact Finset.mem_union_right _
          (P.image_mem_bwdChainSets r J y (r - 1) t hanti (fun i => (htM i).1)
            (fun i => by have := P.round_lt r hr (t i); omega) hty hstep)
    · rw [Finset.mem_image] at hs
      obtain ⟨i, _, rfl⟩ := hs
      exact (htM i).2
  · obtain ⟨A, hA, hAb⟩ := P.flag_imp_exists_witness r hfl
    refine ⟨A, ?_, hAb⟩
    simp only [marksWitnesses, Finset.mem_biUnion]
    exact ⟨y, hyB, Finset.mem_union_right _ hA⟩

private lemma marksWitnesses_weight_le [NeZero L] {K : ℝ}
    (hKg : 2 * (degBound C B : ℝ) ≤ K)
    (hK3_2 : 3 ^ (k + 1) * 2 ≤ K) (hK3_K1 : 3 ^ (k + 1) * flagConst C B ≤ K)
    (hr : 0 < r) {J D h : ℕ} {δ θ τ : ℝ} (hδ0 : 0 ≤ δ)
    (hD : 1 ≤ D) (hδτ : δ ≤ τ) (hhτ : (h : ℝ) * δ ≤ τ)
    (x : TorusSite (k + 1) L) :
    ∑ A ∈ P.marksWitnesses r J D h x, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
      K * (D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ) +
        (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) := by
  have hτ : 0 ≤ τ := le_trans hδ0 hδτ
  have hK0 : 0 ≤ K := le_trans (by positivity) hK3_2
  have hchain_term : (2 * (degBound C B : ℝ) * δ) ^ J * (((r + J).choose J : ℕ) : ℝ) ≤
      (K * (δ * (r + J))) ^ J / (J.factorial : ℝ) := by
    calc
      (2 * (degBound C B : ℝ) * δ) ^ J * (((r + J).choose J : ℕ) : ℝ)
          ≤ (2 * (degBound C B : ℝ) * δ) ^ J * (((r + J : ℕ) : ℝ) ^ J / (J.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (choose_le_pow_div_real (r + J) J) (by positivity)
      _ = (2 * (degBound C B : ℝ) * (δ * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ) := by
            rw [Nat.cast_add]
            have hmul : (2 * (degBound C B : ℝ) * δ) ^ J * ((r : ℝ) + (J : ℝ)) ^ J =
                (2 * (degBound C B : ℝ) * (δ * ((r : ℝ) + (J : ℝ)))) ^ J := by
              rw [← mul_pow]; ring_nf
            calc
              (2 * (degBound C B : ℝ) * δ) ^ J * (((r : ℝ) + (J : ℝ)) ^ J / (J.factorial : ℝ))
                  = ((2 * (degBound C B : ℝ) * δ) ^ J * ((r : ℝ) + (J : ℝ)) ^ J) /
                      (J.factorial : ℝ) := by ring
              _ = (2 * (degBound C B : ℝ) * (δ * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ) := by
                    rw [hmul]
      _ ≤ (K * (δ * ((r : ℝ) + (J : ℝ)))) ^ J / (J.factorial : ℝ) := by
            gcongr
  have hy_bound : ∀ y ∈ siteBall D x,
      ∑ A ∈ (P.fwdChainSets r J y 0 ∪ P.bwdChainSets r J y (r - 1)) ∪ P.flagWitnesses r D h y,
        ∏ s ∈ A, 2 * P.rate r δ θ s ≤
      2 * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ)) +
        flagConst C B * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ := by
    intro y _
    have hnn_f : ∀ A ∈ P.fwdChainSets r J y 0, 0 ≤ ∏ s ∈ A, 2 * P.rate r δ θ s := fun A hA =>
      Finset.prod_nonneg fun s hs =>
        (P.two_mul_rate_bond r hδ0 (P.mem_fwdChainSets_bond r J y 0 hA s hs)).1
    have hnn_b : ∀ A ∈ P.bwdChainSets r J y (r - 1), 0 ≤ ∏ s ∈ A, 2 * P.rate r δ θ s :=
      fun A hA => Finset.prod_nonneg fun s hs =>
        (P.two_mul_rate_bond r hδ0 (P.mem_bwdChainSets_bond r J y (r - 1) hA s hs)).1
    have hu1 : ∑ A ∈ (P.fwdChainSets r J y 0 ∪ P.bwdChainSets r J y (r - 1)) ∪
        P.flagWitnesses r D h y, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (∑ A ∈ P.fwdChainSets r J y 0 ∪ P.bwdChainSets r J y (r - 1),
          ∏ s ∈ A, 2 * P.rate r δ θ s) +
        ∑ A ∈ P.flagWitnesses r D h y, ∏ s ∈ A, 2 * P.rate r δ θ s := by
      apply sum_union_le
      intro A hA
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hA).1 with h1 | h2
      · exact hnn_f A h1
      · exact hnn_b A h2
    have hu2 : ∑ A ∈ P.fwdChainSets r J y 0 ∪ P.bwdChainSets r J y (r - 1),
        ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (∑ A ∈ P.fwdChainSets r J y 0, ∏ s ∈ A, 2 * P.rate r δ θ s) +
        ∑ A ∈ P.bwdChainSets r J y (r - 1), ∏ s ∈ A, 2 * P.rate r δ θ s :=
      sum_union_le _ _ _ fun A hA => hnn_f A (Finset.mem_inter.mp hA).1
    have hf_le : ∑ A ∈ P.fwdChainSets r J y 0, ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (K * (δ * (r + J))) ^ J / (J.factorial : ℝ) := by
      have h := P.fwdChainSets_weight_le r hr (θ := θ) hδ0 J y 0 (Nat.zero_le r)
      simp only [Nat.sub_zero] at h
      exact le_trans h hchain_term
    have hb_le : ∑ A ∈ P.bwdChainSets r J y (r - 1), ∏ s ∈ A, 2 * P.rate r δ θ s ≤
        (K * (δ * (r + J))) ^ J / (J.factorial : ℝ) := by
      have h := P.bwdChainSets_weight_le r (θ := θ) hδ0 J y (r - 1)
      have hsub : r - 1 + 1 + J = r + J := by omega
      rw [hsub] at h
      exact le_trans h hchain_term
    have hfl_le := P.flagWitnesses_weight_le r (θ := θ) hδ0 hD hδτ hhτ y
    linarith
  calc
    ∑ A ∈ P.marksWitnesses r J D h x, ∏ s ∈ A, 2 * P.rate r δ θ s
        ≤ ∑ y ∈ siteBall D x,
            ∑ A ∈ (P.fwdChainSets r J y 0 ∪ P.bwdChainSets r J y (r - 1)) ∪
              P.flagWitnesses r D h y, ∏ s ∈ A, 2 * P.rate r δ θ s := by
          unfold marksWitnesses
          apply sum_biUnion_le
          intro y hy A hA
          apply Finset.prod_nonneg
          intro s hs
          have hAW : A ∈ P.marksWitnesses r J D h x := Finset.mem_biUnion.mpr ⟨y, hy, hA⟩
          exact (P.two_mul_rate_bond r hδ0 (P.mem_marksWitnesses_near r hAW hs).1).1
    _ ≤ ∑ _y ∈ siteBall D x, (2 * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ)) +
          flagConst C B * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) :=
          Finset.sum_le_sum hy_bound
    _ = ((siteBall D x).card : ℝ) * (2 * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ)) +
          flagConst C B * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (D : ℝ)) ^ (k + 1) * (2 * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ)) +
          flagConst C B * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) := by
          apply mul_le_mul_of_nonneg_right (card_siteBall_le hD x)
          have : 0 ≤ flagConst C B := by unfold flagConst; positivity
          positivity
    _ = (3 ^ (k + 1) * 2) * ((D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ))) +
          (3 ^ (k + 1) * flagConst C B) *
            ((D : ℝ) ^ (k + 1) * ((D : ℝ) ^ (k + 1) * (δ * r + 1) * τ)) := by
          rw [mul_pow]; ring
    _ ≤ K * ((D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ))) +
          K * ((D : ℝ) ^ (k + 1) * ((D : ℝ) ^ (k + 1) * (δ * r + 1) * τ)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hK3_2 (by positivity)
          · exact mul_le_mul_of_nonneg_right hK3_K1 (by positivity)
    _ = K * (D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ) +
          (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ) := by ring

private lemma marks_family_pos [NeZero L] (hc₀ : 0 ≤ c₀) {K : ℝ}
    (hKR : 2 * (C.range : ℝ) ≤ K) (hKg : 2 * (degBound C B : ℝ) ≤ K)
    (hK3_2 : 3 ^ (k + 1) * 2 ≤ K) (hK3_K1 : 3 ^ (k + 1) * flagConst C B ≤ K)
    (hr : 0 < r) {J D h : ℕ} {δ θ τ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hD : 1 ≤ D) (hδτ : δ ≤ τ) (hhτ : (h : ℝ) * δ ≤ τ)
    (F : Finset (TorusSite (k + 1) L))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * (D : ℝ) + K * (J + 1) < dist (pos x) (pos y))
    (ind : (Fin (P.last r + 1) → Bool) → ℝ)
    (hind_le : ∀ base, ind base ≤ 1)
    (hind_zero : ∀ base,
      (¬ ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ D ∧
        (P.Chain r base J y ∨ P.Flag r base D h y)) → ind base ≤ 0) :
    (∑ base, P.mass r δ θ base * ind base) ≤
      (K * (D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ) +
        (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ)) ^ F.card := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  let M : ℝ := K * (D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ) +
      (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ)
  calc
    ∑ base, P.mass r δ θ base * ind base
        ≤ ∏ x ∈ F, ∑ A ∈ P.marksWitnesses r J D h x, ∏ s ∈ A, 2 * P.rate r δ θ s :=
          family_bound (P.mass r δ θ) (P.mass_nonneg r hc₀ hδ0 hδ2 hθ hθ1)
            (fun s => 2 * P.rate r δ θ s)
            (fun A => by
              refine le_trans (le_of_eq ?_) (P.mass_factorial_bound r hc₀ hδ0 hδ2 hθ hθ1 A)
              refine Finset.sum_congr (by ext c; simp) fun c _ => ?_
              by_cases hA : ∀ t ∈ A, c t = true <;> simp [hA])
            F (P.marksWitnesses r J D h)
            (fun x₁ hx₁ x₂ hx₂ hne _ hA₁ _ hA₂ =>
              P.marksWitnesses_disjoint r hKR (hsep x₁ hx₁ x₂ hx₂ hne) hA₁ hA₂)
            ind hind_le
            (fun base hno => hind_zero base fun hEv =>
              hno fun x hx => P.marks_imp_exists_witness r hr (hEv x hx))
    _ ≤ ∏ _x ∈ F, M := by
          apply prod_le_prod_nonneg
          · intro x _
            exact Finset.sum_nonneg fun A hA =>
              Finset.prod_nonneg fun s hs =>
                (P.two_mul_rate_bond r hδ0 (P.mem_marksWitnesses_near r hA hs).1).1
          · intro x _
            exact P.marksWitnesses_weight_le r hKg hK3_2 hK3_K1 hr hδ0 hD hδτ hhτ x
    _ = M ^ F.card := Finset.prod_const M

end Helpers

section Bounds

variable (C B) in
/-- **Flags are rare.** `T = δ r` is the length of the period and `h δ ≤ τ`. -/
theorem flag_prob : ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (m₀ : ℕ) (c₀ w₀ : ℝ), 0 ≤ c₀ →
    ∀ (P : TorusRound C L B m₀ c₀ w₀) (r D h : ℕ) (δ θ τ : ℝ), 0 < δ → δ ≤ 2 → 0 ≤ θ → θ ≤ 1 →
      1 ≤ D → δ ≤ τ → h * δ ≤ τ → ∀ x : TorusSite (k + 1) L,
        ∑ base, P.mass r δ θ base * (if P.Flag r base D h x then (1 : ℝ) else 0) ≤
          K * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ := by
  refine ⟨flagConst C B, ?_, ?_⟩
  · unfold flagConst
    have hnn1 : (0 : ℝ) ≤ 2 * (degBound C B : ℝ) := by positivity
    have hnn2 : (0 : ℝ) ≤ 2 * 3 ^ (k + 1) * (degBound C B : ℝ) ^ 2 := by positivity
    linarith
  · intro L _ m₀ c₀ w₀ hc₀ P r D h δ θ τ hδ hδ2 hθ hθ1 hD hδτ hhτ x
    have hδ0 : 0 ≤ δ := le_of_lt hδ
    calc
      ∑ base, P.mass r δ θ base * (if P.Flag r base D h x then (1 : ℝ) else 0)
          ≤ ∑ A ∈ P.flagWitnesses r D h x, ∏ t ∈ A, 2 * P.rate r δ θ t := by
            apply union_bound (P.mass r δ θ) (P.mass_nonneg r hc₀ hδ0 hδ2 hθ hθ1)
              (fun t => 2 * P.rate r δ θ t)
              (fun A => by
                refine le_trans (le_of_eq ?_) (P.mass_factorial_bound r hc₀ hδ0 hδ2 hθ hθ1 A)
                refine Finset.sum_congr (by ext c; simp) fun c _ => ?_
                by_cases hA : ∀ t ∈ A, c t = true <;> simp [hA])
              (P.flagWitnesses r D h x)
            · intro base
              split_ifs <;> norm_num
            · intro base hno
              split_ifs with hf
              · exact absurd (P.flag_imp_exists_witness r hf) hno
              · exact le_rfl
      _ ≤ flagConst C B * (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ :=
            P.flagWitnesses_weight_le r hδ0 hD hδτ hhτ x

variable (C B) in
/-- **Chains and flags at many separated sites.** -/
theorem marks_family : ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (m₀ : ℕ) (c₀ w₀ : ℝ), 0 ≤ c₀ →
    ∀ (P : TorusRound C L B m₀ c₀ w₀) (r J D h : ℕ) (δ θ τ : ℝ), 0 < δ → δ ≤ 2 → 0 ≤ θ → θ ≤ 1 →
      1 ≤ D → δ ≤ τ → h * δ ≤ τ → ∀ F : Finset (TorusSite (k + 1) L),
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4 * (D : ℝ) + K * (J + 1) < dist (pos x) (pos y)) →
        ∑ base, P.mass r δ θ base * (if ∀ x ∈ F, ∃ y, dist (pos y) (pos x) ≤ D ∧
            (P.Chain r base J y ∨ P.Flag r base D h y) then (1 : ℝ) else 0) ≤
          (K * (D : ℝ) ^ (k + 1) * ((K * (δ * (r + J))) ^ J / (J.factorial : ℝ) +
            (D : ℝ) ^ (k + 1) * (δ * r + 1) * τ)) ^ F.card := by
  have hKex : ∃ K : ℝ, 1 ≤ K ∧ 2 * (C.range : ℝ) ≤ K ∧ 2 * (degBound C B : ℝ) ≤ K ∧
      3 ^ (k + 1) * 2 ≤ K ∧ 3 ^ (k + 1) * flagConst C B ≤ K := by
    let K0 : ℝ := max (max 1 (2 * (C.range : ℝ)))
      (max (2 * (degBound C B : ℝ)) (3 ^ (k + 1) * (2 + flagConst C B)))
    have hK3 : 3 ^ (k + 1) * (2 + flagConst C B) ≤ K0 :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hK1_nn : 0 ≤ flagConst C B := by unfold flagConst; positivity
    exact ⟨K0,
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hK3,
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hK3⟩
  obtain ⟨K, hK1, hKR, hKg, hK3_2, hK3_K1⟩ := hKex
  refine ⟨K, hK1, ?_⟩
  intro L _ m₀ c₀ w₀ hc₀ P r J D h δ θ τ hδ hδ2 hθ hθ1 hD hδτ hhτ F hsep
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · apply P.marks_family_zero_J r hc₀ hK1 hδ hδ2 hθ hθ1 hD hδτ F
    intro base
    split_ifs <;> norm_num
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · apply P.marks_family_zero_r hc₀ hK1 hKR hJ hδ hδ2 hθ hθ1 hD hδτ F hsep
      · intro base
        split_ifs <;> norm_num
      · intro base hno
        rw [if_neg hno]
    · apply P.marks_family_pos r hc₀ hKR hKg hK3_2 hK3_K1 hr hδ hδ2 hθ hθ1 hD hδτ hhτ F hsep
      · intro base
        split_ifs <;> norm_num
      · intro base hno
        rw [if_neg hno]

/-- **Most pictures are sane** if the mesh is fine. -/
theorem sane_prob [NeZero L] (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ∑ base, P.mass r δ θ base * (if P.Sane r δ θ base then (0 : ℝ) else 1) ≤ r * (P.q * δ) ^ 2 := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  let Z : Finset (Fin (P.last r + 1)) := Finset.univ.filter fun t => P.rate r δ θ t = 0
  let R : Finset (Fin (P.last r + 1) × Fin (P.last r + 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p =>
      p.1.val % P.Q < P.q ∧ p.2.val % P.Q < P.q ∧ P.round r p.1 = P.round r p.2 ∧ p.1 ≠ p.2
  have hpt : ∀ base : Fin (P.last r + 1) → Bool,
      (if P.Sane r δ θ base then (0 : ℝ) else 1) ≤
        (∑ t ∈ Z, if base t = true then (1 : ℝ) else 0) +
          ∑ p ∈ R, if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0 := by
    intro base
    by_cases hs : P.Sane r δ θ base
    · rw [if_pos hs]
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · rw [if_neg hs]
      rw [Sane, not_and_or] at hs
      rcases hs with h1 | h2
      · push_neg at h1
        obtain ⟨t, hrt, hbt⟩ := h1
        have hbt' : base t = true := by cases h : base t <;> simp_all
        have htZ : t ∈ Z := by simp [Z, hrt]
        have hle : (1 : ℝ) ≤ ∑ s ∈ Z, if base s = true then (1 : ℝ) else 0 := by
          have h := Finset.single_le_sum (f := fun s => if base s = true then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) htZ
          rw [if_pos hbt'] at h
          exact h
        have hnn : 0 ≤ ∑ p ∈ R, if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
      · push_neg at h2
        obtain ⟨t₁, t₂, ht₁, ht₂, hrr, hne⟩ := h2
        have hpR : (t₁, t₂) ∈ R := by simp [R, ht₁.1, ht₂.1, hrr, hne]
        have hle : (1 : ℝ) ≤ ∑ p ∈ R, if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0 := by
          have h := Finset.single_le_sum
            (f := fun p : Fin (P.last r + 1) × Fin (P.last r + 1) =>
              if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hpR
          rw [if_pos ⟨ht₁.2, ht₂.2⟩] at h
          exact h
        have hnn : 0 ≤ ∑ s ∈ Z, if base s = true then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
  have hZ : ∑ t ∈ Z, ∑ base, P.mass r δ θ base * (if base t = true then (1 : ℝ) else 0) ≤ 0 := by
    calc
      ∑ t ∈ Z, ∑ base, P.mass r δ θ base * (if base t = true then (1 : ℝ) else 0)
          ≤ ∑ _t ∈ Z, (0 : ℝ) := by
            apply Finset.sum_le_sum
            intro t ht
            simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hfac := P.mass_factorial_bound r hc₀ hδ0 hδ2 hθ hθ1 {t}
            rw [Finset.prod_singleton, ht, mul_zero] at hfac
            simp only [Finset.mem_singleton, forall_eq] at hfac
            exact hfac
      _ = 0 := by simp
  have hR_term : ∀ p ∈ R,
      ∑ base, P.mass r δ θ base * (if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0) ≤
        δ ^ 2 := by
    intro p hp
    simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hfac := P.mass_factorial_bound r hc₀ hδ0 hδ2 hθ hθ1 {p.1, p.2}
    rw [Finset.prod_pair hp.2.2.2] at hfac
    have h1 := P.two_mul_rate_bond r (θ := θ) hδ0 hp.1
    have h2 := P.two_mul_rate_bond r (θ := θ) hδ0 hp.2.1
    calc
      ∑ base, P.mass r δ θ base * (if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0)
          = ∑ base, P.mass r δ θ base *
              (if ∀ s ∈ ({p.1, p.2} : Finset _), base s = true then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro base _
            simp
      _ ≤ (2 * P.rate r δ θ p.1) * (2 * P.rate r δ θ p.2) := hfac
      _ ≤ δ * δ := mul_le_mul h1.2 h2.2 h2.1 hδ0
      _ = δ ^ 2 := by ring
  have hR_card : R.card ≤ r * (P.q * P.q) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hemp : R = ∅ := by
        ext p
        simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hp
        exact hp.2.2.2 ((P.eq_zero_of_r_zero p.1).trans (P.eq_zero_of_r_zero p.2).symm)
      simp [hemp]
    · have hinj : R.card ≤ (Finset.range r ×ˢ (Finset.range P.q ×ˢ Finset.range P.q)).card := by
        refine Finset.card_le_card_of_injOn
          (fun p : Fin (P.last r + 1) × Fin (P.last r + 1) =>
            (P.round r p.1, (p.1.val % P.Q, p.2.val % P.Q))) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          exact ⟨P.round_lt r hr p.1, hp.1, hp.2.1⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp₁ hp₂
          have hdiv1 : p₁.1.val / P.Q = p₂.1.val / P.Q := congrArg Prod.fst heq
          have hmod1 : p₁.1.val % P.Q = p₂.1.val % P.Q := congrArg (fun x => x.2.1) heq
          have hmod2 : p₁.2.val % P.Q = p₂.2.val % P.Q := congrArg (fun x => x.2.2) heq
          have hdiv2 : p₁.2.val / P.Q = p₂.2.val / P.Q :=
            hp₁.2.2.1.symm.trans (hdiv1.trans hp₂.2.2.1)
          apply Prod.ext <;> apply Fin.ext
          · rw [← Nat.div_add_mod p₁.1.val P.Q, ← Nat.div_add_mod p₂.1.val P.Q, hdiv1, hmod1]
          · rw [← Nat.div_add_mod p₁.2.val P.Q, ← Nat.div_add_mod p₂.2.val P.Q, hdiv2, hmod2]
      simpa [Finset.card_product, Finset.card_range] using hinj
  calc
    ∑ base, P.mass r δ θ base * (if P.Sane r δ θ base then (0 : ℝ) else 1)
        ≤ ∑ base, P.mass r δ θ base *
            ((∑ t ∈ Z, if base t = true then (1 : ℝ) else 0) +
              ∑ p ∈ R, if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun base _ =>
            mul_le_mul_of_nonneg_left (hpt base) (P.mass_nonneg r hc₀ hδ0 hδ2 hθ hθ1 base)
    _ = (∑ base, ∑ t ∈ Z, P.mass r δ θ base * (if base t = true then (1 : ℝ) else 0)) +
          ∑ base, ∑ p ∈ R, P.mass r δ θ base *
            (if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro base _
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    _ = (∑ t ∈ Z, ∑ base, P.mass r δ θ base * (if base t = true then (1 : ℝ) else 0)) +
          ∑ p ∈ R, ∑ base, P.mass r δ θ base *
            (if base p.1 = true ∧ base p.2 = true then (1 : ℝ) else 0) := by
          congr 1 <;> exact Finset.sum_comm
    _ ≤ 0 + ∑ _p ∈ R, δ ^ 2 := add_le_add hZ (Finset.sum_le_sum hR_term)
    _ = (R.card : ℝ) * δ ^ 2 := by rw [zero_add, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r * (P.q * P.q) : ℕ) : ℝ) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hR_card) (sq_nonneg δ)
    _ = r * (P.q * δ) ^ 2 := by push_cast; ring

end Bounds

end HeisenbergDyson.Torus.TorusRound
