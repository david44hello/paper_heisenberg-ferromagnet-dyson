-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.ShortPaths

@[expose] public section

/-!
# A local Poincaré inequality on the free slots

If fewer than `2 d` sites in a ball are blocked, then the values of a function at two free slots in
the ball differ by at most the root of the radius times the Dirichlet form in a slightly larger ball.
-/

noncomputable section
open scoped Classical BigOperators

namespace HeisenbergDyson.Paths

variable {d : ℕ}

/-- The cube of radius `r` around `x`. -/
def cube (x : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (x j - r) (x j + r)

/-- The Dirichlet form of `Y` over the pairs of free slots that are joined by a step in `A` and start
in the cube of radius `r` around `x`. -/
def cubeEnergy {B : Type} [Fintype B] (A : Finset (Fin d → ℤ)) (H : Set ((Fin d → ℤ) × B))
    (Y : (Fin d → ℤ) × B → ℝ) (x : Fin d → ℤ) (r : ℕ) : ℝ :=
  ∑ w ∈ cube x r, ∑ v ∈ A, ∑ c, ∑ c',
    if (w, c) ∈ H ∧ (w + v, c') ∈ H then (Y (w + v, c') - Y (w, c)) ^ 2 else 0

private def siteEnergy {B : Type} [Fintype B] (A : Finset (Fin d → ℤ))
    (H : Set ((Fin d → ℤ) × B)) (Y : (Fin d → ℤ) × B → ℝ)
    (w : Fin d → ℤ) : ℝ :=
  ∑ v ∈ A, ∑ c, ∑ c',
    if (w, c) ∈ H ∧ (w + v, c') ∈ H then (Y (w + v, c') - Y (w, c)) ^ 2 else 0

private lemma siteEnergy_nonneg {B : Type} [Fintype B]
    (A : Finset (Fin d → ℤ)) (H : Set ((Fin d → ℤ) × B))
    (Y : (Fin d → ℤ) × B → ℝ) (w : Fin d → ℤ) :
    0 ≤ siteEnergy A H Y w := by
  unfold siteEnergy
  apply Finset.sum_nonneg
  intro v hv
  apply Finset.sum_nonneg
  intro c hc
  apply Finset.sum_nonneg
  intro c' hc'
  split_ifs <;> positivity

private lemma cubeEnergy_nonneg {B : Type} [Fintype B]
    (A : Finset (Fin d → ℤ)) (H : Set ((Fin d → ℤ) × B))
    (Y : (Fin d → ℤ) × B → ℝ) (x : Fin d → ℤ) (r : ℕ) :
    0 ≤ cubeEnergy A H Y x r := by
  change 0 ≤ ∑ w ∈ cube x r, siteEnergy A H Y w
  exact Finset.sum_nonneg fun w _ => siteEnergy_nonneg A H Y w

private lemma edge_sq_le_siteEnergy {B : Type} [Fintype B]
    (A : Finset (Fin d → ℤ)) (H : Set ((Fin d → ℤ) × B))
    (Y : (Fin d → ℤ) × B → ℝ) (w v : Fin d → ℤ) (c c' : B)
    (hv : v ∈ A) (hw : (w, c) ∈ H) (hw' : (w + v, c') ∈ H) :
    (Y (w + v, c') - Y (w, c)) ^ 2 ≤ siteEnergy A H Y w := by
  classical
  let f : (Fin d → ℤ) → B → B → ℝ := fun a b b' =>
    if (w, b) ∈ H ∧ (w + a, b') ∈ H then
      (Y (w + a, b') - Y (w, b)) ^ 2
    else 0
  have hf : ∀ a b b', 0 ≤ f a b b' := by
    intro a b b'
    dsimp only [f]
    split_ifs <;> positivity
  have h₁ : f v c c' ≤ ∑ b', f v c b' :=
    Finset.single_le_sum (fun b' _ => hf v c b') (Finset.mem_univ c')
  have h₂ : (∑ b', f v c b') ≤ ∑ b, ∑ b', f v b b' :=
    Finset.single_le_sum
      (fun b _ => Finset.sum_nonneg fun b' _ => hf v b b')
      (Finset.mem_univ c)
  have h₃ :
      (∑ b, ∑ b', f v b b') ≤ ∑ a ∈ A, ∑ b, ∑ b', f a b b' :=
    Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun b' _ => hf a b b')
      hv
  change (Y (w + v, c') - Y (w, c)) ^ 2 ≤
    ∑ a ∈ A, ∑ b, ∑ b', f a b b'
  simpa only [f, if_pos (And.intro hw hw')] using h₁.trans (h₂.trans h₃)

/-- The discrete Cauchy–Schwarz estimate, proved without a telescoping-sum API. -/
private lemma path_sq_le (y : ℕ → ℝ) (n : ℕ) :
    (y 0 - y n) ^ 2 ≤
      (n : ℝ) * ∑ i ∈ Finset.range n, (y (i + 1) - y i) ^ 2 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        norm_num [Finset.sum_range_succ] <;> nlinarith
      · have hnpos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hn
        have hweighted :
            0 ≤ ((n : ℝ) + 1) *
              ((n : ℝ) *
                (∑ i ∈ Finset.range n, (y (i + 1) - y i) ^ 2) -
                (y 0 - y n) ^ 2) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr ih)
        have hsq :=
          sq_nonneg ((y n - y 0) - (n : ℝ) * (y (n + 1) - y n))
        rw [Finset.sum_range_succ, Nat.cast_succ]
        by_contra hbad
        have hstrict := mul_pos hnpos (sub_pos.mpr (lt_of_not_ge hbad))
        nlinarith only [hweighted, hsq, hstrict]

/-- Distinct starting sites allow all path-edge energies to be charged to the cube. -/
private lemma path_energy_le {B : Type} [Fintype B]
    (A : Finset (Fin d → ℤ)) (H : Set ((Fin d → ℤ) × B))
    (Y : (Fin d → ℤ) × B → ℝ) (x : Fin d → ℤ) (r n : ℕ)
    (π : ℕ → (Fin d → ℤ) × B)
    (hH : ∀ i < n, π i ∈ H ∧ π (i + 1) ∈ H)
    (hcube : ∀ i < n, (π i).1 ∈ cube x r)
    (hA : ∀ i < n, (π (i + 1)).1 - (π i).1 ∈ A)
    (hinj : ∀ i < n, ∀ j < n, (π i).1 = (π j).1 → i = j) :
    (∑ i ∈ Finset.range n, (Y (π (i + 1)) - Y (π i)) ^ 2) ≤
      cubeEnergy A H Y x r := by
  classical
  have hlocal : ∀ i < n,
      (Y (π (i + 1)) - Y (π i)) ^ 2 ≤ siteEnergy A H Y (π i).1 := by
    intro i hi
    have hadd :
        (π i).1 + ((π (i + 1)).1 - (π i).1) = (π (i + 1)).1 := by
      abel
    have hnext :
        ((π i).1 + ((π (i + 1)).1 - (π i).1), (π (i + 1)).2) ∈ H := by
      rw [hadd]
      exact (hH i hi).2
    have he := edge_sq_le_siteEnergy A H Y
      (π i).1 ((π (i + 1)).1 - (π i).1)
      (π i).2 (π (i + 1)).2
      (hA i hi) (hH i hi).1 hnext
    simpa only [hadd] using he
  calc
    (∑ i ∈ Finset.range n, (Y (π (i + 1)) - Y (π i)) ^ 2) ≤
        ∑ i ∈ Finset.range n, siteEnergy A H Y (π i).1 :=
      Finset.sum_le_sum fun i hi => hlocal i (Finset.mem_range.mp hi)
    _ = ∑ w ∈ (Finset.range n).image (fun i => (π i).1),
        siteEnergy A H Y w := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
    _ ≤ ∑ w ∈ cube x r, siteEnergy A H Y w := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        exact hcube i (Finset.mem_range.mp hi)
      · intro w hw hnot
        exact siteEnergy_nonneg A H Y w
    _ = cubeEnergy A H Y x r := rfl

private lemma mem_cube_iff (x w : Fin d → ℤ) (r : ℕ) :
    w ∈ cube x r ↔ Near r x w := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Near, abs_le]
  constructor
  · intro h j
    have hj := h j
    constructor <;> omega
  · intro h j
    have hj := h j
    constructor <;> omega

private lemma card_cube (x : Fin d → ℤ) (r : ℕ) :
    (cube x r).card = (2 * r + 1) ^ d := by
  have hlen (j : Fin d) :
      (Finset.Icc (x j - (r : ℤ)) (x j + (r : ℤ))).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  unfold cube
  rw [Fintype.card_piFinset]
  simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A local cube is contained in a larger cube when the radii add up appropriately. -/
private lemma cube_contains_near
    {x u : Fin d → ℤ} {m ρ R : ℕ}
    (hu : Near m x u) (hR : m + ρ ≤ R) :
    ∀ w, Near ρ u w → w ∈ cube x R := by
  intro w hw
  apply (mem_cube_iff x w R).2
  intro j
  have huj := abs_le.mp (hu j)
  have hwj := abs_le.mp (hw j)
  have hR' : (m : ℤ) + (ρ : ℤ) ≤ (R : ℤ) := by
    exact_mod_cast hR
  apply abs_le.mpr
  constructor <;> omega

private lemma cube_mono {x : Fin d → ℤ} {r R : ℕ} (h : r ≤ R) :
    cube x r ⊆ cube x R := by
  intro w hw
  apply (mem_cube_iff x w R).2
  intro j
  exact (((mem_cube_iff x w r).1 hw) j).trans (by exact_mod_cast h)

/-- Deleting a loop contradicts minimality of the number of steps. -/
private theorem joined_simple
    (A : Finset (Fin d → ℤ)) (Q : (Fin d → ℤ) → Prop)
    (u v : Fin d → ℤ) (h : Joined A Q u v) :
    ∃ (n : ℕ) (π : ℕ → Fin d → ℤ),
      π 0 = u ∧ π n = v ∧
      (∀ i < n, π (i + 1) - π i ∈ A) ∧
      (∀ i ≤ n, Q (π i)) ∧
      (∀ i ≤ n, ∀ j ≤ n, π i = π j → i = j) := by
  classical
  unfold Joined at h
  let n := Nat.find h
  obtain ⟨π, h0, hn, hstep, hQ⟩ := Nat.find_spec h
  refine ⟨n, π, h0, hn, hstep, hQ, ?_⟩
  have hno : ∀ i j, i < j → j ≤ n → π i = π j → False := by
    intro i j hij hj heq
    let k := n - (j - i)
    let σ : ℕ → Fin d → ℤ := fun t =>
      if t ≤ i then π t else π (t + (j - i))
    have hk : k < n := by
      dsimp only [k]
      omega
    have hki : i ≤ k := by
      dsimp only [k]
      omega
    have hsum : k + (j - i) = n := by
      dsimp only [k]
      omega
    refine (Nat.find_min h hk) ⟨σ, ?_, ?_, ?_, ?_⟩
    · dsimp only [σ]
      rw [if_pos (Nat.zero_le i)]
      exact h0
    · dsimp only [σ]
      by_cases hle : k ≤ i
      · have heki : k = i := by omega
        have hejn : j = n := by omega
        rw [if_pos hle, heki, heq, hejn]
        exact hn
      · rw [if_neg hle, hsum]
        exact hn
    · intro t ht
      dsimp only [σ]
      by_cases hti : t + 1 ≤ i
      · rw [if_pos hti, if_pos (by omega : t ≤ i)]
        exact hstep t (by omega)
      · by_cases ht0 : t ≤ i
        · have hti_eq : t = i := by omega
          rw [if_neg hti, if_pos ht0, hti_eq]
          have harith : i + 1 + (j - i) = j + 1 := by omega
          rw [harith, heq]
          exact hstep j (by omega)
        · rw [if_neg hti, if_neg ht0]
          have harith :
              t + 1 + (j - i) = (t + (j - i)) + 1 := by omega
          rw [harith]
          exact hstep (t + (j - i)) (by omega)
    · intro t ht
      dsimp only [σ]
      split_ifs with hti
      · exact hQ t (by omega)
      · exact hQ (t + (j - i)) (by omega)
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (hno i j hij hj heq)
  · exact hij
  · exact False.elim (hno j i hji hi heq.symm)

/-- A shortest path confined to a cube has at most as many vertices as the cube. -/
private theorem joined_cube_bound
    (A : Finset (Fin d → ℤ)) (Q : (Fin d → ℤ) → Prop)
    (ρ : ℕ) (u v : Fin d → ℤ)
    (h : Joined A (fun w => Q w ∧ Near ρ u w) u v) :
    ∃ (n : ℕ) (π : ℕ → Fin d → ℤ),
      π 0 = u ∧ π n = v ∧
      (∀ i < n, π (i + 1) - π i ∈ A) ∧
      (∀ i ≤ n, Q (π i) ∧ Near ρ u (π i)) ∧
      n + 1 ≤ (2 * ρ + 1) ^ d ∧
      (∀ i ≤ n, ∀ j ≤ n, π i = π j → i = j) := by
  obtain ⟨n, π, h0, hn, hstep, hQ, hinj⟩ :=
    joined_simple A (fun w => Q w ∧ Near ρ u w) u v h
  refine ⟨n, π, h0, hn, hstep, hQ, ?_, hinj⟩
  have hcard : ((Finset.range (n + 1)).image π).card = n + 1 := by
    rw [Finset.card_image_iff.mpr ?_, Finset.card_range]
    intro i hi j hj heq
    have hi' : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    have hj' : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    exact hinj i hi' j hj' heq
  have hsub : (Finset.range (n + 1)).image π ⊆ cube u ρ := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have hi' : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    exact (mem_cube_iff u (π i) ρ).2 (hQ i hi').2
  calc
    n + 1 = ((Finset.range (n + 1)).image π).card := hcard.symm
    _ ≤ (cube u ρ).card := Finset.card_le_card hsub
    _ = (2 * ρ + 1) ^ d := card_cube u ρ

/-- Transfer the blocked-site bound in a containing cube to the hypothesis of `short_paths`. -/
private theorem close_free_paths
    (hd : 2 ≤ d) (A : Finset (Fin d → ℤ)) (hsymm : ∀ v ∈ A, -v ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) :
    ∃ ρ : ℕ, 2 * d + 2 < ρ ∧
      ∀ (F : Set (Fin d → ℤ)) (x : Fin d → ℤ) (R : ℕ),
        ((cube x R).filter fun w => w ∈ F).card < 2 * d →
        ∀ (u v : Fin d → ℤ), u ∉ F → v ∉ F → Near (2 * d + 2) u v →
          (∀ w, Near ρ u w → w ∈ cube x R) →
          Joined A (fun w => w ∉ F ∧ Near ρ u w) u v := by
  obtain ⟨ρ, hρ, hshort⟩ := short_paths hd A hsymm hgen (2 * d + 2)
  refine ⟨ρ, hρ, ?_⟩
  intro F x R hblocked u v hu hv huv hcontains
  apply hshort F u v hu hv huv
  have hsub :
      F ∩ {w | Near ρ u w} ⊆
        (↑((cube x R).filter fun w => w ∈ F) : Set (Fin d → ℤ)) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨hcontains w hw.2, hw.1⟩
  calc
    (F ∩ {w | Near ρ u w}).ncard ≤
        (↑((cube x R).filter fun w => w ∈ F) : Set (Fin d → ℤ)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((cube x R).filter fun w => w ∈ F).card :=
      Set.ncard_coe_finset _
    _ < 2 * d := hblocked

/-- Close free sites are joined by simple paths with a uniform bound on their number of vertices. -/
private theorem bounded_close_free_paths
    (hd : 2 ≤ d) (A : Finset (Fin d → ℤ)) (hsymm : ∀ v ∈ A, -v ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) :
    ∃ ρ : ℕ, 2 * d + 2 < ρ ∧
      ∀ (F : Set (Fin d → ℤ)) (x : Fin d → ℤ) (R : ℕ),
        ((cube x R).filter fun w => w ∈ F).card < 2 * d →
        ∀ (u v : Fin d → ℤ), u ∉ F → v ∉ F → Near (2 * d + 2) u v →
          (∀ w, Near ρ u w → w ∈ cube x R) →
          ∃ (n : ℕ) (π : ℕ → Fin d → ℤ),
            π 0 = u ∧ π n = v ∧
            (∀ i < n, π (i + 1) - π i ∈ A) ∧
            (∀ i ≤ n, π i ∉ F ∧ Near ρ u (π i)) ∧
            n + 1 ≤ (2 * ρ + 1) ^ d ∧
            (∀ i ≤ n, ∀ j ≤ n, π i = π j → i = j) := by
  obtain ⟨ρ, hρ, hclose⟩ := close_free_paths hd A hsymm hgen
  refine ⟨ρ, hρ, ?_⟩
  intro F x R hblocked u v hu hv huv hcontains
  exact joined_cube_bound A (fun w => w ∉ F) ρ u v
    (hclose F x R hblocked u v hu hv huv hcontains)

/-- A path with an upper bound on its number of steps. -/
private def BoundedJoined
    (A : Finset (Fin d → ℤ)) (Q : (Fin d → ℤ) → Prop)
    (L : ℕ) (u v : Fin d → ℤ) : Prop :=
  ∃ (n : ℕ) (π : ℕ → Fin d → ℤ),
    n ≤ L ∧ π 0 = u ∧ π n = v ∧
    (∀ i < n, π (i + 1) - π i ∈ A) ∧
    ∀ i ≤ n, Q (π i)

private lemma boundedJoined_trans
    {A : Finset (Fin d → ℤ)} {Q : (Fin d → ℤ) → Prop}
    {L₁ L₂ : ℕ} {u v w : Fin d → ℤ}
    (h₁ : BoundedJoined A Q L₁ u v)
    (h₂ : BoundedJoined A Q L₂ v w) :
    BoundedJoined A Q (L₁ + L₂) u w := by
  obtain ⟨n₁, π₁, hn₁, h₁0, h₁n, h₁step, h₁Q⟩ := h₁
  obtain ⟨n₂, π₂, hn₂, h₂0, h₂n, h₂step, h₂Q⟩ := h₂
  let σ : ℕ → Fin d → ℤ := fun i =>
    if i ≤ n₁ then π₁ i else π₂ (i - n₁)
  refine ⟨n₁ + n₂, σ, Nat.add_le_add hn₁ hn₂, ?_, ?_, ?_, ?_⟩
  · dsimp only [σ]
    rw [if_pos (Nat.zero_le n₁)]
    exact h₁0
  · dsimp only [σ]
    split_ifs with hle
    · have hz : n₂ = 0 := by omega
      have he : n₁ + n₂ = n₁ := by omega
      rw [he]
      exact h₁n.trans (h₂0.symm.trans (by simpa only [hz] using h₂n))
    · have he : n₁ + n₂ - n₁ = n₂ := by omega
      rw [he]
      exact h₂n
  · intro i hi
    dsimp only [σ]
    by_cases hleft : i + 1 ≤ n₁
    · rw [if_pos hleft, if_pos (by omega : i ≤ n₁)]
      exact h₁step i (by omega)
    · by_cases hle : i ≤ n₁
      · have he : i = n₁ := by omega
        rw [if_neg hleft, if_pos hle]
        have he' : i + 1 - n₁ = 1 := by omega
        rw [he', he, h₁n, ← h₂0]
        exact h₂step 0 (by omega)
      · rw [if_neg hleft, if_neg hle]
        have he : i + 1 - n₁ = (i - n₁) + 1 := by omega
        rw [he]
        exact h₂step (i - n₁) (by omega)
  · intro i hi
    dsimp only [σ]
    split_ifs with hle
    · exact h₁Q i hle
    · exact h₂Q (i - n₁) (by omega)

/-- Loop erasure preserves an existing length bound. -/
private lemma boundedJoined_simple
    {A : Finset (Fin d → ℤ)} {Q : (Fin d → ℤ) → Prop}
    {L : ℕ} {u v : Fin d → ℤ} (h : BoundedJoined A Q L u v) :
    ∃ (n : ℕ) (π : ℕ → Fin d → ℤ),
      n ≤ L ∧ π 0 = u ∧ π n = v ∧
      (∀ i < n, π (i + 1) - π i ∈ A) ∧
      (∀ i ≤ n, Q (π i)) ∧
      (∀ i ≤ n, ∀ j ≤ n, π i = π j → i = j) := by
  obtain ⟨n, π, hnL, h0, hn, hstep, hQ⟩ := h
  let S := (Finset.range (n + 1)).image π
  have hjoin : Joined A (fun w => Q w ∧ w ∈ S) u v := by
    refine ⟨n, π, h0, hn, hstep, ?_⟩
    intro i hi
    exact ⟨hQ i hi,
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩
  obtain ⟨k, σ, hσ0, hσk, hσstep, hσQ, hinj⟩ :=
    joined_simple A (fun w => Q w ∧ w ∈ S) u v hjoin
  have hcard : ((Finset.range (k + 1)).image σ).card = k + 1 := by
    rw [Finset.card_image_iff.mpr ?_, Finset.card_range]
    intro i hi j hj heq
    exact hinj i (by have := Finset.mem_range.mp hi; omega)
      j (by have := Finset.mem_range.mp hj; omega) heq
  have hsub : (Finset.range (k + 1)).image σ ⊆ S := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact (hσQ i (by have := Finset.mem_range.mp hi; omega)).2
  have hle : k + 1 ≤ n + 1 := by
    calc
      k + 1 = ((Finset.range (k + 1)).image σ).card := hcard.symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
      _ = n + 1 := Finset.card_range _
  exact ⟨k, σ, by omega, hσ0, hσk, hσstep,
    (fun i hi => (hσQ i hi).1), hinj⟩

/-- Move every coordinate toward its target, stopping a coordinate when it arrives. -/
private def toward (u v : Fin d → ℤ) (t : ℕ) : Fin d → ℤ :=
  fun j => if u j ≤ v j then min (u j + (t : ℤ)) (v j)
    else max (u j - (t : ℤ)) (v j)

private lemma toward_near {u v : Fin d → ℤ} {t b : ℕ} (ht : t ≤ b) :
    Near b u (toward u v t) := by
  intro j
  have ht' : (t : ℤ) ≤ (b : ℤ) := by exact_mod_cast ht
  simp only [toward, min_def, max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> omega

private lemma toward_mem_cube {x u v : Fin d → ℤ} {m : ℕ}
    (hu : Near m x u) (hv : Near m x v) (t : ℕ) :
    toward u v t ∈ cube x m := by
  apply (mem_cube_iff x _ m).2
  intro j
  have huj := abs_le.mp (hu j)
  have hvj := abs_le.mp (hv j)
  simp only [toward, min_def, max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> omega

private lemma toward_near_pred {u v : Fin d → ℤ} {D t : ℕ}
    (hD : 0 < D) (huv : Near D u v) (ht : 0 < t) :
    Near (D - 1) (toward u v t) v := by
  intro j
  have hj := abs_le.mp (huv j)
  have hD' : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
  have ht' : (1 : ℤ) ≤ (t : ℤ) := by omega
  simp only [toward, min_def, max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> omega

private lemma toward_inj_of_far
    {u v : Fin d → ℤ} {b : ℕ} {j : Fin d}
    (hfar : (b : ℤ) < |v j - u j|)
    {s t : ℕ} (hs : s ≤ b) (ht : t ≤ b)
    (heq : toward u v s = toward u v t) :
    s = t := by
  have hs' : (s : ℤ) ≤ (b : ℤ) := by exact_mod_cast hs
  have ht' : (t : ℤ) ≤ (b : ℤ) := by exact_mod_cast ht
  have hval := congrFun heq j
  dsimp only [toward] at hval
  by_cases huv : u j ≤ v j
  · rw [abs_of_nonneg (by omega : 0 ≤ v j - u j)] at hfar
    have hfs : u j + (s : ℤ) ≤ v j := by omega
    have hft : u j + (t : ℤ) ≤ v j := by omega
    simp only [if_pos huv, min_eq_left hfs, min_eq_left hft] at hval
    omega
  · rw [abs_of_nonpos (by omega : v j - u j ≤ 0)] at hfar
    have hfs : v j ≤ u j - (s : ℤ) := by omega
    have hft : v j ≤ u j - (t : ℤ) := by omega
    simp only [if_neg huv, max_eq_left hfs, max_eq_left hft] at hval
    omega

/-- Fewer than `b` blocked sites cannot contain `b` distinct candidates. -/
private lemma free_injective_candidate
    (F : Set (Fin d → ℤ)) (S : Finset (Fin d → ℤ)) (b : ℕ)
    (f : ℕ → Fin d → ℤ)
    (hblocked : (S.filter fun w => w ∈ F).card < b)
    (hS : ∀ i < b, f i ∈ S)
    (hinj : ∀ i < b, ∀ j < b, f i = f j → i = j) :
    ∃ i, i < b ∧ f i ∉ F := by
  classical
  by_contra h
  have hF : ∀ i < b, f i ∈ F := by
    intro i hi
    by_contra hfree
    exact h ⟨i, hi, hfree⟩
  have hsub : (Finset.range b).image f ⊆ S.filter fun w => w ∈ F := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr
      ⟨hS i (Finset.mem_range.mp hi), hF i (Finset.mem_range.mp hi)⟩
  have hcard : ((Finset.range b).image f).card = b := by
    rw [Finset.card_image_iff.mpr ?_, Finset.card_range]
    intro i hi j hj heq
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  omega

/-- Induct on a sup-distance bound, jumping to a free point among the first `2 d` points. -/
private theorem bounded_free_chain
    (A : Finset (Fin d → ℤ)) (Q : (Fin d → ℤ) → Prop)
    (F : Set (Fin d → ℤ)) (x : Fin d → ℤ) (m N : ℕ)
    (hblocked : ((cube x m).filter fun w => w ∈ F).card < 2 * d)
    (hclose : ∀ u v, u ∉ F → v ∉ F → Near m x u → Near m x v →
      Near (2 * d + 2) u v → BoundedJoined A Q N u v) :
    ∀ D : ℕ, ∀ u v, u ∉ F → v ∉ F → Near m x u → Near m x v →
      Near D u v → BoundedJoined A Q ((D + 1) * N) u v := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
      intro u v hu hv hxu hxv huv
      by_cases hnear : Near (2 * d + 2) u v
      · obtain ⟨n, π, hn, h0, hlast, hstep, hQ⟩ :=
          hclose u v hu hv hxu hxv hnear
        have hN : N ≤ (D + 1) * N := by
          simpa only [Nat.one_mul] using
            Nat.mul_le_mul_right N (show 1 ≤ D + 1 by omega)
        exact ⟨n, π, hn.trans hN, h0, hlast, hstep, hQ⟩
      · have hfar : ∃ j, ((2 * d + 2 : ℕ) : ℤ) < |v j - u j| := by
          simpa only [Near, not_forall, not_le] using hnear
        obtain ⟨j, hj⟩ := hfar
        have hD : 0 < D := by
          have hDj := huv j
          omega
        obtain ⟨i, hi, hfree⟩ :=
          free_injective_candidate F (cube x m) (2 * d)
            (fun i => toward u v (i + 1)) hblocked
            (fun i _ => toward_mem_cube hxu hxv (i + 1))
            (by
              intro i hi k hk heq
              have he : i + 1 = k + 1 :=
                toward_inj_of_far
                  (show ((2 * d : ℕ) : ℤ) < |v j - u j| by omega)
                  (by omega) (by omega) heq
              omega)
        have hwmem := toward_mem_cube hxu hxv (i + 1)
        have hwnear : Near m x (toward u v (i + 1)) :=
          (mem_cube_iff x _ m).1 hwmem
        have hfirst : BoundedJoined A Q N u (toward u v (i + 1)) :=
          hclose u _ hu hfree hxu hwnear (toward_near (by omega))
        have htail : BoundedJoined A Q (((D - 1) + 1) * N)
            (toward u v (i + 1)) v :=
          ih (D - 1) (by omega) _ v hfree hv hwnear hxv
            (toward_near_pred hD huv (by omega))
        have hsum : N + ((D - 1) + 1) * N = (D + 1) * N := by
          have he : (D - 1) + 1 = D := by omega
          rw [he]
          ring
        simpa only [hsum] using boundedJoined_trans hfirst htail

/-- A free site distinct from `u` can be found on a short coordinate ray. -/
private theorem nearby_free_site
    (hd : 2 ≤ d) (F : Set (Fin d → ℤ)) (x : Fin d → ℤ) (m R : ℕ)
    (hR : m + (2 * d + 2) ≤ R)
    (hblocked : ((cube x R).filter fun w => w ∈ F).card < 2 * d)
    {u : Fin d → ℤ} (hu : Near m x u) :
    ∃ v, v ∉ F ∧ u ≠ v ∧ Near (2 * d + 2) u v := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let f : ℕ → Fin d → ℤ := fun i j =>
    if j = j₀ then u j₀ + (i : ℤ) + 1 else u j
  have hfnear : ∀ i < 2 * d, Near (2 * d + 2) u (f i) := by
    intro i hi j
    by_cases hj : j = j₀
    · subst j
      simp only [f, if_pos rfl]
      apply abs_le.mpr
      constructor <;> omega
    · simp only [f, if_neg hj, sub_self, abs_zero]
      positivity
  obtain ⟨i, hi, hfree⟩ :=
    free_injective_candidate F (cube x R) (2 * d) f hblocked
      (fun i hi => cube_contains_near hu hR _ (hfnear i hi))
      (by
        intro i hi k hk heq
        have hval := congrFun heq j₀
        simp only [f, if_pos rfl] at hval
        omega)
  refine ⟨f i, hfree, ?_, hfnear i hi⟩
  intro heq
  have hval := congrFun heq j₀
  simp only [f, if_pos rfl] at hval
  omega

/-- The first edge of a nonconstant simple path gives a two-edge return excursion. -/
private theorem two_step_excursion
    {A : Finset (Fin d → ℤ)} {Q : (Fin d → ℤ) → Prop}
    {L : ℕ} {u v : Fin d → ℤ}
    (hsymm : ∀ a ∈ A, -a ∈ A) (hne : u ≠ v)
    (h : BoundedJoined A Q L u v) :
    ∃ π : ℕ → Fin d → ℤ,
      π 0 = u ∧ π 2 = u ∧
      (∀ i ≤ 2, Q (π i)) ∧
      (∀ i < 2, π (i + 1) - π i ∈ A) ∧
      (∀ i < 2, ∀ j < 2, π i = π j → i = j) := by
  obtain ⟨n, π, hnL, h0, hn, hstep, hQ, hinj⟩ := boundedJoined_simple h
  have hnpos : 0 < n := by
    by_contra hbad
    have hz : n = 0 := by omega
    exact hne (h0.symm.trans (by simpa only [hz] using hn))
  have hQu : Q u := by
    simpa only [h0] using hQ 0 (by omega)
  have hQ1 : Q (π 1) := hQ 1 (by omega)
  have hdiff : π 1 ≠ u := by
    intro heq
    have h01 : π 0 = π 1 := h0.trans heq.symm
    have he := hinj 0 (by omega) 1 (by omega) h01
    omega
  have ha : π 1 - u ∈ A := by
    simpa only [h0] using hstep 0 (by omega)
  have hback : u - π 1 ∈ A := by
    simpa only [neg_sub] using hsymm _ ha
  let σ : ℕ → Fin d → ℤ := fun i => if i = 1 then π 1 else u
  refine ⟨σ, by simp [σ], by simp [σ], ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [σ]
    split_ifs
    · exact hQ1
    · exact hQu
  · intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simpa [σ] using ha
    · simpa [σ] using hback
  · intro i hi j hj heq
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · have he : u = π 1 := by simpa [σ] using heq
      exact False.elim (hdiff he.symm)
    · have he : π 1 = u := by simpa [σ] using heq
      exact False.elim (hdiff he)
    · rfl

/--
The remaining geometric input.

Only starting sites must be distinct. Thus, when `u = v`, a two-edge excursion is allowed;
the positive length lets the two endpoint slots be chosen independently.
-/
private theorem controlled_free_paths
    (hd : 2 ≤ d) (A : Finset (Fin d → ℤ)) (hsymm : ∀ v ∈ A, -v ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (F : Set (Fin d → ℤ)) (x : Fin d → ℤ) (m : ℕ),
        ((cube x (m + K)).filter fun w => w ∈ F).card < 2 * d →
        ∀ (u v : Fin d → ℤ), u ∉ F → v ∉ F → Near m x u → Near m x v →
          ∃ (n : ℕ) (π : ℕ → Fin d → ℤ),
            0 < n ∧ n ≤ K * (m + 1) ∧ π 0 = u ∧ π n = v ∧
            (∀ i ≤ n, π i ∉ F) ∧
            (∀ i < n, π i ∈ cube x (m + K)) ∧
            (∀ i < n, π (i + 1) - π i ∈ A) ∧
            (∀ i < n, ∀ j < n, π i = π j → i = j) := by
  obtain ⟨ρ, hρ, hclose⟩ := bounded_close_free_paths hd A hsymm hgen
  let N : ℕ := (2 * ρ + 1) ^ d
  let K : ℕ := ρ + 2 * N + 2 * d + 4
  have hρK : ρ ≤ K := by dsimp only [K]; omega
  have hbK : 2 * d + 2 ≤ K := by dsimp only [K]; omega
  have h2K : 2 ≤ K := by dsimp only [K]; omega
  have hNK : 2 * N ≤ K := by dsimp only [K]; omega
  refine ⟨K, by omega, ?_⟩
  intro F x m hblocked u v hu hv hxu hxv
  let Q : (Fin d → ℤ) → Prop := fun w => w ∉ F ∧ w ∈ cube x (m + K)
  have hlocal : ∀ a b, a ∉ F → b ∉ F → Near m x a →
      Near (2 * d + 2) a b → BoundedJoined A Q N a b := by
    intro a b ha hb hxa hab
    obtain ⟨n, π, h0, hn, hstep, hQ, hbound, hinj⟩ :=
      hclose F x (m + K) hblocked a b ha hb hab
        (cube_contains_near hxa (by omega))
    refine ⟨n, π, ?_, h0, hn, hstep, ?_⟩
    · dsimp only [N]
      omega
    · intro i hi
      exact ⟨(hQ i hi).1,
        cube_contains_near hxa (by omega) _ (hQ i hi).2⟩
  by_cases huv : u = v
  · obtain ⟨w, hw, huw, huwNear⟩ :=
      nearby_free_site hd F x m (m + K) (by omega) hblocked hxu
    obtain ⟨π, h0, h2, hQ, hstep, hinj⟩ :=
      two_step_excursion hsymm huw (hlocal u w hu hw hxu huwNear)
    refine ⟨2, π, by decide, ?_, h0, h2.trans huv, ?_, ?_, hstep, hinj⟩
    · exact h2K.trans (by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left K (show 1 ≤ m + 1 by omega))
    · intro i hi
      exact (hQ i hi).1
    · intro i hi
      exact (hQ i (by omega)).2
  · have hsmall : ((cube x m).filter fun w => w ∈ F).card < 2 * d := by
      apply lt_of_le_of_lt (Finset.card_le_card ?_) hblocked
      intro w hw
      obtain ⟨hwcube, hwF⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr
        ⟨cube_mono (by omega : m ≤ m + K) hwcube, hwF⟩
    have hdist : Near (2 * m) u v := by
      intro j
      have huj := abs_le.mp (hxu j)
      have hvj := abs_le.mp (hxv j)
      apply abs_le.mpr
      constructor <;> omega
    have hpath : BoundedJoined A Q ((2 * m + 1) * N) u v :=
      bounded_free_chain A Q F x m N hsmall
        (fun a b ha hb hxa _ hab => hlocal a b ha hb hxa hab)
        (2 * m) u v hu hv hxu hxv hdist
    obtain ⟨n, π, hnL, h0, hn, hstep, hQ, hinj⟩ :=
      boundedJoined_simple hpath
    have hnpos : 0 < n := by
      by_contra hbad
      have hz : n = 0 := by omega
      exact huv (h0.symm.trans (by simpa only [hz] using hn))
    have hlen : (2 * m + 1) * N ≤ K * (m + 1) := by
      calc
        (2 * m + 1) * N ≤ (2 * m + 2) * N :=
          Nat.mul_le_mul_right N (by omega)
        _ = (2 * N) * (m + 1) := by ring
        _ ≤ K * (m + 1) := Nat.mul_le_mul_right (m + 1) hNK
    refine ⟨n, π, hnpos, hnL.trans hlen, h0, hn, ?_, ?_, hstep, ?_⟩
    · intro i hi
      exact (hQ i hi).1
    · intro i hi
      exact (hQ i (Nat.le_of_lt hi)).2
    · intro i hi j hj heq
      exact hinj i (Nat.le_of_lt hi) j (Nat.le_of_lt hj) heq

/-- **Local Poincaré inequality** with a constant that does not depend on the free slots. -/
theorem local_poincare (hd : 2 ≤ d) (A : Finset (Fin d → ℤ)) (hsymm : ∀ v ∈ A, -v ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) (B : Type) [Fintype B] [Nonempty B] :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (H : Set ((Fin d → ℤ) × B)) (x : Fin d → ℤ) (m : ℕ),
      ((cube x (m + K)).filter fun w => ∀ c, (w, c) ∉ H).card < 2 * d →
      ∀ (Y : (Fin d → ℤ) × B → ℝ) (s t : (Fin d → ℤ) × B), s ∈ H → t ∈ H → Near m x s.1 →
        Near m x t.1 → (Y s - Y t) ^ 2 ≤ K * (m + 1) * cubeEnergy A H Y x (m + K) := by
  classical
  obtain ⟨K, hK, hpaths⟩ := controlled_free_paths hd A hsymm hgen
  refine ⟨K, hK, ?_⟩
  intro H x m hblocked Y s t hs ht hsNear htNear
  let F : Set (Fin d → ℤ) := {w | ∀ c : B, (w, c) ∉ H}
  have hsF : s.1 ∉ F := by
    change ¬ (∀ c : B, (s.1, c) ∉ H)
    intro h
    exact h s.2 hs
  have htF : t.1 ∉ F := by
    change ¬ (∀ c : B, (t.1, c) ∉ H)
    intro h
    exact h t.2 ht
  have hblocked' :
      ((cube x (m + K)).filter fun w => w ∈ F).card < 2 * d := hblocked
  obtain ⟨n, π, hn, hnK, hπ0, hπn, hfree, hcube, hstep, hinj⟩ :=
    hpaths F x m
      (by
        convert hblocked' using 1 <;> congr 1 <;>
          ext w <;> simp only [Finset.mem_filter])
      s.1 t.1 hsF htF hsNear htNear

  let c : (Fin d → ℤ) → B := fun w =>
    if h : ∃ b : B, (w, b) ∈ H then Classical.choose h
    else Classical.choice (inferInstance : Nonempty B)
  have hc (w : Fin d → ℤ) (hw : w ∉ F) : (w, c w) ∈ H := by
    have hex : ∃ b : B, (w, b) ∈ H := by
      by_contra h
      apply hw
      change ∀ b : B, (w, b) ∉ H
      intro b hb
      exact h ⟨b, hb⟩
    simp only [c, dif_pos hex]
    exact Classical.choose_spec hex

  let σ : ℕ → (Fin d → ℤ) × B := fun i =>
    (π i, if i = 0 then s.2 else if i = n then t.2 else c (π i))
  have hσ0 : σ 0 = s := by
    simp [σ, hπ0]
  have hσn : σ n = t := by
    simp [σ, ne_of_gt hn, hπn]
  have hσH : ∀ i ≤ n, σ i ∈ H := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      simpa only [hσ0] using hs
    · by_cases hin : i = n
      · subst i
        simpa only [hσn] using ht
      · simpa only [σ, if_neg hi0, if_neg hin] using hc (π i) (hfree i hi)

  have hsum :
      (∑ i ∈ Finset.range n, (Y (σ (i + 1)) - Y (σ i)) ^ 2) ≤
        cubeEnergy A H Y x (m + K) :=
    path_energy_le A H Y x (m + K) n σ
      (fun i hi =>
        ⟨hσH i (Nat.le_of_lt hi), hσH (i + 1) (Nat.succ_le_of_lt hi)⟩)
      hcube hstep hinj
  have htel := path_sq_le (fun i => Y (σ i)) n
  rw [hσ0, hσn] at htel
  have hlen : (n : ℝ) ≤ (K : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast hnK
  calc
    (Y s - Y t) ^ 2 ≤
        (n : ℝ) * ∑ i ∈ Finset.range n, (Y (σ (i + 1)) - Y (σ i)) ^ 2 :=
      htel
    _ ≤ (n : ℝ) * cubeEnergy A H Y x (m + K) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
    _ ≤ K * (m + 1) * cubeEnergy A H Y x (m + K) :=
      mul_le_mul_of_nonneg_right hlen (cubeEnergy_nonneg A H Y x (m + K))

end HeisenbergDyson.Paths
