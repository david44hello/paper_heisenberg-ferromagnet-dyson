-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.MeshPins
public import HeisenbergDyson.Calm
public import HeisenbergDyson.LoneStep
public import HeisenbergDyson.EarlyDecay
public import HeisenbergDyson.GoodUnion

@[expose] public section

/-!
# Good pictures

A picture is good if every block of the period, and the first block of the next one, has a good window
and enough good rounds, in both directions of time. All but a small part of the pictures are good,
uniformly in the volume, in the additional pins and in the mesh.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet OAI.Heisenberg OAI.Heisenberg.SpatialFrame

namespace HeisenbergDyson

/-- The numbers that belong to one good picture. `A` bounds the moves in a block, `cR * A` is the
radius of the windows, `S` that of the region. -/
structure Sizes where
  A : ℕ
  M : ℕ
  R₁ : ℝ
  D₀ : ℝ
  S : ℝ
  S' : ℝ

variable {d : ℕ}

/-- The numbers for the block length `T` and the radius `S`. -/
def sizes (C : FiniteRangeCoupling d) (cA cR : ℕ) (T S : ℝ) : Sizes where
  A := cA * ⌈T⌉₊
  M := (4 * d + 12) * (cA * ⌈T⌉₊)
  R₁ := cR * (cA * ⌈T⌉₊ : ℕ)
  D₀ := T ^ (3 / 4 : ℝ)
  S := S
  S' := S + C.range * ((4 * d + 12) * (cA * ⌈T⌉₊) : ℕ)

/-- **A good direction.** The picture `E` runs through the layers `(a, b, w)`; the first `m + 1` blocks
of `n` rounds are good around `x₀`. -/
def GoodRuns (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
    (δ KC : ℝ) (Q n m : ℕ) (z : Sizes) : Prop :=
  ∃ G : ℕ → Finset ℕ, GoodRun E st x₀ a b w δ C.range Q n 0 (m + 1) z.A z.M z.S z.S' z.R₁ z.R₁ z.D₀
    KC (n / 2) G

/-- **A good picture**: both directions are good. -/
def GoodPicture (C : FiniteRangeCoupling d) {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}
    (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
    (δ KC : ℝ) (Q n m : ℕ) (z : Sizes) : Prop :=
  GoodRuns C E x₀ a b w δ KC Q n m z ∧
    GoodRuns C (E.rev (2 * (m * n) * Q)) x₀ (fun i => a (Q - 1 - i)) (fun i => b (Q - 1 - i))
      (fun i => w (Q - 1 - i)) δ KC Q n m z

variable {k : ℕ}

/-- The coupling has a bond, so its range is positive. -/
private lemma one_le_range (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C) :
    1 ≤ C.range := by
  obtain ⟨⟨γ, w⟩, -⟩ := ch.bijective.2 0
  have h1 := ch.step γ w 0
  set v := ch.chart γ (w + Pi.single 0 1) - ch.chart γ w with hv
  have h2 : v ≠ 0 := by
    intro h3
    rw [h3, C.hJ_support, C.hJ_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h2
  have h3 : (v j).natAbs ≤ Finset.univ.sup fun j => (v j).natAbs :=
    Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ j)
  have h4 : (Finset.univ.sup fun j => (v j).natAbs) ≤ C.range :=
    Finset.le_sup (f := fun v : Fin (k + 1) → ℤ => Finset.univ.sup fun j => (v j).natAbs) h1
  have h5 : 0 < (v j).natAbs := Int.natAbs_pos.mpr hj
  omega

/-- The relations between the lengths. -/
private lemma sizes_fit {ρ e A cR : ℕ} (hA : 1 ≤ A) (hρ : 1 ≤ ρ) (h : ρ * (4 * e + 24) ≤ cR) :
    ρ * (2 * A + 1) ≤ cR * A ∧ 1 ≤ cR * A ∧ ρ * ((4 * e + 12) * A + 2 * A + 3) ≤ cR * A ∧
      A + 1 ≤ (4 * e + 12) * A := by
  have h1 : ρ * (4 * e + 24) * A ≤ cR * A := Nat.mul_le_mul_right _ h
  have h2 : (4 * e + 12) * A + 2 * A + 3 ≤ (4 * e + 24) * A := by nlinarith
  have h3 : ρ * ((4 * e + 12) * A + 2 * A + 3) ≤ ρ * (4 * e + 24) * A := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h2
  have h4 : 2 * A + 1 ≤ (4 * e + 24) * A := by nlinarith
  have h5 : ρ * (2 * A + 1) ≤ ρ * (4 * e + 24) * A := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h4
  refine ⟨h5.trans h1, ?_, h3.trans h1, by nlinarith⟩
  exact le_trans (by nlinarith) (h5.trans h1)

/-- **The probability of a picture that is not good**, for given sizes: the pictures that are not
typical, and the blocks with too few good rounds. -/
private theorem pr_not_good (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C) {B : Type}
    [Fintype B] {m₀ : ℕ} {Λ D : Finset (Fin (k + 1) → ℤ)} (P : Pattern C B Λ m₀) {n m : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ ≤ 2) (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ))
    (x₀ : Fin (k + 1) → ℤ) (z : Sizes) {A₀ r₂ M₀ : ℕ} {KC p ec el irr : ℝ}
    {x : Fin ch.cosets → Fin (k + 1) → ℤ} (hn : 4 ≤ n) (hm : 2 ≤ m) (hp : 0 ≤ p) (hel : 0 ≤ el)
    (hirr0 : 0 ≤ irr) (hA : 2 * A₀ ≤ z.A) (hR : (C.range : ℝ) * (2 * z.A + 1) ≤ z.R₁)
    (hR1 : 1 ≤ z.R₁) (hS : z.R₁ ≤ z.S) (hI : ∀ v, ‖v - x₀‖ ≤ 2 * z.S → v ∈ D)
    (hM : (C.range : ℝ) * (z.M + 2 * z.A + 3) ≤ z.R₁) (hAM : z.A + 1 ≤ z.M)
    (hact : (A₀ : ℝ) + δ * (Fintype.card B : ℝ) ^ 2 * (n + A₀) + m₀ ≤ z.A)
    (hpin : ∀ (l : ℕ) (J : Finset (Slots (B := B) Λ)), J.card ≤ 2 * (k + 1) →
      pr (P.prob (m * n) δ D i F) (fun base => ∀ j ∈ J,
        j ∉ (P.env (m * n) δ hδ D i F base).H l) ≤ p ^ J.card)
    (hirr : ∀ l : ℕ, pr (P.prob (m * n) δ D i F) (fun base =>
      ¬ Range.RegularSlice ch Λ ((P.env (m * n) δ hδ D i F base).H l) x r₂ M₀) ≤ irr)
    (hcalm : ∀ j : ℕ, pr (P.prob (m * n) δ D i F) (fun base => ∃ α, (∃ q ≤ 2 * n * P.Q,
      ‖st ((P.env (m * n) δ hδ D i F base).pos (j * n * P.Q) q α) - x₀‖ ≤ 3 * z.S) ∧
        A₀ < (P.env (m * n) δ hδ D i F base).moves (j * n * P.Q) (2 * n * P.Q) α) ≤ ec)
    (hlone : ∀ (j : ℕ) (α : Slots (B := B) Λ), ‖st α - x₀‖ ≤ 2 * z.S →
      pr (P.prob (m * n) δ D i F) (fun base =>
        α ∉ (P.env (m * n) δ hδ D i F base).H (j * n * P.Q) ∧
        (∀ q < n * P.Q, (P.env (m * n) δ hδ D i F base).Touch (j * n * P.Q) q α →
          (P.env (m * n) δ hδ D i F base).Mixed (j * n * P.Q + q)) ∧
        z.D₀ < ‖st ((P.env (m * n) δ hδ D i F base).pos (j * n * P.Q) (n * P.Q) α) - st α‖) ≤ el)
    (hgood : ∀ base r, (P.env (m * n) δ hδ D i F base).Quiet P.a P.b P.w P.Q δ (r * P.Q) →
      Range.RegularSlice ch Λ ((P.env (m * n) δ hδ D i F base).H (r * P.Q)) x r₂ M₀ →
        GoodRound (P.env (m * n) δ hδ D i F base) st x₀ P.a P.b P.w δ z.S' KC P.Q r) :
    pr (P.prob (m * n) δ D i F) (fun base =>
      ¬ GoodPicture C (P.env (m * n) δ hδ D i F base) x₀ P.a P.b P.w δ KC P.Q n m z) ≤
        (((2 * m : ℕ) : ℝ) + 1) * ((3 * z.S) ^ (k + 1) * (((3 * z.R₁) ^ (k + 1) * Fintype.card B) ^
          (2 * (k + 1)) * p ^ (2 * (k + 1))) + ec +
            (3 * (2 * z.S)) ^ (k + 1) * Fintype.card B * el) +
          ((2 * m : ℕ) : ℝ) * (4 * (δ * P.Q + irr)) := by
  have hRn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have hnR : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have hW := P.prob_nonneg hδ D i F (R := m * n)
  have hκ : 0 ≤ δ * (Fintype.card B : ℝ) ^ 2 := mul_nonneg hδ.1 (sq_nonneg _)
  have hF := fun base => P.env_follows hδ D i F base hRn ((2 * m + 1) * n)
  have hE := fun base => (hF base).tame P.round (P.env_listed hδ D i F base) hδ.1
  have htyp := pr_not_typical (L := 2 * m) (A := z.A) (D₀ := z.D₀) hW
    (P.env (m * n) δ hδ D i F) x₀ hp hel (hR1.trans hS) hR1 hpin hcalm hlone
    fun base j hj α hα => by
      refine (activity_le P hκ (hF base) (hE base) ?_ hnR α ((Env.moves_mono _ _ ?_ α).trans hα)).trans
        hact
      · have h1 : (j + 1) * n ≤ (2 * m + 1) * n := Nat.mul_le_mul_right _ (by omega)
        linarith
      · nlinarith
  have hrounds : ∀ j ∈ Finset.range (2 * m), pr (P.prob (m * n) δ D i F) (fun base =>
      ¬ (n / 2 : ℝ) ≤ ((Finset.Ico (j * n) ((j + 1) * n)).filter (GoodRound
        (P.env (m * n) δ hδ D i F base) st x₀ P.a P.b P.w δ z.S' KC P.Q)).card) ≤
          4 * (δ * P.Q + irr) := by
    intro j _
    refine pr_few_good hW hn hnR (fun base => GoodRound (P.env (m * n) δ hδ D i F base) st x₀ P.a
      P.b P.w δ z.S' KC P.Q) (add_nonneg (mul_nonneg hδ.1 (Nat.cast_nonneg _)) hirr0)
      (s := m * n - 1) fun r hr => ?_
    refine (pr_mono hW fun base h => ?_).trans ((pr_or hW _ _).trans
      (add_le_add (pr_not_quiet P hδ D i F hRn hr) (hirr (r * P.Q))))
    by_contra h1
    rw [not_or, not_not, not_not] at h1
    exact h (hgood base r h1.1 h1.2)
  have hex := pr_exists hW _ _ hrounds
  rw [Finset.card_range] at hex
  refine (pr_mono hW fun base h => ?_).trans ((pr_or hW _ _).trans (add_le_add htyp hex))
  by_contra h1
  rw [not_or, not_not] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 : ∀ j < 2 * m, (n / 2 : ℝ) ≤ ((Finset.Ico (j * n) ((j + 1) * n)).filter (GoodRound
      (P.env (m * n) δ hδ D i F base) st x₀ P.a P.b P.w δ z.S' KC P.Q)).card := by
    intro j hj
    by_contra h5
    exact h3 ⟨j, Finset.mem_range.mpr hj, h5⟩
  have hI' : ∀ y : Slots (B := B) Λ, ‖st y - x₀‖ ≤ 2 * z.S →
      y ∈ (P.env (m * n) δ hδ D i F base).I := fun y hy => hI _ hy
  exact h ⟨⟨_, h2.run (hE base) hA hR hS hI' hM hAM hm h4⟩,
    ⟨_, h2.run_rev (hE base) hA hR hS hI' hM hAM hm h4⟩⟩

/-! ### The sizes for a large inverse temperature -/

/-- A bound for an event, however the event is decided. -/
private lemma pr_le_of {Ω : Type} [Fintype Ω] {W : Ω → ℝ} {A : Ω → Prop} {b : ℝ}
    {inst : ∀ ω, Decidable (A ω)} (h : ∑ ω, W ω * @ite ℝ (A ω) (inst ω) 1 0 ≤ b) : pr W A ≤ b := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
  rw [ind_eq]

/-- The rate of one round tends to zero with the mesh. -/
private lemma rate_small (c w T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, c * (w * T / n) ≤ ε := by
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (w * T)).const_mul c
  rw [mul_zero] at h1
  exact h1.eventually_le_const hε

/-- The large deviation of a strand that is alone, in terms of the inverse temperature. -/
private lemma lone_exponent {β T e Kl v : ℝ} (hβ : 0 < β) (hKl : 0 < Kl) (hv : 0 < v)
    (hT0 : 0 < T) (hT : β ^ e ≤ T) :
    1 / (Kl * v) * β ^ (e / 2) ≤ (T ^ (3 / 4 : ℝ)) ^ 2 / (Kl * (v * T)) := by
  have h1 : (T ^ (3 / 4 : ℝ)) ^ 2 = T * T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    nth_rewrite 2 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    norm_num
  have h2 : β ^ (e / 2) ≤ T ^ (1 / 2 : ℝ) := by
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hβ.le e) hT (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← Real.rpow_mul hβ.le, mul_one_div] at h3
  rw [h1, show T * T ^ (1 / 2 : ℝ) / (Kl * (v * T)) = 1 / (Kl * v) * T ^ (1 / 2 : ℝ) by field_simp]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **What a large inverse temperature gives.** The five parts of the first error term, and the
relations between the radii. -/
private lemma large_beta (hk : 2 ≤ k) {c₁ C₂ ℓ G Kc Kl v ρ : ℝ} (hc₁ : 0 ≤ c₁)
    (hℓ : 0 ≤ ℓ) (hG : 0 ≤ G) (hKc : 0 ≤ Kc) (hKl : 0 < Kl) (hv : 0 < v) (r₀ : ℕ) :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β T S Y : ℝ, β₁ ≤ β → β ^ deltaExp (k + 1) ≤ T →
      T ≤ 2 * β ^ deltaExp (k + 1) → β ≤ S → S ≤ β ^ (7 / 4 : ℝ) →
      Y = S ^ (k + 1) * β ^ (1 + (k + 1 : ℝ) / 20 - (k + 1 : ℝ) ^ 2) →
        1 ≤ T ∧ c₁ * β ^ deltaExp (k + 1) ≤ S ∧ T + 2 * ρ ≤ S ∧
        (∀ R₁ : ℝ, 0 ≤ R₁ → R₁ ≤ c₁ * β ^ deltaExp (k + 1) →
          3 * β * ((3 * S) ^ (k + 1) * (((3 * R₁) ^ (k + 1) * ℓ) ^ (2 * (k + 1)) *
            (G * β ^ (-((k + 1 : ℝ) / 2))) ^ (2 * (k + 1)))) ≤ Y / 8) ∧
        (∀ a : ℝ, T ≤ a → 3 * β * (Kc * (3 * S) ^ (k + 1) * Real.exp (-a)) ≤ Y / 8) ∧
        3 * β * ((3 * (2 * S)) ^ (k + 1) * ℓ *
          (Kl * Real.exp (-((T ^ (3 / 4 : ℝ)) ^ 2 / (Kl * (v * T)))))) ≤ Y / 8 ∧
        ∀ s r : ℕ, (s : ℝ) ≤ C₂ * S → S ^ (41 / 40 : ℝ) ≤ r → (r : ℝ) ≤ 2 * S ^ (41 / 40 : ℝ) →
          r₀ ≤ r ∧ 4 * s ≤ r ∧ (s : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ ((k : ℝ) - 1 - 1 / 50) ∧
          8 * β * (G * ((r : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2)) +
            (r : ℝ) ^ (-(4 * (k + 1 : ℝ))))) ≤ Y / 8 + 8 * G * S ^ (1 - 4 * (k + 1 : ℝ)) := by
  have hD : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have hD0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have he : deltaExp (k + 1) = 1 / (100 * ((k : ℝ) + 1)) := by unfold deltaExp; rw [hD]
  have he0 : 0 < deltaExp (k + 1) := by rw [he]; positivity
  have he1 : deltaExp (k + 1) < 1 := by
    rw [he, div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (scale_fits hk C₂ r₀)
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp
    ((crowded_small hD hD0 hc₁ hℓ hG).and
      ((exp_small (d := k + 1) (D := (k : ℝ) + 1) (3 * Kc * 3 ^ (k + 1)) one_pos he0).and
      ((exp_small (d := k + 1) (D := (k : ℝ) + 1) (3 * 6 ^ (k + 1) * ℓ * Kl)
        (show 0 < 1 / (Kl * v) by positivity) (half_pos he0)).and
      ((irregular_small hD hD0 hG).and ((ev_pow c₁ he1).and (ev_pow (2 + 2 * |ρ|) he1))))))
  refine ⟨max (max β₁ S₀) 1, le_max_right _ _, fun β T S Y hβ hT1 hT2 hβS hSβ hY => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_right _ _).trans hβ
  have hβS₀ : S₀ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hβ₁ β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  have hβ0 : 0 < β := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hpow : 1 ≤ β ^ deltaExp (k + 1) := Real.one_le_rpow hβ1 he0.le
  rw [Real.rpow_one] at h5 h6
  rw [← he] at h1
  refine ⟨hpow.trans hT1, h5.trans hβS, ?_, fun R₁ hR hR' => ?_, fun a ha => ?_, ?_, ?_⟩
  · have h7 := le_abs_self ρ
    have h8 := mul_le_mul_of_nonneg_left hpow (abs_nonneg ρ)
    linarith
  · rw [hY]
    exact h1 S R₁ hS0 hR hR'
  · have h7 : Real.exp (-a) ≤ Real.exp (-(1 * β ^ deltaExp (k + 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hY]
    refine le_trans ?_ (h2 S hS0)
    calc _ ≤ 3 * β * (Kc * (3 * S) ^ (k + 1) * Real.exp (-(1 * β ^ deltaExp (k + 1)))) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · have h7 := lone_exponent hβ0 hKl hv (by linarith) hT1
    have h8 := Real.exp_le_exp.mpr (neg_le_neg h7)
    rw [hY]
    refine le_trans ?_ (h3 S hS0)
    calc _ ≤ 3 * β * ((3 * (2 * S)) ^ (k + 1) * ℓ *
          (Kl * Real.exp (-(1 / (Kl * v) * β ^ (deltaExp (k + 1) / 2))))) := by gcongr
      _ = _ := by rw [show 3 * (2 * S) = 6 * S by ring, mul_pow]; ring
  · intro s r hs hr hr'
    obtain ⟨h7, h8, h9⟩ := hS₀ S (hβS₀.trans hβS) s r hs hr
    refine ⟨h7, h8, h9, ?_⟩
    have h10 := h4 S r (hβ1.trans hβS) hSβ (Nat.cast_nonneg _) hr'
    have h11 := irregular_tail hD0 hG (hβ1.trans hβS) hβS hr
    rw [hY]
    linarith

/-- The radius of the charges in the coordinates of a chart. -/
private lemma charge_radius {e c ρ N σ : ℕ} {S : ℝ} (hS : 1 ≤ S) (hN : (N : ℝ) ≤ 2 * S) :
    ((⌈(σ : ℝ) * (1 + (S + ρ * ((e * (c * N) : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ≤
      (σ * (2 + ρ * ((e * c : ℕ) : ℝ) * 2) + 1) * S := by
  have h1 : (0 : ℝ) ≤ (σ : ℝ) * (1 + (S + ρ * ((e * (c * N) : ℕ) : ℝ))) := by positivity
  have h2 := (Nat.ceil_lt_add_one h1).le
  have h3 : (ρ : ℝ) * ((e * (c * N) : ℕ) : ℝ) ≤ ρ * ((e * c : ℕ) : ℝ) * 2 * S := by
    push_cast
    calc (ρ : ℝ) * (e * (c * N)) ≤ ρ * (e * (c * (2 * S))) := by gcongr
      _ = _ := by ring
  have h4 : (σ : ℝ) * (1 + (S + ρ * ((e * (c * N) : ℕ) : ℝ))) ≤
      σ * ((2 + ρ * ((e * c : ℕ) : ℝ) * 2) * S) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith
  linarith

/-- The sum of the parts. -/
private lemma total_le {β δ Q irr X₁ X₂ X₃ Y Z Z' : ℝ} {m : ℕ} (hm : 1 ≤ m) (hmβ : (m : ℝ) ≤ β)
    (h1 : 0 ≤ X₁) (h2 : 0 ≤ X₂) (h3 : 0 ≤ X₃) (hirr : 0 ≤ irr) (hY : 0 ≤ Y)
    (H1 : 3 * β * X₁ ≤ Y / 8) (H2 : 3 * β * X₂ ≤ Y / 8) (H3 : 3 * β * X₃ ≤ Y / 8)
    (H4 : 8 * m * Q * δ ≤ Y / 8) (H5 : 8 * β * irr ≤ Y / 8 + Z) (hZ : Z ≤ Z') :
    (((2 * m : ℕ) : ℝ) + 1) * (X₁ + X₂ + X₃) + ((2 * m : ℕ) : ℝ) * (4 * (δ * Q + irr)) ≤
      Y + Z' := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  have h4 : (2 * (m : ℝ) + 1) * (X₁ + X₂ + X₃) ≤ 3 * β * (X₁ + X₂ + X₃) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : 8 * (m : ℝ) * irr ≤ 8 * β * irr := mul_le_mul_of_nonneg_right (by linarith) hirr
  nlinarith

/-- **The probability of a picture that is not good**, for the sizes `sizes` and one mesh. The bounds
for the moves and for a strand that is alone are taken as `calm` and `lone_step` give them. -/
private theorem pr_not_good_mesh (C : FiniteRangeCoupling (k + 1)) (ch : Range.Charts C) {B : Type}
    [Fintype B] {m₀ : ℕ} {Λ D : Finset (Fin (k + 1) → ℤ)} (P : Pattern C B Λ m₀)
    {n m c' cR r₂ M₀ : ℕ} {δ T S Kc Kl v KC p irr : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (x₀ : Fin (k + 1) → ℤ)
    {x : Fin ch.cosets → Fin (k + 1) → ℤ} (hn : 4 ≤ n) (hm : 2 ≤ m) (hc1 : 1 ≤ c') (hp : 0 ≤ p)
    (hirr0 : 0 ≤ irr) (hcR : C.range * (4 * (k + 1) + 24) ≤ cR) (hrange : 1 ≤ C.range) (hT : 1 ≤ T)
    (hTS : T + 2 * C.range ≤ S) (hRS : (cR : ℝ) * ((2 * c' * ⌈T⌉₊ : ℕ) : ℝ) ≤ S)
    (hball : ∀ u, ‖u - x₀‖ ≤ 3 * S → u ∈ D) (hD : D ⊆ Λ) (hKc : 0 ≤ Kc) (hKl : 0 ≤ Kl)
    (hw : 0 ≤ C.wSite) (hv1 : 1 ≤ v) (hvw : C.wSite ≤ v) (hδn : δ * n = C.wSite * T)
    (hcT : 2 * Kc * C.wSite * T + (Fintype.card B : ℝ) ^ 2 * C.wSite * T + 1 + m₀ ≤
      ((c' * ⌈T⌉₊ : ℕ) : ℝ))
    (L1 : Kc * δ ≤ 1) (L2 : (Fintype.card B : ℝ) ^ 2 * ((c' * ⌈T⌉₊ : ℕ) : ℝ) * δ ≤ 1)
    (L3 : Kl * (v * T) * δ ≤ 1)
    (hcalm : ∀ (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 2) (i : Slots (B := B) Λ)
      (F : Finset (Slots (B := B) Λ)) (r₀ n A : ℕ) (x₀ : Fin (k + 1) → ℤ) (S : ℝ), 0 < R →
        Kc * δ ≤ 1 → n ≤ R → Kc * (δ * n) ≤ A → 1 ≤ S →
        ∑ base, P.prob R δ D i F base *
          (if ∃ α, (∃ j ≤ n * P.Q,
              ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) j α) - x₀‖ ≤ S) ∧
              A < (P.env R δ hδ D i F base).moves (r₀ * P.Q) (n * P.Q) α then (1 : ℝ) else 0) ≤
            Kc * S ^ (k + 1) * Real.exp (-A))
    (hlone : ∀ (T D₀ : ℝ), 1 ≤ T → 1 ≤ D₀ → D₀ ≤ T → ∀ (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 2)
      (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)) (r₀ n : ℕ) (α : Slots (B := B) Λ),
        0 < R → n ≤ R → δ * n ≤ T → Kl * (T * δ) ≤ 1 →
        (∀ v, ‖v - st α‖ ≤ D₀ + 2 * C.range → v ∈ Λ) →
        ∑ base, P.prob R δ D i F base *
          (if α ∉ (P.env R δ hδ D i F base).H (r₀ * P.Q) ∧
              (∀ j < n * P.Q, (P.env R δ hδ D i F base).Touch (r₀ * P.Q) j α →
                (P.env R δ hδ D i F base).Mixed (r₀ * P.Q + j)) ∧
              D₀ < ‖st ((P.env R δ hδ D i F base).pos (r₀ * P.Q) (n * P.Q) α) - st α‖
            then (1 : ℝ) else 0) ≤ Kl * Real.exp (-(D₀ ^ 2 / (Kl * T))))
    (hpin : ∀ (l : ℕ) (J : Finset (Slots (B := B) Λ)), J.card ≤ 2 * (k + 1) →
      pr (P.prob (m * n) δ D i F) (fun base => ∀ j ∈ J,
        j ∉ (P.env (m * n) δ hδ D i F base).H l) ≤ p ^ J.card)
    (hirr : ∀ l : ℕ, pr (P.prob (m * n) δ D i F) (fun base =>
      ¬ Range.RegularSlice ch Λ ((P.env (m * n) δ hδ D i F base).H l) x r₂ M₀) ≤ irr)
    (hgood : ∀ base r, (P.env (m * n) δ hδ D i F base).Quiet P.a P.b P.w P.Q δ (r * P.Q) →
      Range.RegularSlice ch Λ ((P.env (m * n) δ hδ D i F base).H (r * P.Q)) x r₂ M₀ →
        GoodRound (P.env (m * n) δ hδ D i F base) st x₀ P.a P.b P.w δ
          (S + C.range * (((4 * (k + 1) + 12) * (2 * c' * ⌈T⌉₊) : ℕ) : ℝ)) KC P.Q r) :
    pr (P.prob (m * n) δ D i F) (fun base => ¬ GoodPicture C (P.env (m * n) δ hδ D i F base) x₀ P.a
      P.b P.w δ KC P.Q n m (sizes C (2 * c') cR T S)) ≤
        (((2 * m : ℕ) : ℝ) + 1) * ((3 * S) ^ (k + 1) * (((3 * (cR * ((2 * c' * ⌈T⌉₊ : ℕ) : ℝ))) ^
          (k + 1) * Fintype.card B) ^ (2 * (k + 1)) * p ^ (2 * (k + 1))) +
            Kc * (3 * S) ^ (k + 1) * Real.exp (-((c' * ⌈T⌉₊ : ℕ) : ℝ)) +
            (3 * (2 * S)) ^ (k + 1) * Fintype.card B *
              (Kl * Real.exp (-((T ^ (3 / 4 : ℝ)) ^ 2 / (Kl * (v * T)))))) +
          ((2 * m : ℕ) : ℝ) * (4 * (δ * P.Q + irr)) := by
  set N := ⌈T⌉₊ with hN
  have hT0 : 0 < T := by linarith
  have hρ0 : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have hRn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have hnR : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have h2nR : 2 * n ≤ m * n := Nat.mul_le_mul_right _ hm
  have hA1 : 1 ≤ 2 * c' * N := Nat.mul_pos (by omega) (Nat.ceil_pos.mpr hT0)
  obtain ⟨F1, F2, F3, F4⟩ := sizes_fit hA1 hrange hcR
  have hD₀ : 1 ≤ T ^ (3 / 4 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hD₀T : T ^ (3 / 4 : ℝ) ≤ T := by
    nth_rewrite 2 [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTv : T ≤ v * T := le_mul_of_one_le_left hT0.le hv1
  have hp1 : 0 ≤ 2 * Kc * C.wSite * T := by positivity
  have hp2 : 0 ≤ (Fintype.card B : ℝ) ^ 2 * C.wSite * T := by positivity
  have hp3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  refine pr_not_good C ch P hδ i F x₀ (sizes C (2 * c') cR T S) (A₀ := c' * N) hn hm hp
    (by positivity) hirr0 ?_ ?_ ?_ hRS (fun u hu => hball u (hu.trans ?_)) ?_ F4 ?_ hpin hirr
    (fun j => pr_le_of (hcalm (m * n) δ hδ i F (j * n) (2 * n) (c' * N) x₀ (3 * S) hRn L1 h2nR ?_
      (by linarith)))
    (fun j α hα => pr_le_of (hlone (v * T) (T ^ (3 / 4 : ℝ)) (hT.trans hTv) hD₀ (hD₀T.trans hTv)
      (m * n) δ hδ i F (j * n) n α hRn hnR ?_ (by rw [← mul_assoc]; exact L3)
      fun u hu => hD (hball u ?_))) hgood
  · change 2 * (c' * N) ≤ 2 * c' * N
    rw [mul_assoc]
  · change (C.range : ℝ) * (2 * ((2 * c' * N : ℕ) : ℝ) + 1) ≤ cR * ((2 * c' * N : ℕ) : ℝ)
    exact_mod_cast F1
  · change (1 : ℝ) ≤ cR * ((2 * c' * N : ℕ) : ℝ)
    exact_mod_cast F2
  · change 2 * S ≤ 3 * S
    linarith
  · change (C.range : ℝ) * ((((4 * (k + 1) + 12) * (2 * c' * N) : ℕ) : ℝ) +
      2 * ((2 * c' * N : ℕ) : ℝ) + 3) ≤ cR * ((2 * c' * N : ℕ) : ℝ)
    exact_mod_cast F3
  · change ((c' * N : ℕ) : ℝ) + δ * (Fintype.card B : ℝ) ^ 2 * (n + ((c' * N : ℕ) : ℝ)) + m₀ ≤
      ((2 * c' * N : ℕ) : ℝ)
    have h1 : ((2 * c' * N : ℕ) : ℝ) = 2 * ((c' * N : ℕ) : ℝ) := by push_cast; ring
    have h2 : δ * (Fintype.card B : ℝ) ^ 2 * (n + ((c' * N : ℕ) : ℝ)) =
        (Fintype.card B : ℝ) ^ 2 * (δ * n) + (Fintype.card B : ℝ) ^ 2 * ((c' * N : ℕ) : ℝ) * δ := by
      ring
    rw [h1, h2, hδn]
    linarith
  · have h1 : Kc * (δ * ((2 * n : ℕ) : ℝ)) = 2 * Kc * (δ * n) := by push_cast; ring
    rw [h1, hδn]
    linarith
  · rw [hδn]
    exact mul_le_mul_of_nonneg_right hvw hT0.le
  · have h1 := norm_sub_le_norm_sub_add_norm_sub u (st α) x₀
    have h2 : ‖st α - x₀‖ ≤ 2 * S := hα
    linarith

/-- **Most pictures are good.** The period `β` has `m` blocks of the length `T`. The number `cA` may be
chosen as large as one likes. -/
theorem good_event (hk : 2 ≤ k) (C : FiniteRangeCoupling (k + 1)) (B : Type) [Fintype B]
    [Nonempty B] (m₀ : ℕ) : ∃ KC : ℝ, 0 < KC ∧ ∀ cA₀ : ℕ, ∃ cA : ℕ, cA₀ ≤ cA ∧
      1 ≤ cA ∧ ∀ cR : ℕ,
      C.range * (4 * (k + 1) + 24) ≤ cR → ∃ K : ℝ, 1 ≤ K ∧ ∀ (β T S : ℝ) (m : ℕ), K ≤ β →
        β ^ deltaExp (k + 1) ≤ T → T ≤ 2 * β ^ deltaExp (k + 1) → 2 ≤ m → m * T = β →
        β ≤ S → S ≤ β ^ (7 / 4 : ℝ) →
        ∀ (Λ D : Finset (Fin (k + 1) → ℤ)) (P : Pattern C B Λ m₀) (x₀ : Fin (k + 1) → ℤ), D ⊆ Λ →
          (∀ z ∈ D, ∀ u ∈ C.support, z + u ∈ Λ) → (∀ v, ‖v - x₀‖ ≤ K * S → v ∈ D) →
          ∀ᶠ n : ℕ in Filter.atTop, ∀ (hδ : 0 ≤ C.wSite * T / n ∧ C.wSite * T / n ≤ 2)
            (i : Slots (B := B) Λ) (F : Finset (Slots (B := B) Λ)),
            ∑ base, P.prob (m * n) (C.wSite * T / n) D i F base *
              (if GoodPicture C (P.env (m * n) (C.wSite * T / n) hδ D i F base) x₀ P.a P.b P.w
                (C.wSite * T / n) KC P.Q n m (sizes C cA cR T S) then (0 : ℝ) else 1) ≤
              S ^ (k + 1) * β ^ (1 + (k + 1 : ℝ) / 20 - (k + 1 : ℝ) ^ 2) +
                K * S ^ (1 - 4 * (k + 1 : ℝ)) := by
  obtain ⟨ch⟩ := Range.charts_exist C
  obtain ⟨M₀, KC, hKC, r₀, hround⟩ := goodRound_of_regular C ch B m₀
  obtain ⟨G, hG, β₀, hβ₀, hmesh⟩ := mesh_pins hk C ch B m₀ M₀
  obtain ⟨Kc, hKc, hcalm⟩ := calm C B m₀
  obtain ⟨Kl, hKl, hlone⟩ := lone_step C B m₀
  have hw : 0 ≤ C.wSite := Finset.sum_nonneg fun v _ => C.hJ_nonneg v
  have hrange := one_le_range C ch
  set ℓ : ℝ := (Fintype.card B : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  refine ⟨KC, hKC, fun cA₀ => ?_⟩
  obtain ⟨c', hc'⟩ := exists_nat_ge (2 * Kc * C.wSite + ℓ ^ 2 * C.wSite + 1 + m₀ + cA₀)
  have hp1 : 0 ≤ 2 * Kc * C.wSite := by positivity
  have hp2 : 0 ≤ ℓ ^ 2 * C.wSite := by positivity
  have hp3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hp4 : (0 : ℝ) ≤ cA₀ := Nat.cast_nonneg _
  have hc1' : (1 : ℝ) ≤ c' := by linarith
  have hc1 : 1 ≤ c' := by exact_mod_cast hc1'
  have hc0 : cA₀ ≤ c' := by exact_mod_cast (show (cA₀ : ℝ) ≤ c' by linarith)
  refine ⟨2 * c', by omega, by omega, fun cR hcR => ?_⟩
  set v : ℝ := max 1 C.wSite with hv
  have hv1 : 1 ≤ v := le_max_left _ _
  have hvw : C.wSite ≤ v := le_max_right _ _
  obtain ⟨β₁, hβ₁, hlarge⟩ := large_beta hk (c₁ := cR * (2 * c') * 4)
    (C₂ := ch.scale * (2 + C.range * ((4 * (k + 1) + 12) * (2 * c') : ℕ) * 2) + 1) (ρ := C.range) (Kc := Kc) (Kl := Kl) (v := v)
    (by positivity) hℓ0 hG (by linarith) (by linarith) (by linarith) r₀
  refine ⟨max (max β₀ β₁) (max 3 (8 * G)), le_trans (by norm_num : (1 : ℝ) ≤ 3)
    ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro β T S m hβ hT1 hT2 hm hmT hβS hSβ Λ D P x₀ hD hframe hball
  have hββ₀ : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hββ₁ : β₁ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  set K := max (max β₀ β₁) (max 3 (8 * G)) with hK
  have hK3 : 3 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKG : 8 * G ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  set Y := S ^ (k + 1) * β ^ (1 + (k + 1 : ℝ) / 20 - (k + 1 : ℝ) ^ 2) with hY
  obtain ⟨hT, hRS, hTS, H1, H2, H3, H5⟩ := hlarge β T S Y hββ₁ hT1 hT2 hβS hSβ hY
  have hβ1 : 1 ≤ β := hβ₁.trans hββ₁
  have hS1 : 1 ≤ S := hβ1.trans hβS
  have hS0 : 0 < S := by linarith
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := by positivity
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmβ : (m : ℝ) ≤ β := by
    rw [← hmT]
    exact le_mul_of_one_le_right (by linarith) hT
  -- the numbers
  set N := ⌈T⌉₊ with hN
  have hTN : T ≤ N := Nat.le_ceil T
  have hNT : (N : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one hT0.le]
  have hρ0 : (0 : ℝ) ≤ C.range := Nat.cast_nonneg _
  have hNS : (N : ℝ) ≤ 2 * S := by linarith
  have hR₁ : (cR : ℝ) * ((2 * c' * N : ℕ) : ℝ) ≤ cR * (2 * c') * 4 * β ^ deltaExp (k + 1) := by
    push_cast
    calc (cR : ℝ) * (2 * c' * N) ≤ cR * (2 * c' * (4 * β ^ deltaExp (k + 1))) := by
          gcongr
          linarith
      _ = _ := by ring
  have hcT : 2 * Kc * C.wSite * T + ℓ ^ 2 * C.wSite * T + 1 + m₀ ≤ ((c' * N : ℕ) : ℝ) := by
    push_cast
    calc _ ≤ (2 * Kc * C.wSite + ℓ ^ 2 * C.wSite + 1 + m₀) * T := by
          linarith [mul_le_mul_of_nonneg_left hT hp3]
      _ ≤ c' * N := mul_le_mul (le_trans (by linarith) hc') hTN hT0.le (by positivity)
  -- the radius of the regular slices
  set r₂ := ⌈S ^ (41 / 40 : ℝ)⌉₊ with hr₂
  have hSp : 1 ≤ S ^ (41 / 40 : ℝ) := Real.one_le_rpow hS1 (by norm_num)
  have hr₂l : S ^ (41 / 40 : ℝ) ≤ r₂ := Nat.le_ceil _
  have hr₂u : (r₂ : ℝ) ≤ 2 * S ^ (41 / 40 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ S ^ (41 / 40 : ℝ) by linarith)]
  have hr₂1 : 1 ≤ r₂ := by exact_mod_cast hSp.trans hr₂l
  have hrad := charge_radius (e := 4 * (k + 1) + 12) (c := 2 * c') (ρ := C.range)
    (σ := ch.scale) hS1 hNS
  obtain ⟨J1, J2, J3, J4⟩ := H5 _ r₂ hrad hr₂l hr₂u
  obtain ⟨x, hx⟩ := hround Λ D P x₀ hD hframe
  have hcomp : Filter.Tendsto (fun n : ℕ => m * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop 4,
    hcomp.eventually (hmesh β hββ₀ Λ D P hD hframe),
    rate_small Kc C.wSite T one_pos, rate_small (ℓ ^ 2 * ((c' * N : ℕ) : ℝ)) C.wSite T one_pos,
    rate_small (Kl * (v * T)) C.wSite T one_pos,
    rate_small (8 * m * P.Q) C.wSite T (show 0 < Y / 8 by positivity)]
    with n hn hpins L1 L2 L3 L4 hδ i F
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrate : C.wSite * β / ((m * n : ℕ) : ℝ) = C.wSite * T / n := by
    rw [← hmT]
    push_cast
    field_simp
  rw [hrate] at hpins
  have hδn : C.wSite * T / n * n = C.wSite * T := by field_simp
  set δ := C.wSite * T / n with hδdef
  have hirr0 : 0 ≤ G * ((r₂ : ℝ) ^ (k + 1) * β ^ (-((k + 1 : ℝ) ^ 2)) +
      (r₂ : ℝ) ^ (-(4 * (k + 1 : ℝ)))) := by positivity
  have hmain := pr_not_good_mesh C ch P hδ i F x₀ (cR := cR) (x := x) hn hm hc1 (by positivity)
    hirr0 hcR hrange hT hTS (hR₁.trans hRS) (fun u hu => hball u (hu.trans
      (mul_le_mul_of_nonneg_right hK3 hS0.le))) hD (by linarith) (by linarith) hw hv1 hvw hδn hcT L1
    L2 L3 (hcalm Λ D P) (hlone Λ D P) (fun l J hJ => pr_le_of ((hpins hδ i F l).1 J hJ))
    (fun l => pr_le_of ((hpins hδ i F l).2 x r₂ hr₂1)) fun base r hq hreg =>
      hx _ δ _ _ r₂ r rfl (Nat.le_ceil _) J1 J2 J3 hq hreg
  have htotal := total_le (X₁ := (3 * S) ^ (k + 1) * (((3 * (cR * ((2 * c' * N : ℕ) : ℝ))) ^ (k + 1) *
      ℓ) ^ (2 * (k + 1)) * (G * β ^ (-((k + 1 : ℝ) / 2))) ^ (2 * (k + 1))))
    (X₂ := Kc * (3 * S) ^ (k + 1) * Real.exp (-((c' * N : ℕ) : ℝ)))
    (X₃ := (3 * (2 * S)) ^ (k + 1) * ℓ *
      (Kl * Real.exp (-((T ^ (3 / 4 : ℝ)) ^ 2 / (Kl * (v * T)))))) (Q := P.Q)
    (Z' := K * S ^ (1 - 4 * (k + 1 : ℝ))) (m := m) (by omega) hmβ (by positivity) (by positivity)
    (by positivity) hirr0 hY0.le (H1 _ (by positivity) hR₁)
    (H2 _ (hTN.trans (by exact_mod_cast Nat.le_mul_of_pos_left N hc1))) H3 L4 J4
    (mul_le_mul_of_nonneg_right hKG (by positivity))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun base _ => ?_)) (hmain.trans htotal)
  by_cases h : GoodPicture C (P.env (m * n) δ hδ D i F base) x₀ P.a P.b P.w δ KC P.Q n m
      (sizes C (2 * c') cR T S)
  · rw [ite_eq_left h, ind_false (not_not.mpr h)]
  · rw [ite_eq_right h, ind_true h]

end HeisenbergDyson
