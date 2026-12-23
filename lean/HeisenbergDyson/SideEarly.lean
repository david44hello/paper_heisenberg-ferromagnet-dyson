-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.SideDual

@[expose] public section

/-!
# Sources of early times

The mass of the sources of early times spreads. After `k` blocks its square norm is at most a multiple
of `M ^ 2 (δ k n / 2) ^ (- d / 2)`, and read in the good rounds of the last blocks its pairing with a
vector `y` is bounded by the root of `⟨y, (1 - U) y⟩`.
-/

noncomputable section
open scoped Classical BigOperators Matrix
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet OAI.Heisenberg.MatrixContraction

namespace HeisenbergDyson

section General
variable {d : ℕ} {V : Type} [Fintype V]

lemma ChargeBound.mono {site : V → Fin d → ℤ} {I free free' : Set V} {form : (V → ℝ) → ℝ} {K : ℝ}
    (h : ChargeBound site I free form K) (hf : free' ⊆ free) : ChargeBound site I free' form K :=
  fun q Y hq hY => h q Y (fun i hi => hf (hq i hi)) hY

lemma GoodWindow.mono {E : Env V} {site : V → Fin d → ℤ} {x₀ : Fin d → ℤ} {rA Q n r₀ A M : ℕ}
    {S S₂ R₁ Rlone D : ℝ} (h : GoodWindow E site x₀ rA Q n r₀ A M S R₁ Rlone D) (hS : S₂ ≤ S) :
    GoodWindow E site x₀ rA Q n r₀ A M S₂ R₁ Rlone D where
  few v hv := h.few v (hv.trans hS)
  active α hα hα' := h.active α hα (hα'.trans hS)
  inner x hx := h.inner x (hx.trans (by linarith))
  lone α hα hα' hl := h.lone α hα (hα'.trans hS) hl
  room := h.room
  le := h.le

lemma Env.T_zero_mulVec (E : Env V) (j : ℕ) (f : V → ℝ) : E.T j 0 *ᵥ f = f := by
  rw [E.T_zero, Matrix.one_mulVec]

/-- Charges with a small square norm and a small total mass. -/
lemma ChargeBound.spread {site : V → Fin d → ℤ} {I free : Set V} {form : (V → ℝ) → ℝ} {K Ck ϱ : ℝ}
    (h : ChargeBound site I free form K) (hK : 0 ≤ K) (hform : ∀ Y, 0 ≤ form Y) (hd : 2 ≤ d)
    (hϱ : 1 ≤ ϱ)
    (hk : ∀ v, (∑ i, if ‖site i - v‖ ≤ ϱ then kern (site i) v else 0) ≤ Ck * ϱ ^ 2) (q Y : V → ℝ)
    (hq : ∀ i, q i ≠ 0 → i ∈ free) (hY : ∀ i, i ∉ I → Y i = 0) :
    (∑ i, q i * Y i) ^ 2 ≤
      K * (Ck * ϱ ^ 2 * sqn q + ϱ ^ (2 - (d : ℝ)) * (∑ i, |q i|) ^ 2) * form Y := by
  have hϱ0 : 0 ≤ ϱ ^ (2 - (d : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hd' : (2 : ℝ) - d ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hterm : ∀ i j, |q i| * |q j| * kern (site i) (site j) ≤
      (q i ^ 2 * (if ‖site j - site i‖ ≤ ϱ then kern (site j) (site i) else 0) +
        q j ^ 2 * (if ‖site i - site j‖ ≤ ϱ then kern (site i) (site j) else 0)) / 2 +
        ϱ ^ (2 - (d : ℝ)) * (|q i| * |q j|) := by
    intro i j
    have hkp := kern_pos (site i) (site j)
    have h0 : 0 ≤ |q i| * |q j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [kern_comm (site j) (site i), norm_sub_rev (site j) (site i)]
    by_cases hn : ‖site i - site j‖ ≤ ϱ
    · rw [if_pos hn]
      have h1 : |q i| * |q j| ≤ (q i ^ 2 + q j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|q i| - |q j|), sq_abs (q i), sq_abs (q j)]
      have h2 := mul_le_mul_of_nonneg_right h1 hkp.le
      nlinarith [mul_nonneg hϱ0 h0]
    · rw [if_neg hn, mul_zero, mul_zero, add_zero, zero_div, zero_add, mul_comm]
      apply mul_le_mul_of_nonneg_right _ h0
      unfold kern
      push Not at hn
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hd'
  have hdouble : ∑ i, ∑ j, |q i| * |q j| * kern (site i) (site j) ≤
      Ck * ϱ ^ 2 * sqn q + ϱ ^ (2 - (d : ℝ)) * (∑ i, |q i|) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
    have hrow : ∑ i, ∑ j, q i ^ 2 *
        (if ‖site j - site i‖ ≤ ϱ then kern (site j) (site i) else 0) ≤ Ck * ϱ ^ 2 * sqn q := by
      unfold sqn
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum, mul_comm (Ck * ϱ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hk _) (sq_nonneg _)
    have hcol : ∑ i, ∑ j, q j ^ 2 *
        (if ‖site i - site j‖ ≤ ϱ then kern (site i) (site j) else 0) ≤ Ck * ϱ ^ 2 * sqn q := by
      rw [Finset.sum_comm]
      exact hrow
    have hprod : ∑ i, ∑ j, ϱ ^ (2 - (d : ℝ)) * (|q i| * |q j|) =
        ϱ ^ (2 - (d : ℝ)) * (∑ i, |q i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hprod]
    linarith
  refine (h q Y hq hY).trans ?_
  have := mul_le_mul_of_nonneg_left hdouble (mul_nonneg hK (hform Y))
  linarith

end General

variable {d : ℕ} {C : FiniteRangeCoupling d} {B : Type} [Fintype B] [Nonempty B]
  {Λ : Finset (Fin d → ℤ)} {E : Env (Slots (B := B) Λ)} {x₀ : Fin d → ℤ}
  {a b : ℕ → Slots (B := B) Λ} {w : ℕ → ℝ} {u : Nums} {G : ℕ → Finset ℕ}

/-- The good run that starts at the block `j`, in a smaller region. -/
lemma Side.sub_run (h : Side C E x₀ a b w u G) {j k : ℕ} (hjk : j + k ≤ u.m + 1) :
    GoodRun E st x₀ a b w u.δ C.range u.Q u.n (j * u.n) k u.A u.M u.S u.S' u.R₁ u.R₁ u.D₀ u.KC
      (u.n / 2) fun i => (G (j + i)).image fun r => r - j * u.n where
  window i hi := by
    have h1 := h.window (j := j + i) (by omega)
    rwa [add_mul] at h1
  good i hi r hr := by
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h1, h2, h3, h4⟩ := h.run.good (j + i) (by omega) r' hr'
    have h5 : (j + i) * u.n = j * u.n + i * u.n := by ring
    have h6 : (j + i + 1) * u.n = j * u.n + (i + 1) * u.n := by ring
    have h7 : j * u.n + (r' - j * u.n) = 0 + r' := by omega
    refine ⟨by omega, by omega, by rwa [h7], ?_⟩
    rw [h7]
    exact h4
  many i hi := by
    rw [Finset.card_image_of_injOn]
    · exact h.run.many (j + i) (by omega)
    · intro r hr r' hr' heq
      have h1 := (h.run.good _ (by omega) r (Finset.mem_coe.mp hr)).1
      have h2 := (h.run.good _ (by omega) r' (Finset.mem_coe.mp hr')).1
      have h5 : (j + i) * u.n = j * u.n + i * u.n := by ring
      simp only at heq
      omega

/-- The mass of the walk outside a ball that is larger than the support of the start. -/
lemma Side.far (h : Side C E x₀ a b w u G) {j k i : ℕ} (hjk : j + k ≤ u.m + 1) (hi : i ≤ k * u.n)
    {S₂ : ℝ} (hS₂ : u.Rs + (u.m + 2) * (C.range * u.M) ≤ S₂) (hS : S₂ ≤ u.S)
    (f : Slots (B := B) Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hfs : ∀ x, f x ≠ 0 → ‖st x - x₀‖ ≤ u.Rs) :
    (∑ x, if S₂ < ‖st x - x₀‖ then (E.T (j * u.n * u.Q) (i * u.Q) *ᵥ f) x else 0) ≤
      (u.m + 1) * u.lk d * ∑ x, f x := by
  have hrM : (0 : ℝ) ≤ C.range * u.M := by positivity
  have hk : (k : ℝ) ≤ u.m + 1 := by exact_mod_cast (by omega : k ≤ u.m + 1)
  have hfar := run_far E st x₀ (r₀ := j * u.n) (k := k) (S := S₂) h.range_pos h.Q_pos h.κ_small h.tame
    (by have := h.fits; nlinarith) (fun i hi => ((h.sub_run hjk).window i hi).mono hS) f hf hfs
    (by nlinarith) hi
  refine hfar.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun x _ => hf x)
  exact mul_le_mul_of_nonneg_right hk (leak_nonneg _ _ _ _ _)

/-- **The far mass of the deviation**, carried on by `i` rounds. -/
lemma Side.dev_far (h : Side C E x₀ a b w u G) {ψ : ℕ → Slots (B := B) Λ → ℝ} {vol : ℝ}
    (hunit : ∀ l x, 0 ≤ ψ l x) (hsupp : ∀ l x, ψ l x ≠ 0 → ‖st x - x₀‖ ≤ u.Rs)
    (hvol : ∀ l, ∑ x, ψ l x ≤ vol) {j k k' i : ℕ} (hjk : j + k + k' ≤ u.m + 1) (hi : i ≤ k' * u.n)
    {S₂ : ℝ} (hS₂ : u.Rs + (u.m + 2) * (C.range * u.M) ≤ S₂) (hS : S₂ ≤ u.S) :
    (∑ x, if S₂ < ‖st x - x₀‖ then |(E.T ((j + k) * u.n * u.Q) (i * u.Q) *ᵥ
      E.dev ψ (j * u.n * u.Q) (k * (u.n * u.Q))) x| else 0) ≤ 2 * ((u.m + 1) * u.lk d * vol) := by
  have hcut0 : ∀ l x, 0 ≤ E.cut l (ψ l) x := by
    intro l x
    unfold Env.cut
    split_ifs
    exacts [hunit l x, le_rfl]
  have hcuts : ∀ l x, E.cut l (ψ l) x ≠ 0 → ‖st x - x₀‖ ≤ u.Rs := by
    intro l x hx
    apply hsupp l x
    intro h0
    apply hx
    unfold Env.cut
    rw [h0, ite_self]
  have hcutv : ∀ l, ∑ x, E.cut l (ψ l) x ≤ vol := by
    intro l
    refine (Finset.sum_le_sum fun x _ => ?_).trans (hvol l)
    unfold Env.cut
    split_ifs
    exacts [le_rfl, hunit l x]
  have hc : j * u.n * u.Q + k * (u.n * u.Q) = (j + k) * u.n * u.Q := by ring
  have hT : E.T (j * u.n * u.Q) ((k * u.n + i) * u.Q) =
      E.T ((j + k) * u.n * u.Q) (i * u.Q) * E.T (j * u.n * u.Q) (k * (u.n * u.Q)) := by
    rw [show (k * u.n + i) * u.Q = k * (u.n * u.Q) + i * u.Q by ring, E.T_add, hc]
  set f₁ := E.cut (j * u.n * u.Q) (ψ (j * u.n * u.Q)) with hf₁
  set f₂ := E.cut ((j + k) * u.n * u.Q) (ψ ((j + k) * u.n * u.Q)) with hf₂
  have hsplit : E.T ((j + k) * u.n * u.Q) (i * u.Q) *ᵥ E.dev ψ (j * u.n * u.Q) (k * (u.n * u.Q)) =
      E.T (j * u.n * u.Q) ((k * u.n + i) * u.Q) *ᵥ f₁ -
        E.T ((j + k) * u.n * u.Q) (i * u.Q) *ᵥ f₂ := by
    unfold Env.dev
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hT, hc]
  have hnn : ∀ c n (f : Slots (B := B) Λ → ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (E.T c n *ᵥ f) x := by
    intro c n f hf x
    exact Finset.sum_nonneg fun y _ => mul_nonneg ((E.T_sub c n).nonneg x y) (hf y)
  have h1 := h.far (j := j) (k := k + k') (i := k * u.n + i) (by omega)
    (by nlinarith) hS₂ hS f₁ (hcut0 _) (hcuts _)
  have h2 := h.far (j := j + k) (k := k') (i := i) hjk hi hS₂ hS f₂ (hcut0 _) (hcuts _)
  have hlk : 0 ≤ (u.m + 1 : ℝ) * u.lk d := mul_nonneg (by positivity) (leak_nonneg _ _ _ _ _)
  have h3 := mul_le_mul_of_nonneg_left (hcutv (j * u.n * u.Q)) hlk
  have h4 := mul_le_mul_of_nonneg_left (hcutv ((j + k) * u.n * u.Q)) hlk
  rw [hsplit]
  calc _ ≤ ∑ x, ((if S₂ < ‖st x - x₀‖ then
          (E.T (j * u.n * u.Q) ((k * u.n + i) * u.Q) *ᵥ f₁) x else 0) +
        if S₂ < ‖st x - x₀‖ then (E.T ((j + k) * u.n * u.Q) (i * u.Q) *ᵥ f₂) x else 0) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · rw [Pi.sub_apply]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (hnn _ _ _ (hcut0 _) x), abs_of_nonneg (hnn _ _ _ (hcut0 _) x)]
        · rw [add_zero]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        linarith

/-- **Decay of the square norm of the deviation** `k'` blocks after its end. -/
theorem side_decay (hd : 3 ≤ d) (ℓ : ℕ) {KC : ℝ} (hKC : 0 < KC) : ∃ L : ℝ, 0 < L ∧
    ∀ (C : FiniteRangeCoupling d) (B : Type) [Fintype B] [Nonempty B] (Λ : Finset (Fin d → ℤ))
      (E : Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (a b : ℕ → Slots (B := B) Λ) (w : ℕ → ℝ)
      (u : Nums) (G : ℕ → Finset ℕ), Side C E x₀ a b w u G → u.KC = KC → Fintype.card B ≤ ℓ →
      ∀ (ψ : ℕ → Slots (B := B) Λ → ℝ) (vol S₂ θ M₁ : ℝ) (j k k' : ℕ),
        (∀ l x, 0 ≤ ψ l x) → (∀ l x, ψ l x ≠ 0 → ‖st x - x₀‖ ≤ u.Rs) → (∀ l, ∑ x, ψ l x ≤ vol) →
        (∀ l x, x ∉ E.I → ψ l x = 0) → j + k + k' ≤ u.m + 1 → 1 ≤ k' →
        u.Rs + (u.m + 2) * (C.range * u.M) ≤ S₂ → S₂ + (u.m + 2) * (C.range * u.M) ≤ u.S →
        2 * ((u.m + 1) * u.lk d) ≤ θ → L * u.ε ≤ θ ^ (2 / (d : ℝ)) → 0 < θ →
        ∑ x, |E.dev ψ (j * u.n * u.Q) (k * (u.n * u.Q)) x| ≤ M₁ →
        sqn (E.T ((j + k) * u.n * u.Q) (k' * u.n * u.Q) *ᵥ
          E.dev ψ (j * u.n * u.Q) (k * (u.n * u.Q))) ≤
          2 * (L * M₁ ^ 2 * (θ + (u.δ * (k' * (u.n / 2))) ^ (-((d : ℝ) / 2)))) +
            2 * (2 * ((u.m + 1) * u.lk d * vol)) ^ 2 := by
  obtain ⟨L, hL, hdecay⟩ := early_decay hd ℓ hKC
  refine ⟨L, hL, ?_⟩
  intro C B _ _ Λ E x₀ a b w u G h hKCu hℓ ψ vol S₂ θ M₁ j k k' hunit hsupp hvol hI hjk hk' hS₂ hS hθ hε
    hθ0 hM₁
  have hrM : (0 : ℝ) ≤ (u.m + 2) * (C.range * u.M) := by positivity
  have hS₂S : S₂ ≤ u.S := by linarith
  have hn : (0 : ℝ) < u.n / 2 := by have := h.n_pos; positivity
  set F := E.dev ψ (j * u.n * u.Q) (k * (u.n * u.Q)) with hF
  have hFs : ∀ x, x ∉ E.H ((j + k) * u.n * u.Q) ∩ E.I → F x = 0 := by
    intro x hx
    apply E.dev_support ψ hI
    rwa [show j * u.n * u.Q + k * (u.n * u.Q) = (j + k) * u.n * u.Q by ring]
  have hfar := h.dev_far hunit hsupp hvol (j := j) (k := k) (k' := k') (i := 0) hjk (Nat.zero_le _)
    hS₂ hS₂S
  rw [zero_mul, E.T_zero_mulVec, ← hF] at hfar
  set F₁ : Slots (B := B) Λ → ℝ := fun x => if ‖st x - x₀‖ ≤ S₂ then F x else 0 with hF₁
  set F₂ : Slots (B := B) Λ → ℝ := fun x => if S₂ < ‖st x - x₀‖ then F x else 0 with hF₂
  have hsum : F = F₁ + F₂ := by
    funext x
    simp only [hF₁, hF₂, Pi.add_apply]
    by_cases hx : ‖st x - x₀‖ ≤ S₂
    · rw [if_pos hx, if_neg (not_lt.mpr hx), add_zero]
    · rw [if_neg hx, if_pos (not_le.mp hx), zero_add]
  have hF₂l : ∑ x, |F₂ x| ≤ 2 * ((u.m + 1) * u.lk d * vol) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hfar
    simp only [hF₂]
    split_ifs
    exacts [rfl, abs_zero]
  have hF₁l : ∑ x, |F₁ x| ≤ M₁ := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hM₁
    simp only [hF₁]
    split_ifs
    exacts [le_rfl, by rw [abs_zero]; exact abs_nonneg _]
  have hk'm : (k' : ℝ) + 1 ≤ u.m + 2 := by exact_mod_cast (by omega : k' + 1 ≤ u.m + 2)
  have hrM1 : (0 : ℝ) ≤ C.range * u.M := by positivity
  have hlk : 0 ≤ u.lk d := leak_nonneg _ _ _ _ _
  have hsite : ∀ v, (Finset.univ.filter fun i : Slots (B := B) Λ => st i = v).card ≤ ℓ := by
    intro v
    refine le_trans ?_ hℓ
    rw [← Finset.card_univ (α := B)]
    refine Finset.card_le_card_of_injOn (fun i => i.2) (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) ?_
    intro x hx y hy hxy
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact Prod.ext (Subtype.ext (h1.trans h2.symm)) hxy
  have hrun := h.sub_run (j := j + k) (k := k') hjk
  rw [hKCu] at hrun
  have hSS' : u.S ≤ u.S' := by linarith [h.outer]
  have h1 := hdecay _ E st x₀ a b w u.δ u.ε u.κ u.S u.S' u.R₁ u.R₁ u.D₀ (u.n / 2) C.range u.Q u.N u.n
    ((j + k) * u.n) k' u.A u.M _ hsite h.covers.nonneg h.range_pos h.Q_pos h.κ_small h.δ_pos
    h.ε_nonneg hn hk' hSS' h.tame (by have := h.fits; nlinarith) hrun
    (fun l hl v hv => (h.energy l hl v hv).1) S₂ θ F₁ (by
      intro x hx
      by_contra h0
      exact hx (if_neg h0)) (by
      intro x hx
      simp only [hF₁]
      rw [hFs x hx, ite_self]) (by nlinarith) (by
      refine le_trans ?_ hθ
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      exact mul_le_mul_of_nonneg_right (by linarith) hlk) hε hθ0
  have hpow : 0 ≤ (u.δ * (k' * (u.n / 2))) ^ (-((d : ℝ) / 2)) :=
    Real.rpow_nonneg (mul_nonneg h.δ_pos.le (by positivity)) _
  have h2 : sqn (E.T ((j + k) * u.n * u.Q) (k' * u.n * u.Q) *ᵥ F₁) ≤
      L * M₁ ^ 2 * (θ + (u.δ * (k' * (u.n / 2))) ^ (-((d : ℝ) / 2))) := by
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (add_nonneg hθ0.le hpow)
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hF₁l 2
  have h3 : sqn (E.T ((j + k) * u.n * u.Q) (k' * u.n * u.Q) *ᵥ F₂) ≤
      (2 * ((u.m + 1) * u.lk d * vol)) ^ 2 := by
    refine (sqn_mulVec_le (E.T_sub _ _) _).trans ((sqn_le_l1_sq _).trans ?_)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hF₂l 2
  rw [hsum, Matrix.mulVec_add]
  refine (sqn_add_le _ _).trans ?_
  linarith

/-- **A spread mass against a vector at the end of the period.** The mass `v` is given at the start of
the block `j`, and `k` good blocks follow until the end of the period. -/
theorem Side.early (h : Side C E x₀ a b w u G) (hper : E.Periodic (u.m * u.n * u.Q)) {j k : ℕ}
    (hjk : j + k = u.m) (hk : 1 ≤ k) (v : Slots (B := B) Λ → ℝ) {M₁ s₂ τ ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hvs : ∀ x, x ∉ E.H (j * u.n * u.Q) ∩ E.I → v x = 0) (hM₁ : ∑ x, |v x| ≤ M₁) (hs₂ : sqn v ≤ s₂)
    (hτ : ∀ i ≤ k * u.n, (∑ x, if u.S' < ‖st x - x₀‖ then
      |(E.T (j * u.n * u.Q) (i * u.Q) *ᵥ v) x| else 0) ≤ τ)
    (y : Slots (B := B) Λ → ℝ) (hy : ∀ x, |y x| ≤ 1) (hys : ∀ x, x ∉ E.H 0 ∩ E.I → y x = 0) :
    ∃ e : ℝ, 0 ≤ e ∧ |∑ x, (E.T (j * u.n * u.Q) (k * u.n * u.Q) *ᵥ v) x * y x| ≤ e + τ ∧
      e ^ 2 ≤ u.KC * (u.Ck * ϱ ^ 2 * s₂ + ϱ ^ (2 - (d : ℝ)) * M₁ ^ 2) *
        ((2 * E.loss (u.m * u.n * u.Q) y + u.tin (sqn y)) / u.δ / (k * (u.n / 2))) := by
  set c := j * u.n * u.Q with hc
  set N := k * u.n with hN
  have hcp : c + N * u.Q = u.m * u.n * u.Q := by rw [hc, hN, ← hjk]; ring
  have hn0 := h.n_pos
  have hn : (0 : ℝ) < u.n / 2 := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hϱ0 : 0 ≤ ϱ ^ (2 - (d : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hCk : 0 ≤ u.Ck * ϱ ^ 2 := le_trans (Finset.sum_nonneg fun i _ => by
    split_ifs; exacts [(kern_pos _ _).le, le_rfl]) (h.kernel ϱ hϱ x₀)
  have hform : ∀ (H : Set (Slots (B := B) Λ)) (Y : Slots (B := B) Λ → ℝ),
      0 ≤ Env.form a b w u.Q H Y := by
    intro H Y
    refine Finset.sum_nonneg fun i hi => ?_
    split_ifs
    exacts [mul_nonneg (h.covers.nonneg i (Finset.mem_range.mp hi)) (sq_nonneg _), le_rfl]
  -- the good rounds
  set Gs : ℕ → Finset ℕ := fun i => (G (j + i)).image fun r => r - j * u.n with hGs
  have hrun := h.sub_run (j := j) (k := k) (by omega)
  set U := (Finset.range k).biUnion Gs with hU
  have hround : ∀ r ∈ U, r < N ∧ E.Quiet a b w u.Q u.δ (c + r * u.Q) ∧
      ChargeBound st E.I {x | x ∈ E.H (c + r * u.Q) ∧ ‖st x - x₀‖ ≤ u.S'}
        (Env.form a b w u.Q (E.H (c + r * u.Q))) u.KC := by
    intro r hr
    obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨h1, h2, h3, h4⟩ := hrun.good i (Finset.mem_range.mp hi) r hr
    have h5 : (i + 1) * u.n ≤ k * u.n := Nat.mul_le_mul_right _ (Finset.mem_range.mp hi)
    have h6 : (j * u.n + r) * u.Q = c + r * u.Q := by rw [hc]; ring
    rw [h6] at h3 h4
    exact ⟨by omega, h3, h4⟩
  have hcard : (k * (u.n / 2) : ℝ) ≤ U.card := by
    rw [hU, Finset.card_biUnion]
    · push_cast
      calc (k * (u.n / 2) : ℝ) = ∑ _i ∈ Finset.range k, (u.n / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi => hrun.many i (Finset.mem_range.mp hi)
    · intro i hi i' hi' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨h1, h2, -⟩ := hrun.good i (Finset.mem_range.mp hi) r hr
      obtain ⟨h3, h4, -⟩ := hrun.good i' (Finset.mem_range.mp hi') r hr'
      have h5 : i < i' + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4) (Nat.zero_le _)
      have h6 : i' < i + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2) (Nat.zero_le _)
      omega
  -- the vector `y`, carried back
  set X : ℕ → Slots (B := B) Λ → ℝ := fun r => E.back (c + (r + 1) * u.Q) ((N - (r + 1)) * u.Q) y
    with hX
  have hend : ∀ r < N, c + (r + 1) * u.Q + (N - (r + 1)) * u.Q = u.m * u.n * u.Q := by
    intro r hr
    rw [add_assoc, ← add_mul, show r + 1 + (N - (r + 1)) = N by omega, hcp]
  have hH0 : E.H (u.m * u.n * u.Q) = E.H 0 := hper.H 0 (Nat.zero_le _)
  have hXs : ∀ r < N, ∀ x, x ∉ E.H (c + (r + 1) * u.Q) ∩ E.I → X r x = 0 := by
    intro r hr x hx
    apply E.back_support _ _ _ hx
    rw [hend r hr, hH0]
    exact hys
  have hholes : ∀ r ∈ U, E.H (c + (r + 1) * u.Q) = E.H (c + r * u.Q) := by
    intro r hr
    rw [show c + (r + 1) * u.Q = c + r * u.Q + u.Q by ring]
    exact (hround r hr).2.1.holes le_rfl
  have htotal := E.energy_total c u.Q N y U (fun r hr => (hround r hr).1) h.ε_nonneg h.δ_pos.le
    (fun r => Env.form a b w u.Q (E.H (c + (r + 1) * u.Q)) (X r)) (by
      intro r hr
      obtain ⟨h1, h2, -⟩ := hround r hr
      have h3 := (h.energy _ h2 (X r) (by rw [← hholes r hr]; exact hXs r h1)).2
      have h4 : (E.T (c + r * u.Q) u.Q)ᵀ *ᵥ X r = E.back (c + r * u.Q) ((N - r) * u.Q) y := by
        rw [show (N - r) * u.Q = u.Q + (N - (r + 1)) * u.Q by
          rw [show N - r = (N - (r + 1)) + 1 by omega, add_mul, one_mul, add_comm], E.back_add,
          show c + r * u.Q + u.Q = c + (r + 1) * u.Q by ring]
        rfl
      rw [h4, ← hholes r hr] at h3
      exact h3)
  -- the total energy
  have hl := (E.loss_bounds (u.m * u.n * u.Q) y).1
  have hL : sqn y - sqn (E.back c (N * u.Q) y) + u.ε * u.δ * N * sqn y ≤
      2 * E.loss (u.m * u.n * u.Q) y + u.tin (sqn y) := by
    have h1 : E.back 0 (u.m * u.n * u.Q) y = E.back 0 c (E.back c (N * u.Q) y) := by
      rw [← hcp, E.back_add, zero_add]
    have h2 := E.sqn_back_le 0 c (E.back c (N * u.Q) y)
    rw [← h1] at h2
    have h3 : u.ε * u.δ * N * sqn y ≤ u.tin (sqn y) := by
      unfold Nums.tin
      apply mul_le_mul_of_nonneg_right _ (sqn_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.ε_nonneg h.δ_pos.le)
      rw [hN, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ u.m + 1))
        (Nat.cast_nonneg _)
    linarith
  set Fv := u.KC * (u.Ck * ϱ ^ 2 * s₂ + ϱ ^ (2 - (d : ℝ)) * M₁ ^ 2) with hFv
  have hs₂0 : 0 ≤ s₂ := (sqn_nonneg v).trans hs₂
  have hFv0 : 0 ≤ Fv := mul_nonneg h.KC_nonneg (add_nonneg (mul_nonneg hCk hs₂0)
    (mul_nonneg hϱ0 (sq_nonneg _)))
  obtain ⟨e, he0, he1, he2⟩ := averaged_sum ({()} : Finset Unit) (fun _ => U)
    (fun _ => ∑ x, (E.T c (N * u.Q) *ᵥ v) x * y x) (fun _ => Fv) (fun _ => τ)
    (fun _ r => Env.form a b w u.Q (E.H (c + (r + 1) * u.Q)) (X r)) (fun _ _ => hFv0)
    (fun _ _ r _ => hform _ _) (g := k * (u.n / 2))
    (S := (2 * E.loss (u.m * u.n * u.Q) y + u.tin (sqn y)) / u.δ) (mul_pos hk0 hn)
    (fun _ _ => hcard) (by
      intro _ _ r hr
      obtain ⟨h1, h2, h3⟩ := hround r hr
      set z := E.T c ((r + 1) * u.Q) *ᵥ v with hz
      have hzs : ∀ x, x ∉ E.H (c + (r + 1) * u.Q) ∩ E.I → z x = 0 := fun x hx =>
        E.T_support _ _ hvs hx
      set q : Slots (B := B) Λ → ℝ := fun x => if u.S' < ‖st x - x₀‖ then 0 else z x with hq
      have hqz : ∀ x, |q x| ≤ |z x| := by
        intro x
        simp only [hq]
        split_ifs
        exacts [by rw [abs_zero]; exact abs_nonneg _, le_rfl]
      have hql : ∑ x, |q x| ≤ M₁ := (Finset.sum_le_sum fun x _ => hqz x).trans
        ((l1_mulVec (E.T_sub _ _) v).trans hM₁)
      have hqs : sqn q ≤ s₂ := by
        refine le_trans (Finset.sum_le_sum fun x _ => ?_)
          ((sqn_mulVec_le (E.T_sub c ((r + 1) * u.Q)) v).trans hs₂)
        exact sq_le_sq.mpr (hqz x)
      have hP : ∑ x, (E.T c (N * u.Q) *ᵥ v) x * y x = ∑ x, z x * X r x := by
        have h4 : N * u.Q = (r + 1) * u.Q + (N - (r + 1)) * u.Q := by
          rw [← add_mul, show r + 1 + (N - (r + 1)) = N by omega]
        rw [h4, E.T_add, ← Matrix.mulVec_mulVec, pairing_transpose]
        rfl
      have hC' : ChargeBound st E.I {x | x ∈ E.H (c + (r + 1) * u.Q) ∧ ‖st x - x₀‖ ≤ u.S'}
          (Env.form a b w u.Q (E.H (c + (r + 1) * u.Q))) u.KC := by
        rw [hholes r hr]; exact h3
      have hsp := hC'.spread h.KC_nonneg (hform _) (by have := h.dim; omega) hϱ (h.kernel ϱ hϱ) q (X r)
        (by
          intro x hx
          simp only [hq] at hx
          split_ifs at hx with h5
          · exact absurd rfl hx
          · refine ⟨?_, not_lt.mp h5⟩
            by_contra h6
            exact hx (hzs x fun h7 => h6 h7.1)) (by
          intro x hx
          exact hXs r h1 x fun h7 => hx h7.2)
      refine ⟨|∑ x, q x * X r x|, abs_nonneg _, ?_, ?_⟩
      · rw [hP]
        have h5 : ∑ x, z x * X r x = ∑ x, q x * X r x +
            ∑ x, (if u.S' < ‖st x - x₀‖ then z x else 0) * X r x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hq]
          split_ifs <;> ring
        rw [h5]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun x _ => ?_)
          (hτ (r + 1) (by omega)))
        rw [abs_mul]
        have h6 : |X r x| ≤ 1 := E.back_abs _ _ hy x
        split_ifs
        · exact mul_le_of_le_one_right (abs_nonneg _) h6
        · rw [abs_zero, zero_mul]
      · rw [sq_abs]
        refine hsp.trans (mul_le_mul_of_nonneg_right ?_ (hform _ _))
        apply mul_le_mul_of_nonneg_left _ h.KC_nonneg
        have hM0 : 0 ≤ ∑ x, |q x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        exact add_le_add (mul_le_mul_of_nonneg_left hqs hCk)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hql 2) hϱ0)) (by
      rw [Finset.sum_singleton, le_div_iff₀ h.δ_pos, mul_comm]
      exact htotal.trans hL)
  rw [Finset.sum_singleton, Finset.sum_singleton] at he1
  rw [Finset.sum_singleton] at he2
  exact ⟨e, he0, he1, he2⟩

end HeisenbergDyson
