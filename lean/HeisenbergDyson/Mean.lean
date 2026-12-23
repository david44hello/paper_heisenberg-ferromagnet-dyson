-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Side
public import HeisenbergDyson.Moments

@[expose] public section

/-!
# Means of the sums over the strands of a block

The sums `sum1`, `sum2`, `sumN` of one block, averaged over pictures in which at most three given slots
are exposed at the start of the block with probability at most `lam ^ 3`.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.Heisenberg.SpatialFrame HeisenbergFerromagnet

namespace HeisenbergDyson

variable {d : ℕ} {B : Type} [Fintype B] {Λ : Finset (Fin d → ℤ)}

/-- The slots of the region. -/
def inRegion (B : Type) [Fintype B] (Λ : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (S : ℝ) :
    Finset (Slots (B := B) Λ) := Finset.univ.filter fun α => ‖st α - x₀‖ ≤ S

private def meanCut {V : Type} (s : Finset V) (f : V → ℝ) (a : V) : ℝ :=
  if a ∈ s then f a else 0

private lemma meanCut_nonneg {V : Type} (s : Finset V) (f : V → ℝ)
    (hf : ∀ a, 0 ≤ f a) (a : V) : 0 ≤ meanCut s f a := by
  classical
  by_cases ha : a ∈ s
  · simpa only [meanCut, if_pos ha] using hf a
  · simp only [meanCut, if_neg ha, le_refl]

private lemma meanCut_mul {V : Type} (s : Finset V) (h f : V → ℝ) (a : V) :
    meanCut s (fun b => h b * f b) a = h a * meanCut s f a := by
  classical
  by_cases ha : a ∈ s <;> simp [meanCut, ha]

private lemma meanCut_sq {V : Type} (s : Finset V) (f : V → ℝ) (a : V) :
    meanCut s (fun b => f b ^ 2) a = meanCut s f a ^ 2 := by
  classical
  by_cases ha : a ∈ s <;> simp [meanCut, ha]

private lemma meanCut_sum {V : Type} [Fintype V] (s : Finset V) (f : V → ℝ) :
    (∑ a, meanCut s f a) = ∑ a ∈ s, f a := by
  classical
  have hs : Finset.univ.filter (fun a : V => a ∈ s) = s := by
    ext a
    simp
  simpa only [Finset.sum_filter, meanCut] using
    congrArg (fun t : Finset V => ∑ a ∈ t, f a) hs

private lemma meanCut_sum_sq {V : Type} [Fintype V] (s : Finset V) (f : V → ℝ) :
    (∑ a, meanCut s f a ^ 2) = ∑ a ∈ s, f a ^ 2 := by
  calc
    (∑ a, meanCut s f a ^ 2) = ∑ a, meanCut s (fun b => f b ^ 2) a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (meanCut_sq s f a).symm
    _ = ∑ a ∈ s, f a ^ 2 := meanCut_sum s (fun a => f a ^ 2)

private lemma mean_inter_sum {V : Type} [DecidableEq V] (s t : Finset V)
    (f : V → ℝ) :
    (∑ a ∈ t ∩ s, f a) = ∑ a ∈ t, meanCut s f a := by
  classical
  have hst : t ∩ s = t.filter (fun a => a ∈ s) := by
    ext a
    simp
  rw [hst, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases has : a ∈ s <;> simp [meanCut, has]

private lemma mean_inter_pair {V : Type} [DecidableEq V] (s t : Finset V)
    (f : V → ℝ) (k : V → V → ℝ) :
    (∑ a ∈ t ∩ s, ∑ b ∈ t ∩ s, f a * f b * k a b) =
      ∑ a ∈ t, ∑ b ∈ t, meanCut s f a * meanCut s f b * k a b := by
  classical
  rw [mean_inter_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases has : a ∈ s
  · simp only [meanCut, if_pos has]
    rw [mean_inter_sum]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hbs : b ∈ s <;> simp [meanCut, hbs]
  · simp [meanCut, has]

private lemma meanCut_pair_sum {V : Type} [Fintype V] (s : Finset V)
    (f : V → ℝ) (k : V → V → ℝ) :
    (∑ a, ∑ b, meanCut s f a * meanCut s f b * k a b) =
      ∑ a ∈ s, ∑ b ∈ s, f a * f b * k a b := by
  classical
  simpa only [Finset.univ_inter] using
    (mean_inter_pair s (Finset.univ : Finset V) f k).symm

private lemma mean_blockRegion_inter (E : Env (Slots (B := B) Λ))
    (x₀ : Fin d → ℤ) (u : Nums) (j : ℕ) :
    blockRegion E x₀ u j =
      (Finset.univ.filter fun o => o ∉ E.H (j * u.n * u.Q)) ∩
        inRegion B Λ x₀ u.S := by
  classical
  ext α
  simp [blockRegion, region, inRegion]

private lemma mean_theta_fac {V : Type} [Fintype V] (E : Env V)
    (site : V → Fin d → ℤ) (c : ℕ) (R η : ℝ) (α : V) :
    theta E site c R η α =
      Moments.fac site (Finset.univ.filter fun o => o ∉ E.H c) R η α := by
  classical
  have h : Lone E site c R α ↔
      ∀ o ∈ (Finset.univ.filter fun o => o ∉ E.H c),
        o ≠ α → R < ‖site o - site α‖ := by
    simp only [Lone, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold theta Moments.fac
  by_cases hL : Lone E site c R α
  · rw [if_pos hL, if_pos (h.mp hL)]
  · rw [if_neg hL, if_neg (fun hO => hL (h.mpr hO))]

/-- A sum over the slots of the region is at most `|B|` times the sum over its sites. -/
theorem sum_inRegion (x₀ : Fin d → ℤ) (S : ℝ) (f : (Fin d → ℤ) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ α ∈ inRegion B Λ x₀ S, f (st α) ≤
      Fintype.card B * ∑ v ∈ Λ.filter fun v => ‖v - x₀‖ ≤ S, f v := by
  classical
  apply le_of_eq
  simp only [inRegion, Finset.sum_filter]
  change
    (∑ α : Λ × B, if ‖α.1.val - x₀‖ ≤ S then f α.1.val else 0) =
      (Fintype.card B : ℝ) * ∑ v ∈ Λ, if ‖v - x₀‖ ≤ S then f v else 0
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun (v : Λ) _ => v.val) ?_ ?_ ?_ ?_
  · intro v hv
    exact v.property
  · intro a ha b hb hab
    exact Subtype.ext hab
  · intro v hv
    exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
  · intro v hv
    rfl

variable {Ω : Type} [Fintype Ω]

/-- **The means of the sums of the block `j`.** At most `K` slots lie within `u.R₁` of a slot. -/
theorem mean_sums (C : FiniteRangeCoupling d) (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ)
    (u : Nums) (g : (Fin d → ℤ) → ℝ) (j : ℕ) (μ : Ω → ℝ) (lam : ℝ) (K : ℕ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hlam : 0 ≤ lam) (hη : 0 ≤ u.η ∧ u.η ≤ 1) (hR : 0 ≤ u.R₁) (hg : ∀ v, 0 ≤ g v)
    (hs : Moments.Sparse μ
      (fun ω => Finset.univ.filter fun o => o ∉ (E ω).H (j * u.n * u.Q)) lam)
    (hK : ∀ α : Slots (B := B) Λ, (Finset.univ.filter fun o : Slots (B := B) Λ =>
      ‖st o - st α‖ ≤ u.R₁).card ≤ K) :
    ∑ ω, μ ω * sum1 C (E ω) x₀ u g j ≤
        lam * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) ∧
      ∑ ω, μ ω * sum2 C (E ω) x₀ u g j ≤
        lam * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) ^ 2 ∧
      ∑ ω, μ ω * sum1 C (E ω) x₀ u g j ^ 2 ≤
        lam * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) ^ 2 +
          lam ^ 2 * (∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α)) ^ 2 ∧
      ∑ ω, μ ω * sumN C (E ω) x₀ u g j ≤
        (lam + K * lam ^ 2) * ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) ^ 2 +
          (u.η ^ 2 * lam ^ 2 + 2 * K * lam ^ 3) * ∑ α ∈ inRegion B Λ x₀ u.S,
            ∑ α' ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) * tvb C.range u.A g (st α') *
              kern (st α) (st α') ∧
      ∀ f : (Fin d → ℤ) → ℝ, (∀ v, 0 ≤ f v) →
        ∑ ω, μ ω * ∑ α ∈ blockRegion (E ω) x₀ u j,
          theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * f (st α) ≤
            (u.η * lam + K * lam ^ 2) * ∑ α ∈ inRegion B Λ x₀ u.S, f (st α) := by
  classical
  let s : Finset (Slots (B := B) Λ) := inRegion B Λ x₀ u.S
  let O : Ω → Finset (Slots (B := B) Λ) :=
    fun ω => Finset.univ.filter fun o => o ∉ (E ω).H (j * u.n * u.Q)
  let f : Slots (B := B) Λ → ℝ := fun α => tvb C.range u.A g (st α)
  let F : Slots (B := B) Λ → ℝ := meanCut s f
  have hf : ∀ α, 0 ≤ f α := fun α => tvb_nonneg hg (st α)
  have hF : ∀ α, 0 ≤ F α := fun α => meanCut_nonneg s f hf α
  have hreg (ω : Ω) : blockRegion (E ω) x₀ u j = O ω ∩ s :=
    mean_blockRegion_inter (E ω) x₀ u j
  have hsum1 (ω : Ω) :
      sum1 C (E ω) x₀ u g j = ∑ α ∈ O ω, F α := by
    change (∑ α ∈ blockRegion (E ω) x₀ u j, f α) = _
    rw [hreg]
    exact mean_inter_sum s (O ω) f
  have hsum2 (ω : Ω) :
      sum2 C (E ω) x₀ u g j = ∑ α ∈ O ω, F α ^ 2 := by
    change (∑ α ∈ blockRegion (E ω) x₀ u j, f α ^ 2) =
      ∑ α ∈ O ω, meanCut s f α ^ 2
    rw [hreg, mean_inter_sum s (O ω) (fun α => f α ^ 2)]
    apply Finset.sum_congr rfl
    intro α hα
    exact meanCut_sq s f α
  have hsumN (ω : Ω) :
      sumN C (E ω) x₀ u g j =
        ∑ α ∈ O ω, ∑ α' ∈ O ω,
          (Moments.fac st (O ω) u.R₁ u.η α * F α) *
            (Moments.fac st (O ω) u.R₁ u.η α' * F α') * kern (st α) (st α') := by
    change
      (∑ α ∈ blockRegion (E ω) x₀ u j, ∑ α' ∈ blockRegion (E ω) x₀ u j,
        (theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * f α) *
          (theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α' * f α') *
            kern (st α) (st α')) = _
    simp only [hreg]
    simpa only [meanCut_mul, mean_theta_fac] using
      mean_inter_pair s (O ω)
        (fun α => theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * f α)
        (fun α α' => kern (st α) (st α'))
  have ht :
      (∑ α, F α) = ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) :=
    meanCut_sum s f
  have ht2 :
      (∑ α, F α ^ 2) =
        ∑ α ∈ inRegion B Λ x₀ u.S, tvb C.range u.A g (st α) ^ 2 :=
    meanCut_sum_sq s f
  have htN :
      (∑ α, ∑ α', F α * F α' * kern (st α) (st α')) =
        ∑ α ∈ inRegion B Λ x₀ u.S, ∑ α' ∈ inRegion B Λ x₀ u.S,
          tvb C.range u.A g (st α) * tvb C.range u.A g (st α') *
            kern (st α) (st α') :=
    meanCut_pair_sum s f (fun α α' => kern (st α) (st α'))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hsum1]
    rw [← ht]
    exact Moments.first_moment (O := O) hs F hF
  · simp_rw [hsum2]
    rw [← ht2]
    exact Moments.first_moment (O := O) hs (fun α => F α ^ 2)
      (fun α => sq_nonneg (F α))
  · simp_rw [hsum1]
    rw [← ht2, ← ht]
    exact Moments.second_moment (O := O) hμ hlam hs F hF
  · have hd : 2 ≤ d := by
      have hdim := C.hd
      omega
    simp_rw [hsumN]
    rw [← ht2, ← htN]
    exact Moments.energy_moment (O := O) hd hμ hlam hs st hR hη.1 hη.2 hK F hF
  · intro q hq
    let Fq : Slots (B := B) Λ → ℝ := meanCut s (fun α => q (st α))
    have hFq : ∀ α, 0 ≤ Fq α :=
      fun α => meanCut_nonneg s (fun β => q (st β)) (fun β => hq (st β)) α
    have hqsum (ω : Ω) :
        (∑ α ∈ blockRegion (E ω) x₀ u j,
          theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * q (st α)) =
          ∑ α ∈ O ω, Moments.fac st (O ω) u.R₁ u.η α * Fq α := by
      simp only [hreg]
      simpa only [meanCut_mul, mean_theta_fac] using
        mean_inter_sum s (O ω)
          (fun α => theta (E ω) st (j * u.n * u.Q) u.R₁ u.η α * q (st α))
    have hqt :
        (∑ α, Fq α) = ∑ α ∈ inRegion B Λ x₀ u.S, q (st α) :=
      meanCut_sum s (fun α => q (st α))
    simp_rw [hqsum]
    rw [← hqt]
    exact Moments.first_moment_fac (O := O) hμ hlam hs st hη.1 hK Fq hFq

/-- The mean of a plain sum over the strands of the region. -/
theorem mean_plain (E : Ω → Env (Slots (B := B) Λ)) (x₀ : Fin d → ℤ) (u : Nums) (j : ℕ) (μ : Ω → ℝ)
    (lam : ℝ) (hs : Moments.Sparse μ
      (fun ω => Finset.univ.filter fun o => o ∉ (E ω).H (j * u.n * u.Q)) lam)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ ω, μ ω * ∑ α ∈ blockRegion (E ω) x₀ u j, f (st α) ≤
      lam * ∑ α ∈ inRegion B Λ x₀ u.S, f (st α) := by
  classical
  let s : Finset (Slots (B := B) Λ) := inRegion B Λ x₀ u.S
  let O : Ω → Finset (Slots (B := B) Λ) :=
    fun ω => Finset.univ.filter fun o => o ∉ (E ω).H (j * u.n * u.Q)
  let F : Slots (B := B) Λ → ℝ := meanCut s (fun α => f (st α))
  have hF : ∀ α, 0 ≤ F α :=
    fun α => meanCut_nonneg s (fun β => f (st β)) (fun β => hf (st β)) α
  have hblock (ω : Ω) :
      (∑ α ∈ blockRegion (E ω) x₀ u j, f (st α)) = ∑ α ∈ O ω, F α := by
    rw [mean_blockRegion_inter]
    exact mean_inter_sum s (O ω) (fun α => f (st α))
  have ht : (∑ α, F α) = ∑ α ∈ inRegion B Λ x₀ u.S, f (st α) :=
    meanCut_sum s (fun α => f (st α))
  simp_rw [hblock]
  rw [← ht]
  exact Moments.first_moment (O := O) hs F hF

end HeisenbergDyson
