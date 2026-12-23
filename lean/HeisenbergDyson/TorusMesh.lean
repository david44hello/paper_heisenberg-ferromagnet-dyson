-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.Objects
public import HeisenbergDyson.TorusFrame
public import HeisenbergDyson.TwoPoint
public import HeisenbergDyson.TwoPointSwitches
public import HeisenbergDyson.PatternExists
public import HeisenbergDyson.TorusMeshSeam
public import HeisenbergDyson.TorusMeshWeights
public import HeisenbergDyson.TorusMeshGibbs

@[expose] public section

/-!
# The time mesh of a torus with a field

A period consists of rounds. In every round the pairs of slots over the bonds are exchanged at small
rates. In the last round follow the seam, which permutes the slots of every site, and the switches,
which exchange every slot with its stationary partner with the probability `θ`. The partners are
pinned. In the limit of many rounds the pictures represent the Gibbs state of the torus in the field
`h` with `exp (-β h) = 1 - θ`.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology HeisenbergFerromagnet OAI OAI.Heisenberg OAI.Heisenberg.Exposure

namespace HeisenbergDyson.Torus

variable {k : ℕ}

/-- **One round on the torus**: `q` bonds, `c` layers of the seam and one switch for every slot. The
probabilities of the seam are `0` or lie between `c₀` and `1 - c₀`, at most `m₀` layers of the seam act
on one site. -/
structure TorusRound (C : FiniteRangeCoupling (k + 1)) (L : ℕ) (B : Type) [Fintype B] (m₀ : ℕ)
    (c₀ w₀ : ℝ) where
  a : ℕ → TSlots (k + 1) L B
  b : ℕ → TSlots (k + 1) L B
  w : ℕ → ℝ
  σ : ℕ → ℝ
  q : ℕ
  c : ℕ
  n : ℕ
  slot : Fin n ≃ TorusSite (k + 1) L × B
  q_pos : 0 < q
  ne : ∀ j, a j ≠ b j
  pattern : TorusPattern C a b w q w₀
  weight : ∀ j < q, ∃ u ∈ C.support, (b j).1 = move (a j).1 u ∧ w j = C.J u / C.wSite
  once : ∀ x, ∀ u ∈ C.support, ∀ β β' : B, ∃! j, j < q ∧
    (a j = (x, Sum.inl β) ∧ b j = (move x u, Sum.inl β') ∨
      a j = (move x u, Sum.inl β') ∧ b j = (x, Sum.inl β))
  seam : ∀ i < c, (a (q + i)).1 = (b (q + i)).1 ∧ a (q + i) ∈ realSlots (k + 1) L B ∧
    b (q + i) ∈ realSlots (k + 1) L B ∧ (σ i = 0 ∨ c₀ ≤ σ i ∧ σ i ≤ 1 - c₀)
  few : ∀ x, ((Finset.range c).filter fun i => (a (q + i)).1 = x).card ≤ m₀
  switch : ∀ i : Fin n, a (q + c + i) = ((slot i).1, Sum.inl (slot i).2) ∧
    b (q + c + i) = ((slot i).1, Sum.inr (slot i).2)

namespace TorusRound

variable {C : FiniteRangeCoupling (k + 1)} {L : ℕ} {B : Type} [Fintype B] {m₀ : ℕ} {c₀ w₀ : ℝ}
  (P : TorusRound C L B m₀ c₀ w₀)

/-- The number of layers of a round. -/
def Q : ℕ := P.q + P.c + P.n

/-- The mesh with `r` rounds has the times `0, ..., last r`. -/
def last (r : ℕ) : ℕ := r * P.Q - 1

def ma (r : ℕ) (t : Fin (P.last r + 1)) : TSlots (k + 1) L B := P.a (t.val % P.Q)

def mb (r : ℕ) (t : Fin (P.last r + 1)) : TSlots (k + 1) L B := P.b (t.val % P.Q)

/-- The rates: `δ w / 2` for a bond; the seam and the switches act in the last round only. -/
def rate (r : ℕ) (δ θ : ℝ) (t : Fin (P.last r + 1)) : ℝ :=
  if t.val % P.Q < P.q then δ * P.w (t.val % P.Q) / 2
  else if t.val / P.Q = r - 1 then
    if t.val % P.Q < P.q + P.c then P.σ (t.val % P.Q - P.q) else θ
  else 0

lemma mesh_turn_pos : 0 < P.Q := by
  have := P.q_pos
  unfold Q
  omega

lemma mesh_last_eq {r : ℕ} (hr : 0 < r) : P.last r + 1 = r * P.Q :=
  Nat.sub_add_cancel (Nat.mul_pos hr P.mesh_turn_pos)

/-- The layers of the seam and the switches act on one site. -/
lemma onsite {i : ℕ} (h1 : P.q ≤ i) (h2 : i < P.Q) : (P.a i).1 = (P.b i).1 := by
  by_cases h : i < P.q + P.c
  · have h3 := (P.seam (i - P.q) (by omega)).1
    rwa [Nat.add_sub_cancel' h1] at h3
  · have h3 : i - (P.q + P.c) < P.n := by
      unfold Q at h2
      omega
    obtain ⟨h4, h5⟩ := P.switch ⟨i - (P.q + P.c), h3⟩
    dsimp only at h4 h5
    rw [Nat.add_sub_cancel' (not_lt.mp h)] at h4 h5
    rw [h4, h5]

/-- The rates are probabilities. -/
lemma mesh_rate_mem (hc₀ : 0 ≤ c₀) {δ θ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2) (hθ : 0 ≤ θ ∧ θ ≤ 1) (r : ℕ)
    (t : Fin (P.last r + 1)) : 0 ≤ P.rate r δ θ t ∧ P.rate r δ θ t ≤ 1 := by
  rw [rate]
  split_ifs with h1 h2 h3
  · have h4 := P.pattern.nonneg _ h1
    have h5 := P.pattern.le_one _ h1
    refine ⟨div_nonneg (mul_nonneg hδ.1 h4) zero_le_two, ?_⟩
    rw [div_le_one two_pos]
    exact (mul_le_mul hδ.2 h5 h4 zero_le_two).trans_eq (mul_one 2)
  · rcases (P.seam (t.val % P.Q - P.q) (by omega)).2.2.2 with h | h
    · rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hc₀.trans h.1, h.2.trans (sub_le_self 1 hc₀)⟩
  · exact hθ
  · exact ⟨le_rfl, zero_le_one⟩

/-- The switches of the last round. -/
lemma switches {r : ℕ} (hr : 0 < r) (δ θ : ℝ) :
    Switches (realSlots (k + 1) L B) (P.last r) (P.ma r) (P.mb r) (P.rate r δ θ) θ := by
  refine ⟨P.n, (r - 1) * P.Q + (P.q + P.c), fun i => ((P.slot i).1, Sum.inl (P.slot i).2),
    fun i => ((P.slot i).1, Sum.inr (P.slot i).2), ?_, ?_, ?_, ?_⟩
  · rw [P.mesh_last_eq hr]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Nat.succ_sub_one, Nat.succ_mul, add_assoc]
    exact le_rfl
  · rintro ⟨x, s⟩ ⟨β, hβ⟩
    obtain rfl : s = Sum.inl β := hβ
    refine ⟨P.slot.symm (x, β), by simp only [Equiv.apply_symm_apply], fun i hi => ?_⟩
    have hi : ((P.slot i).1, Sum.inl (P.slot i).2) = ((x, Sum.inl β) : TSlots (k + 1) L B) := hi
    rw [Equiv.eq_symm_apply]
    have h1 : (P.slot i).1 = x := congrArg Prod.fst hi
    have h2 : (P.slot i).2 = β := Sum.inl_injective (congrArg Prod.snd hi)
    exact Prod.ext h1 h2
  · exact fun i => ⟨⟨_, rfl⟩, fun ⟨β, h⟩ => Sum.inr_ne_inl h⟩
  · intro i j hj
    have hlt : P.q + P.c + i.val < P.Q := Nat.add_lt_add_left i.isLt _
    have hj' : j.val = (P.q + P.c + i.val) + (r - 1) * P.Q := by omega
    have hmod : j.val % P.Q = P.q + P.c + i.val := by
      rw [hj', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : j.val / P.Q = r - 1 := by
      rw [hj', Nat.add_mul_div_right _ _ P.mesh_turn_pos, Nat.div_eq_of_lt hlt, zero_add]
    obtain ⟨h1, h2⟩ := P.switch i
    refine ⟨?_, ?_, ?_⟩
    · rw [ma, hmod, h1]
    · rw [mb, hmod, h2]
    · rw [rate, hmod, hdiv, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]

/-- **The mesh is a scheme of rounds.** -/
theorem scheme (hc₀ : 0 ≤ c₀) {r : ℕ} {s δ θ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 2)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hroom : 2 * (⌊s / δ⌋₊ + 1) ≤ r) :
    TorusScheme P.q P.a P.b P.w s δ θ (P.last r) P.Q (P.ma r) (P.mb r) (P.rate r δ θ) := by
  have hr : 0 < r := by omega
  exact {
    pos := P.mesh_turn_pos
    le := (Nat.le_add_right P.q P.c).trans (Nat.le_add_right _ P.n)
    dvd := ⟨r, (P.mesh_last_eq hr).trans (mul_comm _ _)⟩
    pairs := fun _ _ => ⟨rfl, rfl⟩
    onsite := fun j hj => P.onsite hj (Nat.mod_lt _ P.mesh_turn_pos)
    unit := P.mesh_rate_mem hc₀ hδ hθ r
    rate := fun _ hj => ite_eq_left hj
    switch := P.switches hr δ θ
    room := (Nat.mul_le_mul_right P.Q hroom).trans (P.mesh_last_eq hr).ge }

end TorusRound

/-- The operator `∑ f_x S_x^a` on the torus. -/
def weightedSpin (ℓ L : ℕ) [NeZero L] (a : Fin 3) (f : TorusSite (k + 1) L → ℝ) :
    Observable (TorusSite (k + 1) L) ℓ := ∑ x, (f x : ℂ) • atSite x (spinMatrix ℓ a)

/-- **The mesh represents the Gibbs state in the field `h`**, `exp (-β h) = 1 - θ`: the transverse
square is a sum over pairs of flips, and the square of a longitudinal sum bounds the mean square of
half the sum over the holes at the time `0`. -/
def Represents {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}
    (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (β θ : ℝ) : Prop :=
  let I := realSlots (k + 1) L (Fin C.S_twice)
  let δ := fun r : ℕ => C.wSite * β / r
  let h := -Real.log (1 - θ) / β
  let N := fun r => P.last r
  (∀ f : TorusSite (k + 1) L → ℝ, Tendsto (fun r : ℕ =>
      (∑ v : TorusSite (k + 1) L × Fin C.S_twice, f v.1 ^ 2) / 4 +
        (∑ v : TorusSite (k + 1) L × Fin C.S_twice, ∑ v' : TorusSite (k + 1) L × Fin C.S_twice,
          if v = v' then 0 else f v.1 * f v'.1 *
            ∑ base, layerMass (finRotate (N r + 1)) (P.ma r) (P.mb r) (Field.outer I)
              (P.rate r (δ r) θ) base *
              Field.green (P.ma r) (P.mb r) (P.rate r (δ r) θ) I 0 base (v.1, Sum.inl v.2)
                (v'.1, Sum.inl v'.2)) / 2) atTop
      (𝓝 (gibbsExpectation (torusHamiltonian C L) β h
        (weightedSpin C.S_twice L 0 f * weightedSpin C.S_twice L 0 f)))) ∧
  ∀ (g : TorusSite (k + 1) L → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ r : ℕ in atTop,
    ∑ base, layerMass (finRotate (N r + 1)) (P.ma r) (P.mb r) (Field.outer I)
        (P.rate r (δ r) θ) base *
      ((∑ v : TorusSite (k + 1) L × Fin C.S_twice,
        if (v.1, Sum.inl v.2) ∈ holeCut (finRotate (N r + 1))
          (fun t => Equiv.swap (P.ma r t) (P.mb r t)) base (Field.outer I) 0 then g v.1 else 0) / 2) ^ 2 ≤
      gibbsExpectation (torusHamiltonian C L) β h
        (weightedSpin C.S_twice L 2 g * weightedSpin C.S_twice L 2 g) + ε

/-! ### The mesh of one round and the Gibbs state -/

section Representation
open HeisenbergDyson.TorusProduct HeisenbergDyson.TorusSpin HeisenbergDyson.TorusTrace HeisenbergDyson.TorusBonds

private lemma realSlots_range (d L ℓ : ℕ) : realSlots d L (Fin ℓ) =
    Set.range (slotIn : TorusSite d L × Fin ℓ → TorusSite d L × (Fin ℓ ⊕ Fin ℓ)) := by
  ext ⟨x, s⟩
  constructor
  · rintro ⟨i, h⟩
    exact ⟨(x, i), Prod.ext rfl h.symm⟩
  · rintro ⟨w, h⟩
    exact ⟨w.2, (congrArg Prod.snd h).symm⟩

variable {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}

private lemma rate_eq (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (r : ℕ) (δ θ : ℝ) :
    P.rate r δ θ = fun t => rateAt P.q P.c P.n r P.w P.σ δ θ t.val := by
  funext t
  simp only [TorusRound.rate, rateAt, TorusRound.Q]
  congr!

private lemma mesh_eq (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (r : ℕ) (δ θ : ℝ) :
    meshMatrix slotIn (P.ma r) (P.mb r) (P.rate r δ θ) =
      roundMatrix P.q P.c P.n P.a P.b P.w P.σ δ θ r := by
  rw [rate_eq]
  rfl

private lemma eventually_unit (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (hc₀ : 0 ≤ c₀)
    {W β θ : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
    ∀ᶠ r : ℕ in atTop, ∀ t, 0 ≤ P.rate r (W * β / r) θ t ∧ P.rate r (W * β / r) θ t ≤ 1 := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (W * β)).eventually (eventually_le_nhds two_pos)
  exact h.mono fun r hr =>
    P.mesh_rate_mem hc₀ ⟨div_nonneg (mul_nonneg hW hβ) (Nat.cast_nonneg r), hr⟩ hθ r

private theorem represents_of_layout (P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀) (hc₀ : 0 ≤ c₀)
    {a₁ b₁ a₂ b₂ : ℕ → TorusSite (k + 1) L × Fin C.S_twice}
    (h : Layout P.q P.c P.n P.a P.b a₁ b₁ a₂ b₂ P.σ P.slot) (hL : Large C L) (hC : 0 < C.wSite)
    (hlist : BondList C L C.S_twice P.q a₁ b₁ P.w) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Represents P β θ := by
  have hz : Real.exp (-β * (-Real.log (1 - θ) / β)) = 1 - θ := by
    rw [show -β * (-Real.log (1 - θ) / β) = Real.log (1 - θ) by field_simp,
      Real.exp_log (sub_pos.mpr hθ1)]
  have hunit := eventually_unit P hc₀ hC.le hβ.le ⟨hθ.le, hθ1.le⟩
  have hw (j : ℕ) (hj : j < P.q) : 0 ≤ C.wSite * P.w j / 2 :=
    div_nonneg (mul_nonneg hC.le (P.pattern.nonneg j hj)) zero_le_two
  have hlim := @gibbs_tendsto _ _ _ _ _ _ _ _ _ _ _ _ _ _ h P.w θ P.mesh_turn_pos _ (siteWeight_self hL β) β _
    hβ.le hw (hlist.generator hL hC hβ) (hunit.mono fun r hr t => by
      have := hr t
      rwa [rate_eq] at this) (torusHamiltonian C L) (hamiltonian_eq hβ) _ hz
  unfold Represents
  dsimp only
  rw [realSlots_range]
  constructor
  · intro f
    have h1 := hlim (B := weightedSpin C.S_twice L 0 f * weightedSpin C.S_twice L 0 f)
      (actsAs_one' f) (by
        rw [show weightedSpin C.S_twice L 0 f = _ from complex_one f, ← complex_mul]
        congr!)
    refine h1.congr' ?_
    filter_upwards [hunit, eventually_gt_atTop 0] with r hr hr0
    have h3 := P.switches hr0 (C.wSite * β / r) θ
    rw [realSlots_range] at h3
    rw [← mesh_eq]
    refine (transverse_eq slotIn_injective (P.ma r) (P.mb r) (P.rate r (C.wSite * β / r) θ) hr hθ hθ1.le
      h3 (fun w => f w.1) rfl).trans ?_
    congr!
  · intro g ε hε
    have h1 := hlim (B := weightedSpin C.S_twice L 2 g * weightedSpin C.S_twice L 2 g)
      (actsAs_three g) (by
        rw [show weightedSpin C.S_twice L 2 g = _ from complex_three g, ← complex_mul]
        congr!)
    filter_upwards [hunit, h1.eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))] with r hr h3
    refine le_trans ?_ h3
    rw [← mesh_eq]
    refine le_of_eq_of_le ?_ (holes_le slotIn_injective (P.ma r) (P.mb r)
      (P.rate r (C.wSite * β / r) θ) hr (fun w => g w.1) rfl)
    congr!

end Representation

/-! ### The list of the layers -/

section Lists
open HeisenbergDyson.TorusProduct HeisenbergDyson.TorusBonds

variable {V : Type}

/-- The list `u₁` for `i < q`, then `u₂` for `c` steps, then `u₃`, then the constant `v₀`. -/
private def joined (q c n : ℕ) (u₁ u₂ : ℕ → V) (u₃ : Fin n → V) (v₀ : V) (i : ℕ) : V :=
  if i < q then u₁ i else if i < q + c then u₂ (i - q)
  else if h : i - (q + c) < n then u₃ ⟨i - (q + c), h⟩ else v₀

variable {q c n : ℕ} {u₁ u₂ : ℕ → V} {u₃ : Fin n → V} {v₀ : V}

private lemma joined_first {i : ℕ} (hi : i < q) : joined q c n u₁ u₂ u₃ v₀ i = u₁ i :=
  ite_eq_left hi

private lemma joined_second {i : ℕ} (hi : i < c) : joined q c n u₁ u₂ u₃ v₀ (q + i) = u₂ i := by
  rw [joined, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private lemma joined_third (i : Fin n) : joined q c n u₁ u₂ u₃ v₀ (q + c + i) = u₃ i := by
  rw [joined, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (by rw [Nat.add_sub_cancel_left]; exact i.isLt)]
  exact congrArg u₃ (Fin.ext (Nat.add_sub_cancel_left _ _))

private lemma joined_ne {u₁' u₂' : ℕ → V} {u₃' : Fin n → V} {v₀' : V} (h1 : ∀ i < q, u₁ i ≠ u₁' i)
    (h2 : ∀ i < c, u₂ i ≠ u₂' i) (h3 : ∀ i, u₃ i ≠ u₃' i) (h4 : v₀ ≠ v₀') (i : ℕ) :
    joined q c n u₁ u₂ u₃ v₀ i ≠ joined q c n u₁' u₂' u₃' v₀' i := by
  unfold joined
  split_ifs with h5 h6 h7
  exacts [h1 i h5, h2 _ (by omega), h3 _, h4]

variable {C : FiniteRangeCoupling (k + 1)} {L : ℕ} [NeZero L] {m₀ : ℕ} {c₀ w₀ : ℝ}

private lemma card_filter_mono {m : ℕ} {p r : ℕ → Prop} {ip : DecidablePred p} {ir : DecidablePred r}
    (h : ∀ j < m, p j → r j) :
    ((Finset.range m).filter p).card ≤ ((Finset.range m).filter r).card :=
  Finset.card_le_card fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨h1, h j (Finset.mem_range.mp h1) h2⟩

private theorem exists_round (hw₀ : ∀ u ∈ C.support, w₀ ≤ C.J u / C.wSite ∧ C.J u / C.wSite ≤ 1)
    (hpos : 0 < w₀) (hL : Large C L) {a₁ b₁ a₂ b₂ : ℕ → TorusSite (k + 1) L × Fin C.S_twice}
    {w σ : ℕ → ℝ} (hq : 0 < q) (hlist : BondList C L C.S_twice q a₁ b₁ w)
    (hseam : ∀ i < c, (a₂ i).1 = (b₂ i).1 ∧ a₂ i ≠ b₂ i ∧ (σ i = 0 ∨ c₀ ≤ σ i ∧ σ i ≤ 1 - c₀))
    (hfew : ∀ x, ((Finset.range c).filter fun i => (a₂ i).1 = x).card ≤ m₀)
    (slot : Fin n ≃ TorusSite (k + 1) L × Fin C.S_twice) :
    ∃ P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀, P.q = q ∧ P.c = c ∧ P.w = w ∧ P.σ = σ ∧
      ∃ hn : P.n = n, (∀ i, P.slot i = slot (Fin.cast hn i)) ∧
        (∀ i < q, P.a i = slotIn (a₁ i) ∧ P.b i = slotIn (b₁ i)) ∧
        ∀ i < c, P.a (q + i) = slotIn (a₂ i) ∧ P.b (q + i) = slotIn (b₂ i) := by
  let i₀ : Fin C.S_twice := ⟨0, C.hS_pos⟩
  let a : ℕ → TSlots (k + 1) L (Fin C.S_twice) := joined q c n (fun i => slotIn (a₁ i))
    (fun i => slotIn (a₂ i)) (fun i => ((slot i).1, Sum.inl (slot i).2)) (0, Sum.inl i₀)
  let b : ℕ → TSlots (k + 1) L (Fin C.S_twice) := joined q c n (fun i => slotIn (b₁ i))
    (fun i => slotIn (b₂ i)) (fun i => ((slot i).1, Sum.inr (slot i).2)) (0, Sum.inr i₀)
  have ha (i : ℕ) (hi : i < q) : a i = slotIn (a₁ i) := joined_first hi
  have hb (i : ℕ) (hi : i < q) : b i = slotIn (b₁ i) := joined_first hi
  have ha' (i : ℕ) (hi : i < c) : a (q + i) = slotIn (a₂ i) := joined_second hi
  have hb' (i : ℕ) (hi : i < c) : b (q + i) = slotIn (b₂ i) := joined_second hi
  have hinj := slotIn_injective (X := TorusSite (k + 1) L) (ℓ := C.S_twice)
  have hreal (v : TorusSite (k + 1) L × Fin C.S_twice) :
      slotIn v ∈ realSlots (k + 1) L (Fin C.S_twice) := ⟨v.2, rfl⟩
  have hne : ∀ j, a j ≠ b j := by
    refine joined_ne (fun i hi h => ?_) (fun i hi h => (hseam i hi).2.1 (hinj h)) (fun i h => ?_) ?_
    · obtain ⟨u, hu, h1, -⟩ := hlist.bond i hi
      refine hL.move_ne (a₁ i).1 hu ?_
      rw [← h1, hinj h]
    · exact Sum.inl_ne_inr (congrArg Prod.snd h)
    · exact fun h => Sum.inl_ne_inr (congrArg Prod.snd h)
  have hweight (j : ℕ) (hj : j < q) : w₀ ≤ w j ∧ w j ≤ 1 := by
    obtain ⟨u, hu, -, h2⟩ := hlist.bond j hj
    rw [h2]
    exact hw₀ u hu
  have honce (x : TorusSite (k + 1) L) (u : Fin (k + 1) → ℤ) (hu : u ∈ C.support)
      (β β' : Fin C.S_twice) : ∃! j, j < q ∧
        (a j = (x, Sum.inl β) ∧ b j = (move x u, Sum.inl β') ∨
          a j = (move x u, Sum.inl β') ∧ b j = (x, Sum.inl β)) := by
    have key (j : ℕ) : (j < q ∧ (a₁ j = (x, β) ∧ b₁ j = (move x u, β') ∨
        a₁ j = (move x u, β') ∧ b₁ j = (x, β))) ↔ j < q ∧
        (a j = (x, Sum.inl β) ∧ b j = (move x u, Sum.inl β') ∨
          a j = (move x u, Sum.inl β') ∧ b j = (x, Sum.inl β)) := by
      refine and_congr_right fun hj => ?_
      rw [ha j hj, hb j hj]
      have e (v : TorusSite (k + 1) L × Fin C.S_twice) (y : TorusSite (k + 1) L)
          (i : Fin C.S_twice) : slotIn v = (y, Sum.inl i) ↔ v = (y, i) :=
        (hinj.eq_iff (a := v) (b := (y, i)))
      rw [e, e, e, e]
    exact (existsUnique_congr key).mp (hlist.once x u hu β β')
  refine ⟨{
    a := a
    b := b
    w := w
    σ := σ
    q := q
    c := c
    n := n
    slot := slot
    q_pos := hq
    ne := hne
    pattern := {
      nonneg := fun j hj => hpos.le.trans (hweight j hj).1
      le_one := fun j hj => (hweight j hj).2
      ne := fun j _ => hne j
      real := fun j hj => by
        rw [ha j hj, hb j hj]
        exact ⟨hreal _, hreal _⟩
      bond := fun j hj => by
        obtain ⟨u, hu, h1, -⟩ := hlist.bond j hj
        rw [ha j hj, hb j hj]
        exact ⟨u, hu, h1⟩
      cover := fun x u hu β β' => by
        obtain ⟨j, ⟨hj, h1⟩, -⟩ := honce x u hu β β'
        exact ⟨j, hj, (hweight j hj).1, h1⟩
      degree := fun v => ?_ }
    weight := fun j hj => by
      obtain ⟨u, hu, h1, h2⟩ := hlist.bond j hj
      rw [ha j hj, hb j hj]
      exact ⟨u, hu, h1, h2⟩
    once := honce
    seam := fun i hi => by
      rw [ha' i hi, hb' i hi]
      exact ⟨(hseam i hi).1, hreal _, hreal _, (hseam i hi).2.2⟩
    few := fun x => by
      refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i hi => ?_)) (hfew x)
      rw [ha' i (Finset.mem_range.mp hi)]
      rfl
    switch := fun i => ⟨joined_third i, joined_third i⟩ },
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun i hi => ⟨ha i hi, hb i hi⟩,
    fun i hi => ⟨ha' i hi, hb' i hi⟩⟩
  rw [Fintype.card_fin]
  by_cases hv : ∃ i, v.2 = Sum.inl i
  · obtain ⟨i, hi⟩ := hv
    have hv : v = slotIn (v.1, i) := Prod.ext rfl hi
    refine (card_filter_mono fun j hj h => ?_).trans (hlist.degree (v.1, i))
    rw [ha j hj, hb j hj, hv] at h
    exact h.imp (fun h => hinj h) fun h => hinj h
  · refine (card_filter_mono (r := fun _ => False) (ir := fun _ => instDecidableFalse)
      fun j hj h => ?_).trans (by simp)
    rw [ha j hj, hb j hj] at h
    rcases h with h | h
    exacts [hv ⟨_, (congrArg Prod.snd h).symm⟩, hv ⟨_, (congrArg Prod.snd h).symm⟩]

end Lists

/-- **Every large torus has a round, and its meshes represent the Gibbs state.** -/
theorem exists_torusRound (C : FiniteRangeCoupling (k + 1)) :
    ∃ (m₀ : ℕ) (c₀ w₀ : ℝ), 0 < c₀ ∧ 0 < w₀ ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∃ P : TorusRound C L (Fin C.S_twice) m₀ c₀ w₀, ∀ β θ : ℝ, 0 < β → 0 < θ → θ < 1 →
        Represents P β θ := by
  obtain ⟨m₀, c₀, hc₀, hseam⟩ := TorusSeam.exists_seam C.S_twice C.hS_pos
  obtain ⟨hne, hC, w₀, hpos, hw₀⟩ := TorusBonds.exists_floor C (Nat.succ_pos k)
  refine ⟨m₀, c₀, w₀, hc₀, hpos, (TorusBonds.eventually_large C).mono fun L hL _ => ?_⟩
  obtain ⟨q, a₁, b₁, w, hq, hlist⟩ := TorusBonds.exists_list hL C.hS_pos hne
  obtain ⟨c, a₂, b₂, σ, h1, h2, h3⟩ := hseam (TorusSite (k + 1) L)
  obtain ⟨P, rfl, rfl, rfl, rfl, hn, -, h4, h5⟩ := exists_round hw₀ hpos hL hq hlist h1
    (fun x => le_of_eq_of_le (by congr!) (h2 x)) (Fintype.equivFin _).symm
  refine ⟨P, fun β θ hβ hθ hθ1 => represents_of_layout P hc₀.le
    ⟨h4, h5, fun i => P.switch i, h3⟩ hL hC hlist hβ hθ hθ1⟩

end HeisenbergDyson.Torus
