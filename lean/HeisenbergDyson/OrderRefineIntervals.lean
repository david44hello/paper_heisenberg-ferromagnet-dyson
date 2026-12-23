-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergDyson.TorusCells

@[expose] public section

/-!
# Nested partitions of the torus into boxes

The torus is a partition with one cell. The cells of a partition with the scale `R` are cut into cells
with a scale `r ≤ R / 2`: every side is cut into intervals with lengths between `r` and `2 r`.
-/

noncomputable section
open scoped Classical BigOperators
open HeisenbergFerromagnet
open HeisenbergDyson.Holes (box)

namespace HeisenbergDyson.Torus.Cells

private lemma mem_box0 {d : ℕ} (lo hi : Fin d → ℤ) (u : Fin d → ℤ) :
    u ∈ box lo hi 0 ↔ ∀ j, lo j ≤ u j ∧ u j ≤ hi j := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

/-- **An interval of length at least `r` is cut into intervals with lengths between `r` and `2 r`.** -/
private lemma cut_interval {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : ∀ lo hi : ℤ, hi - lo ≤ n →
    (r : ℤ) ≤ hi - lo + 1 → ∃ (q : ℕ) (a b : Fin q → ℤ),
      (∀ m, (r : ℤ) ≤ b m - a m + 1 ∧ b m - a m + 1 ≤ 2 * r ∧ lo ≤ a m ∧ b m ≤ hi) ∧
        ∀ z, lo ≤ z → z ≤ hi → ∃! m, a m ≤ z ∧ z ≤ b m := by
  induction n with
  | zero =>
    intro lo hi h1 h2
    refine ⟨1, fun _ => lo, fun _ => hi, fun _ => ⟨h2, ?_, le_rfl, le_rfl⟩, fun z h3 h4 =>
      ⟨0, ⟨h3, h4⟩, fun m _ => Subsingleton.elim _ _⟩⟩
    push_cast at h1
    dsimp only
    omega
  | succ n ih =>
    intro lo hi h1 h2
    by_cases h : hi - lo + 1 ≤ 2 * r
    · exact ⟨1, fun _ => lo, fun _ => hi, fun _ => ⟨h2, h, le_rfl, le_rfl⟩, fun z h3 h4 =>
        ⟨0, ⟨h3, h4⟩, fun m _ => Subsingleton.elim _ _⟩⟩
    · push_cast at h1
      obtain ⟨q, a, b, hab, hz⟩ := ih (lo + r) hi (by omega) (by omega)
      refine ⟨q + 1, Fin.cons lo a, Fin.cons (lo + r - 1) b, fun m => ?_, fun z h3 h4 => ?_⟩
      · refine Fin.cases ?_ (fun m => ?_) m
        · simp only [Fin.cons_zero]
          omega
        · simp only [Fin.cons_succ]
          have := hab m
          omega
      · by_cases h5 : z ≤ lo + r - 1
        · refine ⟨0, by simp only [Fin.cons_zero]; exact ⟨h3, h5⟩, fun m => ?_⟩
          refine Fin.cases (fun _ => rfl) (fun m hm => ?_) m
          simp only [Fin.cons_succ] at hm
          have := hab m
          omega
        · obtain ⟨m, hm, hu⟩ := hz z (by omega) h4
          refine ⟨m.succ, by simpa only [Fin.cons_succ] using hm, fun m' => ?_⟩
          refine Fin.cases (fun hm' => ?_) (fun m' hm' => ?_) m'
          · simp only [Fin.cons_zero] at hm'
            omega
          · simp only [Fin.cons_succ] at hm'
            rw [hu m' hm']

variable {d L R : ℕ}

theorem mem_sites (P : Cells d L R) (c : Fin P.card) (x : TorusSite d L) :
    x ∈ P.sites c ↔ ∃ z ∈ box (P.lo c) (P.hi c) 0, move 0 z = x := by
  rw [sites, Finset.mem_image]

/-- The cell of a site. -/
theorem exists_cell (P : Cells d L R) :
    ∃ g : TorusSite d L → Fin P.card, ∀ x c, x ∈ P.sites c ↔ g x = c := by
  choose p hp hu using P.cover
  refine ⟨fun x => (p x).1, fun x c => ?_⟩
  rw [mem_sites]
  constructor
  · rintro ⟨z, hz, hx⟩
    exact (congrArg Prod.fst (hu x (c, z) ⟨hz, hx⟩)).symm
  · rintro rfl
    exact ⟨(p x).2, (hp x).1, (hp x).2⟩

/-- **The torus is a partition with one cell.** -/
theorem exists_whole (d L : ℕ) [NeZero L] :
    ∃ P : Cells d L L, P.card = 1 ∧ ∀ c, P.sites c = Finset.univ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hx (x : TorusSite d L) : (fun j => ((x j).val : ℤ)) ∈ box (0 : Fin d → ℤ) (fun _ => (L : ℤ) - 1) 0 ∧
      move 0 (fun j => ((x j).val : ℤ)) = x := by
    refine ⟨(mem_box0 _ _ _).2 fun j => ?_, ?_⟩
    · have := ZMod.val_lt (x j)
      simp only [Pi.zero_apply]
      omega
    · funext j
      simp [move]
  refine ⟨⟨1, fun _ => 0, fun _ _ => (L : ℤ) - 1, fun _ _ => ?_, fun x => ?_⟩, rfl, fun c => ?_⟩
  · simp only [Pi.zero_apply]
    omega
  · refine ⟨(0, fun j => ((x j).val : ℤ)), hx x, ?_⟩
    rintro ⟨c, z⟩ ⟨hz, rfl⟩
    refine Prod.ext (Subsingleton.elim _ _) (funext fun j => ?_)
    have h1 := (mem_box0 _ _ _).1 hz j
    simp only [Pi.zero_apply] at h1
    have h2 : ((move (0 : TorusSite d L) z j).val : ℤ) = z j := by
      simp only [move, Pi.zero_apply, zero_add]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h1.1 (by omega)]
    exact h2.symm
  · ext x
    simp only [Finset.mem_univ, iff_true]
    exact (mem_sites _ _ _).2 ⟨_, hx x⟩

/-- A partition whose cells are indexed by any finite type. -/
private lemma exists_of_index {I : Type} [Fintype I] (lo hi : I → Fin d → ℤ)
    (hside : ∀ t j, lo t j ≤ hi t j ∧ (R : ℤ) ≤ 2 * (hi t j - lo t j + 1) ∧
      hi t j - lo t j + 1 ≤ 4 * R)
    (hcover : ∀ x : TorusSite d L, ∃! p : I × (Fin d → ℤ),
      p.2 ∈ box (lo p.1) (hi p.1) 0 ∧ move 0 p.2 = x) :
    ∃ (Q : Cells d L R) (e : Fin Q.card → I), ∀ n, Q.lo n = lo (e n) ∧ Q.hi n = hi (e n) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨⟨_, fun n => lo (e n), fun n => hi (e n), fun n => hside (e n), fun x => ?_⟩, e,
    fun n => ⟨rfl, rfl⟩⟩
  obtain ⟨⟨t, z⟩, ⟨hz, hx⟩, hu⟩ := hcover x
  refine ⟨(e.symm t, z), ⟨?_, hx⟩, ?_⟩
  · dsimp only
    rw [Equiv.apply_symm_apply]
    exact hz
  · rintro ⟨n, z'⟩ ⟨hz', hx'⟩
    have h := hu (e n, z') ⟨hz', hx'⟩
    rw [Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    exact ⟨(Equiv.eq_symm_apply e).2 h.1, h.2⟩

/-- The pieces of the sides of all cells. -/
private lemma exists_pieces (P : Cells d L R) {r : ℕ} (hr : 1 ≤ r) (h : 2 * r ≤ R) :
    ∃ (q : Fin P.card → Fin d → ℕ) (a b : ∀ c j, Fin (q c j) → ℤ),
      (∀ c j m, (r : ℤ) ≤ b c j m - a c j m + 1 ∧ b c j m - a c j m + 1 ≤ 2 * r ∧
        P.lo c j ≤ a c j m ∧ b c j m ≤ P.hi c j) ∧
      ∀ c j z, P.lo c j ≤ z → z ≤ P.hi c j → ∃! m, a c j m ≤ z ∧ z ≤ b c j m := by
  have hcut (c : Fin P.card) (j : Fin d) := cut_interval hr (P.hi c j - P.lo c j).toNat
    (P.lo c j) (P.hi c j) (by have := P.side c j; omega) (by have := P.side c j; omega)
  choose q a b hab hz using hcut
  exact ⟨q, a, b, hab, hz⟩

/-- The products of the pieces cover every site once. -/
private lemma pieces_cover (P : Cells d L R) {q : Fin P.card → Fin d → ℕ}
    {a b : ∀ c j, Fin (q c j) → ℤ}
    (hab : ∀ c j m, P.lo c j ≤ a c j m ∧ b c j m ≤ P.hi c j)
    (hz : ∀ c j z, P.lo c j ≤ z → z ≤ P.hi c j → ∃! m, a c j m ≤ z ∧ z ≤ b c j m)
    (x : TorusSite d L) : ∃! p : (Σ c, ∀ j, Fin (q c j)) × (Fin d → ℤ),
      p.2 ∈ box (fun j => a p.1.1 j (p.1.2 j)) (fun j => b p.1.1 j (p.1.2 j)) 0 ∧
        move 0 p.2 = x := by
  obtain ⟨⟨c, z⟩, ⟨hz1, hx⟩, hu⟩ := P.cover x
  have hz2 := (mem_box0 _ _ _).1 hz1
  choose m hm hmu using fun j => hz c j (z j) (hz2 j).1 (hz2 j).2
  refine ⟨(⟨c, m⟩, z), ⟨(mem_box0 _ _ _).2 fun j => hm j, hx⟩, ?_⟩
  rintro ⟨⟨c', m'⟩, z'⟩ ⟨hz', hx'⟩
  have h5 := (mem_box0 _ _ _).1 hz'
  have h4 := hu (c', z') ⟨(mem_box0 _ _ _).2 fun j =>
    ⟨(hab c' j (m' j)).1.trans (h5 j).1, (h5 j).2.trans (hab c' j (m' j)).2⟩, hx'⟩
  rw [Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  have h6 : m' = m := funext fun j => hmu j (m' j) (h5 j)
  rw [h6]

/-- **The cells of a partition are cut into cells of a smaller scale.** -/
theorem exists_sub (P : Cells d L R) {r : ℕ} (hr : 1 ≤ r) (h : 2 * r ≤ R) :
    ∃ (Q : Cells d L r) (π : Fin Q.card → Fin P.card), ∀ c, Q.sites c ⊆ P.sites (π c) := by
  obtain ⟨q, a, b, hab, hz⟩ := exists_pieces P hr h
  obtain ⟨Q, e, hQ⟩ := exists_of_index (L := L) (R := r)
    (fun (t : Σ c, ∀ j, Fin (q c j)) j => a t.1 j (t.2 j)) (fun t j => b t.1 j (t.2 j))
    (fun t j => by have := hab t.1 j (t.2 j); omega)
    (pieces_cover P (fun c j m => (hab c j m).2.2) hz)
  refine ⟨Q, fun n => (e n).1, fun n x hx => ?_⟩
  obtain ⟨z, hzn, hx⟩ := (mem_sites _ _ _).1 hx
  rw [(hQ n).1, (hQ n).2, mem_box0] at hzn
  refine (mem_sites _ _ _).2 ⟨z, (mem_box0 _ _ _).2 fun j => ?_, hx⟩
  have h1 := hab (e n).1 j ((e n).2 j)
  exact ⟨h1.2.2.1.trans (hzn j).1, (hzn j).2.trans h1.2.2.2⟩

end HeisenbergDyson.Torus.Cells
