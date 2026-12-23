-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Short paths around few blocked sites

Let `A` be a finite symmetric set of steps that generates `ℤ^d`, `d ≥ 2`. If fewer than `2 d` sites
near `u` are blocked, then `u` is joined to every nearby free site by a path of steps in `A` that
avoids the blocked sites and stays near `u`, with one radius for all blocked sets.
-/

noncomputable section
open scoped Classical

namespace HeisenbergDyson.Paths

variable {d : ℕ}

/-- The sites at sup-distance at most `ρ` from `u`. -/
def Near (ρ : ℕ) (u w : Fin d → ℤ) : Prop := ∀ j, |w j - u j| ≤ ρ

/-- `u` and `v` are joined by steps in `A` through sites with the property `Q`. -/
def Joined (A : Finset (Fin d → ℤ)) (Q : (Fin d → ℤ) → Prop) (u v : Fin d → ℤ) : Prop :=
  ∃ (n : ℕ) (π : ℕ → Fin d → ℤ), π 0 = u ∧ π n = v ∧ (∀ i < n, π (i + 1) - π i ∈ A) ∧
    ∀ i ≤ n, Q (π i)

private theorem near_mono {r R : ℕ} {u w : Fin d → ℤ}
    (h : r ≤ R) (hw : Near r u w) : Near R u w := by
  intro j
  exact (hw j).trans (by exact_mod_cast h)

private theorem joined_refl {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u : Fin d → ℤ}
    (hu : Q u) : Joined A Q u u := by
  refine ⟨0, fun _ => u, rfl, rfl, ?_, ?_⟩
  · intro i hi
    omega
  · intro i hi
    exact hu

private theorem joined_mono {A : Finset (Fin d → ℤ)}
    {Q R : (Fin d → ℤ) → Prop} {u v : Fin d → ℤ}
    (h : Joined A Q u v) (hQR : ∀ w, Q w → R w) : Joined A R u v := by
  rcases h with ⟨n, p, h0, hn, hs, hp⟩
  exact ⟨n, p, h0, hn, hs, fun i hi => hQR _ (hp i hi)⟩

private theorem joined_step {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u v : Fin d → ℤ}
    (hu : Q u) (hv : Q v) (hstep : v - u ∈ A) : Joined A Q u v := by
  refine ⟨1, (fun i => if i = 0 then u else v), by simp, by simp, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using hstep
  · intro i hi
    by_cases hi0 : i = 0
    · simpa [hi0] using hu
    · simpa [hi0] using hv

private theorem joined_source {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u v : Fin d → ℤ}
    (h : Joined A Q u v) : Q u := by
  rcases h with ⟨n, p, h0, hn, hs, hp⟩
  simpa only [h0] using hp 0 (Nat.zero_le n)

private theorem joined_symm {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u v : Fin d → ℤ}
    (hsymm : ∀ a ∈ A, -a ∈ A) (h : Joined A Q u v) : Joined A Q v u := by
  rcases h with ⟨n, p, h0, hn, hs, hp⟩
  refine ⟨n, (fun i => p (n - i)), ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.sub_zero] using hn
  · simpa only [Nat.sub_self] using h0
  · intro i hi
    have hj : n - (i + 1) < n := by omega
    have heq : n - (i + 1) + 1 = n - i := by omega
    have hh := hs (n - (i + 1)) hj
    rw [heq] at hh
    simpa only [neg_sub] using hsymm _ hh
  · intro i hi
    exact hp (n - i) (Nat.sub_le n i)

private theorem joined_trans {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u v z : Fin d → ℤ}
    (huv : Joined A Q u v) (hvz : Joined A Q v z) : Joined A Q u z := by
  rcases huv with ⟨n, p, hp0, hpn, hps, hpQ⟩
  rcases hvz with ⟨m, q, hq0, hqm, hqs, hqQ⟩
  refine ⟨n + m, (fun i => if i ≤ n then p i else q (i - n)), ?_, ?_, ?_, ?_⟩
  · change (if 0 ≤ n then p 0 else q (0 - n)) = u
    rw [if_pos (Nat.zero_le n)]
    exact hp0
  · change (if n + m ≤ n then p (n + m) else q (n + m - n)) = z
    by_cases hm : m = 0
    · subst m
      simpa using hpn.trans (hq0.symm.trans hqm)
    · have hnm : ¬ n + m ≤ n := by omega
      have hsub : n + m - n = m := by omega
      rw [if_neg hnm, hsub]
      exact hqm
  · intro i hi
    change
      (if i + 1 ≤ n then p (i + 1) else q (i + 1 - n)) -
        (if i ≤ n then p i else q (i - n)) ∈ A
    by_cases hin : i < n
    · have hi0 : i ≤ n := by omega
      have hi1 : i + 1 ≤ n := by omega
      rw [if_pos hi1, if_pos hi0]
      exact hps i hin
    · by_cases hie : i = n
      · subst i
        have hi1 : ¬ n + 1 ≤ n := by omega
        have hsub : n + 1 - n = 1 := by omega
        rw [if_neg hi1, if_pos (le_refl n), hsub, hpn]
        have hh := hqs 0 (show 0 < m by omega)
        simpa only [Nat.zero_add, hq0] using hh
      · have hi0 : ¬ i ≤ n := by omega
        have hi1 : ¬ i + 1 ≤ n := by omega
        have hsub : i + 1 - n = (i - n) + 1 := by omega
        rw [if_neg hi1, if_neg hi0, hsub]
        exact hqs (i - n) (by omega)
  · intro i hi
    change Q (if i ≤ n then p i else q (i - n))
    by_cases hin : i ≤ n
    · rw [if_pos hin]
      exact hpQ i hin
    · rw [if_neg hin]
      exact hqQ (i - n) (by omega)

private theorem joined_translate {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u v : Fin d → ℤ}
    (t : Fin d → ℤ) (h : Joined A Q u v) :
    Joined A (fun w => Q (w - t)) (u + t) (v + t) := by
  rcases h with ⟨n, p, h0, hn, hs, hp⟩
  refine ⟨n, (fun i => p i + t), ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun x => x + t) h0
  · exact congrArg (fun x => x + t) hn
  · intro i hi
    change (p (i + 1) + t) - (p i + t) ∈ A
    have heq : (p (i + 1) + t) - (p i + t) = p (i + 1) - p i := by
      abel
    rw [heq]
    exact hs i hi
  · intro i hi
    change Q ((p i + t) - t)
    simpa using hp i hi

/-- Every finite collection of sites lies in a box about any prescribed center. -/
private theorem finset_near (S : Finset (Fin d → ℤ)) (c : Fin d → ℤ) :
    ∃ r : ℕ, ∀ w ∈ S, Near r c w := by
  classical
  let r : ℕ := ∑ w ∈ S, ∑ j : Fin d, (w j - c j).natAbs
  refine ⟨r, ?_⟩
  intro w hw j
  have hj : (w j - c j).natAbs ≤ ∑ k : Fin d, (w k - c k).natAbs :=
    Finset.single_le_sum
      (f := fun k : Fin d => (w k - c k).natAbs)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have hw' : (∑ k : Fin d, (w k - c k).natAbs) ≤ r := by
    dsimp only [r]
    exact Finset.single_le_sum
      (f := fun x : Fin d → ℤ => ∑ k : Fin d, (x k - c k).natAbs)
      (fun x _ => Nat.zero_le _) hw
  have hcast : ((w j - c j).natAbs : ℤ) ≤ (r : ℤ) := by
    exact_mod_cast (hj.trans hw')
  simpa only [Int.natCast_natAbs] using hcast

/-- A box contains only finitely many lattice sites. -/
private theorem near_finite (r : ℕ) (c : Fin d → ℤ) :
    {w | Near r c w}.Finite := by
  classical
  letI : ∀ j : Fin d,
      Fintype (Set.Icc (c j - (r : ℤ)) (c j + (r : ℤ))) :=
    fun j => (Set.finite_Icc _ _).fintype
  refine
    (Set.finite_range
      (fun p : (∀ j : Fin d, Set.Icc (c j - (r : ℤ)) (c j + (r : ℤ))) =>
        fun j => (p j : ℤ))).subset ?_
  intro w hw
  refine ⟨fun j => ⟨w j, ?_⟩, rfl⟩
  rcases abs_le.mp (hw j) with ⟨hlo, hhi⟩
  constructor <;> omega

/-- A given finite path has a finite box containing all its sites. -/
private theorem joined_bounded {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {u v : Fin d → ℤ}
    (c : Fin d → ℤ) (h : Joined A Q u v) :
    ∃ r : ℕ, Joined A (fun w => Q w ∧ Near r c w) u v := by
  classical
  rcases h with ⟨n, p, h0, hn, hs, hp⟩
  rcases finset_near ((Finset.range (n + 1)).image p) c with ⟨r, hr⟩
  refine ⟨r, n, p, h0, hn, hs, ?_⟩
  intro i hi
  refine ⟨hp i hi, hr _ ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

/-- Generation gives unrestricted paths from zero. -/
private theorem joined_free_zero (A : Finset (Fin d → ℤ))
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤)
    (e : Fin d → ℤ) : Joined A (fun _ => True) 0 e := by
  let H : AddSubgroup (Fin d → ℤ) :=
    { carrier := {a | Joined A (fun _ => True) 0 a}
      zero_mem' := by
        change Joined A (fun _ => True) 0 0
        exact joined_refl (Q := fun _ => True) trivial
      add_mem' := by
        intro a b ha hb
        change Joined A (fun _ => True) 0 a at ha
        change Joined A (fun _ => True) 0 b at hb
        change Joined A (fun _ => True) 0 (a + b)
        have hb' : Joined A (fun _ => True) a (a + b) := by
          simpa only [zero_add, add_comm b a] using joined_translate a hb
        exact joined_trans ha hb'
      neg_mem' := by
        intro a ha
        change Joined A (fun _ => True) 0 a at ha
        change Joined A (fun _ => True) 0 (-a)
        have hrev := joined_symm hsymm ha
        simpa only [add_neg_cancel, zero_add] using joined_translate (-a) hrev }
  have hAH : (A : Set (Fin d → ℤ)) ⊆ (H : Set (Fin d → ℤ)) := by
    intro a ha
    change Joined A (fun _ => True) 0 a
    exact joined_step trivial trivial (by simpa using ha)
  have hle : AddSubgroup.closure (A : Set (Fin d → ℤ)) ≤ H :=
    H.closure_le.mpr hAH
  have he : e ∈ AddSubgroup.closure (A : Set (Fin d → ℤ)) := by
    rw [hgen]
    trivial
  exact hle he

private theorem joined_free (A : Finset (Fin d → ℤ))
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤)
    (u v : Fin d → ℤ) : Joined A (fun _ => True) u v := by
  have h := joined_translate u (joined_free_zero A hsymm hgen (v - u))
  simpa only [zero_add, sub_add_cancel] using h

/-- A finite list of displacements admits free paths in a common box. -/
private theorem free_paths_common_box (A : Finset (Fin d → ℤ))
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤)
    (B : Finset (Fin d → ℤ)) :
    ∃ r : ℕ, ∀ e ∈ B, Joined A (Near r 0) 0 e := by
  classical
  have hex : ∀ e : Fin d → ℤ, ∃ r : ℕ, Joined A (Near r 0) 0 e := by
    intro e
    rcases joined_bounded (0 : Fin d → ℤ) (joined_free_zero A hsymm hgen e) with
      ⟨r, hr⟩
    exact ⟨r, joined_mono hr (fun w hw => hw.2)⟩
  choose r hr using hex
  refine ⟨B.sup r, ?_⟩
  intro e he
  have her : r e ≤ B.sup r := Finset.le_sup he
  exact joined_mono (hr e) (fun w hw => near_mono her hw)

/-- Translating a bounded free path sufficiently far makes it avoid a bounded blocked set. -/
private theorem joined_away_from_finset {A F : Finset (Fin d → ℤ)} {r M : ℕ}
    (hFM : ∀ x ∈ F, Near M 0 x) {e w : Fin d → ℤ}
    (hp : Joined A (Near r 0) 0 e) (j : Fin d)
    (hw : (M : ℤ) + (r : ℤ) < |w j|) :
    Joined A (fun x => x ∉ F) w (w + e) := by
  have ht : Joined A (fun x => Near r 0 (x - w)) w (w + e) := by
    simpa only [zero_add, add_comm e w] using joined_translate w hp
  apply joined_mono ht
  intro x hx hxF
  have hxj : |x j - w j| ≤ (r : ℤ) := by
    simpa using hx j
  have hFj : |x j| ≤ (M : ℤ) := by
    simpa using hFM x hxF j
  rcases abs_le.mp hxj with ⟨hxlo, hxhi⟩
  rcases abs_le.mp hFj with ⟨hFlo, hFhi⟩
  have hbound : |w j| ≤ (M : ℤ) + (r : ℤ) := by
    apply abs_le.mpr
    constructor <;> omega
  exact (not_le_of_gt hw) hbound

/-- Far enough from a finite blocked set, every requested displacement has an avoiding path. -/
private theorem far_steps (A : Finset (Fin d → ℤ))
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤)
    (B F : Finset (Fin d → ℤ)) :
    ∃ N : ℕ, ∀ w e : Fin d → ℤ, e ∈ B →
      (∃ j, (N : ℤ) < |w j|) → Joined A (fun x => x ∉ F) w (w + e) := by
  rcases free_paths_common_box A hsymm hgen B with ⟨r, hr⟩
  rcases finset_near F (0 : Fin d → ℤ) with ⟨M, hM⟩
  refine ⟨M + r, ?_⟩
  intro w e he hw
  rcases hw with ⟨j, hj⟩
  apply joined_away_from_finset hM (hr e he) j
  simpa only [Nat.cast_add] using hj

/-- Consecutive joins along an integer-indexed chain give joins from its origin. -/
private theorem joined_int_chain {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop}
    (hsymm : ∀ a ∈ A, -a ∈ A) (f : ℤ → Fin d → ℤ)
    (hstep : ∀ k, Joined A Q (f k) (f (k + 1))) (z : ℤ) :
    Joined A Q (f 0) (f z) := by
  have hzero : Q (f 0) := joined_source (hstep 0)
  have hpos : ∀ n : ℕ, Joined A Q (f 0) (f (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
        simpa only [Nat.cast_zero] using (joined_refl (A := A) hzero)
    | succ n ih =>
        simpa only [Nat.cast_succ] using joined_trans ih (hstep (n : ℤ))
  have hneg : ∀ n : ℕ, Joined A Q (f 0) (f (-(n : ℤ))) := by
    intro n
    induction n with
    | zero =>
        simpa only [Nat.cast_zero, neg_zero] using (joined_refl (A := A) hzero)
    | succ n ih =>
        have he : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
        have hh := joined_symm hsymm (hstep (-((n + 1 : ℕ) : ℤ)))
        rw [he] at hh
        exact joined_trans ih hh
  by_cases hz : 0 ≤ z
  · have he : (z.natAbs : ℤ) = z := by
      rw [Int.natCast_natAbs, abs_of_nonneg hz]
    simpa only [he] using hpos z.natAbs
  · have he : -(z.natAbs : ℤ) = z := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hz), neg_neg]
    simpa only [he] using hneg z.natAbs

/-- An unchanged far coordinate permits an arbitrary change in a different coordinate. -/
private theorem joined_change_coordinate {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {N : ℕ}
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hstep : ∀ (w : Fin d → ℤ) (i : Fin d),
      (∃ j, (N : ℤ) < |w j|) → Joined A Q w (w + Pi.single i (1 : ℤ)))
    (w : Fin d → ℤ) (i j : Fin d) (t : ℤ)
    (hji : j ≠ i) (hj : (N : ℤ) < |w j|) :
    Joined A Q w (Function.update w i t) := by
  let f : ℤ → Fin d → ℤ := fun k => Function.update w i (w i + k)
  have hs : ∀ k, Joined A Q (f k) (f (k + 1)) := by
    intro k
    have hfar : ∃ l, (N : ℤ) < |f k l| := by
      refine ⟨j, ?_⟩
      simpa [f, hji] using hj
    have hh := hstep (f k) i hfar
    have he : f k + Pi.single i (1 : ℤ) = f (k + 1) := by
      ext l
      by_cases hl : l = i
      · subst l
        simp [f, add_assoc]
      · simp [f, Pi.single_apply, hl, Ne.symm hl]
    rw [he] at hh
    exact hh
  have hh := joined_int_chain hsymm f hs (t - w i)
  have ht : w i + (t - w i) = t := by omega
  simpa [f, ht] using hh

/-- Change any finite collection of coordinates while retaining one far anchor coordinate. -/
private theorem joined_set_coordinates {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {N : ℕ}
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hstep : ∀ (w : Fin d → ℤ) (i : Fin d),
      (∃ j, (N : ℤ) < |w j|) → Joined A Q w (w + Pi.single i (1 : ℤ)))
    (w : Fin d → ℤ) (j : Fin d) (t : ℤ)
    (hj : (N : ℤ) < |w j|) :
    ∀ s : Finset (Fin d), j ∉ s →
      Joined A Q w (fun i => if i ∈ s then t else w i) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro _
      have hQ : Q w := joined_source (hstep w j ⟨j, hj⟩)
      simpa using (joined_refl (A := A) hQ)
  | @insert i s hi ih =>
      intro hjs
      have hji : j ≠ i := by
        intro h
        apply hjs
        simp [h]
      have hjs' : j ∉ s := by
        intro h
        exact hjs (Finset.mem_insert_of_mem h)
      have hp := ih hjs'
      let p : Fin d → ℤ := fun l => if l ∈ s then t else w l
      have hpj : (N : ℤ) < |p j| := by
        simpa [p, hjs'] using hj
      have hq := joined_change_coordinate hsymm hstep p i j t hji hpj
      have he :
          Function.update p i t = (fun l => if l ∈ insert i s then t else w l) := by
        ext l
        by_cases hl : l = i
        · subst l
          simp
        · simp [p, hl, Ne.symm hl]
      rw [he] at hq
      exact joined_trans hp hq

/-- The region outside a box joins to a common corner using its coordinate steps. -/
private theorem far_to_corner {A : Finset (Fin d → ℤ)}
    {Q : (Fin d → ℤ) → Prop} {N : ℕ}
    (hd : 2 ≤ d) (hsymm : ∀ a ∈ A, -a ∈ A)
    (hstep : ∀ (w : Fin d → ℤ) (i : Fin d),
      (∃ j, (N : ℤ) < |w j|) → Joined A Q w (w + Pi.single i (1 : ℤ)))
    {w : Fin d → ℤ} (hw : ∃ j, (N : ℤ) < |w j|) :
    Joined A Q w (fun _ => (N : ℤ) + 1) := by
  rcases hw with ⟨j, hj⟩
  let t : ℤ := (N : ℤ) + 1
  let s : Finset (Fin d) := Finset.univ.erase j
  let p : Fin d → ℤ := fun i => if i ∈ s then t else w i
  have hp : Joined A Q w p :=
    joined_set_coordinates hsymm hstep w j t hj s (by simp [s])
  obtain ⟨k, hkj⟩ : ∃ k : Fin d, k ≠ j := by
    by_cases hj0 : j.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
  have hk : k ∈ s := by
    simp [s, hkj]
  have hpk : (N : ℤ) < |p k| := by
    have ht : 0 ≤ t := by
      dsimp [t]
      omega
    simp only [p, if_pos hk]
    rw [abs_of_nonneg ht]
    dsimp [t]
    omega
  have hq := joined_change_coordinate hsymm hstep p j k t hkj hpk
  have he : Function.update p j t = (fun _ : Fin d => (N : ℤ) + 1) := by
    ext l
    by_cases hl : l = j
    · subst l
      simp [t]
    · have hlmem : l ∈ s := by
        simp [s, hl]
      simp [p, hl, Ne.symm hl, hlmem, t]
  rw [he] at hq
  exact joined_trans hp hq

/-- Initial segments of an unblocked generator ray are avoiding paths. -/
private theorem joined_nat_ray {A F : Finset (Fin d → ℤ)}
    {w a : Fin d → ℤ} (ha : a ∈ A)
    (hfree : ∀ n : ℕ, w + (n : ℤ) • a ∉ F) (n : ℕ) :
    Joined A (fun x => x ∉ F) w (w + (n : ℤ) • a) := by
  induction n with
  | zero =>
      have hw : w ∉ F := by
        simpa using hfree 0
      simpa only [Nat.cast_zero, zero_smul, add_zero] using
        (joined_refl (A := A) hw)
  | succ n ih =>
      apply joined_trans ih
      apply joined_step (hfree n) (hfree (n + 1))
      have he :
          (w + ((n + 1 : ℕ) : ℤ) • a) - (w + (n : ℤ) • a) = a := by
        rw [Nat.cast_succ, add_smul, one_smul]
        abel
      rwa [he]

/-- A nonzero unblocked generator ray reaches outside every prescribed box. -/
private theorem joined_ray_far {A F : Finset (Fin d → ℤ)}
    {w a : Fin d → ℤ} (ha : a ∈ A) (ha0 : a ≠ 0)
    (hfree : ∀ n : ℕ, w + (n : ℤ) • a ∉ F) (N : ℕ) :
    ∃ z, Joined A (fun x => x ∉ F) w z ∧ ∃ j, (N : ℤ) < |z j| := by
  have hex : ∃ j, a j ≠ 0 := by
    by_contra h
    push_neg at h
    apply ha0
    ext j
    exact h j
  rcases hex with ⟨j, hj⟩
  let n : ℕ := N + (w j).natAbs + 1
  refine ⟨w + (n : ℤ) • a, joined_nat_ray ha hfree n, j, ?_⟩
  have hn : 0 ≤ (n : ℤ) := by positivity
  have haj : (1 : ℤ) ≤ |a j| := by
    have hpos := abs_pos.mpr hj
    omega
  have hmul : (n : ℤ) ≤ (n : ℤ) * |a j| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left haj hn
  have htri := abs_add_le ((w + (n : ℤ) • a) j) (-w j)
  have he :
      (w + (n : ℤ) • a) j + -w j = (n : ℤ) * a j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg hn] at htri
  have hnlarge : (N : ℤ) + |w j| < (n : ℤ) := by
    simp only [n, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]
    omega
  omega

private theorem finset_card_le_blocked_box
    {B : Finset (Fin d → ℤ)} {F : Set (Fin d → ℤ)}
    {r : ℕ} {c : Fin d → ℤ}
    (hB : ∀ w ∈ B, Near r c w) (hBF : ∀ w ∈ B, w ∈ F) :
    B.card ≤ (F ∩ {w | Near r c w}).ncard := by
  have hsub : (B : Set (Fin d → ℤ)) ⊆ F ∩ {w | Near r c w} := by
    intro w hw
    exact ⟨hBF w hw, hB w hw⟩
  have hfin : (F ∩ {w | Near r c w}).Finite :=
    (near_finite r c).subset (fun _ hw => hw.2)
  have hle := Set.ncard_le_ncard hsub hfin
  simpa using hle

/--
Finite branching replaces compactness: whenever a chosen path hits a new blocked site,
add that site to the finite collection already known to be blocked.
-/
private theorem uniform_avoid_aux (A : Finset (Fin d → ℤ)) (k : ℕ)
    (u v : Fin d → ℤ)
    (hconn : ∀ B : Finset (Fin d → ℤ), B.card < k → u ∉ B → v ∉ B →
      Joined A (fun w => w ∉ B) u v) :
    ∀ n (B : Finset (Fin d → ℤ)), k ≤ B.card + n →
      ∃ r : ℕ, (∀ w ∈ B, Near r 0 w) ∧
        ∀ F : Set (Fin d → ℤ), (∀ w ∈ B, w ∈ F) → u ∉ F → v ∉ F →
          (F ∩ {w | Near r 0 w}).ncard < k →
          Joined A (fun w => w ∉ F ∧ Near r 0 w) u v := by
  intro n
  induction n with
  | zero =>
      intro B hk
      rcases finset_near B (0 : Fin d → ℤ) with ⟨r, hr⟩
      refine ⟨r, hr, ?_⟩
      intro F hBF hu hv hF
      have hle : B.card ≤ (F ∩ {w | Near r 0 w}).ncard :=
        finset_card_le_blocked_box hr hBF
      omega
  | succ n ih =>
      intro B hk
      rcases finset_near B (0 : Fin d → ℤ) with ⟨rB, hBnear⟩
      by_cases hlarge : k ≤ B.card
      · refine ⟨rB, hBnear, ?_⟩
        intro F hBF hu hv hF
        have hle : B.card ≤ (F ∩ {w | Near rB 0 w}).ncard :=
          finset_card_le_blocked_box hBnear hBF
        omega
      by_cases huB : u ∈ B
      · refine ⟨rB, hBnear, ?_⟩
        intro F hBF hu hv hF
        exact (hu (hBF u huB)).elim
      by_cases hvB : v ∈ B
      · refine ⟨rB, hBnear, ?_⟩
        intro F hBF hu hv hF
        exact (hv (hBF v hvB)).elim
      rcases hconn B (by omega) huB hvB with
        ⟨m, p, hp0, hpm, hstep, hpB⟩
      let S : Finset (Fin d → ℤ) := (Finset.range (m + 1)).image p
      have hpS : ∀ i ≤ m, p i ∈ S := by
        intro i hi
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      have hSB : ∀ x ∈ S, x ∉ B := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact hpB i (by
          have him := Finset.mem_range.mp hi
          omega)
      have hrec : ∀ x : {w // w ∈ S}, k ≤ (insert x.1 B).card + n := by
        intro x
        rw [Finset.card_insert_of_notMem (hSB x.1 x.2)]
        omega
      have hex := fun x : {w // w ∈ S} => ih (insert x.1 B) (hrec x)
      choose R hR using hex
      rcases finset_near (B ∪ S) (0 : Fin d → ℤ) with ⟨r0, hr0⟩
      let r : ℕ := max r0 (S.attach.sup R)
      have hr0r : r0 ≤ r := Nat.le_max_left _ _
      refine ⟨r, ?_, ?_⟩
      · intro w hw
        exact near_mono hr0r (hr0 w (Finset.mem_union.mpr (Or.inl hw)))
      · intro F hBF hu hv hF
        by_cases hall : ∀ x ∈ S, x ∉ F
        · refine ⟨m, p, hp0, hpm, hstep, ?_⟩
          intro i hi
          refine ⟨hall _ (hpS i hi), ?_⟩
          exact near_mono hr0r
            (hr0 _ (Finset.mem_union.mpr (Or.inr (hpS i hi))))
        · push_neg at hall
          rcases hall with ⟨x, hxS, hxF⟩
          let xS : {w // w ∈ S} := ⟨x, hxS⟩
          have hRx : R xS ≤ r :=
            (Finset.le_sup (show xS ∈ S.attach by simp)).trans
              (Nat.le_max_right _ _)
          have hsmall : (F ∩ {w | Near (R xS) 0 w}).ncard < k := by
            have hsub :
                F ∩ {w | Near (R xS) 0 w} ⊆ F ∩ {w | Near r 0 w} := by
              intro w hw
              exact ⟨hw.1, near_mono hRx hw.2⟩
            have hfin : (F ∩ {w | Near r 0 w}).Finite :=
              (near_finite r 0).subset (fun _ hw => hw.2)
            exact (Set.ncard_le_ncard hsub hfin).trans_lt hF
          have hBF' : ∀ w ∈ insert xS.1 B, w ∈ F := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hxF
            · exact hBF w hw
          have hp := (hR xS).2 F hBF' hu hv hsmall
          exact joined_mono hp (fun w hw => ⟨hw.1, near_mono hRx hw.2⟩)

open Submodule Module FiniteDimensional

/--
A generating family contains `d` nonzero generators on distinct rational lines.
The scalar uniqueness formulation is what the signed-ray counting argument needs.
-/
private theorem exists_separated_generators (A : Finset (Fin d → ℤ))
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) :
    ∃ a : Fin d → Fin d → ℤ,
      (∀ i, a i ∈ A) ∧
      (∀ i, a i ≠ 0) ∧
      ∀ (i j : Fin d) (m n : ℤ), m ≠ 0 → n ≠ 0 →
        m • a i = n • a j → i = j ∧ m = n := by
  classical
  let toQ : (Fin d → ℤ) →+ (Fin d → ℚ) :=
    { toFun := fun x j => (x j : ℚ)
      map_zero' := by
        ext j
        simp
      map_add' := by
        intro x y
        ext j
        simp }
  let S : Submodule ℚ (Fin d → ℚ) :=
    Submodule.span ℚ (toQ '' (A : Set (Fin d → ℤ)))
  have hle :
      AddSubgroup.closure (A : Set (Fin d → ℤ)) ≤
        S.toAddSubgroup.comap toQ :=
    (S.toAddSubgroup.comap toQ).closure_le.mpr (by
      intro x hx
      change toQ x ∈ S
      exact Submodule.subset_span ⟨x, hx, rfl⟩)
  have hmem : ∀ x : Fin d → ℤ, toQ x ∈ S := by
    intro x
    have hx : x ∈ AddSubgroup.closure (A : Set (Fin d → ℤ)) := by
      rw [hgen]
      trivial
    exact hle hx
  have htop : S = ⊤ := by
    apply top_unique
    intro x _
    have hx : (∑ j : Fin d, x j • toQ (Pi.single j (1 : ℤ))) = x := by
      ext k
      simp [toQ, Pi.single_apply, mul_ite, ite_mul]
    rw [← hx]
    exact S.sum_mem (fun j _ => S.smul_mem (x j) (hmem _))
  obtain ⟨s, hs, hspan, hli⟩ :=
    exists_linearIndependent ℚ (toQ '' (A : Set (Fin d → ℤ)))
  letI : Fintype s := hli.setFinite.fintype
  have hsTop : Submodule.span ℚ s = ⊤ := hspan.trans htop
  have hcard : Fintype.card s = d := by
    have hdim := finrank_span_eq_card hli
    have hrange : Set.range ((↑) : s → Fin d → ℚ) = s := by
      ext x
      simp
    rw [hrange, hsTop] at hdim
    simpa using hdim.symm
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ i : Fin d, ∃ a : Fin d → ℤ, a ∈ A ∧ toQ a = (e i).val := by
    intro i
    exact hs (e i).property
  choose a haA hae using hex
  refine ⟨a, haA, ?_, ?_⟩
  · intro i hai
    apply hli.ne_zero (e i)
    rw [← hae i, hai, map_zero]
  · intro i j m n hm hn heq
    have hq :
        (m : ℚ) • toQ (a i) = (n : ℚ) • toQ (a j) := by
      ext k
      have hk : m * a i k = n * a j k := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun heq k
      change (m : ℚ) * (a i k : ℚ) = (n : ℚ) * (a j k : ℚ)
      exact_mod_cast hk
    have hmQ : (m : ℚ) ≠ 0 := by
      exact_mod_cast hm
    rw [hae i, hae j] at hq
    have hij : i = j :=
      e.injective
        (hli.eq_of_smul_apply_eq_smul_apply
          (m : ℚ) (n : ℚ) (e i) (e j) hmQ hq)
    refine ⟨hij, ?_⟩
    subst j
    have hmnQ : (m : ℚ) = (n : ℚ) := hli.smul_left_injective (e i) hq
    exact_mod_cast hmnQ

/--
Among the positive and negative rays of an independent generating subfamily,
one ray misses all blocked sites.
-/
private theorem exists_unblocked_ray (hd : 2 ≤ d) (A : Finset (Fin d → ℤ))
    (hsymm : ∀ a ∈ A, -a ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤)
    (F : Finset (Fin d → ℤ)) (hF : F.card < 2 * d)
    {w : Fin d → ℤ} (hw : w ∉ F) :
    ∃ a ∈ A, a ≠ 0 ∧ ∀ n : ℕ, w + (n : ℤ) • a ∉ F := by
  classical
  obtain ⟨a, haA, ha0, hsep⟩ := exists_separated_generators A hgen
  by_contra hnone
  have hblocked : ∀ b ∈ A, b ≠ 0 →
      ∃ n : ℕ, w + (n : ℤ) • b ∈ F := by
    intro b hb hb0
    by_contra hnot
    apply hnone
    refine ⟨b, hb, hb0, ?_⟩
    intro n hnF
    exact hnot ⟨n, hnF⟩
  let b : (Fin d × Bool) → Fin d → ℤ :=
    fun s => if s.2 then a s.1 else -a s.1
  have hbA : ∀ s, b s ∈ A := by
    intro s
    dsimp only [b]
    split_ifs
    · exact haA s.1
    · exact hsymm _ (haA s.1)
  have hb0 : ∀ s, b s ≠ 0 := by
    intro s
    dsimp only [b]
    split_ifs
    · exact ha0 s.1
    · exact neg_ne_zero.mpr (ha0 s.1)
  choose n hn using
    (fun s : Fin d × Bool => hblocked (b s) (hbA s) (hb0 s))
  have hnpos : ∀ s, 0 < n s := by
    intro s
    by_contra hpos
    have hn0 : n s = 0 := by omega
    have hnF := hn s
    exact hw (by
      simpa only [hn0, Nat.cast_zero, zero_smul, add_zero] using hnF)
  let c : (Fin d × Bool) → ℤ :=
    fun s => if s.2 then (n s : ℤ) else -(n s : ℤ)
  have hnc : ∀ s, (n s : ℤ) • b s = c s • a s.1 := by
    intro s
    dsimp only [b, c]
    split_ifs
    · rfl
    · simp only [smul_neg, neg_smul]
  have hcnz : ∀ s, c s ≠ 0 := by
    intro s
    have hn0 : (n s : ℤ) ≠ 0 := by
      have hp := hnpos s
      omega
    dsimp only [c]
    split_ifs
    · exact hn0
    · exact neg_ne_zero.mpr hn0
  let f : (Fin d × Bool) → {x : Fin d → ℤ // x ∈ F} :=
    fun s => ⟨w + (n s : ℤ) • b s, hn s⟩
  have hf : Function.Injective f := by
    intro s t hst
    have he0 :
        w + (n s : ℤ) • b s = w + (n t : ℤ) • b t :=
      congrArg Subtype.val hst
    have he : c s • a s.1 = c t • a t.1 := by
      simpa only [hnc s, hnc t] using (add_left_cancel he0)
    have hst' := hsep s.1 t.1 (c s) (c t) (hcnz s) (hcnz t) he
    apply Prod.ext hst'.1
    have hns : (0 : ℤ) < (n s : ℤ) := by
      exact_mod_cast hnpos s
    have hnt : (0 : ℤ) < (n t : ℤ) := by
      exact_mod_cast hnpos t
    cases hs : s.2 <;> cases ht : t.2
    · rfl
    · have hcoeff : -(n s : ℤ) = (n t : ℤ) := by
        simpa [c, hs, ht] using hst'.2
      omega
    · have hcoeff : (n s : ℤ) = -(n t : ℤ) := by
        simpa [c, hs, ht] using hst'.2
      omega
    · rfl
  have hcard : 2 * d ≤ F.card := by
    simpa [Nat.mul_comm] using (Fintype.card_le_of_injective f hf)
  omega

/-- Fewer than `2 d` blocked sites do not disconnect the lattice. -/
theorem joined_of_few (hd : 2 ≤ d) (A : Finset (Fin d → ℤ)) (hsymm : ∀ v ∈ A, -v ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) (F : Finset (Fin d → ℤ))
    (hF : F.card < 2 * d) {u v : Fin d → ℤ} (hu : u ∉ F) (hv : v ∉ F) :
    Joined A (fun w => w ∉ F) u v := by
  classical
  let B : Finset (Fin d → ℤ) :=
    Finset.univ.image (fun i : Fin d => Pi.single i (1 : ℤ))
  obtain ⟨N, hN⟩ := far_steps A hsymm hgen B F
  have hstep : ∀ (w : Fin d → ℤ) (i : Fin d),
      (∃ j, (N : ℤ) < |w j|) →
        Joined A (fun x => x ∉ F) w (w + Pi.single i (1 : ℤ)) := by
    intro w i hw
    apply hN w (Pi.single i (1 : ℤ)) _ hw
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨a, ha, ha0, hfreea⟩ :=
    exists_unblocked_ray hd A hsymm hgen F hF hu
  obtain ⟨u', huu', huFar⟩ := joined_ray_far ha ha0 hfreea N
  obtain ⟨b, hb, hb0, hfreeb⟩ :=
    exists_unblocked_ray hd A hsymm hgen F hF hv
  obtain ⟨v', hvv', hvFar⟩ := joined_ray_far hb hb0 hfreeb N
  have huCorner := far_to_corner hd hsymm hstep huFar
  have hvCorner := far_to_corner hd hsymm hstep hvFar
  exact joined_trans (joined_trans huu' huCorner)
    (joined_symm hsymm (joined_trans hvv' hvCorner))

/-- **Short paths**, uniformly in the blocked set `F`. -/
theorem short_paths (hd : 2 ≤ d) (A : Finset (Fin d → ℤ)) (hsymm : ∀ v ∈ A, -v ∈ A)
    (hgen : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) (b₀ : ℕ) :
    ∃ ρ : ℕ, b₀ < ρ ∧ ∀ (F : Set (Fin d → ℤ)) (u v : Fin d → ℤ), u ∉ F → v ∉ F → Near b₀ u v →
      (F ∩ {w | Near ρ u w}).ncard < 2 * d → Joined A (fun w => w ∉ F ∧ Near ρ u w) u v := by
  classical
  have hex : ∀ z : Fin d → ℤ, ∃ r : ℕ,
      ∀ F : Set (Fin d → ℤ), (0 : Fin d → ℤ) ∉ F → z ∉ F →
        (F ∩ {w | Near r 0 w}).ncard < 2 * d →
        Joined A (fun w => w ∉ F ∧ Near r 0 w) 0 z := by
    intro z
    have hc : ∀ B : Finset (Fin d → ℤ), B.card < 2 * d →
        (0 : Fin d → ℤ) ∉ B → z ∉ B →
        Joined A (fun w => w ∉ B) 0 z := by
      intro B hB h0 hz
      exact joined_of_few hd A hsymm hgen B hB h0 hz
    obtain ⟨r, _, hr⟩ :=
      uniform_avoid_aux A (2 * d) 0 z hc (2 * d) ∅ (by simp)
    refine ⟨r, ?_⟩
    intro F h0 hz hcard
    exact hr F (by simp) h0 hz hcard
  choose R hR using hex
  let S : Finset (Fin d → ℤ) := (near_finite b₀ (0 : Fin d → ℤ)).toFinset
  let ρ : ℕ := max (b₀ + 1) (S.sup R)
  refine ⟨ρ, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self b₀) (Nat.le_max_left _ _)
  · intro F u v hu hv huv hF
    let z : Fin d → ℤ := v - u
    have hzNear : Near b₀ 0 z := by
      intro j
      simpa [z] using huv j
    have hzS : z ∈ S := by
      simpa [S] using hzNear
    have hrρ : R z ≤ ρ :=
      (Finset.le_sup hzS).trans (Nat.le_max_right _ _)
    let G : Set (Fin d → ℤ) := {w | w + u ∈ F}
    let H : Set (Fin d → ℤ) := G ∩ {w | Near (R z) 0 w}
    have hHfin : H.Finite :=
      (near_finite (R z) (0 : Fin d → ℤ)).subset (fun _ hw => hw.2)
    let T : Finset (Fin d → ℤ) := hHfin.toFinset
    have hT : (T : Set (Fin d → ℤ)) = H := by
      simp [T]
    have hmap :
        ((T.image (fun w => w + u) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆
          F ∩ {w | Near ρ u w} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      have hwH : w ∈ H := by
        have hw' : w ∈ (T : Set (Fin d → ℤ)) := hw
        rwa [hT] at hw'
      refine ⟨hwH.1, ?_⟩
      apply near_mono hrρ
      intro j
      simpa using hwH.2 j
    have hlocalFinite : (F ∩ {w | Near ρ u w}).Finite :=
      (near_finite ρ u).subset (fun _ hw => hw.2)
    have hcardT : T.card < 2 * d := by
      have hi := Set.ncard_le_ncard hmap hlocalFinite
      have himage : (T.image (fun w => w + u)).card = T.card :=
        Finset.card_image_of_injective T (fun a b h => add_right_cancel h)
      have hi' :
          (T.image (fun w => w + u)).card ≤
            (F ∩ {w | Near ρ u w}).ncard := by
        simpa only [Set.ncard_coe_finset] using hi
      rw [himage] at hi'
      exact hi'.trans_lt hF
    have hcardG : (G ∩ {w | Near (R z) 0 w}).ncard < 2 * d := by
      change H.ncard < 2 * d
      rw [← hT]
      simpa using hcardT
    have hzero : (0 : Fin d → ℤ) ∉ G := by
      simpa [G] using hu
    have hz : z ∉ G := by
      simpa [G, z] using hv
    have hp := hR z G hzero hz hcardG
    have hp' :
        Joined A (fun w => w - u ∉ G ∧ Near (R z) 0 (w - u)) u v := by
      simpa only [zero_add, z, sub_add_cancel] using joined_translate u hp
    apply joined_mono hp'
    intro w hw
    refine ⟨?_, near_mono hrρ ?_⟩
    · simpa [G] using hw.1
    · intro j
      simpa using hw.2 j

end HeisenbergDyson.Paths
