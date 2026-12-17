-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HeisenbergFerromagnet.Core.Basic

@[expose] public section

namespace HeisenbergFerromagnet

open scoped BigOperators Topology ENNReal Matrix Classical
open MeasureTheory Filter

/-!
# Formalized Theorem Statements (`Challenge.lean`)

This file states the ten target theorems for the formalization of
*Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets*:
`nv_coupling_and_model_witnesses` and `t01`–`t09`.
-/

/-- Non-vacuity witness (`nv`): joint consistency witness on the shared 3D nearest-neighbor
spin-`1/2` coupling `nn3D 1` (together with `cornerCounterexample3D`), showing simultaneous
inhabitance of each typed bridge interface (`DampedCapacityInputs`, `ThermodynamicLeeYangModel`,
`SphericalKMSModel`, and `FiniteExposureData`) over a nonempty parameter regime. This is an
abstract consistency witness proving non-vacuity of the bridge interfaces, not agreement across
distinct bridge data or realization by an infinite-volume quantum Gibbs KMS model. -/
theorem nv_coupling_and_model_witnesses :
    let C := nn3D 1 (Nat.zero_lt_succ 0)
    Nonempty (DampedCapacityInputs 3 C) ∧
    Nonempty (ThermodynamicLeeYangModel 3 C) ∧
    Nonempty (SphericalKMSModel 3 C) ∧
    Nonempty (FiniteExposureData (Fin 2) 0 Unit) ∧
    cornerCounterexample3D.support.card = 6 := by
  sorry

/-- Target 01 (Unconditional; Section 1.1 & eq. (7.18)):
(1) Positive definiteness of the spin-stiffness matrix `D_{S,J}`, positivity of `det D_{S,J}`,
    `κ_{S,J}`, and `γ_{S,J}`, strict vanishing of `ε_{S,J}(k)` on `[-π, π]^d` only at `k = 0`,
    uniform quadratic coercivity `ε_{S,J}(k) ≥ c₁ ‖k‖²` on `[-π, π]^d`, and the quartic
    Taylor expansion `ε_{S,J}(k) = kᵀ D_{S,J} k - Q(k) + O(‖k‖⁶)` for every
    `FiniteRangeCoupling d` (`d ≥ 3`);
(2) Exact three-dimensional nearest-neighbor specialization (`e₀ = -3S²`, `D = S I₃`,
    `det D = S³`, `κ = (8 π^{3/2} S^{3/2})⁻¹`, `γ = 3/(16 S)`, and Dyson's exact
    `T^{7/2}` prefactor `κ γ = 3/(128 π^{3/2} S^{5/2})`). -/
theorem t01_dispersion_stiffness_and_3d_dyson_constants :
    (∀ (d : ℕ) (C : FiniteRangeCoupling d),
      C.stiffnessMatrix.PosDef ∧
      0 < C.stiffnessMatrix.det ∧
      0 < C.kappa ∧
      0 < C.quarticConst ∧
      (∀ k : Fin d → ℝ, 0 ≤ C.dispersion k) ∧
      (∀ k ∈ brillouinZone d, C.dispersion k = 0 ↔ k = 0) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k ∈ brillouinZone d,
        c₁ * ∑ j : Fin d, (k j) ^ 2 ≤ C.dispersion k) ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : Fin d → ℝ,
        |C.dispersion k - (dotProduct k (C.stiffnessMatrix.mulVec k) - C.quarticForm k)| ≤
          C₀ * (∑ j : Fin d, (k j) ^ 2) ^ 3)) ∧
    (∀ (S_twice : ℕ) (hS : 0 < S_twice),
      let C := nn3D S_twice hS
      C.e₀ = -3 * C.spin ^ 2 ∧
      C.stiffnessMatrix = C.spin • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      C.stiffnessMatrix.det = C.spin ^ 3 ∧
      C.kappa = (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ))⁻¹ ∧
      C.quarticConst = 3 / (16 * C.spin) ∧
      C.kappa * C.quarticConst =
        3 / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ))) := by
  sorry

/-- Target 02 (Unconditional algebraic/matrix core of Theorem 2.1 & Corollary 2.3):
(1) Step 1 Bernoulli-pin Fubini identities (eqs. (2.13)–(2.14)) for cycle-constant colorings;
(2) Step 3 pointwise nilpotent/cycle determinant identity `det(I - R_K Π) = 1_{every cycle hits K}`
    for every permutation `π` on a finite hole set, plus the exterior-moment linearity bridge
    from eq. (2.18) (`E[∧^k M] = ∧^k U`) to eq. (2.17) (`E[det(I - R_J M)] = det(I - R_J U)`);
(3) Step 4 row-multilinearity over i.i.d. `Bernoulli(z)` avoidance indicators on `B` and Schur
    complement strictly for `0 < z < 1` (eqs. (2.19)–(2.22), Neumann series for
    `(I - z U_{BB})⁻¹`, positivity of `det(I - z U_{BB})`), together with monotonicity and
    the `z ↑ 1` limit `q₁ = lim_{z ↑ 1} q_z` (eq. (2.10));
(4) Finite-pin exposure mixture identity `d = r_z / (1 + r_z)` with `r_z = ∑_a ν_a q_z(a)` and
    exact cancellation of `Z_P` for any `FiniteExposureData` with `W_up > 0` (eqs. (2.11),
    (2.23)–(2.25); explicitly distinguished from the all-time dense-cut boundary limit);
(5) Corollary 2.3 convex-mixture transfer of uniform nonnegative obstacle bounds. -/
theorem t02_exact_field_identity_bernoulli_schur :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (i : V) (D : Finset V)
      (z : ℝ), i ∉ D → 0 ≤ z → z ≤ 1 →
      ∀ (cyc : V → Finset V),
        (∀ x, x ∈ cyc x) →
        (∀ x y, y ∈ cyc x → cyc y = cyc x) →
        let colorings : Finset (V → Bool) :=
          Finset.univ.filter fun σ =>
            (∀ x y, y ∈ cyc x → σ y = σ x) ∧ (∀ x ∈ D, σ x = true)
        let downCount (σ : V → Bool) : ℕ :=
          (Finset.univ.filter fun x => σ x = false).card
        let W_up : ℝ := ∑ σ ∈ colorings.filter (fun σ => σ i = true), z ^ (downCount σ)
        let W_down : ℝ := ∑ σ ∈ colorings.filter (fun σ => σ i = false), z ^ (downCount σ)
        let Z_P (F : Finset {x : V // x ≠ i}) : ℝ :=
          ((colorings.filter fun σ =>
            σ i = true ∧ ∀ x ∈ F, σ x.1 = true).card : ℝ)
        let freeDown (F : Finset {x : V // x ≠ i}) : ℝ :=
          ((colorings.filter fun σ =>
            σ i = false ∧ ∀ x ∈ F, σ x.1 = true).card : ℝ)
        W_up = ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * Z_P F ∧
        W_down = z * ∑ F : Finset {x : V // x ≠ i}, bernoulliPinProb z F * freeDown F) ∧
    (∀ (H : Type) [Fintype H] [DecidableEq H] (π : Equiv.Perm H) (K : Finset H),
      ((1 : Matrix H H ℝ) -
        diagKill K * Matrix.of (fun x y : H => if x = π y then (1 : ℝ) else 0)).det =
        if (∀ x : H, ∃ m : ℕ, π^[m] x ∈ K) then 1 else 0) ∧
    (∀ (H : Type) [Fintype H] [DecidableEq H] (Ω : Type) [Fintype Ω]
      (p : Ω → ℝ) (M : Ω → Matrix H H ℝ) (U : Matrix H H ℝ) (J : Finset H),
      (∑ ω, p ω = 1) →
      (∀ (S : Finset H),
        ∑ ω, p ω * ((M ω).submatrix (fun x : S => x.1) (fun x : S => x.1)).det =
          (U.submatrix (fun x : S => x.1) (fun x : S => x.1)).det) →
      ∑ ω, p ω * ((1 : Matrix H H ℝ) - diagKill J * M ω).det =
        ((1 : Matrix H H ℝ) - diagKill J * U).det) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B]
      (U : Matrix (Option B) (Option B) ℝ),
      IsDoublySubstochastic U →
      (∀ z : ℝ, 0 < z → z < 1 →
        let U_BB : Matrix B B ℝ := U.submatrix some some
        0 < ((1 : Matrix B B ℝ) - z • U_BB).det ∧
        IsUnit ((1 : Matrix B B ℝ) - z • U_BB).det ∧
        HasSum (fun m : ℕ => z ^ m • U_BB ^ m) ((1 : Matrix B B ℝ) - z • U_BB)⁻¹ ∧
        (∑ F : Finset B, bernoulliPinProb z F *
          ((1 : Matrix (Option B) (Option B) ℝ) -
            diagKill (insert none (F.image some)) * U).det =
          ((1 : Matrix B B ℝ) - z • U_BB).det) ∧
        (z * ∑ F : Finset B, bernoulliPinProb z F *
          (((1 : Matrix (Option B) (Option B) ℝ) -
              diagKill (insert none (F.image some)) * U).det -
           ((1 : Matrix (Option B) (Option B) ℝ) -
              diagKill (F.image some) * U).det) =
          ((1 : Matrix B B ℝ) - z • U_BB).det * schurReturn U z) ∧
        0 ≤ schurReturn U z ∧ schurReturn U z ≤ z) ∧
      MonotoneOn (schurReturn U) (Set.Ico 0 1) ∧
      (∃ q₁ : ℝ, 0 ≤ q₁ ∧ q₁ ≤ 1 ∧ Tendsto (schurReturn U) (𝓝[<] 1) (nhds q₁))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (i : V)
      (Branch : Type) [Fintype Branch] (E : FiniteExposureData V i Branch),
      let ν (a : Branch) : ℝ :=
        (E.baseWeight a * E.z ^ (E.A_exp a).card *
          ((1 : Matrix _ _ ℝ) - E.z • (E.U a).submatrix some some).det) / E.W_up
      let r_z : ℝ := ∑ a : Branch, ν a * schurReturn (E.U a) E.z
      (∀ a, 0 ≤ ν a) ∧
      (∑ a, ν a = 1) ∧
      E.W_down / E.W_up = r_z ∧
      0 ≤ r_z ∧
      E.W_down / (E.W_up + E.W_down) = r_z / (1 + r_z)) ∧
    (∀ (ι : Type) [Fintype ι] (Ω : Type) [MeasurableSpace Ω]
      (w : ι → ℝ) (μ : ι → Measure Ω) (Φ : Ω → ℝ) (ε : ℝ),
      (∀ F, 0 ≤ w F) → (∑ F, w F = 1) →
      (∀ F, ∫ a, Φ a ∂(μ F) ≤ ε) →
      ∑ F, w F * ∫ a, Φ a ∂(μ F) ≤ ε) := by
  sorry

/-- Target 03 (Unconditional capacity/contraction/Duhamel/exponent engines + PROVED GIVEN
Theorem 6.4):
(1) Lemma 6.1 exact energy contraction transfer `e₁(y) ≤ 2 e_z(y)` for every doubly
    substochastic `U` and `z ∈ [0, 1]`, plus weighted flow pairing (eq. (6.2));
(2) Lemma 4.4 damped nonreversible capacity comparison identities (4.18) and quadratic bound
    (4.19) with `U^*` in the hitting equation, both residual signs `μ_±^{(z)}`, vanishing on
    `D₀`, and `‖w‖_∞ ≤ 2`;
(3) Lemma 4.3 discrete two-source Duhamel factorization with strict chronological order `j < k`
    (eq. (4.17));
(4) Proposition 3.1 coset-sum Hölder Nash aggregation (eq. (3.6)), all-dimension `d ≥ 3`
    exponent inequalities, and the 1-Lipschitz transfer (eq. (6.19));
(5) [PROVED GIVEN `DampedCapacityInputs d C`] Theorem 6.4 uniform pointwise comparison
    `|r_z - (1 - c_z)| ≤ C z β^{-(d+2)/2 - σ}` and `|d_{D₀,z}(i) - v_z(i)| ≤ C z β^{-(d+2)/2 - σ}`
    in the deep interior `B_{50 κ_B R_*}(x) ⊆ Λ_N°`. -/
theorem t03_nonreversible_capacity_contraction_and_pointwise_comparison :
    (∀ (α : Type) [Fintype α] (U : Matrix α α ℝ) (z : ℝ) (y : α → ℝ),
      IsDoublySubstochastic U → 0 ≤ z → z ≤ 1 →
      0 ≤ dampedEnergy U z y ∧ dampedEnergy U 1 y ≤ 2 * dampedEnergy U z y) ∧
    (∀ (V E : Type) [Fintype E] (src dst : E → V) (c F : E → ℝ) (Y : V → ℝ) (c_min : ℝ),
      0 < c_min → (∀ e, c_min ≤ c e) →
      |∑ e : E, F e * (Y (src e) - Y (dst e))| ≤
        Real.sqrt (c_min⁻¹ * (∑ e : E, (F e) ^ 2) *
          (∑ e : E, c e * (Y (src e) - Y (dst e)) ^ 2))) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (i : α) (D₀ : Finset α)
      (U : Matrix α α ℝ) (z q_z c_z X_z ε_z : ℝ) (f_z h_star : α → ℝ),
      i ∉ D₀ → IsDoublySubstochastic U → 0 ≤ z → z ≤ 1 →
      (∀ x ∈ D₀, ∀ y, U x y = 0 ∧ U y x = 0) →
      f_z i = 1 → h_star i = 1 →
      (∀ x ∈ D₀, f_z x = 0 ∧ h_star x = 0) →
      (∀ x, 0 ≤ f_z x ∧ f_z x ≤ 1 ∧ 0 ≤ h_star x ∧ h_star x ≤ 1) →
      ((1 : Matrix α α ℝ) - z • Uᵀ).mulVec f_z = (fun x => if x = i then 1 - q_z else 0) →
      0 ≤ X_z → 0 ≤ ε_z →
      let y : α → ℝ := f_z - h_star
      let μ_plus : α → ℝ := (z • U).mulVec h_star - h_star + fun x => if x = i then c_z else 0
      let μ_minus : α → ℝ := (z • Uᵀ).mulVec h_star - h_star + fun x => if x = i then c_z else 0
      dampedEnergy U z y = dotProduct y μ_minus ∧
      q_z - (1 - c_z) = dotProduct h_star μ_plus + dotProduct y μ_plus ∧
      ((∀ w : α → ℝ, (∀ x ∈ D₀, w x = 0) → (∀ x, |w x| ≤ 2) →
          |dotProduct μ_plus w| ≤ X_z * Real.sqrt (dampedEnergy U z w) + ε_z ∧
          |dotProduct μ_minus w| ≤ X_z * Real.sqrt (dampedEnergy U z w) + ε_z) →
        |q_z - (1 - c_z)| ≤ |dotProduct h_star μ_plus| + 2 * X_z ^ 2 + 2 * ε_z)) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ)
      (K : Fin n → Matrix α α ℝ) (a b : Fin (n + 1) → (α → ℝ)) (z : ℝ),
      a 0 = b ⟨n, Nat.lt_succ_self n⟩ →
      let prodMat : ∀ (l r : ℕ), l ≤ r → r ≤ n → Matrix α α ℝ := fun l r _ _ =>
        ((List.finRange n).filter (fun j => l ≤ j.1 ∧ j.1 < r)).reverse.foldl
          (fun acc j => acc * K j) 1
      let p (j : Fin n) : α → ℝ :=
        (K j).mulVec (a j.castSucc) - a j.succ
      let q (j : Fin n) : α → ℝ :=
        (K j)ᵀ.mulVec (b j.succ) - b j.castSucc
      z * dotProduct ((prodMat 0 n (Nat.zero_le n) le_rfl).mulVec (a 0) - a ⟨n, Nat.lt_succ_self n⟩)
            (b ⟨n, Nat.lt_succ_self n⟩) =
        z * ((∑ j : Fin n, dotProduct (p j) (b j.succ)) +
             ∑ j : Fin n, ∑ k : Fin n,
               if hjk : j.1 < k.1 then
                 dotProduct ((prodMat (j.1 + 1) k.1 hjk (le_of_lt k.2)).mulVec (p j)) (q k)
               else 0)) ∧
    (∀ (d : ℕ) (𝒞 : Type) [Fintype 𝒞] (hd : 3 ≤ d)
      (N2 N1 Dg : 𝒞 → ℝ) (Dtot c_bas C' : ℝ),
      0 < c_bas → 0 < C' →
      (∀ γ, 0 ≤ N2 γ ∧ 0 ≤ N1 γ ∧ 0 ≤ Dg γ) →
      (∀ γ, (N2 γ) ^ (2 + 4 / (d : ℝ)) ≤ C' * Dg γ * (N1 γ) ^ (4 / (d : ℝ))) →
      c_bas * ∑ γ, Dg γ ≤ Dtot →
      (Real.sqrt (∑ γ, (N2 γ) ^ 2)) ^ (2 + 4 / (d : ℝ)) ≤
        (C' * ((Fintype.card 𝒞 : ℝ) ^ (2 / (d : ℝ))) / c_bas) * Dtot *
          (∑ γ, N1 γ) ^ (4 / (d : ℝ))) ∧
    (∀ (d : ℕ), 3 ≤ d →
      2 + (164 / 75 : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 ≤ -0.44 ∧
      (d : ℝ) / 2 < 4 * (d : ℝ) / 5 ∧
      sigmaExp d < (d : ℝ) - ((d : ℝ) + 2) / 2 ∧
      (1 / 100 : ℝ) < 2 * ((d : ℝ) - 1 - 1 / 100) - (d : ℝ)) ∧
    (∀ r v : ℝ, 0 ≤ r → 0 ≤ v →
      |r / (1 + r) - v| ≤ |r - v / (1 + v)| + 2 * v ^ 2) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (I : DampedCapacityInputs d C),
      ∃ β₁ C_err : ℝ, I.β₀ ≤ β₁ ∧ 0 < C_err ∧
        ∀ β ≥ β₁, ∀ (N : ℕ) (x : Fin d → ℤ) (z : ℝ),
          z ∈ Set.Icc (0 : ℝ) 1 →
          (∀ j : Fin d, (x j).natAbs +
            Nat.ceil (50 * I.κ_B * (Nat.ceil (β ^ (5 / 3 : ℝ)) : ℝ)) + C.range < N) →
          |I.rVal β N x z - I.vVal β z / (1 + I.vVal β z)| ≤
            C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
          |I.dVal β N x z - I.vVal β z| ≤
            C_err * z * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) := by
  sorry

/-- Target 04 (Unconditional; Lemma 7.3, eqs. (7.6), (7.14)–(7.17), and 3D/4D Goldstone
polylog asymptotics):
(1) Exact Gaussian heat-kernel expansion `p_t^{site}(0) = κ t^{-d/2}(1 + γ t⁻¹) + O(t^{-d/2 - 2})`;
(2) Explicit integrability and Tonelli `HasSum` identities for `n^{sw}(β, h)` and `f^{sw}(β, h)`
    for all `β > 0, h ≥ 0` (including `h = 0`), plus the antiderivative identity
    `∫_{h₀}^∞ n^{sw}(β, h) dh = e₀ - S h₀ - f^{sw}(β, h₀)` (eq. (7.14));
(3) Uniform-in-`h ≥ 0` two-term polylogarithmic expansions of `n^{sw}` (remainder
    `O(z β^{-(d+4)/2})`) and `f^{sw}` (remainder `O(z β^{-(d+6)/2})`);
(4) Exact 3D/4D Goldstone polylogarithm formulas: `Li_{1/2}(e^{-u}) = √(π/u) + O(1)` on `(0, 1]`
    and `Li_1(z) = -log(1 - z)` on `[0, 1)`. -/
theorem t04_gaussian_dispersion_and_ideal_magnon_asymptotics :
    (∀ (d : ℕ) (C : FiniteRangeCoupling d),
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 1 ≤ t →
        |C.heatKernelOrigin t -
          C.kappa * t ^ (-(d : ℝ) / 2) * (1 + C.quarticConst * t⁻¹)| ≤
          C₁ * t ^ (-(d : ℝ) / 2 - 2)) ∧
      (∀ β h : ℝ, 0 < β → 0 ≤ h →
        let z := Real.exp (-β * h)
        Integrable (fun k => (Real.exp (β * (C.dispersion k + h)) - 1)⁻¹)
          (volume.restrict (brillouinZone d)) ∧
        HasSum (fun n : ℕ => z ^ (n + 1) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
          (C.idealMagnonDensity β h) ∧
        Integrable (fun k => Real.log (1 - Real.exp (-β * (C.dispersion k + h))))
          (volume.restrict (brillouinZone d)) ∧
        HasSum (fun n : ℕ =>
            (z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * C.heatKernelOrigin (((n + 1 : ℕ) : ℝ) * β))
          (β * (C.e₀ - C.spin * h - C.idealFreeEnergy β h)) ∧
        Integrable (fun u => C.idealMagnonDensity β u) (volume.restrict (Set.Ioi h)) ∧
        ∫ u in Set.Ioi h, C.idealMagnonDensity β u =
          C.e₀ - C.spin * h - C.idealFreeEnergy β h) ∧
      (∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ β h : ℝ, 1 ≤ β → 0 ≤ h →
        let z := Real.exp (-β * h)
        |C.idealMagnonDensity β h -
          C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
            C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
          C₂ * z * β ^ (-((d : ℝ) + 4) / 2) ∧
        |C.idealFreeEnergy β h -
          (C.e₀ - C.spin * h -
            C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
              C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
          C₃ * z * β ^ (-((d : ℝ) + 6) / 2))) ∧
    (∃ C₄ : ℝ, 0 < C₄ ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      |polylog (1 / 2) (Real.exp (-u)) - Real.sqrt (Real.pi / u)| ≤ C₄) ∧
    (∀ z ∈ Set.Ico (0 : ℝ) 1, polylog 1 z = -Real.log (1 - z)) := by
  sorry

/-- Target 05 (Unconditional Prop 7.1(2) & Cor 1.2 convex engine + PROVED GIVEN Prop 7.2 &
Cor 1.2 on `ThermodynamicLeeYangModel`):
(1) Unconditional high-field cycle-product binomial sandwich (Prop 7.1(2), eqs. (7.3)–(7.4));
(2) Unconditional convex difference-quotient internal energy theorem with optimal step
    `Δ = β^{1/2 - σ/2}` for both one-sided `β`-derivatives (Cor 1.2 engine, eqs. (7.22)–(7.23));
(3) [PROVED GIVEN `ThermodynamicLeeYangModel d C`] Proposition 7.2 linear-fugacity comparison
    for both one-sided `h`-derivatives on `h > 0` (eq. (7.7)), the right derivative at `h = 0`
    (eq. (7.8)), and the free energy uniformly in `h₀ ≥ 0` (eq. (7.9)), plus Corollary 1.2
    (eq. (1.15)) for both one-sided zero-field internal energy densities. -/
theorem t05_thermodynamic_integration_and_internal_energy :
    (∀ (ι : Type) [Fintype ι] (a : ι → ℕ) (M : ℕ) (z : ℝ),
      (∀ c, 1 ≤ a c) → (∑ c, a c = M) → 0 ≤ z → z ≤ 1 →
      1 ≤ ∏ c, (1 + z ^ (a c)) ∧
      ∏ c, (1 + z ^ (a c)) ≤ (1 + z) ^ M ∧
      Real.log (∏ c, (1 + z ^ (a c))) ≤ (M : ℝ) * z) ∧
    (∀ (d : ℕ) (e₀ A₀ A₁ C_err β₀ : ℝ) (g : ℝ → ℝ),
      3 ≤ d → 0 < C_err → 1 ≤ β₀ →
      ConvexOn ℝ (Set.Ioi (0 : ℝ)) g →
      (∀ β ≥ β₀,
        |g β - (-β * e₀ + A₀ * β ^ (-(d : ℝ) / 2) + A₁ * β ^ (-((d : ℝ) + 2) / 2))| ≤
          C_err * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) →
      ∃ C_u β₁ : ℝ, 0 < C_u ∧ β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
        |(-derivWithin g (Set.Ici β) β) - e₀ -
          ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
        |(-derivWithin g (Set.Iic β) β) - e₀ -
          ((d : ℝ) / 2) * A₀ * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : ThermodynamicLeeYangModel d C),
      (∃ C_lin : ℝ, 0 < C_lin ∧ ∀ β ≥ M.β₀,
        (∀ h > 0,
          |C.spin - derivWithin (M.pressure β) (Set.Ici h) h - C.idealMagnonDensity β h| ≤
            C_lin * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
          |C.spin - derivWithin (M.pressure β) (Set.Iic h) h - C.idealMagnonDensity β h| ≤
            C_lin * Real.exp (-β * h) * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d)) ∧
        |C.spin - derivWithin (M.pressure β) (Set.Ici 0) 0 - C.idealMagnonDensity β 0| ≤
          C_lin * β ^ (-((d : ℝ) + 2) / 2 - sigmaExp d) ∧
        (∀ h₀ ≥ 0,
          |M.freeEnergy β h₀ - C.idealFreeEnergy β h₀| ≤
            C_lin * Real.exp (-β * h₀) * β ^ (-((d : ℝ) + 4) / 2 - sigmaExp d))) ∧
      (∃ C_u β₁ : ℝ, 0 < C_u ∧ M.β₀ ≤ β₁ ∧ ∀ β ≥ β₁,
        let g : ℝ → ℝ := fun b => b * M.pressure b 0
        |(-derivWithin g (Set.Ici β) β) - C.e₀ -
          ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
        |(-derivWithin g (Set.Iic β) β) - C.e₀ -
          ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
          C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2))) := by
  sorry

/-- Target 06 (Unconditional; Section 8.1–8.2 analytic engines):
(1) Unit-disk zero-free polynomial logarithmic-derivative bound `|P'(z)/(V P(z))| ≤ ℓ/(1 - |z|)`
    for `V > 0`, `P ≠ 0`, `deg P ≤ ℓ V`, and all roots `|ρ| ≥ 1` (eq. (8.3));
(2) Exact plane-wave eigenvalue action of the summed torus one-magnon Hamiltonian `oneMagnonOp`
    on `(ℤ/Lℤ)^d` (`L > 2 r_A`) with eigenvalues `ε_{S,J}(k)` and Riemann-sum limit
    `V⁻¹ ∑_k e^{-β ε_{S,J}(k)} → p_β^{site}(0)` as `L → ∞` (eqs. (8.6)–(8.7); completeness of
    the Fourier basis and identification with `P_L'(0)/V` are outside this type);
(3) Pure Cauchy–Chebyshev derivative and quadratic-fugacity upgrade on real `0 ≤ z < 1` with
    `0 < ε ≤ 1` and constants independent of `ε`, `z`, and `ℱ` (eqs. (8.11)–(8.13)). -/
theorem t06_lee_yang_cauchy_chebyshev_and_quadratic_fugacity :
    (∀ (ℓ V : ℕ) (P : Polynomial ℂ) (z : ℂ),
      0 < V → P ≠ 0 → P.natDegree ≤ ℓ * V →
      (∀ w : ℂ, P.IsRoot w → 1 ≤ ‖w‖) → ‖z‖ < 1 →
      P.eval z ≠ 0 ∧
      ‖P.derivative.eval z / ((V : ℂ) * P.eval z)‖ ≤ (ℓ : ℝ) / (1 - ‖z‖)) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d),
      (∀ (L : ℕ), 2 * C.range < L → ∀ (k : Fin d → Fin L),
        oneMagnonOp C L (torusPlaneWave L k) =
          fun x =>
            (C.dispersion (fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ)) : ℂ) *
              torusPlaneWave L k x) ∧
      (∀ β : ℝ, 0 < β →
        Tendsto
          (fun L : ℕ =>
            ((L : ℝ) ^ d)⁻¹ *
              ∑ k : Fin d → Fin L,
                Real.exp (-β * C.dispersion (fun j => 2 * Real.pi * ((k j : ℕ) : ℝ) / (L : ℝ))))
          atTop (nhds (C.heatKernelOrigin β)))) ∧
    (∀ M₀ : ℝ, 0 < M₀ →
      ∃ C_cc : ℝ, 0 < C_cc ∧
        ∀ (ε : ℝ) (ℱ : ℂ → ℂ),
          0 < ε → ε ≤ 1 →
          DifferentiableOn ℂ ℱ (Metric.ball 0 1) →
          ℱ 0 = 0 →
          (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ℱ w‖ ≤ M₀ / (1 - ‖w‖)) →
          (∀ u : ℝ, 0 ≤ u → u < 1 → ‖ℱ (u : ℂ)‖ ≤ ε) →
          ∀ z : ℝ, 0 ≤ z → z < 1 →
            let ℰ : ℂ → ℂ := fun w => w * ℱ w
            ‖deriv ℱ (z : ℂ)‖ ≤
              C_cc * (ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3 ∧
            ‖ℰ (z : ℂ)‖ ≤
              C_cc * z ^ 2 * ε * (1 + Real.log (1 / ε)) ^ 3 ∧
            ‖deriv ℰ (z : ℂ)‖ ≤
              C_cc * (z * ε / (1 - z)) * (1 + Real.log (1 / (ε * (1 - z)))) ^ 3) := by
  sorry

/-- Target 07 ([PROVED GIVEN `ThermodynamicLeeYangModel d C`], consuming `t01`, `t04`, `t05`,
`t06` on the same model data `M`):
Headline Theorems 1.1, Corollary 1.2, and Theorem 1.3:
(1) Theorem 1.3(1): real-analyticity of `p(β, ·)` on `(0, ∞)` and holomorphic extension of
    `z ↦ S - z g(z)` on `𝔻` for every `β > 0`;
(2) Theorem 1.1(1)–(2): uniform quadratic-fugacity full-lattice free-energy comparison (1.12)
    with shifted `0 < σ' < σ` (and `β₁` independent of `σ'` and `h`), linear-fugacity two-term
    polylogarithmic expansion (1.13), zero-field expansion (1.14), and 3D nearest-neighbor Dyson
    `T^{7/2}` specialization;
(3) Corollary 1.2 (1.15): both one-sided zero-field internal energy densities with unshifted
    `σ/2`;
(4) Theorem 1.3(2): uniform quadratic-fugacity full-lattice magnetization comparison (1.16)
    with shifted `0 < σ' < σ`, linear-fugacity two-term Bloch + Dyson polylog expansion (1.17),
    and zero-field specialization (1.18);
(5) Theorem 1.3(3): two-term longitudinal susceptibility `χ_{S,J}(β, h)` (1.19) with unshifted
    `σ` and uniform little-o isolation of both terms on `1 - e^{-β h} ≥ β^{-a}` (`0 < a < σ`).
(Genuine spin-wave scattering at orders `T^4` in magnetization and `T^5` in free energy is
left open by the paper.) -/
theorem t07_main_free_energy_bloch_dyson_and_susceptibility :
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : ThermodynamicLeeYangModel d C),
      (∀ β > 0,
        AnalyticOnNhd ℝ (M.pressure β) (Set.Ioi 0) ∧
        DifferentiableOn ℂ (fun z => (C.spin : ℂ) - z * M.gHol β z) (Metric.ball 0 1)) ∧
      (∃ β₁ : ℝ, M.β₀ ≤ β₁ ∧
        (∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp d →
          ∃ C_fe C_mag : ℝ, 0 < C_fe ∧ 0 < C_mag ∧
            ∀ β ≥ β₁, ∀ h ≥ 0,
              let z := Real.exp (-β * h)
              |M.freeEnergy β h - C.idealFreeEnergy β h| ≤
                C_fe * z ^ 2 * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
              |M.freeEnergy β h -
                (C.e₀ - C.spin * h -
                  C.kappa * (polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2) +
                    C.quarticConst * polylog (((d : ℝ) + 4) / 2) z * β ^ (-((d : ℝ) + 4) / 2)))| ≤
                C_fe * z * β ^ (-((d : ℝ) + 4) / 2 - σ') ∧
              |C.spin - M.magnetization β h - C.idealMagnonDensity β h| ≤
                C_mag * z ^ 2 * β ^ (-((d : ℝ) + 2) / 2 - σ') ∧
              |C.spin - M.magnetization β h -
                C.kappa * (polylog ((d : ℝ) / 2) z * β ^ (-(d : ℝ) / 2) +
                  C.quarticConst * polylog (((d : ℝ) + 2) / 2) z * β ^ (-((d : ℝ) + 2) / 2))| ≤
                C_mag * z * β ^ (-((d : ℝ) + 2) / 2 - σ')) ∧
        (∃ C_u : ℝ, 0 < C_u ∧ ∀ β ≥ β₁,
          let g : ℝ → ℝ := fun b => b * M.pressure b 0
          |(-derivWithin g (Set.Ici β) β) - C.e₀ -
            ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
            C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2) ∧
          |(-derivWithin g (Set.Iic β) β) - C.e₀ -
            ((d : ℝ) / 2) * C.kappa * zetaReal (((d : ℝ) + 2) / 2) * β ^ (-((d : ℝ) + 2) / 2)| ≤
            C_u * β ^ (-((d : ℝ) + 3) / 2 - sigmaExp d / 2)) ∧
        (∃ C_chi : ℝ, 0 < C_chi ∧ ∀ β ≥ β₁, ∀ h > 0,
          let z := Real.exp (-β * h)
          |M.susceptibility β h -
            C.kappa * β ^ (1 - (d : ℝ) / 2) *
              (polylog (((d : ℝ) - 2) / 2) z +
                C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
            C_chi * (z * β ^ (-(d : ℝ) / 2 - 1) +
              (z ^ 2 * β ^ (-(d : ℝ) / 2 - sigmaExp d) / (1 - z)) *
                (1 + Real.log (β / (1 - z))) ^ 3)) ∧
        (∀ a : ℝ, 0 < a → a < sigmaExp d → ∀ η > 0,
          ∃ β₂ : ℝ, β₁ ≤ β₂ ∧ ∀ β ≥ β₂, ∀ h > 0,
            let z := Real.exp (-β * h)
            β ^ (-a) ≤ 1 - z →
            |M.susceptibility β h -
              C.kappa * β ^ (1 - (d : ℝ) / 2) *
                (polylog (((d : ℝ) - 2) / 2) z +
                  C.quarticConst * β⁻¹ * polylog ((d : ℝ) / 2) z)| ≤
              η * z * β ^ (-(d : ℝ) / 2)))) ∧
    (∀ (S_twice : ℕ) (hS : 0 < S_twice)
      (M : ThermodynamicLeeYangModel 3 (nn3D S_twice hS)),
      let C := nn3D S_twice hS
      ∃ β₁ : ℝ, M.β₀ ≤ β₁ ∧ ∀ σ' : ℝ, 0 < σ' → σ' < sigmaExp 3 →
        ∃ C_nn : ℝ, 0 < C_nn ∧ ∀ β ≥ β₁,
          |M.freeEnergy β 0 -
            (-3 * C.spin ^ 2 -
              zetaReal (5 / 2) / (8 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (3 / 2 : ℝ)) *
                β ^ (-(5 / 2 : ℝ)) -
              3 * zetaReal (7 / 2) / (128 * Real.pi ^ (3 / 2 : ℝ) * C.spin ^ (5 / 2 : ℝ)) *
                β ^ (-(7 / 2 : ℝ)))| ≤
            C_nn * β ^ (-(7 / 2 : ℝ) - σ')) := by
  sorry

/-- Target 08 (Unconditional; Section 9 algebraic, spectral, collar, and matrix engines):
(1) Isolated-corner counterexample in `d = 3`: unimodularity `det [g₁, g₂, g₃] = 1`, isolation
    of `0` in every cube `{0, ..., b₀ - 1}³` (`b₀ ≥ 2`), and refutation of direct cube-Laplacian
    domination (`⟨1_0, H_bare 1_0⟩ = 0 < ⟨1_0, L_full 1_0⟩`);
(2) General-`d ≥ 3` collar repair & PSD domination (eqs. (9.24)–(9.26)): core connectivity in
    `C⁺` (`ker H_C ⊆ ker L_C^{full}`), `Q_C = c_{b₀} H_C - b₀^{-2d} L_C^{full} ⪰ 0`,
    large-cube `R_F = D_{b₀} W^{-2d} L_F^{full} - (c_{b₀}/n) ∑_{C⁺ ⊆ F} H_C ⪰ 0` for
    `W ≥ 2 b₊`, and ferromagnetic sign preservation for the multiplicity product expression of
    (9.26) (without counting torus collars) for `L > 2 max(W, r_A)` and
    `0 < t < β / (2 c_{b₀} b₊^d)`;
(3) Klein's relative entropy inequality (Section 9.5) in eigen-overlap form:
    `∑_{i,j} ⟨e_i, f_j⟩² p_i log(p_i / q_j) ≥ ∑_i p_i - ∑_j q_j` (hence `≥ 0` for equal traces);
(4) Single-radius real-analytic contradiction (eq. (9.32));
(5) Interval moment integral `(1/2) ∫_{-1}^1 y^k dy = if Even k then (k + 1)⁻¹ else 0`
    (eq. (9.35), without proving the pushforward of `Unif_{S²}` onto `[-1, 1]`). -/
theorem t08_collar_laplacian_isolated_corner_and_spherical_engines :
    (Matrix.det (Matrix.of ![cornerGen1, cornerGen2, cornerGen3]) = 1 ∧
      ∀ b₀ : ℕ, 2 ≤ b₀ →
        (0 : Fin 3 → ℤ) ∈ latticeCube 3 b₀ ∧
        (∀ v ∈ cornerCounterexampleSupport, v ∉ latticeCube 3 b₀) ∧
        let v₀ : latticeCube 3 b₀ × Fin 1 → ℝ := fun p => if p.1.1 = 0 then 1 else 0
        dotProduct v₀
          ((bondSlotLaplacian cornerCounterexample3D (latticeCube 3 b₀)).mulVec v₀) = 0 ∧
        0 < dotProduct v₀
          ((coreCompleteLaplacian 1 (latticeCube 3 b₀) (latticeCube 3 b₀)).mulVec v₀)) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (b₀ : ℕ), 2 ≤ b₀ →
      ∃ (r : ℕ) (c_b₀ : ℝ), 0 < c_b₀ ∧
        let bPlus : ℕ := b₀ + 2 * r
        let Core := latticeCube d b₀
        let Collar := latticeCollar d b₀ r
        let H_C := bondSlotLaplacian C Collar
        let L_full := coreCompleteLaplacian C.slotMult Core Collar
        let D_b₀ : ℝ := 1 + 2 ^ (d + 1) * c_b₀ * ((bPlus : ℝ) ^ d) * C.wSite
        (∀ f : Collar × Fin C.slotMult → ℝ, H_C.mulVec f = 0 → L_full.mulVec f = 0) ∧
        (∀ f : Collar × Fin C.slotMult → ℝ,
          0 ≤ dotProduct f
            ((c_b₀ • H_C - (((b₀ : ℝ) ^ (2 * d))⁻¹ • L_full)).mulVec f)) ∧
        (∀ (W : ℕ) (hW : 2 * bPlus ≤ W),
          let BigCube := latticeCube d W
          let n_collar : ℕ := (W - bPlus + 1) ^ d
          let shifts : Finset (Fin d → ℤ) := latticeCube d (W - bPlus + 1)
          ∀ f : BigCube × Fin C.slotMult → ℝ,
            (c_b₀ / (n_collar : ℝ)) *
              ∑ s : shifts,
                ∑ p : Collar × Fin C.slotMult, ∑ q : Collar × Fin C.slotMult,
                  (1 / 2 : ℝ) * C.J (q.1.1 - p.1.1) *
                    (f (⟨fun j => p.1.1 j + s.1 j + (r : ℤ),
                          mem_latticeCube_of_mem_collar_add_shift_two_mul hW p.1.2 s.2⟩, p.2) -
                     f (⟨fun j => q.1.1 j + s.1 j + (r : ℤ),
                          mem_latticeCube_of_mem_collar_add_shift_two_mul hW q.1.2 s.2⟩, q.2)) ^ 2 ≤
            D_b₀ * ((W : ℝ) ^ (2 * d))⁻¹ *
              dotProduct f ((coreCompleteLaplacian C.slotMult BigCube BigCube).mulVec f)) ∧
        (∀ (W L : ℕ) (β t : ℝ),
          2 * bPlus ≤ W → 2 * max W C.range < L →
          0 < β → 0 < t → t < β / (2 * c_b₀ * ((bPlus : ℝ) ^ d)) →
          ∀ v ∈ C.support,
            0 ≤ C.J v * (β - 2 * t * c_b₀ *
              ∏ a : Fin d, ((bPlus - (v a).natAbs : ℕ) : ℝ)))) ∧
    (∀ (n : ℕ) (p q : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, 0 < p i) → (∀ j, 0 < q j) →
      (∀ i j, 0 ≤ W i j) →
      (∀ i, ∑ j, W i j = 1) → (∀ j, ∑ i, W i j = 1) →
      ∑ i, p i - ∑ j, q j ≤ ∑ i, ∑ j, W i j * (p i * Real.log (p i / q j))) ∧
    (∀ (S m m' : ℝ) (v : ℝ → ℝ),
      0 < m → 0 ≤ m' → m' ≤ m → m ≤ S →
      AnalyticOnNhd ℝ v (Set.Ioi 0) →
      (∀ x > 2 * S, v x = x * m - m ^ 2) →
      (∀ x > 0, max (x * m - m ^ 2) (x * m' - m' ^ 2) ≤ v x) →
      m' = m) ∧
    (∀ k : ℕ,
      (1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k =
        if Even k then ((k + 1 : ℝ))⁻¹ else 0) := by
  sorry

/-- Target 09 (Unconditional complex/operator/Langevin engines + PROVED GIVEN Theorem 1.4 &
Corollary 1.5 on `SphericalKMSModel d C`):
(1) Unconditional `sinhSinc`, exact simple zeros at `± i π j / m`, exact Langevin derivatives
    and removable limits `0` and `m² / 3` at `ξ = 0`, and the operator Duhamel commutator bound
    `‖exp(X) exp(Y) - exp(X + Y)‖ ≤ (1/2) exp(‖X‖ + ‖Y‖) ‖[X, Y]‖` (eq. (10.7));
(2) [PROVED GIVEN `SphericalKMSModel d C` for supplied radius `m`] Theorem 1.4(1)–(2):
    final analytic-uniqueness radius step `‖ω(S₀)‖₂ = m` given the limiting envelope (9.32)
    (eq. (1.21)) and spherical moment limit on even periodic tori given (9.33)–(9.34) (eq. (1.20));
(3) [PROVED GIVEN `SphericalKMSModel d C`] Corollary 1.5(1): locally uniform convergence
    `Φ_L → sinh(m t)/(m t)` on `ℂ` and exact extraction of the first `K` pairs of simple
    purely imaginary Lee–Yang zeros `± i (π j / m + o(1))` with no other zeros in the closed
    disk `‖t‖ ≤ (K + 1/2) π / m` (eq. (1.22));
(4) [PROVED GIVEN `SphericalKMSModel d C`] Corollary 1.5(2) (as three separate abstract regimes;
    compact-window tilted directional moment extraction from MGFs is not formalized):
    (a) longitudinal Langevin magnetization & susceptibility crossover (eq. (1.23)),
    (b) tilted directional MGF window limit (eqs. (10.6)–(10.9)), and
    (c) deterministic concentration at `m e₃` for growing tilts `h_L ↓ 0`, `β V h_L → +∞`
        given (10.10), (10.12), and the Casimir/Lipschitz bounds (10.13)–(10.15). -/
theorem t09_spherical_law_lee_yang_zeros_and_langevin_crossover :
    (∀ m : ℝ, 0 < m →
      Differentiable ℂ (sinhSinc m) ∧
      (∀ t : ℂ, sinhSinc m t =
        (1 / 2 : ℂ) * ∫ y in Set.Icc (-1 : ℝ) 1, Complex.exp ((m : ℂ) * t * (y : ℂ))) ∧
      (∀ t : ℂ, sinhSinc m t = 0 ↔
        ∃ j : ℤ, j ≠ 0 ∧ t = Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)) ∧
      (∀ j : ℤ, j ≠ 0 →
        deriv (sinhSinc m) (Complex.I * ((Real.pi * (j : ℝ) / m : ℝ) : ℂ)) ≠ 0) ∧
      (∀ ξ : ℝ, ξ ≠ 0 →
        deriv (fun x : ℝ => (sinhSinc m (x : ℂ)).re) ξ / (sinhSinc m (ξ : ℂ)).re =
          langevinMag m ξ ∧
        deriv (langevinMag m) ξ = langevinSusc m ξ) ∧
      Tendsto (langevinMag m) (𝓝 0) (nhds 0) ∧
      Tendsto (langevinSusc m) (𝓝 0) (nhds (m ^ 2 / 3))) ∧
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (X Y : A),
      ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
        (1 / 2 : ℝ) * Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) ∧
    (∀ (d : ℕ) (C : FiniteRangeCoupling d) (M : SphericalKMSModel d C),
      (∀ ω, M.isErgodic ω →
        Real.sqrt (∑ a : Fin 3, (M.magVec ω a) ^ 2) = M.m) ∧
      (∀ (u : Fin 3 → ℝ), (∑ a : Fin 3, (u a) ^ 2 = 1) → ∀ k : ℕ,
        Tendsto (fun n => M.zeroMoment n u k) atTop
          (nhds (M.m ^ k * ((1 / 2 : ℝ) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ k)))) ∧
      (∀ R : ℝ, 0 < R →
        TendstoUniformlyOn M.Phi (sinhSinc M.m) atTop (Metric.closedBall 0 R)) ∧
      (∀ (K : ℕ), 1 ≤ K → ∀ ε > 0,
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∃ y : Fin K → ℝ,
            (∀ j : Fin K,
              |y j - Real.pi * ((j.1 + 1 : ℕ) : ℝ) / M.m| < ε ∧
              M.Phi n (Complex.I * (y j : ℂ)) = 0 ∧
              M.Phi n (-Complex.I * (y j : ℂ)) = 0 ∧
              deriv (M.Phi n) (Complex.I * (y j : ℂ)) ≠ 0 ∧
              deriv (M.Phi n) (-Complex.I * (y j : ℂ)) ≠ 0) ∧
            (∀ t : ℂ, ‖t‖ ≤ ((K : ℝ) + 1 / 2) * Real.pi / M.m → M.Phi n t = 0 →
              ∃ j : Fin K,
                t = Complex.I * (y j : ℂ) ∨ t = -Complex.I * (y j : ℂ))) ∧
      (∀ R : ℝ, 0 < R →
        TendstoUniformlyOn
          (fun n (ξ : ℝ) =>
            deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) ξ / (M.Phi n (ξ : ℂ)).re)
          (langevinMag M.m) atTop (Set.Icc (-R) R) ∧
        TendstoUniformlyOn
          (fun n (ξ : ℝ) =>
            deriv (fun y : ℝ =>
              deriv (fun x : ℝ => (M.Phi n (x : ℂ)).re) y / (M.Phi n (y : ℂ)).re) ξ)
          (langevinSusc M.m) atTop (Set.Icc (-R) R)) ∧
      (∀ (R : ℝ) (u : Fin 3 → ℝ), 0 < R → (∑ a : Fin 3, (u a) ^ 2 = 1) →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℝ) => M.tiltedMGF n p.1 p.2 u)
          (fun p : ℝ × ℝ =>
            (sinhSinc M.m
              (Real.sqrt ((p.2 * u 0) ^ 2 + (p.2 * u 1) ^ 2 + (p.1 + p.2 * u 2) ^ 2) : ℂ)).re /
              (sinhSinc M.m (p.1 : ℂ)).re)
          atTop (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) ∧
      (∀ (h_seq : ℕ → ℝ),
        (∀ n, 0 < h_seq n) →
        Tendsto h_seq atTop (nhds 0) →
        Tendsto (fun n => M.β * ((M.L_seq n : ℝ) ^ d) * h_seq n) atTop atTop →
        ∀ (u : Fin 3 → ℝ), (∑ a : Fin 3, (u a) ^ 2 = 1) → ∀ k : ℕ,
          Tendsto (fun n => M.tiltedMoment n (h_seq n) u k) atTop
            (nhds ((M.m * u 2) ^ k)))) := by
  sorry

end HeisenbergFerromagnet
