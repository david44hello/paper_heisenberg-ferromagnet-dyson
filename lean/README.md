# Lean 4 Formalization: Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets

This directory contains the Lean 4 (`leanprover/lean4:v4.35.0`) + Mathlib formalization (`HeisenbergFerromagnet`) of *Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets* (`../paper.tex`, `../paper.pdf`).

## How to verify

From `lean/` (with Lean 4 `v4.35.0` and Mathlib fetched via `lake`):

```bash
lake build HeisenbergFerromagnet Challenge Solution
lake env lean PrintAxioms.lean
```

- `comparator/Challenge.lean` contains the frozen statement lock (ten theorem statements: `nv_coupling_and_model_witnesses` and `t01`–`t09`).
- `comparator/Solution.lean` re-exports the proven implementations from `HeisenbergFerromagnet`.
- `PrintAxioms.lean` runs `#check` and `#print axioms` on all ten target declarations.

## Scope and Honest Qualification (`PROVED` vs `PROVED GIVEN`)

Every theorem in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) is classified transparently as either:

- **`PROVED` (unconditional):** Proved directly in Lean 4 / Mathlib with zero custom axioms and zero model-bridge assumptions beyond the mathematical hypotheses stated in the paper (`FiniteRangeCoupling d`, doubly substochastic finite matrices, holomorphic functions on the unit disk, finite graph Laplacians, etc.).
- **`PROVED GIVEN` (conditional on typed bridge structures, zero custom axioms, zero free `Prop`s):** Proved by assembling the unconditional engines on explicit, non-vacuous typed bridge structures (`DampedCapacityInputs`, `ThermodynamicLeeYangModel`, `SphericalKMSModel`) that encapsulate the paper-internal probabilistic/operator inputs listed explicitly below.

### Paper-internal inputs carried as typed hypotheses in bridge structures
1. **Exchange-loop exposure disintegration & dense-cut boundary limit (Section 2):** Equations (2.15)–(2.18) on finite exposures (`FiniteExposureData`, `PROVED GIVEN` for the finite exposure mixture reduction) and passage to the all-time boundary strip `D₀` (the dense-cut extension is outside the statement). (The finite Bernoulli-pin Fubini step (2.13)–(2.14), pointwise permutation-killing determinant identity (2.17), exterior-moment linearity bridge (2.18) → (2.17), row-multilinearity + `0 < z < 1` Schur complement + `z ↑ 1` limit (2.19)–(2.22), and Corollary 2.3 are proved unconditionally in `t02`.)
2. **All-dimension exposure sparsity & residual estimates (Sections 3–6):** Good-exposure probability `ν(𝒢ᶜ) = o(λ/β)` (Prop. 3.7 / eq. (3.22)), good-event capacity bound (4.19), scalar residual expectation (Prop. 5.1 / eq. (5.1)), and dual energy expectation (Prop. 6.3 / eq. (6.11)) in `DampedCapacityInputs` for supplied `vVal` under the stricter sufficient interior condition `|x_j| + ceil(50 κ_B ceil(β^{5/3})) + r_A < N`. (The exact energy contraction transfer `e₁(y) ≤ 2 e_z(y)` Lemma 6.1, weighted flow pairing (6.2), damped nonreversible capacity comparison Lemma 4.4, discrete two-source Duhamel identity Lemma 4.3, coset-sum Hölder Nash aggregation Prop. 3.1, all-$d \ge 3$ exponent inequalities, and 1-Lipschitz transfer (6.19) are proved unconditionally in `t03`.)
3. **Thermodynamic limit & Lee–Yang unit-disk zero-freeness (Sections 7–8):** Boundary-pinned finite-volume pressure convergence `p_N^+ → p` (Prop. 7.1(1)), averaged deep-interior comparison (7.11), high-field sandwich (7.1), and Lee–Yang unit-disk holomorphic logarithmic derivative `g` with exact one-magnon limit `g(0) = p_β^{site}(0)` (8.2)–(8.7) in `ThermodynamicLeeYangModel` (separate implication from `t03`, without deriving `t05`'s inputs from `t03`). (The dispersion stiffness/coercivity & 3D NN Dyson constants (`t01`), full Gaussian heat-kernel & ideal spin-wave expansions Lemma 7.3 (`t04`), finite-volume cycle-product binomial & log bound — an unconditional ingredient of (7.4), with the thermodynamic pressure sandwich supplied in `ThermodynamicLeeYangModel` — & convex internal-energy theorem (`t05`), unit-disk polynomial log-derivative bound (8.3), exact plane-wave eigenvalue action of the summed torus one-magnon Hamiltonian & Riemann-sum convergence of the frequency sum (8.6)–(8.7) — with Fourier basis completeness and trace identification outside the type — and Cauchy–Chebyshev real-axis derivative/quadratic-fugacity upgrade (8.11)–(8.13) (`t06`) are all proved unconditionally.)
4. **Infinite-volume equilibrium face, transverse variance, and replica harmonic extension (Sections 9–10):** For a supplied positive radius `m` (not identified with `ThermodynamicLeeYangModel.pressure` in `SphericalKMSModel`): the limiting real-analytic envelope (9.31)–(9.32) (whose derivation from (9.18), (9.22), (9.23)–(9.31) remains a paper-internal input; `t09` verifies the final analytic-uniqueness step), even-torus total-spin bounds (9.33)–(9.34), Lee–Yang partition ratio `Φ_L`, compact-window tilted MGF approximation (10.6)–(10.8), and growing-tilt Radon–Nikodym / upper-tail / Casimir / Lipschitz bounds (10.10), (10.12)–(10.15). Compact-window tilted directional moment extraction from MGFs (Corollary 1.5 / Section 10.2) is not formalized; the compact-window MGF limit and growing-tilt concentration are treated as separate abstract regimes. (The 3D unimodular isolated-corner counterexample, general-$d \ge 3$ collar Laplacian repair & PSD domination `Q_C ⪰ 0`, `R_F ⪰ 0`, ferromagnetic sign inequality for the multiplicity product (9.26) without counting torus collars, Klein's relative entropy inequality, single-radius real-analytic contradiction (9.32), interval moment integral (9.35) without proving pushforward of spherical measure (`t08`), plus `sinh(mt)/(mt)` simple zeros, exact Langevin derivatives & removable limits, and operator Duhamel commutator bound (10.7) (`t09`) are proved unconditionally; finite-volume first-`K` zero extraction and growing-tilt concentration in `t09` are `PROVED GIVEN` `SphericalKMSModel`.)

### Non-vacuity (`nv_coupling_and_model_witnesses`)
`HeisenbergFerromagnet/Core/ConsistencyWitnesses.lean` constructs concrete consistency witnesses on the shared 3D nearest-neighbor spin-`1/2` coupling `nn3D 1` (together with `cornerCounterexample3D`) showing simultaneous inhabitance of `DampedCapacityInputs`, `ThermodynamicLeeYangModel`, `SphericalKMSModel`, and `FiniteExposureData` over nonempty parameter regimes. This is an abstract consistency witness establishing non-vacuity of the typed bridge interfaces — not agreement across distinct bridge data, not one unified tilted sphere law (the `SphericalKMSModel` witness treats the zero-field and growing-tilt regimes separately, with `zeroMoment` and `tiltedMoment` differing already at `h = 0` for `e₃, k = 1`), and not realization by an infinite-volume quantum Gibbs KMS model in Lean.

### Open problems left open by the paper
As stated in the manuscript, genuine spin-wave scattering at orders $T^4$ in magnetization and $T^5$ in free energy (in $d = 3$) remains open; the proved first lattice corrections are $T^{5/2}$ (magnetization) and $T^{7/2}$ (free energy) in $d = 3$ (and $T^{(d+2)/2}$, $T^{(d+4)/2}$ in all $d \ge 3$). Full-lattice spin-wave comparisons (1.12) and (1.16) carry quadratic fugacity $z^2$ with shifted $0 < \sigma' < \sigma$, whereas the two-term polylogarithmic truncations (1.13) and (1.17) carry linear fugacity $z$.

## Module Layout

| Module | Declaration | Classification |
|---|---|---|
| `Core/Basic.lean` | Core definitions & typed bridge interfaces | Definitions (zero bare `import Mathlib`) |
| `Core/ConsistencyWitnesses.lean` | `nv_coupling_and_model_witnesses` | `PROVED` (unconditional joint consistency witness) |
| `Spectral/DispersionAndNN.lean` | `t01_dispersion_stiffness_and_3d_dyson_constants` | `PROVED` (unconditional) |
| `Loop/ExactFieldIdentity.lean` | `t02_exact_field_identity_bernoulli_schur` | `PROVED` (unconditional algebraic/matrix core) + `PROVED GIVEN` (`FiniteExposureData` mixture reduction; dense-cut extension outside statement) |
| `Capacity/DampedCapacity.lean` | `t03_nonreversible_capacity_contraction_and_pointwise_comparison` | `PROVED` (engines) + `PROVED GIVEN` (Theorem 6.4) |
| `Spectral/GaussianDispersion.lean` | `t04_gaussian_dispersion_and_ideal_magnon_asymptotics` | `PROVED` (unconditional) |
| `Thermodynamics/IntegrationAndEnergy.lean` | `t05_thermodynamic_integration_and_internal_energy` | `PROVED` (Prop 7.1(2) ingredient & Cor 1.2 convex engine) + `PROVED GIVEN` (Prop 7.2 & Cor 1.2) |
| `Analyticity/CauchyChebyshev.lean` | `t06_lee_yang_cauchy_chebyshev_and_quadratic_fugacity` | `PROVED` (unconditional) |
| `Analyticity/MainThermodynamics.lean` | `t07_main_free_energy_bloch_dyson_and_susceptibility` | `PROVED GIVEN` (Theorems 1.1, Cor 1.2, Theorem 1.3 via `t01`, `t04`, `t05`, `t06`) |
| `Spherical/CollarAndEquilibrium.lean` | `t08_collar_laplacian_isolated_corner_and_spherical_engines` | `PROVED` (unconditional) |
| `Spherical/SinhSincAndDuhamel.lean` | Shared `sinhSinc`, Langevin, Duhamel & Cauchy helpers | Helper module (imported by `ZerosAndLangevin` and `CauchyChebyshev`) |
| `Spherical/ZerosAndLangevin.lean` | `t09_spherical_law_lee_yang_zeros_and_langevin_crossover` | `PROVED` (`sinhSinc`/Langevin/Duhamel engines) + `PROVED GIVEN` (Theorem 1.4 & Cor 1.5) |
