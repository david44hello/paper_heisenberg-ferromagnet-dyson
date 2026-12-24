# What to read

The proofs are checked by Lean. What a reader has to judge is whether the definitions and the statements say what the paper says. `RegistryChallenge.lean` holds both in one file that imports Mathlib only, with open proofs. `lake comparator` checks that the library proves exactly these statements.

## The definitions

They are all in `HeisenbergDyson/Definitions.lean`, in this order. Numbers in parentheses are the equations of the paper.

1. **The coupling.** `FiniteRangeCoupling d` is a coupling `J` with (1.1), together with `d ≥ 3` and the spin `S = ℓ / 2`, `ℓ = S_twice ≥ 1`. `e₀`, `dispersion`, `stiffnessMatrix`, `quarticConst`, `kappa` are `e₀`, `ε(k)`, `D`, `γ`, `κ` of (1.3), (1.6), (1.7), (1.10), and `sigmaExp d = 1 / (800 d)` is `σ` of (1.11).
2. **The ideal magnon gas.** `idealMagnonDensity` and `idealFreeEnergy` are the integrals (1.8) and (1.9), `polylog` and `zetaReal` are series. `sinhSinc`, `langevinMag` and `langevinSusc` are the limit functions of Corollary 1.5.
3. **Observables and states** (namespace `OAI.Heisenberg`). `QuasiLocal` is the algebra of quasi-local observables, `translation` moves an observable, `spinX`, `spinY`, `spinZ` are the spins, and `State` is a normalized positive functional.
4. **Finite volume.** Operators on a finite set `X` of sites are complex matrices over the configurations `X → Fin (ℓ + 1)`. `spinMatrix`, `atSite`, `totalSpin`, `partitionFunction`, `gibbsExpectation`, and the Hamiltonians `cubeHamiltonian` (1.2) and `torusHamiltonian`.
5. **The pressure.** `pressure` is the limit of `finitePressure` over the cubes, `freeEnergy = -pressure`, `magnetization` is its right derivative at `h = 0` (1.5) and its derivative elsewhere, and `susceptibility` is its second derivative.
6. **Even tori.** The `n`-th even side is `L = 2 (n + 1)`. `torusPartition`, `torusExpectation`, `sphereAverage`.
7. **Infinite volume.** `dynamics` is the limit of the dynamics of the cubes, `IsKMS` the KMS condition in the strip form at zero field, `IsErgodic` says that a state is extreme among all translation-invariant states, and `stateSpin` is `ω(S_0)`. The four definitions at the end are the parts of Theorem 1.4 and Corollary 1.5, for the theorem that has one `β₀` for all of them.

## The theorems

They are in `HeisenbergDyson/MainTheorems.lean`, with the formulas written out.

| Paper | Lean |
|---|---|
| Theorem 1.1, (1.12) to (1.14) | `theorem_1_1_free_energy` |
| Dyson's correction in dimension 3 | `dyson_correction` |
| Corollary 1.2, (1.15) | `corollary_1_2_internal_energy` |
| Theorem 1.3 (1) | `theorem_1_3_analyticity` |
| Theorem 1.3 (2), (1.16) to (1.18) | `theorem_1_3_magnetization` |
| Theorem 1.3 (3), (1.19) | `theorem_1_3_susceptibility` |
| Dimensions 3 and 4, text after (1.19): the leading term for small `β h`, with its error, for `β^{-a} ≤ β h ≤ 1` | `susceptibility_dimension_three`, `susceptibility_dimension_four` |
| Dimensions 3 and 4, text after (1.19): both terms | `susceptibility_two_terms_three`, `susceptibility_two_terms_four` |
| (1.13) and (1.17) with the exponent `σ` itself | `free_energy_at_sigma`, `magnetization_at_sigma` |
| Theorem 1.4 (1), (1.20) | `theorem_1_4_spherical_law` |
| Theorem 1.4 (2), (1.21) | `theorem_1_4_ergodic_radius` |
| Corollary 1.5 (1), (1.22) | `corollary_1_5_zeros` |
| Corollary 1.5 (2), (1.23) | `corollary_1_5_langevin` |
| Theorem 1.4 and Corollary 1.5 with one `β₀` | `theorem_1_4_and_corollary_1_5` |
| The facts of Section 1.1 | `spin_relations`, `pressure_exists`, `one_sided_derivatives`, `constants_positive`, `polylog_and_zeta`, `ideal_integrals_converge` |
| Nearest neighbors in dimension 3, the constants | `nearest_neighbor_constants` |
| Convexity in `β`, before Corollary 1.2 | `convex_in_beta` |
| Not printed: an ergodic KMS state exists for every `β > 0` | `ergodic_kms_state_exists` |

## How the proofs go

The files named here are in `HeisenbergDyson/`.

- **The exchange loops live on a time mesh** (`Mesh`, `MeshPressure`, `FieldIdentity`). The paper uses loops in continuous time. Here time is cut into rounds, a round is a list of layers, and each layer exchanges two slots with a small probability. Only the resulting numbers go to the limit of fine meshes. So no point process in continuous time is needed. `FieldIdentity` is Theorem 2.1 on the mesh.
- **Sections 3 to 6** (`Charts`, `NashDecay`, `RangePins`, `GoodEvent`, `Side`, `Dir`, `TreeSum`, `ScalarMean`, `OneSlot`, `MeshReturn`). With high probability few strands come close to the walk of a fresh hole. For such a picture the capacity comparison bounds the difference to a free walk, and `ScalarMean` averages it. `MeshReturn` is Theorem 6.4 for fine meshes.
- **Section 7** (`FieldTheorem`, `FromComparison`, `SigmaExpansion`, `Specializations`, `SectionOne`). The comparison is summed over the slots and integrated over the fugacity. This gives Theorem 1.1, Corollary 1.2 and the leading errors in Theorem 1.3.
- **Section 8** (`DiscStable`, `SpinZeros`, `AnalyticPressure`, `OneMagnon`). The partition polynomial has no zeros in the open unit disc. This gives analyticity and, with the one-magnon coefficient, the factor `z²`.
- **Section 9** (`TorusPins`, `TorusMesh`, `Transverse`, `Tilt`, `OrderRefine`, `CrossTilt`, `Collar`, `ReplicaRate`, `ReplicaMoments`, `Selection`, `Rate`, `Order`). The estimates on large tori give the transverse estimate (9.7), the exponential moments (9.17), and with random fields and holomorphic functions one radius for all ergodic KMS states at zero field and large `β`.
- **Section 10** (`SphericalModel…`, `KMSEquilibrium`, `SphericalFinal`). The order on the torus gives the spherical law, the zeros and the crossover. A translation-invariant KMS state is an equilibrium state in the sense of the variational principle.

In three places of Section 9 the proof takes another way than the paper:

1. **No equilibrium states of several copies.** The products of two copies (`CrossTilt`) are bounded on finite tori, by the convexity of `log Tr exp` and the inequality of Golden and Thompson.
2. **No rotation of states.** The traces on the torus are invariant under rotations of all spins, so the rate function itself is turned (`RateFrames`).
3. **No extreme maximizer.** The equilibrium states with the largest mean spin form a face, and averages over boxes have no fluctuations in such a face (`FaceAverage`).

## Points where Lean says it differently

- **The constants.** The theorems say that thresholds `β₀` and constants `K` exist. They give no numbers. As printed, `β₀` does not depend on `σ'`, and `K` does. Theorems with different names may have different thresholds, and the largest one serves for all of them.
- **The two-term formulas** use `polylog (a + 1)` and `β ^ (-(a + 1))` with `a = (d + 2) / 2` or `a = d / 2`, which are the printed exponents.
- **Corollary 1.2** says that both one-sided derivatives of `β f(β, 0)` exist and satisfy (1.15).
- **Theorem 1.3 (1)** gives a holomorphic function `g` on the open unit disc with `g(e^{-β h}) = ∂_h p(β, h)` for all `h > 0`.
- **The susceptibility** is written with `deriv (deriv p)`. Both derivatives exist for `β > 0` and `h > 0` by Theorem 1.3 (1).
- **The zeros** are counted from `j = 0`, so the limit of `β V y_j` is `π (j + 1) / m`. The statement also says that every other zero has a larger absolute value than the first `K` pairs.
- **The dimension 4 formula** has the error `O(1/β)`. The paper prints the leading term without an error.
- **Theorem 1.4 (2) is about ergodic KMS states.** `ergodic_kms_state_exists` shows that there is one for every `β > 0`. The files `KMSExists` and `KMSErgodic` hold the proof: a limit of averaged Gibbs states of cubes is a translation-invariant KMS state, and an extreme point of the set of these states is ergodic.
