# Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/MMRAR.USSOC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25542514  
**Zenodo Concept DOI:** [10.5281/zenodo.25316904](https://doi.org/10.5281/zenodo.25316904)

This repository contains the frozen manuscript (`v2`), public LaTeX source (including figures), and Lean 4 formalization companion (`lean/`, including `lean/comparator/`) for *Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets*.

## Paper Results

For the isotropic quantum Heisenberg ferromagnet on $`\mathbb{Z}^d`$ with every dimension $`d \ge 3`$, every spin $`S \in \tfrac{1}{2}\mathbb{N}`$, and every symmetric finite-range generating coupling $`J`$, the manuscript establishes:

- **Theorem 1.1:** Explicit two-term low-temperature free-energy expansion ($`T^{(d+2)/2} + T^{(d+4)/2}`$, resolving Dyson's 1956 $`T^{7/2}`$ first lattice free-energy correction in three dimensions) together with the full-lattice spin-wave comparison $`f_{S,J}(\beta, h) = f_{S,J}^{\mathrm{sw}}(\beta, h) + O(e^{-2\beta h}\beta^{-(d+4)/2 - \sigma'})`$ for every $`0 < \sigma' < 1/(800d)`$, uniformly in $`h \ge 0`$ (genuine spin-wave scattering at order $`T^5`$ remains open).
- **Corollary 1.2:** Leading thermal internal energy density $`u_{S,J}^{\pm}(\beta) - e_0(S, J) = \tfrac{d}{2}\kappa_{S,J}\zeta(\tfrac{d+2}{2})\beta^{-(d+2)/2} + O(\beta^{-(d+3)/2 - \sigma/2})`$ for both one-sided zero-field derivatives.
- **Theorem 1.3:** Real-analyticity of the pressure on $`h > 0`$, uniform-in-field Bloch ($`T^{d/2}`$) and Dyson ($`T^{(d+2)/2}`$, i.e., $`T^{5/2}`$ in 3D; scattering at $`T^4`$ remains open) magnetization laws with full-lattice remainder $`O(e^{-2\beta h}\beta^{-(d+2)/2 - \sigma'})`$, and the two-term low-temperature longitudinal susceptibility $`\chi_{S,J}(\beta, h)`$ isolating the $`\sqrt{\pi/u}`$ (3D) and $`-\log(1 - e^{-u})`$ (4D) Goldstone divergences on $`1 - e^{-\beta h} \ge \beta^{-a}`$ ($`0 < a < \sigma`$).
- **Theorem 1.4 & Corollary 1.5:** All-dimensional finite-range zero-field spherical magnetization law on growing even periodic tori, equality of spontaneous magnetization radii $`\|\omega(\mathbf{S}_0)\|_2 = m_{S,J}(\beta)`$ across all translation-ergodic KMS states (via a fixed-thickness collar repair for isolated cube corners), convergence of the first $`K`$ pairs of scaled Lee–Yang zeros to $`\pm i(\pi j/m + o(1))/(\beta V)`$, and exact Langevin crossover.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 5 of 10 checked statements are proved unconditionally (constants of Section 1.1, the Gaussian expansions of Section 7, a general derivative estimate for Section 8, the connectivity step of Section 9, and one check of the inputs), and 5 (including Theorems 1.1, 1.3, and 1.4, Corollary 1.2, and Corollary 1.5 without one limit for bounded fields) are proved from facts about the Gibbs states and their limits that this paper proves by hand, in part from cited results, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1, 1.3, and 1.4 and Corollaries 1.2 and 1.5 are not formalized as stated.

Step by step:

- **Unconditional (`PROVED`):** Finite-range dispersion stiffness/coercivity and 3D nearest-neighbor Dyson constants (`t01`); finite Bernoulli seam-pin matrix algebra, determinant row-multilinearity, and $`0 < z < 1`$ Schur complement with $`z \uparrow 1`$ limit (`t02`); exact energy-contraction transfer, discrete Duhamel identity, Nash aggregation, and exponent estimates (`t03`); Gaussian heat-kernel and polylogarithm expansions (`t04`); cycle-product binomial/log ingredient and convex internal-energy engine (`t05`); unit-disk polynomial log-derivative bound, torus plane-wave frequency-sum limit, and Cauchy–Chebyshev differentiation (`t06`); isolated-corner counterexample, collar Laplacian core-connectivity, and Klein inequality (`t08`); and $`\sinh(mt)/(mt)`$ simple zeros, Langevin identities, and operator Duhamel commutator bound (`t09`).
- **Conditional (`PROVED GIVEN`):** The thermodynamic conclusions for the free energy, internal energy, magnetization, susceptibility, spherical law, and Lee–Yang zeros (`t02`, `t03`, `t05`, `t07`, `t09`) are proved conditionally in Lean as deductions from four explicit, satisfiable model interfaces (`FiniteExposureData`, `DampedCapacityInputs`, `ThermodynamicLeeYangModel`, and `SphericalKMSModel`; inhabitance witnessed in `nv`). The probabilistic Gibbs-state estimates and the identification of the physical equilibrium states remain in the paper.

See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the theorem-by-theorem mapping and boundary disclosures.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/heisenberg_ferromagnet_dyson_v2.pdf` | Frozen `v2` manuscript PDF (71 pages) |
| `paper/heisenberg_ferromagnet_dyson.tex` | Public LaTeX source for `v2` (with `paper/figures/`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`HeisenbergFerromagnet`, `10` compared declarations, `0` custom axioms) |
| `lean/comparator/` | Frozen `Challenge.lean` statement lock and `Solution.lean` re-exports (`lean/comparator.json` with `nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## How to Verify

From `lean/`:

```bash
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
lake build HeisenbergFerromagnet Challenge Solution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
