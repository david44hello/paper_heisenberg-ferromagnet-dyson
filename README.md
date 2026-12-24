# Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MMRAR.USSOC  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25579796  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25316904  
**Hexagon Math:** https://hexagonmath.org/2612.03284

## Abstract

We prove Dyson's first lattice free-energy correction through an explicit two-term low-temperature expansion, together with the full-lattice spin-wave comparison f(beta, h) = f_sw(beta, h) + O(exp(-2 beta h) beta^(-(d+4)/2 - sigma')) for every 0 < sigma' < 1/(800d), uniformly in h >= 0, for the isotropic quantum Heisenberg ferromagnet on Z^d, for every d >= 3, every spin S in (1/2)N, and every symmetric finite-range generating coupling J. At zero field this resolves Dyson's T^(7/2) correction in three dimensions and improves the leading-order bound of Correggi, Giuliani, and Seiringer (2015). We also prove real-analyticity of the pressure on h > 0, uniform-in-field Bloch and Dyson magnetization laws, the first rigorous two-term low-temperature longitudinal susceptibility (isolating the sqrt(pi/u) and log(1/u) Goldstone divergences in d = 3, 4), the finite-range spherical magnetization law for every d >= 3 and ergodic KMS radius equality, and convergence of the first scaled Lee-Yang zeros with exact Langevin crossover. The proof combines an exact Bernoulli seam-pin field identity via determinant row-multilinearity, a damped finite-range capacity comparison, Lee-Yang Cauchy-Chebyshev differentiation, and a fixed-thickness collar repair for isolated cube corners.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/main/lean (Theorems 1.1, 1.3, and 1.4, Corollaries 1.2 and 1.5, and selected facts and formulas from Sections 1.1 and 1.2, stated as 26 theorems and checked with lake comparator using nanoda 0.4.32). They are proved for the model itself, in every dimension d ≥ 3 and for all spins and couplings of this paper, using only Lean's three standard axioms, and no result from the literature is assumed. One of the 26 theorems is not printed here: for every β > 0 there is an ergodic KMS state at zero field, so Theorem 1.4 (2) speaks about states that exist. Some of the definitions and estimates come from the public Lean library that belongs to [Ope26a]. The Lean files of this paper also prove Proposition 7.2 and Lemma 7.3. The other numbered results of Sections 2 to 7 are not all stated there as they are printed. Not formalized are Table 1, Figures 1 and 2, the comparison with the literature, and the discussion in Section 11. In several places the Lean proof takes another way than the text, above all in Section 9. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions. Names and numbers in square brackets are those of the paper's reference list.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000169&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heisenberg-ferromagnet-dyson/

## Contents

- `paper/heisenberg_ferromagnet_dyson_v3.pdf`: the paper (v3, 71 pages).
- `paper/heisenberg_ferromagnet_dyson_v3.tex`: its LaTeX source.
- `paper/figures/fig1_heisenberg_landscape.pdf, paper/figures/fig2_mechanisms.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:54:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
