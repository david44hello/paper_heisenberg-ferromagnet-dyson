# Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MMRAR.USSOC  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25607609  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25316904  
**Hexagon Math:** https://hexagonmath.org/2612.03284

## Abstract

At zero field and low temperature T, the free energy of a three-dimensional quantum Heisenberg ferromagnet is expected to follow a series in powers of T. The first term, of order T^(5/2), comes from Bloch's theory of independent spin waves (1930) and was proved for nearest neighbors by Correggi, Giuliani, and Seiringer (2015). In 1956 Dyson computed the next term, of order T^(7/2), which arises because the spin waves live on a lattice. We prove that Dyson's term is correct. The proof covers every dimension d ≥ 3, every spin, and every symmetric, translation-invariant ferromagnetic coupling of finite range that connects the whole lattice, and it is uniform in the magnetic field. We also prove the two-term expansion of the magnetization. At zero field and at each sufficiently low temperature, we show that the magnetization per site of a large torus of even side has, in the limit, a fixed length and a uniformly distributed direction. Both results on the magnetization were known at zero field for nearest neighbors in dimension three. The proof expresses the magnetization through the return probability of a random walk among obstacles, which is almost that of a free walk.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/main/lean (Theorems 1.1, 1.3, and 1.4, Corollaries 1.2 and 1.5, and selected facts and formulas from Sections 1.1 and 1.2, stated as 26 theorems and checked with lake comparator using nanoda 0.4.32). They are proved for the model itself, in every dimension d ≥ 3 and for all spins and couplings of this paper, using only Lean's three standard axioms, and no result from the literature is assumed. One of the 26 theorems says that for every β > 0 there is an ergodic KMS state at zero field (Section F.5), so Theorem 1.4 (2) speaks about states that exist. Some of the definitions and estimates come from the public Lean library that belongs to [Ope26a]. The Lean files of this paper also prove Proposition 4.2 and Lemma 4.3. The other numbered results of Sections 2 to 4 and of Appendices B to E are not all stated there as they are printed. Not formalized are Table 1, the figures, the comparison with the literature, the discussion in Section 8, and two statements of Section 1.2 that are new in version 4: the leading term of the susceptibility in weaker fields (after Theorem 1.3; Lean proves the formulas there for β^(-a) ≤ βh ≤ 1 with a < σ), and the mean of the two-point function in infinite volume (after Theorem 1.4). In several places the Lean proof takes another way than the text, above all in Appendix F. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions. The files in lean/ name the sections, statements and formulas of version 3: its Sections 3, 4, 5, 6 and 9 are now Appendices B to F, and its Sections 7, 8, 10 and 11 are now Sections 4, 5, 7 and 8. Names and numbers in square brackets are those of the paper's reference list.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000169&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heisenberg-ferromagnet-dyson/

## Contents

- `paper/heisenberg_ferromagnet_dyson_v4.pdf`: the paper (v4, 79 pages).
- `paper/heisenberg_ferromagnet_dyson_v4.tex`: its LaTeX source.
- `paper/figures/fig1_terms_known_and_proved.pdf, paper/figures/fig2_susceptibility.pdf, paper/figures/fig3_loops.pdf, paper/figures/fig4_collar.pdf`: the figures.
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
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:18:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
