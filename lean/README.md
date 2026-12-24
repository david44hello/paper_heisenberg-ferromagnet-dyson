<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000169](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000169&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heisenberg-ferromagnet-dyson/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets

This folder proves the main theorems of the paper: Theorems 1.1, 1.3 and 1.4 and Corollaries 1.2 and 1.5. The paper's link is on the front page of this repository.

- **What is assumed.** Nothing. No theorem has a hypothesis that stands for a result of the literature, and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are the only axioms.
- **The objects are the real ones.** The Hamiltonian is the matrix of the model on a finite set of sites. The pressure is the limit over the cubes `{-N, …, N}^d`, and the existence of this limit is a theorem here. Equilibrium states are KMS states on the algebra of quasi-local observables, for the dynamics that is the limit of the finite volumes.
- **Every coupling of the paper is covered:** all `d ≥ 3`, all spins `S = ℓ / 2` with `ℓ ≥ 1`, and every symmetric `J ≥ 0` with `J 0 = 0` and finite support that generates `ℤ^d`.
- **Not formalized:** the comparison with the literature. The lemmas and propositions of Sections 2 to 10 are not all stated one by one. Where a proof takes another way, they are not needed.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the results with their Lean theorems. The one file with open proofs is `RegistryChallenge.lean`. It states the theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

## The folders

| Folder | Content |
|---|---|
| `HeisenbergDyson/` | `Definitions.lean` holds all definitions that the theorems use, `MainTheorems.lean` the theorems. The other files are the proofs for the model. |
| `HeisenbergFerromagnet/` | The constants of Section 1.1, the expansion of the ideal gas, and general estimates. It was published with version 2 of the paper, `Core/Basic.lean` is shorter now. |
| `OAI/` | 127 files of OpenAI's library `openai/math` on the nearest-neighbor model, see `../NOTICE`. The algebra of quasi-local observables and its states come from there. |

Version 2 of this library took facts about the Gibbs states as inputs of its theorems (the structures `ThermodynamicLeeYangModel` and `SphericalKMSModel`). These structures are still used inside the proofs. They are now filled with the pressure and the tori of the model, so they are no longer an assumption.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`. The files in `OAI/` come from another library with the same license, and three files in `HeisenbergDyson/` adapt proofs of such libraries; see `../NOTICE`.
