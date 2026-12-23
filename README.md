# Dyson's (1956) Free-Energy Correction Holds for Quantum Heisenberg Ferromagnets

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25316904](https://doi.org/10.5281/zenodo.25316904)).

The paper is about the isotropic quantum Heisenberg ferromagnet on `ℤ^d` at low temperature, for every dimension `d ≥ 3`, every spin `S = 1/2, 1, 3/2, …` and every symmetric ferromagnetic coupling of finite range, with `J(0) = 0`, that connects the lattice. It proves the first two terms of the free energy and of the magnetization, uniformly in the magnetic field `h ≥ 0`, with the correction that Dyson predicted in 1956. It also proves two terms of the longitudinal susceptibility, the spherical law of the magnetization at zero field in the limit of large even tori, the length of the mean spin in every ergodic equilibrium state at zero field, and the position of the first Lee–Yang zeros.

What is in this repository:

- `lean/`: the definitions, the theorems of the paper and their proofs, in Lean 4 with Mathlib.
- `LICENSE`, `NOTICE`: the terms of use, the source of the files in `lean/OAI/`, and the files with proofs adapted from other libraries.

All main theorems of the paper (Theorems 1.1, 1.3 and 1.4, Corollaries 1.2 and 1.5) are proved for the model itself, without any hypothesis taken from the literature.

Start with the [README of the `lean` folder](lean/README.md).

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
