# Notes on the audit

- `AUDIT.md` is written by `python3 scripts/audit.py --markdown` from Lean's own axiom reports. Every theorem of `CLAIM_MAP.tsv` depends on `propext`, `Classical.choice` and `Quot.sound` only.
- **No theorem has a hypothesis from the literature.** The hypotheses are the coupling `C` with (1.1) and `d ≥ 3`, the ranges of `β`, `h`, `σ'` and `a`, and in Theorem 1.4 (2) that the state is an ergodic KMS state.
- **Values that Lean fills in.** In Lean a division by zero of real numbers is 0, a sum or an integral that does not converge is 0, a limit that does not exist and a derivative of a function that is not differentiable have arbitrary fixed values. The table says for the main places why this does not change a meaning.

| Value | Where | Why it is a real value |
|---|---|---|
| `pressure`, `freeEnergy` | all theorems | The limit over the cubes exists for all `β > 0` and all real `h` (`pressure_exists`). |
| `magnetization` | Theorems 1.3, 1.4 | It is the right derivative at `h = 0` (`one_sided_derivatives`), and the derivative for `h > 0` exists by Theorem 1.3 (1). |
| `susceptibility` | Theorem 1.3 (3) | The pressure is analytic for `h > 0` (Theorem 1.3 (1)). |
| `idealMagnonDensity`, `idealFreeEnergy` | (1.12), (1.16) | Both integrals converge, also at `h = 0` (`ideal_integrals_converge`). At the single point `k = 0` the integrand has an arbitrary value, which does not change the integral. |
| `polylog`, `zetaReal` | the expansions | The series converge where they are used (`polylog_and_zeta`). |
| `polylog` at `h > 0` | (1.19) | There `z < 1`. |
| `quarticConst`, `kappa` | the expansions | `D` is positive definite, so its inverse and its determinant are the real ones (`constants_positive`). |
| `dynamics` | KMS states | The dynamics of the cubes converges (first part of `theorem_1_4_ergodic_radius`). |
| divisions by `m`, `sinhSinc`, `langevinMag`, `langevinSusc` | Corollary 1.5 | The theorems say that `m > 0`, and the values at 0 are the continuous ones. |
| `gibbsExpectation`, `torusExpectation` | Theorem 1.4, Corollary 1.5 | The partition function is positive for real fields. The definitions take the real part of a trace. The real part is the value itself, because the observables in the theorems are self-adjoint. |

- **Not an empty statement.** Theorem 1.4 (2) speaks about ergodic KMS states. `ergodic_kms_state_exists` shows that there is one for every `β > 0`.
- **Not formalized:** the comparison with the literature. The lemmas and propositions of Sections 2 to 10 are not all stated one by one, see `WHAT_TO_READ.md`.
