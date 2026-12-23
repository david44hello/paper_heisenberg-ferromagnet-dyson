# Kernel axiom audit

Lean reported dependencies for 26 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HeisenbergDyson.constants_positive` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.convex_in_beta` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.corollary_1_2_internal_energy` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.corollary_1_5_langevin` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.corollary_1_5_zeros` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.dyson_correction` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.ergodic_kms_state_exists` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.free_energy_at_sigma` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.ideal_integrals_converge` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.magnetization_at_sigma` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.nearest_neighbor_constants` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.one_sided_derivatives` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.polylog_and_zeta` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.pressure_exists` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.spin_relations` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.susceptibility_dimension_four` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.susceptibility_dimension_three` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.susceptibility_two_terms_four` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.susceptibility_two_terms_three` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_1_free_energy` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_3_analyticity` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_3_magnetization` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_3_susceptibility` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_4_and_corollary_1_5` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_4_ergodic_radius` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeisenbergDyson.theorem_1_4_spherical_law` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
