# Kernel axiom audit

Lean reported dependencies for 36 distinct declarations in 36 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MegathrustSlipGauge.isPerpProj_exists` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_1_example` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_1_unique` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_blocks` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_eigenvalues` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_inv_pos` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_mmatrix` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_shadow` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_4` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_4_example` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_1_attained` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_1_convex_compact` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_1_zero_gap` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_2_every_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_2_excludes_zero` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_2_weak` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_2_strong` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_2_weak` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_3` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_3_general` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_anull_closed_convex` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_attained` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_tail_values` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm4` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm4_expansion` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm4_minimizer` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_1` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_attained` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_convex` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_maxwell` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_moment` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_tail_values` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
