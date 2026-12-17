# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MegathrustSlipGauge.isPerpProj_exists` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_2_from_continuum` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_2_unique_continuation` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_blocks` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_eigenvalues` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_inv_pos` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_mmatrix` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_3_shadow` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm1_4` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_1_attained` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_1_convex_compact` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_1_zero_gap` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_2_every_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_2_excludes_zero` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm2_2_weak` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_1` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_2_strong` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_2_weak` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_3` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_3_general` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_anull_closed_convex` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_attained` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm3_tail_values` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm4` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm4_expansion` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm4_minimizer` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_1` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_coaxial` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_event` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_joint` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_2_kappa_zero` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MegathrustSlipGauge.thm5_tail_values` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
