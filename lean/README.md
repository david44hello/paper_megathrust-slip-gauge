# Lean 4 formalization: Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults

This folder proves Theorems 1 to 5 of the paper. Theorem 1 (1), (2) is about displacements of finite energy of an elastic body in $\mathbb{R}^3$ with a fault. The other theorems are about finite matrices, second-order cone programs and Gaussian noise.

- **No hypothesis from the literature.** That a displacement without strain on a connected set is a rigid motion, the principle of minimum potential energy, and unique continuation for constant isotropic moduli are proved here.
- **Given in Theorem 1:** the equilibrium displacements. Their existence is not proved in Lean. The strain does not depend on the choice up to a set of volume zero, and the stiffness matrix does not depend on it at all. This is a theorem.
- **Not covered:** the data analyses, the solver runs and the tables of the paper, the existence of the equilibrium displacements, which are given in Theorem 1, and a few smaller parts that [WHAT_TO_READ.md](WHAT_TO_READ.md) lists.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the 28 compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
