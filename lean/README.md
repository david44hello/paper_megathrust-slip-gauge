# Lean proofs: stress-shadow polytopes, Farkas separation and viscoelastic cones for subduction megathrusts

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_megathrust-slip-gauge).

This folder proves in Lean 4, with Lean's mathematical library, selected finite-dimensional results of Theorems 1–5 of the paper: the M-matrix conclusions, stress shadows and overshoot unloading of Theorem 1(3)–(4) under the Z sign condition; strong duality and self-certifying dual witnesses for the stress-shadow polytope (Theorem 2); the relocking-shift equivalence, the certified Farkas dual bound and the Gaussian tail `P(Z_Farkas ≥ √D_eff + t) ≤ exp(−t²/2)` for null sets closed under frame translates (Theorem 3); the prediction-space bound for profile regions (Theorem 4); and, for Theorem 5, the tail for the misalignment-cone null set and the effective-viscosity proxy ceilings for the potency infima. Theorem 1(1)–(2) are proved for the finite Galerkin energy matrices, taking facts of continuum elasticity as explicit hypotheses.

What is proved, and what is taken as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan` (<https://lean-lang.org/install/>), with Bash, Python 3, Git and `sha256sum`.
2. In this folder, run

   ```bash
   bash scripts/check.sh
   ```

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

   ```text
   Audited 35 distinct declarations across 35 mapped rows (3 unmapped).
   PASS Published AUDIT.md matches the permitted axiom reports.
   PASS Build, source scan and mapped declaration audit.
   ```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
