# Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/RWEGH.WJEJG  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25548863  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327995  
**Hexagon Math:** https://hexagonmath.org/2612.05141

## Abstract

Estimates of how strongly a subduction megathrust is locked near the trench, and of how the mantle relaxes after a great earthquake, usually rest on smoothing regularizers and assumed viscosity laws, so it is unclear what surface geodesy alone can certify. We give regularization-free answers based on convex duality. First, for finite-energy slip bases on a buried open fault (continuous piecewise-bilinear functions that vanish on the fault edge), we prove that the Galerkin stiffness matrix is symmetric positive definite and that, for homogeneous isotropic moduli, the traction-free surface strictly softens it in the Loewner order (K_HS ≺ K_WS). Second, we replace smoothing by the stress-shadow polytope {0 ≤ s ≤ V_pl·1, S_HS·s ≥ 0}, prove zero duality gap and dual lower-bound certificates for the resulting second-order cone programs, and prove a dimension-free prediction-space bound for Δχ² profile regions. Third, we give a test of afterslip against the data that is immune to unknown plate relocking and to a six-parameter reference-frame difference, with the Borell–TIS tail bound P(Z ≥ √D_eff + t) ≤ exp(−t²/2), and extend it to viscous strain confined to cones around the coseismic stress, which yields a conditional upper bound on an effective mantle viscosity. On 2011–2020 Tohoku-oki data (209 onshore GNSS stations of GEONET and 6 seafloor GPS-acoustic sites, GNSS-A), onshore data alone stay below a Borell–TIS excess of 5 for correlated noise lengths of 25–100 km (+2.59 to +4.51), while the six seafloor sites raise it to +16.01 to +20.04, and to +11.08 on the most conservative combined cone. Relaxation confined to the continental mantle wedge is rejected at Borell–TIS tail level p ≤ 4.2×10⁻³ when viscous strain is aligned with the coseismic stress, but not at misalignment κ = 0.25. In synthetic benchmarks and in forecasts anchored to Cascadia and Nankai data, seafloor GNSS-A narrows the bounds on shallow locking and stressing by 55.8–85.8%.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_megathrust-slip-gauge/tree/main/lean (all parts of Theorems 1 to 5, stated as 28 theorems and checked with lake comparator using nanoda 0.4.32). They are proved under their stated hypotheses using only Lean's three standard axioms, and no result from the literature is assumed. In Theorem 1(1)–(2) the equilibrium displacements for the slip functions are given. Lean proves that the strain and the stiffness matrix do not depend on their choice, but not that the displacements exist. In Theorem 1(2) the slip functions are nonnegative, as in Section 2.1. The jump across the fault is defined by Green's formula. That it is the difference of the two traces, and the second formula for K_Omega, with the traction, are not formalized. In Theorem 5 the viscous strain of a voxel is given by its five coordinates in the orthonormal basis of the text, and the comparison with Maxwell viscosity is for one voxel at fixed total strain. The effect of stress transfer in three dimensions, the data analyses, the solver runs, and the tables are not formalized. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000274&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_megathrust-slip-gauge/

## Contents

- `paper/megathrust_slip_gauge_v3.pdf`: the paper (v3, 21 pages).
- `paper/megathrust_slip_gauge_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- The companion verification archive stays with version 2 on Zenodo: https://doi.org/10.5281/zenodo.25454814 .
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_megathrust-slip-gauge/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_megathrust-slip-gauge/blob/main/timestamps/v2/SHA256SUMS.txt) (34 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_megathrust-slip-gauge/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_megathrust-slip-gauge/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:31:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
