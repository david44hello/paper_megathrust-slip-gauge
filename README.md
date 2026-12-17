# Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/megathrust_slip_gauge_v1.pdf`](paper/megathrust_slip_gauge_v1.pdf), `v1`), public LaTeX source ([`paper/megathrust_slip_gauge.tex`](paper/megathrust_slip_gauge.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults*.

## Summary

Estimates of shallow subduction megathrust locking and postseismic mantle relaxation typically rely on smoothing regularizers and assumed viscosity laws. Using convex duality and conforming finite-energy slip bases on a buried open fault, the Galerkin stiffness matrix is proved symmetric positive definite and strictly softened in the Loewner order by a traction-free half-space (`K_HS ≺ K_WS` for homogeneous isotropic moduli). Replacing smoothing by the stress-shadow polytope `{0 ≤ s ≤ V_pl 1, S_HS s ≥ 0}` yields zero duality gap, dual lower-bound certificates for second-order cone programs, and a dimension-free prediction-space bound for `Δχ²` profile regions. A relocking- and six-parameter reference-frame-immune afterslip test with a Borell–TIS Gaussian tail bound extends to viscoelastic strain cones around the coseismic stress, giving conditional upper bounds on effective mantle viscosity. On 2011–2020 Tohoku-oki data (`209` onshore GEONET GNSS stations and `6` seafloor GNSS-A sites), onshore data alone stay below a Borell–TIS excess of `5` (`+2.59` to `+4.51` across `25–100` km correlation lengths), while the six seafloor sites raise the excess to `+16.01` to `+20.04` (`+11.08` on the most conservative combined cone); in synthetic benchmarks and Cascadia/Nankai forecasts, seafloor GNSS-A narrows shallow locking and stressing bounds by `55.8–85.8%`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/megathrust_slip_gauge_v1.pdf` | Frozen `v1` manuscript PDF (21 pages) |
| `paper/megathrust_slip_gauge.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`35` mapped declarations across `16` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`35` mapped declarations across `35` mapped rows of `38` total rows: `32` unconditional + `3` conditional on explicit continuum-elasticity hypotheses, `0` custom axioms, `0` cited axioms; `2` rows not formalized + `1` not counted remain in paper):** The finite-dimensional bounds are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and checked with `lake comparator` using `nanoda 0.4.32`. They cover the analytic continuation step and parts `(3)–(4)` of Theorem 1, Theorems 2–4, and the Gaussian tail and viscosity bounds for the potency infima in Theorem 5; the matrix conclusions of Theorem 1(1)–(2) use explicit continuum-elasticity hypotheses. The two-node illustration in the proof of Theorem 1(4), one Section 4.2 tail value, and the numerical runs of Tables 1–6 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
