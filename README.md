# Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026; wording update, mathematics and Lean source unchanged from `v1`)  
**Zenodo DOI:** [`v2`: 10.5281/zenodo.25454814](https://doi.org/10.5281/zenodo.25454814) · [`v1`: 10.5281/zenodo.25327996](https://doi.org/10.5281/zenodo.25327996) · [Latest version: 10.5281/zenodo.25327995](https://doi.org/10.5281/zenodo.25327995)

This repository contains the frozen manuscript ([`paper/megathrust_slip_gauge_v2.pdf`](paper/megathrust_slip_gauge_v2.pdf), `v2`), public LaTeX source ([`paper/megathrust_slip_gauge_v2.tex`](paper/megathrust_slip_gauge_v2.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`, unchanged from `v1`) for *Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults*.

## Summary

Estimates of shallow subduction megathrust locking and postseismic mantle relaxation typically rely on smoothing regularizers and assumed viscosity laws. Using convex duality and conforming finite-energy slip bases on a buried open fault, the Galerkin stiffness matrix is proved symmetric positive definite and strictly softened in the Loewner order by a traction-free half-space (`K_HS ≺ K_WS` for homogeneous isotropic moduli). Replacing smoothing by the stress-shadow polytope `{0 ≤ s ≤ V_pl 1, S_HS s ≥ 0}` yields zero duality gap, dual lower-bound certificates for second-order cone programs, and a dimension-free prediction-space bound for `Δχ²` profile regions. A relocking- and six-parameter reference-frame-immune afterslip test with a Borell–TIS Gaussian tail bound extends to viscoelastic strain cones around the coseismic stress, giving conditional upper bounds on effective mantle viscosity. On 2011–2020 Tohoku-oki data (`209` onshore GEONET GNSS stations and `6` seafloor GNSS-A sites), onshore data alone stay below a Borell–TIS excess of `5` (`+2.59` to `+4.51` across `25–100` km correlation lengths), while the six seafloor sites raise the excess to `+16.01` to `+20.04` (`+11.08` on the most conservative combined cone); in synthetic benchmarks and Cascadia/Nankai forecasts, seafloor GNSS-A narrows shallow locking and stressing bounds by `55.8–85.8%`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/megathrust_slip_gauge_v2.pdf` | Frozen `v2` manuscript PDF (20 pages; MD5 `c8f997bb794a304cf3db9e7b8caf02fd`) |
| `paper/megathrust_slip_gauge_v2.tex` | Public LaTeX source for `v2` (MD5 `028e450ced95b8d4df0aa710c2048834`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`35` mapped declarations across `16` `.lean` files, `0` custom axioms, `0` cited axioms; byte-identical to `v1`) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`; byte-identical to `v1`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

The main results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; `35` mapped declarations across `16` `.lean` files: `32` unconditional and `3` conditional on explicit continuum-elasticity hypotheses). Specifically, the formalization covers the analytic continuation step and parts `(3)–(4)` of Theorem 1, Theorems 2–4, and the Gaussian tail and viscosity bounds for the potency infima in Theorem 5 unconditionally, and the matrix conclusions of Theorem 1(1)–(2) given explicit continuum-elasticity hypotheses. The two-node illustration in the proof of Theorem 1(4), one Section 4.2 tail value, and the empirical GNSS/GNSS-A data analyses and synthetic forecasts of Tables 1–6 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (34 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:20:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
