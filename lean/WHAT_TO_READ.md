# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the finite-dimensional results of Theorems 1–5 of the paper on stress-shadow polytopes, relocking-immune Farkas separation and viscoelastic misalignment cones for subduction megathrusts, with the omissions listed below. The definitions are in [MegathrustSlipGauge/Defs/Model.lean](MegathrustSlipGauge/Defs/Model.lean) and the statements, one theorem per claim, in [MegathrustSlipGauge/Paper/Statements.lean](MegathrustSlipGauge/Paper/Statements.lean). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each claim of the paper to its Lean theorem.

Every theorem below is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No other axiom and no cited result is assumed. Theorem 1(1) and 1(2) take facts of continuum elasticity as explicit hypotheses of their statements (see below).

## The objects

Vectors are finite real families and matrices are real matrices; inequalities between vectors are entrywise.

- `eNorm v` is the Euclidean norm; `mahal Σ v = √(vᵀΣ⁻¹v)` is the whitened norm `‖Σ^{-1/2}v‖₂`.
- `basisAvg A K = A⁻¹K` is the basis-averaged stiffness matrix `S` with `A = diag(A₁, …, A_N)`; `gram U` is the Galerkin energy matrix `Kᵢⱼ = ⟨U eᵢ, U eⱼ⟩` of a linear slip-to-strain map `U` into a real inner product space (the elastic energy product).
- `IsZMatrix S`: off-diagonal entries `≤ 0`. `IsNonsingMMatrix S`: a Z-matrix that is invertible with `S⁻¹ ≥ 0` (Berman and Plemmons, Theorem 6.2.3, condition N38).
- `shadow S p s = −S_AA⁻¹ S_AB s_B` for the zone `A = {i | p i}`.
- `kmech Vpl S` is the polytope `K_mech⁺ = {s : 0 ≤ s ≤ Vpl·1, S s ≥ 0}`; `feasRho` is `F_ρ`; `IsDualWitness` and `dualBound` are the dual witness and dual value of Theorem 2; `chi2` is `χ²`.
- `anull` is the null set `A_null` of Theorem 3 (members `m`, afterslip rays, patches, frame parameters `θ` with any number of columns of `R`); `farkasDist L N y = inf_{u ∈ N} ‖L⁻¹(y − u)‖₂` is `Z_Farkas`; `IsPerpProj P W` says that `P` is the orthogonal projector onto `(col W)⊥`; `dEff R = D − rank R`.
- The noise is `L η` with `η` standard Gaussian (`stdGauss`, the product of standard normals), so its covariance is `Σ = LLᵀ`.
- `InViscoCone act κ a` is the misalignment cone in orthonormal coordinates `a v : Fin 5 → ℝ` of each voxel's viscous eigenstrain (first basis element along the coseismic deviatoric stress); `viscoCone` is the closure of its image `C_visco^CD(κ)` under the linear map `G_vol`; `frob a v = ‖ε_v‖_F`.

## Proved

Theorem 1:

- (1) The Galerkin energy matrix is symmetric and `E(s) = ½sᵀKs = ½‖Us‖²`; it is positive definite when `U` has zero kernel (`thm1_1`).
- (2) `K_WS − K_HS` is positive definite and `(S_HS)ᵢᵢ < (S_WS)ᵢᵢ` for every `i` (`thm1_2`).
- From more primitive continuum inputs, `K_WS ≻ 0`, `K_WS − K_HS ≻ 0` and `(S_HS)ᵢᵢ < (S_WS)ᵢᵢ` (`thm1_2_from_continuum`); its unique-continuation step: a nonnegative integrable energy density that is real analytic on a connected open domain and has positive total energy has positive energy on every nonempty open subregion (`thm1_2_unique_continuation`, for a measure that gives positive mass to every nonempty open set, as volume does).
- (3) For `K ≻ 0` and `A > 0`, every eigenvalue of `S = A⁻¹K` is real and positive (`thm1_3_eigenvalues`); if `S` is a Z-matrix it is a nonsingular M-matrix (`thm1_3_mmatrix`), `(S⁻¹)ᵢⱼ > 0` whenever `j` is reachable from `i` in the interaction graph, so `S⁻¹ > 0` on each irreducible block (`thm1_3_inv_pos`), `S_AA⁻¹ ≥ 0` and `−S_AB ≥ 0` (`thm1_3_blocks`), and a frictionless zone driven by `s_B ≥ 0` has `s_A = −S_AA⁻¹S_AB s_B ≥ 0` (`thm1_3_shadow`).
- (4) For `K ≻ 0`, `A > 0` and `S = A⁻¹K` a Z-matrix: if a shadow value exceeds `Vpl`, the cap `s_A ≤ Vpl` forces a negative stressing rate at some node of `A` (`thm1_4`); no sign condition on `s_B` is needed.

Theorem 2: `F_ρ` is convex and compact (`thm2_1_convex_compact`) and, when `F_ρ` is nonempty, `min` and `max` of `cᵀs` are attained (`thm2_1_attained`); every dual witness gives `cᵀs ≥ L` on `F_ρ` (`thm2_2_weak`), and a positive bound for `c = S_HSᵀa_A` excludes zero average shallow stressing (`thm2_2_excludes_zero`); under Slater's condition the minimum equals a dual value for `c` and the maximum is the negative of a dual value for `−c` (`thm2_1_zero_gap`), and every valid lower bound is the value of a dual witness (`thm2_2_every_bound`).

Theorem 3: orthogonal projectors exist (`isPerpProj_exists`); `A_null` is closed and convex (`thm3_anull_closed_convex`) and, for `Vpl·Δt ≥ 0`, `Z_Farkas` is attained on it (`thm3_attained`); (1) when the dip-slip cone lies in the afterslip cone, the single-geometry relocking-shift equivalence (`thm3_1`); (2) every dual-feasible `(w, μ)` gives `Z_Farkas ≥ wᵀu_obs − Vpl·Δt·1ᵀμ` (`thm3_2_weak`) and some dual-feasible pair attains `Z_Farkas` (`thm3_2_strong`); (3) `P(Z_Farkas ≥ √D_eff + t) ≤ exp(−t²/2)` for every `t > 0` and every null set that contains `u₀` and is closed under frame translates `u + Rθ` (`thm3_3_general`), in particular for `A_null` (`thm3_3`).

Theorem 4: the minimizer `s*` of `χ²` over `K_mech⁺` exists (`thm4_minimizer`); `χ²(s) ≥ χ²_min + ‖Σ^{-1/2}G(s − s*)‖²` for every `s ∈ K_mech⁺` (`thm4_expansion`); the profile region is `F_ρ` with `ρ = √(χ²_min + Δχ²)`, is compact and convex, and satisfies `‖Σ^{-1/2}G(s − s*)‖₂ ≤ √Δχ²` (`thm4`).

Theorem 5: (1) `A_null + C_visco^CD(κ)` is convex and satisfies the bound of Theorem 3(3) (`thm5_1`); (2) the true field meets the whitened misfit constraint except with probability at most `exp(−t²/2)` (`thm5_2_event`); the effective-viscosity proxy ceiling (`thm5_2`) and its coaxial form with the moment identity (`thm5_2_coaxial`); `‖ε_v‖_F = α_{v,1}` at `κ = 0` (`thm5_2_kappa_zero`); for the joint program, the potency infima satisfy `I_min^∥ ≤ I_min`, are equal at `κ = 0`, and outside an event of probability at most `exp(−t²/2)` give each proxy ceiling whenever its own infimum is positive (`thm5_2_joint`).

Selected printed tail values: for selected displayed excesses `Z` of Sections 4 and 6, Lean checks that `exp(−Z²/2)` is at most the listed numerical bound `q`, and that `1 − e^{−4.5} ≈ 98.89%` (`thm3_tail_values`, `thm5_tail_values`); these are inequalities between numbers, not certificates of the data.

## Taken as given

Theorem 1(1) and 1(2) are conditional reductions on the finite Galerkin matrices. Lean's library has no continuum linear elasticity (Korn rigidity on exterior domains, the trace space `H^{1/2}_{00}(Γ)`, real analyticity of Navier solutions). These facts enter as explicit hypotheses of the statements:

- `thm1_1`: the slip-to-strain map has zero kernel (from Korn rigidity on the connected cut domain, decay at infinity and linear independence of the basis).
- `thm1_2_from_continuum`: independent slip jumps, zero whole-space strain forces zero jump (Korn rigidity), the trial field (the whole-space field restricted to the half-space) is admissible, the half-space field is in weak equilibrium, and the energy density is nonnegative, integrable and real analytic on the connected cut domain, with the stated energy integrals. It does not assert `K_HS ≻ 0` from these alone.
- `thm1_2`: Minimum Potential Energy (`sᵀK_HS s` is at most the half-space energy of the whole-space field), the split of the whole-space energy over `{z ≥ 0}` and `{z < 0}`, and strictly positive energy in `{z < 0}` for `s ≠ 0`.

## Scope

- Theorem 5's joint program is stated over an abstract admissible parameter set; its cap encoding, convexity and attainment are not asserted. The statement concerns the potency infima.
- Standing assumptions made explicit: `Vpl > 0`, `ρ > 0` and at least one patch for Theorem 2's strong duality; `Vpl, Δt > 0` for Theorem 3(1); `Vpl·Δt ≥ 0` for Theorem 3(2); `Σ` positive definite; `L` invertible.
- Theorem 5(2): a voxel with zero strain has infinite proxy viscosity; the statement says that some active voxel with positive strain has proxy at most `η_eff^max`, which is the printed infimum statement.
- Not formalized: the two-node illustration in the proof of Theorem 1(4) and one tail value of Section 4.2.
- The numerical computations (quadrature refinement, solver optima and certificates, Monte Carlo counts, margin audits; Tables 1–6) are not mathematical claims and are not formalized.

## Where the Lean proof takes another route

- Theorem 1(3): Lean proves inverse-nonnegativity directly. If `Sx ≥ 0`, the negative part `x⁻` satisfies `x⁻ᵀKx⁻ ≤ 0` by the Z-sign pattern, so `x⁻ = 0`. The paper cites the M-matrix theory of Berman and Plemmons.
- Theorem 2, strong duality: Lean separates the open misfit ball from the points with a better objective, then separates a closed cone of affine inequalities. Only the misfit constraint needs strict slack, so stiffness rows with zero slack are allowed. This gives every lower witness directly. The paper invokes Slater's condition and Lagrangian duality.
- Theorem 3, closedness and 3(2): Lean proves that `A_null` is closed by reducing images of orthants to smaller faces and adding the compact relocking set. It constructs an optimal dual pair from the closest whitened residual, giving each patch's relocking budget to a maximizing geometry or leaving it unused. The paper invokes Fenchel–Rockafellar duality.
- Theorem 3(3): Lean bounds `Z_Farkas` by the norm of the projected noise and proves the Gaussian tail of that norm from the Gaussian density, Markov's inequality and the projection. The paper applies Borell's Gaussian concentration to the distance function.

## How the release was checked

Every check below ran on the Lean and comparator files of this release.

- A build from empty with `bash scripts/check.sh`, ending with the three lines shown in [README.md](README.md); `#print axioms` for every theorem lists exactly `propext`, `Classical.choice` and `Quot.sound`.
- Lean's kernel replay (`leanchecker`) of every module.
- Independent kernel checks of the export of all modules (56,652 records). All seven checker runs passed: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (bundled, and standalone 0.4.32; two runs of one implementation).
- `lake comparator` with the shipped configuration and with NanoDa 0.4.32, each in standard and `--paranoid` mode: all four runs end with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
