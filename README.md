# Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults

Lean 4 formalization of Theorems 1 to 5 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25327995](https://doi.org/10.5281/zenodo.25327995)).

How strongly is a subduction fault locked near the trench, and what can positions measured at the surface prove about it? The paper answers with convex optimization in place of smoothing. Its mathematics has five theorems: on the elastic stiffness matrix of a buried fault, on dual certificates for bounds on the slip, on a test that no relocking up to the plate rate can disturb, on the range of predictions that fit the data, and on an upper bound for the smallest effective viscosity on the active voxels of a model of the mantle.

**Nothing is taken from the literature as a hypothesis.** All theorems are proved from the definitions, with Lean's three standard axioms. This includes the continuum elasticity of Theorem 1: that a displacement without strain on a connected set is a rigid motion, the principle of minimum potential energy, and unique continuation for solutions of the elastic equations with constant isotropic moduli.

**What is given in Theorem 1:** the equilibrium displacements for the slip functions. The theorems hold for all such displacements, and Lean proves that the stiffness matrix does not depend on the choice. That they exist is not proved in Lean.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 28 theorems. It imports Mathlib only. The library in `lean/MegathrustSlipGauge/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

**Theorem 1.** Let $`\Omega`$ be an open set in $`\mathbb R^3`$ with an elasticity tensor $`C(x)`$ that is measurable, bounded, symmetric and uniformly positive definite. Let $`\Gamma\subset\Omega`$ be a buried fault: a bounded measurable surface of finite area at a depth of at least some $`z_0>0`$, whose closure has volume zero, with a measurable unit normal $`n`$ and a measurable unit thrust direction $`e`$ orthogonal to $`n`$. Let the cut domain $`\Omega\setminus\overline\Gamma`$ be connected. Let $`\psi_1,\dots,\psi_N`$ be linearly independent slip functions, and let $`u_i`$ be displacements of finite energy that tend to zero at infinity, with the jumps $`-\psi_ie`$. Put $`K_{ij}=\int\varepsilon(u_i):C:\varepsilon(u_j)`$.

1. The matrix $`K`$ is symmetric and positive definite, and $`\frac12s^\top Ks`$ is the elastic energy of $`\sum s_iu_i`$ (`thm1_1`). It is the same for all choices of the equilibrium displacements (`thm1_1_unique`).
2. For constant isotropic moduli with $`\mu>0`$ and $`3\lambda+2\mu>0`$, slip functions $`\psi_i\ge0`$ a connected cut domain of the whole space, and equilibrium displacements of the whole space and of the half-space, the free surface softens the body: $`K_{HS}\prec K_{WS}`$, and $`(S_{HS})_{ii}<(S_{WS})_{ii}`$ for $`S=A^{-1}K`$, $`A_i=\int_\Gamma\psi_i`$ (`thm1_2`).
3. If all $`A_i>0`$ and $`S=A^{-1}K`$ has no positive entry off the diagonal, then $`S`$ is a nonsingular M-matrix, $`S^{-1}`$ is positive on irreducible blocks, and the stress shadow of a frictionless zone, driven by nonnegative slip, is nonnegative (`thm1_3_mmatrix`, `thm1_3_inv_pos`, `thm1_3_shadow`).
4. Under the condition of 3, if the shadow exceeds the plate rate somewhere, then a cap at the plate rate forces a negative stressing rate at some node of the zone (`thm1_4`).

**Theorem 2.** Let the covariance $`\Sigma`$ be positive definite. For the set $`F_\rho`$ of slip rates $`0\le s\le V_{pl}`$, $`Ss\ge0`$ whose misfit to the data is at most $`\rho`$: it is convex and compact, linear functions attain their minimum and maximum on it if it is not empty, and every dual witness gives a lower bound. Under Slater's condition, for at least one patch, $`V_{pl}>0`$ and $`\rho>0`$, there is no duality gap, and every valid lower bound has a dual witness (six theorems `thm2_…`).

**Theorem 3.** Let $`L`$ be invertible with $`\Sigma=LL^\top`$. For the distance $`Z`$ of the data to the null set, measured in the norm $`\|L^{-1}\,\cdot\,\|`$, the set of all sums of afterslip, relocking up to a cap and a frame offset: the null set is closed and convex, the distance is attained for a relocking cap that is not negative, for one geometry whose dip-slip cone lies in the afterslip cone, $`V_{pl}>0`$ and $`\Delta t>0`$ the relocking is absorbed by a shift, for a cap that is not negative dual witnesses give lower bounds and one of them is exact, and $`P(Z\ge\sqrt{D_{eff}}+t)\le e^{-t^2/2}`$ for $`t>0`$ if the true value lies in the null set and the noise is centered Gaussian with covariance $`LL^\top`$ (seven theorems `thm3_…`).

**Theorem 4.** Let $`\Sigma`$ be positive definite, $`V_{pl}\ge0`$ and $`\Delta>0`$. The profile region, the set of all slip rates $`0\le s\le V_{pl}`$, $`Ss\ge0`$ with $`\chi^2\le\chi^2_{\min}+\Delta`$, is a compact convex set of the form $`F_\rho`$, and all its predictions lie within $`\sqrt\Delta`$ of the best one in the norm $`\|\Sigma^{-1/2}\,\cdot\,\|`$ (`thm4_minimizer`, `thm4`).

**Theorem 5.** The test of Theorem 3 holds with viscous strain in a cone with the opening $`\kappa\ge0`$ around the coseismic stress (`thm5_1`). The joint program for afterslip, relocking and viscous strain bounds the misfit after the multiplication with $`L^{-1}`$ and the orthogonal projection onto $`(\mathrm{col}\,L^{-1}R)^\perp`$, which removes the frame offsets. For positive voxel volumes $`V_v`$ it is convex, also for $`\kappa=0`$ (`thm5_2_convex`), and for $`\kappa\ge0`$ its minima exist if it has a feasible point (`thm5_2_attained`). Let moreover $`t>0`$ and $`\Delta t>0`$, and let the coseismic stress $`\|\sigma'_{0,v}\|`$ be positive on every active voxel. If the true parameters satisfy the caps and lie in the cone, and the observations are their prediction plus a frame offset and centered Gaussian noise with covariance $`LL^\top`$, then with probability at least $`1-e^{-t^2/2}`$ and for $`I_{\min}>0`$ the smallest effective viscosity, that is, the smallest value of $`\Delta t\,\|\sigma'_{0,v}\|/(2\|\varepsilon_v\|_F)`$ on the active voxels, is at most $`\Delta t\sum V_v\|\sigma'_{0,v}\|/(2I_{\min})`$ (`thm5_2`, and `thm5_2_moment` for the form with the seismic moment and a positive shear modulus). For one voxel that relaxes as a Maxwell body with positive shear modulus, viscosity and coseismic stress at fixed total strain, without viscous strain at the start, this effective viscosity is at least the true viscosity, and it tends to it for short times (`thm5_2_maxwell`).

**Not covered:** the data analyses, the solver runs and the tables, also the numerical result on stress transfer in three dimensions (Section 6.3). They are computations, not theorems. The existence of the equilibrium displacements is not proved, they are given in Theorem 1. The guide in the folder `lean` lists a few smaller parts.

The guide in the folder [`lean`](lean/README.md) explains the definitions and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
