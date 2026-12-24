# What to read

This guide explains what the Lean files prove about *Seafloor GPS Catches What Land GPS Misses on Giant Earthquake Faults* and where to look.

## The short version

1. The theorems of the paper are in `MegathrustSlipGauge/Paper/Theorems.lean`, under their numbers.
2. All definitions for the five theorems are in `MegathrustSlipGauge/Defs/Model.lean`: first the elastic body with a fault, then the matrices and cones, then the joint program of Theorem 5 (2).
3. Steps of the proofs, two examples and some printed numbers are in `MegathrustSlipGauge/Paper/Remarks.lean`.

To trust the result, read the first two files. Lean checks the rest.

## The definitions for Theorem 1 (1), (2)

- **Body and fault.** The body `Ω` is an open set in `Space`, the three-dimensional Euclidean space. The third coordinate is the depth. `Fault` is a bounded measurable surface $\Gamma$ of finite area at a depth of at least $z_0 > 0$, whose closure has volume zero, with measurable unit fields $n$ and $e$ that are orthogonal to each other. `F.cut Ω` is the cut domain $\Omega\setminus\overline\Gamma$, and `F.area` is the area measure, the normalized Hausdorff measure of dimension two on $\Gamma$.
- **Displacements.** `IsDisplacement Ω F u E g` says that `u` is a displacement of finite energy with the strain `E` and the jump `g`: `E` is symmetric and square integrable, `u` is locally integrable in $\Omega$ and tends to zero at infinity up to a set of volume zero, `g` is integrable on $\Gamma$, and Green's formula holds for all smooth symmetric tensor fields $\Phi$ with compact support in $\Omega$:

  $$\int_{\Omega\setminus\overline\Gamma} E:\Phi + \int_{\Omega\setminus\overline\Gamma} u\cdot\operatorname{div}\Phi = -\int_\Gamma (g\otimes n):\Phi\, dA.$$

  For $\Phi$ with support in the cut domain this is the definition of the weak strain. For the other $\Phi$ it says that the traces of $u$ on the two sides of the fault differ by $g$, if $\Gamma$ is a piecewise smooth surface with an edge and $n$ is its unit normal.
- **Elasticity.** `IsElasticityTensor Ω C`: measurable, bounded, with the major and minor symmetries, and uniformly positive definite on symmetric tensors. It may depend on the point. `isotropic lam mu` is the isotropic tensor with constant moduli.
- **Equilibrium.** `IsEquilibrium` says that the virtual work $\int \varepsilon(u):C:\varepsilon(v)$ is zero for every displacement $v$ of finite energy without a jump. These $v$ are free on the plane $z = 0$, so this contains the condition of zero traction there.
- **Stiffness.** `stiffness Ω F C E` is $K_{ij} = \int \varepsilon(u_i):C:\varepsilon(u_j)$, and `basisAvg A K` is $S = A^{-1}K$ for areas $A_i \ne 0$. `slipJump F ψ` is the jump $-\psi e$. `IsIndependentSlip` says that the slip functions are linearly independent up to sets of area zero.

## The definitions for the other theorems

Vectors are finite real families, and inequalities between vectors hold in every component.

- `IsZMatrix`, `IsNonsingMMatrix`: no positive entry off the diagonal, and in addition an inverse with nonnegative entries (Berman and Plemmons, Theorem 6.2.3, condition N38). `shadow S p s` is $-S_{AA}^{-1}S_{AB}s_B$ for the zone $A = \{i : p\,i\}$, if $S_{AA}$ is invertible.
- `kmech` is the stress-shadow polytope, `feasRho` is $F_\rho$, `IsDualWitness` and `dualBound` are the dual witness and its value, `chi2` is $\chi^2$.
- `anull` is the null set $A_{null}$ of Theorem 3, `farkasDist L N y` is the distance $\inf_{u\in N}\|L^{-1}(y-u)\|$ for a nonempty set $N$ and an invertible matrix $L$, `IsPerpProj P W` says that $P$ is the orthogonal projector onto the complement of the column space of $W$, and `dEff R` is $D - \operatorname{rank} R$. The noise is $L\eta$ with a standard Gaussian vector $\eta$, so its covariance is $LL^\top$.
- `InViscoCone act kap a` is the misalignment cone, in orthonormal coordinates `a v : Fin 5 → ℝ` of the viscous strain of each voxel. The first coordinate is the one along the coseismic stress. On every active voxel the first coordinate is not negative, and the norm of the other four is at most `kap` times the first one. On the other voxels all coordinates are zero. `viscoCone` is the closure of its image in the space of observations.
- `JointModel` has the data of the joint program. `Admissible` says that all coefficients of afterslip and relocking are nonnegative, that on each patch the afterslip, summed over the members and the two rake rays, is at most `smax`, that the relocking, summed over the members, is at most `rmax`, and that the viscous strain lies in the cone. `feasible` adds the bound on the misfit, and `potency`, `coaxialPotency` are the two functions that are minimized.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Proof, in the folder `Proofs` |
| --- | --- | --- |
| Theorem 1 (1) | `thm1_1`, `thm1_1_unique` | `ContinuumMain`, `ContinuumLinear`, `Rigid`, `Affine` |
| Theorem 1 (2) | `thm1_2` | `ContinuumMain`, `NavierContinuation`, `WeakHarmonic`, the folder `Analysis` |
| Theorem 1 (3), (4) | `thm1_3_mmatrix`, `thm1_3_inv_pos`, `thm1_3_shadow`, `thm1_4` | `Elastic` |
| Theorem 2 (1) | `thm2_1_convex_compact`, `thm2_1_attained`, `thm2_1_zero_gap` | `Profile`, `StrongDuality` |
| Theorem 2 (2) | `thm2_2_every_bound`, `thm2_2_weak`, `thm2_2_excludes_zero` | `StrongDuality`, `Witness` |
| Theorem 3, the null set and its distance | `thm3_anull_closed_convex`, `thm3_attained` | `Attainment`, `FiniteCone`, `Relocking` |
| Theorem 3 (1) | `thm3_1` | `Attainment` |
| Theorem 3 (2) | `thm3_2_weak`, `thm3_2_strong` | `Witness`, `Farkas` |
| Theorem 3 (3) | `thm3_3_general`, `thm3_3` | `Noise` |
| Theorem 4 | `thm4_minimizer`, `thm4` | `Profile` |
| Theorem 5 (1) | `thm5_1` | `Relocking`, `Noise` |
| Theorem 5 (2) | `thm5_2_convex`, `thm5_2_attained`, `thm5_2`, `thm5_2_moment`, `thm5_2_maxwell` | `JointProgram`, `Viscosity`, `Maxwell` |

## How the proof of Theorem 1 (1), (2) goes

1. **Linearity.** Green's formula is linear in $(u, E, g)$, so $\sum s_iu_i$ is a displacement with the jump $-\sum s_i\psi_ie$, and $s^\top Ks$ is twice its elastic energy.
2. **A displacement without strain is a rigid motion** (`Rigid.exists_rigid_motion`). For a test function $\chi$ the integrals $\int u_i\,\partial_k\partial_l\chi$ are symmetric in $k, l$ and antisymmetric in $i, k$, so they vanish. So $u$ is affine on small balls, and by unique continuation it is, up to a set of volume zero, the same affine map on the whole connected cut domain.
3. **A rigid motion has no jump** (`IsDisplacement.jump_eq_zero`). Its left-hand side in Green's formula is zero, because the fault has volume zero. So $\sum s_i\psi_i = 0$ almost everywhere on $\Gamma$, and $s = 0$. This proves part (1).
4. **Minimum potential energy.** The whole-space displacement, restricted to the half-space, minus the half-space displacement has no jump. So the two energies on the half-space differ by the energy of the difference.
5. **Unique continuation** (`NavierContinuation`). If the whole-space displacement had no strain for $z < 0$, then $\operatorname{div}u$ and then every component of the strain would be weakly harmonic in the cut domain and zero on an open set, so zero everywhere. By steps 2 and 3 this gives $s = 0$. The continuation theorem for elliptic inequalities is proved with a Carleman estimate in the folder `Analysis`.

## Where the Lean proof differs from the paper

- **Theorem 1.** The paper works with the trace space $H^{1/2}_{00}(\Gamma)$. In Lean the jump is defined by Green's formula, and no trace space is needed. The slip functions are any linearly independent functions for which the displacements exist. In part (2) they are also nonnegative. The paper uses that solutions are real analytic, and Lean uses a Carleman estimate.
- **Theorem 1 (3).** Lean proves directly that the inverse has nonnegative entries. If $Sx \ge 0$, then the negative part $x^-$ satisfies $(x^-)^\top Kx^- \le 0$, so it is zero. The paper cites the theory of M-matrices.
- **Theorem 2.** Lean separates convex sets directly. Only the bound on the misfit has to hold strictly at one point. The paper refers to Lagrangian duality.
- **Theorem 3.** Lean proves that the null set is closed by reducing cones to their faces, and it builds an exact dual witness from the closest point. For part (3) it bounds the distance by the norm of the projected noise and computes the Gaussian tail of this norm. The paper refers to Fenchel–Rockafellar duality and to Borell's inequality.

## What is not covered

- The existence of the equilibrium displacements. The paper takes it from the theory of the trace space. Lean has one example of a displacement of finite energy with a jump, for which all hypotheses of Theorem 1 (1) hold (`thm1_1_example`). It is not claimed to be in equilibrium.
- That the jump in Green's formula is the difference of the two traces for a piecewise smooth fault. This explains the definition and is not used.
- That the displacement itself is unique. Lean has it for the strain, which is all that the stiffness matrix needs.
- The second formula for $K_{ij}$ in Section 2.1, with the traction on the fault. It is not part of Theorem 1.
- That the trace-free symmetric tensors have an orthonormal basis of five elements whose first one lies along the coseismic stress. In Theorem 5 the viscous strain of a voxel is given by its coordinates in such a basis.
- The amplification of the effective viscosity by stress transfer in three dimensions, which Theorem 5 (2) mentions. It is a numerical result of Section 6.3. Lean has the comparison with Maxwell viscosity for one voxel (`thm5_2_maxwell`).
- The numerical parts of the paper: quadrature, solver optima, Monte Carlo counts, audits and Tables 1 to 6.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
