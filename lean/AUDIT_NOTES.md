# Notes on scope

## Assumptions

No file declares an axiom, and no theorem has a published theorem as a hypothesis. The hypotheses are the assumptions of the paper about the data.

| Theorem of the paper | What is given |
| --- | --- |
| Theorem 1 (1) | the fault, a connected cut domain, the elasticity tensor, linearly independent slip functions, and one displacement of finite energy for each of them |
| Theorem 1 (2) | the same with nonnegative slip functions, and for each of them equilibrium displacements of the whole space and of the half-space |
| Theorem 1 (3), (4) | a positive definite matrix $K$ and positive areas $A_i$ for which $A^{-1}K$ is a Z-matrix |
| Theorem 2 | a positive definite covariance. For strong duality also $V_{pl} > 0$, $\rho > 0$, at least one patch, and Slater's condition |
| Theorem 3 | an invertible matrix $L$ with $\Sigma = LL^\top$, and a relocking cap that is not negative |
| Theorem 4 | $V_{pl} \ge 0$, a positive definite covariance, a minimizer of $\chi^2$ (it exists by `thm4_minimizer`), and $\Delta > 0$ |
| Theorem 5 | the assumptions of Theorem 3, an opening $\kappa \ge 0$ of the cone, positive voxel volumes, positive stress on the active voxels, and true parameters that satisfy the caps and lie in the cone. For the comparison with Maxwell viscosity a solution of the relaxation equation of one voxel |

## Existence of the displacements in Theorem 1

The paper says in Section 2.1 that every slip function in $H^{1/2}_{00}(\Gamma)$ has a unique equilibrium displacement. In Lean the displacements are given. `thm1_1_example` shows that the hypotheses of Theorem 1 (1) can hold together: a flat disc, a smooth slip function, and a displacement that is zero above the plane of the disc and not zero below the disc. A slip function without a displacement of finite energy, for example a piecewise constant one, does not satisfy the hypotheses, and the theorem says nothing about it. This is also the case in the paper, where such functions have infinite energy.

## Conventions

- **Half-space.** The paper writes $z \ge 0$. In Lean the half-space is the open set $z > 0$. The plane $z = 0$ has volume zero, so all energy integrals are the same.
- **Fault.** Lean asks only that $n$ and $e$ are measurable unit fields, orthogonal to each other. The theorems hold for all of them. The unit normal of a piecewise smooth surface is the case of the paper.
- **Limit at infinity.** The displacement is small outside a large ball up to a set of volume zero. For continuous displacements this is the usual limit.
- **Local integrability.** The displacement is integrable near every point of $\Omega$, also near the fault. By Korn's inequality on each side of the fault every displacement of the paper has this property.
- **Theorem 1 (1) for equilibrium displacements.** Symmetry, positive definiteness and the energy formula hold for all displacements of finite energy with the given jumps. The last clause of `thm1_1` says that $\sum s_iu_i$ is in equilibrium if all $u_i$ are.
- **Theorem 2 (1).** `thm2_1_zero_gap` gives a point of $F_\rho$ and a dual witness with the same value. By weak duality (`thm2_2_weak`) the point is a minimizer and the witness is optimal.
- **Theorem 3 (3).** `thm3_3_general` holds for every null set that contains the true value and is closed under frame offsets. It need not be closed or convex.
- **Theorem 5 (2).** An active voxel with true strain zero has infinite effective viscosity. The theorem names an active voxel with positive true strain whose viscosity is at most the bound. So the infimum over the active voxels is at most the bound.
- **Default values.** Lean gives a value to every expression, for example 0 to the integral of a function that is not integrable. The integrands in Theorem 1 are integrable, because the strains are square integrable, the elasticity tensor is bounded, the displacements are locally integrable and the jumps are integrable. The matrix $L$ is invertible and the covariance is positive definite in every theorem that uses their inverse. The infimum in `farkasDist` is over a nonempty set of numbers that are not negative in every theorem that uses it. The minima in `thm3_1`, `thm5_2` and `thm5_2_moment` are least elements of sets, not infima. The denominators in Theorem 5 are positive.
