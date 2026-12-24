/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Challenge file for the registry

The definitions are those of the file `MegathrustSlipGauge/Defs/Model.lean`, word for word. The theorems
are stated here with open proofs. `RegistrySolution.lean` imports the library, which proves them
under the same names.
-/

@[expose] public noncomputable section

namespace MegathrustSlipGauge

section

/-!
# Definitions: finite-energy displacements of an elastic body with a fault

The continuum objects of Theorem 1 (1) and (2). The body is an open set `Ω` of the three-dimensional
space, for example the whole space or the half-space `z > 0`. The plane `z = 0` has volume zero, so
the energy integrals over `z ≥ 0` and over `z > 0` agree. The fault is a surface `Γ` in `Ω`.

* A displacement `u` with the strain `E = ε(u)` and the jump `g` across the fault is described by
  Green's formula on the cut domain `Ω \ closure Γ`: for all smooth symmetric tensor fields `Φ` with
  compact support in `Ω`,
  `∫ E : Φ + ∫ u · div Φ = - ∫_Γ (g ⊗ n) : Φ dA`.
  For `Φ` with support in the cut domain the right-hand side is zero, and this is the definition of
  the weak strain. If `Γ` is a piecewise smooth surface with an edge and `n` is its unit normal, then
  for the other `Φ` it says that the difference of the two traces of `u` on `Γ` is `g`, the trace on
  the side to which `n` points minus the other one.
* The displacement has finite energy if `E` is square integrable. The jump is integrable on `Γ`. The
  displacement tends to zero at infinity, up to a set of volume zero.
* It is in equilibrium if the virtual work vanishes for all displacements of finite energy without a
  jump. They are free on the plane `z = 0`, so this contains the condition of zero traction there.
-/

open MeasureTheory Set
open scoped ContDiff

/-- The three-dimensional space. The third coordinate is the depth `z`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A tensor of order two, given by its components. -/
abbrev Tensor := Fin 3 → Fin 3 → ℝ

/-- The product `e : f = ∑ e_ij f_ij` of two tensors. -/
def ddot (e f : Tensor) : ℝ := ∑ i, ∑ j, e i j * f i j

/-- The product `u · div Φ = ∑ u_i ∂_j Φ_ij` at the point `x`, for a smooth tensor field `Φ`. -/
def dotDiv (u : Space) (Φ : Space → Tensor) (x : Space) : ℝ :=
  ∑ i, ∑ j, u i * fderiv ℝ Φ x (EuclideanSpace.single j 1) i j

/-- A smooth symmetric tensor field with compact support in the open set `Ω`. -/
structure IsTestTensor (Ω : Set Space) (Φ : Space → Tensor) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  compact : HasCompactSupport Φ
  support : tsupport Φ ⊆ Ω
  symm : ∀ x i j, Φ x i j = Φ x j i

/-- A buried **fault**: a bounded measurable surface `Γ` of finite area at a depth of at least
`z₀ > 0`, whose closure has volume zero, with a measurable unit normal `n` and a measurable unit thrust
vector `e` that is orthogonal to `n`. Lean asks only that `Γ` is a bounded measurable set of finite area and that `n` is
a measurable field of unit vectors. The theorems hold for every such field, and the unit normal of a
piecewise smooth surface is the case of the paper. -/
structure Fault where
  /-- The surface `Γ`. -/
  surface : Set Space
  /-- The unit normal `n`, on the hanging-wall side. -/
  normal : Space → Space
  /-- The unit thrust vector `e`. -/
  thrust : Space → Space
  measurable_surface : MeasurableSet surface
  bounded : Bornology.IsBounded surface
  buried : ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ x ∈ surface, z₀ ≤ x 2
  null_closure : volume (closure surface) = 0
  finite_area : Measure.euclideanHausdorffMeasure 2 surface ≠ ⊤
  measurable_normal : Measurable normal
  measurable_thrust : Measurable thrust
  norm_normal : ∀ x ∈ surface, ‖normal x‖ = 1
  norm_thrust : ∀ x ∈ surface, ‖thrust x‖ = 1
  orthogonal : ∀ x ∈ surface, inner ℝ (thrust x) (normal x) = 0

namespace Fault

/-- The area measure on the fault: the Hausdorff measure of dimension two. -/
def area (F : Fault) : Measure Space :=
  (Measure.euclideanHausdorffMeasure 2).restrict F.surface

/-- The **cut domain** `Ω \ closure Γ`. -/
def cut (F : Fault) (Ω : Set Space) : Set Space := Ω \ closure F.surface

end Fault

/-- The half-space below the free surface `z = 0`. The depth `z` is positive in it. -/
def halfSpace : Set Space := {x | 0 < x 2}

/-- `u` is a **displacement of finite energy** of the body `Ω` with the strain `E` and the jump `g`
across the fault: `E` is symmetric and square integrable, `u` is locally integrable in `Ω`, also near
the fault, and tends to zero at infinity, and Green's formula holds. -/
structure IsDisplacement (Ω : Set Space) (F : Fault) (u : Space → Space) (E : Space → Tensor)
    (g : Space → Space) : Prop where
  locallyIntegrable : LocallyIntegrableOn u Ω
  symm : ∀ x i j, E x i j = E x j i
  square_integrable : MemLp E 2 (volume.restrict (F.cut Ω))
  decay : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (F.cut Ω), R ≤ ‖x‖ → ‖u x‖ ≤ ε
  integrable_jump : Integrable g F.area
  green : ∀ Φ : Space → Tensor, IsTestTensor Ω Φ →
    (∫ x in F.cut Ω, ddot (E x) (Φ x)) + ∫ x in F.cut Ω, dotDiv (u x) Φ x =
      -∫ x, ddot (fun i j => g x i * F.normal x j) (Φ x) ∂F.area

/-- The components `C_ijkl` of an elasticity tensor at one point. -/
abbrev Moduli := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- The product `e : C : f = ∑ C_ijkl e_ij f_kl`. -/
def energyForm (C : Moduli) (e f : Tensor) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, C i j k l * e i j * f k l

/-- An **elasticity tensor** on `Ω` that may depend on the point: measurable, bounded, symmetric, and
uniformly positive definite on the symmetric tensors. It is defined on the whole space. Only the last
condition is restricted to `Ω`. A tensor field on `Ω` can be extended by zero. -/
structure IsElasticityTensor (Ω : Set Space) (C : Space → Moduli) : Prop where
  measurable : Measurable C
  major : ∀ x i j k l, C x i j k l = C x k l i j
  minor : ∀ x i j k l, C x i j k l = C x j i k l
  bounded : ∃ B : ℝ, ∀ x i j k l, |C x i j k l| ≤ B
  positive : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω, ∀ e : Tensor, (∀ i j, e i j = e j i) →
    c * ddot e e ≤ energyForm (C x) e e

/-- The isotropic elasticity tensor with the moduli `lam` and `mu`:
`C_ijkl = lam δ_ij δ_kl + mu (δ_ik δ_jl + δ_il δ_jk)`. -/
def isotropic (lam mu : ℝ) : Moduli := fun i j k l =>
  lam * ((if i = j then 1 else 0) * (if k = l then 1 else 0)) +
    mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0))

/-- `u` with the strain `E` is an **equilibrium displacement** of finite energy with the jump `g`:
the virtual work `∫ ε(u) : C : ε(v)` is zero for every displacement `v` of finite energy without a
jump. For an elasticity tensor `C` the integral converges, because the strains are square
integrable. -/
structure IsEquilibrium (Ω : Set Space) (F : Fault) (C : Space → Moduli) (u : Space → Space)
    (E : Space → Tensor) (g : Space → Space) : Prop extends IsDisplacement Ω F u E g where
  virtual_work : ∀ (v : Space → Space) (G : Space → Tensor), IsDisplacement Ω F v G 0 →
    ∫ x in F.cut Ω, energyForm (C x) (E x) (G x) = 0

variable {ι : Type*}

/-- The **energy stiffness matrix** `K_ij = ∫ ε(u_i) : C : ε(u_j)` of displacements with the strains
`E i`. The integrals converge if `C` is bounded and the strains are square integrable. -/
def stiffness (Ω : Set Space) (F : Fault) (C : Space → Moduli) (E : ι → Space → Tensor) :
    Matrix ι ι ℝ :=
  fun i j => ∫ x in F.cut Ω, energyForm (C x) (E i x) (E j x)

/-- The jump `-ψ e` that belongs to the slip `ψ` in the direction of the thrust vector `e`. -/
def slipJump (F : Fault) (ψ : Space → ℝ) : Space → Space := fun x => -(ψ x • F.thrust x)

/-- The slip functions `ψ i` are **linearly independent** on the fault: only the zero combination
vanishes almost everywhere on `Γ`. -/
def IsIndependentSlip [Fintype ι] (F : Fault) (ψ : ι → Space → ℝ) : Prop :=
  ∀ s : ι → ℝ, (∀ᵐ x ∂F.area, ∑ i, s i * ψ i x = 0) → s = 0

end

section

/-!
# Definitions: finite-dimensional objects of the stress-shadow, Farkas and viscoelastic bounds

Vectors are finite real families `ι → ℝ`; matrices are `Matrix _ _ ℝ`; `*ᵥ` is the matrix-vector
product and `⬝ᵥ` the dot product. Inequalities between vectors are entrywise (`Pi.le`).

* `eNorm v` — the Euclidean norm `‖v‖₂ = √(v ⬝ᵥ v)`.
* `mahal Σ v` — the whitened norm `‖Σ^{-1/2} v‖₂ = √(vᵀ Σ⁻¹ v)` (for `Σ ≻ 0`).
* `IsZMatrix S` — all off-diagonal entries `≤ 0`.
* `IsNonsingMMatrix S` — a Z-matrix that is invertible with entrywise nonnegative inverse; this is the
  characterization (N38) of nonsingular M-matrices in Berman & Plemmons (1994), Thm 6.2.3.
* `basisAvg A K` — the basis-averaged shear-stiffness matrix `S = A⁻¹ K`, `A = diag(A₁,…,A_N)`,
  for areas `A_i ≠ 0`.
* `shadow S p s` — the frictionless stress shadow `s_A^shadow = -S_AA⁻¹ S_AB s_B` of the zone
  `A = {i | p i}`, `B` its complement, for an invertible block `S_AA`.
* `kmech Vpl S` — the stress-shadow polytope `{s : 0 ≤ s ≤ Vpl·1, S s ≥ 0}`.
* `feasRho …` — the SOCP set `F_ρ = {s ∈ K_mech : ‖Σ^{-1/2}(u_obs + G s)‖ ≤ ρ}` (for `Σ ≻ 0`).
* `dualBound …` — the dual value `-wᵀu_obs - ρ√(wᵀΣw) - Vpl·1ᵀβ`.
* `anull …` — the composite afterslip-plus-relocking-plus-frame null set `A_null`.
* `farkasDist L N y` — `inf_{u ∈ N} ‖L⁻¹(y - u)‖₂` (the statistic `Z_Farkas` at `u_obs = y`), for an
  invertible `L` and a nonempty `N`.
* `IsPerpProj P W` — `P` is the orthogonal projector onto `(col W)ᗮ`.
* `stdGauss κ` — the standard Gaussian measure on `ℝ^κ` (product of `N(0,1)`).
* `viscoCone …` — the closure of the image of the coseismic-stress-referenced misalignment cone in
  observation space.
-/

open Matrix MeasureTheory ProbabilityTheory

variable {ι κ ν α μ υ : Type*}

/-- The Euclidean norm `‖v‖₂ = √(v ⬝ᵥ v)` of a finite real vector. -/
def eNorm [Fintype ι] (v : ι → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- The whitened norm `‖Σ^{-1/2} v‖₂ = √(vᵀ Σ⁻¹ v)` (paper §3; `Σ ≻ 0`). -/
def mahal [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (v : κ → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (Sig⁻¹ *ᵥ v))

/-- Z-matrix: every off-diagonal entry is `≤ 0` (paper Thm 1(3)). -/
def IsZMatrix (S : Matrix ι ι ℝ) : Prop := ∀ i j, i ≠ j → S i j ≤ 0

/-- Nonsingular M-matrix, by the characterization (N38) of Berman & Plemmons (1994), Thm 6.2.3:
a Z-matrix that is invertible with entrywise nonnegative inverse. -/
def IsNonsingMMatrix [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) : Prop :=
  IsZMatrix S ∧ IsUnit S.det ∧ ∀ i j, 0 ≤ S⁻¹ i j

/-- Basis-averaged shear-stiffness matrix `S = A⁻¹ K` with `A = diag(A₁,…,A_N)` (paper §2.1), for
areas `A_i ≠ 0`. -/
def basisAvg [Fintype ι] [DecidableEq ι] (A : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (A i)⁻¹) * K

/-- The `A`-block of `S`: rows and columns in `A = {i | p i}`. -/
abbrev blockAA (S : Matrix ι ι ℝ) (p : ι → Prop) : Matrix {i // p i} {i // p i} ℝ :=
  S.submatrix Subtype.val Subtype.val

/-- The `A × B` block of `S`, `B = {j | ¬ p j}`. -/
abbrev blockAB (S : Matrix ι ι ℝ) (p : ι → Prop) : Matrix {i // p i} {j // ¬ p j} ℝ :=
  S.submatrix Subtype.val Subtype.val

/-- Frictionless stress shadow of the zone `A = {i | p i}` driven by `s_B`:
`s_A^shadow = -S_AA⁻¹ S_AB s_B` (paper Thm 1(3)), for an invertible block `S_AA`. -/
def shadow [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p] (s : ι → ℝ) :
    {i // p i} → ℝ :=
  -(((blockAA S p)⁻¹ * blockAB S p) *ᵥ (fun j : {j // ¬ p j} => s j.1))

/-- The stress-shadow polytope `K_mech⁺ = {s : 0 ≤ s ≤ Vpl·1, S_HS s ≥ 0}` (paper §3). -/
def kmech [Fintype ι] (Vpl : ℝ) (S : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {s | (∀ i, 0 ≤ s i ∧ s i ≤ Vpl) ∧ ∀ i, 0 ≤ (S *ᵥ s) i}

/-- `χ²(s) = ‖Σ^{-1/2}(u_obs + G s)‖²` (paper §5.1; `Σ ≻ 0`). -/
def chi2 [Fintype ι] [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (s : ι → ℝ) : ℝ :=
  (uobs + G *ᵥ s) ⬝ᵥ (Sig⁻¹ *ᵥ (uobs + G *ᵥ s))

/-- The SOCP feasible set `F_ρ = {s ∈ K_mech⁺ : ‖Σ^{-1/2}(u_obs + G s)‖ ≤ ρ}` (paper Thm 2;
`Σ ≻ 0`). -/
def feasRho [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) : Set (ι → ℝ) :=
  {s | s ∈ kmech Vpl S ∧ mahal Sig (uobs + G *ᵥ s) ≤ rho}

/-- Dual witness conditions of paper Thm 2(2): `w ∈ ℝ^D`, `α, β, γ ≥ 0` and
`G_uᵀ w + S_HSᵀ γ + α - β = c`. -/
def IsDualWitness [Fintype ι] [Fintype κ] (S : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (c : ι → ℝ)
    (w : κ → ℝ) (al be ga : ι → ℝ) : Prop :=
  0 ≤ al ∧ 0 ≤ be ∧ 0 ≤ ga ∧ Gᵀ *ᵥ w + Sᵀ *ᵥ ga + al - be = c

/-- The dual value `L = -wᵀu_obs - ρ√(wᵀΣw) - Vpl·1ᵀβ` of paper Thm 2(2). -/
def dualBound [Fintype ι] [Fintype κ] (Vpl : ℝ) (Sig : Matrix κ κ ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (w : κ → ℝ) (be : ι → ℝ) : ℝ :=
  -(w ⬝ᵥ uobs) - rho * Real.sqrt (w ⬝ᵥ (Sig *ᵥ w)) - Vpl * ∑ i, be i

/-- The composite afterslip-plus-relocking-plus-frame null set (paper §4.1, `A_null`):
`{∑ₘ G_after⁽ᵐ⁾ xₘ - ∑ₘ G_dip⁽ᵐ⁾ rₘ + R θ : xₘ ≥ 0, rₘ ≥ 0, ∑ₘ rₘ ≤ cap·1}` with
`cap = Vpl·Δt`; members `m : μ`, afterslip rays `α`, patches `ι`, frame parameters `ν`. -/
def anull [Fintype ι] [Fintype α] [Fintype ν] [Fintype μ] (Gaft : μ → Matrix κ α ℝ)
    (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ) (cap : ℝ) : Set (κ → ℝ) :=
  {u | ∃ (x : μ → α → ℝ) (r : μ → ι → ℝ) (θ : ν → ℝ),
    (∀ m, 0 ≤ x m) ∧ (∀ m, 0 ≤ r m) ∧ (∀ i, ∑ m, r m i ≤ cap) ∧
    u = ∑ m, Gaft m *ᵥ x m - ∑ m, Gdip m *ᵥ r m + R *ᵥ θ}

/-- The statistic `Z_Farkas = inf_{u ∈ N} ‖L⁻¹(y - u)‖₂` at observation `y` (paper Thm 3), for an
invertible `L` and a nonempty set `N`. -/
def farkasDist [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) (N : Set (κ → ℝ)) (y : κ → ℝ) :
    ℝ :=
  sInf ((fun u => eNorm (L⁻¹ *ᵥ (y - u))) '' N)

/-- `P` is the orthogonal projector onto `(col W)ᗮ`: symmetric, idempotent, kernel `col W`. -/
def IsPerpProj [Fintype κ] [Fintype ν] (P : Matrix κ κ ℝ) (W : Matrix κ ν ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ ∀ v, P *ᵥ v = 0 ↔ ∃ θ, v = W *ᵥ θ

/-- The effective dimension `D_eff = D - rank R` (paper §4.1). -/
def dEff [Fintype κ] [Fintype ν] (R : Matrix κ ν ℝ) : ℝ := (Fintype.card κ : ℝ) - (R.rank : ℝ)

/-- The standard Gaussian measure on `ℝ^κ`: the product of standard normals `N(0,1)`. -/
def stdGauss (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ : κ => gaussianReal 0 1

/-- Coseismic-stress-referenced misalignment cone constraint in orthonormal coordinates
(paper §6.1): voxel `v` carries coordinates `a v : Fin 5 → ℝ` of its viscous eigenstrain in an
orthonormal Frobenius basis of `𝕊₀³` whose first element is `σ'₀,ᵥ/‖σ'₀,ᵥ‖`. On the active set:
`a v 0 ≥ 0` and `√(∑_{k ≥ 1} (a v k)²) ≤ κ · a v 0`; off it, `a v = 0`. -/
def InViscoCone (act : υ → Prop) (kap : ℝ) (a : υ → Fin 5 → ℝ) : Prop :=
  ∀ v, (act v → 0 ≤ a v 0 ∧ Real.sqrt (∑ k : Fin 5, if k = 0 then 0 else a v k ^ 2) ≤ kap * a v 0)
    ∧ (¬ act v → a v = 0)

/-- The misalignment cone family `C_visco^CD(κ)` in observation space: the closure of the image of
the cone constraint under the linear volume-to-surface map `Gvol` (paper §6.1). -/
def viscoCone [Fintype κ] (Gvol : (υ → Fin 5 → ℝ) →ₗ[ℝ] (κ → ℝ)) (act : υ → Prop) (kap : ℝ) :
    Set (κ → ℝ) :=
  closure (Gvol '' {a | InViscoCone act kap a})

/-- The Frobenius norm `‖ε_v‖_F = √(∑ₖ (a v k)²)` in orthonormal coordinates. -/
def frob (a : υ → Fin 5 → ℝ) (v : υ) : ℝ := Real.sqrt (∑ k : Fin 5, a v k ^ 2)

end

section

/-!
# Definitions: the joint program of Theorem 5 (2)

The parameters are the afterslip coefficients `x m (p, b) ≥ 0` of the slab member `m`, the patch `p`
and the two rake rays `b`, the relocking coefficients `r m i ≥ 0`, and the viscous eigenstrain
`a v : Fin 5 → ℝ` of every voxel `v` in orthonormal coordinates.
-/

open Matrix Finset

/-- The parameters of the joint program: afterslip, relocking and viscous eigenstrain. -/
abbrev JointParams (μ π ι υ : Type*) := (μ → π × Bool → ℝ) × (μ → ι → ℝ) × (υ → Fin 5 → ℝ)

/-- The data of the joint program: the linear maps from afterslip, relocking and eigenstrain to the
observations, the cap `smax` of the afterslip on a patch, the cap `rmax = V_pl Δt` of the relocking,
the active-stress set `act` and the opening `kap` of the misalignment cone. -/
structure JointModel (κ μ π ι υ : Type*) where
  /-- Afterslip to observations, for every slab member. -/
  Gaft : μ → Matrix κ (π × Bool) ℝ
  /-- Relocking to observations, for every slab member. -/
  Gdip : μ → Matrix κ ι ℝ
  /-- Eigenstrain to observations. -/
  Gvol : (υ → Fin 5 → ℝ) →ₗ[ℝ] (κ → ℝ)
  /-- The cap of the afterslip on a patch. -/
  smax : ℝ
  /-- The cap of the relocking. -/
  rmax : ℝ
  /-- The active-stress set. -/
  act : υ → Prop
  /-- The opening of the misalignment cone. -/
  kap : ℝ

namespace JointModel

variable {κ μ π ι υ : Type*}

/-- The caps and the misalignment cone: the coefficients of afterslip and relocking are nonnegative,
on every patch the sum over the members and the two rays is at most `smax`, the sum of the relocking
over the members is at most `rmax`, and the eigenstrain lies in the misalignment cone and is zero
off the active-stress set. -/
def Admissible [Fintype μ] (J : JointModel κ μ π ι υ) (θ : JointParams μ π ι υ) : Prop :=
  (∀ m q, 0 ≤ θ.1 m q) ∧ (∀ p, ∑ m, (θ.1 m (p, true) + θ.1 m (p, false)) ≤ J.smax) ∧
    (∀ m i, 0 ≤ θ.2.1 m i) ∧ (∀ i, ∑ m, θ.2.1 m i ≤ J.rmax) ∧ InViscoCone J.act J.kap θ.2.2

/-- The predicted observations: afterslip minus relocking plus viscous relaxation, with the sign of
the relocking as in `anull`. -/
def predict [Fintype μ] [Fintype π] [Fintype ι] (J : JointModel κ μ π ι υ)
    (θ : JointParams μ π ι υ) : κ → ℝ :=
  ∑ m, J.Gaft m *ᵥ θ.1 m - ∑ m, J.Gdip m *ᵥ θ.2.1 m + J.Gvol θ.2.2

/-- The **feasible set**: admissible parameters whose whitened and projected misfit to the
observations `uobs` is at most `tol`. In the paper `L` is invertible with `Σ = L Lᵀ`, and `P` is the
projector onto `(col L⁻¹R)ᗮ`. -/
def feasible [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype π] [Fintype ι]
    (J : JointModel κ μ π ι υ) (P L : Matrix κ κ ℝ) (tol : ℝ) (uobs : κ → ℝ) : Set (JointParams μ π ι υ) :=
  {θ | J.Admissible θ ∧ eNorm (P *ᵥ (L⁻¹ *ᵥ (uobs - J.predict θ))) ≤ tol}

/-- The **viscous potency** `∑ V_v ‖ε_v‖_F` over the active-stress set. -/
def potency [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act] (Vv : υ → ℝ)
    (θ : JointParams μ π ι υ) : ℝ := ∑ v ∈ univ.filter J.act, Vv v * frob θ.2.2 v

/-- The **coaxial viscous potency** `∑ V_v α_{v,1}` over the active-stress set. -/
def coaxialPotency [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act] (Vv : υ → ℝ)
    (θ : JointParams μ π ι υ) : ℝ := ∑ v ∈ univ.filter J.act, Vv v * θ.2.2 v 0

end JointModel

end

/-! # The theorems of the paper -/

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise

variable {ι κ ν α υ : Type*}

/-! ## Theorem 1 — symmetry, softening by the free surface, M-matrix structure, unloading -/

/-- **Theorem 1 (1).** Let `Ω` be an open set with an elasticity tensor `C`, which may depend on the
point. Let the fault `Γ` lie in `Ω`, and let the cut domain `Ω \ closure Γ` be connected. Let `ψ i`
be linearly independent slip functions, and let `u i` be displacements of finite energy with the
strains `E i` and the jumps `-ψ i e`. Then the energy stiffness matrix `K` is symmetric and positive
definite. For every `s` the field `∑ s_i u_i` is a displacement of finite energy with the jump
`-∑ s_i ψ_i e`, and its elastic energy is `½ sᵀ K s`. If all `u i` are equilibrium displacements, as
in the paper, then `∑ s_i u_i` is one, too. -/
theorem thm1_1 [Fintype ι] [DecidableEq ι] {Ω : Set Space} (hΩ : IsOpen Ω) (F : Fault)
    (hF : F.surface ⊆ Ω) (hcut : IsConnected (F.cut Ω)) {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) {ψ : ι → Space → ℝ} (hψ : IsIndependentSlip F ψ)
    {u : ι → Space → Space} {E : ι → Space → Tensor}
    (hu : ∀ i, IsDisplacement Ω F (u i) (E i) (slipJump F (ψ i))) :
    (stiffness Ω F C E).PosDef ∧
      ∀ s : ι → ℝ, IsDisplacement Ω F (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
          (slipJump F fun x => ∑ i, s i * ψ i x) ∧
        1 / 2 * ∫ x in F.cut Ω, energyForm (C x) (∑ i, s i • E i x) (∑ i, s i • E i x) =
          1 / 2 * (s ⬝ᵥ (stiffness Ω F C E *ᵥ s)) ∧
        ((∀ i, IsEquilibrium Ω F C (u i) (E i) (slipJump F (ψ i))) →
          IsEquilibrium Ω F C (fun x => ∑ i, s i • u i x) (fun x => ∑ i, s i • E i x)
            (slipJump F fun x => ∑ i, s i * ψ i x)) := by
  sorry

/-- **Theorem 1, the stiffness matrix is well defined.** Let `Ω` be an open set with an elasticity
tensor `C`. Two equilibrium displacements with the same jump have the same strain almost everywhere. So the stiffness matrix does not depend on the choice of
the equilibrium displacements. -/
theorem thm1_1_unique {Ω : Set Space} (hΩ : IsOpen Ω) (F : Fault) {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) {g : ι → Space → Space} {u u' : ι → Space → Space}
    {E E' : ι → Space → Tensor} (hu : ∀ i, IsEquilibrium Ω F C (u i) (E i) (g i))
    (hu' : ∀ i, IsEquilibrium Ω F C (u' i) (E' i) (g i)) :
    (∀ i, E i =ᵐ[volume.restrict (F.cut Ω)] E' i) ∧ stiffness Ω F C E = stiffness Ω F C E' := by
  sorry

/-- **Theorem 1 (2).** Let `lam` and `mu` be constant isotropic moduli with `mu > 0` and
`3 lam + 2 mu > 0`, and let the complement of `closure Γ` in the space be connected. Let `ψ i` be
linearly independent slip functions with `ψ i ≥ 0` on `Γ`. Let `u i` be equilibrium displacements of
the whole space and `v i` equilibrium displacements of the half-space `z > 0`, both with the jumps
`-ψ i e`. Then `K_WS - K_HS` is positive definite, and `(S_HS)_ii < (S_WS)_ii` for every `i`, where
`S = A⁻¹ K` and `A_i = ∫_Γ ψ_i`. -/
theorem thm1_2 [Fintype ι] [DecidableEq ι] (F : Fault) (hcut : IsConnected (F.cut Set.univ))
    {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 < 3 * lam + 2 * mu) {ψ : ι → Space → ℝ}
    (hψ : IsIndependentSlip F ψ) (hψ0 : ∀ i, ∀ x ∈ F.surface, 0 ≤ ψ i x)
    {u v : ι → Space → Space} {E G : ι → Space → Tensor}
    (hu : ∀ i, IsEquilibrium Set.univ F (fun _ => isotropic lam mu) (u i) (E i) (slipJump F (ψ i)))
    (hv : ∀ i, IsEquilibrium halfSpace F (fun _ => isotropic lam mu) (v i) (G i)
      (slipJump F (ψ i))) :
    (stiffness Set.univ F (fun _ => isotropic lam mu) E -
        stiffness halfSpace F (fun _ => isotropic lam mu) G).PosDef ∧
      ∀ i, basisAvg (fun i => ∫ x, ψ i x ∂F.area)
          (stiffness halfSpace F (fun _ => isotropic lam mu) G) i i <
        basisAvg (fun i => ∫ x, ψ i x ∂F.area)
          (stiffness Set.univ F (fun _ => isotropic lam mu) E) i i := by
  sorry

/-- **Theorem 1(3).** If `S = A⁻¹K` (`K ≻ 0`, `A > 0`) is a Z-matrix, it is a nonsingular M-matrix:
invertible with `S⁻¹ ≥ 0` entrywise. -/
theorem thm1_3_mmatrix [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) :
    IsNonsingMMatrix (basisAvg A K) := by
  sorry

/-- **Theorem 1(3), strict positivity on irreducible interaction blocks.** Under the hypotheses of
`thm1_3_mmatrix`, `(S⁻¹)ᵢⱼ > 0` whenever `j` is reachable from `i` in the interaction graph
(`a → b` when `a ≠ b` and `S_ab ≠ 0`); in particular `S⁻¹ > 0` on every irreducible block. -/
theorem thm1_3_inv_pos [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (i j : ι)
    (hpath : Relation.ReflTransGen (fun a b => a ≠ b ∧ basisAvg A K a b ≠ 0) i j) :
    0 < (basisAvg A K)⁻¹ i j := by
  sorry

/-- **Theorem 1(3), stress shadow.** Under the hypotheses of `thm1_3_mmatrix`, a frictionless zone
`(S s)_A = 0` driven by `s_B ≥ 0` satisfies
`s_A = s_A^shadow = -S_AA⁻¹ S_AB s_B ≥ 0`. -/
theorem thm1_3_shadow [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (s : ι → ℝ) (hfree : ∀ i, p i → (basisAvg A K *ᵥ s) i = 0)
    (hB : ∀ j, ¬ p j → 0 ≤ s j) :
    (fun i : {i // p i} => s i.1) = shadow (basisAvg A K) p s ∧
      0 ≤ shadow (basisAvg A K) p s := by
  sorry

/-- **Theorem 1(4).** Under the hypotheses of `thm1_3_mmatrix`, if `(s_A^shadow)_k > Vpl` for some
`k ∈ A`, then the cap `s_A ≤ Vpl·1_A` at fixed `s_B` forces `(S s)_j < 0` at some node `j ∈ A`. -/
theorem thm1_4 [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (Vpl : ℝ) (s : ι → ℝ) (hover : ∃ k, Vpl < shadow (basisAvg A K) p s k)
    (hcap : ∀ i, p i → s i ≤ Vpl) :
    ∃ j, p j ∧ (basisAvg A K *ᵥ s) j < 0 := by
  sorry

/-! ## Theorem 2 — strong duality and dual witnesses

In Theorems 2 and 4 the covariance `Σ` is positive definite. -/

/-- **Theorem 2(1), convexity and compactness.** `F_ρ` is convex and compact (`Σ ≻ 0`). -/
theorem thm2_1_convex_compact [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (rho : ℝ) :
    Convex ℝ (feasRho Vpl S Sig G uobs rho) ∧ IsCompact (feasRho Vpl S Sig G uobs rho) := by
  sorry

/-- **Theorem 2(1), attainment.** On a nonempty `F_ρ`, `min cᵀs` and `max cᵀs` are attained. -/
theorem thm2_1_attained [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (c : ι → ℝ) (hne : (feasRho Vpl S Sig G uobs rho).Nonempty) :
    ∃ smin ∈ feasRho Vpl S Sig G uobs rho, ∃ smax ∈ feasRho Vpl S Sig G uobs rho,
      ∀ s ∈ feasRho Vpl S Sig G uobs rho, c ⬝ᵥ smin ≤ c ⬝ᵥ s ∧ c ⬝ᵥ s ≤ c ⬝ᵥ smax := by
  sorry

/-- **Theorem 2(1), zero duality gap (min and max).** Under Slater's condition (a point of `K_mech⁺`
strictly inside the misfit ball), for `Vpl > 0`, `ρ > 0` and at least one patch, the minimum of
`cᵀs` equals a dual value `L`, and the maximum equals `-L'` for a dual witness of `-c`. By weak
duality `s` is then a minimizer (maximizer) and the witness is optimal. -/
theorem thm2_1_zero_gap [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) :
    (∃ s ∈ feasRho Vpl S Sig G uobs rho, ∃ w al be ga, IsDualWitness S G c w al be ga ∧
        dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) ∧
      (∃ s ∈ feasRho Vpl S Sig G uobs rho, ∃ w al be ga, IsDualWitness S G (-c) w al be ga ∧
        -dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) := by
  sorry

/-- **Theorem 2(2), every lower bound has a witness.** Under Slater's condition, for `Vpl > 0`,
`ρ > 0` and at least one patch, every valid lower bound `cᵀs ≥ L` on `F_ρ` admits a dual witness
with dual value exactly `L`. -/
theorem thm2_2_every_bound [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) (L : ℝ)
    (hL : ∀ s ∈ feasRho Vpl S Sig G uobs rho, L ≤ c ⬝ᵥ s) :
    ∃ w al be ga, IsDualWitness S G c w al be ga ∧ dualBound Vpl Sig uobs rho w be = L := by
  sorry

/-- **Theorem 2(2), weak duality (the self-certifying witness).** Every dual witness `(w, α, β, γ)`
gives the lower bound `cᵀs ≥ L = -wᵀu_obs - ρ√(wᵀΣw) - Vpl·1ᵀβ` on all of `F_ρ`. -/
theorem thm2_2_weak [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (c : ι → ℝ) (w : κ → ℝ) (al be ga : ι → ℝ) (hw : IsDualWitness S G c w al be ga) :
    ∀ s ∈ feasRho Vpl S Sig G uobs rho, dualBound Vpl Sig uobs rho w be ≤ c ⬝ᵥ s := by
  sorry

/-- **Theorem 2(2), consequence.** A witness for `c = S_HSᵀ a_A` with positive dual bound excludes
zero average shallow stressing: `a_Aᵀ S_HS s > 0` on all of `F_ρ`. -/
theorem thm2_2_excludes_zero [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (rho : ℝ) (a : ι → ℝ) (w : κ → ℝ) (al be ga : ι → ℝ)
    (hw : IsDualWitness S G (Sᵀ *ᵥ a) w al be ga) (hpos : 0 < dualBound Vpl Sig uobs rho w be) :
    ∀ s ∈ feasRho Vpl S Sig G uobs rho, 0 < a ⬝ᵥ (S *ᵥ s) := by
  sorry

/-! ## Theorem 3 — reduction of the relocking, dual witness, Gaussian concentration

In Theorems 3 and 5 the matrix `L` with `Σ = L Lᵀ` is invertible, so `Σ` is positive definite. -/

/-- **Theorem 3, the null set is closed and convex.** -/
theorem thm3_anull_closed_convex [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (cap : ℝ) :
    IsClosed (anull Gaft Gdip R cap) ∧ Convex ℝ (anull Gaft Gdip R cap) := by
  sorry

/-- **Theorem 3, primal attainment.** For a cap that is not negative,
`Z_Farkas = min_{u ∈ A_null} ‖L⁻¹(u_obs - u)‖₂` is attained. -/
theorem thm3_attained [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ) :
    ∃ u ∈ anull Gaft Gdip R cap, farkasDist L (anull Gaft Gdip R cap) uobs = eNorm (L⁻¹ *ᵥ (uobs - u)) := by
  sorry

/-- **Theorem 3 (1), one geometry.** If the dip-slip cone lies in the afterslip cone and
`Vpl, Δt > 0`, then `Z_Farkas = min_{x' ≥ 0} ‖P L⁻¹(ũ - G_after x')‖₂` with
`ũ = u_obs + G_dip(Vpl·Δt·1)` and the orthogonal projector `P` onto `(col L⁻¹R)ᗮ`. The minimum is
attained. -/
theorem thm3_1 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α]
    (Gaft : Matrix κ α ℝ) (Gdip : Matrix κ ι ℝ) (R : Matrix κ ν ℝ) (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (P : Matrix κ κ ℝ) (hP : IsPerpProj P (L⁻¹ * R)) (Vpl dt : ℝ)
    (hV : 0 < Vpl) (hdt : 0 < dt)
    (hcone : ∀ y : ι → ℝ, 0 ≤ y → ∃ x : α → ℝ, 0 ≤ x ∧ Gdip *ᵥ y = Gaft *ᵥ x) (uobs : κ → ℝ) :
    IsLeast ((fun x' => eNorm (P *ᵥ (L⁻¹ *ᵥ (uobs + Gdip *ᵥ (fun _ => Vpl * dt) - Gaft *ᵥ x')))) ''
        {x' | 0 ≤ x'})
      (farkasDist L (anull (fun _ : Unit => Gaft) (fun _ : Unit => Gdip) R (Vpl * dt)) uobs) := by
  sorry

/-- **Theorem 3(2), certified lower bound.** Let the cap `Vpl·Δt` be not negative. Every `(w, μ)`
with `‖Lᵀw‖₂ ≤ 1`, `Rᵀw = 0`, `μ ≥ 0`, `G_after⁽ᵐ⁾ᵀ w ≤ 0` and `G_dip⁽ᵐ⁾ᵀ w + μ ≥ 0` for all `m`
gives `Z_Farkas ≥ wᵀu_obs - Vpl·Δt·1ᵀμ`. -/
theorem thm3_2_weak [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ)
    (w : κ → ℝ) (mu : ι → ℝ) (hw : eNorm (Lᵀ *ᵥ w) ≤ 1) (hR : Rᵀ *ᵥ w = 0) (hmu : 0 ≤ mu)
    (haft : ∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) (hdip : ∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) :
    w ⬝ᵥ uobs - cap * ∑ i, mu i ≤ farkasDist L (anull Gaft Gdip R cap) uobs := by
  sorry

/-- **Theorem 3(2), strong duality.** For a cap that is not negative, some dual-feasible `(w, μ)`
attains `Z_Farkas` exactly. -/
theorem thm3_2_strong [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α]
    {μ : Type*} [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ)
    (R : Matrix κ ν ℝ) (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap)
    (uobs : κ → ℝ) :
    ∃ (w : κ → ℝ) (mu : ι → ℝ), eNorm (Lᵀ *ᵥ w) ≤ 1 ∧ Rᵀ *ᵥ w = 0 ∧ 0 ≤ mu ∧
      (∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) ∧ (∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) ∧
      w ⬝ᵥ uobs - cap * ∑ i, mu i = farkasDist L (anull Gaft Gdip R cap) uobs := by
  sorry

/-- **Theorem 3(3), for any frame-invariant null set.** Let `u_obs = u₀ + L η` with `η` standard
Gaussian (so the noise is `N(0, Σ)`, `Σ = LLᵀ`), and let the null set `N` contain `u₀` and all its
frame translates `u + Rθ`. Then `P(Z_Farkas ≥ √D_eff + t) ≤ exp(-t²/2)` for every `t > 0`. -/
theorem thm3_3_general [Fintype κ] [DecidableEq κ] [Fintype ν] (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (N : Set (κ → ℝ))
    (hN : ∀ u ∈ N, ∀ θ : ν → ℝ, u + R *ᵥ θ ∈ N) (u0 : κ → ℝ) (hu0 : u0 ∈ N) (t : ℝ)
    (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L N (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  sorry

/-- **Theorem 3(3).** The Borell–TIS bound for the composite null set `A_null` under
`H₀ : u₀ ∈ A_null`, for every `t > 0`. -/
theorem thm3_3 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap) (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L (anull Gaft Gdip R cap) (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  sorry

/-! ## Theorem 4 — bound in the space of predictions for profile regions -/

/-- **Theorem 4, the minimizer exists.** `χ²` attains its minimum on `K_mech⁺` (`Vpl ≥ 0`). -/
theorem thm4_minimizer [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (hV : 0 ≤ Vpl)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) :
    ∃ sstar ∈ kmech Vpl S, IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar := by
  sorry

/-- **Theorem 4.** Let `s*` be a minimizer of `χ²` over `K_mech⁺` and `Δχ² > 0`. The `Δχ²` profile
region is the SOCP set `F_ρ` of radius `√(χ²_min + Δχ²)`, is compact and convex, and every point
satisfies `‖Σ^{-1/2} G (s - s*)‖₂ ≤ √Δχ²`. -/
theorem thm4 [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (sstar : ι → ℝ)
    (hs : sstar ∈ kmech Vpl S) (hmin : IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar) (dchi : ℝ)
    (hd : 0 < dchi) :
    {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} =
        feasRho Vpl S Sig G uobs (Real.sqrt (chi2 Sig G uobs sstar + dchi)) ∧
      IsCompact {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} ∧
      Convex ℝ {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} ∧
      ∀ s, s ∈ kmech Vpl S → chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi →
        mahal Sig (G *ᵥ (s - sstar)) ≤ Real.sqrt dchi := by
  sorry

/-! ## Theorem 5 — misalignment cones and the ceiling of the effective viscosity -/

/-- **Theorem 5(1).** Let `κ ≥ 0`. Replacing `A_null` by `A_null + C_visco^CD(κ)` keeps a convex null
set, and the Borell–TIS bound of Theorem 3(3) holds for it verbatim, for `u₀` in the larger set and
every `t > 0` (no closedness or attainment needed). -/
theorem thm5_1 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (Gvol : (υ → Fin 5 → ℝ) →ₗ[ℝ] (κ → ℝ))
    (act : υ → Prop) (kap : ℝ) (hkap : 0 ≤ kap) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap + viscoCone Gvol act kap) (t : ℝ) (ht : 0 < t) :
    Convex ℝ (anull Gaft Gdip R cap + viscoCone Gvol act kap) ∧
      stdGauss κ {η | Real.sqrt (dEff R) + t ≤
          farkasDist L (anull Gaft Gdip R cap + viscoCone Gvol act kap) (u0 + L *ᵥ η)} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  sorry

/-- **Theorem 5 (2), the joint program is convex.** For positive voxel volumes and every opening `kap`
of the cone, also for `kap = 0`, the feasible set is closed and convex, and the viscous potency and the coaxial potency are
convex functions on it. The matrix `L` with `Σ = L Lᵀ` is invertible. -/
theorem thm5_2_convex {μ π : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Fintype π] [Fintype ι] [Fintype υ] (J : JointModel κ μ π ι υ)
    [DecidablePred J.act] (P : Matrix κ κ ℝ) {L : Matrix κ κ ℝ} (_hL : IsUnit L.det) (tol : ℝ)
    (uobs : κ → ℝ) {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v) :
    IsClosed (J.feasible P L tol uobs) ∧ Convex ℝ (J.feasible P L tol uobs) ∧
      ConvexOn ℝ (J.feasible P L tol uobs) (J.potency Vv) ∧
      ConvexOn ℝ (J.feasible P L tol uobs) (J.coaxialPotency Vv) := by
  sorry

/-- **Theorem 5 (2), the minima exist.** If `kap ≥ 0`, the voxel volumes are positive and the feasible
set is not empty, then the viscous potency and the coaxial potency attain their minima on it. -/
theorem thm5_2_attained {μ π : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Fintype π] [Fintype ι] [Fintype υ] (J : JointModel κ μ π ι υ)
    [DecidablePred J.act] (hkap : 0 ≤ J.kap) (P : Matrix κ κ ℝ) {L : Matrix κ κ ℝ}
    (_hL : IsUnit L.det) (tol : ℝ) (uobs : κ → ℝ) {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v)
    (hne : (J.feasible P L tol uobs).Nonempty) :
    (∃ θ ∈ J.feasible P L tol uobs, IsMinOn (J.potency Vv) (J.feasible P L tol uobs) θ) ∧
      ∃ θ ∈ J.feasible P L tol uobs, IsMinOn (J.coaxialPotency Vv) (J.feasible P L tol uobs) θ := by
  sorry

/-- **Theorem 5 (2), the ceiling of the viscosity proxy.** Let `kap ≥ 0`, `t > 0` and `Δt > 0`, let
all voxel volumes `V_v` be positive, and let the coseismic stress `‖σ'₀,ᵥ‖` be positive on every active
voxel. The true parameters `θs` satisfy the caps
and lie in the misalignment cone, and the observations are `predict θs + R f + L η` with a frame
offset `R f` and standard Gaussian noise `η`. The matrix `P` is the projector onto `(col L⁻¹R)ᗮ`.
Outside an event of probability at most `exp (-t² / 2)` the feasible set with the tolerance
`√D_eff + t` is not empty, and the minimal potency `Imin` and the minimal coaxial potency `Ipar`
satisfy `0 ≤ Ipar ≤ Imin`, with equality for `kap = 0`. If `Imin > 0`, some active voxel with
nonzero true strain has the viscosity proxy `‖σ'₀,ᵥ‖ Δt / (2 ‖ε_v‖_F)` at most
`Δt ∑ V_v ‖σ'₀,ᵥ‖ / (2 Imin)`, and the same holds for `Ipar`. The proxy is infinite where the true
strain is zero, so its infimum over the active voxels is at most this bound. -/
theorem thm5_2 {μ π : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Fintype π] [Fintype ι] [Fintype υ] [Fintype ν] (J : JointModel κ μ π ι υ)
    [DecidablePred J.act] (hkap : 0 ≤ J.kap) (L : Matrix κ κ ℝ) (hL : IsUnit L.det)
    (R : Matrix κ ν ℝ) (P : Matrix κ κ ℝ) (hP : IsPerpProj P (L⁻¹ * R)) (t : ℝ) (ht : 0 < t)
    {Vv sig : υ → ℝ} (hVv : ∀ v, 0 < Vv v) (hsig : ∀ v, J.act v → 0 < sig v) (dt : ℝ)
    (hdt : 0 < dt) (θs : JointParams μ π ι υ) (hθs : J.Admissible θs) (f : ν → ℝ) :
    let feas : (κ → ℝ) → Set (JointParams μ π ι υ) := fun η =>
      J.feasible P L (Real.sqrt (dEff R) + t) (J.predict θs + R *ᵥ f + L *ᵥ η)
    let X : ℝ := ∑ v ∈ univ.filter J.act, Vv v * sig v
    stdGauss κ {η | ¬ ∃ Imin Ipar : ℝ, IsLeast (J.potency Vv '' feas η) Imin ∧
        IsLeast (J.coaxialPotency Vv '' feas η) Ipar ∧ 0 ≤ Ipar ∧ Ipar ≤ Imin ∧
        (J.kap = 0 → Ipar = Imin) ∧
        (0 < Imin → ∃ v, J.act v ∧ 0 < frob θs.2.2 v ∧
          sig v * dt / (2 * frob θs.2.2 v) ≤ dt * X / (2 * Imin)) ∧
        (0 < Ipar → ∃ v, J.act v ∧ 0 < frob θs.2.2 v ∧
          sig v * dt / (2 * frob θs.2.2 v) ≤ dt * X / (2 * Ipar))} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  sorry

/-- **Theorem 5 (2), the ceiling in terms of the seismic moment.** Let `Ipar > 0` be the minimum of
the coaxial potency on a set `S` of parameters, and let `mu > 0`. Then the minimum of the coaxial
moment `∑ 2 mu V_v α_{v,1}` on `S` is `2 mu Ipar`, and the ceiling `Δt X / (2 Ipar)` is `mu Δt X`
divided by the minimal moment. -/
theorem thm5_2_moment {μ π : Type*} [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act]
    (Vv : υ → ℝ) (S : Set (JointParams μ π ι υ)) {Ipar : ℝ} (hI : 0 < Ipar)
    (hmin : IsLeast (J.coaxialPotency Vv '' S) Ipar) {mu : ℝ} (hmu : 0 < mu) (dt X : ℝ) :
    IsLeast ((fun θ => ∑ v ∈ univ.filter J.act, 2 * mu * Vv v * θ.2.2 v 0) '' S) (2 * mu * Ipar) ∧
      mu * dt * X / (2 * mu * Ipar) = dt * X / (2 * Ipar) := by
  sorry

/-- **Theorem 5 (2), comparison with Maxwell viscosity.** One voxel with the shear modulus
`mu > 0`, the viscosity `eta > 0` and the coseismic stress `sig > 0` relaxes at fixed total strain,
without viscous strain at the start: the stress is
`sig - 2 mu ε(t)`, and the viscous strain `ε` along the coseismic stress grows at the rate of this
stress divided by `2 eta`. Then the viscosity proxy `sig Δt / (2 ε(Δt))` is at least `eta` for every
`Δt > 0`, and it tends to `eta` as `Δt` tends to zero. -/
theorem thm5_2_maxwell {mu eta sig : ℝ} (hmu : 0 < mu) (heta : 0 < eta) (hsig : 0 < sig)
    {eps : ℝ → ℝ} (h0 : eps 0 = 0)
    (hode : ∀ t, HasDerivAt eps ((sig - 2 * mu * eps t) / (2 * eta)) t) :
    (∀ dt, 0 < dt → 0 < eps dt ∧ eta ≤ sig * dt / (2 * eps dt)) ∧
      Filter.Tendsto (fun dt => sig * dt / (2 * eps dt)) (nhdsWithin 0 (Set.Ioi 0)) (nhds eta) := by
  sorry

end MegathrustSlipGauge
