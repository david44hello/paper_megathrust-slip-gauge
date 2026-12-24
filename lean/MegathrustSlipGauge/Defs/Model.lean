-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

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

end MegathrustSlipGauge
