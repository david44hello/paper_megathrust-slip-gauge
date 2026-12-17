-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Relation

/-!
# Definitions: finite-dimensional objects of the stress-shadow, Farkas and viscoelastic bounds

Vectors are finite real families `ι → ℝ`; matrices are `Matrix _ _ ℝ`; `*ᵥ` is the matrix-vector
product and `⬝ᵥ` the dot product. Inequalities between vectors are entrywise (`Pi.le`).

* `eNorm v` — the Euclidean norm `‖v‖₂ = √(v ⬝ᵥ v)`.
* `mahal Σ v` — the whitened norm `‖Σ^{-1/2} v‖₂ = √(vᵀ Σ⁻¹ v)` (for `Σ ≻ 0`).
* `IsZMatrix S` — all off-diagonal entries `≤ 0`.
* `IsNonsingMMatrix S` — a Z-matrix that is invertible with entrywise nonnegative inverse; this is the
  characterization (N38) of nonsingular M-matrices in Berman & Plemmons (1994), Thm 6.2.3.
* `basisAvg A K` — the basis-averaged shear-stiffness matrix `S = A⁻¹ K`, `A = diag(A₁,…,A_N)`.
* `gram U` — the Galerkin energy matrix `K_ij = ⟪U eᵢ, U eⱼ⟫` of a linear slip-to-strain map `U`
  into a real inner product space whose inner product is the elastic energy product
  `∫ ε(u):C:ε(v) dV`.
* `shadow S p s` — the frictionless stress shadow `s_A^shadow = -S_AA⁻¹ S_AB s_B` of the zone
  `A = {i | p i}`, `B` its complement.
* `kmech Vpl S` — the stress-shadow polytope `{s : 0 ≤ s ≤ Vpl·1, S s ≥ 0}`.
* `feasRho …` — the SOCP set `F_ρ = {s ∈ K_mech : ‖Σ^{-1/2}(u_obs + G s)‖ ≤ ρ}`.
* `dualBound …` — the dual value `-wᵀu_obs - ρ√(wᵀΣw) - Vpl·1ᵀβ`.
* `anull …` — the composite afterslip-plus-relocking-plus-frame null set `A_null`.
* `farkasDist L N y` — `inf_{u ∈ N} ‖L⁻¹(y - u)‖₂` (the statistic `Z_Farkas` at `u_obs = y`).
* `IsPerpProj P W` — `P` is the orthogonal projector onto `(col W)ᗮ`.
* `stdGauss κ` — the standard Gaussian measure on `ℝ^κ` (product of `N(0,1)`).
* `viscoCone …` — the image of the coseismic-stress-referenced misalignment cone in observation space.
-/

@[expose] public noncomputable section

namespace MegathrustSlipGauge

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

/-- Basis-averaged shear-stiffness matrix `S = A⁻¹ K` with `A = diag(A₁,…,A_N)` (paper §2.1). -/
def basisAvg [Fintype ι] [DecidableEq ι] (A : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (A i)⁻¹) * K

/-- Galerkin energy (Gram) matrix `K_ij = ⟪U eᵢ, U eⱼ⟫` of a linear slip-to-strain map `U`
(paper §2.1, the conforming Galerkin energy stiffness matrix). -/
def gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    (U : (ι → ℝ) →ₗ[ℝ] E) : Matrix ι ι ℝ :=
  fun i j => inner ℝ (U (Pi.single i 1)) (U (Pi.single j 1))

/-- The `A`-block of `S`: rows and columns in `A = {i | p i}`. -/
abbrev blockAA (S : Matrix ι ι ℝ) (p : ι → Prop) : Matrix {i // p i} {i // p i} ℝ :=
  S.submatrix Subtype.val Subtype.val

/-- The `A × B` block of `S`, `B = {j | ¬ p j}`. -/
abbrev blockAB (S : Matrix ι ι ℝ) (p : ι → Prop) : Matrix {i // p i} {j // ¬ p j} ℝ :=
  S.submatrix Subtype.val Subtype.val

/-- Frictionless stress shadow of the zone `A = {i | p i}` driven by `s_B`:
`s_A^shadow = -S_AA⁻¹ S_AB s_B` (paper Thm 1(3)). -/
def shadow [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p] (s : ι → ℝ) :
    {i // p i} → ℝ :=
  -(((blockAA S p)⁻¹ * blockAB S p) *ᵥ (fun j : {j // ¬ p j} => s j.1))

/-- The stress-shadow polytope `K_mech⁺ = {s : 0 ≤ s ≤ Vpl·1, S_HS s ≥ 0}` (paper §3). -/
def kmech [Fintype ι] (Vpl : ℝ) (S : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {s | (∀ i, 0 ≤ s i ∧ s i ≤ Vpl) ∧ ∀ i, 0 ≤ (S *ᵥ s) i}

/-- `χ²(s) = ‖Σ^{-1/2}(u_obs + G s)‖²` (paper §5.1). -/
def chi2 [Fintype ι] [Fintype κ] [DecidableEq κ] (Sig : Matrix κ κ ℝ) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (s : ι → ℝ) : ℝ :=
  (uobs + G *ᵥ s) ⬝ᵥ (Sig⁻¹ *ᵥ (uobs + G *ᵥ s))

/-- The SOCP feasible set `F_ρ = {s ∈ K_mech⁺ : ‖Σ^{-1/2}(u_obs + G s)‖ ≤ ρ}` (paper Thm 2). -/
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

/-- The statistic `Z_Farkas = inf_{u ∈ N} ‖L⁻¹(y - u)‖₂` at observation `y` (paper Thm 3). -/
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

end MegathrustSlipGauge
