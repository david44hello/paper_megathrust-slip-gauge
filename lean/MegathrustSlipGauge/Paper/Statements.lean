-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import MegathrustSlipGauge.Proofs.Elastic
public import MegathrustSlipGauge.Proofs.Profile
public import MegathrustSlipGauge.Proofs.TailValues
public import MegathrustSlipGauge.Proofs.Noise
public import MegathrustSlipGauge.Proofs.Viscosity
public import MegathrustSlipGauge.Proofs.Witness
public import MegathrustSlipGauge.Proofs.Relocking
public import MegathrustSlipGauge.Proofs.Attainment
public import MegathrustSlipGauge.Proofs.Farkas
public import MegathrustSlipGauge.Proofs.StrongDuality
public import MegathrustSlipGauge.Proofs.AnalyticEnergy

/-!
# Statements: stress-shadow polytopes, Farkas separation and viscoelastic cones (Theorems 1–5)

One theorem per formalized claim, named by the paper's theorem and part.

Scope. The paper's continuum elasticity (conforming `H^{1/2}_{00}(Γ)` slip spaces, Korn rigidity on
the cut domain, Minimum Potential Energy, real analyticity of Navier solutions) is not in Lean's
library. Theorem 1(1)–(2) are stated for the finite Galerkin energy matrices, with those continuum
facts as named explicit hypotheses; the paper's matrix deduction from them is proved. A further
row derives the conclusions of Theorem 1(1)–(2) from more primitive continuum inputs, and the
paper's unique-continuation step is proved for real-analytic energy densities.
Theorems 1(3)–(4), 2 and 4 are stated for the finite-dimensional programs of the paper.
Theorem 3 is stated for the infimum `Z_Farkas`, with primal attainment, the certified dual bound,
dual attainment and the Gaussian tail for every frame-invariant null set.
Theorem 5 is stated as: convexity and the Gaussian tail for `A_null + C_visco`, the feasibility event
of the true field, the joint SOCP minima `I_min`, `I_min^∥` over an abstract admissible parameter set
(caps and misalignment cone) with the proxy ceilings on that event, `I_min^∥ ≤ I_min`, and equality
at `κ = 0`. The numerical tables (quadrature, solver optima, audits) are run outputs, not
mathematical claims; their printed tail values `exp(-Z²/2)` are checked separately.
-/

@[expose] public section

namespace MegathrustSlipGauge

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace

variable {ι κ ν α υ : Type*}

/-! ## Theorem 1 — Betti symmetry, Loewner softening, M-matrix structure, unloading -/

/-- **Theorem 1(1).** The Galerkin energy matrix `K = gram U` is symmetric, and the elastic energy is
`E(s) = ½ sᵀ K s = ½ ‖U s‖²`. If the slip-to-strain map `U` has zero kernel (the continuum fact the
paper derives from Korn rigidity on the connected cut domain, decay at infinity and linear
independence of the basis), then `K` is positive definite. -/
theorem thm1_1 [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : (ι → ℝ) →ₗ[ℝ] E) :
    (gram U).IsHermitian ∧ (∀ s : ι → ℝ, (1 / 2 : ℝ) * (s ⬝ᵥ (gram U *ᵥ s)) = (1 / 2 : ℝ) * ‖U s‖ ^ 2)
      ∧ ((∀ s, U s = 0 → s = 0) → (gram U).PosDef) :=
  thm1_1_proof U

/-- **Theorem 1(2).** Strict geometry-matched Loewner softening `K_HS ≺ K_WS`, and strict softening of
every self-stiffness `(S_HS)ᵢᵢ < (S_WS)ᵢᵢ`. Hypotheses (continuum facts, not formalized):
`hMin` — Minimum Potential Energy with the restricted whole-space field admissible:
`sᵀK_HS s ≤ eUp s`, where `eUp s` is the energy of the whole-space field on `{z ≥ 0}`;
`hSplit` — `sᵀK_WS s = eUp s + eLow s` (the energy integral splits over `{z ≥ 0}` and `{z < 0}`);
`hUC` — the energy that the whole-space field stores in `{z < 0}` (discarded by the half-space)
is strictly positive for `s ≠ 0`; the paper derives this from real analyticity of the Navier
solution and unique continuation. -/
theorem thm1_2 [Fintype ι] [DecidableEq ι] (KHS KWS : Matrix ι ι ℝ) (hHS : KHS.IsHermitian)
    (hWS : KWS.IsHermitian) (eUp eLow : (ι → ℝ) → ℝ) (hMin : ∀ s, s ⬝ᵥ (KHS *ᵥ s) ≤ eUp s)
    (hSplit : ∀ s, s ⬝ᵥ (KWS *ᵥ s) = eUp s + eLow s) (hUC : ∀ s, s ≠ 0 → 0 < eLow s)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) :
    (KWS - KHS).PosDef ∧ ∀ i, basisAvg A KHS i i < basisAvg A KWS i i :=
  thm1_2_proof KHS KWS hHS hWS eUp eLow hMin hSplit hUC A hA

/-- **Theorem 1(2), proof: unique continuation.** A nonnegative integrable energy density that is
real analytic on a connected open domain `Ω` and has positive total energy has positive energy on
every nonempty open subregion `D ⊆ Ω` (the paper's step: zero energy on `{z < 0}` would force zero
energy on the whole cut domain). -/
theorem thm1_2_unique_continuation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (Ω D : Set X) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hD : IsOpen D) (hn : D.Nonempty) (hs : D ⊆ Ω)
    (f : X → ℝ) (ha : AnalyticOnNhd ℝ f Ω) (hi : IntegrableOn f Ω μ)
    (hp : ∀ x ∈ Ω, 0 ≤ f x) (ht : 0 < ∫ x in Ω, f x ∂μ) :
    0 < ∫ x in D, f x ∂μ :=
  thm1_2_unique_continuation_proof μ Ω D hΩ hc hD hn hs f ha hi hp ht

/-- **Theorem 1(1)–(2) from primitive continuum inputs.** Whole-space strain map `whole`, half-space
solution `half`, trial field `trial` (the whole-space field restricted to the half-space); slip jumps
`jump i` linearly independent, and zero whole-space strain forces zero jump (Korn rigidity); the
trial field is admissible (`trial s - half s ∈ Z`) and `half s` is in weak equilibrium (orthogonal to
`Z`); the energy density `f s` is nonnegative, integrable and real analytic on the connected cut
domain `Ω`, with total energy `‖whole s‖²` and energy `‖trial s‖²` on `Ω \ D` (`D` the open region
below the free surface). Then `K_WS ≻ 0`, `K_WS - K_HS ≻ 0` and `(S_HS)ᵢᵢ < (S_WS)ᵢᵢ`. -/
theorem thm1_2_from_continuum [Fintype ι] [DecidableEq ι]
    {X J H W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup J] [Module ℝ J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (μ : Measure X) [μ.IsOpenPosMeasure] (Ω D : Set X) (hΩ : IsOpen Ω)
    (hc : IsPreconnected Ω) (hD : IsOpen D) (hn : D.Nonempty) (hs : D ⊆ Ω)
    (jump : ι → J) (hind : LinearIndependent ℝ jump)
    (whole : (ι → ℝ) →ₗ[ℝ] W) (half trial : (ι → ℝ) →ₗ[ℝ] H)
    (hker : ∀ s, whole s = 0 → ∑ i, s i • jump i = 0)
    (Z : Submodule ℝ H) (hadm : ∀ s, trial s - half s ∈ Z)
    (heq : ∀ s, ∀ z ∈ Z, ⟪half s, z⟫ = 0)
    (f : (ι → ℝ) → X → ℝ) (ha : ∀ s, AnalyticOnNhd ℝ (f s) Ω)
    (hi : ∀ s, IntegrableOn (f s) Ω μ) (hp : ∀ s, ∀ x ∈ Ω, 0 ≤ f s x)
    (ht : ∀ s, (∫ x in Ω, f s x ∂μ) = ‖whole s‖ ^ 2)
    (hu : ∀ s, (∫ x in Ω \ D, f s x ∂μ) = ‖trial s‖ ^ 2)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) :
    (gram whole).PosDef ∧ (gram whole - gram half).PosDef ∧
      ∀ i, basisAvg A (gram half) i i < basisAvg A (gram whole) i i :=
  thm1_2_from_continuum_proof μ Ω D hΩ hc hD hn hs jump hind whole half trial hker Z hadm heq f ha hi hp ht hu A hA

/-- **Theorem 1(3), proof step.** `S = A⁻¹K` with `K ≻ 0` and `A > 0`: every (complex) eigenvalue
of `S` is real and strictly positive. -/
theorem thm1_3_eigenvalues [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (lam : ℂ) (v : ι → ℂ) (hv : v ≠ 0)
    (heig : (basisAvg A K).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    lam.im = 0 ∧ 0 < lam.re :=
  thm1_3_eigenvalues_proof K hK A hA lam v hv heig

/-- **Theorem 1(3).** If `S = A⁻¹K` (`K ≻ 0`, `A > 0`) is a Z-matrix, it is a nonsingular M-matrix:
invertible with `S⁻¹ ≥ 0` entrywise. -/
theorem thm1_3_mmatrix [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) :
    IsNonsingMMatrix (basisAvg A K) :=
  thm1_3_mmatrix_proof K hK A hA hZ

/-- **Theorem 1(3), strict positivity on irreducible interaction blocks.** Under the hypotheses of
`thm1_3_mmatrix`, `(S⁻¹)ᵢⱼ > 0` whenever `j` is reachable from `i` in the interaction graph
(`a → b` when `a ≠ b` and `S_ab ≠ 0`); in particular `S⁻¹ > 0` on every irreducible block. -/
theorem thm1_3_inv_pos [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (i j : ι)
    (hpath : Relation.ReflTransGen (fun a b => a ≠ b ∧ basisAvg A K a b ≠ 0) i j) :
    0 < (basisAvg A K)⁻¹ i j :=
  thm1_3_inv_pos_proof K hK A hA hZ i j hpath

/-- **Theorem 1(3), blocks.** For any partition `A ∪ B`: `S_AA` is invertible with `S_AA⁻¹ ≥ 0`,
and `-S_AB ≥ 0`. -/
theorem thm1_3_blocks [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] :
    IsUnit (blockAA (basisAvg A K) p).det ∧ (∀ a b, 0 ≤ (blockAA (basisAvg A K) p)⁻¹ a b) ∧
      ∀ a b, 0 ≤ -blockAB (basisAvg A K) p a b :=
  thm1_3_blocks_proof K hK A hA hZ p

/-- **Theorem 1(3), stress shadow.** A frictionless zone `(S s)_A = 0` driven by `s_B ≥ 0` satisfies
`s_A = s_A^shadow = -S_AA⁻¹ S_AB s_B ≥ 0`. -/
theorem thm1_3_shadow [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (s : ι → ℝ) (hfree : ∀ i, p i → (basisAvg A K *ᵥ s) i = 0)
    (hB : ∀ j, ¬ p j → 0 ≤ s j) :
    (fun i : {i // p i} => s i.1) = shadow (basisAvg A K) p s ∧
      0 ≤ shadow (basisAvg A K) p s :=
  thm1_3_shadow_proof K hK A hA hZ p s hfree hB

/-- **Theorem 1(4).** Under the Z-matrix hypothesis, if `(s_A^shadow)_k > Vpl` for some `k ∈ A`, then
the cap `s_A ≤ Vpl·1_A` at fixed `s_B` forces `(S s)_j < 0` at some node `j ∈ A`. -/
theorem thm1_4 [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (Vpl : ℝ) (s : ι → ℝ) (hover : ∃ k, Vpl < shadow (basisAvg A K) p s k)
    (hcap : ∀ i, p i → s i ≤ Vpl) :
    ∃ j, p j ∧ (basisAvg A K *ᵥ s) j < 0 :=
  thm1_4_proof K hK A hA hZ p Vpl s hover hcap

/-! ## Theorem 2 — strong SOCP duality and self-certifying stressing witnesses -/

/-- **Theorem 2(1), convexity and compactness.** `F_ρ` is convex and compact (`Σ ≻ 0`). -/
theorem thm2_1_convex_compact [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (rho : ℝ) :
    Convex ℝ (feasRho Vpl S Sig G uobs rho) ∧ IsCompact (feasRho Vpl S Sig G uobs rho) :=
  thm2_1_convex_compact_proof Vpl S Sig hSig G uobs rho

/-- **Theorem 2(1), attainment.** On a nonempty `F_ρ`, `min cᵀs` and `max cᵀs` are attained. -/
theorem thm2_1_attained [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (c : ι → ℝ) (hne : (feasRho Vpl S Sig G uobs rho).Nonempty) :
    ∃ smin ∈ feasRho Vpl S Sig G uobs rho, ∃ smax ∈ feasRho Vpl S Sig G uobs rho,
      ∀ s ∈ feasRho Vpl S Sig G uobs rho, c ⬝ᵥ smin ≤ c ⬝ᵥ s ∧ c ⬝ᵥ s ≤ c ⬝ᵥ smax :=
  thm2_1_attained_proof Vpl S Sig hSig G uobs rho c hne

/-- **Theorem 2(2), weak duality (the self-certifying witness).** Every dual witness `(w, α, β, γ)`
gives the lower bound `cᵀs ≥ L = -wᵀu_obs - ρ√(wᵀΣw) - Vpl·1ᵀβ` on all of `F_ρ`. -/
theorem thm2_2_weak [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ)
    (c : ι → ℝ) (w : κ → ℝ) (al be ga : ι → ℝ) (hw : IsDualWitness S G c w al be ga) :
    ∀ s ∈ feasRho Vpl S Sig G uobs rho, dualBound Vpl Sig uobs rho w be ≤ c ⬝ᵥ s :=
  thm2_2_weak_proof Vpl S Sig hSig G uobs rho c w al be ga hw

/-- **Theorem 2(2), consequence.** A witness for `c = S_HSᵀ a_A` with positive dual bound excludes
zero average shallow stressing: `a_Aᵀ S_HS s > 0` on all of `F_ρ`. -/
theorem thm2_2_excludes_zero [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) (rho : ℝ) (a : ι → ℝ) (w : κ → ℝ) (al be ga : ι → ℝ)
    (hw : IsDualWitness S G (Sᵀ *ᵥ a) w al be ga) (hpos : 0 < dualBound Vpl Sig uobs rho w be) :
    ∀ s ∈ feasRho Vpl S Sig G uobs rho, 0 < a ⬝ᵥ (S *ᵥ s) :=
  thm2_2_excludes_zero_proof Vpl S Sig hSig G uobs rho a w al be ga hw hpos

/-- **Theorem 2(1), zero duality gap (min and max).** Under Slater's condition (a point of `K_mech⁺`
strictly inside the misfit ball), the minimum of `cᵀs` equals a dual value `L`, and the maximum
equals `-L'` for a dual witness of `-c`. -/
theorem thm2_1_zero_gap [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) :
    (∃ s ∈ feasRho Vpl S Sig G uobs rho, ∃ w al be ga, IsDualWitness S G c w al be ga ∧
        dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) ∧
      (∃ s ∈ feasRho Vpl S Sig G uobs rho, ∃ w al be ga, IsDualWitness S G (-c) w al be ga ∧
        -dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) :=
  thm2_1_zero_gap_proof Vpl hV S Sig hSig G uobs rho hrho c hslater

/-- **Theorem 2(2), every lower bound has a witness.** Under Slater's condition, every valid lower
bound `cᵀs ≥ L` on `F_ρ` admits a dual witness with dual value exactly `L`. -/
theorem thm2_2_every_bound [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) (L : ℝ)
    (hL : ∀ s ∈ feasRho Vpl S Sig G uobs rho, L ≤ c ⬝ᵥ s) :
    ∃ w al be ga, IsDualWitness S G c w al be ga ∧ dualBound Vpl Sig uobs rho w be = L :=
  thm2_2_every_bound_proof Vpl hV S Sig hSig G uobs rho hrho c hslater L hL

/-! ## Theorem 3 — relocking reduction, convex-hull dual witness, Gaussian concentration -/

/-- **Non-vacuity of `IsPerpProj`.** Every column space has an orthogonal-complement projector. -/
theorem isPerpProj_exists [Fintype κ] [Fintype ν] (W : Matrix κ ν ℝ) :
    ∃ P : Matrix κ κ ℝ, IsPerpProj P W :=
  isPerpProj_exists_proof W

/-- **Theorem 3, the null set is closed and convex.** -/
theorem thm3_anull_closed_convex [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (cap : ℝ) :
    IsClosed (anull Gaft Gdip R cap) ∧ Convex ℝ (anull Gaft Gdip R cap) :=
  thm3_anull_closed_convex_proof Gaft Gdip R cap

/-- **Theorem 3, primal attainment.** `Z_Farkas = min_{u ∈ A_null} ‖L⁻¹(u_obs - u)‖₂` is attained. -/
theorem thm3_attained [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ) :
    ∃ u ∈ anull Gaft Gdip R cap, farkasDist L (anull Gaft Gdip R cap) uobs = eNorm (L⁻¹ *ᵥ (uobs - u)) :=
  thm3_attained_proof Gaft Gdip R L hL cap hcap uobs

/-- **Theorem 3(1), single-geometry relocking-shift equivalence (`M = 1`).** If the dip-slip cone lies
in the afterslip cone, then with `ũ = u_obs + G_dip(Vpl·Δt·1)` and `P` the orthogonal projector onto
`(col L⁻¹R)ᗮ`: `Z_Farkas = inf_{x' ≥ 0} ‖P L⁻¹(ũ - G_after x')‖₂`. -/
theorem thm3_1 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α]
    (Gaft : Matrix κ α ℝ) (Gdip : Matrix κ ι ℝ) (R : Matrix κ ν ℝ) (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (P : Matrix κ κ ℝ) (hP : IsPerpProj P (L⁻¹ * R)) (Vpl dt : ℝ)
    (hV : 0 < Vpl) (hdt : 0 < dt)
    (hcone : ∀ y : ι → ℝ, 0 ≤ y → ∃ x : α → ℝ, 0 ≤ x ∧ Gdip *ᵥ y = Gaft *ᵥ x) (uobs : κ → ℝ) :
    farkasDist L (anull (fun _ : Unit => Gaft) (fun _ : Unit => Gdip) R (Vpl * dt)) uobs =
      sInf ((fun x' => eNorm (P *ᵥ (L⁻¹ *ᵥ (uobs + Gdip *ᵥ (fun _ => Vpl * dt) - Gaft *ᵥ x')))) ''
        {x' | 0 ≤ x'}) :=
  thm3_1_proof Gaft Gdip R L hL P hP Vpl dt hV hdt hcone uobs

/-- **Theorem 3(2), certified lower bound.** Every `(w, μ)` with `‖Lᵀw‖₂ ≤ 1`, `Rᵀw = 0`, `μ ≥ 0`,
`G_after⁽ᵐ⁾ᵀ w ≤ 0` and `G_dip⁽ᵐ⁾ᵀ w + μ ≥ 0` for all `m` gives
`Z_Farkas ≥ wᵀu_obs - Vpl·Δt·1ᵀμ`. -/
theorem thm3_2_weak [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ)
    (w : κ → ℝ) (mu : ι → ℝ) (hw : eNorm (Lᵀ *ᵥ w) ≤ 1) (hR : Rᵀ *ᵥ w = 0) (hmu : 0 ≤ mu)
    (haft : ∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) (hdip : ∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) :
    w ⬝ᵥ uobs - cap * ∑ i, mu i ≤ farkasDist L (anull Gaft Gdip R cap) uobs :=
  thm3_2_weak_proof Gaft Gdip R L hL cap hcap uobs w mu hw hR hmu haft hdip

/-- **Theorem 3(2), strong duality.** Some dual-feasible `(w, μ)` attains `Z_Farkas` exactly. -/
theorem thm3_2_strong [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α]
    {μ : Type*} [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ)
    (R : Matrix κ ν ℝ) (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap)
    (uobs : κ → ℝ) :
    ∃ (w : κ → ℝ) (mu : ι → ℝ), eNorm (Lᵀ *ᵥ w) ≤ 1 ∧ Rᵀ *ᵥ w = 0 ∧ 0 ≤ mu ∧
      (∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) ∧ (∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) ∧
      w ⬝ᵥ uobs - cap * ∑ i, mu i = farkasDist L (anull Gaft Gdip R cap) uobs :=
  thm3_2_strong_proof Gaft Gdip R L hL cap hcap uobs

/-- **Theorem 3(3), for any frame-invariant null set.** Let `u_obs = u₀ + L η` with `η` standard
Gaussian (so the noise is `N(0, Σ)`, `Σ = LLᵀ`), and let the null set `N` contain `u₀` and all its
frame translates `u + Rθ`. Then `P(Z_Farkas ≥ √D_eff + t) ≤ exp(-t²/2)` for every `t > 0`. -/
theorem thm3_3_general [Fintype κ] [DecidableEq κ] [Fintype ν] (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (N : Set (κ → ℝ))
    (hN : ∀ u ∈ N, ∀ θ : ν → ℝ, u + R *ᵥ θ ∈ N) (u0 : κ → ℝ) (hu0 : u0 ∈ N) (t : ℝ)
    (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L N (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm3_3_general_proof L hL R N hN u0 hu0 t ht

/-- **Theorem 3(3).** The Borell–TIS bound for the composite null set `A_null` under `H₀ : u₀ ∈ A_null`. -/
theorem thm3_3 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap) (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L (anull Gaft Gdip R cap) (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm3_3_proof Gaft Gdip R L hL cap u0 hu0 t ht

/-- **§4.1 and §4.2, printed tail values** `exp(-Z²/2)` for Borell–TIS excesses `Z`:
`3.0 ↦ ≤ 1.2·10⁻²`, `4.0 ↦ ≤ 3.4·10⁻⁴`, `5.0 ↦ ≤ 3.8·10⁻⁶`, `2.59 ↦ ≤ 3.5·10⁻²`,
`11.08 ↦ ≤ e^{-61.3} < 10⁻²⁶`. -/
theorem thm3_tail_values :
    Real.exp (-(3 : ℝ) ^ 2 / 2) ≤ 1.2e-2 ∧ Real.exp (-(4 : ℝ) ^ 2 / 2) ≤ 3.4e-4 ∧
      Real.exp (-(5 : ℝ) ^ 2 / 2) ≤ 3.8e-6 ∧ Real.exp (-(2.59 : ℝ) ^ 2 / 2) ≤ 3.5e-2 ∧
      Real.exp (-(11.08 : ℝ) ^ 2 / 2) ≤ Real.exp (-61.3) ∧ Real.exp (-61.3) < 1e-26 :=
  thm3_tail_values_proof

/-- **§6, printed tail values** `exp(-Z²/2)`: `3.31 ↦ ≤ 4.2·10⁻³`, `4.08 ↦ ≤ 2.5·10⁻⁴`,
`1.55 ↦ ≤ 0.31`, `0.86 ↦ ≤ 0.70`; and `1 - e^{-4.5} ≈ 98.89%`. -/
theorem thm5_tail_values :
    Real.exp (-(3.31 : ℝ) ^ 2 / 2) ≤ 4.2e-3 ∧ Real.exp (-(4.08 : ℝ) ^ 2 / 2) ≤ 2.5e-4 ∧
      Real.exp (-(1.55 : ℝ) ^ 2 / 2) ≤ 0.31 ∧ Real.exp (-(0.86 : ℝ) ^ 2 / 2) ≤ 0.70 ∧
      0.98885 ≤ 1 - Real.exp (-4.5) ∧ 1 - Real.exp (-4.5) < 0.98895 :=
  thm5_tail_values_proof

/-! ## Theorem 4 — deterministic prediction-space bound for profile regions -/

/-- **Theorem 4, the minimizer exists.** `χ²` attains its minimum on `K_mech⁺` (`Vpl ≥ 0`). -/
theorem thm4_minimizer [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (hV : 0 ≤ Vpl)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) :
    ∃ sstar ∈ kmech Vpl S, IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar :=
  thm4_minimizer_proof Vpl hV S Sig hSig G uobs

/-- **Theorem 4, proof step.** At a minimizer `s*` of `χ²` over `K_mech⁺`,
`χ²(s) ≥ χ²_min + ‖Σ^{-1/2} G (s - s*)‖²` for every `s ∈ K_mech⁺`. -/
theorem thm4_expansion [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ)
    (sstar : ι → ℝ) (hs : sstar ∈ kmech Vpl S) (hmin : IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar) :
    ∀ s ∈ kmech Vpl S, chi2 Sig G uobs sstar + mahal Sig (G *ᵥ (s - sstar)) ^ 2 ≤ chi2 Sig G uobs s :=
  thm4_expansion_proof Vpl S Sig hSig G uobs sstar hs hmin

/-- **Theorem 4.** The `Δχ²` profile region is the SOCP set `F_ρ` of radius `√(χ²_min + Δχ²)`, is
compact and convex, and every point satisfies `‖Σ^{-1/2} G (s - s*)‖₂ ≤ √Δχ²`. -/
theorem thm4 [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (sstar : ι → ℝ)
    (hs : sstar ∈ kmech Vpl S) (hmin : IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar) (dchi : ℝ)
    (hd : 0 < dchi) :
    {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} =
        feasRho Vpl S Sig G uobs (Real.sqrt (chi2 Sig G uobs sstar + dchi)) ∧
      IsCompact {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} ∧
      Convex ℝ {s | s ∈ kmech Vpl S ∧ chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi} ∧
      ∀ s, s ∈ kmech Vpl S → chi2 Sig G uobs s ≤ chi2 Sig G uobs sstar + dchi →
        mahal Sig (G *ᵥ (s - sstar)) ≤ Real.sqrt dchi :=
  thm4_proof Vpl S Sig hSig G uobs sstar hs hmin dchi hd

/-! ## Theorem 5 — viscoelastic misalignment cones and the effective-viscosity proxy ceiling -/

/-- **Theorem 5(1).** Replacing `A_null` by `A_null + C_visco^CD(κ)` keeps a convex null set, and the
Borell–TIS bound of Theorem 3(3) holds for it verbatim (no closedness or attainment needed). -/
theorem thm5_1 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (Gvol : (υ → Fin 5 → ℝ) →ₗ[ℝ] (κ → ℝ))
    (act : υ → Prop) (kap : ℝ) (hkap : 0 ≤ kap) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap + viscoCone Gvol act kap) (t : ℝ) (ht : 0 < t) :
    Convex ℝ (anull Gaft Gdip R cap + viscoCone Gvol act kap) ∧
      stdGauss κ {η | Real.sqrt (dEff R) + t ≤
          farkasDist L (anull Gaft Gdip R cap + viscoCone Gvol act kap) (u0 + L *ᵥ η)} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm5_1_proof Gaft Gdip R L hL cap Gvol act kap hkap u0 hu0 t ht

/-- **Theorem 5(2), the feasibility event.** The true field meets the whitened misfit constraint
`‖P L⁻¹(u_obs - u_true)‖₂ ≤ Z_tol = √D_eff + t` except with probability at most `exp(-t²/2)`. -/
theorem thm5_2_event [Fintype κ] [DecidableEq κ] [Fintype ν] (L : Matrix κ κ ℝ)
    (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (P : Matrix κ κ ℝ) (hP : IsPerpProj P (L⁻¹ * R))
    (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t < eNorm (P *ᵥ (L⁻¹ *ᵥ (L *ᵥ η)))} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm5_2_event_proof L hL R P hP t ht

/-- **Theorem 5(2), the effective-viscosity proxy ceiling.** On the feasibility event the true field
(orthonormal coordinates `a`, zero off the active set) has potency `∑ V_v ‖ε_v‖_F ≥ I_min > 0`. Then
some active voxel with nonzero strain has proxy `‖σ'₀,ᵥ‖ Δt / (2‖ε_v‖_F) ≤ η_eff^max =
Δt ∑ V_v ‖σ'₀,ᵥ‖ / (2 I_min)` (voxels with zero strain have infinite proxy and never attain the
infimum). -/
theorem thm5_2 [Fintype υ] (act : υ → Prop) [DecidablePred act] (Vv sig : υ → ℝ)
    (hVv : ∀ v, 0 < Vv v) (hsig : ∀ v, act v → 0 < sig v) (dt : ℝ) (hdt : 0 < dt)
    (a : υ → Fin 5 → ℝ) (hoff : ∀ v, ¬ act v → a v = 0) (Imin : ℝ) (hI : 0 < Imin)
    (hfeas : Imin ≤ ∑ v ∈ univ.filter act, Vv v * frob a v) :
    ∃ v, act v ∧ 0 < frob a v ∧
      sig v * dt / (2 * frob a v) ≤ dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * Imin) :=
  thm5_2_proof act Vv sig hVv hsig dt hdt a hoff Imin hI hfeas

/-- **Theorem 5(2), coaxial variant (`κ > 0`).** With the coaxial potency `I_min^∥ ≤ ∑ V_v α_{v,1}`
(`α_{v,1} = a v 0 ≤ ‖ε_v‖_F`), `0 < I_min^∥`, the ceiling `Δt ∑ V_v ‖σ'₀,ᵥ‖ / (2 I_min^∥)` is valid,
and equals `μ Δt ∑ V_v ‖σ'₀,ᵥ‖ / min ∑ M_v^∥` with `min ∑ M_v^∥ = 2μ I_min^∥`. -/
theorem thm5_2_coaxial [Fintype υ] (act : υ → Prop) [DecidablePred act] (Vv sig : υ → ℝ)
    (hVv : ∀ v, 0 < Vv v) (hsig : ∀ v, act v → 0 < sig v) (dt : ℝ) (hdt : 0 < dt)
    (a : υ → Fin 5 → ℝ) (hoff : ∀ v, ¬ act v → a v = 0) (Ipar : ℝ) (hI : 0 < Ipar)
    (hfeas : Ipar ≤ ∑ v ∈ univ.filter act, Vv v * a v 0) (mu : ℝ) (hmu : 0 < mu) :
    (∃ v, act v ∧ 0 < frob a v ∧
      sig v * dt / (2 * frob a v) ≤ dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * Ipar)) ∧
      mu * dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * mu * Ipar) =
        dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * Ipar) :=
  thm5_2_coaxial_proof act Vv sig hVv hsig dt hdt a hoff Ipar hI hfeas mu hmu

/-- **Theorem 5(2), `κ = 0`.** In the coaxial cone (`κ = 0`) every active voxel has
`‖ε_v‖_F = α_{v,1}`, so the coaxial and full potencies coincide. -/
theorem thm5_2_kappa_zero [Fintype υ] (act : υ → Prop) (a : υ → Fin 5 → ℝ)
    (ha : InViscoCone act 0 a) : ∀ v, act v → frob a v = a v 0 :=
  thm5_2_kappa_zero_proof act a ha

/-- **Theorem 5(2), the joint SOCP.** Parameters `θ : Θ` (afterslip, relocking, frame, viscous
eigenstrain `field θ` in orthonormal coordinates); `admissible θ` holds the patch caps, the
relocking cap and the misalignment cone `C_visco^CD(κ)`; `umodel θ` is the model prediction. The
true parameters `θs` are admissible (the paper's conditional hypothesis) and `u_obs = umodel θs + Lη`.
`I_min(η)`, `I_min^∥(η)` are the minimal viscous and coaxial potencies over the feasible set
`{θ admissible : ‖P L⁻¹(u_obs - umodel θ)‖₂ ≤ Z_tol = √D_eff + t}`. Then `I_min^∥ ≤ I_min`, they are
equal at `κ = 0`, and outside an event of probability `≤ exp(-t²/2)`: if `I_min > 0` (resp.
`I_min^∥ > 0`), some active voxel with positive true strain has proxy `‖σ'₀,ᵥ‖Δt/(2‖ε_v‖_F)` at most
`Δt ∑ V_v‖σ'₀,ᵥ‖ / (2 I_min)` (resp. `/(2 I_min^∥)`). -/
theorem thm5_2_joint [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype υ] {Θ : Type*}
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (R : Matrix κ ν ℝ) (P : Matrix κ κ ℝ)
    (hP : IsPerpProj P (L⁻¹ * R)) (t : ℝ) (ht : 0 < t) (act : υ → Prop) [DecidablePred act]
    (Vv sig : υ → ℝ) (hVv : ∀ v, 0 < Vv v) (hsig : ∀ v, act v → 0 < sig v) (dt : ℝ)
    (hdt : 0 < dt) (kap : ℝ) (admissible : Θ → Prop) (umodel : Θ → κ → ℝ)
    (field : Θ → υ → Fin 5 → ℝ) (hcone : ∀ θ, admissible θ → InViscoCone act kap (field θ))
    (θs : Θ) (hθs : admissible θs) :
    let feas : (κ → ℝ) → Set Θ := fun η => {θ | admissible θ ∧
      eNorm (P *ᵥ (L⁻¹ *ᵥ (umodel θs + L *ᵥ η - umodel θ))) ≤ Real.sqrt (dEff R) + t}
    let Imin : (κ → ℝ) → ℝ := fun η =>
      sInf ((fun θ => ∑ v ∈ univ.filter act, Vv v * frob (field θ) v) '' feas η)
    let Ipar : (κ → ℝ) → ℝ := fun η =>
      sInf ((fun θ => ∑ v ∈ univ.filter act, Vv v * field θ v 0) '' feas η)
    let X : ℝ := ∑ v ∈ univ.filter act, Vv v * sig v
    (∀ η, Ipar η ≤ Imin η) ∧ (kap = 0 → ∀ η, Ipar η = Imin η) ∧
      stdGauss κ {η | ¬ ((0 < Imin η → ∃ v, act v ∧ 0 < frob (field θs) v ∧
            sig v * dt / (2 * frob (field θs) v) ≤ dt * X / (2 * Imin η)) ∧
          (0 < Ipar η → ∃ v, act v ∧ 0 < frob (field θs) v ∧
            sig v * dt / (2 * frob (field θs) v) ≤ dt * X / (2 * Ipar η)))} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm5_2_joint_proof L hL R P hP t ht act Vv sig hVv hsig dt hdt kap admissible umodel field hcone θs hθs

end MegathrustSlipGauge
