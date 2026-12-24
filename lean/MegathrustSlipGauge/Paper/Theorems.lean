-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import MegathrustSlipGauge.Proofs.ContinuumMain
public import MegathrustSlipGauge.Proofs.Farkas
public import MegathrustSlipGauge.Proofs.JointProgram
public import MegathrustSlipGauge.Proofs.Maxwell

public import MegathrustSlipGauge.Proofs.StrongDuality

/-!
# The theorems of the paper

Theorems 1 to 5, one Lean theorem for each claim, with the numbers of the paper. No theorem uses a fact of
continuum elasticity as a hypothesis. The equilibrium displacements of Theorem 1 are given, and the
theorems hold for all of them.
-/

@[expose] public section

namespace MegathrustSlipGauge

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
            (slipJump F fun x => ∑ i, s i * ψ i x)) :=
  continuum_stiffness_posDef hΩ F hF hcut hC hψ hu

/-- **Theorem 1, the stiffness matrix is well defined.** Let `Ω` be an open set with an elasticity
tensor `C`. Two equilibrium displacements with the same jump have the same strain almost everywhere. So the stiffness matrix does not depend on the choice of
the equilibrium displacements. -/
theorem thm1_1_unique {Ω : Set Space} (hΩ : IsOpen Ω) (F : Fault) {C : Space → Moduli}
    (hC : IsElasticityTensor Ω C) {g : ι → Space → Space} {u u' : ι → Space → Space}
    {E E' : ι → Space → Tensor} (hu : ∀ i, IsEquilibrium Ω F C (u i) (E i) (g i))
    (hu' : ∀ i, IsEquilibrium Ω F C (u' i) (E' i) (g i)) :
    (∀ i, E i =ᵐ[volume.restrict (F.cut Ω)] E' i) ∧ stiffness Ω F C E = stiffness Ω F C E' :=
  continuum_stiffness_unique hΩ F hC hu hu'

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
          (stiffness Set.univ F (fun _ => isotropic lam mu) E) i i :=
  continuum_softening F hcut hmu hlam hψ hψ0 hu hv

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

/-- **Theorem 1(3), stress shadow.** Under the hypotheses of `thm1_3_mmatrix`, a frictionless zone
`(S s)_A = 0` driven by `s_B ≥ 0` satisfies
`s_A = s_A^shadow = -S_AA⁻¹ S_AB s_B ≥ 0`. -/
theorem thm1_3_shadow [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (s : ι → ℝ) (hfree : ∀ i, p i → (basisAvg A K *ᵥ s) i = 0)
    (hB : ∀ j, ¬ p j → 0 ≤ s j) :
    (fun i : {i // p i} => s i.1) = shadow (basisAvg A K) p s ∧
      0 ≤ shadow (basisAvg A K) p s :=
  thm1_3_shadow_proof K hK A hA hZ p s hfree hB

/-- **Theorem 1(4).** Under the hypotheses of `thm1_3_mmatrix`, if `(s_A^shadow)_k > Vpl` for some
`k ∈ A`, then the cap `s_A ≤ Vpl·1_A` at fixed `s_B` forces `(S s)_j < 0` at some node `j ∈ A`. -/
theorem thm1_4 [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] (Vpl : ℝ) (s : ι → ℝ) (hover : ∃ k, Vpl < shadow (basisAvg A K) p s k)
    (hcap : ∀ i, p i → s i ≤ Vpl) :
    ∃ j, p j ∧ (basisAvg A K *ᵥ s) j < 0 :=
  thm1_4_proof K hK A hA hZ p Vpl s hover hcap

/-! ## Theorem 2 — strong duality and dual witnesses

In Theorems 2 and 4 the covariance `Σ` is positive definite. -/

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
        -dualBound Vpl Sig uobs rho w be = c ⬝ᵥ s) :=
  thm2_1_zero_gap_proof Vpl hV S Sig hSig G uobs rho hrho c hslater

/-- **Theorem 2(2), every lower bound has a witness.** Under Slater's condition, for `Vpl > 0`,
`ρ > 0` and at least one patch, every valid lower bound `cᵀs ≥ L` on `F_ρ` admits a dual witness
with dual value exactly `L`. -/
theorem thm2_2_every_bound [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (Vpl : ℝ)
    (hV : 0 < Vpl) (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef)
    (G : Matrix κ ι ℝ) (uobs : κ → ℝ) (rho : ℝ) (hrho : 0 < rho) (c : ι → ℝ)
    (hslater : ∃ s0 ∈ kmech Vpl S, mahal Sig (uobs + G *ᵥ s0) < rho) (L : ℝ)
    (hL : ∀ s ∈ feasRho Vpl S Sig G uobs rho, L ≤ c ⬝ᵥ s) :
    ∃ w al be ga, IsDualWitness S G c w al be ga ∧ dualBound Vpl Sig uobs rho w be = L :=
  thm2_2_every_bound_proof Vpl hV S Sig hSig G uobs rho hrho c hslater L hL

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

/-! ## Theorem 3 — reduction of the relocking, dual witness, Gaussian concentration

In Theorems 3 and 5 the matrix `L` with `Σ = L Lᵀ` is invertible, so `Σ` is positive definite. -/

/-- **Theorem 3, the null set is closed and convex.** -/
theorem thm3_anull_closed_convex [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (cap : ℝ) :
    IsClosed (anull Gaft Gdip R cap) ∧ Convex ℝ (anull Gaft Gdip R cap) :=
  thm3_anull_closed_convex_proof Gaft Gdip R cap

/-- **Theorem 3, primal attainment.** For a cap that is not negative,
`Z_Farkas = min_{u ∈ A_null} ‖L⁻¹(u_obs - u)‖₂` is attained. -/
theorem thm3_attained [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ) :
    ∃ u ∈ anull Gaft Gdip R cap, farkasDist L (anull Gaft Gdip R cap) uobs = eNorm (L⁻¹ *ᵥ (uobs - u)) :=
  thm3_attained_proof Gaft Gdip R L hL cap hcap uobs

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
      (farkasDist L (anull (fun _ : Unit => Gaft) (fun _ : Unit => Gdip) R (Vpl * dt)) uobs) :=
  thm3_1_proof Gaft Gdip R L hL P hP Vpl dt hV hdt hcone uobs

/-- **Theorem 3(2), certified lower bound.** Let the cap `Vpl·Δt` be not negative. Every `(w, μ)`
with `‖Lᵀw‖₂ ≤ 1`, `Rᵀw = 0`, `μ ≥ 0`, `G_after⁽ᵐ⁾ᵀ w ≤ 0` and `G_dip⁽ᵐ⁾ᵀ w + μ ≥ 0` for all `m`
gives `Z_Farkas ≥ wᵀu_obs - Vpl·Δt·1ᵀμ`. -/
theorem thm3_2_weak [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (hcap : 0 ≤ cap) (uobs : κ → ℝ)
    (w : κ → ℝ) (mu : ι → ℝ) (hw : eNorm (Lᵀ *ᵥ w) ≤ 1) (hR : Rᵀ *ᵥ w = 0) (hmu : 0 ≤ mu)
    (haft : ∀ m, (Gaft m)ᵀ *ᵥ w ≤ 0) (hdip : ∀ m, 0 ≤ (Gdip m)ᵀ *ᵥ w + mu) :
    w ⬝ᵥ uobs - cap * ∑ i, mu i ≤ farkasDist L (anull Gaft Gdip R cap) uobs :=
  thm3_2_weak_proof Gaft Gdip R L hL cap hcap uobs w mu hw hR hmu haft hdip

/-- **Theorem 3(2), strong duality.** For a cap that is not negative, some dual-feasible `(w, μ)`
attains `Z_Farkas` exactly. -/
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

/-- **Theorem 3(3).** The Borell–TIS bound for the composite null set `A_null` under
`H₀ : u₀ ∈ A_null`, for every `t > 0`. -/
theorem thm3_3 [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap) (t : ℝ) (ht : 0 < t) :
    stdGauss κ {η | Real.sqrt (dEff R) + t ≤ farkasDist L (anull Gaft Gdip R cap) (u0 + L *ᵥ η)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm3_3_proof Gaft Gdip R L hL cap u0 hu0 t ht

/-! ## Theorem 4 — bound in the space of predictions for profile regions -/

/-- **Theorem 4, the minimizer exists.** `χ²` attains its minimum on `K_mech⁺` (`Vpl ≥ 0`). -/
theorem thm4_minimizer [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (hV : 0 ≤ Vpl)
    (S : Matrix ι ι ℝ) (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ)
    (uobs : κ → ℝ) :
    ∃ sstar ∈ kmech Vpl S, IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar :=
  thm4_minimizer_proof Vpl hV S Sig hSig G uobs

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
        mahal Sig (G *ᵥ (s - sstar)) ≤ Real.sqrt dchi :=
  thm4_proof Vpl S Sig hSig G uobs sstar hs hmin dchi hd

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
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  thm5_1_proof Gaft Gdip R L hL cap Gvol act kap hkap u0 hu0 t ht

/-- **Theorem 5 (2), the joint program is convex.** For positive voxel volumes and every opening `kap`
of the cone, also for `kap = 0`, the feasible set is closed and convex, and the viscous potency and the coaxial potency are
convex functions on it. The matrix `L` with `Σ = L Lᵀ` is invertible. -/
theorem thm5_2_convex {μ π : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Fintype π] [Fintype ι] [Fintype υ] (J : JointModel κ μ π ι υ)
    [DecidablePred J.act] (P : Matrix κ κ ℝ) {L : Matrix κ κ ℝ} (_hL : IsUnit L.det) (tol : ℝ)
    (uobs : κ → ℝ) {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v) :
    IsClosed (J.feasible P L tol uobs) ∧ Convex ℝ (J.feasible P L tol uobs) ∧
      ConvexOn ℝ (J.feasible P L tol uobs) (J.potency Vv) ∧
      ConvexOn ℝ (J.feasible P L tol uobs) (J.coaxialPotency Vv) :=
  joint_program_convex J P L tol uobs hVv

/-- **Theorem 5 (2), the minima exist.** If `kap ≥ 0`, the voxel volumes are positive and the feasible
set is not empty, then the viscous potency and the coaxial potency attain their minima on it. -/
theorem thm5_2_attained {μ π : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Fintype π] [Fintype ι] [Fintype υ] (J : JointModel κ μ π ι υ)
    [DecidablePred J.act] (hkap : 0 ≤ J.kap) (P : Matrix κ κ ℝ) {L : Matrix κ κ ℝ}
    (_hL : IsUnit L.det) (tol : ℝ) (uobs : κ → ℝ) {Vv : υ → ℝ} (hVv : ∀ v, 0 < Vv v)
    (hne : (J.feasible P L tol uobs).Nonempty) :
    (∃ θ ∈ J.feasible P L tol uobs, IsMinOn (J.potency Vv) (J.feasible P L tol uobs) θ) ∧
      ∃ θ ∈ J.feasible P L tol uobs, IsMinOn (J.coaxialPotency Vv) (J.feasible P L tol uobs) θ :=
  joint_program_attained J hkap P L tol uobs hVv hne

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
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) :=
  joint_program_ceiling J hkap L hL R P hP t ht hVv hsig dt hdt θs hθs f

/-- **Theorem 5 (2), the ceiling in terms of the seismic moment.** Let `Ipar > 0` be the minimum of
the coaxial potency on a set `S` of parameters, and let `mu > 0`. Then the minimum of the coaxial
moment `∑ 2 mu V_v α_{v,1}` on `S` is `2 mu Ipar`, and the ceiling `Δt X / (2 Ipar)` is `mu Δt X`
divided by the minimal moment. -/
theorem thm5_2_moment {μ π : Type*} [Fintype υ] (J : JointModel κ μ π ι υ) [DecidablePred J.act]
    (Vv : υ → ℝ) (S : Set (JointParams μ π ι υ)) {Ipar : ℝ} (hI : 0 < Ipar)
    (hmin : IsLeast (J.coaxialPotency Vv '' S) Ipar) {mu : ℝ} (hmu : 0 < mu) (dt X : ℝ) :
    IsLeast ((fun θ => ∑ v ∈ univ.filter J.act, 2 * mu * Vv v * θ.2.2 v 0) '' S) (2 * mu * Ipar) ∧
      mu * dt * X / (2 * mu * Ipar) = dt * X / (2 * Ipar) :=
  joint_program_moment J Vv S hI hmin hmu dt X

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
      Filter.Tendsto (fun dt => sig * dt / (2 * eps dt)) (nhdsWithin 0 (Set.Ioi 0)) (nhds eta) :=
  maxwell_proxy hmu heta hsig h0 hode



end MegathrustSlipGauge
