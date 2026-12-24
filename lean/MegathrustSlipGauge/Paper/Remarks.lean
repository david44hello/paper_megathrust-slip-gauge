-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.Dislocation
public import MegathrustSlipGauge.Proofs.Example
public import MegathrustSlipGauge.Proofs.Profile
public import MegathrustSlipGauge.Proofs.TailValues
public import MegathrustSlipGauge.Proofs.Noise

/-!
# Steps of the proofs, an example and printed numbers

Facts that the paper states inside its proofs and in the text. They are not part of the five theorems.
-/

@[expose] public section

namespace MegathrustSlipGauge

open Matrix MeasureTheory ProbabilityTheory Finset

variable {ι κ ν α υ : Type*}

/-- **Theorem 1 (1), the hypotheses can hold together.** There are a flat fault in the half-space
with connected cut domains, a nonnegative slip function `ψ` that is not zero on the fault, and a
displacement of finite energy with the jump `-ψ e`. It is a displacement of the whole space and of
the half-space. It need not be in equilibrium. -/
theorem thm1_1_example :
    ∃ (F : Fault) (ψ : Space → ℝ) (u : Space → Space) (E : Space → Tensor),
      F.surface ⊆ halfSpace ∧ IsConnected (F.cut Set.univ) ∧ IsConnected (F.cut halfSpace) ∧
      (∀ x, 0 ≤ ψ x) ∧ IsIndependentSlip F (fun _ : Unit => ψ) ∧
      IsDisplacement Set.univ F u E (slipJump F ψ) ∧
      IsDisplacement halfSpace F u E (slipJump F ψ) :=
  exists_displacement_with_jump

/-- **Theorem 1(3), proof step.** `S = A⁻¹K` with `K ≻ 0` and `A > 0`: every (complex) eigenvalue
of `S` is real and strictly positive. -/
theorem thm1_3_eigenvalues [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (lam : ℂ) (v : ι → ℂ) (hv : v ≠ 0)
    (heig : (basisAvg A K).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    lam.im = 0 ∧ 0 < lam.re :=
  thm1_3_eigenvalues_proof K hK A hA lam v hv heig

/-- **Theorem 1(3), blocks.** Under the hypotheses of `thm1_3_mmatrix`, for any partition `A ∪ B`:
`S_AA` is invertible with `S_AA⁻¹ ≥ 0`, and `-S_AB ≥ 0`. -/
theorem thm1_3_blocks [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (A : ι → ℝ) (hA : ∀ i, 0 < A i) (hZ : IsZMatrix (basisAvg A K)) (p : ι → Prop)
    [DecidablePred p] :
    IsUnit (blockAA (basisAvg A K) p).det ∧ (∀ a b, 0 ≤ (blockAA (basisAvg A K) p)⁻¹ a b) ∧
      ∀ a b, 0 ≤ -blockAB (basisAvg A K) p a b :=
  thm1_3_blocks_proof K hK A hA hZ p

/-- **Theorem 1 (4), the example in the proof.** The matrix `exampleMatrix` is a symmetric positive
definite Z-matrix. For `s_B = 1` the shadow is `(1.1, 0.6)`, so the first node overshoots
`V_pl = 1`. With `s_A = (1, 0)` the stressing rates on the zone are `(0.4, -1.1)`, negative only on
the second node. -/
theorem thm1_4_example :
    exampleMatrix.PosDef ∧ IsZMatrix exampleMatrix ∧
      (∀ i, shadow exampleMatrix (· ≠ 2) ![1, 0, 1] i = (![1.1, 0.6, 0] : Fin 3 → ℝ) i.1) ∧
      (exampleMatrix *ᵥ ![1, 0, 1]) 0 = 0.4 ∧ (exampleMatrix *ᵥ ![1, 0, 1]) 1 = -1.1 :=
  thm1_4_example_proof

/-- **Non-vacuity of `IsPerpProj`.** Every column space has an orthogonal-complement projector. -/
theorem isPerpProj_exists [Fintype κ] [Fintype ν] (W : Matrix κ ν ℝ) :
    ∃ P : Matrix κ κ ℝ, IsPerpProj P W :=
  isPerpProj_exists_proof W

/-- **Theorem 4, proof step.** At a minimizer `s*` of `χ²` over `K_mech⁺`,
`χ²(s) ≥ χ²_min + ‖Σ^{-1/2} G (s - s*)‖²` for every `s ∈ K_mech⁺`. -/
theorem thm4_expansion [Fintype ι] [Fintype κ] [DecidableEq κ] (Vpl : ℝ) (S : Matrix ι ι ℝ)
    (Sig : Matrix κ κ ℝ) (hSig : Sig.PosDef) (G : Matrix κ ι ℝ) (uobs : κ → ℝ)
    (sstar : ι → ℝ) (hs : sstar ∈ kmech Vpl S) (hmin : IsMinOn (chi2 Sig G uobs) (kmech Vpl S) sstar) :
    ∀ s ∈ kmech Vpl S, chi2 Sig G uobs sstar + mahal Sig (G *ᵥ (s - sstar)) ^ 2 ≤ chi2 Sig G uobs s :=
  thm4_expansion_proof Vpl S Sig hSig G uobs sstar hs hmin

/-- **§4.1 and §4.2, printed tail values** `exp(-Z²/2)` for Borell–TIS excesses `Z`:
`3.0 ↦ ≤ 1.2·10⁻²`, `4.0 ↦ ≤ 3.4·10⁻⁴`, `5.0 ↦ ≤ 3.8·10⁻⁶`, `2.59 ↦ ≤ 3.5·10⁻²`,
`4.51 ↦ ≤ 3.9·10⁻⁵`, `11.08 ↦ ≤ e^{-61.3} < 10⁻²⁶`. -/
theorem thm3_tail_values :
    Real.exp (-(3 : ℝ) ^ 2 / 2) ≤ 1.2e-2 ∧ Real.exp (-(4 : ℝ) ^ 2 / 2) ≤ 3.4e-4 ∧
      Real.exp (-(5 : ℝ) ^ 2 / 2) ≤ 3.8e-6 ∧ Real.exp (-(2.59 : ℝ) ^ 2 / 2) ≤ 3.5e-2 ∧
      Real.exp (-(4.51 : ℝ) ^ 2 / 2) ≤ 3.9e-5 ∧
      Real.exp (-(11.08 : ℝ) ^ 2 / 2) ≤ Real.exp (-61.3) ∧ Real.exp (-61.3) < 1e-26 :=
  thm3_tail_values_proof

/-- **§6, printed tail values** `exp(-Z²/2)`: `3.31 ↦ ≤ 4.2·10⁻³`, `4.08 ↦ ≤ 2.5·10⁻⁴`,
`1.55 ↦ ≤ 0.31`, `0.86 ↦ ≤ 0.70`; and `1 - e^{-4.5} ≈ 98.89%`. -/
theorem thm5_tail_values :
    Real.exp (-(3.31 : ℝ) ^ 2 / 2) ≤ 4.2e-3 ∧ Real.exp (-(4.08 : ℝ) ^ 2 / 2) ≤ 2.5e-4 ∧
      Real.exp (-(1.55 : ℝ) ^ 2 / 2) ≤ 0.31 ∧ Real.exp (-(0.86 : ℝ) ^ 2 / 2) ≤ 0.70 ∧
      0.98885 ≤ 1 - Real.exp (-4.5) ∧ 1 - Real.exp (-4.5) < 0.98895 :=
  thm5_tail_values_proof

end MegathrustSlipGauge
