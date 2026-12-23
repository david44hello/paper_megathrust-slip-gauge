-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.Elastic

/-!
# The example in the proof of Theorem 1 (4)
-/

@[expose] public section

namespace MegathrustSlipGauge

open Matrix

/-- The stiffness matrix of the example. The first two nodes form the zone `A`. -/
def exampleMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, -1.6; -1, 2, -0.1; -1.6, -0.1, 3]

theorem exampleMatrix_posDef : exampleMatrix.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleMatrix]
  · have h : star x ⬝ᵥ (exampleMatrix *ᵥ x) = 2 * (x 0 - x 1 / 2 - 0.8 * x 2) ^ 2 +
        1.5 * (x 1 - 0.6 * x 2) ^ 2 + 1.18 * x 2 ^ 2 := by
      simp [exampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [h]
    by_contra hn
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 2 - 0.8 * x 2), sq_nonneg (x 1 - 0.6 * x 2), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      rw [h2] at hn
      nlinarith [sq_nonneg (x 0 - x 1 / 2 - 0.8 * 0), sq_nonneg (x 1)]
    have h0 : x 0 = 0 := by
      rw [h2, h1] at hn
      nlinarith [sq_nonneg (x 0)]
    exact hx (by ext i; fin_cases i <;> assumption)

theorem thm1_4_example_proof :
    exampleMatrix.PosDef ∧ IsZMatrix exampleMatrix ∧
      (∀ i, shadow exampleMatrix (· ≠ 2) ![1, 0, 1] i = (![1.1, 0.6, 0] : Fin 3 → ℝ) i.1) ∧
      (exampleMatrix *ᵥ ![1, 0, 1]) 0 = 0.4 ∧ (exampleMatrix *ᵥ ![1, 0, 1]) 1 = -1.1 := by
  have hZ : IsZMatrix exampleMatrix := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [exampleMatrix] at hij ⊢ <;> norm_num
  have hS : basisAvg (fun _ => 1) exampleMatrix = exampleMatrix := by simp [basisAvg]
  refine ⟨exampleMatrix_posDef, hZ, ?_, ?_, ?_⟩
  · have h := (thm1_3_shadow_proof exampleMatrix exampleMatrix_posDef (fun _ => 1)
      (fun _ => one_pos) (by rwa [hS]) (· ≠ 2) ![1.1, 0.6, 1] (fun i hi => by
        rw [hS]
        fin_cases i
        · simp [exampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
        · simp [exampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
        · exact absurd rfl hi) (fun j hj => by
        obtain rfl : j = 2 := not_not.mp hj
        simp)).1
    rw [hS] at h
    intro i
    have h1 : shadow exampleMatrix (· ≠ 2) ![1, 0, 1] = shadow exampleMatrix (· ≠ 2) ![1.1, 0.6, 1] := by
      unfold shadow
      congr 2
      ext j
      have hj : j.1 = 2 := not_not.mp j.2
      simp [hj]
    rw [h1, ← h]
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · simp
    · simp
    · exact absurd rfl hi
  · simp [exampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [exampleMatrix, mulVec, dotProduct, Fin.sum_univ_three]; norm_num

end MegathrustSlipGauge
