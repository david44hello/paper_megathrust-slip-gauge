-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

private theorem exp_upper (n : ℕ) (r : ℝ) {x : ℝ} (hr : 0 ≤ r)
    (hx : x ≤ -((n : ℝ) + r)) :
    Real.exp x ≤ (2.71828 ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120))⁻¹ := by
  apply (Real.exp_le_exp.mpr hx).trans
  rw [Real.exp_neg, Real.exp_add, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n) _ (by positivity)
    (by positivity)
  have h := Real.sum_le_exp_of_nonneg hr 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem thm3_tail_values_proof :
    Real.exp (-(3 : ℝ) ^ 2 / 2) ≤ 1.2e-2 ∧ Real.exp (-(4 : ℝ) ^ 2 / 2) ≤ 3.4e-4 ∧
      Real.exp (-(5 : ℝ) ^ 2 / 2) ≤ 3.8e-6 ∧ Real.exp (-(2.59 : ℝ) ^ 2 / 2) ≤ 3.5e-2 ∧
      Real.exp (-(4.51 : ℝ) ^ 2 / 2) ≤ 3.9e-5 ∧
      Real.exp (-(11.08 : ℝ) ^ 2 / 2) ≤ Real.exp (-61.3) ∧ Real.exp (-61.3) < 1e-26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (exp_upper 4 0.5 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 8 0 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 12 0.5 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 3 0.35405 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 10 0.17005 (by norm_num) (by norm_num)).trans
    norm_num
  · exact Real.exp_le_exp.mpr (by norm_num)
  · apply lt_of_le_of_lt (exp_upper 60 0 (by norm_num) (by norm_num))
    norm_num

theorem thm5_tail_values_proof :
    Real.exp (-(3.31 : ℝ) ^ 2 / 2) ≤ 4.2e-3 ∧ Real.exp (-(4.08 : ℝ) ^ 2 / 2) ≤ 2.5e-4 ∧
      Real.exp (-(1.55 : ℝ) ^ 2 / 2) ≤ 0.31 ∧ Real.exp (-(0.86 : ℝ) ^ 2 / 2) ≤ 0.70 ∧
      0.98885 ≤ 1 - Real.exp (-4.5) ∧ 1 - Real.exp (-4.5) < 0.98895 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (exp_upper 5 0.47805 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 8 0.3232 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 1 0.20125 (by norm_num) (by norm_num)).trans
    norm_num
  · apply (exp_upper 0 0.3698 (by norm_num) (by norm_num)).trans
    norm_num
  · have h := exp_upper 4 0.5 (x := -4.5) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  · have h : Real.exp 4.5 ^ 2 < 90.3 ^ 2 := by
      rw [sq, ← Real.exp_add, show (4.5 : ℝ) + 4.5 = (9 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 9)
        (by norm_num)
    have he : Real.exp 4.5 < 90.3 := by nlinarith [Real.exp_pos 4.5]
    rw [Real.exp_neg]
    have hh := one_div_lt_one_div_of_lt (Real.exp_pos 4.5) he
    rw [one_div, one_div] at hh
    linarith

end MegathrustSlipGauge
