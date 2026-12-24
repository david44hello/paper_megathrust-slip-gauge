-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.Noise
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

section
variable [Fintype ι]

/-- Any positive lower bound on integrated strain gives the viscosity ceiling at
some voxel with nonzero strain. A zero-strain voxel is never a denominator. -/
private theorem viscosity_witness (vol stress strain : ι → ℝ)
    (dt I : ℝ) (hdt : 0 ≤ dt) (hI : 0 < I)
    (hv : ∀ i, 0 < vol i) (hs : ∀ i, 0 ≤ stress i) (he : ∀ i, 0 ≤ strain i)
    (hbound : I ≤ ∑ i, vol i * strain i) :
    ∃ i, 0 < strain i ∧ dt * stress i / (2 * strain i) ≤
      (dt * ∑ j, vol j * stress j) / (2 * I) := by
  let T := dt * ∑ j, vol j * stress j
  have hT : 0 ≤ T :=
    mul_nonneg hdt (Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hs i))
  have hex : ∃ i, 0 < strain i := by
    by_contra! hn
    exact (hI.trans_le hbound).not_ge (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hv i).le (hn i))
  obtain ⟨k, hk'⟩ := hex
  by_contra! h
  have strict (i : ι) (hi : 0 < strain i) :
      T * (vol i * strain i) < (dt * I) * (vol i * stress i) := by
    have hi' : T / (2 * I) < dt * stress i / (2 * strain i) := h i hi
    rw [div_lt_div_iff₀ (mul_pos two_pos hI) (mul_pos two_pos hi)] at hi'
    linarith only [mul_lt_mul_of_pos_left hi' (hv i)]
  have each (i : ι) : T * (vol i * strain i) ≤ (dt * I) * (vol i * stress i) := by
    rcases (he i).eq_or_lt with hi | hi
    · rw [← hi, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hdt hI.le) (mul_nonneg (hv i).le (hs i))
    exact (strict i hi).le
  have hsum : (∑ i, T * (vol i * strain i)) < ∑ i, (dt * I) * (vol i * stress i) :=
    Finset.sum_lt_sum (fun i _ => each i) ⟨k, Finset.mem_univ _, strict k hk'⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have heq : dt * I * (∑ i, vol i * stress i) = T * I := by unfold T; ring
  rw [heq] at hsum
  exact hsum.not_ge (mul_le_mul_of_nonneg_left hbound hT)

end

theorem thm5_2_proof [Fintype υ] (act : υ → Prop) [DecidablePred act] (Vv sig : υ → ℝ)
    (hVv : ∀ v, 0 < Vv v) (hsig : ∀ v, act v → 0 < sig v) (dt : ℝ) (hdt : 0 < dt)
    (a : υ → Fin 5 → ℝ) (hoff : ∀ v, ¬ act v → a v = 0) (Imin : ℝ) (hI : 0 < Imin)
    (hfeas : Imin ≤ ∑ v ∈ univ.filter act, Vv v * frob a v) :
    ∃ v, act v ∧ 0 < frob a v ∧
      sig v * dt / (2 * frob a v) ≤ dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * Imin) := by
  -- All sums already restrict to the active set.
  have _hoff := hoff
  have hsum (f : υ → ℝ) :
      (∑ v ∈ univ.filter act, f v) = ∑ v : {u // act u}, f v.1 :=
    Finset.sum_subtype _ (by simp) _
  rw [hsum] at hfeas
  rw [hsum]
  obtain ⟨v, hv, hb⟩ := viscosity_witness (fun i : {u // act u} => Vv i.1)
    (fun i => sig i.1) (fun i => frob a i.1) dt Imin hdt.le hI
    (fun i => hVv _) (fun i => (hsig _ i.2).le) (fun i => Real.sqrt_nonneg _) hfeas
  exact ⟨v.1, v.2, hv, by rw [mul_comm (sig v.1)]; exact hb⟩

theorem thm5_2_coaxial_proof [Fintype υ] (act : υ → Prop) [DecidablePred act] (Vv sig : υ → ℝ)
    (hVv : ∀ v, 0 < Vv v) (hsig : ∀ v, act v → 0 < sig v) (dt : ℝ) (hdt : 0 < dt)
    (a : υ → Fin 5 → ℝ) (hoff : ∀ v, ¬ act v → a v = 0) (Ipar : ℝ) (hI : 0 < Ipar)
    (hfeas : Ipar ≤ ∑ v ∈ univ.filter act, Vv v * a v 0) (mu : ℝ) (hmu : 0 < mu) :
    (∃ v, act v ∧ 0 < frob a v ∧
      sig v * dt / (2 * frob a v) ≤ dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * Ipar)) ∧
      mu * dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * mu * Ipar) =
        dt * (∑ v ∈ univ.filter act, Vv v * sig v) / (2 * Ipar) := by
  refine ⟨thm5_2_proof act Vv sig hVv hsig dt hdt a hoff Ipar hI (hfeas.trans ?_), ?_⟩
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hVv v).le
    apply le_trans (le_abs_self _)
    rw [frob, Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)
  · field_simp

theorem thm5_2_kappa_zero_proof [Fintype υ] (act : υ → Prop) (a : υ → Fin 5 → ℝ)
    (ha : InViscoCone act 0 a) : ∀ v, act v → frob a v = a v 0 := by
  intro v hv
  obtain ⟨hp, hz⟩ := (ha v).1 hv
  rw [zero_mul] at hz
  have he : (∑ k : Fin 5, if k = 0 then (0 : ℝ) else a v k ^ 2) = 0 := by
    have hn : 0 ≤ ∑ k : Fin 5, if k = 0 then (0 : ℝ) else a v k ^ 2 :=
      Finset.sum_nonneg fun k _ => by split <;> positivity
    have h := Real.sq_sqrt hn
    rw [le_antisymm hz (Real.sqrt_nonneg _), sq, zero_mul] at h
    exact h.symm
  have hs : (∑ k : Fin 5, a v k ^ 2) = a v 0 ^ 2 := by
    calc
      _ = ∑ k : Fin 5, ((if k = 0 then a v 0 ^ 2 else 0) +
          (if k = 0 then 0 else a v k ^ 2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = 0 <;> simp [hk]
      _ = _ := by rw [Finset.sum_add_distrib, he]; simp
  rw [frob, hs, Real.sqrt_sq hp]

end MegathrustSlipGauge
