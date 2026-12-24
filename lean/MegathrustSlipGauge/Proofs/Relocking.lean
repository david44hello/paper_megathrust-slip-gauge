-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

public import MegathrustSlipGauge.Proofs.Witness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

theorem anull_convex [Fintype ι] [Fintype ν] [Fintype α] {μ : Type*} [Fintype μ]
    (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ) (cap : ℝ) :
    Convex ℝ (anull Gaft Gdip R cap) := by
  rintro _ ⟨x,r,θ,hx,hr,hc,rfl⟩ _ ⟨y,s,φ,hy,hs,hd,rfl⟩ a b ha hb hab
  refine ⟨fun m => a • x m + b • y m, fun m => a • r m + b • s m, a • θ + b • φ,
    fun m => add_nonneg (smul_nonneg ha (hx m)) (smul_nonneg hb (hy m)),
    fun m => add_nonneg (smul_nonneg ha (hr m)) (smul_nonneg hb (hs m)), ?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hc i) ha, mul_le_mul_of_nonneg_left (hd i) hb,
      congrArg (fun x => x * cap) hab]
  · simp only [mulVec_add, mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_sub]
    abel

private theorem visco_convex [Fintype κ] (Gvol : (υ → Fin 5 → ℝ) →ₗ[ℝ] (κ → ℝ))
    (act : υ → Prop) (kap : ℝ) : Convex ℝ (viscoCone Gvol act kap) := by
  apply Convex.closure
  apply Convex.linear_image
  intro x hx y hy a b ha hb hab v
  constructor
  · intro hv
    obtain ⟨hxp,hxk⟩ := (hx v).1 hv
    obtain ⟨hyp,hyk⟩ := (hy v).1 hv
    refine ⟨add_nonneg (mul_nonneg ha hxp) (mul_nonneg hb hyp), ?_⟩
    let F := fun z : υ → Fin 5 → ℝ => WithLp.toLp 2
      (fun i : Fin 5 => if i = 0 then (0 : ℝ) else z v i)
    have hnorm (z : υ → Fin 5 → ℝ) :
        Real.sqrt (∑ i : Fin 5, if i = 0 then 0 else z v i ^ 2) = ‖F z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (F z)), EuclideanSpace.real_norm_sq_eq]
      simp [F, ite_pow]
    have hadd : F (a • x + b • y) = a • F x + b • F y := by
      ext i
      by_cases hi : i = 0 <;> simp [F,hi]
    rw [hnorm] at hxk hyk ⊢
    rw [hadd]
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hxk ha, mul_le_mul_of_nonneg_left hyk hb]
  · intro hv
    simp [(hx v).2 hv, (hy v).2 hv]

theorem thm5_1_proof [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype α] {μ : Type*}
    [Fintype μ] (Gaft : μ → Matrix κ α ℝ) (Gdip : μ → Matrix κ ι ℝ) (R : Matrix κ ν ℝ)
    (L : Matrix κ κ ℝ) (hL : IsUnit L.det) (cap : ℝ) (Gvol : (υ → Fin 5 → ℝ) →ₗ[ℝ] (κ → ℝ))
    (act : υ → Prop) (kap : ℝ) (hkap : 0 ≤ kap) (u0 : κ → ℝ)
    (hu0 : u0 ∈ anull Gaft Gdip R cap + viscoCone Gvol act kap) (t : ℝ) (ht : 0 < t) :
    Convex ℝ (anull Gaft Gdip R cap + viscoCone Gvol act kap) ∧
      stdGauss κ {η | Real.sqrt (dEff R) + t ≤
          farkasDist L (anull Gaft Gdip R cap + viscoCone Gvol act kap) (u0 + L *ᵥ η)} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  have _hk := hkap
  refine ⟨(anull_convex Gaft Gdip R cap).add (visco_convex Gvol act kap), ?_⟩
  apply thm3_3_general_proof L hL R _ _ u0 hu0 t ht
  rintro _ ⟨u,hu,v,hv,rfl⟩ θ
  exact ⟨_,frame_translate Gaft Gdip R cap u hu θ,v,hv,add_right_comm _ _ _⟩

end MegathrustSlipGauge
