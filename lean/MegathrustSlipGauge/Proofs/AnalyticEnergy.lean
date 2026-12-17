-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

public import MegathrustSlipGauge.Proofs.Elastic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

/-- Positive total energy for an analytic nonnegative density on a connected domain
forces strictly positive energy on every nonempty open subregion. -/
theorem thm1_2_unique_continuation_proof {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (Ω D : Set X) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hD : IsOpen D) (hn : D.Nonempty) (hs : D ⊆ Ω)
    (f : X → ℝ) (ha : AnalyticOnNhd ℝ f Ω) (hi : IntegrableOn f Ω μ)
    (hp : ∀ x ∈ Ω, 0 ≤ f x) (ht : 0 < ∫ x in Ω, f x ∂μ) :
    0 < ∫ x in D, f x ∂μ := by
  have hf : 0 ≤ᵐ[μ.restrict D] f := (ae_restrict_iff' hD.measurableSet).mpr
    (ae_of_all _ (fun x hx => hp x (hs hx)))
  refine lt_of_le_of_ne (setIntegral_nonneg_of_ae_restrict hf) fun he => ?_
  have heq := (setIntegral_eq_zero_iff_of_nonneg_ae hf (hi.mono_set hs)).mp he.symm
  have hd := Measure.eqOn_open_of_ae_eq heq hD (ha.continuousOn.mono hs) continuousOn_const
  obtain ⟨z,hz⟩ := hn
  have hz' := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hs hz)
    (Filter.eventually_of_mem (hD.mem_nhds hz) fun _ hx => hd hx)
  rw [setIntegral_congr_fun hΩ.measurableSet hz'] at ht
  simp at ht

/-- Discarding an open part of a connected domain strictly softens each nonzero
Galerkin mode. The whole-space strain is represented by an analytic energy density.
A zero whole-space strain has zero jump, and independent jumps eliminate that kernel.
The restricted field and the half-space equilibrium differ by a zero-jump variation,
against which the equilibrium has zero virtual work. -/
theorem thm1_2_from_continuum_proof [Fintype ι] [DecidableEq ι]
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
      ∀ i, basisAvg A (gram half) i i < basisAvg A (gram whole) i i := by
  obtain ⟨hw,hwq,hwk⟩ := thm1_1_proof whole
  obtain ⟨hh,hhq,_⟩ := thm1_1_proof half
  have hinj (s) (hz : whole s = 0) : s = 0 :=
    funext (Fintype.linearIndependent_iff.mp hind s (hker s hz))
  refine ⟨hwk hinj, thm1_2_proof _ _ hh hw (fun s => ‖trial s‖ ^ 2)
    (fun s => ∫ x in D, f s x ∂μ) ?_ ?_ ?_ A hA⟩
  · intro s
    have he := norm_add_sq_real (half s) (trial s - half s)
    rw [heq _ _ (hadm s), add_sub_cancel] at he
    linarith only [hhq s, he, sq_nonneg ‖trial s - half s‖]
  · intro s
    have hd := setIntegral_sdiff hD.measurableSet (hi s) hs
    rw [hu, ht] at hd
    linarith only [hwq s,hd]
  · intro s hne
    apply thm1_2_unique_continuation_proof μ Ω D hΩ hc hD hn hs _ (ha s) (hi s) (hp s)
    rw [ht]
    exact pow_pos (norm_pos_iff.mpr (fun h => hne (hinj s h))) 2

end MegathrustSlipGauge
