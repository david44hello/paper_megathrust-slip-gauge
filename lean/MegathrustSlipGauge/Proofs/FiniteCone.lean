-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public noncomputable section
namespace MegathrustSlipGauge
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Pointwise RealInnerProductSpace
variable {ι κ ν α υ : Type*}

open Metric Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def face (s : Finset ι) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ ∀ i ∉ s, x i = 0}

private theorem closed_face (s : Finset ι) [Fintype ι] : IsClosed (face s) := by
  have he : face s = Set.Ici 0 ∩ ⋂ i, ⋂ (_ : i ∉ s), {x : ι → ℝ | x i = 0} := by
    ext x
    simp [face]
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) continuous_const)

/-- When a face has no nonzero null direction, compactness on its unit sphere gives
a uniform bound on preimages, so its image is closed. -/
private theorem image_face_closed [Fintype ι] (A : (ι → ℝ) →ₗ[ℝ] E)
    (s : Finset ι) (h : ∀ x ∈ face s, A x = 0 → x = 0) : IsClosed (A '' face s) := by
  let D := sphere (0 : ι → ℝ) 1 ∩ face s
  have ha := A.continuous_of_finiteDimensional
  have hD : IsCompact D := (isCompact_sphere _ _).inter_right (closed_face s)
  have he : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, δ ≤ ‖A x‖ := by
    by_cases hn : D.Nonempty
    · obtain ⟨z,hz,hm⟩ := hD.exists_isMinOn hn ha.norm.continuousOn
      refine ⟨‖A z‖, norm_pos_iff.mpr ?_, fun _ hx => hm hx⟩
      intro he
      have h1 := hz.1
      simp [h z hz.2 he] at h1
    · exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨δ,hδ,hmin⟩ := he
  have hb (x : ι → ℝ) (hx : x ∈ face s) : ‖x‖ * δ ≤ ‖A x‖ := by
    by_cases hz : x = 0
    · simp [hz]
    have hp := norm_pos_iff.mpr hz
    have hn : ‖x‖⁻¹ • x ∈ D := by
      refine ⟨?_,smul_nonneg (inv_nonneg.mpr hp.le) hx.1, fun i hi => ?_⟩
      · simp [norm_smul, hp.ne']
      · simp [hx.2 i hi]
    have ht := hmin _ hn
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le] at ht
    exact (le_inv_mul_iff₀ hp).mp ht
  apply closure_subset_iff_isClosed.mp
  intro y hy
  let B := closedBall (0 : ι → ℝ) ((‖y‖ + 1) / δ) ∩ face s
  have hc : IsCompact (A '' B) :=
    ((isCompact_closedBall _ _).inter_right (closed_face s)).image ha
  have hm : y ∈ closure (A '' B) := by
    rw [_root_.mem_closure_iff]
    intro U hU hyU
    have ho : IsOpen {z : E | ‖z‖ < ‖y‖ + 1} := isOpen_lt continuous_norm continuous_const
    obtain ⟨_, ⟨hu,ht⟩, x,hx,rfl⟩ :=
      _root_.mem_closure_iff.mp hy _ (hU.inter ho) ⟨hyU,lt_add_one ‖y‖⟩
    refine ⟨A x, hu, x, ⟨?_,hx⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ hδ]
    exact (hb x hx).trans (le_of_lt ht)
  rw [hc.isClosed.closure_eq] at hm
  exact Set.image_mono Set.inter_subset_right hm

/-- The image of a finite nonnegative orthant is closed. If a face has a nonzero
nonnegative null direction, subtract the largest possible multiple from each
representation, reducing the image to a finite union of smaller faces. -/
theorem orthant_image_closed [Fintype ι] (A : (ι → ℝ) →ₗ[ℝ] E) :
    IsClosed (A '' Set.Ici 0) := by
  classical
  suffices ∀ s : Finset ι, IsClosed (A '' face s) by
    simpa [face, Set.Ici] using this Finset.univ
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hk : ∀ x ∈ face s, A x = 0 → x = 0
    · exact image_face_closed A s hk
    push Not at hk
    obtain ⟨v,hv,hz,hne⟩ := hk
    let I := s.filter fun i => 0 < v i
    have hi : I.Nonempty := by
      obtain ⟨i,hvi⟩ := Function.ne_iff.mp hne
      have hp : 0 < v i := lt_of_le_of_ne (hv.1 i) (Ne.symm hvi)
      exact ⟨i,mem_filter.mpr ⟨by by_contra hn; exact hvi (hv.2 i hn),hp⟩⟩
    have hsame : A '' face s = ⋃ i ∈ (s : Set ι), A '' face (s.erase i) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨k,hk,hm⟩ := Finset.exists_min_image I (fun i => x i / v i) hi
        obtain ⟨hks,hkp⟩ := mem_filter.mp hk
        let r := x k / v k
        have hle (i : ι) : r * v i ≤ x i := by
          by_cases hp : 0 < v i
          · have his : i ∈ s := by by_contra hn; exact hp.ne' (hv.2 i hn)
            exact (le_div_iff₀ hp).mp (hm i (mem_filter.mpr ⟨his,hp⟩))
          · rw [le_antisymm (le_of_not_gt hp) (hv.1 i), mul_zero]
            exact hx.1 i
        refine Set.mem_iUnion₂.mpr ⟨k,hks,x - r • v, ⟨sub_nonneg.mpr hle, ?_⟩, ?_⟩
        · intro i hi'
          by_cases he : i = k
          · subst i
            simp [r, div_mul_cancel₀ _ hkp.ne']
          · have hn : i ∉ s := fun h => hi' (mem_erase.mpr ⟨he,h⟩)
            simp [hx.2 i hn, hv.2 i hn]
        · simp [hz]
      · intro z hz'
        obtain ⟨i,hi',x,hx,rfl⟩ := Set.mem_iUnion₂.mp hz'
        exact ⟨x,⟨hx.1,fun j hj => hx.2 j (fun h => hj (mem_erase.mp h).2)⟩,rfl⟩
    rw [hsame]
    exact s.finite_toSet.isClosed_biUnion fun i hi' => ih _ (erase_ssubset hi')

end MegathrustSlipGauge
