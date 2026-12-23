-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Defs.Model

/-!
# Tools for weak derivatives: partial derivatives, the Laplace operator, the symmetric gradient
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set
open scoped ContDiff

/-- The partial derivative `∂_j χ`. -/
noncomputable def pd (j : Fin 3) (χ : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ χ x (EuclideanSpace.single j 1)

/-- The Laplace operator `∑ ∂_j ∂_j χ`. -/
noncomputable def lap (χ : Space → ℝ) (x : Space) : ℝ := ∑ j, pd j (pd j χ) x

/-- A smooth function with compact support in `U`. -/
structure IsTestFunction (U : Set Space) (χ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ U

/-- The symmetric gradient `(∂_j φ_i + ∂_i φ_j) / 2` of a smooth vector field. -/
noncomputable def symGrad (φ : Space → Space) (x : Space) : Tensor :=
  fun i j => (pd j (fun y => φ y i) x + pd i (fun y => φ y j) x) / 2

/-- `f` is **weakly harmonic** on `U`: locally integrable with `∫ f Δχ = 0` for all test functions. -/
structure IsWeaklyHarmonic (U : Set Space) (f : Space → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrableOn f U
  harmonic : ∀ χ : Space → ℝ, IsTestFunction U χ → ∫ x in U, f x * lap χ x = 0

theorem contDiff_pd {χ : Space → ℝ} (h : ContDiff ℝ ∞ χ) (j : Fin 3) : ContDiff ℝ ∞ (pd j χ) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Partial derivatives commute. -/
theorem pd_comm {χ : Space → ℝ} (h : ContDiff ℝ ∞ χ) (i j : Fin 3) : pd i (pd j χ) = pd j (pd i χ) := by
  have key : ∀ (k l : Fin 3) (x : Space), pd k (pd l χ) x =
      fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    intro k l x
    have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
      ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  funext x
  rw [key, key]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem IsTestFunction.pd {U : Set Space} {χ : Space → ℝ} (h : IsTestFunction U χ) (j : Fin 3) :
    IsTestFunction U (pd j χ) where
  smooth := contDiff_pd h.smooth j
  compact := h.compact.fderiv_apply (𝕜 := ℝ) _
  support := (tsupport_fderiv_apply_subset ℝ _).trans h.support

theorem IsTestFunction.mono {U V : Set Space} {χ : Space → ℝ} (h : IsTestFunction U χ) (hUV : U ⊆ V) :
    IsTestFunction V χ := ⟨h.smooth, h.compact, h.support.trans hUV⟩

/-- The components of a test tensor field are test functions. -/
theorem IsTestTensor.component {U : Set Space} {Φ : Space → Tensor} (h : IsTestTensor U Φ)
    (i j : Fin 3) : IsTestFunction U fun x => Φ x i j where
  smooth := contDiff_pi.1 (contDiff_pi.1 h.smooth i) j
  compact := h.compact.comp_left (g := fun e : Tensor => e i j) rfl
  support := (tsupport_comp_subset (g := fun e : Tensor => e i j) rfl Φ).trans h.support

/-- A symmetric tensor field whose components are test functions is a test tensor field. -/
theorem isTestTensor_of_components {U : Set Space} {Φ : Space → Tensor}
    (h : ∀ i j, IsTestFunction U fun x => Φ x i j) (hsymm : ∀ x i j, Φ x i j = Φ x j i) :
    IsTestTensor U Φ := by
  have hzero : ∀ x, x ∉ ⋃ i, ⋃ j, tsupport (fun x => Φ x i j) → Φ x = 0 := by
    intro x hx
    simp only [mem_iUnion, not_exists] at hx
    funext i j
    exact image_eq_zero_of_notMem_tsupport (f := fun x => Φ x i j) (hx i j)
  have hclosed : IsClosed (⋃ i, ⋃ j, tsupport fun x => Φ x i j) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have hsub : tsupport Φ ⊆ ⋃ i, ⋃ j, tsupport fun x => Φ x i j :=
    closure_minimal (fun x hx => by_contra fun hn => hx (hzero x hn)) hclosed
  refine ⟨contDiff_pi.2 fun i => contDiff_pi.2 fun j => (h i j).smooth, ?_, ?_, hsymm⟩
  · exact (isCompact_iUnion fun i => isCompact_iUnion fun j => (h i j).compact).of_isClosed_subset
      (isClosed_tsupport _) hsub
  · exact hsub.trans (iUnion_subset fun i => iUnion_subset fun j => (h i j).support)

/-- `u · div Φ` by partial derivatives of the components. -/
theorem dotDiv_eq {Φ : Space → Tensor} (h : ContDiff ℝ ∞ Φ) (u x : Space) :
    dotDiv u Φ x = ∑ i, ∑ j, u i * pd j (fun y => Φ y i j) x := by
  have hd : DifferentiableAt ℝ Φ x := (h.differentiable (by simp)).differentiableAt
  unfold dotDiv pd
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)).hasFDerivAt.comp x
      hd.hasFDerivAt
  have h3 : fderiv ℝ (fun y => Φ y i j) x = _ := h2.fderiv
  rw [h3]
  rfl

/-- Integration by parts for a smooth function and a test function. -/
theorem integral_mul_pd {φ χ : Space → ℝ} {U : Set Space} (hφ : ContDiff ℝ ∞ φ)
    (hχ : IsTestFunction U χ) (j : Fin 3) : ∫ x, φ x * pd j χ x = -∫ x, pd j φ x * χ x := by
  have h1 := hχ.pd j
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
    (fun x _ => (hχ.smooth.differentiable (by simp)).differentiableAt)
  · exact ((contDiff_pd hφ j).continuous.mul hχ.smooth.continuous).integrable_of_hasCompactSupport
      hχ.compact.mul_left
  · exact (hφ.continuous.mul h1.smooth.continuous).integrable_of_hasCompactSupport h1.compact.mul_left
  · exact (hφ.continuous.mul hχ.smooth.continuous).integrable_of_hasCompactSupport hχ.compact.mul_left

/-- The integral over a set that contains the support of a test function is the integral over the
space. -/
theorem setIntegral_mul_test {U : Set Space} {χ : Space → ℝ} (hχ : IsTestFunction U χ)
    (f : Space → ℝ) : ∫ x in U, f x * χ x = ∫ x, f x * χ x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχ.support h), mul_zero]

end MegathrustSlipGauge
