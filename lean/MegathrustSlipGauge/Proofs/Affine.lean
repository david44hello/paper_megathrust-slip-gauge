-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.WeakTools

/-!
# Functions whose weak second derivatives vanish
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set
open scoped ContDiff

namespace Affine

open Filter Topology ContinuousLinearMap
open scoped Convolution

/-- A linear functional on the space is determined by its values on the three unit vectors. -/
theorem clm_ext {S T : Space →L[ℝ] ℝ}
    (h : ∀ j : Fin 3, S (EuclideanSpace.single j 1) = T (EuclideanSpace.single j 1)) : S = T :=
  ContinuousLinearMap.coe_injective <|
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => by simpa using h j

/-- A partial derivative of a convolution falls on the smooth factor. -/
theorem pd_convolution {ρ g : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hg : LocallyIntegrable g volume) (j : Fin 3) :
    pd j (ρ ⋆[lsmul ℝ ℝ, volume] g) = pd j ρ ⋆[lsmul ℝ ℝ, volume] g := by
  funext x
  have h1 := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hρ.of_le (by simp)) hg x
  have h2 := (hc.fderiv ℝ).convolutionExists_left
    ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL Space) (hρ.continuous_fderiv (by simp)) hg x
  unfold pd
  rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply h2]
  rfl

/-- The second partial derivatives of `y ↦ ρ (x - y)`: the sign of the inner derivative appears
twice and drops out. -/
theorem pd_pd_reflect {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Space) (k l : Fin 3)
    (y : Space) : pd k (pd l fun z => ρ (x - z)) y = pd k (pd l ρ) (x - y) := by
  have key : ∀ {σ : Space → ℝ}, ContDiff ℝ ∞ σ → ∀ (j : Fin 3) (z : Space),
      pd j (fun z => σ (x - z)) z = -pd j σ (x - z) := by
    intro σ hσ j z
    have h1 : HasFDerivAt σ (fderiv ℝ σ (x - z)) (x - z) :=
      ((hσ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h2 := h1.comp z ((hasFDerivAt_id z).const_sub x)
    have h3 : fderiv ℝ (fun z => σ (x - z)) z = _ := h2.fderiv
    unfold pd
    rw [h3]
    simp
  have h1 : pd l (fun z => ρ (x - z)) = fun z => -pd l ρ (x - z) := funext (key hρ l)
  have h2 : pd k (fun z => -pd l ρ (x - z)) y = -pd k (fun z => pd l ρ (x - z)) y := by
    unfold pd
    rw [fderiv_fun_neg]
    rfl
  rw [h1, h2, key (contDiff_pd hρ l), neg_neg]

/-- A smooth function whose second partial derivatives vanish on a connected open set is affine
there. -/
theorem affine_of_pd_pd {U : Set Space} (hU : IsOpen U) (hc : IsPreconnected U) {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : ∀ k l, ∀ x ∈ U, pd k (pd l F) x = 0) :
    ∃ A : ℝ × (Fin 3 → ℝ), ∀ x ∈ U, F x = A.1 + ∑ j, A.2 j * x j := by
  have h1 : ∀ l, ∃ w : ℝ, ∀ x ∈ U, pd l F x = w := fun l =>
    hU.exists_is_const_of_fderiv_eq_zero hc
      ((contDiff_pd hF l).differentiable (by simp)).differentiableOn
      fun x hx => clm_ext fun k => h k l x hx
  choose w hw using h1
  let L : Space →L[ℝ] ℝ := ∑ j, w j • EuclideanSpace.proj j
  have hL : ∀ x, L x = ∑ j, w j * x j := fun x => by simp [L]
  obtain ⟨a, ha⟩ := hU.exists_eq_add_of_fderiv_eq hc
    (hF.differentiable (by simp)).differentiableOn L.differentiable.differentiableOn
    fun x hx => by
      rw [ContinuousLinearMap.fderiv]
      refine clm_ext fun k => (hw k x hx).trans ?_
      rw [hL]
      simp [PiLp.single_apply]
  refine ⟨(a, w), fun x hx => ?_⟩
  rw [ha hx, add_comm, ← hL]

/-- A pointwise limit of affine functions on an arbitrary set is affine: the restrictions of the
affine functions to the set form a space of finite dimension, which is closed. -/
theorem affine_of_tendsto {G : Set Space} {A : ℕ → ℝ × (Fin 3 → ℝ)} {f : Space → ℝ}
    (h : ∀ x ∈ G, Tendsto (fun n => (A n).1 + ∑ j, (A n).2 j * x j) atTop (𝓝 (f x))) :
    ∃ (a : ℝ) (w : Fin 3 → ℝ), ∀ x ∈ G, f x = a + ∑ j, w j * x j := by
  let ev : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun B x => B.1 + ∑ j, B.2 j * (x : Space) j
      map_add' := fun B C => by
        funext x
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c B => by
        funext x
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum, mul_assoc] }
  have h1 : (fun x : G => f x) ∈ LinearMap.range ev :=
    (Submodule.closed_of_finiteDimensional (LinearMap.range ev)).mem_of_tendsto
      (f := fun n => ev (A n)) (b := atTop) (tendsto_pi_nhds.2 fun x => h x x.2)
      (Eventually.of_forall fun n => ⟨A n, rfl⟩)
  obtain ⟨B, hB⟩ := h1
  exact ⟨B.1, B.2, fun x hx => (congrFun hB ⟨x, hx⟩).symm⟩

/-- The function `f` cut off outside the closed ball of radius `r - δ` is integrable. -/
theorem integrable_cutoff {p : Space} {r δ : ℝ} (hδ : 0 < δ) {f : Space → ℝ}
    (hf : LocallyIntegrableOn f (Metric.ball p r)) :
    Integrable ((Metric.closedBall p (r - δ)).indicator f) volume :=
  (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 <|
    hf.integrableOn_compact_subset (Metric.closedBall_subset_ball (by linarith))
      (isCompact_closedBall p _)

/-- If the weak second derivatives of `f` vanish on the ball of radius `r`, then the mollification
of `f` with a bump function of radius `δ` is affine on the ball of radius `r - 2 δ`. -/
theorem affine_mollification {p : Space} {r : ℝ} {f : Space → ℝ}
    (hf : LocallyIntegrableOn f (Metric.ball p r))
    (h : ∀ (k l : Fin 3) (χ : Space → ℝ), IsTestFunction (Metric.ball p r) χ →
      ∫ x in Metric.ball p r, f x * pd k (pd l χ) x = 0) (φ : ContDiffBump (0 : Space)) :
    ∃ A : ℝ × (Fin 3 → ℝ), ∀ x ∈ Metric.ball p (r - 2 * φ.rOut),
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (Metric.closedBall p (r - φ.rOut)).indicator f) x =
        A.1 + ∑ j, A.2 j * x j := by
  have hg := (integrable_cutoff φ.rOut_pos hf).locallyIntegrable
  have hs : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hc : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  refine affine_of_pd_pd Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (hc.contDiff_convolution_left _ hs hg) fun k l x hx => ?_
  rw [pd_convolution hs hc hg, pd_convolution (contDiff_pd hs l) (hc.fderiv_apply (𝕜 := ℝ) _) hg,
    convolution_lsmul_swap]
  have hx' : dist x p < r - 2 * φ.rOut := hx
  have hball : ∀ y, x - y ∈ Metric.closedBall (0 : Space) φ.rOut →
      y ∈ Metric.closedBall p (r - φ.rOut) := by
    intro y hy
    rw [mem_closedBall_zero_iff, ← dist_eq_norm] at hy
    have := dist_triangle y x p
    rw [dist_comm y x] at this
    exact Metric.mem_closedBall.2 (by linarith)
  have hχ : IsTestFunction (Metric.ball p r) fun y => φ.normed volume (x - y) := by
    have hsub : tsupport (fun y => φ.normed volume (x - y)) ⊆
        Metric.closedBall p (r - φ.rOut) := by
      refine closure_minimal (fun y hy => hball y ?_) Metric.isClosed_closedBall
      rw [← φ.tsupport_normed_eq (μ := volume)]
      exact subset_tsupport _ hy
    exact ⟨hs.comp (contDiff_const.sub contDiff_id),
      (isCompact_closedBall p _).of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (Metric.closedBall_subset_ball (by linarith [φ.rOut_pos]))⟩
  rw [← h k l _ hχ, setIntegral_mul_test ((hχ.pd l).pd k)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change pd k (pd l (φ.normed volume)) (x - y) • _ =
    f y * pd k (pd l fun z => φ.normed volume (x - z)) y
  rw [pd_pd_reflect hs, smul_eq_mul, mul_comm]
  by_cases hy : y ∈ Metric.closedBall p (r - φ.rOut)
  · rw [indicator_of_mem hy]
  · have h0 : pd k (pd l (φ.normed volume)) (x - y) = 0 := by
      have ht : IsTestFunction (Metric.closedBall 0 φ.rOut) (φ.normed volume) :=
        ⟨hs, hc, (φ.tsupport_normed_eq (μ := volume)).subset⟩
      exact image_eq_zero_of_notMem_tsupport fun hn => hy (hball y (((ht.pd l).pd k).support hn))
    rw [h0, mul_zero, mul_zero]

/-- Near a point the mollification does not see where the function is cut off. -/
theorem mollification_congr {p x : Space} {r δ : ℝ} {f : Space → ℝ} (φ : ContDiffBump (0 : Space))
    (hx : x ∈ Metric.ball p (r - 2 * δ)) (hφ : φ.rOut ≤ δ) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (Metric.closedBall p (r - φ.rOut)).indicator f) x =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (Metric.closedBall p (r - δ)).indicator f) x := by
  rw [convolution_lsmul_swap, convolution_lsmul_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change φ.normed volume (x - y) • _ = φ.normed volume (x - y) • _
  by_cases hy : x - y ∈ Function.support (φ.normed volume)
  · rw [φ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hy
    have h1 : dist x p < r - 2 * δ := hx
    have h2 := dist_triangle y x p
    rw [dist_comm y x] at h2
    rw [indicator_of_mem (Metric.mem_closedBall.2 (by linarith)),
      indicator_of_mem (Metric.mem_closedBall.2 (by linarith))]
  · rw [Function.notMem_support.1 hy, zero_smul, zero_smul]

/-- The bump function with the radius `r / (n + 1)`. -/
noncomputable def bump {r : ℝ} (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := r / (n + 1) / 2
  rOut := r / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The radii of these bump functions tend to zero. -/
theorem tendsto_bump {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (bump hr n).rOut) atTop (𝓝 0) := by
  simpa [bump, div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

end Affine

/-- A locally integrable function on a ball whose weak second derivatives vanish is an affine
function almost everywhere. -/
theorem exists_affine_of_weak_second_derivatives {p : Space} {r : ℝ} (hr : 0 < r) {f : Space → ℝ}
    (hf : LocallyIntegrableOn f (Metric.ball p r))
    (h : ∀ (k l : Fin 3) (χ : Space → ℝ), IsTestFunction (Metric.ball p r) χ →
      ∫ x in Metric.ball p r, f x * pd k (pd l χ) x = 0) :
    ∃ (a : ℝ) (w : Fin 3 → ℝ), ∀ᵐ x ∂volume.restrict (Metric.ball p r), f x = a + ∑ j, w j * x j := by
  choose A hA using fun n => Affine.affine_mollification hf h (Affine.bump hr n)
  have hconv : ∀ᵐ x ∂(volume : Measure Space), ∀ m : ℕ, Filter.Tendsto (fun n =>
      convolution ((Affine.bump hr n).normed volume)
        ((Metric.closedBall p (r - (Affine.bump hr m).rOut)).indicator f)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x) Filter.atTop
      (nhds ((Metric.closedBall p (r - (Affine.bump hr m).rOut)).indicator f x)) :=
    ae_all_iff.2 fun m => ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (K := 2) (Affine.tendsto_bump hr)
      (Filter.Eventually.of_forall fun n => by simp only [Affine.bump]; linarith)
      (Affine.integrable_cutoff (Affine.bump hr m).rOut_pos hf).locallyIntegrable
  obtain ⟨a, w, haw⟩ := Affine.affine_of_tendsto (A := A) (f := f)
    (G := {x | x ∈ Metric.ball p r ∧ ∀ m : ℕ, Filter.Tendsto (fun n =>
      convolution ((Affine.bump hr n).normed volume)
        ((Metric.closedBall p (r - (Affine.bump hr m).rOut)).indicator f)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x) Filter.atTop
      (nhds ((Metric.closedBall p (r - (Affine.bump hr m).rOut)).indicator f x))}) (by
    rintro x ⟨hx, hlim⟩
    have hx' : 0 < (r - dist x p) / 2 := by
      have : dist x p < r := hx
      linarith
    obtain ⟨m, hm⟩ := ((Affine.tendsto_bump hr).eventually_lt_const hx').exists
    have hxm : x ∈ Metric.ball p (r - 2 * (Affine.bump hr m).rOut) :=
      Metric.mem_ball.2 (by linarith)
    have hxc : x ∈ Metric.closedBall p (r - (Affine.bump hr m).rOut) :=
      Metric.mem_closedBall.2 (by linarith [(Affine.bump hr m).rOut_pos])
    have h1 := hlim m
    rw [indicator_of_mem hxc] at h1
    refine h1.congr' ?_
    filter_upwards [(Affine.tendsto_bump hr).eventually_lt_const (Affine.bump hr m).rOut_pos]
      with n hn
    rw [← Affine.mollification_congr (Affine.bump hr n) hxm hn.le]
    exact hA n x (Metric.ball_subset_ball (by linarith) hxm))
  refine ⟨a, w, ?_⟩
  filter_upwards [ae_restrict_of_ae hconv, ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with x hx hxB
  exact haw x ⟨hxB, hx⟩

end MegathrustSlipGauge
