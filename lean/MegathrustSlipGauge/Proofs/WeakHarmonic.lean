-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.WeakTools
public import MegathrustSlipGauge.Analysis.UniqueContinuation

/-!
# Unique continuation for weakly harmonic functions
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory Set
open scoped ContDiff

namespace WeakHarmonic

open scoped Convolution
open Metric

/-- The convolution `κ ⋆ g` of two real functions on the space. -/
noncomputable def conv (κ g : Space → ℝ) : Space → ℝ :=
  κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

theorem conv_apply (κ g : Space → ℝ) (x : Space) : conv κ g x = ∫ y, g y * κ (x - y) := by
  unfold conv
  rw [convolution_lsmul_swap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [mul_comm])

/-- The convolution with a smooth function of compact support is smooth. -/
theorem contDiff_conv {κ g : Space → ℝ} (hκ : IsTestFunction univ κ) (hg : LocallyIntegrable g) :
    ContDiff ℝ ∞ (conv κ g) :=
  hκ.compact.contDiff_convolution_left _ hκ.smooth hg

/-- The partial derivatives of a convolution fall on the smooth factor. -/
theorem pd_conv {κ g : Space → ℝ} (hκ : IsTestFunction univ κ) (hg : LocallyIntegrable g)
    (j : Fin 3) : pd j (conv κ g) = conv (pd j κ) g := by
  funext x
  have h1 : ContDiff ℝ 1 κ := hκ.smooth.of_le (by simp)
  have h2 := (hκ.compact.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    h1 hg x).fderiv
  have h3 : ConvolutionExistsAt (fderiv ℝ κ) g x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space) volume :=
    (hκ.compact.fderiv (𝕜 := ℝ)).convolutionExists_left _ (h1.continuous_fderiv one_ne_zero) hg x
  unfold pd conv
  rw [h2, convolution_def, ContinuousLinearMap.integral_apply h3, convolution_def]
  rfl

/-- The chain rule for the reflected and translated function `y ↦ κ (x - y)`. -/
theorem pd_reflect {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ) (x : Space) (j : Fin 3) :
    pd j (fun y => κ (x - y)) = fun y => -pd j κ (x - y) := by
  funext y
  have h1 : HasFDerivAt κ (fderiv ℝ κ (x - y)) (x - y) :=
    (hκ.differentiable (by simp) (x - y)).hasFDerivAt
  have h2 := (h1.comp y ((hasFDerivAt_id y).const_sub x)).fderiv
  unfold pd
  refine (congrArg (fun L => L (EuclideanSpace.single j 1)) h2).trans ?_
  simp

/-- In second derivatives the sign of the reflection drops out. -/
theorem pd_pd_reflect {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ) (x : Space) (k l : Fin 3) :
    pd k (pd l fun y => κ (x - y)) = fun y => pd k (pd l κ) (x - y) := by
  have h1 : ∀ χ : Space → ℝ, pd k (fun y => -χ y) = fun y => -pd k χ y := by
    intro χ
    funext y
    unfold pd
    rw [fderiv_fun_neg]
    simp
  rw [pd_reflect hκ, h1, pd_reflect (contDiff_pd hκ l)]
  simp

/-- The reflected and translated function is a test function near `x`. -/
theorem isTestFunction_reflect {κ : Space → ℝ} (hκ : IsTestFunction univ κ) {δ : ℝ}
    (hδ : tsupport κ ⊆ closedBall 0 δ) (x : Space) :
    IsTestFunction (closedBall x δ) fun y => κ (x - y) := by
  have h1 : tsupport (fun y => κ (x - y)) ⊆ closedBall x δ := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have h2 := hδ (subset_tsupport κ hy)
    rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at h2
  exact ⟨hκ.smooth.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) h1, h1⟩

/-- For a test function with support in `K ⊆ U` the function `f` may be cut off outside `K`. -/
theorem setIntegral_eq_indicator {U K : Set Space} (hKU : K ⊆ U) {χ : Space → ℝ}
    (hχ : IsTestFunction K χ) (f : Space → ℝ) :
    ∫ y in U, f y * χ y = ∫ y, K.indicator f y * χ y := by
  rw [setIntegral_mul_test (hχ.mono hKU)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ K
  · simp [hy]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hχ.support h)]

/-- **Second derivatives of a mollified function.** Let `f` be integrable on the compact set
`K ⊆ U`, and let the closed ball of radius `δ` about `x` lie in `K`. For a smooth `κ` with support
in the ball of radius `δ` about zero, `∂_k ∂_l (κ ⋆ 1_K f) (x) = ∫_U f ∂_k ∂_l χ` with the test
function `χ y = κ (x - y)`. So each linear equation of second order with constant coefficients that
holds weakly for `f` holds for the mollified function. -/
theorem pd_pd_conv {U K : Set Space} (hKU : K ⊆ U) (hK : MeasurableSet K) {f : Space → ℝ}
    (hf : IntegrableOn f K) {κ : Space → ℝ} (hκ : IsTestFunction univ κ) {δ : ℝ}
    (hδ : tsupport κ ⊆ closedBall 0 δ) {x : Space} (hx : closedBall x δ ⊆ K) (k l : Fin 3) :
    pd k (pd l (conv κ (K.indicator f))) x =
      ∫ y in U, f y * pd k (pd l fun z => κ (x - z)) y := by
  have hg : LocallyIntegrable (K.indicator f) := (hf.integrable_indicator hK).locallyIntegrable
  have h1 := (((isTestFunction_reflect hκ hδ x).mono hx).pd l).pd k
  rw [pd_conv hκ hg, pd_conv (hκ.pd l) hg, conv_apply, setIntegral_eq_indicator hKU h1,
    pd_pd_reflect hκ.smooth]

/-- A function that is integrable on `K ⊆ U` times a test function in `K` is integrable on `U`. -/
theorem integrableOn_mul_test {U K : Set Space} (hU : MeasurableSet U) (hK : MeasurableSet K)
    {f : Space → ℝ} (hf : IntegrableOn f K) {χ : Space → ℝ} (hχ : IsTestFunction K χ) :
    IntegrableOn (fun y => f y * χ y) U := by
  have h1 : Integrable fun y => K.indicator f y * χ y :=
    (hf.integrable_indicator hK).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hχ.smooth.continuous hχ.compact
  refine h1.integrableOn.congr_fun (fun y _ => ?_) hU
  by_cases hy : y ∈ K
  · simp [hy]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hχ.support h)]

/-- The mollified weakly harmonic function is harmonic. -/
theorem lap_conv {U K : Set Space} (hU : MeasurableSet U) (hKU : K ⊆ U) (hK : MeasurableSet K)
    {f : Space → ℝ} (hf : IsWeaklyHarmonic U f) (hfK : IntegrableOn f K) {κ : Space → ℝ}
    (hκ : IsTestFunction univ κ) {δ : ℝ} (hδ : tsupport κ ⊆ closedBall 0 δ) {x : Space}
    (hx : closedBall x δ ⊆ K) : lap (conv κ (K.indicator f)) x = 0 := by
  have h1 := (isTestFunction_reflect hκ hδ x).mono hx
  rw [← hf.harmonic _ (h1.mono hKU)]
  unfold lap
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrableOn_mul_test hU hK hfK ((h1.pd j).pd j)]
  exact Finset.sum_congr rfl fun j _ => pd_pd_conv hKU hK hfK hκ hδ hx j j

/-- The convolution vanishes on the ball of radius `ρ` if `g` vanishes almost everywhere on the ball
of radius `2 ρ` and the support of `κ` lies in the ball of radius `ρ`. -/
theorem conv_eq_zero {κ g : Space → ℝ} {ρ : ℝ} (hκ : ∀ y, ρ ≤ ‖y‖ → κ y = 0) {p : Space}
    (hg : ∀ᵐ y, y ∈ ball p (2 * ρ) → g y = 0) {x : Space} (hx : x ∈ ball p ρ) :
    conv κ g x = 0 := by
  rw [conv_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg] with y hy
  by_cases h1 : y ∈ ball p (2 * ρ)
  · simp [hy h1]
  · have h2 : ρ ≤ ‖x - y‖ := by
      rw [mem_ball] at h1 hx
      have h3 := dist_triangle y x p
      rw [← dist_eq_norm, dist_comm]
      linarith
    simp [hκ _ h2]

/-- Unique continuation for smooth harmonic functions. -/
theorem harmonic_eq_zero {V O : Set Space} (hV : IsOpen V) (hc : IsPreconnected V)
    {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (hlap : ∀ x ∈ V, lap h x = 0) (hO : IsOpen O)
    (hne : O.Nonempty) (hOV : O ⊆ V) (h0 : ∀ x ∈ O, h x = 0) : ∀ x ∈ V, h x = 0 := by
  set e : Eu 1 := EuclideanSpace.single 0 1 with he
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hw : ContDiff ℝ ∞ fun x => h x • e := hh.smul contDiff_const
  have h1 : ∀ (l : Fin 3) (y : Space), fderiv ℝ (fun x => h x • e) y (EuclideanSpace.single l 1) =
      pd l h y • e := by
    intro l y
    rw [fderiv_smul_const (hd y)]
    rfl
  have h2 : ∀ (k l : Fin 3) (y : Space), fderiv ℝ (fderiv ℝ fun x => h x • e) y
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) = pd k (pd l h) y • e := by
    intro k l y
    have h3 : DifferentiableAt ℝ (fderiv ℝ fun x => h x • e) y :=
      ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
    have h4 : fderiv ℝ (fun z => fderiv ℝ (fun x => h x • e) z (EuclideanSpace.single l 1)) y
        (EuclideanSpace.single k 1) = pd k (pd l h) y • e := by
      simp_rw [h1]
      rw [fderiv_smul_const (((contDiff_pd hh l).differentiable (by simp)) y)]
      rfl
    rw [← h4, fderiv_clm_apply h3 (differentiableAt_const _)]
    simp
  have h5 := unique_continuation (m := 3) (k := 1) hV hc
    (a := fun _ i j => if i = j then 1 else 0) contDiffOn_const
    (fun y _ i j => by simp only [eq_comm]) (fun y _ ξ hξ => ?_) hw.contDiffOn (C := 0)
    (fun y hy => ?_) hO hne hOV fun y hy => by simp [h0 y hy]
  · intro x hx
    simpa [he] using h5 x hx
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
    have h6 : ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j = ∑ i, ξ i * ξ i := by
      simp
    rw [h6]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  · have h7 : ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) •
        fderiv ℝ (fderiv ℝ fun x => h x • e) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) = lap h y • e := by
      simp_rw [h2]
      simp [lap, Finset.sum_smul]
    rw [h7, hlap y hy]
    simp

/-- The normed bump function is a test function. -/
theorem isTestFunction_normed (β : ContDiffBump (0 : Space)) :
    IsTestFunction univ (β.normed volume) :=
  ⟨β.contDiff_normed, β.hasCompactSupport_normed, subset_univ _⟩

/-- **The smooth part.** Let `f` be weakly harmonic on `U` and zero almost everywhere on the ball of
radius `2 ρ` about `p`, and let `p` be closer than `r` to `x₀`, where the closed ball of radius
`4 r` about `x₀` lies in `U`. Then the mollified function vanishes on the ball of radius `2 r`
about `x₀`. -/
theorem conv_bump_eq_zero {U : Set Space} (hU : MeasurableSet U) {f : Space → ℝ}
    (hf : IsWeaklyHarmonic U f) {x₀ p : Space} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hr : closedBall x₀ (4 * r) ⊆ U) (hp : dist p x₀ < r)
    (h0 : ∀ᵐ y, y ∈ ball p (2 * ρ) → f y = 0) (β : ContDiffBump (0 : Space)) (hβ : β.rOut < ρ) :
    ∀ x ∈ ball x₀ (2 * r),
      conv (β.normed volume) ((closedBall x₀ (4 * r)).indicator f) x = 0 := by
  have hK : IntegrableOn f (closedBall x₀ (4 * r)) :=
    hf.locallyIntegrable.integrableOn_compact_subset hr (isCompact_closedBall _ _)
  have hβt := isTestFunction_normed β
  refine harmonic_eq_zero isOpen_ball (convex_ball x₀ (2 * r)).isPreconnected
    (contDiff_conv hβt (hK.integrable_indicator measurableSet_closedBall).locallyIntegrable)
    (fun x hx => ?_) isOpen_ball (nonempty_ball.2 hρ) (ball_subset_ball' (by linarith))
    fun x hx => conv_eq_zero (p := p) (ρ := ρ) (fun y hy => ?_) ?_ hx
  · refine lap_conv hU hr measurableSet_closedBall hf hK hβt β.tsupport_normed_eq.subset ?_
    refine closedBall_subset_closedBall' ?_
    rw [mem_ball] at hx
    linarith
  · refine Function.notMem_support.1 fun h => ?_
    rw [β.support_normed_eq, mem_ball, dist_zero_right] at h
    linarith
  · filter_upwards [h0] with y hy hyp
    exact indicator_apply_eq_zero.2 fun _ => hy hyp

/-- A function that is weakly harmonic near `x₀` and vanishes almost everywhere on a small ball
close to `x₀` vanishes almost everywhere on a ball about `x₀`. -/
theorem ae_eq_zero_ball {U : Set Space} (hU : MeasurableSet U) {f : Space → ℝ}
    (hf : IsWeaklyHarmonic U f) {x₀ p : Space} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hr : closedBall x₀ (4 * r) ⊆ U) (hp : dist p x₀ < r)
    (h0 : ∀ᵐ y, y ∈ ball p (2 * ρ) → f y = 0) : ∀ᵐ x, x ∈ ball x₀ (2 * r) → f x = 0 := by
  have hK : IntegrableOn f (closedBall x₀ (4 * r)) :=
    hf.locallyIntegrable.integrableOn_compact_subset hr (isCompact_closedBall _ _)
  have hpos : ∀ n : ℕ, 0 < ρ / (n + 2) := fun n => by positivity
  let β : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨ρ / (n + 2) / 2, ρ / (n + 2), half_pos (hpos n), half_lt_self (hpos n)⟩
  have h1 : Filter.Tendsto (fun n => (β n).rOut) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (K := 2) h1 (Filter.Eventually.of_forall fun n => by simp only [β]; linarith)
    (hK.integrable_indicator measurableSet_closedBall).locallyIntegrable
  filter_upwards [h2] with x hx hxr
  have h3 : ∀ n, conv ((β n).normed volume) ((closedBall x₀ (4 * r)).indicator f) x = 0 := by
    refine fun n => conv_bump_eq_zero hU hf hρ hρr hr hp h0 (β n) ?_ x hxr
    refine div_lt_self hρ ?_
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h4 : (closedBall x₀ (4 * r)).indicator f x = 0 := by
    refine tendsto_nhds_unique hx ?_
    exact tendsto_const_nhds.congr fun n => (h3 n).symm
  have h5 : x ∈ closedBall x₀ (4 * r) := by
    rw [mem_ball] at hxr
    rw [mem_closedBall]
    linarith
  rwa [indicator_of_mem h5] at h4

end WeakHarmonic

/-- **Unique continuation for weakly harmonic functions.** A weakly harmonic function on a connected
open set that vanishes almost everywhere on a nonempty open subset vanishes almost everywhere. -/
theorem IsWeaklyHarmonic.ae_eq_zero {U O : Set Space} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : Space → ℝ} (hf : IsWeaklyHarmonic U f) (hO : IsOpen O) (hne : O.Nonempty) (hOU : O ⊆ U)
    (h0 : ∀ᵐ x ∂volume.restrict O, f x = 0) : ∀ᵐ x ∂volume.restrict U, f x = 0 := by
  set Z : Set Space := {x | ∃ s > 0, ∀ᵐ y, y ∈ Metric.ball x s → f y = 0} with hZ
  have hZo : IsOpen Z := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨s, hs, h1⟩ := hx
    refine ⟨s / 2, half_pos hs, fun y hy => ⟨s / 2, half_pos hs, ?_⟩⟩
    filter_upwards [h1] with z hz hzy
    refine hz (Metric.ball_subset_ball' ?_ hzy)
    rw [Metric.mem_ball] at hy
    linarith
  have hOZ : O ⊆ Z := by
    intro x hx
    obtain ⟨s, hs, h1⟩ := Metric.isOpen_iff.1 hO x hx
    refine ⟨s, hs, ?_⟩
    filter_upwards [(ae_restrict_iff' hO.measurableSet).1 h0] with y hy hys using hy (h1 hys)
  have hUZ : U ⊆ Z := by
    obtain ⟨q, hq⟩ := hne
    refine hc.subset_of_closure_inter_subset hZo ⟨q, hOU hq, hOZ hq⟩ ?_
    rintro x₀ ⟨hxZ, hxU⟩
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x₀ hxU
    have hr : 0 < R / 8 := by positivity
    obtain ⟨p, ⟨s, hs, hp⟩, hxp⟩ := Metric.mem_closure_iff.1 hxZ (R / 8) hr
    refine ⟨2 * (R / 8), by positivity, ?_⟩
    refine WeakHarmonic.ae_eq_zero_ball hU.measurableSet hf (p := p) (ρ := min (s / 2) (R / 16))
      (by positivity) ((min_le_right _ _).trans_lt (by linarith))
      ((Metric.closedBall_subset_ball (by linarith)).trans hRU) (by rwa [dist_comm]) ?_
    filter_upwards [hp] with y hy hyp
    refine hy (Metric.ball_subset_ball ?_ hyp)
    have := min_le_left (s / 2) (R / 16)
    linarith
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxU : x ∈ U := by
    by_contra h
    exact hx fun h1 => absurd h1 h
  obtain ⟨s, hs, h1⟩ := hUZ hxU
  refine ⟨Metric.ball x s ∩ {y | ¬(y ∈ U → f y = 0)},
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hs)) self_mem_nhdsWithin,
    ?_⟩
  refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)
  exact fun h2 => hy.2 fun _ => h2 hy.1

end MegathrustSlipGauge
