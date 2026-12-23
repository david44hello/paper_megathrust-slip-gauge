-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Analysis.CarlemanVanish

/-!
# Local vanishing on an open set

We pass from an elliptic inequality on an open set, for a map with values in `ℝ^k`, to the
situation of the Carleman estimate. A cut-off function extends the coefficients and the map to all
of `ℝ^m`.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set Metric

namespace MegathrustSlipGauge

namespace Carl

variable {m k : ℕ}

/-- A function that is smooth on an open set becomes smooth on the whole space after multiplication
with a cut-off function. -/
theorem contDiff_cut {Ω : Set (Eu m)} (hΩ : IsOpen Ω) {χ f : Eu m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ω) (hf : ContDiffOn ℝ ∞ f Ω) : ContDiff ℝ ∞ fun y => χ y * f y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hΩ.mem_nhds hy))
  · have h1 : χ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hs h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z hz
    rw [hz, zero_mul]

/-- The operator norm is at most the Hilbert-Schmidt norm. -/
theorem opNorm_sq_le_sum (T : Eu m →L[ℝ] Eu k) :
    ‖T‖ ^ 2 ≤ ∑ i, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  set S := ∑ i, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ‖T‖ ≤ √S := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    have h2 : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h3 : ‖T x‖ ≤ ∑ i, ‖x i‖ * ‖T (EuclideanSpace.single i (1 : ℝ))‖ := by
      conv_lhs => rw [h2, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖)
      fun i => ‖T (EuclideanSpace.single i (1 : ℝ))‖
    rw [← EuclideanSpace.norm_sq_eq, ← hS] at h4
    refine h3.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt hS0, mul_comm]
    exact h4
  calc ‖T‖ ^ 2 ≤ √S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = S := Real.sq_sqrt hS0

/-- The partial derivatives of the components of a map. -/
theorem pd_comp_apply {w : Eu m → Eu k} {y : Eu m} (hw : DifferentiableAt ℝ w y) (i : Fin m)
    (j : Fin k) : pd i (fun z => w z j) y =
      (fderiv ℝ w y (EuclideanSpace.single i (1 : ℝ))) j := by
  have h1 := (EuclideanSpace.proj j : Eu k →L[ℝ] ℝ).hasFDerivAt.comp y hw.hasFDerivAt
  exact congrArg (fun L : Eu m →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) h1.fderiv

/-- **Local vanishing for an elliptic inequality on an open set.** Let `a_{ij}` be smooth, symmetric
and positive definite on the open set `Ω`, and let `w : Ω → ℝ^k` be smooth with
`|∑ a_{ij} ∂_i ∂_j w| ≤ C (|w| + |Dw|)`. If `w` vanishes at the points of `Ω` in an open ball, then
it vanishes near every point of `Ω` on the boundary of this ball. -/
theorem vanish_near_sphere {Ω : Set (Eu m)} (hΩ : IsOpen Ω) {a : Eu m → Fin m → Fin m → ℝ}
    (ha : ContDiffOn ℝ ∞ a Ω) (hsymm : ∀ y ∈ Ω, ∀ i j, a y i j = a y j i)
    (hpos : ∀ y ∈ Ω, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a y i j * ξ i * ξ j)
    {w : Eu m → Eu k} (hw : ContDiffOn ℝ ∞ w Ω) {C : ℝ}
    (hineq : ∀ y ∈ Ω, ‖∑ i, ∑ j, a y i j • fderiv ℝ (fderiv ℝ w) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ≤
        C * (‖w y‖ + ‖fderiv ℝ w y‖))
    {x₀ p : Eu m} (hx : x₀ ∈ Ω) (hp : x₀ ≠ p)
    (h0 : ∀ y ∈ Ω, ‖y - p‖ < ‖x₀ - p‖ → w y = 0) : ∀ᶠ y in 𝓝 x₀, w y = 0 := by
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  have hr : 0 < ‖x₀ - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  set δ := min (ε / 4) (‖x₀ - p‖ / 5) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (‖x₀ - p‖ / 5)]
  have hδ2 : 4 * δ < ‖x₀ - p‖ := by linarith [min_le_right (ε / 4) (‖x₀ - p‖ / 5)]
  let χ : ContDiffBump x₀ := ⟨3 * δ, 4 * δ, by positivity, by linarith⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  have hχΩ : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_closedBall hδ1).trans hεΩ
  have hχ1 : ∀ y ∈ ball x₀ (3 * δ), χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hbΩ : ball x₀ (3 * δ) ⊆ Ω := fun y hy => hεΩ (by
    rw [mem_ball] at hy
    rw [mem_closedBall]
    linarith)
  have hKb : closedBall x₀ (2 * δ) ⊆ ball x₀ (3 * δ) := closedBall_subset_ball (by linarith)
  set b : Fin m → Fin m → Eu m → ℝ := fun i j y => χ y * a y i j with hb
  have hbs : ∀ i j, ContDiff ℝ ∞ (b i j) := fun i j =>
    contDiff_cut hΩ hχs hχΩ (contDiffOn_pi.1 (contDiffOn_pi.1 ha i) j)
  have hbsymm : ∀ i j, b i j = b j i := by
    intro i j
    funext y
    by_cases hy : y ∈ Ω
    · simp only [hb, hsymm y hy i j]
    · have h1 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hχΩ h)
      simp [hb, h1]
  have hba : ∀ y ∈ ball x₀ (3 * δ), ∀ i j, b i j y = a y i j := fun y hy i j => by
    simp [hb, hχ1 y hy]
  set W : Fin k → Eu m → ℝ := fun j y => χ y * w y j with hW
  have hWs : ∀ j, ContDiff ℝ ∞ (W j) := fun j => contDiff_cut hΩ hχs hχΩ
    ((EuclideanSpace.proj j : Eu k →L[ℝ] ℝ).contDiff.comp_contDiffOn hw)
  have hWw : ∀ y ∈ ball x₀ (3 * δ), ∀ j, W j y = w y j := fun y hy j => by
    simp [hW, hχ1 y hy]
  have hwd : ∀ y ∈ ball x₀ (3 * δ), DifferentiableAt ℝ w y := fun y hy =>
    (hw.contDiffAt (hΩ.mem_nhds (hbΩ hy))).differentiableAt (by simp)
  have hwd2 : ∀ y ∈ ball x₀ (3 * δ), DifferentiableAt ℝ (fderiv ℝ w) y := fun y hy =>
    ((hw.contDiffAt (hΩ.mem_nhds (hbΩ hy))).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  -- the derivatives of the components
  have d1 : ∀ y ∈ ball x₀ (3 * δ), ∀ i j, pd i (W j) y =
      (fderiv ℝ w y (EuclideanSpace.single i (1 : ℝ))) j := by
    intro y hy i j
    have e1 : W j =ᶠ[𝓝 y] fun z => w z j := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hWw z hz j
    rw [(pd_congr e1).eq_of_nhds, pd_comp_apply (hwd y hy)]
  have d2 : ∀ y ∈ ball x₀ (3 * δ), ∀ i l j, pd i (pd l (W j)) y =
      (fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single l (1 : ℝ))) j := by
    intro y hy i l j
    have e1 : pd l (W j) =ᶠ[𝓝 y]
        fun z => (fderiv ℝ w z (EuclideanSpace.single l (1 : ℝ))) j := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using d1 z hz l j
    have e2 := (hwd2 y hy).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single l (1 : ℝ)) y)
    rw [(pd_congr e1).eq_of_nhds, pd_comp_apply e2.differentiableAt, e2.fderiv]
    simp
  have d3 : ∀ y ∈ ball x₀ (3 * δ), ∀ j, ell b (W j) y =
      ∑ l, (∑ i, pd i (b i l) y) * pd l (W j) y +
        (∑ i, ∑ l, a y i l • fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single l (1 : ℝ))) j := by
    intro y hy j
    have e1 : ∀ i, pd i (flow b (W j) i) y = ∑ l, pd i (b i l) y * pd l (W j) y +
        ∑ l, a y i l * pd i (pd l (W j)) y := by
      intro i
      unfold flow
      rw [pd_sum fun l => (hbs i l).mul (contDiff_pd (hWs j)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pd_mul (hbs i l) (contDiff_pd (hWs j)), ← hba y hy i l]
    have e2 : (∑ i, ∑ l, a y i l • fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single l (1 : ℝ))) j = ∑ i, ∑ l, a y i l * pd i (pd l (W j)) y := by
      simp [d2 y hy]
    rw [e2, ell]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_comm
  obtain ⟨M, hM, hMK⟩ := exists_abs_le (isCompact_closedBall x₀ (2 * δ))
    (f := fun y => ∑ l, (∑ i, pd i (b i l) y) ^ 2)
    (contDiff_sum fun l => (contDiff_sum fun i => contDiff_pd (hbs i l)).pow 2).continuous
  have hfin := vanish_near (C := 2 * M + 4 * C ^ 2) hbs hbsymm hWs hδ
    (fun y hy ξ hξ => by
      simp only [hba y (hKb hy)]
      exact hpos y (hbΩ (hKb hy)) ξ hξ) (by positivity) (fun y hy => ?_) hδ2
    (fun y hy hyp j => by
      rw [hWw y hy, h0 y (hbΩ hy) hyp]
      rfl)
  · filter_upwards [hfin, isOpen_ball.mem_nhds (mem_ball_self (x := x₀) (ε := 3 * δ)
      (by positivity))] with y hy hyb
    ext j
    rw [← hWw y hyb j, hy j]
    rfl
  -- the inequality for the components
  have hyb := hKb hy
  set R := ∑ i, ∑ l, a y i l • fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single l (1 : ℝ)) with hR
  have f1 : ∑ j, W j y ^ 2 = ‖w y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [hWw y hyb, Real.norm_eq_abs, sq_abs]
  have f2 : ‖fderiv ℝ w y‖ ^ 2 ≤ ∑ j, ∑ i, pd i (W j) y ^ 2 := by
    refine (opNorm_sq_le_sum _).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [d1 y hyb, Real.norm_eq_abs, sq_abs]
  have f3 : ∑ j, R j ^ 2 ≤ 2 * C ^ 2 * (‖w y‖ ^ 2 + ‖fderiv ℝ w y‖ ^ 2) := by
    have e1 : ∑ j, R j ^ 2 = ‖R‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have e2 := pow_le_pow_left₀ (norm_nonneg _) (hineq y (hbΩ hyb)) 2
    rw [← hR, mul_pow] at e2
    rw [e1]
    have e3 : (‖w y‖ + ‖fderiv ℝ w y‖) ^ 2 ≤ 2 * (‖w y‖ ^ 2 + ‖fderiv ℝ w y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w y‖ - ‖fderiv ℝ w y‖)]
    have e4 := mul_le_mul_of_nonneg_left e3 (sq_nonneg C)
    linarith
  have f4 : ∀ j, ell b (W j) y ^ 2 ≤ 2 * M * ∑ i, pd i (W j) y ^ 2 + 2 * R j ^ 2 := by
    intro j
    have e1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => ∑ i, pd i (b i l) y)
      fun l => pd l (W j) y
    have e2 : (∑ l, (∑ i, pd i (b i l) y) ^ 2) * ∑ l, pd l (W j) y ^ 2 ≤
        M * ∑ l, pd l (W j) y ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMK y hy))
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [d3 y hyb j]
    nlinarith [sq_nonneg (∑ l, (∑ i, pd i (b i l) y) * pd l (W j) y - R j)]
  calc ∑ j, ell b (W j) y ^ 2 ≤ ∑ j, (2 * M * ∑ i, pd i (W j) y ^ 2 + 2 * R j ^ 2) :=
        Finset.sum_le_sum fun j _ => f4 j
    _ = 2 * M * ∑ j, ∑ i, pd i (W j) y ^ 2 + 2 * ∑ j, R j ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * M + 4 * C ^ 2) * (∑ j, W j y ^ 2 + ∑ j, ∑ i, pd i (W j) y ^ 2) := by
        rw [f1]
        have e1 : 0 ≤ 2 * M * ‖w y‖ ^ 2 := by positivity
        have e2 := mul_le_mul_of_nonneg_left f2 (show 0 ≤ 4 * C ^ 2 by positivity)
        linarith
    _ = _ := by rw [Finset.sum_add_distrib]

end Carl

end MegathrustSlipGauge
