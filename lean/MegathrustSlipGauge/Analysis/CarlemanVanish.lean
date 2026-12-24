-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Analysis.CarlemanEstimate

/-!
# Local vanishing from the Carleman estimate

If the functions `w_1, …, w_k` satisfy `∑ |L w_j|² ≤ C ∑ (w_j² + |∇w_j|²)` near `x₀` and vanish on
one side of a sphere through `x₀`, then they vanish near `x₀`.
-/

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Set Metric

namespace MegathrustSlipGauge

namespace Carl

variable {m k : ℕ} {a : Fin m → Fin m → Eu m → ℝ}

/-! ### The weight function of the ball -/

/-- The function `-|y - q|²`. -/
noncomputable def ballFun (q : Eu m) : Eu m → ℝ := fun y => -‖y - q‖ ^ 2

theorem contDiff_ballFun (q : Eu m) : ContDiff ℝ ∞ (ballFun q) :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).neg

theorem pd_ballFun (q : Eu m) (i : Fin m) (y : Eu m) : pd i (ballFun q) y = -(2 * (y - q) i) := by
  have h1 : HasFDerivAt (fun y : Eu m => y - q) (ContinuousLinearMap.id ℝ (Eu m)) y :=
    (hasFDerivAt_id y).sub_const q
  have h2 : fderiv ℝ (ballFun q) y = _ := h1.norm_sq.neg.fderiv
  rw [pd, h2]
  simp [EuclideanSpace.inner_single_right]

/-- The function `-|y - q|²` has no critical point besides `q`. -/
theorem exists_pd_ballFun_ne {q y : Eu m} (h : y ≠ q) : ∃ i, pd i (ballFun q) y ≠ 0 := by
  by_contra h0
  push Not at h0
  refine h (sub_eq_zero.1 ?_)
  ext i
  have h1 := h0 i
  rw [pd_ballFun] at h1
  simpa using h1

/-- A point outside of a ball is farther away from the midpoint of a radius than the end point of
this radius. -/
theorem ballFun_lt {p x y : Eu m} (h1 : ‖x - p‖ ≤ ‖y - p‖) (h2 : y ≠ x) :
    ballFun ((1 / 2 : ℝ) • (p + x)) y < ballFun ((1 / 2 : ℝ) • (p + x)) x := by
  have e1 : x - (1 / 2 : ℝ) • (p + x) = (1 / 2 : ℝ) • (x - p) := by module
  have e2 : y - (1 / 2 : ℝ) • (p + x) = (y - p) - (1 / 2 : ℝ) • (x - p) := by module
  have e3 : 0 < ‖(y - p) - (x - p)‖ ^ 2 := by
    have : (y - p) - (x - p) ≠ 0 := by
      rw [sub_sub_sub_cancel_right]
      exact sub_ne_zero.2 h2
    positivity
  have e4 : ‖x - p‖ ^ 2 ≤ ‖y - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [ballFun, ballFun, e1, e2, norm_sub_sq_real, norm_smul, real_inner_smul_right]
  rw [norm_sub_sq_real] at e3
  norm_num
  nlinarith

/-! ### Local equality -/

theorem ell_congr {f g : Eu m → ℝ} {y : Eu m} (h : f =ᶠ[𝓝 y] g) : ell a f y = ell a g y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : flow a f i =ᶠ[𝓝 y] flow a g i := by
    have h2 : ∀ᶠ z in 𝓝 y, ∀ j, pd j f z = pd j g z :=
      Filter.eventually_all.2 fun j => pd_congr h
    filter_upwards [h2] with z hz
    simp only [flow, hz]
  exact (pd_congr h1).eq_of_nhds

theorem ell_eq_zero {f : Eu m → ℝ} {y : Eu m} (h : f =ᶠ[𝓝 y] fun _ => 0) : ell a f y = 0 :=
  ell_eq_zero_of_tsupport (notMem_tsupport_iff_eventuallyEq.2 h)

/-! ### Local vanishing -/

/-- The comparison of the exponential weights in the limit `τ → ∞`. -/
theorem nonpos_of_exp_bound {J V η τ₁ : ℝ} (hη : 0 < η)
    (h : ∀ τ, τ₁ ≤ τ → J * Real.exp (τ * η) ≤ V) : J ≤ 0 := by
  by_contra hJ
  push Not at hJ
  set τ := max τ₁ ((V + 1) / (J * η)) with hτ
  have h1 := h τ (le_max_left _ _)
  have h2 : V + 1 ≤ J * η * τ := by
    have := le_max_right τ₁ ((V + 1) / (J * η))
    rwa [div_le_iff₀' (by positivity)] at this
  have h3 : τ * η ≤ Real.exp (τ * η) := by linarith [Real.add_one_le_exp (τ * η)]
  have h4 : J * (τ * η) ≤ J * Real.exp (τ * η) := mul_le_mul_of_nonneg_left h3 hJ.le
  nlinarith

/-- **Local vanishing.** Let `a_{ij}` be smooth and symmetric, and let `w_1, …, w_k` be smooth.
Assume that on the ball of radius `2 δ` around `x₀` the coefficients are positive definite and
`∑ |L w_j|² ≤ C ∑ (w_j² + |∇w_j|²)`. If the functions `w_j` vanish at the points of the ball of
radius `3 δ` around `x₀` that lie inside a ball with `x₀` on its boundary and with a radius larger
than `4 δ`, then they vanish near `x₀`. -/
theorem vanish_near (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j, a i j = a j i)
    {w : Fin k → Eu m → ℝ} (hw : ∀ j, ContDiff ℝ ∞ (w j)) {x₀ p : Eu m} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ y ∈ closedBall x₀ (2 * δ), ∀ ξ : Fin m → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, a i j y * ξ i * ξ j) {C : ℝ} (hC : 0 ≤ C)
    (hineq : ∀ y ∈ closedBall x₀ (2 * δ), ∑ j, ell a (w j) y ^ 2 ≤
      C * ∑ j, (w j y ^ 2 + ∑ i, pd i (w j) y ^ 2))
    (hp : 4 * δ < ‖x₀ - p‖) (h0 : ∀ y ∈ ball x₀ (3 * δ), ‖y - p‖ < ‖x₀ - p‖ → ∀ j, w j y = 0) :
    ∀ᶠ y in 𝓝 x₀, ∀ j, w j y = 0 := by
  set K := closedBall x₀ (2 * δ) with hKd
  have hK : IsCompact K := isCompact_closedBall _ _
  set q : Eu m := (1 / 2 : ℝ) • (p + x₀) with hq
  have hψ := contDiff_ballFun q
  have hqK : ∀ y ∈ K, ∃ i, pd i (ballFun q) y ≠ 0 := by
    intro y hy
    refine exists_pd_ballFun_ne fun h => ?_
    rw [hKd, mem_closedBall, h, dist_eq_norm] at hy
    have e1 : q - x₀ = -((1 / 2 : ℝ) • (x₀ - p)) := by rw [hq]; module
    rw [e1, norm_neg, norm_smul] at hy
    norm_num at hy
    linarith
  obtain ⟨l, hl, c, hc, τ₀, hτ₀, hcar⟩ := carleman_estimate ha hs hK hpos hψ hqK
  set φ := wt l (ballFun q) with hφ
  have hφs : ContDiff ℝ ∞ φ := contDiff_wt l hψ
  -- the cut-off function
  let χ : ContDiffBump x₀ := ⟨δ, 2 * δ, hδ, by linarith⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  have hχK : tsupport χ = K := χ.tsupport_eq
  set u : Fin k → Eu m → ℝ := fun j y => χ y * w j y with hu
  have hus : ∀ j, ContDiff ℝ ∞ (u j) := fun j => hχs.mul (hw j)
  have huK : ∀ j, tsupport (u j) ⊆ K := fun j => by
    rw [← hχK]
    exact tsupport_mul_subset_left
  have hu1 : ∀ j, ∀ y ∈ ball x₀ δ, u j y = w j y := by
    intro j y hy
    have e1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [hu, e1]
  have huw : ∀ j, ∀ y ∈ ball x₀ δ, u j =ᶠ[𝓝 y] w j := fun j y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hu1 j z hz
  -- the set where the functions vanish locally
  set Z : Set (Eu m) := {y | ∀ᶠ z in 𝓝 y, ∀ j, w j z = 0} with hZ
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun y hy => eventually_eventually_nhds.2 hy
  have huZ : ∀ j, ∀ y ∈ Z, u j =ᶠ[𝓝 y] fun _ => 0 := by
    intro j y hy
    have hy' : ∀ᶠ z in 𝓝 y, ∀ j, w j z = 0 := hy
    filter_upwards [hy'] with z hz
    simp [hu, hz j]
  have hA : IsCompact (K \ (ball x₀ δ ∪ Z)) := hK.diff (isOpen_ball.union hZo)
  have hφA : ∀ y ∈ K \ (ball x₀ δ ∪ Z), 0 < φ x₀ - φ y := by
    rintro y ⟨hyK, hy⟩
    have hyb : y ∉ ball x₀ δ := fun h => hy (Or.inl h)
    have hyZ : y ∉ Z := fun h => hy (Or.inr h)
    have e1 : ‖x₀ - p‖ ≤ ‖y - p‖ := by
      by_contra e2
      push Not at e2
      refine hyZ ?_
      have e3 : y ∈ ball x₀ (3 * δ) := by
        rw [hKd, mem_closedBall] at hyK
        rw [mem_ball]
        linarith
      have e4 : IsOpen {z : Eu m | ‖z - p‖ < ‖x₀ - p‖} :=
        isOpen_lt (by fun_prop) continuous_const
      have e5 : ∀ᶠ z in 𝓝 y, ∀ j, w j z = 0 := by
        filter_upwards [isOpen_ball.mem_nhds e3, e4.mem_nhds e2] with z hz1 hz2
        exact h0 z hz1 hz2
      exact e5
    have e6 : y ≠ x₀ := fun h => hyb (by rw [h]; exact mem_ball_self hδ)
    have e7 := ballFun_lt e1 e6
    have e8 : φ y < φ x₀ := Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left e7 hl)
    linarith
  obtain ⟨η, hη, hηA⟩ := exists_pos_le hA (contDiff_const.sub hφs).continuous hφA
  obtain ⟨M, hM, hMK⟩ := exists_abs_le hK (f := fun y => ∑ j, ell a (u j) y ^ 2)
    (contDiff_sum fun j => (contDiff_ell ha (hus j)).pow 2).continuous
  set V : ℝ := volume.real K with hV
  set g : Eu m → ℝ := fun y => ∑ j, u j y ^ 2 with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_sum fun j => (hus j).pow 2
  have hg0 : ∀ y, 0 ≤ g y := fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
  have huK0 : ∀ j y, y ∉ K → u j y = 0 := fun j y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (huK j h)
  have hpK0 : ∀ j i y, y ∉ K → pd i (u j) y = 0 := fun j i y hy =>
    pd_eq_zero_of_tsupport (fun h => hy (huK j h)) i
  have hint : ∀ {g : Eu m → ℝ}, ContDiff ℝ ∞ g → (∀ y, y ∉ K → g y = 0) → Integrable g :=
    fun hg h0 => hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have hGs : ∀ τ : ℝ, ContDiff ℝ ∞ fun y => Real.exp (τ * φ y) := fun τ =>
    (contDiff_const.mul hφs).exp
  -- the estimate for the weighted integral of `|w|²`
  have hmain : ∀ τ, max τ₀ ((C + 1) / c) ≤ τ →
      ∫ y, Real.exp (τ * φ y) ^ 2 * g y ≤ V * (M * Real.exp (τ * (φ x₀ - η)) ^ 2) := by
    intro τ hτ
    have hτ1 : τ₀ ≤ τ := (le_max_left _ _).trans hτ
    have hτ2 : 1 ≤ τ := hτ₀.trans hτ1
    have hτ0 : 0 < τ := by linarith
    have hτ3 : C + 1 ≤ c * τ := by
      have := (le_max_right _ _).trans hτ
      rwa [div_le_iff₀' hc] at this
    have hτ4 : C + 1 ≤ c * τ ^ 3 := by
      have e1 : τ ≤ τ ^ 3 := le_self_pow₀ hτ2 (by norm_num)
      exact hτ3.trans (mul_le_mul_of_nonneg_left e1 hc.le)
    have i1 : ∀ j, Integrable fun y => c * (Real.exp (τ * φ y) ^ 2 *
        (τ * ∑ i, pd i (u j) y ^ 2 + τ ^ 3 * u j y ^ 2)) := fun j =>
      hint (contDiff_const.mul (((hGs τ).pow 2).mul ((contDiff_const.mul
        (contDiff_sum fun i => (contDiff_pd (hus j)).pow 2)).add
          (contDiff_const.mul ((hus j).pow 2))))) fun y hy => by
        simp [huK0 j y hy, hpK0 j _ y hy]
    have i2 : ∀ j, Integrable fun y => (Real.exp (τ * φ y) * ell a (u j) y) ^ 2 := fun j =>
      hint (((hGs τ).mul (contDiff_ell ha (hus j))).pow 2) fun y hy => by
        simp [ell_eq_zero_of_tsupport fun h => hy (huK j h)]
    have i3 : Integrable fun y => C * (Real.exp (τ * φ y) ^ 2 *
        ∑ j, (u j y ^ 2 + ∑ i, pd i (u j) y ^ 2)) :=
      hint (contDiff_const.mul (((hGs τ).pow 2).mul (contDiff_sum fun j =>
        ((hus j).pow 2).add (contDiff_sum fun i => (contDiff_pd (hus j)).pow 2)))) fun y hy => by
        simp [huK0 _ y hy, hpK0 _ _ y hy]
    have i4 : Integrable (K.indicator fun _ : Eu m => M * Real.exp (τ * (φ x₀ - η)) ^ 2) :=
      (integrable_indicator_iff hK.measurableSet).2
        (integrableOn_const hK.measure_lt_top.ne)
    have i5 : Integrable fun y => Real.exp (τ * φ y) ^ 2 * g y :=
      hint (((hGs τ).pow 2).mul hgs) fun y hy => by simp [hg, huK0 _ y hy]
    have e1 : ∫ y, ∑ j, c * (Real.exp (τ * φ y) ^ 2 *
        (τ * ∑ i, pd i (u j) y ^ 2 + τ ^ 3 * u j y ^ 2)) ≤
          ∫ y, ∑ j, (Real.exp (τ * φ y) * ell a (u j) y) ^ 2 := by
      rw [integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun j _ => i2 j]
      exact Finset.sum_le_sum fun j _ => hcar τ hτ1 (u j) (hus j) (huK j)
    have e2 : ∀ y, ∑ j, (Real.exp (τ * φ y) * ell a (u j) y) ^ 2 ≤
        C * (Real.exp (τ * φ y) ^ 2 * ∑ j, (u j y ^ 2 + ∑ i, pd i (u j) y ^ 2)) +
          K.indicator (fun _ : Eu m => M * Real.exp (τ * (φ x₀ - η)) ^ 2) y := by
      intro y
      have f1 : 0 ≤ C * (Real.exp (τ * φ y) ^ 2 *
          ∑ j, (u j y ^ 2 + ∑ i, pd i (u j) y ^ 2)) := by positivity
      have f2 : 0 ≤ K.indicator (fun _ : Eu m => M * Real.exp (τ * (φ x₀ - η)) ^ 2) y :=
        indicator_nonneg (fun _ _ => by positivity) _
      by_cases hyK : y ∈ K
      swap
      · have f3 : ∀ j, ell a (u j) y = 0 := fun j =>
          ell_eq_zero_of_tsupport fun h => hyK (huK j h)
        simp only [f3]
        simpa using add_nonneg f1 f2
      by_cases hyb : y ∈ ball x₀ δ
      · have f3 : ∀ j, ell a (u j) y = ell a (w j) y := fun j => ell_congr (huw j y hyb)
        have f4 : ∀ j i, pd i (u j) y = pd i (w j) y := fun j i =>
          (pd_congr (huw j y hyb)).eq_of_nhds
        refine le_trans ?_ (le_add_of_nonneg_right f2)
        simp only [f3, f4, hu1 _ y hyb, mul_pow, ← Finset.mul_sum]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hineq y hyK) (by positivity)
      by_cases hyZ : y ∈ Z
      · have f3 : ∀ j, ell a (u j) y = 0 := fun j => ell_eq_zero (huZ j y hyZ)
        simp only [f3]
        simpa using add_nonneg f1 f2
      refine le_trans ?_ (le_add_of_nonneg_left f1)
      rw [indicator_of_mem hyK]
      simp only [mul_pow, ← Finset.mul_sum]
      rw [mul_comm]
      have f5 := hηA y ⟨hyK, fun h => h.elim hyb hyZ⟩
      have f6 : Real.exp (τ * φ y) ≤ Real.exp (τ * (φ x₀ - η)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hτ0.le)
      exact mul_le_mul ((le_abs_self _).trans (hMK y hyK))
        (pow_le_pow_left₀ (Real.exp_pos _).le f6 2) (by positivity) hM
    have e3 : ∀ y, Real.exp (τ * φ y) ^ 2 * g y +
        C * (Real.exp (τ * φ y) ^ 2 * ∑ j, (u j y ^ 2 + ∑ i, pd i (u j) y ^ 2)) ≤
          ∑ j, c * (Real.exp (τ * φ y) ^ 2 *
            (τ * ∑ i, pd i (u j) y ^ 2 + τ ^ 3 * u j y ^ 2)) := by
      intro y
      have f1 : Real.exp (τ * φ y) ^ 2 * g y +
          C * (Real.exp (τ * φ y) ^ 2 * ∑ j, (u j y ^ 2 + ∑ i, pd i (u j) y ^ 2)) =
          ∑ j, Real.exp (τ * φ y) ^ 2 *
            (C * ∑ i, pd i (u j) y ^ 2 + (C + 1) * u j y ^ 2) := by
        rw [hg, mul_left_comm, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [f1]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have f2 : 0 ≤ ∑ i, pd i (u j) y ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have f3 : C * ∑ i, pd i (u j) y ^ 2 ≤ c * τ * ∑ i, pd i (u j) y ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) f2
      have f4 : (C + 1) * u j y ^ 2 ≤ c * τ ^ 3 * u j y ^ 2 :=
        mul_le_mul_of_nonneg_right hτ4 (sq_nonneg _)
      linarith
    have e4 := integral_mono (i5.add i3) (integrable_finsetSum _ fun j _ => i1 j) e3
    have e5 := integral_mono (integrable_finsetSum _ fun j _ => i2 j) (i3.add i4) e2
    have e6 : ∫ y, K.indicator (fun _ : Eu m => M * Real.exp (τ * (φ x₀ - η)) ^ 2) y =
        V * (M * Real.exp (τ * (φ x₀ - η)) ^ 2) := by
      rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul]
    simp only [Pi.add_apply] at e4 e5
    rw [integral_add i5 i3] at e4
    rw [integral_add i3 i4, e6] at e5
    linarith
  -- the neighbourhood of `x₀`
  set N : Set (Eu m) := ball x₀ δ ∩ {y | φ x₀ - η / 2 < φ y} with hN
  have hNo : IsOpen N := isOpen_ball.inter (isOpen_lt continuous_const hφs.continuous)
  have hxN : x₀ ∈ N := ⟨mem_ball_self hδ, by
    change φ x₀ - η / 2 < φ x₀
    linarith⟩
  have hgi : Integrable g := hint hgs fun y hy => by simp [hg, huK0 _ y hy]
  have hJ : ∫ y in N, g y ≤ 0 := by
    refine nonpos_of_exp_bound (V := V * M) (τ₁ := max τ₀ ((C + 1) / c)) hη fun τ hτ => ?_
    have hτ0 : 0 < τ := by linarith [(le_max_left _ _).trans hτ]
    have e1 := hmain τ hτ
    have e2 : ∫ y in N, g y * Real.exp (τ * (φ x₀ - η / 2)) ^ 2 ≤
        ∫ y, Real.exp (τ * φ y) ^ 2 * g y := by
      have i5 : Integrable fun y => Real.exp (τ * φ y) ^ 2 * g y :=
        hint (((hGs τ).pow 2).mul hgs) fun y hy => by simp [hg, huK0 _ y hy]
      refine le_trans (setIntegral_mono_on (hgi.mul_const _).integrableOn i5.integrableOn
        hNo.measurableSet fun y hy => ?_) (setIntegral_le_integral i5
          (Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hg0 y)))
      rw [mul_comm]
      have f1 : φ x₀ - η / 2 < φ y := hy.2
      have f2 : Real.exp (τ * (φ x₀ - η / 2)) ≤ Real.exp (τ * φ y) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left f1.le hτ0.le)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le f2 2) (hg0 y)
    rw [integral_mul_const] at e2
    have e3 : Real.exp (τ * (φ x₀ - η / 2)) ^ 2 =
        Real.exp (τ * η) * Real.exp (τ * (φ x₀ - η)) ^ 2 := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e4 : (∫ y in N, g y) * Real.exp (τ * η) * Real.exp (τ * (φ x₀ - η)) ^ 2 ≤
        V * M * Real.exp (τ * (φ x₀ - η)) ^ 2 := by
      rw [e3] at e2
      linarith
    exact le_of_mul_le_mul_right e4 (by positivity)
  have hJ0 : ∫ y in N, g y = 0 := le_antisymm hJ (integral_nonneg hg0)
  have hae : g =ᵐ[volume.restrict N] 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall hg0) hgi.integrableOn).1 hJ0
  have hgN : EqOn g 0 N := Measure.eqOn_open_of_ae_eq hae hNo hgs.continuous.continuousOn
    continuousOn_const
  filter_upwards [hNo.mem_nhds hxN] with y hy j
  have e1 : g y = 0 := hgN hy
  have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j y)).1 e1 j
    (Finset.mem_univ j)
  rw [← hu1 j y hy.1]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 e2

end Carl

end MegathrustSlipGauge
