-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MegathrustSlipGauge.Proofs.WeakTools

/-!
# A displacement of finite energy with a jump

The fault is a flat disc of radius 1 at the depth 2. Below its plane the displacement is minus a
smooth bump around the centre of the disc times a horizontal unit vector, and above the plane it is
zero. Green's formula follows from the theorem of Fubini and the fundamental theorem of calculus on
lines.
-/

@[expose] public section

namespace MegathrustSlipGauge

open MeasureTheory

namespace Dislocation

open Set Metric
open scoped ContDiff

/-- The horizontal plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point with the horizontal coordinates `y` at the depth `t`. -/
noncomputable def pt (t : ℝ) (y : Plane) : Space := !₂[y 0, y 1, t]

@[simp] theorem pt_apply_zero (t : ℝ) (y : Plane) : pt t y 0 = y 0 := rfl

@[simp] theorem pt_apply_one (t : ℝ) (y : Plane) : pt t y 1 = y 1 := rfl

@[simp] theorem pt_apply_two (t : ℝ) (y : Plane) : pt t y 2 = t := rfl

/-- The map of the plane onto the horizontal plane at the depth `t` is an isometry. -/
theorem isometry_pt (t : ℝ) : Isometry (pt t) := by
  refine Isometry.of_dist_eq fun y z => ?_
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]

/-- A vertical line is the isometric image of the real line. -/
theorem isometry_pt_left (y : Plane) : Isometry fun t => pt t y := by
  refine Isometry.of_dist_eq fun t s => ?_
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- The horizontal embedding of the plane, as a linear map. -/
noncomputable def horiz : Plane →ₗ[ℝ] Space where
  toFun y := pt 0 y
  map_add' y z := by ext i; fin_cases i <;> simp [pt]
  map_smul' c y := by ext i; fin_cases i <;> simp [pt]

/-- The point `pt t y` is a horizontal vector plus `t` times the vertical unit vector. -/
theorem pt_eq_horiz (t : ℝ) (y : Plane) :
    pt t y = LinearMap.toContinuousLinearMap horiz y + t • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [pt, horiz]

/-- The horizontal embedding maps unit vectors to unit vectors. -/
theorem horiz_single (k : Fin 2) :
    LinearMap.toContinuousLinearMap horiz (EuclideanSpace.single k 1) =
      EuclideanSpace.single k.castSucc 1 := by
  ext i; fin_cases k <;> fin_cases i <;> simp [pt, horiz]

/-- Depth and horizontal coordinates preserve the volume. -/
theorem measurePreserving_pt : MeasurePreserving fun p : ℝ × Plane => pt p.1 p.2 := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (WithLp.ofLp : Plane → Fin 2 → ℝ)) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h3 := PiLp.volume_preserving_toLp (Fin 3)
  convert h3.comp (h2.comp h1) using 1
  funext p
  ext i
  fin_cases i <;> rfl

theorem continuous_pt : Continuous fun p : ℝ × Plane => pt p.1 p.2 := by
  have h : (fun p : ℝ × Plane => pt p.1 p.2) = fun p =>
      LinearMap.toContinuousLinearMap horiz p.2 + p.1 • EuclideanSpace.single 2 1 :=
    funext fun p => pt_eq_horiz p.1 p.2
  rw [h]
  fun_prop

/-- The half-space below the plane at the depth 2. -/
def lower : Set Space := {x | 2 < x 2}

theorem measurableSet_lower : MeasurableSet lower :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun x : Space => x 2)).measurableSet

/-- The integral over the lower half-space in the depth and the horizontal coordinates. -/
theorem setIntegral_lower {h : Space → ℝ} (hc : Continuous h) :
    ∫ x in lower, h x =
      ∫ p, h (pt p.1 p.2) ∂((volume.restrict (Ioi (2 : ℝ))).prod (volume : Measure Plane)) := by
  have h1 : (fun p : ℝ × Plane => pt p.1 p.2) ⁻¹' lower = Ioi (2 : ℝ) ×ˢ univ := by
    ext p; simp [lower]
  rw [← measurePreserving_pt.map_eq,
    setIntegral_map measurableSet_lower hc.aestronglyMeasurable
      measurePreserving_pt.measurable.aemeasurable, h1]
  conv_rhs => rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict]
  rfl

/-- A continuous function with compact support is integrable in these coordinates. -/
theorem integrable_lower {h : Space → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable (fun p : ℝ × Plane => h (pt p.1 p.2))
      ((volume.restrict (Ioi (2 : ℝ))).prod (volume : Measure Plane)) := by
  have h1 : Integrable (fun p : ℝ × Plane => h (pt p.1 p.2)) :=
    (measurePreserving_pt.integrable_comp hc.aestronglyMeasurable).2
      (hc.integrable_of_hasCompactSupport hs)
  have h2 := h1.restrict (s := Ioi (2 : ℝ) ×ˢ univ)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  exact h2

/-- The integral of a horizontal derivative over a horizontal plane is zero. -/
theorem integral_pd_horizontal {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (k : Fin 2) (t : ℝ) : ∫ y, pd k.castSucc f (pt t y) = 0 := by
  have hpt : ∀ y, HasFDerivAt (pt t) (LinearMap.toContinuousLinearMap horiz) y := by
    intro y
    have h := (LinearMap.toContinuousLinearMap horiz).hasFDerivAt (x := y) |>.add_const
      (t • (EuclideanSpace.single 2 1 : Space))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => pt_eq_horiz t z)
  have hsm : ContDiff ℝ ∞ (pt t) := by
    have h : pt t = fun y => LinearMap.toContinuousLinearMap horiz y +
      t • (EuclideanSpace.single 2 1 : Space) := funext (pt_eq_horiz t)
    rw [h]
    fun_prop
  have hg : ContDiff ℝ ∞ fun y => f (pt t y) := hf.comp hsm
  have hgs : HasCompactSupport fun y => f (pt t y) :=
    hs.comp_isClosedEmbedding (isometry_pt t).isClosedEmbedding
  have hd : ∀ y, fderiv ℝ (fun y => f (pt t y)) y (EuclideanSpace.single k 1) =
      pd k.castSucc f (pt t y) := by
    intro y
    have h := ((hf.differentiable (by simp)).differentiableAt (x := pt t y)).hasFDerivAt.comp y
      (hpt y)
    have h' : fderiv ℝ (fun y => f (pt t y)) y = _ := h.fderiv
    rw [h', ContinuousLinearMap.comp_apply, horiz_single]
    rfl
  have hint : Integrable fun y => fderiv ℝ (fun y => f (pt t y)) y (EuclideanSpace.single k 1) :=
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).continuous.integrable_of_hasCompactSupport (hgs.fderiv_apply (𝕜 := ℝ) _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun _ => (1 : ℝ)) (g := fun y => f (pt t y)) (v := EuclideanSpace.single k 1)
    (by simp) (by simpa using hint)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hgs)
    (fun _ _ => differentiableAt_const _)
    (fun y _ => (hg.differentiable (by simp)).differentiableAt)
  simpa [hd] using h

/-- The integral of the vertical derivative over a vertical half-line. -/
theorem integral_pd_vertical {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (y : Plane) : ∫ t in Ioi (2 : ℝ), pd 2 f (pt t y) = -f (pt 2 y) := by
  have hpt : ∀ t, HasDerivAt (fun t => pt t y) (EuclideanSpace.single 2 1) t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const (EuclideanSpace.single 2 1 : Space)).const_add
      (LinearMap.toContinuousLinearMap horiz y)
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => pt_eq_horiz s y)
  have hsm : ContDiff ℝ 1 fun t => pt t y := by
    have h : (fun t => pt t y) = fun t => LinearMap.toContinuousLinearMap horiz y +
      t • (EuclideanSpace.single 2 1 : Space) := funext fun t => pt_eq_horiz t y
    rw [h]
    fun_prop
  have hd : ∀ t, deriv (fun t => f (pt t y)) t = pd 2 f (pt t y) := fun t =>
    (((hf.differentiable (by simp)).differentiableAt (x := pt t y)).hasFDerivAt.comp_hasDerivAt t
      (hpt t)).deriv
  have h := (hs.comp_isClosedEmbedding (isometry_pt_left y).isClosedEmbedding
    ).integral_Ioi_deriv_eq ((hf.of_le (by simp)).comp hsm) 2
  exact (integral_congr_ae (Filter.Eventually.of_forall fun t => (hd t).symm)).trans h

theorem continuous_pd {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) : Continuous (pd j f) :=
  (contDiff_pd hf j).continuous

theorem compact_pd {f : Space → ℝ} (hs : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (pd j f) := hs.fderiv_apply (𝕜 := ℝ) _

/-- The integral of a horizontal derivative over the lower half-space is zero. -/
theorem flux_horizontal {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (k : Fin 2) : ∫ x in lower, pd k.castSucc f x = 0 := by
  rw [setIntegral_lower (continuous_pd hf _),
    integral_prod _ (integrable_lower (continuous_pd hf _) (compact_pd hs _))]
  simp [integral_pd_horizontal hf hs k]

/-- The integral of the vertical derivative over the lower half-space is minus the integral over the
plane at the depth 2. -/
theorem flux_vertical {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∫ x in lower, pd 2 f x = -∫ y, f (pt 2 y) := by
  rw [setIntegral_lower (continuous_pd hf _),
    integral_prod_symm _ (integrable_lower (continuous_pd hf _) (compact_pd hs _)),
    ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => integral_pd_vertical hf hs y)

/-- The flat disc of radius 1 around the vertical axis at the depth 2. -/
def disc : Set Space := pt 2 '' ball 0 1

/-- The closure of the disc is the closed disc. -/
theorem closure_disc : closure disc = pt 2 '' closedBall 0 1 := by
  rw [disc, (isometry_pt 2).isClosedEmbedding.closure_image_eq, closure_ball _ one_ne_zero]

theorem measurableSet_disc : MeasurableSet disc :=
  (isometry_pt 2).isClosedEmbedding.measurableEmbedding.measurableSet_image' measurableSet_ball

/-- The plane of the disc has volume zero. -/
theorem volume_plane : volume {x : Space | x 2 = 2} = 0 := by
  have hm : MeasurableSet {x : Space | x 2 = 2} :=
    (isClosed_eq (by fun_prop : Continuous fun x : Space => x 2) continuous_const).measurableSet
  have h1 : (fun p : ℝ × Plane => pt p.1 p.2) ⁻¹' {x : Space | x 2 = 2} = {(2 : ℝ)} ×ˢ univ := by
    ext p; simp
  rw [← measurePreserving_pt.measure_preimage hm.nullMeasurableSet, h1, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

/-- The flat fault with the vertical normal and the horizontal thrust vector. -/
noncomputable def fault : Fault where
  surface := disc
  normal := fun _ => EuclideanSpace.single 2 1
  thrust := fun _ => EuclideanSpace.single 0 1
  measurable_surface := measurableSet_disc
  bounded := (isometry_pt 2).lipschitzWith.isBounded_image isBounded_ball
  buried := by
    refine ⟨2, two_pos, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    simp
  null_closure := by
    refine measure_mono_null ?_ volume_plane
    rw [closure_disc]
    rintro _ ⟨y, -, rfl⟩
    simp
  finite_area := by
    rw [disc, (isometry_pt 2).euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact measure_ball_lt_top.ne
  measurable_normal := measurable_const
  measurable_thrust := measurable_const
  norm_normal := by simp
  norm_thrust := by simp
  orthogonal := fun _ _ => by
    change inner ℝ (EuclideanSpace.single 0 1 : Space) (EuclideanSpace.single 2 1) = 0
    simp [EuclideanSpace.inner_single_left]

/-- The area on the disc is the area of the plane. -/
theorem area_fault : fault.area = (volume.restrict (ball (0 : Plane) 1)).map (pt 2) := by
  have hi := isometry_pt 2
  have h1 : pt 2 ⁻¹' disc = ball 0 1 := preimage_image_eq _ hi.injective
  have h2 := congrArg (fun m : Measure Space => m.restrict disc)
    (hi.map_euclideanHausdorffMeasure (d := 2))
  simp only at h2
  rw [Measure.restrict_map hi.continuous.measurable measurableSet_disc, h1,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.restrict_restrict measurableSet_disc,
    inter_eq_left.2 (show disc ⊆ range (pt 2) from image_subset_range _ _)] at h2
  exact h2.symm

/-- The points outside a cylinder that is tangent to the closed disc from outside. -/
def side (a : ℝ × ℝ) : Set Space := {x | 1 < a.1 * x 0 + a.2 * x 1}

theorem convex_side (a : ℝ × ℝ) : Convex ℝ (side a) :=
  convex_halfSpace_gt (f := fun x : Space => a.1 * x 0 + a.2 * x 1)
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ 1

theorem convex_lower : Convex ℝ lower :=
  convex_halfSpace_gt (f := fun x : Space => x 2) ⟨fun x y => by simp, fun c x => by simp⟩ 2

theorem convex_upper : Convex ℝ {x : Space | x 2 < 2} :=
  convex_halfSpace_lt (f := fun x : Space => x 2) ⟨fun x y => by simp, fun c x => by simp⟩ 2

/-- The square of the norm in the plane. -/
theorem norm_plane_sq (y : Plane) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The complement of the closed disc is the union of the two sides of its plane and of the
half-spaces beside the disc. -/
theorem compl_closure_disc : (closure disc)ᶜ =
    ⋃ a : {a : ℝ × ℝ // a.1 ^ 2 + a.2 ^ 2 = 1}, (lower ∪ side a) ∪ {x : Space | x 2 < 2} := by
  rw [closure_disc]
  ext x
  simp only [mem_compl_iff, mem_iUnion, mem_union]
  constructor
  · intro hx
    by_cases h1 : 2 < x 2
    · exact ⟨⟨(1, 0), by simp⟩, Or.inl (Or.inl h1)⟩
    by_cases h2 : x 2 < 2
    · exact ⟨⟨(1, 0), by simp⟩, Or.inr h2⟩
    have h3 : x 2 = 2 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    let y : Plane := !₂[x 0, x 1]
    have hxy : pt 2 y = x := by ext i; fin_cases i <;> simp [pt, y, h3]
    have hy : 1 < ‖y‖ := by
      by_contra h
      exact hx ⟨y, by simpa using h, hxy⟩
    have hsq := norm_plane_sq y
    have hy0 : ‖y‖ ≠ 0 := by positivity
    refine ⟨⟨(y 0 / ‖y‖, y 1 / ‖y‖), ?_⟩, Or.inl (Or.inr ?_)⟩
    · simp only
      field_simp
      exact hsq.symm
    · have h4 : y 0 / ‖y‖ * x 0 + y 1 / ‖y‖ * x 1 = ‖y‖ := by
        change y 0 / ‖y‖ * y 0 + y 1 / ‖y‖ * y 1 = ‖y‖
        field_simp
        linarith
      change 1 < y 0 / ‖y‖ * x 0 + y 1 / ‖y‖ * x 1
      rw [h4]
      exact hy
  · rintro ⟨⟨a, ha⟩, h⟩ ⟨y, hy, rfl⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa using hy
    have hsq := norm_plane_sq y
    have hy2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy1
    simp only [lower, side, mem_ofPred_eq, pt_apply_zero, pt_apply_one, pt_apply_two, lt_irrefl,
      false_or, or_false] at h
    nlinarith [sq_nonneg (a.1 - y 0), sq_nonneg (a.2 - y 1)]

/-- The cut domain is connected if the body is convex and contains the half-space. -/
theorem isConnected_cut {Ω : Set Space} (hc : Convex ℝ Ω) (hΩ : halfSpace ⊆ Ω) :
    IsConnected (fault.cut Ω) := by
  have hmem : ∀ (t : ℝ) (y : Plane), 0 < t → pt t y ∈ Ω := fun t y ht => hΩ (by simpa [halfSpace])
  have h1 : fault.cut Ω = ⋃ a : {a : ℝ × ℝ // a.1 ^ 2 + a.2 ^ 2 = 1},
      ((Ω ∩ lower) ∪ (Ω ∩ side a)) ∪ (Ω ∩ {x : Space | x 2 < 2}) := by
    change Ω \ closure disc = _
    rw [sdiff_eq, compl_closure_disc, inter_iUnion]
    simp only [inter_union_distrib_left]
  have h3 : pt 3 0 ∈ Ω ∩ lower := ⟨hmem _ _ (by norm_num), by norm_num [lower]⟩
  rw [h1]
  refine ⟨⟨pt 3 0, mem_iUnion.2 ⟨⟨(1, 0), by simp⟩, Or.inl (Or.inl h3)⟩⟩, ?_⟩
  refine isPreconnected_iUnion ⟨pt 3 0, mem_iInter.2 fun a => Or.inl (Or.inl h3)⟩ ?_
  rintro ⟨a, ha⟩
  have h4 : ∀ t : ℝ, pt t !₂[2 * a.1, 2 * a.2] ∈ side a := by
    intro t
    simp only [side, mem_ofPred_eq, pt_apply_zero, pt_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  refine IsPreconnected.union (pt 1 !₂[2 * a.1, 2 * a.2])
    (Or.inr ⟨hmem _ _ one_pos, h4 1⟩) ⟨hmem _ _ one_pos, by norm_num⟩ ?_
    (hc.inter convex_upper).isPreconnected
  exact IsPreconnected.union (pt 3 !₂[2 * a.1, 2 * a.2])
    ⟨hmem _ _ (by norm_num), by norm_num [lower]⟩ ⟨hmem _ _ (by norm_num), h4 3⟩
    (hc.inter convex_lower).isPreconnected (hc.inter (convex_side a)).isPreconnected

/-- A smooth bump around the centre of the disc. -/
noncomputable def bump : ContDiffBump (pt 2 0) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The slip function. -/
noncomputable def slip (x : Space) : ℝ := bump x

theorem contDiff_slip : ContDiff ℝ ∞ slip := bump.contDiff

theorem compact_slip : HasCompactSupport slip := bump.hasCompactSupport

/-- The slip function vanishes at a distance of at least 1/2 from the centre of the disc. -/
theorem slip_eq_zero {x : Space} (h : 1 / 2 ≤ dist x (pt 2 0)) : slip x = 0 :=
  bump.zero_of_le_dist h

/-- The slip function is not zero on the disc. -/
theorem isIndependentSlip : IsIndependentSlip fault (fun _ : Unit => slip) := by
  intro s hs
  rw [area_fault] at hs
  have h1 := ae_of_ae_map (isometry_pt 2).continuous.aemeasurable hs
  rw [ae_restrict_iff' measurableSet_ball] at h1
  obtain ⟨y, hy, hy1⟩ := (Measure.dense_of_ae h1).exists_mem_open
    (isOpen_ball (x := (0 : Plane)) (ε := 1 / 4)) ⟨0, mem_ball_self (by norm_num)⟩
  have h2 : slip (pt 2 y) = 1 := by
    refine bump.one_of_mem_closedBall ?_
    rw [mem_closedBall, (isometry_pt 2).dist_eq]
    exact (mem_ball.1 hy1).le
  have h3 := hy (ball_subset_ball (by norm_num) hy1)
  funext i
  simpa [h2] using h3

/-- The displacement: minus the slip function below the plane of the disc, in the direction of the
thrust vector, and zero above it. -/
noncomputable def disp : Space → Space :=
  lower.indicator fun x => -(slip x • EuclideanSpace.single 0 1)

/-- The strain of the displacement below the plane of the disc, as a smooth tensor field. -/
noncomputable def smoothStrain (x : Space) : Tensor := fun i j =>
  -((if j = 0 then pd i slip x else 0) + if i = 0 then pd j slip x else 0) / 2

/-- The strain of the displacement. -/
noncomputable def strain : Space → Tensor := lower.indicator smoothStrain

theorem continuous_smoothStrain : Continuous smoothStrain := by
  have h := continuous_pd contDiff_slip
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold smoothStrain
  split_ifs <;> fun_prop

theorem compact_smoothStrain : HasCompactSupport smoothStrain := by
  refine HasCompactSupport.intro compact_slip fun x hx => ?_
  have h : ∀ j, pd j slip x = 0 := fun j =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)
  funext i j
  simp [smoothStrain, h]

/-- The left-hand side of Green's formula on the lower half-space. -/
theorem green_lower {Φ : Space → Tensor} {Ω : Set Space} (hΦ : IsTestTensor Ω Φ) :
    (∫ x in lower, ddot (strain x) (Φ x)) + ∫ x in lower, dotDiv (disp x) Φ x =
      ∫ y, slip (pt 2 y) * Φ (pt 2 y) 0 2 := by
  have hc := fun j => hΦ.component 0 j
  have hs := contDiff_slip
  have h1 : ∀ x ∈ lower, ddot (strain x) (Φ x) = ∑ j, -(pd j slip x * Φ x 0 j) := by
    intro x hx
    simp only [strain, indicator_of_mem hx, smoothStrain, ddot, Fin.sum_univ_three]
    simp [hΦ.symm x 1 0, hΦ.symm x 2 0]
    ring
  have h2 : ∀ x ∈ lower, dotDiv (disp x) Φ x = ∑ j, -(slip x * pd j (fun y => Φ y 0 j) x) := by
    intro x hx
    rw [dotDiv_eq hΦ.smooth]
    simp only [disp, indicator_of_mem hx, Fin.sum_univ_three]
    simp
  have h3 : ∀ j x, pd j (fun y => slip y * Φ y 0 j) x =
      pd j slip x * Φ x 0 j + slip x * pd j (fun y => Φ y 0 j) x := by
    intro j x
    unfold pd
    rw [fderiv_fun_mul (hs.differentiable (by simp)).differentiableAt
      ((hc j).smooth.differentiable (by simp)).differentiableAt]
    simp
    ring
  have hi1 : ∀ j, Integrable fun x => pd j slip x * Φ x 0 j := fun j =>
    ((continuous_pd hs j).mul (hc j).smooth.continuous).integrable_of_hasCompactSupport
      (hc j).compact.mul_left
  have hi2 : ∀ j, Integrable fun x => slip x * pd j (fun y => Φ y 0 j) x := fun j =>
    (hs.continuous.mul (continuous_pd (hc j).smooth j)).integrable_of_hasCompactSupport
      compact_slip.mul_right
  have h4 : ∀ j, ∫ x in lower, pd j (fun y => slip y * Φ y 0 j) x =
      (∫ x in lower, pd j slip x * Φ x 0 j) +
        ∫ x in lower, slip x * pd j (fun y => Φ y 0 j) x := by
    intro j
    rw [← integral_add (hi1 j).restrict (hi2 j).restrict]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => h3 j x)
  have hf : ∀ j, ContDiff ℝ ∞ fun y => slip y * Φ y 0 j := fun j => hs.mul (hc j).smooth
  have hfc : ∀ j, HasCompactSupport fun y => slip y * Φ y 0 j := fun j => compact_slip.mul_right
  have h50 := (h4 0).symm.trans (flux_horizontal (hf 0) (hfc 0) 0)
  have h51 := (h4 1).symm.trans (flux_horizontal (hf 1) (hfc 1) 1)
  have h52 := (h4 2).symm.trans (flux_vertical (hf 2) (hfc 2))
  rw [setIntegral_congr_fun measurableSet_lower h1, setIntegral_congr_fun measurableSet_lower h2,
    integral_finsetSum (f := fun j x => -(pd j slip x * Φ x 0 j)) _
      fun j _ => (hi1 j).neg.restrict,
    integral_finsetSum (f := fun j x => -(slip x * pd j (fun y => Φ y 0 j) x)) _
      fun j _ => (hi2 j).neg.restrict]
  simp only [integral_neg, Fin.sum_univ_three]
  linarith

/-- The right-hand side of Green's formula. -/
theorem green_jump (Φ : Space → Tensor) (hΦ : Continuous Φ) :
    -∫ x, ddot (fun i j => slipJump fault slip x i * fault.normal x j) (Φ x) ∂fault.area =
      ∫ y, slip (pt 2 y) * Φ (pt 2 y) 0 2 := by
  have h1 : ∀ x, ddot (fun i j => slipJump fault slip x i * fault.normal x j) (Φ x) =
      -(slip x * Φ x 0 2) := by
    intro x
    simp [ddot, slipJump, fault]
  have hc : Continuous fun x => -(slip x * Φ x 0 2) :=
    (contDiff_slip.continuous.mul (continuous_pi_iff.1 (continuous_pi_iff.1 hΦ 0) 2)).neg
  simp only [h1]
  rw [area_fault, integral_map (isometry_pt 2).continuous.aemeasurable hc.aestronglyMeasurable,
    integral_neg, neg_neg]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [slip_eq_zero, zero_mul]
  rw [(isometry_pt 2).dist_eq]
  have : 1 ≤ dist y 0 := by simpa using hy
  linarith

/-- The lower half-space does not meet the closed disc, so it lies in the cut domain. -/
theorem lower_subset_cut {Ω : Set Space} (hΩ : halfSpace ⊆ Ω) : lower ⊆ fault.cut Ω := by
  intro x hx
  have hx2 : 2 < x 2 := hx
  refine ⟨hΩ (by change 0 < x 2; linarith), fun h => ?_⟩
  change x ∈ closure disc at h
  rw [closure_disc] at h
  obtain ⟨y, -, rfl⟩ := h
  simp at hx2

/-- The example is a displacement of finite energy of every body that contains the half-space. -/
theorem isDisplacement {Ω : Set Space} (hm : MeasurableSet Ω) (hΩ : halfSpace ⊆ Ω) :
    IsDisplacement Ω fault disp strain (slipJump fault slip) where
  locallyIntegrable := by
    have hc : Continuous fun x => -(slip x • (EuclideanSpace.single 0 1 : Space)) :=
      (contDiff_slip.continuous.smul continuous_const).neg
    have hs : HasCompactSupport fun x => -(slip x • (EuclideanSpace.single 0 1 : Space)) :=
      (compact_slip.smul_right).neg
    exact ((hc.integrable_of_hasCompactSupport hs).indicator
      measurableSet_lower).locallyIntegrable.locallyIntegrableOn _
  symm x i j := by
    by_cases hx : x ∈ lower
    · simp only [strain, indicator_of_mem hx, smoothStrain]
      rw [add_comm]
    · simp [strain, indicator_of_notMem hx]
  square_integrable :=
    ((continuous_smoothStrain.memLp_of_hasCompactSupport compact_smoothStrain).indicator
      measurableSet_lower.nullMeasurableSet).restrict _
  decay ε hε := by
    refine ⟨‖pt 2 0‖ + 1, Filter.Eventually.of_forall fun x hx => ?_⟩
    have h1 : slip x = 0 := by
      refine slip_eq_zero ?_
      have := norm_sub_norm_le x (pt 2 0)
      rw [dist_eq_norm]
      linarith
    have h2 : disp x = 0 := by simp [disp, indicator, h1]
    rw [h2, norm_zero]
    exact hε.le
  integrable_jump := by
    have hc : Continuous (slipJump fault slip) :=
      (contDiff_slip.continuous.smul continuous_const).neg
    have hs : HasCompactSupport (slipJump fault slip) := (compact_slip.smul_right).neg
    have : IsFiniteMeasure fault.area := ⟨by
      rw [Fault.area, Measure.restrict_apply_univ]
      exact fault.finite_area.lt_top⟩
    exact hc.integrable_of_hasCompactSupport hs
  green Φ hΦ := by
    have hmc : MeasurableSet (fault.cut Ω) := hm.diff isClosed_closure.measurableSet
    have h1 : ∫ x in fault.cut Ω, ddot (strain x) (Φ x) = ∫ x in lower, ddot (strain x) (Φ x) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmc (lower_subset_cut hΩ) ?_
      intro x hx
      simp [strain, indicator_of_notMem hx.2, ddot]
    have h2 : ∫ x in fault.cut Ω, dotDiv (disp x) Φ x = ∫ x in lower, dotDiv (disp x) Φ x := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmc (lower_subset_cut hΩ) ?_
      intro x hx
      simp [disp, indicator_of_notMem hx.2, dotDiv]
    rw [h1, h2, green_lower hΦ, green_jump Φ hΦ.smooth.continuous]

end Dislocation

/-- **The hypotheses of Theorem 1 (1) can hold together.** There are a flat fault in the half-space, a
nonnegative slip function that is not zero, and a displacement of finite energy whose jump is `-ψ e`. It is
a displacement of the whole space and of the half-space. -/
theorem exists_displacement_with_jump :
    ∃ (F : Fault) (ψ : Space → ℝ) (u : Space → Space) (E : Space → Tensor),
      F.surface ⊆ halfSpace ∧ IsConnected (F.cut Set.univ) ∧ IsConnected (F.cut halfSpace) ∧
      (∀ x, 0 ≤ ψ x) ∧ IsIndependentSlip F (fun _ : Unit => ψ) ∧
      IsDisplacement Set.univ F u E (slipJump F ψ) ∧
      IsDisplacement halfSpace F u E (slipJump F ψ) := by
  refine ⟨Dislocation.fault, Dislocation.slip, Dislocation.disp, Dislocation.strain, ?_, ?_, ?_,
    fun x => Dislocation.bump.nonneg, Dislocation.isIndependentSlip, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    simp [halfSpace]
  · exact Dislocation.isConnected_cut convex_univ (Set.subset_univ _)
  · exact Dislocation.isConnected_cut
      (convex_halfSpace_gt (f := fun x : Space => x 2) ⟨fun x y => by simp, fun c x => by simp⟩ 0)
      subset_rfl
  · exact Dislocation.isDisplacement MeasurableSet.univ (Set.subset_univ _)
  · refine Dislocation.isDisplacement ?_ subset_rfl
    exact (isOpen_lt continuous_const
      (by fun_prop : Continuous fun x : Space => x 2)).measurableSet

end MegathrustSlipGauge
